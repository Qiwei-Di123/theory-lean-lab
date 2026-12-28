import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# O47 (`O-12` | NEW Level-2 Frontier: Monotone Operators, Splitting, ADMM & Primal–Dual Optimization)

Opens brand-new Level-2 frontier **`O-12`** (monotone operator theory, operator splitting, and
primal–dual optimization), bridging `O46` (composite proximal gradient / FISTA) to general
non-smooth monotone inclusions `0 ∈ (A + B)(x)` and constrained two-block ADMM:

1. **Firm Non-Expansiveness, Resolvent Monotonicity & Minty–Moreau Duality (`firm_nonexpansive_and_minty_moreau`)**:
   - In any real inner product space `E`, exact 4-way equivalence:
     `IsFirmlyNonexpansive T ↔ IsNonexpansive (2T - I) ↔ IsAveraged (1/2) T ↔ Pythagorean firm inequality`.
   - Every firmly non-expansive operator is non-expansive, and `I - T` is firmly non-expansive.
   - For any (set-valued) monotone operator `A : E → E → Prop` and step `γ > 0`:
     scaled resolvent `J_{γA}` is **single-valued** and **firmly non-expansive**, hence
     `R_{γA} = 2 J_{γA} - I` is non-expansive.
   - Exact **Minty duality**: `J_A + J_{A⁻¹} = I` unconditionally for every monotone relation `A`.
   - Exact **convex subdifferential monotonicity**, **proximal argmin equivalence**, and
     **Moreau decomposition** `x = prox_f(x) + prox_{f*}(x)` for any Fenchel conjugate pair `(f, f*)`.

2. **Krasnosel'skii–Mann, Douglas–Rachford, Peaceman–Rachford & Cycling Counterexample (`krasnoselskii_mann_and_douglas_rachford`)**:
   - Exact Hilbert-space convex-combination norm identity & KM Fejér monotonicity, non-increasing
     residuals, summability (`‖T x_t - x_t‖ → 0`), and sharp **`O(1/T)`** last-iterate rate
     `‖T x_{T-1} - x_{T-1}‖² ≤ ‖x₀ - x*‖² / (α (1 - α) T)` (plus `IsAveraged α` form).
   - **Cycling counterexample** for unaveraged reflection `R x = -x` (`α = 1`: `‖x_{t+1} - x_t‖ = 2 ‖x₀‖`
     forever!) vs. `α = 1/2` exact 1-step convergence.
   - Exact **Douglas–Rachford (`T_DR = z + J_{γB}(2 J_{γA} z - z) - J_{γA} z`)** fixed-point
     characterization `drOp JA JB w = w ↔ B (JA w) (-(γ⁻¹ • (w - JA w)))` (yielding `A (JA w) u ∧ B (JA w) (-u)`
     and `T_PR w = w`), converse `A x u ∧ B x (-u) → drOp JA JB (x + γ • u) = x + γ • u`,
     Fejér monotonicity, **`O(1/T)`** shadow-gap bound `‖y_t - x_t‖² ≤ 4 ‖z₀ - z*‖² / (t + 1)`, and
     dual-sum residual `‖u_t + v_t‖ = γ⁻¹ ‖x_t - y_t‖ → 0`.
   - Exact Lions–Mercier **linear convergence** of both Peaceman–Rachford (`ρ_PR = √(1 - 4γμ/(1+γL)²) < 1`)
     and Douglas–Rachford (`(1 + ρ_PR)/2 < 1`) when `A` is `μ`-strongly monotone and `L`-Lipschitz
     with `μ ≤ L` (reducing to `√(1 - μ/L)` at `γ = 1/L`). (Note: `μ ≤ L` is strictly necessary
     because a singleton-domain operator `A = {(0, 0)}` is vacuously `μ`-strongly monotone &
     `0`-Lipschitz yet `R_A x = -x` does not contract!)

3. **Boyd et al. (2011) Two-Block ADMM Exact Lyapunov Descent & `O(1/T)` Ergodic Rate (`admm_exact_descent_and_ergodic_rate`)**:
   - Exact equivalence lemma (`admm_optimality_of_argmin`) linking augmented-Lagrangian `argmin`
     subproblems directly to the adjoint-free first-order optimality inequalities.
   - For arbitrary real inner product spaces `E₁, E₂, F`, linear maps `A : E₁ →ₗ[ℝ] F`, `B : E₂ →ₗ[ℝ] F`,
     target `c : F`, convex `f, g`, penalty `ρ > 0`, and any saddle point `(x*, z*, y*)`:
   - Exact Lyapunov decrease `V (k+2) ≤ V (k+1) - ρ ‖r (k+2)‖² - ρ ‖B (z (k+2) - z (k+1))‖²`
     (with `V k = ρ⁻¹ ‖y k - y*‖² + ρ ‖B (z k - z*)‖²`).
   - Exact summability, `r_k → 0`, dual residual `s_k = ρ B(z_k - z_{k-1}) → 0`, and `O(1/T)` min residual.
   - Exact He–Yuan (2012) **`O(1/T)` ergodic rates** for the Lagrangian gap, primal feasibility
     `‖A x̄_T + B z̄_T - c‖`, and two-sided primal objective gap `f(x̄_T) + g(z̄_T) - (f x* + g z*)`.

4. **Concrete Witnesses (`monotone_splitting_o47_witness`)**:
   - 2D `90°`-rotation non-expansive operator cycling with period `4` (`‖x_{t+1} - x_t‖ = √2`) vs.
     `α = 1/2` geometric contraction `‖T_half^[t] x₀‖² = (1/2)^t`.
   - Exact 1D Minty–Moreau duality between `∂|·|` (`softThresh1`) and `N_{[-1,1]}` (`clip1`).
   - Exact 1D strongly monotone DR/PR (`γ = 1/L = 1/2`, sharp `ρ_PR = 0` & `ρ_DR = 1/2`).
   - Explicit 2-block quadratic ADMM closed-form trajectory (`V k = 2 · 4^{-(k+1)}`, exact descent & ergodic rate).
-/

open scoped BigOperators
open Filter

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Shared Helpers -/

private lemma tendsto_zero_of_sum_range_le {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    {B : ℝ} (hB : ∀ N, ∑ k ∈ Finset.range N, a k ≤ B) :
    Tendsto a atTop (nhds 0) := by
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, a k
  have hmono : Monotone S := by
    intro m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun k _ _ => ha k)
  have hbdd : BddAbove (Set.range S) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩
  have hlim : Tendsto S atTop (nhds (⨆ n, S n)) := tendsto_atTop_ciSup hmono hbdd
  have hlim_succ : Tendsto (fun n => S (n + 1)) atTop (nhds (⨆ n, S n)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hsub : Tendsto (fun n => S (n + 1) - S n) atTop (nhds ((⨆ n, S n) - ⨆ n, S n)) :=
    hlim_succ.sub hlim
  rw [sub_self] at hsub
  refine hsub.congr fun n => ?_
  simp [S, Finset.sum_range_succ]

private lemma norm_convex_comb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (a b : E) :
    ‖(1 - α) • a + α • b‖ ^ 2 =
      (1 - α) * ‖a‖ ^ 2 + α * ‖b‖ ^ 2 - α * (1 - α) * ‖a - b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

private lemma sq_sub_sq_sub_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    -(2 * inner ℝ b (b - a)) = ‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖b - a‖ ^ 2 := by
  have h : ‖a‖ ^ 2 = ‖b - (b - a)‖ ^ 2 := by congr 1; abel_nf
  rw [h, norm_sub_sq_real]
  ring

/-- Convexity of a real-valued function on a real vector space. -/
def IsConvexFun {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y

private lemma convex_finset_avg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hconv : IsConvexFun f) (v : ℕ → E) :
    ∀ n : ℕ, 1 ≤ n →
      f ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, v i) ≤
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (v i) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      set k : ℕ := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      set t : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
      have ht0 : 0 ≤ t := inv_nonneg.mpr hk1_pos.le
      have ht1 : t ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact_mod_cast (by omega : 1 ≤ k + 1)
      have h1mt : 1 - t = (k : ℝ) * t := by
        dsimp only [t]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        field_simp [hk1_pos.ne']
        linarith
      have hcomb : ((k + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (k + 1), v i =
          (1 - t) • ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, v i) + t • v k := by
        rw [Finset.sum_range_succ, smul_add, smul_smul, h1mt]
        have hc : (k : ℝ) * t * (k : ℝ)⁻¹ = t := by field_simp [hk_pos.ne']
        rw [hc]
      rw [hcomb]
      have hstep := hconv ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, v i) (v k) t ht0 ht1
      have hih := ih (by omega)
      have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have hsum_eq : (1 - t) * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (v i)) + t * f (v k) =
          ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), f (v i) := by
        have hstep1 : (1 - t) * ((k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (v i)) =
            t * ∑ i ∈ Finset.range k, f (v i) := by
          rw [h1mt, ← mul_assoc]
          have hc : (k : ℝ) * t * (k : ℝ)⁻¹ = t := by field_simp [hk_pos.ne']
          rw [hc]
        rw [hstep1, ← mul_add, ← Finset.sum_range_succ]
        rfl
      linarith [mul_le_mul_of_nonneg_left hih h1mt_nn]

/-! ### 1. Firm Non-Expansiveness, Resolvents & Minty–Moreau Duality -/

section FirmNonexpansive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-expansiveness: `‖T x - T y‖ ≤ ‖x - y‖`. -/
def IsNonexpansive (T : E → E) : Prop :=
  ∀ x y : E, ‖T x - T y‖ ≤ ‖x - y‖

/-- Firm non-expansiveness: `‖T x - T y‖² ≤ ⟪x - y, T x - T y⟫`. -/
def IsFirmlyNonexpansive (T : E → E) : Prop :=
  ∀ x y : E, ‖T x - T y‖ ^ 2 ≤ inner ℝ (x - y) (T x - T y)

/-- `α`-averaged operator: `T = (1 - α) I + α R` for some non-expansive `R`. -/
def IsAveraged (α : ℝ) (T : E → E) : Prop :=
  ∃ R : E → E, IsNonexpansive R ∧ ∀ x : E, T x = (1 - α) • x + α • R x

/-- Monotonicity of a (possibly set-valued) operator `A : E → E → Prop`. -/
def IsMonotoneSet (A : E → E → Prop) : Prop :=
  ∀ x u y v : E, A x u → A y v → 0 ≤ inner ℝ (x - y) (u - v)

/-- `μ`-strong monotonicity of a (possibly set-valued) operator `A`. -/
def IsStronglyMonotoneSet (μ : ℝ) (A : E → E → Prop) : Prop :=
  ∀ x u y v : E, A x u → A y v → μ * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (u - v)

/-- `L`-Lipschitz continuity of a (possibly set-valued) operator `A` (implies single-valuedness). -/
def IsLipschitzSet (L : ℝ) (A : E → E → Prop) : Prop :=
  ∀ x u y v : E, A x u → A y v → ‖u - v‖ ≤ L * ‖x - y‖

/-- Scaled resolvent relation `J = (I + γ A)⁻¹`, i.e., `γ⁻¹ (x - J x) ∈ A (J x)`. -/
def IsScaledResolvent (γ : ℝ) (A : E → E → Prop) (J : E → E) : Prop :=
  ∀ x : E, A (J x) (γ⁻¹ • (x - J x))

/-- Unscaled resolvent relation `J = (I + A)⁻¹`, i.e., `x - J x ∈ A (J x)`. -/
def IsResolvent (A : E → E → Prop) (J : E → E) : Prop :=
  ∀ x : E, A (J x) (x - J x)

/-- Inverse relation `A⁻¹`: `A⁻¹ u x ↔ A x u`. -/
def IsInverseOp (A : E → E → Prop) : E → E → Prop :=
  fun u x => A x u

/-- Reflected operator `R_T = 2 T - I`. -/
def reflOp (T : E → E) (x : E) : E :=
  (2 : ℝ) • T x - x

/-- Convex subgradient relation `g ∈ ∂f(x)`. -/
def IsSubgrad (f : E → ℝ) (x g : E) : Prop :=
  ∀ y : E, f x + inner ℝ g (y - x) ≤ f y

/-- Proximal mapping relation `p(x) ∈ prox_f(x)` via `x - p(x) ∈ ∂f(p(x))`. -/
def IsProx (f : E → ℝ) (p : E → E) : Prop :=
  ∀ x : E, IsSubgrad f (p x) (x - p x)

/-- Exact 4-way characterization of firm non-expansiveness, single-valuedness & firm
non-expansiveness of scaled resolvents, Minty duality `J_A + J_{A⁻¹} = I`, convex
subdifferential monotonicity, proximal argmin equivalence, and Moreau decomposition
`x = prox_f(x) + prox_{f*}(x)`. -/
theorem firm_nonexpansive_and_minty_moreau :
    (∀ T : E → E,
      (IsFirmlyNonexpansive T ↔ IsNonexpansive (reflOp T)) ∧
      (IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2 : ℝ) T) ∧
      (IsFirmlyNonexpansive T ↔
        ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2) ∧
      (IsFirmlyNonexpansive T → IsNonexpansive T ∧ IsFirmlyNonexpansive (fun x => x - T x))) ∧
    (∀ (γ : ℝ) (A : E → E → Prop) (J : E → E),
      0 < γ → IsMonotoneSet A → IsScaledResolvent γ A J →
        IsFirmlyNonexpansive J ∧ IsNonexpansive (reflOp J) ∧
        (∀ J' : E → E, IsScaledResolvent γ A J' → J' = J)) ∧
    (∀ (A : E → E → Prop) (J Jinv : E → E),
      IsMonotoneSet A → IsResolvent A J → IsResolvent (IsInverseOp A) Jinv →
        ∀ x : E, J x + Jinv x = x) ∧
    (∀ f : E → ℝ, IsMonotoneSet (IsSubgrad f)) ∧
    (∀ (f : E → ℝ) (x p : E),
      IsConvexFun f →
        (IsSubgrad f p (x - p) ↔
          ∀ y : E, f p + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 ≤ f y + (1 / 2 : ℝ) * ‖y - x‖ ^ 2)) ∧
    (∀ (f fstar : E → ℝ) (p pstar : E → E),
      (∀ g : E, IsLUB (Set.range fun y : E => inner ℝ y g - f y) (fstar g)) →
      IsProx f p → IsProx fstar pstar →
        ∀ x : E, x = p x + pstar x) := by
  have hfirm_refl : ∀ T : E → E, IsFirmlyNonexpansive T ↔ IsNonexpansive (reflOp T) := by
    intro T
    constructor <;> intro h x y
    · have hsq : ‖reflOp T x - reflOp T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have hdiff : reflOp T x - reflOp T y = (2 : ℝ) • (T x - T y) - (x - y) := by
          simp [reflOp]; module
        rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          real_inner_smul_left, real_inner_comm (x - y) (T x - T y)]
        linarith [h x y]
      nlinarith [norm_nonneg (reflOp T x - reflOp T y), norm_nonneg (x - y)]
    · have hsq : ‖reflOp T x - reflOp T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        nlinarith [h x y, norm_nonneg (reflOp T x - reflOp T y), norm_nonneg (x - y)]
      have hdiff : reflOp T x - reflOp T y = (2 : ℝ) • (T x - T y) - (x - y) := by
        simp [reflOp]; module
      rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        real_inner_smul_left, real_inner_comm (x - y) (T x - T y)] at hsq
      linarith
  have hfirm_avg : ∀ T : E → E, IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2 : ℝ) T := by
    intro T
    rw [hfirm_refl]
    constructor
    · intro hR
      exact ⟨reflOp T, hR, fun x => by simp [reflOp]; module⟩
    · rintro ⟨R, hR, hT⟩
      have heq : reflOp T = R := by
        funext x; simp [reflOp, hT x]; module
      rwa [heq]
  have hfirm_pyth : ∀ T : E → E,
      IsFirmlyNonexpansive T ↔
        ∀ x y : E, ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    intro T
    constructor <;> intro h x y
    · have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
      rw [hsub, norm_sub_sq_real (x - y) (T x - T y)]
      linarith [h x y]
    · have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
      have := h x y
      rw [hsub, norm_sub_sq_real (x - y) (T x - T y)] at this
      linarith
  have hres_main : ∀ (γ : ℝ) (A : E → E → Prop) (J : E → E),
      0 < γ → IsMonotoneSet A → IsScaledResolvent γ A J →
        IsFirmlyNonexpansive J ∧ IsNonexpansive (reflOp J) ∧
        (∀ J' : E → E, IsScaledResolvent γ A J' → J' = J) := by
    intro γ A J hγ hmono hJ
    have hfirm : IsFirmlyNonexpansive J := by
      intro x y
      have h0 := hmono (J x) (γ⁻¹ • (x - J x)) (J y) (γ⁻¹ • (y - J y)) (hJ x) (hJ y)
      rw [← smul_sub, real_inner_smul_right] at h0
      have h1 : 0 ≤ inner ℝ (J x - J y) ((x - J x) - (y - J y)) := by
        nlinarith [inv_pos.mpr hγ]
      have hsub : (x - J x) - (y - J y) = (x - y) - (J x - J y) := by abel
      rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (x - y) (J x - J y)] at h1
      linarith
    refine ⟨hfirm, (hfirm_refl J).mp hfirm, fun J' hJ' => ?_⟩
    funext x
    have h0 := hmono (J' x) (γ⁻¹ • (x - J' x)) (J x) (γ⁻¹ • (x - J x)) (hJ' x) (hJ x)
    rw [← smul_sub, real_inner_smul_right] at h0
    have hsub : (x - J' x) - (x - J x) = -(J' x - J x) := by abel
    rw [hsub, inner_neg_right, real_inner_self_eq_norm_sq] at h0
    have hsq : ‖J' x - J x‖ ^ 2 ≤ 0 := by nlinarith [inv_pos.mpr hγ]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (J' x - J x)]))
  have hsub_mono : ∀ f : E → ℝ, IsMonotoneSet (IsSubgrad f) := by
    intro f x u y v hxu hyv
    have h1 := hxu y
    have h2 := hyv x
    have hneg : y - x = -(x - y) := by abel
    rw [hneg, inner_neg_right, real_inner_comm (x - y) u] at h1
    rw [real_inner_comm (x - y) v] at h2
    rw [inner_sub_right]
    linarith
  have hinv_mono : ∀ A : E → E → Prop, IsMonotoneSet A → IsMonotoneSet (IsInverseOp A) := by
    intro A hA u x v y hux hvy
    have := hA x u y v hux hvy
    rwa [real_inner_comm] at this
  have hminty : ∀ (A : E → E → Prop) (J Jinv : E → E),
      IsMonotoneSet A → IsResolvent A J → IsResolvent (IsInverseOp A) Jinv →
        ∀ x : E, J x + Jinv x = x := by
    intro A J Jinv hA hJ hJinv x
    let K : E → E := fun z => z - J z
    have hK : IsScaledResolvent 1 (IsInverseOp A) K := by
      intro z
      simp only [inv_one, one_smul, K, IsInverseOp, sub_sub_cancel]
      exact hJ z
    have hJinv1 : IsScaledResolvent 1 (IsInverseOp A) Jinv := by
      intro z; simp only [inv_one, one_smul]; exact hJinv z
    have heq := (hres_main 1 (IsInverseOp A) K one_pos (hinv_mono A hA) hK).2.2 Jinv hJinv1
    have hx := congrFun heq x
    simp only [K] at hx
    rw [hx]; abel
  refine ⟨fun T => ⟨hfirm_refl T, hfirm_avg T, hfirm_pyth T, fun hT => ?_⟩,
    hres_main, hminty, hsub_mono, ?_, ?_⟩
  · refine ⟨fun x y => ?_, ?_⟩
    · have h1 := hT x y
      have h2 := real_inner_le_norm (x - y) (T x - T y)
      nlinarith [norm_nonneg (T x - T y), norm_nonneg (x - y)]
    · rw [hfirm_pyth]
      intro x y
      have h := (hfirm_pyth T).mp hT x y
      have heq : (x - (x - T x)) - (y - (y - T y)) = T x - T y := by abel
      rw [heq]; linarith
  · intro f x p hconv
    constructor
    · intro hsub y
      have h1 := hsub y
      have hexp : ‖y - x‖ ^ 2 = ‖p - x‖ ^ 2 + 2 * inner ℝ (p - x) (y - p) + ‖y - p‖ ^ 2 := by
        have : y - x = (p - x) + (y - p) := by abel
        rw [this, norm_add_sq_real]
      have hneg : inner ℝ (p - x) (y - p) = -inner ℝ (x - p) (y - p) := by
        have : p - x = -(x - p) := by abel
        rw [this, inner_neg_left]
      nlinarith [sq_nonneg ‖y - p‖]
    · intro hmin y
      by_contra hnot
      push_neg at hnot
      set δ : ℝ := f p + inner ℝ (x - p) (y - p) - f y
      have hδ : 0 < δ := by linarith
      set C : ℝ := ‖y - p‖ ^ 2 + 1
      have hC : 0 < C := by positivity
      set t : ℝ := min 1 (δ / C)
      have ht0 : 0 < t := lt_min one_pos (div_pos hδ hC)
      have ht1 : t ≤ 1 := min_le_left _ _
      have htC : t * C ≤ δ := by
        calc t * C ≤ (δ / C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
          _ = δ := div_mul_cancel₀ δ hC.ne'
      set yt : E := (1 - t) • p + t • y
      have hyt_diff : yt - x = (p - x) + t • (y - p) := by simp [yt]; module
      have hnorm_yt : ‖yt - x‖ ^ 2 =
          ‖p - x‖ ^ 2 + 2 * t * inner ℝ (p - x) (y - p) + t ^ 2 * ‖y - p‖ ^ 2 := by
        rw [hyt_diff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
          real_inner_smul_right]
        ring
      have hneg : inner ℝ (p - x) (y - p) = -inner ℝ (x - p) (y - p) := by
        have : p - x = -(x - p) := by abel
        rw [this, inner_neg_left]
      have hconv_t := hconv p y t ht0.le ht1
      have hmin_t := hmin yt
      rw [hnorm_yt, hneg] at hmin_t
      have hkey : t * δ ≤ (t ^ 2 / 2) * ‖y - p‖ ^ 2 := by
        dsimp only [δ, yt] at hmin_t ⊢; linarith
      have hstep : δ ≤ (t / 2) * ‖y - p‖ ^ 2 :=
        le_of_mul_le_mul_left (by linarith : t * δ ≤ t * ((t / 2) * ‖y - p‖ ^ 2)) ht0
      have hlt : (t / 2) * ‖y - p‖ ^ 2 < t * C := by
        dsimp only [C]; nlinarith [ht0, sq_nonneg ‖y - p‖]
      linarith
  · intro f fstar p pstar hLUB hp hpstar x
    have hfy : ∀ y g : E, inner ℝ y g ≤ f y + fstar g := by
      intro y g
      have hle : inner ℝ y g - f y ≤ fstar g := (hLUB g).1 ⟨y, rfl⟩
      linarith
    let K : E → E := fun z => z - p z
    have hK : IsScaledResolvent 1 (IsSubgrad fstar) K := by
      intro z
      simp only [inv_one, one_smul, K, sub_sub_cancel]
      have hpx := hp z
      have hfstar_le : fstar (z - p z) ≤ inner ℝ (p z) (z - p z) - f (p z) := by
        refine (hLUB (z - p z)).2 ?_
        rintro _ ⟨y, rfl⟩
        have := hpx y
        rw [real_inner_comm (y - p z) (z - p z), inner_sub_left] at this
        dsimp only
        linarith
      intro h
      have hh := hfy (p z) h
      rw [inner_sub_right]
      linarith
    have hpstar1 : IsScaledResolvent 1 (IsSubgrad fstar) pstar := by
      intro z; simp only [inv_one, one_smul]; exact hpstar z
    have heq := (hres_main 1 (IsSubgrad fstar) K one_pos (hsub_mono fstar) hK).2.2 pstar hpstar1
    have hx := congrFun heq x
    simp only [K] at hx
    rw [hx]; abel

end FirmNonexpansive

/-! ### 2. Krasnosel'skii–Mann, Douglas–Rachford, Peaceman–Rachford & Cycling Counterexample -/

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Douglas–Rachford splitting operator `T_DR(z) = z + J_B(2 J_A z - z) - J_A z = ½(I + R_B ∘ R_A)`. -/
def drOp (JA JB : E → E) (z : E) : E :=
  z + JB ((2 : ℝ) • JA z - z) - JA z

/-- Peaceman–Rachford splitting operator `T_PR(z) = R_B (R_A z)`. -/
def prOp (JA JB : E → E) (z : E) : E :=
  reflOp JB (reflOp JA z)

lemma drOp_eq_avg_prOp (JA JB : E → E) (z : E) :
    drOp JA JB z = (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • prOp JA JB z := by
  simp only [drOp, prOp, reflOp]
  module

/-- Krasnosel'skii–Mann iteration: Fejér monotonicity, non-increasing residuals, summability,
`O(1/T)` last-iterate rate, cycling counterexample for unaveraged `R x = -x` vs. `α = 1/2`
1-step convergence, Douglas–Rachford fixed-point characterization & `O(1/T)` shadow-gap /
dual-sum residual decay, and Lions–Mercier linear convergence of Peaceman–Rachford and
Douglas–Rachford under strong monotonicity + Lipschitz continuity (`μ ≤ L`). -/
theorem krasnoselskii_mann_and_douglas_rachford :
    -- (1) Krasnosel'skii–Mann convergence for any non-expansive T and α ∈ (0, 1)
    (∀ (T : E → E) (α : ℝ) (x : ℕ → E) (xstar : E),
      IsNonexpansive T → 0 < α → α < 1 → T xstar = xstar →
      (∀ t, x (t + 1) = (1 - α) • x t + α • T (x t)) →
        (∀ t, ‖x (t + 1) - xstar‖ ^ 2 ≤
          ‖x t - xstar‖ ^ 2 - α * (1 - α) * ‖T (x t) - x t‖ ^ 2) ∧
        (∀ t, ‖T (x (t + 1)) - x (t + 1)‖ ≤ ‖T (x t) - x t‖) ∧
        (∀ N, ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 ≤
          ‖x 0 - xstar‖ ^ 2 / (α * (1 - α))) ∧
        (∀ N : ℕ, 1 ≤ N →
          ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
            ‖x 0 - xstar‖ ^ 2 / (α * (1 - α) * (N : ℝ))) ∧
        Tendsto (fun t => ‖T (x t) - x t‖) atTop (nhds 0)) ∧
    -- (2) Cycling counterexample: unaveraged α = 1 reflection R x = -x vs. α = 1/2 1-step hit
    (∀ (x0 : E), x0 ≠ 0 →
      let R : E → E := fun x => -x
      IsNonexpansive R ∧ R 0 = 0 ∧
      (∀ t, ‖R^[t + 1] x0 - R^[t] x0‖ = 2 * ‖x0‖) ∧
      ((1 - (1 / 2 : ℝ)) • x0 + (1 / 2 : ℝ) • R x0 = 0)) ∧
    -- (3) Douglas–Rachford fixed-point characterization & O(1/T) shadow-gap / dual-sum decay
    (∀ (γ : ℝ) (A B : E → E → Prop) (JA JB : E → E) (z : ℕ → E) (zstar : E),
      0 < γ → IsMonotoneSet A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
      (∀ t, z (t + 1) = drOp JA JB (z t)) →
        (∀ w : E, drOp JA JB w = w ↔ B (JA w) (-(γ⁻¹ • (w - JA w)))) ∧
        (∃ u : E, A (JA zstar) u ∧ B (JA zstar) (-u)) ∧
        prOp JA JB zstar = zstar ∧
        (∀ x u : E, A x u → B x (-u) → drOp JA JB (x + γ • u) = x + γ • u) ∧
        (∀ N : ℕ, 1 ≤ N →
          let xN := JA (z (N - 1))
          let yN := JB ((2 : ℝ) • xN - z (N - 1))
          let uN := γ⁻¹ • (z (N - 1) - xN)
          let vN := γ⁻¹ • ((2 : ℝ) • xN - z (N - 1) - yN)
          A xN uN ∧ B yN vN ∧
          ‖yN - xN‖ ^ 2 ≤ 4 * ‖z 0 - zstar‖ ^ 2 / (N : ℝ) ∧
          uN + vN = γ⁻¹ • (xN - yN)) ∧
        Tendsto (fun t =>
          ‖JB ((2 : ℝ) • JA (z t) - z t) - JA (z t)‖) atTop (nhds 0)) ∧
    -- (4) Lions–Mercier linear convergence of Peaceman–Rachford & Douglas–Rachford
    (∀ (γ μ L : ℝ) (A B : E → E → Prop) (JA JB : E → E) (zstar : E),
      0 < γ → 0 < μ → μ ≤ L →
      IsStronglyMonotoneSet μ A → IsLipschitzSet L A → IsMonotoneSet B →
      IsScaledResolvent γ A JA → IsScaledResolvent γ B JB →
      drOp JA JB zstar = zstar →
        let ρPR := Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2)
        let ρDR := (1 + ρPR) / 2
        0 ≤ ρPR ∧ ρPR < 1 ∧ ρDR < 1 ∧
        (∀ x y : E, ‖prOp JA JB x - prOp JA JB y‖ ≤ ρPR * ‖x - y‖) ∧
        (∀ x y : E, ‖drOp JA JB x - drOp JA JB y‖ ≤ ρDR * ‖x - y‖) ∧
        (∀ (z0 : E) (t : ℕ),
          ‖(prOp JA JB)^[t] z0 - zstar‖ ≤ ρPR ^ t * ‖z0 - zstar‖ ∧
          ‖(drOp JA JB)^[t] z0 - zstar‖ ≤ ρDR ^ t * ‖z0 - zstar‖)) := by
  have hkm : ∀ (T : E → E) (α : ℝ) (x : ℕ → E) (xstar : E),
      IsNonexpansive T → 0 < α → α < 1 → T xstar = xstar →
      (∀ t, x (t + 1) = (1 - α) • x t + α • T (x t)) →
        (∀ t, ‖x (t + 1) - xstar‖ ^ 2 ≤
          ‖x t - xstar‖ ^ 2 - α * (1 - α) * ‖T (x t) - x t‖ ^ 2) ∧
        (∀ t, ‖T (x (t + 1)) - x (t + 1)‖ ≤ ‖T (x t) - x t‖) ∧
        (∀ N, ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 ≤
          ‖x 0 - xstar‖ ^ 2 / (α * (1 - α))) ∧
        (∀ N : ℕ, 1 ≤ N →
          ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
            ‖x 0 - xstar‖ ^ 2 / (α * (1 - α) * (N : ℝ))) ∧
        Tendsto (fun t => ‖T (x t) - x t‖) atTop (nhds 0) := by
    intro T α x xstar hT hα0 hα1 hfix hstep
    have hα_prod : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
    have hfejer : ∀ t, ‖x (t + 1) - xstar‖ ^ 2 ≤
        ‖x t - xstar‖ ^ 2 - α * (1 - α) * ‖T (x t) - x t‖ ^ 2 := by
      intro t
      have hdiff : x (t + 1) - xstar = (1 - α) • (x t - xstar) + α • (T (x t) - xstar) := by
        rw [hstep t]; module
      rw [hdiff, norm_convex_comb_sq]
      have hne : ‖T (x t) - xstar‖ ^ 2 ≤ ‖x t - xstar‖ ^ 2 := by
        have := hT (x t) xstar
        rw [hfix] at this
        nlinarith [norm_nonneg (T (x t) - xstar), norm_nonneg (x t - xstar)]
      have hres_eq : ‖(x t - xstar) - (T (x t) - xstar)‖ = ‖T (x t) - x t‖ := by
        have : (x t - xstar) - (T (x t) - xstar) = -(T (x t) - x t) := by abel
        rw [this, norm_neg]
      rw [hres_eq]
      nlinarith
    have hres_mono : ∀ t, ‖T (x (t + 1)) - x (t + 1)‖ ≤ ‖T (x t) - x t‖ := by
      intro t
      have heq : T (x (t + 1)) - x (t + 1) =
          (T (x (t + 1)) - T (x t)) + (1 - α) • (T (x t) - x t) := by
        rw [hstep t]; module
      have hdx : x (t + 1) - x t = α • (T (x t) - x t) := by
        rw [hstep t]; module
      calc ‖T (x (t + 1)) - x (t + 1)‖
          ≤ ‖T (x (t + 1)) - T (x t)‖ + ‖(1 - α) • (T (x t) - x t)‖ := by
            rw [heq]; exact norm_add_le _ _
        _ ≤ ‖x (t + 1) - x t‖ + (1 - α) * ‖T (x t) - x t‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - α)]
            linarith [hT (x (t + 1)) (x t)]
        _ = α * ‖T (x t) - x t‖ + (1 - α) * ‖T (x t) - x t‖ := by
            rw [hdx, norm_smul, Real.norm_of_nonneg hα0.le]
        _ = ‖T (x t) - x t‖ := by ring
    have hres_anti : ∀ i j, i ≤ j → ‖T (x j) - x j‖ ≤ ‖T (x i) - x i‖ := by
      intro i j hij
      induction j with
      | zero =>
        have : i = 0 := Nat.eq_zero_of_le_zero hij
        subst this; exact le_rfl
      | succ j ih =>
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (hres_mono j).trans (ih (Nat.lt_succ_iff.mp hlt))
    have hsum : ∀ N, ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 ≤
        ‖x 0 - xstar‖ ^ 2 / (α * (1 - α)) := by
      intro N
      have htelescope : ∀ n,
          α * (1 - α) * ∑ t ∈ Finset.range n, ‖T (x t) - x t‖ ^ 2 ≤
            ‖x 0 - xstar‖ ^ 2 - ‖x n - xstar‖ ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add]
          linarith [hfejer n]
      rw [le_div_iff₀ hα_prod]
      linarith [htelescope N, sq_nonneg ‖x N - xstar‖]
    have hlast : ∀ N : ℕ, 1 ≤ N →
        ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
          ‖x 0 - xstar‖ ^ 2 / (α * (1 - α) * (N : ℝ)) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlb : (N : ℝ) * ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 ≤
          ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 := by
        calc (N : ℝ) * ‖T (x (N - 1)) - x (N - 1)‖ ^ 2
            = ∑ _t ∈ Finset.range N, ‖T (x (N - 1)) - x (N - 1)‖ ^ 2 := by simp
          _ ≤ ∑ t ∈ Finset.range N, ‖T (x t) - x t‖ ^ 2 := by
              refine Finset.sum_le_sum fun t ht => ?_
              have hle : t ≤ N - 1 := by
                have := Finset.mem_range.mp ht; omega
              have hrm := hres_anti t (N - 1) hle
              nlinarith [norm_nonneg (T (x (N - 1)) - x (N - 1)), norm_nonneg (T (x t) - x t)]
      rw [le_div_iff₀ (mul_pos hα_prod hNpos)]
      have hs := hsum N
      rw [le_div_iff₀ hα_prod] at hs
      nlinarith
    have htend_sq : Tendsto (fun t => ‖T (x t) - x t‖ ^ 2) atTop (nhds 0) :=
      tendsto_zero_of_sum_range_le (fun _ => sq_nonneg _) hsum
    have htend : Tendsto (fun t => ‖T (x t) - x t‖) atTop (nhds 0) := by
      have h := htend_sq.sqrt
      rw [Real.sqrt_zero] at h
      exact h.congr fun t => Real.sqrt_sq (norm_nonneg _)
    exact ⟨hfejer, hres_mono, hsum, hlast, htend⟩
  have hres_uniq : ∀ (γ : ℝ) (M : E → E → Prop) (JM : E → E) (x y u : E),
      0 < γ → IsMonotoneSet M → IsScaledResolvent γ M JM →
      M x u → y = x + γ • u → JM y = x := by
    intro γ M JM x y u hγ hM hJM hMx hy
    have h0 := hM x u (JM y) (γ⁻¹ • (y - JM y)) hMx (hJM y)
    have hd : y - JM y = (x - JM y) + γ • u := by rw [hy]; abel
    rw [hd, smul_add, inv_smul_smul₀ hγ.ne'] at h0
    have hsub : u - (γ⁻¹ • (x - JM y) + u) = -(γ⁻¹ • (x - JM y)) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
    have hsq : ‖x - JM y‖ ^ 2 ≤ 0 := by nlinarith [inv_pos.mpr hγ]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - JM y)]))).symm
  refine ⟨hkm, ?_, ?_, ?_⟩
  · -- (2) Cycling counterexample
    intro x0 _hx0
    refine ⟨fun x y => by rw [show -x - -y = -(x - y) by abel, norm_neg],
      neg_zero, fun t => ?_, by module⟩
    have hiter : ∀ n : ℕ, (fun x : E => -x)^[n] x0 = (-1 : ℝ) ^ n • x0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ]
        simp
    rw [hiter (t + 1), hiter t]
    have hdiff : (-1 : ℝ) ^ (t + 1) • x0 - (-1 : ℝ) ^ t • x0 =
        ((-1 : ℝ) ^ t * (-2)) • x0 := by rw [pow_succ]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · -- (3) Douglas–Rachford
    intro γ A B JA JB z zstar hγ hA hB hJA hJB hfix hstep
    have ⟨_, hres_fn, _, _, _, _⟩ := firm_nonexpansive_and_minty_moreau (E := E)
    have hRA_ne : IsNonexpansive (reflOp JA) := (hres_fn γ A JA hγ hA hJA).2.1
    have hRB_ne : IsNonexpansive (reflOp JB) := (hres_fn γ B JB hγ hB hJB).2.1
    have hPR_ne : IsNonexpansive (prOp JA JB) := fun x y =>
      (hRB_ne (reflOp JA x) (reflOp JA y)).trans (hRA_ne x y)
    have hPR_fix : prOp JA JB zstar = zstar := by
      have heq := drOp_eq_avg_prOp JA JB zstar
      rw [hfix] at heq
      have hsub : (1 / 2 : ℝ) • (prOp JA JB zstar - zstar) = 0 := by
        have h1 : (1 / 2 : ℝ) • prOp JA JB zstar - (1 / 2 : ℝ) • zstar = 0 := by
          have := congrArg (fun v => v - (1 / 2 : ℝ) • zstar) heq
          simp only [add_sub_cancel_left] at this
          rw [← this]; module
        rwa [smul_sub]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
    have hfix_iff : ∀ w : E, drOp JA JB w = w ↔ B (JA w) (-(γ⁻¹ • (w - JA w))) := by
      intro w
      constructor
      · intro hw
        have hJB_eq : JB ((2 : ℝ) • JA w - w) = JA w := by
          have h1 : JB ((2 : ℝ) • JA w - w) - JA w = 0 := by
            have := congrArg (fun v => v - w) hw
            simp only [drOp, sub_self] at this
            rw [← this]; abel
          exact sub_eq_zero.mp h1
        have hb := hJB ((2 : ℝ) • JA w - w)
        rw [hJB_eq] at hb
        have hneg : γ⁻¹ • ((2 : ℝ) • JA w - w - JA w) = -(γ⁻¹ • (w - JA w)) := by
          rw [← smul_neg]; congr 1; module
        rwa [hneg] at hb
      · intro hBw
        have hJB_eq : JB ((2 : ℝ) • JA w - w) = JA w :=
          hres_uniq γ B JB (JA w) ((2 : ℝ) • JA w - w) (-(γ⁻¹ • (w - JA w))) hγ hB hJB hBw
            (by rw [smul_neg, smul_inv_smul₀ hγ.ne']; module)
        simp only [drOp, hJB_eq]
        abel
    have hkm_dr := hkm (prOp JA JB) (1 / 2 : ℝ) z zstar hPR_ne (by norm_num) (by norm_num) hPR_fix
      (fun t => by rw [hstep t, drOp_eq_avg_prOp]; norm_num)
    have hres_rel : ∀ w : E,
        prOp JA JB w - w = (2 : ℝ) • (JB ((2 : ℝ) • JA w - w) - JA w) := by
      intro w; simp [prOp, reflOp]; module
    refine ⟨hfix_iff, ⟨γ⁻¹ • (zstar - JA zstar), hJA zstar, (hfix_iff zstar).mp hfix⟩, hPR_fix,
      ?_, ?_, ?_⟩
    · intro x u hAx hBu
      have hJA_eq : JA (x + γ • u) = x := hres_uniq γ A JA x (x + γ • u) u hγ hA hJA hAx rfl
      have hJB_eq : JB ((2 : ℝ) • x - (x + γ • u)) = x :=
        hres_uniq γ B JB x ((2 : ℝ) • x - (x + γ • u)) (-u) hγ hB hJB hBu (by module)
      simp only [drOp, hJA_eq, hJB_eq]; abel
    · intro N hN
      refine ⟨hJA _, hJB _, ?_, ?_⟩
      · have hl := hkm_dr.2.2.2.1 N hN
        have hnorm : ‖prOp JA JB (z (N - 1)) - z (N - 1)‖ ^ 2 =
            4 * ‖JB ((2 : ℝ) • JA (z (N - 1)) - z (N - 1)) - JA (z (N - 1))‖ ^ 2 := by
          rw [hres_rel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
          norm_num
        rw [hnorm] at hl
        have hq : (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by norm_num
        rw [hq] at hl
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ hNpos]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 / 4) * (N : ℝ))] at hl
        nlinarith [sq_nonneg ‖z 0 - zstar‖]
      · rw [← smul_add]; congr 1; module
    · have h := hkm_dr.2.2.2.2
      have hscale : (fun t => ‖JB ((2 : ℝ) • JA (z t) - z t) - JA (z t)‖) =
          fun t => (1 / 2 : ℝ) * ‖prOp JA JB (z t) - z t‖ := by
        funext t
        rw [hres_rel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hscale]
      simpa using h.const_mul (1 / 2 : ℝ)
  · -- (4) Lions–Mercier linear convergence
    intro γ μ L A B JA JB zstar hγ hμ hμL hA_sm hA_lip hB hJA hJB hfix
    have hL : 0 ≤ L := le_trans hμ.le hμL
    have ⟨_, hres_fn, _, _, _, _⟩ := firm_nonexpansive_and_minty_moreau (E := E)
    have hRB_ne : IsNonexpansive (reflOp JB) := (hres_fn γ B JB hγ hB hJB).2.1
    have hdenom : 0 < (1 + γ * L) ^ 2 := by positivity
    have hratio_le_one : 4 * γ * μ / (1 + γ * L) ^ 2 ≤ 1 := by
      rw [div_le_one hdenom]
      nlinarith [sq_nonneg (1 - γ * L)]
    have hRA_contr : ∀ x y : E,
        ‖reflOp JA x - reflOp JA y‖ ≤
          Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) * ‖x - y‖ := by
      intro x y
      set a := JA x; set b := JA y
      set u := γ⁻¹ • (x - a); set v := γ⁻¹ • (y - b)
      have hxy : x - y = (a - b) + γ • (u - v) := by
        simp only [u, v, ← smul_sub, smul_inv_smul₀ hγ.ne']; abel
      have hRxy : reflOp JA x - reflOp JA y = (a - b) - γ • (u - v) := by
        simp only [reflOp, u, v, ← smul_sub, smul_inv_smul₀ hγ.ne']; module
      have hsum_sq : ‖x - y‖ ^ 2 =
          ‖a - b‖ ^ 2 + 2 * γ * inner ℝ (a - b) (u - v) + γ ^ 2 * ‖u - v‖ ^ 2 := by
        rw [hxy, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
          mul_pow]; ring
      have hdiff_sq : ‖reflOp JA x - reflOp JA y‖ ^ 2 =
          ‖a - b‖ ^ 2 - 2 * γ * inner ℝ (a - b) (u - v) + γ ^ 2 * ‖u - v‖ ^ 2 := by
        rw [hRxy, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hγ.le,
          mul_pow]; ring
      have hsm := hA_sm a u b v (hJA x) (hJA y)
      have hlip := hA_lip a u b v (hJA x) (hJA y)
      have hbound_xy : ‖x - y‖ ≤ (1 + γ * L) * ‖a - b‖ := by
        calc ‖x - y‖ ≤ ‖a - b‖ + ‖γ • (u - v)‖ := by rw [hxy]; exact norm_add_le _ _
          _ = ‖a - b‖ + γ * ‖u - v‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
          _ ≤ ‖a - b‖ + γ * (L * ‖a - b‖) := by nlinarith [hγ, hlip]
          _ = (1 + γ * L) * ‖a - b‖ := by ring
      have hbound_sq : ‖x - y‖ ^ 2 ≤ (1 + γ * L) ^ 2 * ‖a - b‖ ^ 2 := by
        have h1gL : 0 ≤ 1 + γ * L := by positivity
        calc ‖x - y‖ ^ 2 ≤ ((1 + γ * L) * ‖a - b‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hbound_xy 2
          _ = (1 + γ * L) ^ 2 * ‖a - b‖ ^ 2 := by ring
      have hR_sq : ‖reflOp JA x - reflOp JA y‖ ^ 2 ≤
          (1 - 4 * γ * μ / (1 + γ * L) ^ 2) * ‖x - y‖ ^ 2 := by
        have hstep1 : ‖reflOp JA x - reflOp JA y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - 4 * γ * μ * ‖a - b‖ ^ 2 := by
          nlinarith [hγ, hsm]
        have hstep2 : ‖x - y‖ ^ 2 / (1 + γ * L) ^ 2 ≤ ‖a - b‖ ^ 2 := by
          rw [div_le_iff₀ hdenom]; linarith
        have hmul : 4 * γ * μ * (‖x - y‖ ^ 2 / (1 + γ * L) ^ 2) ≤ 4 * γ * μ * ‖a - b‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
        have hrew : 4 * γ * μ / (1 + γ * L) ^ 2 * ‖x - y‖ ^ 2 =
            4 * γ * μ * (‖x - y‖ ^ 2 / (1 + γ * L) ^ 2) := by ring
        linarith
      have hnn : 0 ≤ 1 - 4 * γ * μ / (1 + γ * L) ^ 2 := sub_nonneg.mpr hratio_le_one
      have hs := Real.sqrt_le_sqrt hR_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hnn, Real.sqrt_sq (norm_nonneg _)] at hs
    have hPR_contr : ∀ x y : E,
        ‖prOp JA JB x - prOp JA JB y‖ ≤
          Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) * ‖x - y‖ :=
      fun x y => (hRB_ne (reflOp JA x) (reflOp JA y)).trans (hRA_contr x y)
    have hDR_contr : ∀ x y : E,
        ‖drOp JA JB x - drOp JA JB y‖ ≤
          ((1 + Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2)) / 2) * ‖x - y‖ := by
      intro x y
      have heq : drOp JA JB x - drOp JA JB y =
          (1 / 2 : ℝ) • (x - y) + (1 / 2 : ℝ) • (prOp JA JB x - prOp JA JB y) := by
        rw [drOp_eq_avg_prOp, drOp_eq_avg_prOp]; module
      calc ‖drOp JA JB x - drOp JA JB y‖
          ≤ ‖(1 / 2 : ℝ) • (x - y)‖ + ‖(1 / 2 : ℝ) • (prOp JA JB x - prOp JA JB y)‖ := by
            rw [heq]; exact norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x - y‖ + (1 / 2 : ℝ) * ‖prOp JA JB x - prOp JA JB y‖ := by
            simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 / 2 : ℝ) * ‖x - y‖ +
            (1 / 2 : ℝ) * (Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) * ‖x - y‖) := by
            linarith [hPR_contr x y]
        _ = ((1 + Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2)) / 2) * ‖x - y‖ := by ring
    have hPR_fix : prOp JA JB zstar = zstar := by
      have heq := drOp_eq_avg_prOp JA JB zstar
      rw [hfix] at heq
      have hsub : (1 / 2 : ℝ) • (prOp JA JB zstar - zstar) = 0 := by
        have h1 : (1 / 2 : ℝ) • prOp JA JB zstar - (1 / 2 : ℝ) • zstar = 0 := by
          have := congrArg (fun v => v - (1 / 2 : ℝ) • zstar) heq
          simp only [add_sub_cancel_left] at this
          rw [← this]; module
        rwa [smul_sub]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
    have hρPR_lt : Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) < 1 := by
      have hpos : 0 < 4 * γ * μ / (1 + γ * L) ^ 2 := by positivity
      calc Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (sub_nonneg.mpr hratio_le_one) (by linarith)
        _ = 1 := Real.sqrt_one
    have hρPR_nn : 0 ≤ Real.sqrt (1 - 4 * γ * μ / (1 + γ * L) ^ 2) := Real.sqrt_nonneg _
    have hiter : ∀ (S : E → E) (ρ : ℝ), 0 ≤ ρ → S zstar = zstar →
        (∀ x y, ‖S x - S y‖ ≤ ρ * ‖x - y‖) →
        ∀ z0 t, ‖S^[t] z0 - zstar‖ ≤ ρ ^ t * ‖z0 - zstar‖ := by
      intro S ρ hρ hSfix hS z0 t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        have h1 := hS (S^[t] z0) zstar
        rw [hSfix] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ih hρ)
    exact ⟨hρPR_nn, hρPR_lt, by linarith, hPR_contr, hDR_contr,
      fun z0 t => ⟨hiter _ _ hρPR_nn hPR_fix hPR_contr z0 t,
        hiter _ _ (by linarith) hfix hDR_contr z0 t⟩⟩

end Splitting

/-! ### 3. Boyd et al. (2011) Two-Block ADMM Exact Lyapunov Descent & `O(1/T)` Ergodic Rate -/

section ADMM

variable {E₁ E₂ F : Type*}
  [AddCommGroup E₁] [Module ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Minimizing a convex function plus an augmented-Lagrangian quadratic term `⟪y, M u⟫ + (ρ/2)‖M u - d‖²`
implies the exact adjoint-free first-order optimality inequality. -/
theorem admm_optimality_of_argmin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (M : E →ₗ[ℝ] F) (y d : F) (ρ : ℝ) (u : E)
    (hconv : IsConvexFun f) (hρ : 0 ≤ ρ)
    (hmin : ∀ w : E,
      f u + inner ℝ y (M u) + (ρ / 2) * ‖M u - d‖ ^ 2 ≤
        f w + inner ℝ y (M w) + (ρ / 2) * ‖M w - d‖ ^ 2) :
    ∀ w : E, f u - f w ≤ -inner ℝ (y + ρ • (M u - d)) (M (u - w)) := by
  intro w
  by_contra hnot
  push_neg at hnot
  set δ : ℝ := f u - f w + inner ℝ (y + ρ • (M u - d)) (M (u - w))
  have hδ : 0 < δ := by linarith
  set C : ℝ := ρ * ‖M (w - u)‖ ^ 2 + 1
  have hC : 0 < C := by positivity
  set t : ℝ := min 1 (δ / C)
  have ht0 : 0 < t := lt_min one_pos (div_pos hδ hC)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htC : t * C ≤ δ := by
    calc t * C ≤ (δ / C) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC.le
      _ = δ := div_mul_cancel₀ δ hC.ne'
  set wt : E := (1 - t) • u + t • w
  have hMwt : M wt - d = (M u - d) + t • M (w - u) := by
    simp only [wt, map_add, map_smul, map_sub]; module
  have hMwt_y : inner ℝ y (M wt) = inner ℝ y (M u) + t * inner ℝ y (M (w - u)) := by
    simp only [wt, map_add, map_smul, map_sub, inner_add_right, real_inner_smul_right,
      inner_sub_right]
    ring
  have hnorm_wt : ‖M wt - d‖ ^ 2 =
      ‖M u - d‖ ^ 2 + 2 * t * inner ℝ (M u - d) (M (w - u)) + t ^ 2 * ‖M (w - u)‖ ^ 2 := by
    rw [hMwt, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le,
      mul_pow]
    ring
  have hneg : inner ℝ (y + ρ • (M u - d)) (M (u - w)) =
      -(inner ℝ y (M (w - u)) + ρ * inner ℝ (M u - d) (M (w - u))) := by
    have hmw : M (u - w) = -M (w - u) := by simp [map_sub]
    rw [hmw, inner_neg_right, inner_add_left, real_inner_smul_left]
  have hcv := hconv u w t ht0.le ht1
  have hm := hmin wt
  rw [hMwt_y, hnorm_wt] at hm
  have hkey : t * δ ≤ (t ^ 2 * ρ / 2) * ‖M (w - u)‖ ^ 2 := by
    dsimp only [δ, wt] at hm ⊢; rw [hneg]; linarith
  have hstep : δ ≤ (t * ρ / 2) * ‖M (w - u)‖ ^ 2 :=
    le_of_mul_le_mul_left (by linarith : t * δ ≤ t * ((t * ρ / 2) * ‖M (w - u)‖ ^ 2)) ht0
  have hlt : (t * ρ / 2) * ‖M (w - u)‖ ^ 2 < t * C := by
    dsimp only [C]; nlinarith [ht0, hρ, mul_nonneg hρ (sq_nonneg ‖M (w - u)‖)]
  linarith

/-- Boyd et al. (2011) & He–Yuan (2012) two-block ADMM theorem: exact Lyapunov decrease,
summable primal & dual residuals (`r_k → 0, s_k → 0`), `O(1/T)` min residual, exact `O(1/T)`
ergodic Lagrangian gap, `O(1/T)` ergodic primal feasibility, and two-sided `O(1/T)` ergodic
objective gap — in arbitrary real inner product spaces with zero hidden constants. -/
theorem admm_exact_descent_and_ergodic_rate
    (A : E₁ →ₗ[ℝ] F) (B : E₂ →ₗ[ℝ] F) (c : F)
    (f : E₁ → ℝ) (g : E₂ → ℝ) (ρ : ℝ)
    (xstar : E₁) (zstar : E₂) (ystar : F)
    (x : ℕ → E₁) (z : ℕ → E₂) (y : ℕ → F)
    (hρ : 0 < ρ)
    (hf : IsConvexFun f) (hg : IsConvexFun g)
    (hfeas_star : A xstar + B zstar = c)
    (hX_star : ∀ u : E₁, f xstar - f u ≤ -inner ℝ ystar (A (xstar - u)))
    (hZ_star : ∀ v : E₂, g zstar - g v ≤ -inner ℝ ystar (B (zstar - v)))
    (hXopt : ∀ k u, f (x (k + 1)) - f u ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z k) - c)) (A (x (k + 1) - u)))
    (hZopt : ∀ k v, g (z (k + 1)) - g v ≤
      -inner ℝ (y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) (B (z (k + 1) - v)))
    (hYupd : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)) :
    let r : ℕ → F := fun k => A (x k) + B (z k) - c
    let s : ℕ → F := fun k => ρ • B (z (k + 1) - z k)
    let V : F → ℕ → ℝ := fun yref k => ρ⁻¹ * ‖y k - yref‖ ^ 2 + ρ * ‖B (z k - zstar)‖ ^ 2
    -- (1) Exact Boyd et al. Lyapunov descent for all k ≥ 1
    (∀ k : ℕ, V ystar (k + 2) ≤
      V ystar (k + 1) - ρ * ‖r (k + 2)‖ ^ 2 - ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ∧
    -- (2) Summability, O(1/T) min residual & convergence r_k → 0, s_k → 0
    (∀ T : ℕ, ∑ k ∈ Finset.range T,
      (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ≤ V ystar 1) ∧
    (∀ T : ℕ, 1 ≤ T → ∃ k < T,
      ‖r (k + 2)‖ ^ 2 + ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤ V ystar 1 / (ρ * (T : ℝ))) ∧
    Tendsto (fun k => ‖r k‖) atTop (nhds 0) ∧
    Tendsto (fun k => ‖s k‖) atTop (nhds 0) ∧
    -- (3) Exact He–Yuan (2012) O(1/T) ergodic Lagrangian gap, feasibility & objective gap
    (∀ T : ℕ, 1 ≤ T →
      let xbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)
      let zbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)
      let rbar := A xbar + B zbar - c
      let gap := f xbar + g zbar - (f xstar + g zstar)
      let Cfeas := ρ⁻¹ * (‖y 1 - ystar‖ + 1) ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2
      (0 ≤ gap + inner ℝ ystar rbar ∧ gap + inner ℝ ystar rbar ≤ V ystar 1 / (2 * (T : ℝ))) ∧
      ‖rbar‖ ≤ Cfeas / (2 * (T : ℝ)) ∧
      gap ≤ (ρ⁻¹ * ‖y 1‖ ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2) / (2 * (T : ℝ)) ∧
      -(‖ystar‖ * (Cfeas / (2 * (T : ℝ)))) ≤ gap) := by
  intro r s V
  have hZopt' : ∀ k v, g (z (k + 1)) - g v ≤ -inner ℝ (y (k + 1)) (B (z (k + 1) - v)) := by
    intro k v; rw [hYupd k]; exact hZopt k v
  have hsaddle_lb : ∀ u v,
      0 ≤ f u + g v - (f xstar + g zstar) + inner ℝ ystar (A u + B v - c) := by
    intro u v
    have hx := hX_star u
    have hz := hZ_star v
    have hsum : A (xstar - u) + B (zstar - v) = -(A u + B v - c) := by
      simp only [map_sub]; rw [← hfeas_star]; abel
    have hadd : inner ℝ ystar (A (xstar - u)) + inner ℝ ystar (B (zstar - v)) =
        -inner ℝ ystar (A u + B v - c) := by
      rw [← inner_add_right, hsum, inner_neg_right]
    linarith
  have hcross : ∀ k : ℕ, ρ * inner ℝ (B (z (k + 2) - z (k + 1))) (r (k + 2)) ≤ 0 := by
    intro k
    have h1 := hZopt' (k + 1) (z (k + 1))
    have h2 := hZopt' k (z (k + 2))
    have hneg : B (z (k + 1) - z (k + 2)) = -B (z (k + 2) - z (k + 1)) := by simp [map_sub]
    rw [hneg, inner_neg_right] at h2
    have hdy : y (k + 2) - y (k + 1) = ρ • r (k + 2) := by rw [hYupd (k + 1)]; abel
    have h3 : inner ℝ (y (k + 2) - y (k + 1)) (B (z (k + 2) - z (k + 1))) ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [hdy, real_inner_smul_left, real_inner_comm] at h3
    exact h3
  have hmaster : ∀ (yref : F) (k : ℕ),
      2 * (f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2))) ≤
        V yref (k + 1) - V yref (k + 2) -
          ρ * ‖r (k + 2)‖ ^ 2 - ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 := by
    intro yref k
    have hcoeff : y (k + 1) + ρ • (A (x (k + 2)) + B (z (k + 1)) - c) =
        y (k + 2) - ρ • B (z (k + 2) - z (k + 1)) := by
      rw [hYupd (k + 1)]
      simp only [map_sub, smul_sub]
      module
    have hx := hXopt (k + 1) xstar
    rw [hcoeff] at hx
    have hz := hZopt' (k + 1) zstar
    have hres_decomp : A (x (k + 2) - xstar) + B (z (k + 2) - zstar) = r (k + 2) := by
      simp only [r, map_sub]; rw [← hfeas_star]; abel
    have hA_eq : A (x (k + 2) - xstar) = r (k + 2) - B (z (k + 2) - zstar) := by
      rw [← hres_decomp]; abel
    have hub : f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2)) ≤
        -inner ℝ (y (k + 2) - yref) (r (k + 2)) +
          ρ * inner ℝ (B (z (k + 2) - z (k + 1))) (r (k + 2)) -
          ρ * inner ℝ (B (z (k + 2) - z (k + 1))) (B (z (k + 2) - zstar)) := by
      rw [inner_sub_left, real_inner_smul_left, hA_eq, inner_sub_right, inner_sub_right] at hx
      rw [inner_sub_left]
      have hiy : inner ℝ (y (k + 2)) (r (k + 2)) =
          inner ℝ (y (k + 2)) (r (k + 2) - B (z (k + 2) - zstar)) +
          inner ℝ (y (k + 2)) (B (z (k + 2) - zstar)) := by
        rw [← inner_add_right]; congr 1; abel
      change f (x (k + 2)) - f xstar ≤ _ at hx
      change g (z (k + 2)) - g zstar ≤ _ at hz
      simp only [r, inner_sub_right] at hx hz hiy ⊢
      linarith
    have hterm1 : -(2 * inner ℝ (y (k + 2) - yref) (r (k + 2))) =
        ρ⁻¹ * ‖y (k + 1) - yref‖ ^ 2 - ρ⁻¹ * ‖y (k + 2) - yref‖ ^ 2 - ρ * ‖r (k + 2)‖ ^ 2 := by
      have hdiff : (y (k + 2) - yref) - (y (k + 1) - yref) = ρ • r (k + 2) := by
        rw [hYupd (k + 1)]; abel
      have hid := sq_sub_sq_sub_norm_sub (y (k + 1) - yref) (y (k + 2) - yref)
      rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow] at hid
      have hinv := congrArg (fun t => ρ⁻¹ * t) hid
      field_simp [hρ.ne'] at hinv ⊢
      linarith
    have hterm2 : -(2 * ρ * inner ℝ (B (z (k + 2) - z (k + 1))) (B (z (k + 2) - zstar))) =
        ρ * ‖B (z (k + 1) - zstar)‖ ^ 2 - ρ * ‖B (z (k + 2) - zstar)‖ ^ 2 -
          ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 := by
      have hdiff : B (z (k + 2) - zstar) - B (z (k + 1) - zstar) = B (z (k + 2) - z (k + 1)) := by
        simp only [map_sub]; abel
      have hid := sq_sub_sq_sub_norm_sub (B (z (k + 1) - zstar)) (B (z (k + 2) - zstar))
      rw [hdiff, real_inner_comm (B (z (k + 2) - z (k + 1))) (B (z (k + 2) - zstar))] at hid
      nlinarith
    dsimp only [V]
    linarith [hcross k]
  have hdesc : ∀ k : ℕ, V ystar (k + 2) ≤
      V ystar (k + 1) - ρ * ‖r (k + 2)‖ ^ 2 - ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 := by
    intro k
    linarith [hmaster ystar k, hsaddle_lb (x (k + 2)) (z (k + 2))]
  have hsum : ∀ T : ℕ, ∑ k ∈ Finset.range T,
      (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ≤ V ystar 1 := by
    intro T
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n,
        (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) ≤
          V ystar 1 - V ystar (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        linarith [hdesc n]
    have hVnn : 0 ≤ V ystar (T + 1) := by dsimp only [V]; positivity
    linarith [htel T]
  have hmin_res : ∀ T : ℕ, 1 ≤ T → ∃ k < T,
      ‖r (k + 2)‖ ^ 2 + ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤ V ystar 1 / (ρ * (T : ℝ)) := by
    intro T hT
    by_contra hall
    push_neg at hall
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : V ystar 1 < ∑ k ∈ Finset.range T,
        (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) := by
      calc V ystar 1 = ∑ _k ∈ Finset.range T, (V ystar 1 / (T : ℝ)) := by
              simp [mul_div_cancel₀ _ hTpos.ne']
        _ < ∑ k ∈ Finset.range T,
              (ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2) := by
              refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
              intro k hk
              have hlt := hall k (Finset.mem_range.mp hk)
              rw [div_lt_iff₀ (mul_pos hρ hTpos)] at hlt
              have hdiv : V ystar 1 / (T : ℝ) <
                  ρ * (‖r (k + 2)‖ ^ 2 + ‖B (z (k + 2) - z (k + 1))‖ ^ 2) := by
                rw [div_lt_iff₀ hTpos]; linarith
              linarith
    linarith [hsum T]
  have htend_r : Tendsto (fun k => ‖r k‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2)
        atTop (nhds 0) := tendsto_zero_of_sum_range_le (fun _ => by positivity) hsum
    have h2 : Tendsto (fun k => ‖r (k + 2)‖ ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) (by simpa using h1.const_mul ρ⁻¹)
      have : ρ * ‖r (k + 2)‖ ^ 2 ≤
          ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 := by
        linarith [show 0 ≤ ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 by positivity]
      have hm := mul_le_mul_of_nonneg_left this (inv_pos.mpr hρ).le
      rw [inv_mul_cancel_left₀ hρ.ne'] at hm
      simpa only [map_sub] using hm
    have h3 : Tendsto (fun k => ‖r (k + 2)‖) atTop (nhds 0) := by
      have hs := h2.sqrt; rw [Real.sqrt_zero] at hs
      exact hs.congr fun k => Real.sqrt_sq (norm_nonneg _)
    exact (tendsto_add_atTop_iff_nat 2).mp h3
  have htend_s : Tendsto (fun k => ‖s k‖) atTop (nhds 0) := by
    have h1 : Tendsto (fun k => ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2)
        atTop (nhds 0) := tendsto_zero_of_sum_range_le (fun _ => by positivity) hsum
    have h2 : Tendsto (fun k => ‖B (z (k + 2) - z (k + 1))‖ ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) (by simpa using h1.const_mul ρ⁻¹)
      have : ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 ≤
          ρ * ‖r (k + 2)‖ ^ 2 + ρ * ‖B (z (k + 2) - z (k + 1))‖ ^ 2 := by
        linarith [show 0 ≤ ρ * ‖r (k + 2)‖ ^ 2 by positivity]
      have hm := mul_le_mul_of_nonneg_left this (inv_pos.mpr hρ).le
      rw [inv_mul_cancel_left₀ hρ.ne'] at hm
      simpa only [map_sub] using hm
    have h3 : Tendsto (fun k => ‖B (z (k + 2) - z (k + 1))‖) atTop (nhds 0) := by
      have hs := h2.sqrt; rw [Real.sqrt_zero] at hs
      exact hs.congr fun k => Real.sqrt_sq (norm_nonneg _)
    have h4 : Tendsto (fun k => ‖s (k + 1)‖) atTop (nhds 0) := by
      have hc := h3.const_mul ρ
      rw [mul_zero] at hc
      exact hc.congr fun k => by simp only [s, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (tendsto_add_atTop_iff_nat 1).mp h4
  have hergodic_y : ∀ (yref : F) (T : ℕ), 1 ≤ T →
      f ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)) +
        g ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)) - (f xstar + g zstar) +
        inner ℝ yref (A ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)) +
          B ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)) - c) ≤
        V yref 1 / (2 * (T : ℝ)) := by
    intro yref T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have htel : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n,
        (f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2))) ≤
          V yref 1 - V yref (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hm := hmaster yref n
        have hnn : 0 ≤ ρ * ‖r (n + 2)‖ ^ 2 + ρ * ‖B (z (n + 2) - z (n + 1))‖ ^ 2 := by positivity
        linarith
    have hsum_le : ∑ k ∈ Finset.range T,
        (f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2))) ≤
          V yref 1 / 2 := by
      have hVnn : 0 ≤ V yref (T + 1) := by dsimp only [V]; positivity
      linarith [htel T]
    have hjf := convex_finset_avg hf (fun k => x (k + 2)) T hT
    have hjg := convex_finset_avg hg (fun k => z (k + 2)) T hT
    have hrbar_eq : A ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)) +
        B ((T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)) - c =
        (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, r (k + 2) := by
      simp only [r, map_smul, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, smul_sub, smul_add]
      rw [← Nat.cast_smul_eq_nsmul ℝ T c, inv_smul_smul₀ hTpos.ne']
    rw [hrbar_eq, real_inner_smul_right, inner_sum]
    have havg_eq : (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, f (x (k + 2)) +
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, g (z (k + 2)) - (f xstar + g zstar) +
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, inner ℝ yref (r (k + 2)) =
        (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
          (f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [hTpos.ne']
    have hfinal : (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
        (f (x (k + 2)) + g (z (k + 2)) - (f xstar + g zstar) + inner ℝ yref (r (k + 2))) ≤
          V yref 1 / (2 * (T : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hTpos).le
      have : (T : ℝ)⁻¹ * (V yref 1 / 2) = V yref 1 / (2 * (T : ℝ)) := by
        field_simp [hTpos.ne']
      linarith
    linarith
  refine ⟨hdesc, hsum, hmin_res, htend_r, htend_s, ?_⟩
  intro T hT
  set xbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, x (k + 2)
  set zbar := (T : ℝ)⁻¹ • ∑ k ∈ Finset.range T, z (k + 2)
  set rbar := A xbar + B zbar - c
  set gap := f xbar + g zbar - (f xstar + g zstar)
  set Cfeas := ρ⁻¹ * (‖y 1 - ystar‖ + 1) ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlag_lb : 0 ≤ gap + inner ℝ ystar rbar := hsaddle_lb xbar zbar
  have hlag_ub : gap + inner ℝ ystar rbar ≤ V ystar 1 / (2 * (T : ℝ)) := hergodic_y ystar T hT
  have hfeas : ‖rbar‖ ≤ Cfeas / (2 * (T : ℝ)) := by
    by_cases hr0 : rbar = 0
    · rw [hr0, norm_zero]; positivity
    · have hnr : 0 < ‖rbar‖ := norm_pos_iff.mpr hr0
      set yref : F := ystar + ‖rbar‖⁻¹ • rbar
      have hy := hergodic_y yref T hT
      have hiy : inner ℝ yref rbar = inner ℝ ystar rbar + ‖rbar‖ := by
        simp only [yref, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hnr.ne']
      have hynorm : ‖y 1 - yref‖ ≤ ‖y 1 - ystar‖ + 1 := by
        have hdiff : y 1 - yref = (y 1 - ystar) - ‖rbar‖⁻¹ • rbar := by simp [yref]; abel
        calc ‖y 1 - yref‖ ≤ ‖y 1 - ystar‖ + ‖‖rbar‖⁻¹ • rbar‖ := by
                rw [hdiff]; exact norm_sub_le _ _
          _ = ‖y 1 - ystar‖ + 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hnr).le, inv_mul_cancel₀ hnr.ne']
      have hVle : V yref 1 ≤ Cfeas := by
        dsimp only [V, Cfeas]
        have hsq : ‖y 1 - yref‖ ^ 2 ≤ (‖y 1 - ystar‖ + 1) ^ 2 := by
          nlinarith [norm_nonneg (y 1 - yref), norm_nonneg (y 1 - ystar)]
        nlinarith [inv_pos.mpr hρ]
      have hdiv : V yref 1 / (2 * (T : ℝ)) ≤ Cfeas / (2 * (T : ℝ)) :=
        div_le_div_of_nonneg_right hVle (by positivity)
      linarith
  have hgap_ub : gap ≤ (ρ⁻¹ * ‖y 1‖ ^ 2 + ρ * ‖B (z 1 - zstar)‖ ^ 2) / (2 * (T : ℝ)) := by
    have hy0 := hergodic_y 0 T hT
    simp only [V, sub_zero, inner_zero_left, add_zero] at hy0
    dsimp only [gap, xbar, zbar]
    linarith
  have hgap_lb : -(‖ystar‖ * (Cfeas / (2 * (T : ℝ)))) ≤ gap := by
    have hcs : inner ℝ ystar rbar ≤ ‖ystar‖ * ‖rbar‖ := real_inner_le_norm _ _
    have hm := mul_le_mul_of_nonneg_left hfeas (norm_nonneg ystar)
    linarith
  exact ⟨⟨hlag_lb, hlag_ub⟩, hfeas, hgap_ub, hgap_lb⟩

end ADMM

/-! ### 4. Concrete Witnesses -/

/-- 2D `90°`-rotation `(-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x 1), x 0]

/-- 1D soft-thresholding operator `prox_{|·|}(x) = max (x - 1) (min (x + 1) 0)`. -/
def softThresh1 (x : ℝ) : ℝ :=
  max (x - 1) (min (x + 1) 0)

/-- 1D box projection `proj_{[-1, 1]}(x) = max (-1) (min 1 x)`. -/
def clip1 (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

/-- Subdifferential of `|·|` on `ℝ`. -/
def absSubgrad (x u : ℝ) : Prop :=
  (0 < x ∧ u = 1) ∨ (x < 0 ∧ u = -1) ∨ (x = 0 ∧ u ∈ Set.Icc (-1) 1)

/-- Normal cone of `[-1, 1]` on `ℝ`. -/
def boxNormal (u x : ℝ) : Prop :=
  u ∈ Set.Icc (-1) 1 ∧ ∀ v ∈ Set.Icc (-1) 1, x * (v - u) ≤ 0

/-- Concrete witnesses exercising every pillar of `O47`:
1. 2D `90°`-rotation non-expansive operator cycling with period `4` (`‖x_{t+1} - x_t‖ = √2`)
   vs. `α = 1/2` geometric contraction `‖T_half^[t] x₀‖² = (1/2)^t`;
2. Exact 1D Minty–Moreau duality `(∂|·|)⁻¹ = N_{[-1,1]}` and `softThresh1 x + clip1 x = x`;
3. Exact 1D strongly monotone Peaceman–Rachford / Douglas–Rachford at `γ = 1/L = 1/2`
   (`ρ_PR = 0` exact 1-step hit vs. `ρ_DR = 1/2`);
4. Explicit 2-block quadratic ADMM closed-form trajectory (`f = ½x², g = ½z², x - z = 1, ρ = 1`)
   with `V k = 2 · 4^{-(k+1)}` and exact Lyapunov drop `3/32 ≥ 1/32` at `k = 1`. -/
theorem monotone_splitting_o47_witness :
    -- (1) 2D 90°-rotation cycling vs. α = 1/2 geometric contraction
    (let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let Thalf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun x => (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • rot90 x
     IsNonexpansive rot90 ∧
     (∀ t : ℕ, ‖rot90^[t + 1] x0 - rot90^[t] x0‖ = Real.sqrt 2) ∧
     (∀ t : ℕ, ‖Thalf^[t] x0‖ ^ 2 = (1 / 2 : ℝ) ^ t)) ∧
    -- (2) 1D Minty–Moreau duality: (∂|·|)⁻¹ = N_{[-1,1]} and softThresh1 + clip1 = id
    ((∀ u x : ℝ, IsInverseOp absSubgrad u x ↔ boxNormal u x) ∧
     IsMonotoneSet absSubgrad ∧
     IsResolvent absSubgrad softThresh1 ∧
     IsResolvent boxNormal clip1 ∧
     (∀ x : ℝ, softThresh1 x + clip1 x = x) ∧
     (softThresh1 (3 / 2) = 1 / 2 ∧ clip1 (3 / 2) = 1) ∧
     (softThresh1 (-1 / 2) = 0 ∧ clip1 (-1 / 2) = -1 / 2)) ∧
    -- (3) 1D strongly monotone PR / DR at γ = 1/L = 1/2
    (let A : ℝ → ℝ → Prop := fun x u => u = 2 * x
     let B : ℝ → ℝ → Prop := fun _ u => u = 0
     let JA : ℝ → ℝ := fun x => x / 2
     let JB : ℝ → ℝ := id
     IsStronglyMonotoneSet 2 A ∧ IsLipschitzSet 2 A ∧
     IsScaledResolvent (1 / 2 : ℝ) A JA ∧ IsScaledResolvent (1 / 2 : ℝ) B JB ∧
     (∀ x : ℝ, prOp JA JB x = 0) ∧
     (∀ x : ℝ, drOp JA JB x = x / 2)) ∧
    -- (4) Explicit 2-block quadratic ADMM closed-form trajectory
    (let x : ℕ → ℝ := fun k => if k = 0 then 0 else 1 / 2
     let z : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let y : ℕ → ℝ := fun k => if k = 0 then 0 else -1 / 2 + (1 / 2 : ℝ) ^ (k + 1)
     let V : ℕ → ℝ := fun k => (y k - (-1 / 2)) ^ 2 + (-(z k - (-1 / 2))) ^ 2
     (∀ k : ℕ, 1 ≤ k → V k = 2 * (1 / 4 : ℝ) ^ (k + 1)) ∧
     V 1 = 1 / 8 ∧ V 2 = 1 / 32 ∧
     V 2 ≤ V 1 - (x 2 - z 2 - 1) ^ 2 - (-(z 2 - z 1)) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 2D 90°-rotation
    intro x0 Thalf
    have hnorm_rot : ∀ x : EuclideanSpace ℝ (Fin 2), ‖rot90 x‖ = ‖x‖ := by
      intro x
      have hsq : ‖rot90 x‖ ^ 2 = ‖x‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, rot90]; ring
      nlinarith [norm_nonneg (rot90 x), norm_nonneg x]
    have hlin_rot : ∀ x y : EuclideanSpace ℝ (Fin 2), rot90 (x - y) = rot90 x - rot90 y := by
      intro x y; ext i; fin_cases i <;> simp [rot90] <;> ring
    have hne : IsNonexpansive rot90 := fun x y => by
      rw [← hlin_rot, hnorm_rot]
    have horth : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ x (rot90 x) = 0 := by
      intro x
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, rot90]
      ring
    have hdiff_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖rot90 x - x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
      intro x
      rw [norm_sub_sq_real, hnorm_rot, real_inner_comm x (rot90 x), horth]
      ring
    have hx0_sq : ‖x0‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, x0]
    have hiter_norm : ∀ t : ℕ, ‖rot90^[t] x0‖ = 1 := by
      intro t
      induction t with
      | zero => simp only [Function.iterate_zero, id_eq]; nlinarith [hx0_sq, norm_nonneg x0]
      | succ t ih => rw [Function.iterate_succ_apply', hnorm_rot, ih]
    have hThalf_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖Thalf x‖ ^ 2 = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      intro x
      simp only [Thalf]
      rw [norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hnorm_rot,
        real_inner_smul_left, real_inner_smul_right, horth]
      ring
    refine ⟨hne, fun t => ?_, fun t => ?_⟩
    · rw [Function.iterate_succ_apply']
      have hsq : ‖rot90 (rot90^[t] x0) - rot90^[t] x0‖ ^ 2 = 2 := by
        rw [hdiff_sq, hiter_norm]; norm_num
      have hsq_rt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsq_rt
    · induction t with
      | zero => simpa using hx0_sq
      | succ t ih =>
        rw [Function.iterate_succ_apply', hThalf_sq, ih, pow_succ]; ring
  · -- (2) 1D Minty–Moreau duality
    have hiff : ∀ u x : ℝ, IsInverseOp absSubgrad u x ↔ boxNormal u x := by
      intro u x
      constructor
      · rintro (⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨rfl, hu⟩)
        · exact ⟨⟨by norm_num, by norm_num⟩, fun v hv => by nlinarith [hv.2]⟩
        · exact ⟨⟨by norm_num, by norm_num⟩, fun v hv => by nlinarith [hv.1]⟩
        · exact ⟨hu, fun v _ => by simp⟩
      · rintro ⟨⟨hu1, hu2⟩, hmax⟩
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · right; left
          have h := hmax (-1) ⟨by norm_num, by norm_num⟩
          exact ⟨hx, by nlinarith⟩
        · right; right; exact ⟨rfl, ⟨hu1, hu2⟩⟩
        · left
          have h := hmax 1 ⟨by norm_num, by norm_num⟩
          exact ⟨hx, by nlinarith⟩
    have hmono : IsMonotoneSet absSubgrad := by
      intro x u y v hxu hyv
      simp only [RCLike.inner_apply, conj_trivial]
      rcases hxu with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨rfl, hu⟩ <;>
        rcases hyv with ⟨hy, rfl⟩ | ⟨hy, rfl⟩ | ⟨rfl, hv⟩
      · norm_num
      · nlinarith
      · nlinarith [hv.2]
      · nlinarith
      · norm_num
      · nlinarith [hv.1]
      · nlinarith [hu.2]
      · nlinarith [hu.1]
      · ring_nf; linarith
    have hres_st : IsResolvent absSubgrad softThresh1 := by
      intro x
      unfold absSubgrad softThresh1
      by_cases h1 : 1 < x
      · left
        have hm : min (x + 1) 0 = 0 := min_eq_right (by linarith)
        rw [hm, max_eq_left (by linarith)]
        constructor <;> linarith
      · by_cases h2 : x < -1
        · right; left
          have hm : min (x + 1) 0 = x + 1 := min_eq_left (by linarith)
          rw [hm, max_eq_right (by linarith)]
          constructor <;> linarith
        · right; right
          have hm : min (x + 1) 0 = 0 := min_eq_right (by linarith)
          rw [hm, max_eq_right (by linarith)]
          constructor <;> [ring; exact ⟨by linarith, by linarith⟩]
    have hres_cl : IsResolvent boxNormal clip1 := by
      intro x
      rw [← hiff]
      unfold IsInverseOp absSubgrad clip1
      by_cases h1 : 1 < x
      · left
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
        constructor <;> linarith
      · by_cases h2 : x < -1
        · right; left
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
          constructor <;> linarith
        · right; right
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          exact ⟨by ring, ⟨by linarith, by linarith⟩⟩
    have hdecomp : ∀ x : ℝ, softThresh1 x + clip1 x = x := by
      intro x
      have ⟨_, _, hminty, _, _, _⟩ := firm_nonexpansive_and_minty_moreau (E := ℝ)
      refine hminty absSubgrad softThresh1 clip1 hmono hres_st ?_ x
      intro z
      exact (hiff (clip1 z) (z - clip1 z)).mpr (hres_cl z)
    refine ⟨hiff, hmono, hres_st, hres_cl, hdecomp, ?_, ?_⟩
    · simp only [softThresh1, clip1]; norm_num
    · simp only [softThresh1, clip1]; norm_num
  · -- (3) 1D strongly monotone PR / DR
    intro A B JA JB
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x u y v hxu hyv
      simp only [A] at hxu hyv
      subst hxu; subst hyv
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      linarith
    · intro x u y v hxu hyv
      simp only [A] at hxu hyv
      subst hxu; subst hyv
      simp only [Real.norm_eq_abs]
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · intro x; simp only [A, JA, smul_eq_mul]; norm_num; ring
    · intro x; simp only [B, JB, id_eq, sub_self, smul_zero]
    · intro x; simp only [prOp, reflOp, JA, JB, id_eq, smul_eq_mul]; ring
    · intro x; simp only [drOp, JA, JB, id_eq, smul_eq_mul]; ring
  · -- (4) Explicit 2-block quadratic ADMM trajectory
    intro x z y V
    have hVeq : ∀ k : ℕ, 1 ≤ k → V k = 2 * (1 / 4 : ℝ) ^ (k + 1) := by
      intro k hk
      have hk0 : k ≠ 0 := by omega
      simp only [V, z, y, hk0, ite_false]
      have hsub : -1 / 2 + (1 / 2 : ℝ) ^ (k + 1) - -1 / 2 = (1 / 2 : ℝ) ^ (k + 1) := by ring
      rw [hsub, neg_sq]
      have hpow : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) := by
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num
      rw [hpow]; ring
    -- Verify via the actual general ADMM theorem!
    have hf : IsConvexFun (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) := by
      intro u v t ht0 ht1
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (u - v), mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    let idL : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let negIdL : ℝ →ₗ[ℝ] ℝ := -idL
    have hfeas_star : idL (1 / 2) + negIdL (-1 / 2) = 1 := by
      simp only [idL, negIdL, LinearMap.neg_apply, LinearMap.id_apply]; norm_num
    have hX_star : ∀ u : ℝ, (1 / 2 : ℝ) * (1 / 2) ^ 2 - (1 / 2 : ℝ) * u ^ 2 ≤
        -inner ℝ (-1 / 2 : ℝ) (idL ((1 / 2 : ℝ) - u)) := by
      intro u; simp only [idL, LinearMap.id_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u - 1 / 2)]
    have hZ_star : ∀ v : ℝ, (1 / 2 : ℝ) * (-1 / 2) ^ 2 - (1 / 2 : ℝ) * v ^ 2 ≤
        -inner ℝ (-1 / 2 : ℝ) (negIdL ((-1 / 2 : ℝ) - v)) := by
      intro v; simp only [idL, negIdL, LinearMap.neg_apply, LinearMap.id_apply,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v + 1 / 2)]
    have hadmm_X : ∀ k u, (1 / 2 : ℝ) * (x (k + 1)) ^ 2 - (1 / 2 : ℝ) * u ^ 2 ≤
        -inner ℝ (y k + (1 : ℝ) • (idL (x (k + 1)) + negIdL (z k) - 1))
          (idL (x (k + 1) - u)) := by
      intro k u
      simp only [x, z, y, Nat.succ_ne_zero, ite_false, one_smul, idL, negIdL,
        LinearMap.neg_apply, LinearMap.id_apply, RCLike.inner_apply, conj_trivial]
      cases k with
      | zero => simp; nlinarith [sq_nonneg (u - 1 / 2)]
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false]
        have hlin : (-(1 / 2 : ℝ) + (1 / 2) ^ (m + 1 + 1)) +
            ((1 / 2 : ℝ) + -(-1 / 2 + (1 / 2) ^ (m + 1 + 1)) - 1) = -1 / 2 := by ring
        rw [hlin]; nlinarith [sq_nonneg (u - 1 / 2)]
    have hadmm_Z : ∀ k v, (1 / 2 : ℝ) * (z (k + 1)) ^ 2 - (1 / 2 : ℝ) * v ^ 2 ≤
        -inner ℝ (y k + (1 : ℝ) • (idL (x (k + 1)) + negIdL (z (k + 1)) - 1))
          (negIdL (z (k + 1) - v)) := by
      intro k v
      simp only [x, z, y, Nat.succ_ne_zero, ite_false, one_smul, idL, negIdL,
        LinearMap.neg_apply, LinearMap.id_apply, RCLike.inner_apply, conj_trivial]
      cases k with
      | zero => simp; nlinarith [sq_nonneg (v + 1 / 4)]
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false]
        have hlin : (-1 / 2 + (1 / 2 : ℝ) ^ (m + 1 + 1)) +
            ((1 / 2 : ℝ) + -(-1 / 2 + (1 / 2 : ℝ) ^ (m + 1 + 1 + 1)) - 1) =
            -1 / 2 + (1 / 2 : ℝ) ^ (m + 1 + 1 + 1) := by
          rw [pow_succ (1 / 2 : ℝ) (m + 1 + 1)]; ring
        rw [hlin]
        nlinarith [sq_nonneg (v - (-1 / 2 + (1 / 2 : ℝ) ^ (m + 1 + 1 + 1)))]
    have hadmm_Y : ∀ k, y (k + 1) = y k + (1 : ℝ) •
        (idL (x (k + 1)) + negIdL (z (k + 1)) - 1) := by
      intro k
      simp only [x, z, y, Nat.succ_ne_zero, ite_false, one_smul, idL, negIdL,
        LinearMap.neg_apply, LinearMap.id_apply]
      cases k with
      | zero => simp; norm_num
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false]
        rw [pow_succ (1 / 2 : ℝ) (m + 1 + 1)]; ring
    have hdesc := (admm_exact_descent_and_ergodic_rate idL negIdL 1
      (fun u => (1 / 2 : ℝ) * u ^ 2) (fun v => (1 / 2 : ℝ) * v ^ 2) 1
      (1 / 2) (-1 / 2) (-1 / 2) x z y one_pos hf hf hfeas_star hX_star hZ_star
      hadmm_X hadmm_Z hadmm_Y).1 0
    refine ⟨hVeq, ?_, ?_, ?_⟩
    · simp only [V, z, y]; norm_num
    · simp only [V, z, y]; norm_num
    · simpa [V, idL, negIdL, Real.norm_eq_abs, sq_abs] using hdesc

end TheoryLab.NNSubRiemannian
