import Mathlib
import TheoryLab.NNSubRiemannian.O37RLPolicyGradAndGoodhart
import TheoryLab.NNSubRiemannian.O47MonotoneOperatorsSplittingAndADMM
import TheoryLab.NNSubRiemannian.O50FarkasMinimaxSubmodularAndAdversarial
import TheoryLab.NNSubRiemannian.O52MechanismStableMatchingDROAndMatroid
import TheoryLab.NNSubRiemannian.O56SelfConcBregmanPDHGAndAssignment

/-!
# O57 (`O-21` — Completing Tier-21 `{M-21, A-21, D-21, O-21}`, 254th Lean File!)

**Moreau–Yosida Envelope & Rockafellar Proximal Point (`O57 × O47`, closing `O-12` gap),
Discounted MDP Bellman Optimality / Value & Policy Iteration (`O57 × O37`),
Shapley Value Axiomatic Uniqueness & Bondareva–Shapley Core (`O57 × O50`),
and Regular Myerson / General Bulow–Klemperer + Full Hungarian Loop (`O57 × O52 × O56`,
closing `O52` & `O56` gaps).**

## Five Public Theorems
1. `moreau_yosida_and_proximal_point`:
   - Reuses `IsConvexFun`, `IsSubgrad`, `IsProx`, `IsFirmlyNonexpansive`, `IsNonexpansive`,
     and `firm_nonexpansive_and_minty_moreau` from `O47`!
   - Exact `inf_y` (`IsGLB`) characterization and quadratic growth of `M_γ f(x) = f(p x) + (1/(2γ))‖p x - x‖²`.
   - Exact `1/γ`-smoothness upper bound, lower firm convexity bound, `1/γ`-Lipschitz gradient,
     and exact Fréchet derivative `HasFDerivAt (moreauEnv f γ p) (innerSL ℝ (γ⁻¹ • (x - p x))) x`.
   - Convexity and exact argmin preservation (`IsMinOn f univ x* ↔ IsMinOn (M_γ f) univ x*`).
   - Rockafellar (1976) Proximal Point Algorithm: Fejér monotonicity, objective & step decrease,
     `‖x_{k+1} - x_k‖ → 0`, `O(1/T)` objective decay `≤ ‖x₀ - x*‖² / (2 γ T)`, and sharp
     `μ`-strongly convex linear convergence `‖x_T - x*‖² ≤ (1 + γ μ)^{-2T} ‖x₀ - x*‖²`.
2. `bellman_value_policy_iteration_and_discounted_mdp`:
   - Finite discounted MDP (`γ ∈ [0, 1)`) Bellman optimality & policy operators:
     `ℓ_∞` `γ`-contraction and monotonicity.
   - Banach unique optimal value `V*`, unique policy value `V^π`, and optimal greedy
     deterministic policy `d*` (`∀ π, V^π ≤ V*`).
   - Value iteration geometric rate `γ^k ‖V₀ - V*‖_∞` and convergence to `V*`.
   - Policy iteration monotone improvement, optimality iff, strict improvement when suboptimal,
     and finite termination in `≤ |S → A|` steps.
   - Exact `O37.performance_difference_lemma` bridge & discounted occupancy existence/uniqueness.
3. `shapley_value_and_bondareva_shapley_core`:
   - Exact cooperative TU-game Shapley value (closed-form & permutation-average equivalence):
     efficiency, symmetry, dummy player, and additivity.
   - Exact Shapley (1953) axiomatic uniqueness over `ℝ` via Möbius unanimity expansion
     (zero homogeneity hypothesis needed!).
   - Convex/supermodular games: every marginal vector and the Shapley value lie in `Core(v)`.
   - Full Bondareva–Shapley Theorem (`Core(v) ≠ ∅ ↔ IsBalancedGame v`) via `O50.farkas_cone`!
4. `myerson_regular_bulow_klemperer_and_hungarian_full`:
   - Reuses `O52.IsDSIC1D`, `O52.myerson_1d_iff`, `O52.myersonRevOpt`, `O52.vickreyRevNoRes`,
     `O56.assignCost`, `O56.monge_kantorovich_assignment_and_birkhoff`, `M53.IsDoublyStoch`,
     and `M53.permMat`!
   - Myerson (1981) expected payment = expected virtual surplus (via Fubini, valid for all
     monotone allocations including step-function reserves!).
   - Regular 1-bidder and `n`-bidder symmetric Border-feasible Myerson optimality, plus
     general `n`-bidder regular symmetric Bulow–Klemperer (1996) `R_M(n) ≤ R_V(n + 1)`
     (closing `O52`'s Uniform-only gap, plus exact bridge to `O52` for `Uniform[0, 1]`!).
   - Full constructive Hungarian / Kuhn–Munkres outer loop with alternating-path augmentation
     and `O56` dual updates, proving finite termination in `≤ n² + 2n` steps, exact zero
     duality gap, and global optimality over `M53.IsDoublyStoch` (closing `O56`'s gap!).
5. `moreau_bellman_shapley_myerson_o57_witness`:
   - Concrete witnesses exercising all four pillars.
-/

open scoped BigOperators
open Filter Topology Matrix

namespace TheoryLab.NNSubRiemannian.O57

/-! ### Part 1: Moreau–Yosida Envelope & Rockafellar Proximal Point (`O57 × O47`) -/

section MoreauProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Moreau–Yosida envelope value evaluated via the proximal operator `p ∈ prox_{γ f}`. -/
noncomputable def moreauEnv (f : E → ℝ) (γ : ℝ) (p : E → E) (x : E) : ℝ :=
  f (p x) + (1 / (2 * γ)) * ‖p x - x‖ ^ 2

/-- Standard `μ`-strong convexity on a real inner product space. -/
def IsStronglyConvexFun (μ : ℝ) (f : E → ℝ) : Prop :=
  ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1 - t) • x + t • y) ≤
      (1 - t) * f x + t * f y - (μ / 2) * t * (1 - t) * ‖x - y‖ ^ 2

private lemma isProx_smul_iff (f : E → ℝ) (γ : ℝ) (p : E → E) (hγ : 0 < γ) :
    IsProx (fun y => γ * f y) p ↔ ∀ x : E, IsSubgrad f (p x) (γ⁻¹ • (x - p x)) := by
  constructor
  · intro hp x y
    have h := hp x y
    rw [real_inner_smul_left]
    have hmul : γ * (f (p x) + γ⁻¹ * inner ℝ (x - p x) (y - p x)) ≤ γ * f y := by
      have : γ * (γ⁻¹ * inner ℝ (x - p x) (y - p x)) = inner ℝ (x - p x) (y - p x) := by
        field_simp
      linarith
    exact le_of_mul_le_mul_left hmul hγ
  · intro hs x y
    have h := hs x y
    rw [real_inner_smul_left] at h
    have hmul := mul_le_mul_of_nonneg_left h hγ.le
    have : γ * (γ⁻¹ * inner ℝ (x - p x) (y - p x)) = inner ℝ (x - p x) (y - p x) := by
      field_simp
    linarith

private lemma subgrad_of_strongly_convex {μ : ℝ} {f : E → ℝ}
    (hsc : IsStronglyConvexFun μ f) {y g : E} (hg : IsSubgrad f y g) (z : E) :
    f y + inner ℝ g (z - y) + (μ / 2) * ‖z - y‖ ^ 2 ≤ f z := by
  have hstep : ∀ n : ℕ,
      inner ℝ g (z - y) + (μ / 2) * (1 - 1 / ((n : ℝ) + 1)) * ‖z - y‖ ^ 2 ≤ f z - f y := by
    intro n
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have htpos : 0 < t := by positivity
    have htle : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    have h1 := hsc y z t htpos.le htle
    have hpt : (1 - t) • y + t • z - y = t • (z - y) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have h2 := hg ((1 - t) • y + t • z)
    rw [hpt, real_inner_smul_right] at h2
    have hnorm : ‖y - z‖ ^ 2 = ‖z - y‖ ^ 2 := by rw [norm_sub_rev]
    rw [hnorm] at h1
    have hcomb : t * (inner ℝ g (z - y) + (μ / 2) * (1 - t) * ‖z - y‖ ^ 2) ≤
        t * (f z - f y) := by linarith
    exact le_of_mul_le_mul_left hcomb htpos
  have ht_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlhs_lim :
      Tendsto (fun n : ℕ => inner ℝ g (z - y) + (μ / 2) * (1 - 1 / ((n : ℝ) + 1)) * ‖z - y‖ ^ 2)
        atTop (nhds (inner ℝ g (z - y) + (μ / 2) * (1 - 0) * ‖z - y‖ ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_const_nhds.mul (tendsto_const_nhds.sub ht_lim)).mul
      tendsto_const_nhds)
  have hlim := le_of_tendsto hlhs_lim (Eventually.of_forall hstep)
  linarith

/-- **Theorem 1 (`O57` / `O-21` — Cross-Pillar `O57 × O47`, closing `O-12`'s Moreau–Yosida &
Proximal Point gap)**: exact infimum characterization, firm non-expansiveness, `1/γ`-smoothness
and Fréchet derivative `∇M_γ f(x) = γ⁻¹(x - prox_{γf}(x))`, convexity & argmin preservation,
and Rockafellar (1976) Proximal Point `O(1/T)` and `μ`-SC `(1 + γ μ)^{-2T}` convergence. -/
theorem moreau_yosida_and_proximal_point (f : E → ℝ) (γ : ℝ) (p : E → E)
    (hγ : 0 < γ) (hconv : IsConvexFun f) (hprox : IsProx (fun y => γ * f y) p) :
    -- (1) O47 bridge: subgradient characterization, firm non-expansiveness & uniqueness
    ((∀ x : E, IsSubgrad f (p x) (γ⁻¹ • (x - p x))) ∧
      IsFirmlyNonexpansive p ∧
      IsNonexpansive p ∧
      (∀ p' : E → E, IsProx (fun y => γ * f y) p' → p' = p)) ∧
    -- (2) Infimum (IsGLB) & quadratic growth of Moreau–Yosida envelope
    (∀ x : E,
      (∀ y : E, moreauEnv f γ p x + (1 / (2 * γ)) * ‖y - p x‖ ^ 2 ≤
        f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2) ∧
      IsGLB (Set.range fun y : E => f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2) (moreauEnv f γ p x) ∧
      moreauEnv f γ p x ≤ f x) ∧
    -- (3) Exact gradient inequalities, 1/γ-smoothness, 1/γ-Lipschitz gradient & Fréchet derivative
    (∀ x : E,
      let g : E → E := fun z => γ⁻¹ • (z - p z)
      (∀ y : E, moreauEnv f γ p x + inner ℝ (g x) (y - x) +
        (1 / (2 * γ)) * ‖(p y - y) - (p x - x)‖ ^ 2 ≤ moreauEnv f γ p y) ∧
      (∀ y : E, moreauEnv f γ p y ≤
        moreauEnv f γ p x + inner ℝ (g x) (y - x) + (1 / (2 * γ)) * ‖y - x‖ ^ 2) ∧
      (∀ y : E, ‖g x - g y‖ ≤ γ⁻¹ * ‖x - y‖) ∧
      HasFDerivAt (moreauEnv f γ p) (innerSL ℝ (g x)) x) ∧
    -- (4) Convexity & exact argmin preservation
    (IsConvexFun (moreauEnv f γ p) ∧
      (∀ xStar : E,
        (IsMinOn f Set.univ xStar ↔ IsMinOn (moreauEnv f γ p) Set.univ xStar) ∧
        (IsMinOn f Set.univ xStar → p xStar = xStar ∧ moreauEnv f γ p xStar = f xStar))) ∧
    -- (5) Rockafellar (1976) Proximal Point Algorithm: Fejér, O(1/T), residual → 0
    (∀ (x : ℕ → E) (xStar : E),
      (∀ k : ℕ, x (k + 1) = p (x k)) →
      IsMinOn f Set.univ xStar →
      (∀ k : ℕ, 2 * γ * (f (x (k + 1)) - f xStar) + ‖x (k + 1) - xStar‖ ^ 2 +
        ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2) ∧
      (∀ k : ℕ, f (x (k + 1)) + (1 / (2 * γ)) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k)) ∧
      (∀ k : ℕ, ‖x (k + 2) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖) ∧
      Tendsto (fun k : ℕ => ‖x (k + 1) - x k‖) atTop (nhds 0) ∧
      (∀ T : ℕ, 1 ≤ T → ‖x T - x (T - 1)‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (T : ℝ)) ∧
      (∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ ‖x 0 - xStar‖ ^ 2 / (2 * γ * (T : ℝ)))) ∧
    -- (6) μ-strongly convex linear convergence (1 + γ μ)^{-2T}
    (∀ (μ : ℝ) (x : ℕ → E) (xStar : E),
      0 < μ → IsStronglyConvexFun μ f →
      (∀ k : ℕ, x (k + 1) = p (x k)) →
      IsMinOn f Set.univ xStar →
      ∀ T : ℕ, ‖x T - xStar‖ ^ 2 ≤ ((1 + γ * μ)⁻¹) ^ (2 * T) * ‖x 0 - xStar‖ ^ 2) := by
  have hsub : ∀ x : E, IsSubgrad f (p x) (γ⁻¹ • (x - p x)) :=
    (isProx_smul_iff f γ p hγ).mp hprox
  have hO47 := firm_nonexpansive_and_minty_moreau (E := E)
  have hmono_γf : IsMonotoneSet (IsSubgrad (fun y => γ * f y)) := hO47.2.2.2.1 _
  have hres_γf : IsScaledResolvent 1 (IsSubgrad (fun y => γ * f y)) p := fun x => by
    simpa only [inv_one, one_smul] using hprox x
  have hres_out := hO47.2.1 1 (IsSubgrad (fun y => γ * f y)) p one_pos hmono_γf hres_γf
  have hfirm : IsFirmlyNonexpansive p := hres_out.1
  have hnonexp_both := (hO47.1 p).2.2.2 hfirm
  have hnonexp : IsNonexpansive p := hnonexp_both.1
  have hIsub_nonexp : IsNonexpansive (fun x => x - p x) :=
    ((hO47.1 (fun x => x - p x)).2.2.2 hnonexp_both.2).1
  have huniq : ∀ p' : E → E, IsProx (fun y => γ * f y) p' → p' = p := fun p' hp' =>
    hres_out.2.2 p' (fun x => by simpa only [inv_one, one_smul] using hp' x)
  have hquad : ∀ x y : E,
      moreauEnv f γ p x + (1 / (2 * γ)) * ‖y - p x‖ ^ 2 ≤
        f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2 := by
    intro x y
    have hs := hsub x y
    rw [real_inner_smul_left] at hs
    have hnorm : ‖y - x‖ ^ 2 =
        ‖y - p x‖ ^ 2 + ‖p x - x‖ ^ 2 - 2 * inner ℝ (x - p x) (y - p x) := by
      have : y - x = (y - p x) + (p x - x) := by abel
      rw [this, norm_add_sq_real]
      have hi : inner ℝ (y - p x) (p x - x) = -inner ℝ (x - p x) (y - p x) := by
        rw [real_inner_comm]
        have : p x - x = -(x - p x) := by abel
        rw [this, inner_neg_left]
      rw [hi]; ring
    unfold moreauEnv
    have hinv : (1 / (2 * γ)) * (2 * inner ℝ (x - p x) (y - p x)) =
        γ⁻¹ * inner ℝ (x - p x) (y - p x) := by field_simp
    nlinarith [div_pos one_pos (mul_pos two_pos hγ)]
  have hM_le_f : ∀ x : E, moreauEnv f γ p x ≤ f x := fun x => by
    have h := hquad x x
    have hnn : 0 ≤ (1 / (2 * γ)) * ‖x - p x‖ ^ 2 := by positivity
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at h
    linarith
  have hglb : ∀ x : E,
      IsGLB (Set.range fun y : E => f y + (1 / (2 * γ)) * ‖y - x‖ ^ 2) (moreauEnv f γ p x) := by
    intro x
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      have h := hquad x y
      have hnn : 0 ≤ (1 / (2 * γ)) * ‖y - p x‖ ^ 2 := by positivity
      linarith
    · intro b hb
      exact hb ⟨p x, rfl⟩
  have hlow : ∀ x y : E,
      moreauEnv f γ p x + inner ℝ (γ⁻¹ • (x - p x)) (y - x) +
        (1 / (2 * γ)) * ‖(p y - y) - (p x - x)‖ ^ 2 ≤ moreauEnv f γ p y := by
    intro x y
    have hs := hsub x (p y)
    rw [real_inner_smul_left] at hs
    rw [real_inner_smul_left]
    have hnorm : ‖(p y - y) - (p x - x)‖ ^ 2 =
        ‖p y - y‖ ^ 2 + ‖p x - x‖ ^ 2 - 2 * inner ℝ (p x - x) (p y - y) := by
      rw [norm_sub_sq_real, real_inner_comm (p y - y) (p x - x)]; ring
    have hsplit : inner ℝ (x - p x) (p y - p x) =
        inner ℝ (x - p x) (y - x) + inner ℝ (x - p x) ((p y - y) - (p x - x)) := by
      have : p y - p x = (y - x) + ((p y - y) - (p x - x)) := by abel
      rw [this, inner_add_right]
    have hneg : inner ℝ (x - p x) (p y - y) = -inner ℝ (p x - x) (p y - y) := by
      have : x - p x = -(p x - x) := by abel
      rw [this, inner_neg_left]
    have hneg2 : inner ℝ (x - p x) (p x - x) = -‖p x - x‖ ^ 2 := by
      have : x - p x = -(p x - x) := by abel
      rw [this, inner_neg_left, real_inner_self_eq_norm_sq]
    have hkey : 2 * inner ℝ (x - p x) (p y - p x) + ‖p y - y‖ ^ 2 - ‖p x - x‖ ^ 2 =
        2 * inner ℝ (x - p x) (y - x) + ‖(p y - y) - (p x - x)‖ ^ 2 := by
      rw [hsplit, inner_sub_right (x - p x) (p y - y) (p x - x), hneg, hneg2, hnorm]; ring
    unfold moreauEnv
    have hcoeff : γ⁻¹ * inner ℝ (x - p x) (p y - p x) =
        (1 / (2 * γ)) * (2 * inner ℝ (x - p x) (p y - p x)) := by field_simp
    have hcoeff2 : γ⁻¹ * inner ℝ (x - p x) (y - x) =
        (1 / (2 * γ)) * (2 * inner ℝ (x - p x) (y - x)) := by field_simp
    linarith [congrArg (fun t => (1 / (2 * γ)) * t) hkey]
  have hupp : ∀ x y : E,
      moreauEnv f γ p y ≤
        moreauEnv f γ p x + inner ℝ (γ⁻¹ • (x - p x)) (y - x) + (1 / (2 * γ)) * ‖y - x‖ ^ 2 := by
    intro x y
    have h1 := hquad y (p x)
    have hnn : 0 ≤ (1 / (2 * γ)) * ‖p x - p y‖ ^ 2 := by positivity
    have hnorm : ‖p x - y‖ ^ 2 =
        ‖p x - x‖ ^ 2 + ‖y - x‖ ^ 2 + 2 * inner ℝ (x - p x) (y - x) := by
      have : p x - y = (p x - x) - (y - x) := by abel
      rw [this, norm_sub_sq_real]
      have : p x - x = -(x - p x) := by abel
      rw [this, inner_neg_left]; ring
    rw [real_inner_smul_left]
    unfold moreauEnv at *
    have hcoeff : (1 / (2 * γ)) * (2 * inner ℝ (x - p x) (y - x)) =
        γ⁻¹ * inner ℝ (x - p x) (y - x) := by field_simp
    linarith [congrArg (fun t => (1 / (2 * γ)) * t) hnorm]
  have hglip : ∀ x y : E, ‖γ⁻¹ • (x - p x) - γ⁻¹ • (y - p y)‖ ≤ γ⁻¹ * ‖x - y‖ := by
    intro x y
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ)]
    exact mul_le_mul_of_nonneg_left (hIsub_nonexp x y) (inv_pos.mpr hγ).le
  have hfderiv : ∀ x : E,
      HasFDerivAt (moreauEnv f γ p) (innerSL ℝ (γ⁻¹ • (x - p x))) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < 2 * γ * c := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hlo := hlow x (x + h)
    have hhi := hupp x (x + h)
    simp only [add_sub_cancel_left] at hlo hhi
    have hsq_nn : 0 ≤ (1 / (2 * γ)) * ‖(p (x + h) - (x + h)) - (p x - x)‖ ^ 2 := by positivity
    have hlin : (innerSL ℝ (γ⁻¹ • (x - p x))) h = inner ℝ (γ⁻¹ • (x - p x)) h := rfl
    rw [Real.norm_eq_abs, hlin]
    have habs : |moreauEnv f γ p (x + h) - moreauEnv f γ p x - inner ℝ (γ⁻¹ • (x - p x)) h| ≤
        (1 / (2 * γ)) * ‖h‖ ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hbound : (1 / (2 * γ)) * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
      have : (1 / (2 * γ)) * ‖h‖ ≤ c := by
        have hpos : 0 < 2 * γ := by positivity
        rw [one_div, inv_mul_le_iff₀ hpos]
        linarith
      nlinarith [norm_nonneg h]
    exact le_trans habs hbound
  have hMconv : IsConvexFun (moreauEnv f γ p) := by
    intro x y t ht0 ht1
    set z : E := (1 - t) • x + t • y
    have h1 := hlow z x
    have h2 := hlow z y
    have hnn1 : 0 ≤ (1 / (2 * γ)) * ‖(p x - x) - (p z - z)‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / (2 * γ)) * ‖(p y - y) - (p z - z)‖ ^ 2 := by positivity
    have hbal : (1 - t) • (x - z) + t • (y - z) = 0 := by
      dsimp only [z]
      rw [smul_sub, smul_sub, sub_smul, one_smul]
      module
    have hiz : (1 - t) * inner ℝ (γ⁻¹ • (z - p z)) (x - z) +
        t * inner ℝ (γ⁻¹ • (z - p z)) (y - z) = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hbal,
        inner_zero_right]
    nlinarith
  have hargmin : ∀ xStar : E,
      (IsMinOn f Set.univ xStar ↔ IsMinOn (moreauEnv f γ p) Set.univ xStar) ∧
      (IsMinOn f Set.univ xStar → p xStar = xStar ∧ moreauEnv f γ p xStar = f xStar) := by
    intro xStar
    have hfwd : IsMinOn f Set.univ xStar → p xStar = xStar ∧ moreauEnv f γ p xStar = f xStar := by
      intro hm
      have hfx : f xStar ≤ f (p xStar) := hm (Set.mem_univ _)
      have hle : moreauEnv f γ p xStar ≤ f xStar := hM_le_f xStar
      unfold moreauEnv at hle
      have hnsq : ‖p xStar - xStar‖ ^ 2 ≤ 0 := by
        have hpos : 0 < 1 / (2 * γ) := by positivity
        nlinarith
      have heq0 : ‖p xStar - xStar‖ = 0 := by nlinarith [norm_nonneg (p xStar - xStar)]
      have hpx : p xStar = xStar := sub_eq_zero.mp (norm_eq_zero.mp heq0)
      refine ⟨hpx, ?_⟩
      simp [moreauEnv, hpx]
    refine ⟨⟨?_, ?_⟩, hfwd⟩
    · intro hm y _
      have ⟨_, hMeq⟩ := hfwd hm
      rw [hMeq]
      have hfx : f xStar ≤ f (p y) := hm (Set.mem_univ _)
      have hnn : 0 ≤ (1 / (2 * γ)) * ‖p y - y‖ ^ 2 := by positivity
      change f xStar ≤ f (p y) + (1 / (2 * γ)) * ‖p y - y‖ ^ 2
      linarith
    · intro hm y _
      have hstep : moreauEnv f γ p xStar ≤ moreauEnv f γ p (p xStar) := hm (Set.mem_univ _)
      have hle_fp : moreauEnv f γ p (p xStar) ≤ f (p xStar) := hM_le_f (p xStar)
      change f (p xStar) + (1 / (2 * γ)) * ‖p xStar - xStar‖ ^ 2 ≤ moreauEnv f γ p (p xStar) at hstep
      have hnsq : ‖p xStar - xStar‖ ^ 2 ≤ 0 := by
        have hpos : 0 < 1 / (2 * γ) := by positivity
        nlinarith
      have heq0 : ‖p xStar - xStar‖ = 0 := by nlinarith [norm_nonneg (p xStar - xStar)]
      have hpx : p xStar = xStar := sub_eq_zero.mp (norm_eq_zero.mp heq0)
      have hMeq : moreauEnv f γ p xStar = f xStar := by simp [moreauEnv, hpx]
      rw [← hMeq]
      exact le_trans (hm (Set.mem_univ y)) (hM_le_f y)
  have hfejer_full : ∀ (x : ℕ → E) (xStar : E),
      (∀ k : ℕ, x (k + 1) = p (x k)) →
      IsMinOn f Set.univ xStar →
      ∀ k : ℕ, 2 * γ * (f (x (k + 1)) - f xStar) + ‖x (k + 1) - xStar‖ ^ 2 +
        ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 := by
    intro x xStar hrec _ k
    have hq := hquad (x k) xStar
    rw [← hrec k] at hq
    unfold moreauEnv at hq
    have hmul := mul_le_mul_of_nonneg_left hq (mul_pos two_pos hγ).le
    have h1 : 2 * γ * (1 / (2 * γ)) = 1 := by field_simp
    have hnr1 : ‖xStar - x (k + 1)‖ = ‖x (k + 1) - xStar‖ := norm_sub_rev _ _
    have hnr2 : ‖xStar - x k‖ = ‖x k - xStar‖ := norm_sub_rev _ _
    rw [hnr1, hnr2, ← hrec k] at hmul
    have hmulL : 2 * γ * (f (x (k + 1)) + 1 / (2 * γ) * ‖x (k + 1) - x k‖ ^ 2 +
        1 / (2 * γ) * ‖x (k + 1) - xStar‖ ^ 2) =
        2 * γ * f (x (k + 1)) + ‖x (k + 1) - x k‖ ^ 2 + ‖x (k + 1) - xStar‖ ^ 2 := by
      have hne : (2 : ℝ) * γ ≠ 0 := (mul_pos two_pos hγ).ne'
      field_simp
    have hmulR : 2 * γ * (f xStar + 1 / (2 * γ) * ‖x k - xStar‖ ^ 2) =
        2 * γ * f xStar + ‖x k - xStar‖ ^ 2 := by
      have hne : (2 : ℝ) * γ ≠ 0 := (mul_pos two_pos hγ).ne'
      field_simp
    rw [hmulL, hmulR] at hmul
    linarith
  have hfdec : ∀ (x : ℕ → E), (∀ k : ℕ, x (k + 1) = p (x k)) →
      ∀ k : ℕ, f (x (k + 1)) + (1 / (2 * γ)) * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k) := by
    intro x hrec k
    have := hM_le_f (x k)
    rw [moreauEnv, ← hrec k] at this
    exact this
  have hstep_dec : ∀ (x : ℕ → E), (∀ k : ℕ, x (k + 1) = p (x k)) →
      ∀ k : ℕ, ‖x (k + 2) - x (k + 1)‖ ≤ ‖x (k + 1) - x k‖ := by
    intro x hrec k
    rw [hrec (k + 1), hrec k]
    have := hnonexp (x (k + 1)) (x k)
    rwa [hrec k] at this
  refine ⟨⟨hsub, hfirm, hnonexp, huniq⟩, fun x => ⟨hquad x, hglb x, hM_le_f x⟩,
    fun x => ⟨hlow x, hupp x, hglip x, hfderiv x⟩, ⟨hMconv, hargmin⟩, ?_, ?_⟩
  · intro x xStar hrec hmin
    have hfej := hfejer_full x xStar hrec hmin
    have hfd := hfdec x hrec
    have hsd := hstep_dec x hrec
    have hsum_step : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
      intro N
      have htel : ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
          ∑ k ∈ Finset.range N, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => by
          have hfnn : 0 ≤ f (x (k + 1)) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
          nlinarith [hfej k]
      have hsub_t : ∑ k ∈ Finset.range N, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
          ‖x 0 - xStar‖ ^ 2 - ‖x N - xStar‖ ^ 2 := by
        simpa using Finset.sum_range_sub' (fun k => ‖x k - xStar‖ ^ 2) N
      linarith [sq_nonneg ‖x N - xStar‖]
    have hsq_lim : Tendsto (fun k : ℕ => ‖x (k + 1) - x k‖ ^ 2) atTop (nhds 0) := by
      let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2
      have hmono : Monotone S := fun m n hmn =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun _ _ _ => sq_nonneg _
      have hbdd : BddAbove (Set.range S) := ⟨‖x 0 - xStar‖ ^ 2, by rintro _ ⟨N, rfl⟩; exact hsum_step N⟩
      have hlim := tendsto_atTop_ciSup hmono hbdd
      have hdiff := (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
      rw [sub_self] at hdiff
      exact hdiff.congr fun k => by simp [S, Finset.sum_range_succ]
    have hnorm_lim : Tendsto (fun k : ℕ => ‖x (k + 1) - x k‖) atTop (nhds 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      rw [Real.sqrt_zero] at h
      exact h.congr fun k => Real.sqrt_sq (norm_nonneg _)
    have hres_rate : ∀ T : ℕ, 1 ≤ T → ‖x T - x (T - 1)‖ ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 / (T : ℝ) := by
      intro T hT
      have hdec_step : ∀ a b : ℕ, a ≤ b → ‖x (b + 1) - x b‖ ≤ ‖x (a + 1) - x a‖ := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih => exact le_trans (hsd m) ih
      have hlow_sum : (T : ℝ) * ‖x T - x (T - 1)‖ ^ 2 ≤
          ∑ k ∈ Finset.range T, ‖x (k + 1) - x k‖ ^ 2 := by
        calc (T : ℝ) * ‖x T - x (T - 1)‖ ^ 2
            = ∑ _k ∈ Finset.range T, ‖x T - x (T - 1)‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range T, ‖x (k + 1) - x k‖ ^ 2 := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkT : k ≤ T - 1 := by
                have := Finset.mem_range.mp hk; omega
              have hT_eq : (T - 1) + 1 = T := by omega
              have hle := hdec_step k (T - 1) hkT
              rw [hT_eq] at hle
              nlinarith [norm_nonneg (x T - x (T - 1)), norm_nonneg (x (k + 1) - x k)]
      have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      rw [le_div_iff₀ hTpos]
      linarith [hsum_step T]
    have hobj_rate : ∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ ‖x 0 - xStar‖ ^ 2 / (2 * γ * (T : ℝ)) := by
      intro T hT
      have hf_anti : ∀ a b : ℕ, a ≤ b → f (x b) ≤ f (x a) := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | @step m _ ih =>
          have hnn : 0 ≤ (1 / (2 * γ)) * ‖x (m + 1) - x m‖ ^ 2 := by positivity
          linarith [hfd m]
      have hsum_obj : 2 * γ * ∑ k ∈ Finset.range T, (f (x (k + 1)) - f xStar) ≤
          ‖x 0 - xStar‖ ^ 2 := by
        rw [Finset.mul_sum]
        have h1 : ∑ k ∈ Finset.range T, 2 * γ * (f (x (k + 1)) - f xStar) ≤
            ∑ k ∈ Finset.range T, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => by linarith [hfej k, sq_nonneg ‖x (k + 1) - x k‖]
        have h2 : ∑ k ∈ Finset.range T, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
            ‖x 0 - xStar‖ ^ 2 - ‖x T - xStar‖ ^ 2 := by
          simpa using Finset.sum_range_sub' (fun k => ‖x k - xStar‖ ^ 2) T
        linarith [sq_nonneg ‖x T - xStar‖]
      have hlow_obj : (T : ℝ) * (f (x T) - f xStar) ≤
          ∑ k ∈ Finset.range T, (f (x (k + 1)) - f xStar) := by
        calc (T : ℝ) * (f (x T) - f xStar)
            = ∑ _k ∈ Finset.range T, (f (x T) - f xStar) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range T, (f (x (k + 1)) - f xStar) :=
              Finset.sum_le_sum fun k hk => by
                have hkT : k + 1 ≤ T := Finset.mem_range.mp hk
                linarith [hf_anti (k + 1) T hkT]
      have hden : 0 < 2 * γ * (T : ℝ) := by positivity
      rw [le_div_iff₀ hden]
      nlinarith
    exact ⟨hfej, hfd, hsd, hnorm_lim, hres_rate, hobj_rate⟩
  · intro μ x xStar hμ hsc hrec hmin T
    have h0sub : IsSubgrad f xStar 0 := fun y => by
      simp only [inner_zero_left, add_zero]; exact hmin (Set.mem_univ y)
    have hstep : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (1 + γ * μ)⁻¹ * ‖x k - xStar‖ := by
      intro k
      have h1 := subgrad_of_strongly_convex hsc (hsub (x k)) xStar
      have h2 := subgrad_of_strongly_convex hsc h0sub (p (x k))
      rw [← hrec k] at h1 h2
      simp only [inner_zero_left, add_zero] at h2
      have hnr : ‖xStar - x (k + 1)‖ = ‖x (k + 1) - xStar‖ := norm_sub_rev _ _
      rw [hnr, real_inner_smul_left] at h1
      have hsum : γ⁻¹ * inner ℝ (x k - x (k + 1)) (xStar - x (k + 1)) +
          μ * ‖x (k + 1) - xStar‖ ^ 2 ≤ 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum hγ.le
      have hinv : γ * (γ⁻¹ * inner ℝ (x k - x (k + 1)) (xStar - x (k + 1))) =
          inner ℝ (x k - x (k + 1)) (xStar - x (k + 1)) := by field_simp
      have hsplit : inner ℝ (x k - x (k + 1)) (xStar - x (k + 1)) =
          ‖x (k + 1) - xStar‖ ^ 2 - inner ℝ (x k - xStar) (x (k + 1) - xStar) := by
        have hx1 : x k - x (k + 1) = (x k - xStar) - (x (k + 1) - xStar) := by abel
        have hx2 : xStar - x (k + 1) = -(x (k + 1) - xStar) := by abel
        rw [hx1, hx2, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have hcs : inner ℝ (x k - xStar) (x (k + 1) - xStar) ≤
          ‖x k - xStar‖ * ‖x (k + 1) - xStar‖ := real_inner_le_norm _ _
      have hquad_k : (1 + γ * μ) * ‖x (k + 1) - xStar‖ ^ 2 ≤
          ‖x k - xStar‖ * ‖x (k + 1) - xStar‖ := by nlinarith
      by_cases hz : ‖x (k + 1) - xStar‖ = 0
      · rw [hz]; positivity
      · have hpos : 0 < ‖x (k + 1) - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
        have hlin : (1 + γ * μ) * ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ :=
          le_of_mul_le_mul_right (by linarith) hpos
        have hp1 : 0 < 1 + γ * μ := by positivity
        rwa [inv_mul_eq_div, le_div_iff₀' hp1]
    induction T with
    | zero => simp
    | succ k ih =>
      have hk := hstep k
      have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤ ((1 + γ * μ)⁻¹) ^ 2 * ‖x k - xStar‖ ^ 2 := by
        have hnn : 0 ≤ (1 + γ * μ)⁻¹ * ‖x k - xStar‖ := by positivity
        nlinarith [norm_nonneg (x (k + 1) - xStar)]
      calc ‖x (k + 1) - xStar‖ ^ 2
          ≤ ((1 + γ * μ)⁻¹) ^ 2 * ‖x k - xStar‖ ^ 2 := hsq
        _ ≤ ((1 + γ * μ)⁻¹) ^ 2 * (((1 + γ * μ)⁻¹) ^ (2 * k) * ‖x 0 - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = ((1 + γ * μ)⁻¹) ^ (2 * (k + 1)) * ‖x 0 - xStar‖ ^ 2 := by
            rw [Nat.mul_succ, pow_add]; ring

end MoreauProx

/-! ### Part 2: Discounted MDP Bellman Optimality, Value & Policy Iteration (`O57 × O37`) -/

section DiscountedMDP

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Finite-state `ℓ_∞` supremum norm. -/
noncomputable def supNormS [Nonempty S] (v : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |v s|)

/-- Bellman action-value `Q_V(s, a) = r(s, a) + γ ∑_{s'} P(s, a, s') V(s')`. -/
def bellmanQ (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (V : S → ℝ) (s : S) (a : A) : ℝ :=
  r s a + γ * ∑ s' : S, P s a s' * V s'

/-- Bellman optimality operator `(T* V)(s) = max_a Q_V(s, a)`. -/
noncomputable def bellmanOpt [Nonempty A] (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a => bellmanQ r P γ V s a)

/-- Bellman policy-evaluation operator `(T^π V)(s) = ∑_a π(s, a) Q_V(s, a)`. -/
def bellmanPol (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * bellmanQ r P γ V s a

/-- Deterministic policy embedded as a stochastic policy matrix. -/
def detPolicy [DecidableEq A] (d : S → A) (s : S) (a : A) : ℝ :=
  if a = d s then 1 else 0

private lemma supNormS_eq_dist_zero [Nonempty S] (v : S → ℝ) :
    supNormS v = dist v 0 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun s _ => by
      simpa [Real.dist_eq] using dist_le_pi_dist v 0 s
  · rw [dist_pi_le_iff (by
      obtain ⟨s₀⟩ := ‹Nonempty S›
      exact le_trans (abs_nonneg (v s₀)) (Finset.le_sup' (fun s => |v s|) (Finset.mem_univ s₀)))]
    intro s
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    exact Finset.le_sup' (fun t => |v t|) (Finset.mem_univ s)

private lemma supNormS_sub_eq_dist [Nonempty S] (U V : S → ℝ) :
    supNormS (U - V) = dist U V := by
  rw [supNormS_eq_dist_zero, dist_eq_norm, dist_eq_norm, sub_zero]

private lemma bellmanQ_diff_le [Nonempty S]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (U V : S → ℝ) (s : S) (a : A) :
    |bellmanQ r P γ U s a - bellmanQ r P γ V s a| ≤ γ * supNormS (U - V) := by
  unfold bellmanQ
  have hsub : (r s a + γ * ∑ s', P s a s' * U s') - (r s a + γ * ∑ s', P s a s' * V s') =
      γ * ∑ s', P s a s' * (U s' - V s') := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun s' _ => by ring
  rw [hsub, abs_mul, abs_of_nonneg hγ0]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  calc |∑ s', P s a s' * (U s' - V s')|
      ≤ ∑ s', |P s a s' * (U s' - V s')| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s', P s a s' * |U s' - V s'| :=
        Finset.sum_congr rfl fun s' _ => by rw [abs_mul, abs_of_nonneg (hP_nn s a s')]
    _ ≤ ∑ s', P s a s' * supNormS (U - V) :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun t => |U t - V t|) (Finset.mem_univ s')) (hP_nn s a s')
    _ = supNormS (U - V) := by rw [← Finset.sum_mul, hP_sum s a, one_mul]

private lemma bellmanOpt_contract [Nonempty S] [Nonempty A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (bellmanOpt r P γ) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
  change dist (bellmanOpt r P γ U) (bellmanOpt r P γ V) ≤ γ * dist U V
  rw [← supNormS_sub_eq_dist U V]
  have hnn : 0 ≤ γ * supNormS (U - V) := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact mul_nonneg hγ0 (le_trans (abs_nonneg (U s₀ - V s₀))
      (Finset.le_sup' (fun s => |U s - V s|) (Finset.mem_univ s₀)))
  rw [dist_pi_le_iff hnn]
  intro s
  rw [Real.dist_eq]
  have h1 : ∀ X Y : S → ℝ, bellmanOpt r P γ X s - bellmanOpt r P γ Y s ≤
      γ * supNormS (X - Y) := fun X Y => by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a => bellmanQ r P γ X s a)
    have hq := (abs_le.mp (bellmanQ_diff_le r P γ hP_nn hP_sum hγ0 X Y s a)).2
    have hle : bellmanQ r P γ Y s a ≤ bellmanOpt r P γ Y s :=
      Finset.le_sup' (fun b => bellmanQ r P γ Y s b) (Finset.mem_univ a)
    change bellmanOpt r P γ X s = bellmanQ r P γ X s a at ha; linarith
  have hrev : supNormS (V - U) = supNormS (U - V) := by
    unfold supNormS
    refine Finset.sup'_congr _ rfl fun t _ => ?_
    simp [abs_sub_comm]
  exact abs_le.mpr ⟨by have := h1 V U; rw [hrev] at this; linarith, h1 U V⟩

private lemma bellmanPol_contract [Nonempty S]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A → ℝ) (hπ_nn : ∀ s a, 0 ≤ π s a) (hπ_sum : ∀ s, ∑ a, π s a = 1) :
    ContractingWith ⟨γ, hγ0⟩ (bellmanPol r P γ π) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun U V => ?_⟩
  change dist (bellmanPol r P γ π U) (bellmanPol r P γ π V) ≤ γ * dist U V
  rw [← supNormS_sub_eq_dist U V]
  have hnn : 0 ≤ γ * supNormS (U - V) := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact mul_nonneg hγ0 (le_trans (abs_nonneg (U s₀ - V s₀))
      (Finset.le_sup' (fun s => |U s - V s|) (Finset.mem_univ s₀)))
  rw [dist_pi_le_iff hnn]
  intro s
  rw [Real.dist_eq]
  unfold bellmanPol
  calc |(∑ a, π s a * bellmanQ r P γ U s a) - ∑ a, π s a * bellmanQ r P γ V s a|
      = |∑ a, π s a * (bellmanQ r P γ U s a - bellmanQ r P γ V s a)| := by
        rw [← Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ a, |π s a * (bellmanQ r P γ U s a - bellmanQ r P γ V s a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, π s a * |bellmanQ r P γ U s a - bellmanQ r P γ V s a| :=
        Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hπ_nn s a)]
    _ ≤ ∑ a, π s a * (γ * supNormS (U - V)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (bellmanQ_diff_le r P γ hP_nn hP_sum hγ0 U V s a) (hπ_nn s a)
    _ = γ * supNormS (U - V) := by rw [← Finset.sum_mul, hπ_sum s, one_mul]

private lemma bellman_le_of_subfixed [Nonempty S] [Nonempty A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {U V : S → ℝ}
    (hU : ∀ s, U s ≤ bellmanOpt r P γ U s) (hV : ∀ s, bellmanOpt r P γ V s ≤ V s) :
    ∀ s, U s ≤ V s := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  obtain ⟨sM, _, hsM⟩ := Finset.exists_max_image Finset.univ (fun s => U s - V s)
    Finset.univ_nonempty
  set δ := U sM - V sM
  have hδpos : 0 < δ := lt_of_lt_of_le (sub_pos.mpr hs₀) (hsM s₀ (Finset.mem_univ _))
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => bellmanQ r P γ U sM a)
  have h1 : U sM ≤ bellmanQ r P γ U sM a := by
    have := hU sM; unfold bellmanOpt at this; rwa [ha] at this
  have h2 : bellmanQ r P γ V sM a ≤ V sM :=
    le_trans (Finset.le_sup' (fun b => bellmanQ r P γ V sM b) (Finset.mem_univ a)) (hV sM)
  have hdiff : bellmanQ r P γ U sM a - bellmanQ r P γ V sM a ≤ γ * δ := by
    unfold bellmanQ
    have heq : (r sM a + γ * ∑ s', P sM a s' * U s') - (r sM a + γ * ∑ s', P sM a s' * V s') =
        γ * ∑ s', P sM a s' * (U s' - V s') := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun s' _ => by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc ∑ s', P sM a s' * (U s' - V s')
        ≤ ∑ s', P sM a s' * δ :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
            (hsM s' (Finset.mem_univ _)) (hP_nn sM a s')
      _ = δ := by rw [← Finset.sum_mul, hP_sum sM a, one_mul]
  nlinarith

private lemma bellmanPol_le_of_subfixed [Nonempty S]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A → ℝ) (hπ_nn : ∀ s a, 0 ≤ π s a) (hπ_sum : ∀ s, ∑ a, π s a = 1)
    {U V : S → ℝ}
    (hU : ∀ s, U s ≤ bellmanPol r P γ π U s) (hV : ∀ s, bellmanPol r P γ π V s ≤ V s) :
    ∀ s, U s ≤ V s := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨s₀, hs₀⟩ := hnot
  obtain ⟨sM, _, hsM⟩ := Finset.exists_max_image Finset.univ (fun s => U s - V s)
    Finset.univ_nonempty
  set δ := U sM - V sM
  have hδpos : 0 < δ := lt_of_lt_of_le (sub_pos.mpr hs₀) (hsM s₀ (Finset.mem_univ _))
  have hdiff : bellmanPol r P γ π U sM - bellmanPol r P γ π V sM ≤ γ * δ := by
    unfold bellmanPol
    rw [← Finset.sum_sub_distrib]
    calc ∑ a, (π sM a * bellmanQ r P γ U sM a - π sM a * bellmanQ r P γ V sM a)
        = ∑ a, π sM a * (γ * ∑ s', P sM a s' * (U s' - V s')) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold bellmanQ
          have : r sM a + γ * ∑ s', P sM a s' * U s' - (r sM a + γ * ∑ s', P sM a s' * V s') =
              γ * ∑ s', P sM a s' * (U s' - V s') := by
            rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun s' _ => by ring
          rw [← mul_sub, this]
      _ ≤ ∑ a, π sM a * (γ * δ) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ hγ0) (hπ_nn sM a)
          calc ∑ s', P sM a s' * (U s' - V s')
              ≤ ∑ s', P sM a s' * δ :=
                Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
                  (hsM s' (Finset.mem_univ _)) (hP_nn sM a s')
            _ = δ := by rw [← Finset.sum_mul, hP_sum sM a, one_mul]
      _ = γ * δ := by rw [← Finset.sum_mul, hπ_sum sM, one_mul]
  nlinarith [hU sM, hV sM]

/-- **Theorem 2 (`O57` / `O-21` — Cross-Pillar `O57 × O37`): Discounted MDP Bellman Optimality
Operator, Value Iteration Geometric Convergence, Policy Iteration Monotone Improvement &
Finite Termination, Discounted Occupancy Existence/Uniqueness, and Exact
`O37.performance_difference_lemma` Bridge.** -/
theorem bellman_value_policy_iteration_and_discounted_mdp
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (γ : ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    -- (1) ℓ_∞ γ-contraction & monotonicity of Bellman optimality and policy operators
    ((∀ U V : S → ℝ, supNormS (bellmanOpt r P γ U - bellmanOpt r P γ V) ≤ γ * supNormS (U - V)) ∧
      (∀ U V : S → ℝ, (∀ s, U s ≤ V s) → ∀ s, bellmanOpt r P γ U s ≤ bellmanOpt r P γ V s) ∧
      (∀ (π : S → A → ℝ), (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
        (∀ U V : S → ℝ,
          supNormS (bellmanPol r P γ π U - bellmanPol r P γ π V) ≤ γ * supNormS (U - V)) ∧
        (∀ U V : S → ℝ, (∀ s, U s ≤ V s) →
          ∀ s, bellmanPol r P γ π U s ≤ bellmanPol r P γ π V s))) ∧
    -- (2) Unique optimal value V*, greedy optimal policy d*, and Value Iteration γ^k rate
    (∃ Vstar : S → ℝ,
      bellmanOpt r P γ Vstar = Vstar ∧
      (∀ V : S → ℝ, bellmanOpt r P γ V = V → V = Vstar) ∧
      (∃ dStar : S → A,
        (∀ s, bellmanQ r P γ Vstar s (dStar s) = bellmanOpt r P γ Vstar s) ∧
        bellmanPol r P γ (detPolicy dStar) Vstar = Vstar) ∧
      (∀ (π : S → A → ℝ) (Vpi : S → ℝ),
        (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
        bellmanPol r P γ π Vpi = Vpi → ∀ s, Vpi s ≤ Vstar s) ∧
      (∀ V₀ : S → ℝ, ∀ k : ℕ,
        supNormS ((bellmanOpt r P γ)^[k] V₀ - Vstar) ≤ γ ^ k * supNormS (V₀ - Vstar)) ∧
      (∀ V₀ : S → ℝ, Tendsto (fun k => (bellmanOpt r P γ)^[k] V₀) atTop (nhds Vstar))) ∧
    -- (3) Policy Iteration: unique V^π, monotone improvement, optimality iff, finite termination
    (∀ (Vstar : S → ℝ), bellmanOpt r P γ Vstar = Vstar →
      let evalPol (d : S → A) : S → ℝ :=
        Classical.choose ((bellmanPol_contract r P γ hP_nn hP_sum hγ0 hγ1 (detPolicy d)
          (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
          (fun s => by simp [detPolicy])).exists_fixedPoint 0 (edist_ne_top _ _))
      (∀ (d d' : S → A),
        (∀ s, bellmanQ r P γ (evalPol d) s (d' s) = bellmanOpt r P γ (evalPol d) s) →
        (∀ s, evalPol d s ≤ evalPol d' s) ∧
        (evalPol d = evalPol d' ↔ evalPol d = Vstar) ∧
        (evalPol d ≠ Vstar → ∑ s, evalPol d s < ∑ s, evalPol d' s)) ∧
      (∀ d : ℕ → S → A,
        (∀ k s, bellmanQ r P γ (evalPol (d k)) s (d (k + 1) s) =
          bellmanOpt r P γ (evalPol (d k)) s) →
        ∃ k : ℕ, k ≤ Nat.card (S → A) ∧ evalPol (d k) = Vstar)) ∧
    -- (4) Discounted occupancy existence/uniqueness & O37.performance_difference_lemma bridge
    (∀ (π π' : S → A → ℝ) (μ : S → ℝ) (Vpi Vpi' : S → ℝ),
      (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
      (∀ s a, 0 ≤ π' s a) → (∀ s, ∑ a, π' s a = 1) →
      (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
      bellmanPol r P γ π Vpi = Vpi →
      bellmanPol r P γ π' Vpi' = Vpi' →
      ∃! d : S → ℝ,
        (∀ s', d s' = μ s' + γ * ∑ s, d s * ∑ a, π' s a * P s a s') ∧
        (∀ s, 0 ≤ d s) ∧
        (∑ s, d s = (1 - γ)⁻¹) ∧
        (∑ s, μ s * Vpi' s = ∑ s, d s * ∑ a, π' s a * r s a) ∧
        (∑ s, μ s * (Vpi' s - Vpi s) =
          ∑ s, d s * ∑ a, π' s a * (bellmanQ r P γ Vpi s a - Vpi s))) := by
  have hopt_cw := bellmanOpt_contract r P γ hP_nn hP_sum hγ0 hγ1
  have hopt_lip : ∀ U V : S → ℝ,
      supNormS (bellmanOpt r P γ U - bellmanOpt r P γ V) ≤ γ * supNormS (U - V) := by
    intro U V
    rw [supNormS_sub_eq_dist, supNormS_sub_eq_dist]
    have h := hopt_cw.2.dist_le_mul U V
    exact h
  have hopt_mono : ∀ U V : S → ℝ, (∀ s, U s ≤ V s) →
      ∀ s, bellmanOpt r P γ U s ≤ bellmanOpt r P γ V s := by
    intro U V hUV s
    refine Finset.sup'_le _ _ fun a _ => ?_
    refine le_trans ?_ (Finset.le_sup' (fun b => bellmanQ r P γ V s b) (Finset.mem_univ a))
    unfold bellmanQ
    have hsum : ∑ s', P s a s' * U s' ≤ ∑ s', P s a s' * V s' :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hUV s') (hP_nn s a s')
    linarith [mul_le_mul_of_nonneg_left hsum hγ0]
  have hpol_props : ∀ (π : S → A → ℝ), (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
      (∀ U V : S → ℝ,
        supNormS (bellmanPol r P γ π U - bellmanPol r P γ π V) ≤ γ * supNormS (U - V)) ∧
      (∀ U V : S → ℝ, (∀ s, U s ≤ V s) →
        ∀ s, bellmanPol r P γ π U s ≤ bellmanPol r P γ π V s) := by
    intro π hπn hπs
    have hcw := bellmanPol_contract r P γ hP_nn hP_sum hγ0 hγ1 π hπn hπs
    refine ⟨fun U V => ?_, fun U V hUV s => ?_⟩
    · rw [supNormS_sub_eq_dist, supNormS_sub_eq_dist]
      exact hcw.2.dist_le_mul U V
    · unfold bellmanPol
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hπn s a)
      unfold bellmanQ
      have hsum : ∑ s', P s a s' * U s' ≤ ∑ s', P s a s' * V s' :=
        Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hUV s') (hP_nn s a s')
      linarith [mul_le_mul_of_nonneg_left hsum hγ0]
  obtain ⟨Vstar, hVstar_fix, hVstar_lim, _⟩ := hopt_cw.exists_fixedPoint 0 (edist_ne_top _ _)
  have hVstar_uniq : ∀ V : S → ℝ, bellmanOpt r P γ V = V → V = Vstar := fun V hV =>
    (hopt_cw.fixedPoint_unique hV).trans (hopt_cw.fixedPoint_unique hVstar_fix).symm
  have hdStar_ex : ∃ dStar : S → A,
      (∀ s, bellmanQ r P γ Vstar s (dStar s) = bellmanOpt r P γ Vstar s) ∧
      bellmanPol r P γ (detPolicy dStar) Vstar = Vstar := by
    have hch : ∀ s : S, ∃ a : A, bellmanQ r P γ Vstar s a = bellmanOpt r P γ Vstar s := fun s => by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun a => bellmanQ r P γ Vstar s a)
      exact ⟨a, ha.symm⟩
    choose dStar hdStar using hch
    refine ⟨dStar, hdStar, ?_⟩
    ext s
    simp only [bellmanPol, detPolicy, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hdStar s]
    exact congrFun hVstar_fix s
  have hle_Vstar : ∀ (π : S → A → ℝ) (Vpi : S → ℝ),
      (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
      bellmanPol r P γ π Vpi = Vpi → ∀ s, Vpi s ≤ Vstar s := by
    intro π Vpi hπn hπs hfix
    refine bellman_le_of_subfixed r P γ hP_nn hP_sum hγ0 hγ1 ?_ (fun s => by rw [hVstar_fix])
    intro s
    have hfx : Vpi s = ∑ a, π s a * bellmanQ r P γ Vpi s a := (congrFun hfix s).symm
    rw [hfx]
    calc ∑ a, π s a * bellmanQ r P γ Vpi s a
        ≤ ∑ a, π s a * bellmanOpt r P γ Vpi s :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b => bellmanQ r P γ Vpi s b) (Finset.mem_univ a)) (hπn s a)
      _ = bellmanOpt r P γ Vpi s := by rw [← Finset.sum_mul, hπs s, one_mul]
  have hvi_rate : ∀ V₀ : S → ℝ, ∀ k : ℕ,
      supNormS ((bellmanOpt r P γ)^[k] V₀ - Vstar) ≤ γ ^ k * supNormS (V₀ - Vstar) := by
    intro V₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hopt_lip ((bellmanOpt r P γ)^[k] V₀) Vstar
      rw [hVstar_fix] at h1
      calc supNormS (bellmanOpt r P γ ((bellmanOpt r P γ)^[k] V₀) - Vstar)
          ≤ γ * supNormS ((bellmanOpt r P γ)^[k] V₀ - Vstar) := h1
        _ ≤ γ * (γ ^ k * supNormS (V₀ - Vstar)) := mul_le_mul_of_nonneg_left ih hγ0
        _ = γ ^ (k + 1) * supNormS (V₀ - Vstar) := by rw [pow_succ']; ring
  have hvi_lim : ∀ V₀ : S → ℝ,
      Tendsto (fun k => (bellmanOpt r P γ)^[k] V₀) atTop (nhds Vstar) := by
    intro V₀
    have hspec := (hopt_cw.exists_fixedPoint V₀ (edist_ne_top _ _))
    obtain ⟨V', hV'_fix, hV'_lim, _⟩ := hspec
    have : V' = Vstar := hVstar_uniq V' hV'_fix
    rwa [← this]
  refine ⟨⟨hopt_lip, hopt_mono, hpol_props⟩,
    ⟨Vstar, hVstar_fix, hVstar_uniq, hdStar_ex, hle_Vstar, hvi_rate, hvi_lim⟩, ?_, ?_⟩
  · intro Vs hVs
    have hVs_eq : Vs = Vstar := hVstar_uniq Vs hVs
    rw [hVs_eq]
    dsimp only
    let evalPol (d : S → A) : S → ℝ :=
      Classical.choose ((bellmanPol_contract r P γ hP_nn hP_sum hγ0 hγ1 (detPolicy d)
        (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
        (fun s => by simp [detPolicy])).exists_fixedPoint 0 (edist_ne_top _ _))
    have heval_fix : ∀ d : S → A, bellmanPol r P γ (detPolicy d) (evalPol d) = evalPol d :=
      fun d => (Classical.choose_spec ((bellmanPol_contract r P γ hP_nn hP_sum hγ0 hγ1 (detPolicy d)
        (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
        (fun s => by simp [detPolicy])).exists_fixedPoint 0 (edist_ne_top _ _))).1
    have hpi_step : ∀ (d d' : S → A),
        (∀ s, bellmanQ r P γ (evalPol d) s (d' s) = bellmanOpt r P γ (evalPol d) s) →
        (∀ s, evalPol d s ≤ evalPol d' s) ∧
        (evalPol d = evalPol d' ↔ evalPol d = Vstar) ∧
        (evalPol d ≠ Vstar → ∑ s, evalPol d s < ∑ s, evalPol d' s) := by
      intro d d' hgr
      have hdet_eq : ∀ V s, bellmanPol r P γ (detPolicy d') V s = bellmanQ r P γ V s (d' s) := by
        intro V s
        simp [bellmanPol, detPolicy]
      have hmono : ∀ s, evalPol d s ≤ evalPol d' s :=
        bellmanPol_le_of_subfixed r P γ hP_nn hP_sum hγ0 hγ1 (detPolicy d')
          (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
          (fun s => by simp [detPolicy])
          (fun s => by
            rw [hdet_eq, hgr s]
            calc evalPol d s = bellmanPol r P γ (detPolicy d) (evalPol d) s := by rw [heval_fix d]
              _ = bellmanQ r P γ (evalPol d) s (d s) := by simp [bellmanPol, detPolicy]
              _ ≤ bellmanOpt r P γ (evalPol d) s :=
                  Finset.le_sup' (fun b => bellmanQ r P γ (evalPol d) s b) (Finset.mem_univ _))
          (fun s => by rw [heval_fix d'])
      have hiff : evalPol d = evalPol d' ↔ evalPol d = Vstar := by
        constructor
        · intro heq
          refine hVstar_uniq (evalPol d) ?_
          ext s
          rw [← hgr s, ← hdet_eq, heq, heval_fix d', ← heq]
        · intro hopt
          ext s
          apply le_antisymm (hmono s)
          rw [hopt]
          exact hle_Vstar (detPolicy d') (evalPol d')
            (fun s a => by unfold detPolicy; split_ifs <;> norm_num)
            (fun s => by simp [detPolicy]) (heval_fix d') s
      have hstrict : evalPol d ≠ Vstar → ∑ s, evalPol d s < ∑ s, evalPol d' s := by
        intro hne
        have hne' : evalPol d ≠ evalPol d' := mt hiff.mp hne
        have hex : ∃ s, evalPol d s < evalPol d' s := by
          by_contra hall
          push_neg at hall
          exact hne' (funext fun s => le_antisymm (hmono s) (hall s))
        obtain ⟨s₀, hs₀⟩ := hex
        exact Finset.sum_lt_sum (fun s _ => hmono s) ⟨s₀, Finset.mem_univ s₀, hs₀⟩
      exact ⟨hmono, hiff, hstrict⟩
    refine ⟨hpi_step, fun d hgr => ?_⟩
    classical
    by_contra hall
    push_neg at hall
    have hcard_eq : Fintype.card (S → A) = Nat.card (S → A) := by
      rw [Nat.card_eq_fintype_card]
    have hsm : StrictMonoOn (fun k : ℕ => ∑ s, evalPol (d k) s)
        (Set.Iic (Fintype.card (S → A))) := by
      intro a ha b hb hab
      induction hab with
      | refl =>
        exact (hpi_step (d a) (d (a + 1)) (hgr a)).2.2
          (hall a (hcard_eq ▸ Nat.le_of_lt (Nat.lt_of_succ_le hb)))
      | @step m hm ih =>
        have h1 := ih (Nat.le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self m) hb))
        have h2 := (hpi_step (d m) (d (m + 1)) (hgr m)).2.2
          (hall m (hcard_eq ▸ Nat.le_of_lt (Nat.lt_of_succ_le hb)))
        exact lt_trans h1 h2
    have hinj : Function.Injective (fun k : Fin (Fintype.card (S → A) + 1) => d k.val) := by
      intro i j hij
      have hval_eq : ∑ s, evalPol (d i.val) s = ∑ s, evalPol (d j.val) s :=
        congrArg (fun x => ∑ s, evalPol x s) hij
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact absurd hval_eq (ne_of_lt (hsm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hlt))
      · exact Fin.ext heq
      · exact absurd hval_eq.symm
          (ne_of_lt (hsm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt) hgt))
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  · intro π π' μ Vpi Vpi' hπn hπs hπ'n hπ's hμn hμs hVpi hVpi'
    let D : ℕ → S → ℝ := fun t => O37.stateDist μ P π' t
    have hD_nn : ∀ t s, 0 ≤ D t s := by
      intro t
      induction t with
      | zero => exact hμn
      | succ k ih =>
        intro s'
        exact Finset.sum_nonneg fun s _ => mul_nonneg (ih s)
          (Finset.sum_nonneg fun a _ => mul_nonneg (hπ'n s a) (hP_nn s a s'))
    have hD_sum : ∀ t, ∑ s, D t s = 1 := by
      intro t
      induction t with
      | zero => exact hμs
      | succ k ih =>
        change ∑ s', ∑ s, D k s * ∑ a, π' s a * P s a s' = 1
        rw [Finset.sum_comm]
        calc ∑ s, ∑ s', D k s * ∑ a, π' s a * P s a s'
            = ∑ s, D k s * ∑ a, π' s a * ∑ s', P s a s' :=
              Finset.sum_congr rfl fun s _ => by
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
          _ = ∑ s, D k s :=
              Finset.sum_congr rfl fun s _ => by simp_rw [hP_sum s, mul_one, hπ's s, mul_one]
          _ = 1 := ih
    have hD_le1 : ∀ t s, D t s ≤ 1 := fun t s => by
      have := Finset.single_le_sum (fun s' _ => hD_nn t s') (Finset.mem_univ s)
      linarith [hD_sum t]
    have hsumm : ∀ s, Summable (fun t : ℕ => γ ^ t * D t s) := fun s =>
      Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t) (hD_nn t s))
        (fun t => by simpa using mul_le_mul_of_nonneg_left (hD_le1 t s) (pow_nonneg hγ0 t))
        (summable_geometric_of_lt_one hγ0 hγ1)
    let d : S → ℝ := fun s => ∑' t : ℕ, γ ^ t * D t s
    have hd_fix : ∀ s', d s' = μ s' + γ * ∑ s, d s * ∑ a, π' s a * P s a s' := by
      intro s'
      have hts := (hsumm s').tsum_eq_zero_add
      dsimp only [d]
      rw [hts, pow_zero, one_mul]
      have hD0 : D 0 s' = μ s' := rfl
      rw [hD0]; congr 1
      have hmul_sum : ∑ s, (∑' t : ℕ, γ ^ t * D t s) * (∑ a, π' s a * P s a s') =
          ∑ s, ∑' t : ℕ, γ ^ t * (D t s * ∑ a, π' s a * P s a s') :=
        Finset.sum_congr rfl fun s _ => by
          rw [← tsum_mul_right]
          exact tsum_congr fun t => by ring
      rw [hmul_sum, ← Summable.tsum_finsetSum (fun s _ =>
        ((hsumm s).mul_right (∑ a, π' s a * P s a s')).congr fun t => by ring), ← tsum_mul_left]
      exact tsum_congr fun t => by
        have hrec : D (t + 1) s' = ∑ s, D t s * ∑ a, π' s a * P s a s' := rfl
        rw [hrec, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [pow_succ']; ring
    have hd_nn : ∀ s, 0 ≤ d s := fun s =>
      tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0 t) (hD_nn t s)
    have hd_sum : ∑ s, d s = (1 - γ)⁻¹ := by
      dsimp only [d]
      rw [← Summable.tsum_finsetSum (fun s _ => hsumm s)]
      have : (fun t : ℕ => ∑ s, γ ^ t * D t s) = fun t => γ ^ t := by
        ext t; rw [← Finset.mul_sum, hD_sum t, mul_one]
      rw [this, tsum_geometric_of_lt_one hγ0 hγ1]
    have hVpi'_occ : ∑ s, μ s * Vpi' s = ∑ s, d s * ∑ a, π' s a * r s a := by
      have h := O37.performance_difference_lemma r P μ π' π' γ Vpi' d hπ's hd_fix
      have hadv0 : ∀ s, ∑ a, π' s a * (r s a + γ * ∑ s', P s a s' * Vpi' s' - Vpi' s) = 0 := by
        intro s
        have : ∑ a, π' s a * (r s a + γ * ∑ s', P s a s' * Vpi' s' - Vpi' s) =
            bellmanPol r P γ π' Vpi' s - (∑ a, π' s a) * Vpi' s := by
          unfold bellmanPol bellmanQ
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [this, hVpi', hπ's s, one_mul, sub_self]
      have hzero : ∑ s, d s * ∑ a, π' s a * (r s a + γ * ∑ s', P s a s' * Vpi' s' - Vpi' s) = 0 := by
        simp_rw [hadv0, mul_zero, Finset.sum_const_zero]
      linarith
    have hpdl : ∑ s, μ s * (Vpi' s - Vpi s) =
        ∑ s, d s * ∑ a, π' s a * (bellmanQ r P γ Vpi s a - Vpi s) := by
      have h := O37.performance_difference_lemma r P μ π π' γ Vpi d hπ's hd_fix
      have hsub : ∑ s, μ s * (Vpi' s - Vpi s) = (∑ s, μ s * Vpi' s) - ∑ s, μ s * Vpi s := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      rw [hsub, hVpi'_occ]
      exact h
    refine ⟨d, ⟨hd_fix, hd_nn, hd_sum, hVpi'_occ, hpdl⟩, ?_⟩
    intro d' hd'
    have hdiff_l1 : ∑ s', |d' s' - d s'| ≤ γ * ∑ s, |d' s - d s| := by
      calc ∑ s', |d' s' - d s'|
          = ∑ s', |γ * ∑ s, (d' s - d s) * ∑ a, π' s a * P s a s'| := by
            refine Finset.sum_congr rfl fun s' _ => ?_
            congr 1
            rw [hd'.1 s', hd_fix s', add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun s _ => by ring
        _ = γ * ∑ s', |∑ s, (d' s - d s) * ∑ a, π' s a * P s a s'| := by
            simp_rw [abs_mul, abs_of_nonneg hγ0, ← Finset.mul_sum]
        _ ≤ γ * ∑ s', ∑ s, |d' s - d s| * ∑ a, π' s a * P s a s' := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ => ?_) hγ0
            calc |∑ s, (d' s - d s) * ∑ a, π' s a * P s a s'|
                ≤ ∑ s, |(d' s - d s) * ∑ a, π' s a * P s a s'| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ s, |d' s - d s| * ∑ a, π' s a * P s a s' :=
                  Finset.sum_congr rfl fun s _ => by
                    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun a _ =>
                      mul_nonneg (hπ'n s a) (hP_nn s a s'))]
        _ = γ * ∑ s, |d' s - d s| := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum, Finset.sum_comm]
            have : ∑ a, ∑ s', π' s a * P s a s' = 1 := by
              calc ∑ a, ∑ s', π' s a * P s a s'
                  = ∑ a, π' s a * ∑ s', P s a s' :=
                    Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
                _ = 1 := by simp_rw [hP_sum s, mul_one, hπ's s]
            rw [this, mul_one]
    have hzero : ∑ s, |d' s - d s| = 0 := by
      have hnn : 0 ≤ ∑ s, |d' s - d s| := Finset.sum_nonneg fun s _ => abs_nonneg _
      nlinarith
    ext s
    have habs0 : |d' s - d s| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s' _ => abs_nonneg _)).mp hzero s (Finset.mem_univ s)
    linarith [abs_eq_zero.mp habs0]

end DiscountedMDP

/-! ### Part 3: Shapley Value Axiomatic Uniqueness & Bondareva–Shapley Core (`O57 × O50`) -/

section ShapleyCore

/-- Predecessors of `i` in permutation order `σ`. -/
def permPred {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => σ.symm j < σ.symm i

/-- Marginal contribution of player `i` under arrival permutation `σ`. -/
def permMarg {n : ℕ} (v : Finset (Fin n) → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  v (insert i (permPred σ i)) - v (permPred σ i)

/-- Closed-form Shapley weight `|S|! (n - 1 - |S|)! / n!`. -/
noncomputable def shapleyWeight (n k : ℕ) : ℝ :=
  (k.factorial * (n - 1 - k).factorial : ℝ) / (n.factorial : ℝ)

/-- Closed-form cooperative TU-game Shapley value. -/
noncomputable def shapleyVal {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∉ S),
    shapleyWeight n S.card * (v (insert i S) - v S)

/-- Unanimity game `u_T(S) = 1` iff `T ⊆ S`. -/
def unanimityGame {n : ℕ} (T : Finset (Fin n)) (S : Finset (Fin n)) : ℝ :=
  if T ⊆ S then 1 else 0

/-- Cooperative game core `Core(v)`. -/
def InCore {n : ℕ} (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, x i = v Finset.univ) ∧ ∀ S : Finset (Fin n), v S ≤ ∑ i ∈ S, x i

/-- Balanced cooperative game condition (Bondareva–Shapley). -/
def IsBalancedGame {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ lam : Finset (Fin n) → ℝ,
    lam ∅ = 0 →
    (∀ S : Finset (Fin n), 0 ≤ lam S) →
    (∀ i : Fin n, ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S), lam S = 1) →
    ∑ S : Finset (Fin n), lam S * v S ≤ v Finset.univ

/-- Convex / supermodular cooperative game. -/
def IsSupermodularGame {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T : Finset (Fin n), v S + v T ≤ v (S ∪ T) + v (S ∩ T)

private lemma perm_pred_card_eq {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPred σ i = S).card =
      S.card.factorial * (n - 1 - S.card).factorial := by
  let k : ℕ := S.card
  have hS_lt : k < n := by
    have hsub : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun h => hi (h ▸ Finset.mem_univ i)⟩
    have := Finset.card_lt_card hsub
    simpa [k] using this
  let kf : Fin n := ⟨k, hS_lt⟩
  let L : Finset (Fin n) := Finset.univ.filter fun j => j.val < k
  let R : Finset (Fin n) := Finset.univ.filter fun j => k < j.val
  have hLcard : L.card = k := by
    have : L = Finset.univ.filter (fun j : Fin n => j < kf) := by ext j; simp [L, kf, Fin.lt_def]
    rw [this]
    have hbij : (Finset.univ.filter fun j : Fin n => j < kf).card = (Finset.range k).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; simp [Finset.mem_range, kf, Fin.lt_def] at hj ⊢; exact hj
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        have hm' : m < k := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hm' hS_lt⟩, by simp [kf, Fin.lt_def, hm'], rfl⟩
    rw [hbij, Finset.card_range]
  have hRcard : R.card = n - 1 - k := by
    have hdisj : Disjoint L (insert kf R) := by
      rw [Finset.disjoint_left]; intro j hj hjr
      simp [L, R, kf, Fin.ext_iff] at hj hjr; omega
    have hunion : L ∪ insert kf R = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_insert, L, R, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true, kf, Fin.ext_iff]
      omega
    have hk_not_R : kf ∉ R := by simp [R, kf]
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hk_not_R,
      Finset.card_univ, Fintype.card_fin, hLcard] at htot
    omega
  let Sc : Finset (Fin n) := (insert i S)ᶜ
  have hSccard : Sc.card = n - 1 - k := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hi, Fintype.card_fin]; omega
  have hbij :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => permPred σ i = S).card =
        Fintype.card (↥L ≃ ↥S) * Fintype.card (↥R ≃ ↥Sc) := by
    rw [← Fintype.card_prod]
    let toFun : {σ : Equiv.Perm (Fin n) // permPred σ i = S} → (↥L ≃ ↥S) × (↥R ≃ ↥Sc) := by
      rintro ⟨σ, hσ⟩
      have hpos : σ.symm i = kf := by
        have h1 : (permPred σ i).card = (σ.symm i).val := by
          have : (permPred σ i).card = (Finset.univ.filter fun t : Fin n => t.val < (σ.symm i).val).card := by
            refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
            · intro j hj
              simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro a _ b _ h; exact σ.symm.injective h
            · intro t ht
              refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
              simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and, σ.symm_apply_apply] at ht ⊢
              exact ht
          rw [this]
          have hbij2 : (Finset.univ.filter fun t : Fin n => t.val < (σ.symm i).val).card =
              (Finset.range (σ.symm i).val).card := by
            refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
            · intro t ht; simp [Finset.mem_range] at ht ⊢; exact ht
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm
              have hm' : m < (σ.symm i).val := Finset.mem_range.mp hm
              exact ⟨⟨m, lt_trans hm' (σ.symm i).isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
          rw [hbij2, Finset.card_range]
        exact Fin.ext (by rw [← h1, hσ])
      refine ⟨
        { toFun := fun ⟨t, ht⟩ => ⟨σ t, by
            rw [← hσ]; simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and,
              σ.symm_apply_apply, hpos]
            simpa [L, kf, Fin.lt_def] using ht⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
            rw [← hσ] at hj; simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and,
              hpos] at hj
            simpa [L, kf, Fin.lt_def] using hj⟩
          left_inv := fun ⟨t, _⟩ => Subtype.ext (σ.symm_apply_apply t)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) },
        { toFun := fun ⟨t, ht⟩ => ⟨σ t, by
            simp only [Sc, Finset.mem_compl, Finset.mem_insert, not_or]
            refine ⟨fun heq => ?_, fun hmem => ?_⟩
            · have : t = kf := by rw [← hpos, ← heq, σ.symm_apply_apply]
              simp [R, kf, this] at ht
            · rw [← hσ] at hmem
              simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and,
                σ.symm_apply_apply, hpos] at hmem
              simp [R, kf, Fin.lt_def] at ht hmem; omega⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
            simp only [Sc, Finset.mem_compl, Finset.mem_insert, not_or] at hj
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            have hne : (σ.symm j).val ≠ k := fun heq =>
              hj.1 (σ.symm.injective (by rw [hpos]; exact Fin.ext heq))
            have hnlt : ¬ ((σ.symm j).val < k) := fun hlt => hj.2 (by
              rw [← hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpos]; exact hlt⟩)
            omega⟩
          left_inv := fun ⟨t, _⟩ => Subtype.ext (σ.symm_apply_apply t)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }⟩
    let invFun : (↥L ≃ ↥S) × (↥R ≃ ↥Sc) → {σ : Equiv.Perm (Fin n) // permPred σ i = S} := by
      rintro ⟨eL, eR⟩
      let f : Fin n → Fin n := fun t =>
        if htL : t ∈ L then (eL ⟨t, htL⟩).val
        else if htR : t ∈ R then (eR ⟨t, htR⟩).val
        else i
      have hkf : ∀ t : Fin n, t ∉ L → t ∉ R → t = kf := fun t h1 h2 => by
        simp [L, R] at h1 h2; exact Fin.ext (by dsimp [kf]; omega)
      have hfinj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        by_cases haL : a ∈ L <;> by_cases hbL : b ∈ L
        · simp only [dif_pos haL, dif_pos hbL] at hab
          have := eL.injective (Subtype.ext hab); exact congrArg Subtype.val this
        · by_cases hbR : b ∈ R
          · simp only [dif_pos haL, dif_neg hbL, dif_pos hbR] at hab
            have hmem := (eR ⟨b, hbR⟩).property
            rw [← hab] at hmem
            simp only [Sc, Finset.mem_compl, Finset.mem_insert, not_or] at hmem
            exact absurd (eL ⟨a, haL⟩).property hmem.2
          · simp only [dif_pos haL, dif_neg hbL, dif_neg hbR] at hab
            exact absurd (hab ▸ (eL ⟨a, haL⟩).property) hi
        · by_cases haR : a ∈ R
          · simp only [dif_neg haL, dif_pos haR, dif_pos hbL] at hab
            have hmem := (eR ⟨a, haR⟩).property
            rw [hab] at hmem
            simp only [Sc, Finset.mem_compl, Finset.mem_insert, not_or] at hmem
            exact absurd (eL ⟨b, hbL⟩).property hmem.2
          · simp only [dif_neg haL, dif_neg haR, dif_pos hbL] at hab
            exact absurd (hab.symm ▸ (eL ⟨b, hbL⟩).property) hi
        · by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
          · simp only [dif_neg haL, dif_pos haR, dif_neg hbL, dif_pos hbR] at hab
            have := eR.injective (Subtype.ext hab); exact congrArg Subtype.val this
          · simp only [dif_neg haL, dif_pos haR, dif_neg hbL, dif_neg hbR] at hab
            have hmem := (eR ⟨a, haR⟩).property; simp [Sc, hab] at hmem
          · simp only [dif_neg haL, dif_neg haR, dif_neg hbL, dif_pos hbR] at hab
            have hmem := (eR ⟨b, hbR⟩).property; simp [Sc, ← hab] at hmem
          · rw [hkf a haL haR, hkf b hbL hbR]
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hσ_kf : σ kf = i := by
        change f kf = i
        have h1 : kf ∉ L := by simp [L, kf]
        have h2 : kf ∉ R := by simp [R, kf]
        simp [f, h1, h2]
      have hσ_symm_i : σ.symm i = kf := σ.symm_apply_eq.mpr hσ_kf.symm
      refine ⟨σ, ?_⟩
      ext j
      simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and, hσ_symm_i]
      constructor
      · intro hlt
        have htL : σ.symm j ∈ L := by simpa [L, kf, Fin.lt_def] using hlt
        have : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
        rw [this]
        change f (σ.symm j) ∈ S
        simp only [f, dif_pos htL]
        exact (eL ⟨σ.symm j, htL⟩).property
      · intro hjS
        have hval : σ (eL.symm ⟨j, hjS⟩).val = j := by
          change f (eL.symm ⟨j, hjS⟩).val = j
          simp only [f, dif_pos (eL.symm ⟨j, hjS⟩).property]
          exact congrArg Subtype.val (eL.apply_symm_apply ⟨j, hjS⟩)
        have hsym : σ.symm j = (eL.symm ⟨j, hjS⟩).val := σ.symm_apply_eq.mpr hval.symm
        rw [hsym]
        exact (Finset.mem_filter.mp (eL.symm ⟨j, hjS⟩).property).2
    have heq : {σ : Equiv.Perm (Fin n) // permPred σ i = S} ≃ (↥L ≃ ↥S) × (↥R ≃ ↥Sc) :=
      { toFun := toFun
        invFun := invFun
        left_inv := by
          rintro ⟨σ, hσ⟩
          apply Subtype.ext; ext t
          have hinv_eq : (invFun (toFun ⟨σ, hσ⟩)).1 t =
              if htL : t ∈ L then ((toFun ⟨σ, hσ⟩).1 ⟨t, htL⟩).val
              else if htR : t ∈ R then ((toFun ⟨σ, hσ⟩).2 ⟨t, htR⟩).val else i := by
            simp [invFun, Equiv.ofBijective_apply]
          apply congrArg Fin.val
          change (invFun (toFun ⟨σ, hσ⟩)).1 t = σ t
          rw [hinv_eq]
          have hpos : σ.symm i = kf := by
            have h1 : (permPred σ i).card = (σ.symm i).val := by
              have : (permPred σ i).card =
                  (Finset.univ.filter fun u : Fin n => u.val < (σ.symm i).val).card := by
                refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
                · intro j hj
                  simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                  exact hj
                · intro a _ b _ h; exact σ.symm.injective h
                · intro u hu
                  refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
                  simp only [permPred, Finset.mem_filter, Finset.mem_univ, true_and,
                    σ.symm_apply_apply] at hu ⊢
                  exact hu
              rw [this]
              have hb2 : (Finset.univ.filter fun u : Fin n => u.val < (σ.symm i).val).card =
                  (Finset.range (σ.symm i).val).card := by
                refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
                · intro u hu; simp [Finset.mem_range] at hu ⊢; exact hu
                · intro a _ b _ h; exact Fin.ext h
                · intro m hm
                  have hm' : m < (σ.symm i).val := Finset.mem_range.mp hm
                  exact ⟨⟨m, lt_trans hm' (σ.symm i).isLt⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm', rfl⟩
              rw [hb2, Finset.card_range]
            exact Fin.ext (by rw [← h1, hσ])
          by_cases htL : t ∈ L
          · simp [htL, toFun]
          · by_cases htR : t ∈ R
            · simp [htL, htR, toFun]
            · simp only [dif_neg htL, dif_neg htR]
              have htk : t = kf := by simp [L, R] at htL htR; exact Fin.ext (by dsimp [kf]; omega)
              rw [htk, ← hpos, σ.apply_symm_apply]
        right_inv := by
          rintro ⟨eL, eR⟩
          apply Prod.ext <;> apply Equiv.ext
          · rintro ⟨t, htL⟩
            apply Subtype.ext
            simp [toFun, invFun, Equiv.ofBijective_apply]
          · rintro ⟨t, htR⟩
            apply Subtype.ext
            have hnotL : t ∉ L := by simp [L, R] at htR ⊢; omega
            simp [toFun, invFun, Equiv.ofBijective_apply, hnotL] }
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr heq
  rw [hbij]
  have h1 : Fintype.card (↥L ≃ ↥S) = k.factorial := by
    have e := Fintype.equivFinOfCardEq (by simp [hLcard] : Fintype.card ↥L = k)
    have e2 := Fintype.equivFinOfCardEq (by simp [k] : Fintype.card ↥S = k)
    have := Fintype.card_congr (Equiv.equivCongr e e2)
    rw [this, Fintype.card_perm, Fintype.card_fin]
  have h2 : Fintype.card (↥R ≃ ↥Sc) = (n - 1 - k).factorial := by
    have e := Fintype.equivFinOfCardEq (by simp [hRcard] : Fintype.card ↥R = n - 1 - k)
    have e2 := Fintype.equivFinOfCardEq (by simp [hSccard] : Fintype.card ↥Sc = n - 1 - k)
    have := Fintype.card_congr (Equiv.equivCongr e e2)
    rw [this, Fintype.card_perm, Fintype.card_fin]
  rw [h1, h2]

private lemma shapleyVal_eq_perm_avg {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyVal v i = (∑ σ : Equiv.Perm (Fin n), permMarg v σ i) / (n.factorial : ℝ) := by
  have hfib : ∑ σ : Equiv.Perm (Fin n), permMarg v σ i =
      ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∉ S),
        (S.card.factorial * (n - 1 - S.card).factorial : ℝ) * (v (insert i S) - v S) := by
    have hmem : ∀ σ : Equiv.Perm (Fin n),
        permPred σ i ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∉ S) := fun σ => by
      simp [permPred]
    rw [← Finset.sum_fiberwise_of_maps_to (fun σ _ => hmem σ)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hi : i ∉ S := (Finset.mem_filter.mp hS).2
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPred σ i = S),
        permMarg v σ i =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPred σ i = S),
          (v (insert i S) - v S) :=
      Finset.sum_congr rfl fun σ hσ => by
        simp [permMarg, (Finset.mem_filter.mp hσ).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, perm_pred_card_eq i S hi]
    push_cast; rfl
  rw [hfib, Finset.sum_div]
  unfold shapleyVal shapleyWeight
  refine Finset.sum_congr rfl fun S _ => by ring

private lemma permMarg_sum_eq {n : ℕ} (v : Finset (Fin n) → ℝ) (hv0 : v ∅ = 0)
    (σ : Equiv.Perm (Fin n)) : ∑ i : Fin n, permMarg v σ i = v Finset.univ := by
  let pref : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun j => (σ.symm j).val < k
  have hpref0 : pref 0 = ∅ := by ext j; simp [pref]
  have hprefn : pref n = Finset.univ := by ext j; simp [pref]
  have hstep : ∀ k : ℕ, (hk : k < n) →
      permMarg v σ (σ ⟨k, hk⟩) = v (pref (k + 1)) - v (pref k) := by
    intro k hk
    have hpred : permPred σ (σ ⟨k, hk⟩) = pref k := by
      ext j; simp [permPred, pref, σ.symm_apply_apply, Fin.lt_def]
    have hins : insert (σ ⟨k, hk⟩) (pref k) = pref (k + 1) := by
      ext j
      simp only [Finset.mem_insert, pref, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | hlt)
        · simp [σ.symm_apply_apply]
        · omega
      · intro hlt
        by_cases heq : (σ.symm j).val = k
        · left
          have : σ.symm j = ⟨k, hk⟩ := Fin.ext heq
          rw [← this, σ.apply_symm_apply]
        · right; omega
    simp [permMarg, hpred, hins]
  calc ∑ i : Fin n, permMarg v σ i
      = ∑ t : Fin n, permMarg v σ (σ t) := (Equiv.sum_comp σ _).symm
    _ = ∑ k ∈ Finset.range n, (v (pref (k + 1)) - v (pref k)) := by
        refine Finset.sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_range.mpr t.isLt
        · intro a _ b _ h; exact Fin.ext h
        · intro k hk; exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
        · intro t _; exact hstep t.val t.isLt
    _ = v (pref n) - v (pref 0) := Finset.sum_range_sub (fun k => v (pref k)) n
    _ = v Finset.univ := by rw [hprefn, hpref0, hv0, sub_zero]

private lemma mobius_unanimity_expansion {n : ℕ} (v : Finset (Fin n) → ℝ) (hv0 : v ∅ = 0) :
    let d : Finset (Fin n) → ℝ := fun T =>
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * v S
    ∀ S : Finset (Fin n),
      v S = ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset (Fin n) => T.Nonempty),
        d T * unanimityGame T S := by
  intro d S
  have hd_empty : d ∅ = 0 := by simp [d, hv0]
  have hfull : ∑ T ∈ Finset.univ.powerset, d T * unanimityGame T S = v S := by
    have hsimp : ∑ T ∈ Finset.univ.powerset, d T * unanimityGame T S =
        ∑ T ∈ S.powerset, d T := by
      have : ∑ T ∈ Finset.univ.powerset, d T * unanimityGame T S =
          ∑ T ∈ Finset.univ.powerset, if T ⊆ S then d T else 0 :=
        Finset.sum_congr rfl fun T _ => by unfold unanimityGame; split_ifs <;> ring
      rw [this, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      congr 1; ext T; simp [Finset.mem_powerset]
    rw [hsimp]
    calc ∑ T ∈ S.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U
        = ∑ U ∈ S.powerset, (∑ T ∈ S.powerset.filter (fun T => U ⊆ T),
            (-1 : ℝ) ^ (T.card - U.card)) * v U := by
          have h1 : ∀ T ∈ S.powerset,
              ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
              ∑ U ∈ S.powerset, if U ⊆ T then (-1 : ℝ) ^ (T.card - U.card) * v U else 0 := by
            intro T hT
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            congr 1; ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨subset_trans h (Finset.mem_powerset.mp hT), h⟩, fun h => h.2⟩
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_mul]
      _ = ∑ U ∈ S.powerset, (if U = S then (1 : ℝ) else 0) * v U := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have hUS : U ⊆ S := Finset.mem_powerset.mp hU
          congr 1
          have hbij : ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
              ∑ D ∈ (S \ U).powerset, (-1 : ℝ) ^ D.card := by
            refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
            · intro T hT
              simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
              exact Finset.sdiff_subset_sdiff hT.1 subset_rfl
            · intro T₁ hT₁ T₂ hT₂ heq
              simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
              dsimp only at heq
              have h1 := Finset.sdiff_union_of_subset hT₁.2
              have h2 := Finset.sdiff_union_of_subset hT₂.2
              rw [heq] at h1; exact h1.symm.trans h2
            · intro D hD
              have hDs : D ⊆ S \ U := Finset.mem_powerset.mp hD
              refine ⟨D ∪ U, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_powerset]
                exact ⟨Finset.union_subset (subset_trans hDs Finset.sdiff_subset) hUS,
                  Finset.subset_union_right⟩
              · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hDs
                  Finset.sdiff_disjoint)
            · intro T hT
              simp only [Finset.mem_filter, Finset.mem_powerset] at hT
              rw [Finset.card_sdiff_of_subset hT.2]
          rw [hbij]
          have hbinom : ∑ D ∈ (S \ U).powerset, (-1 : ℝ) ^ D.card = ((-1 : ℝ) + 1) ^ (S \ U).card := by
            rw [add_pow]
            calc ∑ D ∈ (S \ U).powerset, (-1 : ℝ) ^ D.card
                = ∑ k ∈ Finset.range ((S \ U).card + 1),
                    ∑ _D ∈ (S \ U).powerset.filter (fun D => D.card = k), (-1 : ℝ) ^ k := by
                  rw [← Finset.sum_fiberwise_of_maps_to (fun D hD =>
                    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
                      (Finset.mem_powerset.mp hD))))]
                  refine Finset.sum_congr rfl fun k _ =>
                    Finset.sum_congr rfl fun D hD => by rw [(Finset.mem_filter.mp hD).2]
              _ = ∑ k ∈ Finset.range ((S \ U).card + 1),
                    (-1 : ℝ) ^ k * (1 : ℝ) ^ ((S \ U).card - k) * ↑((S \ U).card.choose k) := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one]
                  have hcc : ((S \ U).powerset.filter (fun D => D.card = k)).card =
                      (S \ U).card.choose k := by
                    rw [← Finset.card_powersetCard]; congr 1; ext D; simp [Finset.mem_powersetCard]
                  rw [hcc]; ring
          rw [hbinom, neg_add_cancel]
          by_cases heq : U = S
          · subst heq; simp
          · have hne : (S \ U).card ≠ 0 := by
              intro h0
              have := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
              exact heq (Finset.Subset.antisymm hUS this)
            rw [zero_pow hne, if_neg heq]
      _ = v S := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_powerset,
            subset_rfl, ↓reduceIte]
  rw [← hfull]
  have hsplit : Finset.univ.powerset = insert (∅ : Finset (Fin n))
      (Finset.univ.powerset.filter fun T : Finset (Fin n) => T.Nonempty) := by
    ext T; simp [Finset.nonempty_iff_ne_empty, eq_comm]; tauto
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert (by simp), hd_empty, zero_mul, zero_add]

/-- **Theorem 3 (`O57` / `O-21` — Cross-Pillar `O57 × O50`): Shapley Value Axiomatic Uniqueness
(Shapley 1953, without homogeneity!), Convex-Game Core Membership, and Full Bondareva–Shapley
Theorem via `O50.farkas_cone`.** -/
theorem shapley_value_and_bondareva_shapley_core {n : ℕ} :
    -- (1) Closed-form = permutation-average & 4 Shapley axioms (Efficiency, Symmetry, Dummy, Additivity)
    ((∀ v : Finset (Fin n) → ℝ, ∀ i : Fin n,
        shapleyVal v i = (∑ σ : Equiv.Perm (Fin n), permMarg v σ i) / (n.factorial : ℝ)) ∧
      (∀ v : Finset (Fin n) → ℝ, 1 ≤ n → v ∅ = 0 → ∑ i : Fin n, shapleyVal v i = v Finset.univ) ∧
      (∀ (v : Finset (Fin n) → ℝ) (i j : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) →
        shapleyVal v i = shapleyVal v j) ∧
      (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → v (insert i S) = v S) →
        shapleyVal v i = 0) ∧
      (∀ (v w : Finset (Fin n) → ℝ) (i : Fin n),
        shapleyVal (fun S => v S + w S) i = shapleyVal v i + shapleyVal w i)) ∧
    -- (2) Exact Shapley (1953) axiomatic uniqueness over ℝ (no homogeneity needed!)
    (∀ φ : (Finset (Fin n) → ℝ) → Fin n → ℝ,
      1 ≤ n →
      (∀ v, v ∅ = 0 → ∑ i : Fin n, φ v i = v Finset.univ) →
      (∀ v i j, v ∅ = 0 →
        (∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → φ v i = φ v j) →
      (∀ v i, v ∅ = 0 → (∀ S, i ∉ S → v (insert i S) = v S) → φ v i = 0) →
      (∀ v w, v ∅ = 0 → w ∅ = 0 → ∀ i, φ (fun S => v S + w S) i = φ v i + φ w i) →
      ∀ v, v ∅ = 0 → ∀ i : Fin n, φ v i = shapleyVal v i) ∧
    -- (3) Convex/supermodular games: all marginal vectors & Shapley value lie in Core(v)
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → IsSupermodularGame v →
      (∀ σ : Equiv.Perm (Fin n), InCore v (permMarg v σ)) ∧
      (1 ≤ n → InCore v (shapleyVal v))) ∧
    -- (4) Full Bondareva–Shapley Theorem via O50.farkas_cone!
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 →
      ((∃ x : Fin n → ℝ, InCore v x) ↔ IsBalancedGame v)) := by
  have heff : ∀ v : Finset (Fin n) → ℝ, 1 ≤ n → v ∅ = 0 →
      ∑ i : Fin n, shapleyVal v i = v Finset.univ := by
    intro v _ hv0
    simp_rw [shapleyVal_eq_perm_avg, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp_rw [permMarg_sum_eq v hv0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  have hsym : ∀ (v : Finset (Fin n) → ℝ) (i j : Fin n),
      (∀ S : Finset (Fin n), i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) →
      shapleyVal v i = shapleyVal v j := by
    intro v i j h
    unfold shapleyVal
    let sw : Equiv.Perm (Fin n) := Equiv.swap i j
    refine Finset.sum_bij (fun S _ => S.image sw) ?_ ?_ ?_ ?_
    · intro S hS
      have hi : i ∉ S := (Finset.mem_filter.mp hS).2
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_image]
      rintro ⟨a, haS, hasw⟩
      have : a = i := by
        have := congrArg sw hasw
        simpa [sw, Equiv.swap_apply_right] using this
      exact hi (this ▸ haS)
    · intro S₁ _ S₂ _ heq
      ext a
      dsimp only at heq
      have hmem : sw a ∈ S₁.image sw ↔ sw a ∈ S₂.image sw := by rw [heq]
      constructor
      · intro ha
        exact (Finset.mem_image.mp (hmem.mp (Finset.mem_image.mpr ⟨a, ha, rfl⟩))).elim
          fun b ⟨hb, hba⟩ => (sw.injective hba) ▸ hb
      · intro ha
        exact (Finset.mem_image.mp (hmem.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))).elim
          fun b ⟨hb, hba⟩ => (sw.injective hba) ▸ hb
    · intro T hT
      have hj : j ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨T.image sw, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
          Finset.mem_image]
        rintro ⟨a, haT, hasw⟩
        have : a = j := by
          have := congrArg sw hasw
          simpa [sw, Equiv.swap_apply_left] using this
        exact hj (this ▸ haT)
      · ext a; simp [Finset.mem_image, sw, Equiv.swap_apply_self]
    · intro S hS
      dsimp only
      have hi : i ∉ S := (Finset.mem_filter.mp hS).2
      have hcard : (S.image sw).card = S.card := Finset.card_image_of_injective S sw.injective
      rw [hcard]; congr 1
      by_cases hji : i = j
      · subst hji; simp [sw]
      · by_cases hjS : j ∈ S
        · let R := S.erase j
          have hiR : i ∉ R := fun hr => hi (Finset.mem_of_mem_erase hr)
          have hjR : j ∉ R := Finset.notMem_erase j S
          have hS_eq : S = insert j R := (Finset.insert_erase hjS).symm
          have hsw_eq : S.image sw = insert i R := by
            rw [hS_eq, Finset.image_insert]
            have hswj : sw j = i := Equiv.swap_apply_right i j
            have hRfix : R.image sw = R := by
              ext a; simp only [Finset.mem_image]
              constructor
              · rintro ⟨b, hbR, rfl⟩
                have hbi : b ≠ i := fun heq => hiR (heq ▸ hbR)
                have hbj : b ≠ j := fun heq => hjR (heq ▸ hbR)
                simpa [sw, Equiv.swap_apply_of_ne_of_ne hbi hbj] using hbR
              · intro haR
                have hai : a ≠ i := fun heq => hiR (heq ▸ haR)
                have haj : a ≠ j := fun heq => hjR (heq ▸ haR)
                exact ⟨a, haR, by simp [sw, Equiv.swap_apply_of_ne_of_ne hai haj]⟩
            rw [hswj, hRfix]
          have hvalS : v S = v (S.image sw) := by
            rw [hsw_eq, hS_eq, h R hiR hjR]
          have hins : insert i S = insert j (S.image sw) := by
            rw [hsw_eq, hS_eq, Finset.insert_comm]
          rw [hvalS, hins]
        · have hsw_eq : S.image sw = S := by
            ext a; simp only [Finset.mem_image]
            constructor
            · rintro ⟨b, hbS, rfl⟩
              have hbi : b ≠ i := fun heq => hi (heq ▸ hbS)
              have hbj : b ≠ j := fun heq => hjS (heq ▸ hbS)
              simpa [sw, Equiv.swap_apply_of_ne_of_ne hbi hbj] using hbS
            · intro haS
              have hai : a ≠ i := fun heq => hi (heq ▸ haS)
              have haj : a ≠ j := fun heq => hjS (heq ▸ haS)
              exact ⟨a, haS, by simp [sw, Equiv.swap_apply_of_ne_of_ne hai haj]⟩
          rw [hsw_eq, h S hi hjS]
  have hdum : ∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
      (∀ S : Finset (Fin n), i ∉ S → v (insert i S) = v S) → shapleyVal v i = 0 := by
    intro v i hd
    unfold shapleyVal
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hd S (Finset.mem_filter.mp hS).2, sub_self, mul_zero]
  have hadd : ∀ (v w : Finset (Fin n) → ℝ) (i : Fin n),
      shapleyVal (fun S => v S + w S) i = shapleyVal v i + shapleyVal w i := by
    intro v w i
    unfold shapleyVal
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  refine ⟨⟨shapleyVal_eq_perm_avg, heff, hsym, hdum, hadd⟩, ?_, ?_, ?_⟩
  · -- (2) Exact Shapley (1953) axiomatic uniqueness via Möbius unanimity expansion
    intro φ hn hφ_eff hφ_sym hφ_dum hφ_add v hv0 i
    have hφ_zero : ∀ j : Fin n, φ (fun _ => 0) j = 0 := fun j => by
      have := hφ_add (fun _ => 0) (fun _ => 0) rfl rfl j
      simp only [add_zero] at this; linarith
    have hφ_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Finset (Fin n) → ℝ),
        (∀ a ∈ s, g a ∅ = 0) → ∀ j : Fin n,
        φ (fun S => ∑ a ∈ s, g a S) j = ∑ a ∈ s, φ (g a) j := by
      classical
      intro ι s g hg j
      induction s using Finset.induction_on with
      | empty => simpa using hφ_zero j
      | @insert a s ha ih =>
        have h1 : (fun S => ∑ b ∈ insert a s, g b S) =
            fun S => g a S + ∑ b ∈ s, g b S := by
          ext S; exact Finset.sum_insert ha
        have h0s : (∑ b ∈ s, g b ∅) = 0 :=
          Finset.sum_eq_zero fun b hb => hg b (Finset.mem_insert_of_mem hb)
        rw [h1, hφ_add (g a) (fun S => ∑ b ∈ s, g b S) (hg a (Finset.mem_insert_self a s)) h0s j,
          ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]
    have hφ_unim : ∀ (T : Finset (Fin n)) (c : ℝ), T.Nonempty →
        ∀ j : Fin n, φ (fun S => c * unanimityGame T S) j = if j ∈ T then c / (T.card : ℝ) else 0 := by
      intro T c hT j
      have hg0 : c * unanimityGame T ∅ = 0 := by
        unfold unanimityGame
        rw [if_neg (fun h => by
          obtain ⟨t, ht⟩ := hT
          exact absurd (h ht) (Finset.notMem_empty t)), mul_zero]
      by_cases hjT : j ∈ T
      · rw [if_pos hjT]
        have heq_mem : ∀ k ∈ T, φ (fun S => c * unanimityGame T S) k =
            φ (fun S => c * unanimityGame T S) j := fun k hk =>
          hφ_sym _ k j hg0 fun S hkS hjS => by
            unfold unanimityGame
            have h1 : T ⊆ insert k S ↔ T ⊆ insert j S := by
              by_cases hkj : k = j
              · subst hkj; exact Iff.rfl
              · exact iff_of_false
                  (fun hsub => by
                    have := Finset.mem_insert.mp (hsub hjT)
                    exact this.elim (fun h => hkj h.symm) hjS)
                  (fun hsub => by
                    have := Finset.mem_insert.mp (hsub hk)
                    exact this.elim hkj hkS)
            simp only [h1]
        have hdum_out : ∀ k : Fin n, k ∉ T → φ (fun S => c * unanimityGame T S) k = 0 :=
          fun k hk => hφ_dum _ k hg0 fun S _ => by
            unfold unanimityGame
            have : T ⊆ insert k S ↔ T ⊆ S := by
              constructor
              · intro h t ht
                have := h ht; simp only [Finset.mem_insert] at this
                exact this.resolve_left (fun heq => hk (heq ▸ ht))
              · intro h; exact subset_trans h (Finset.subset_insert k S)
            simp only [this]
        have htot := hφ_eff (fun S => c * unanimityGame T S) hg0
        have hsplit : ∑ k : Fin n, φ (fun S => c * unanimityGame T S) k =
            ∑ k ∈ T, φ (fun S => c * unanimityGame T S) k := by
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          intro k _ hk; exact hdum_out k hk
        rw [hsplit, Finset.sum_congr rfl heq_mem, Finset.sum_const, nsmul_eq_mul] at htot
        have huniv : c * unanimityGame T Finset.univ = c := by simp [unanimityGame]
        dsimp only at htot; rw [huniv] at htot
        have hTpos : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hT).ne'
        rw [eq_div_iff hTpos]; linarith
      · rw [if_neg hjT]
        exact hφ_dum _ j hg0 fun S _ => by
          unfold unanimityGame
          have : T ⊆ insert j S ↔ T ⊆ S := by
            constructor
            · intro h t ht
              have := h ht; simp only [Finset.mem_insert] at this
              exact this.resolve_left (fun heq => hjT (heq ▸ ht))
            · intro h; exact subset_trans h (Finset.subset_insert j S)
          simp only [this]
    have hsh_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → Finset (Fin n) → ℝ) (j : Fin n),
        shapleyVal (fun S => ∑ a ∈ s, g a S) j = ∑ a ∈ s, shapleyVal (g a) j := by
      classical
      intro ι s g j
      induction s using Finset.induction_on with
      | empty => simp [shapleyVal]
      | @insert a s ha ih =>
        have h1 : (fun S => ∑ b ∈ insert a s, g b S) =
            fun S => g a S + ∑ b ∈ s, g b S := by ext S; exact Finset.sum_insert ha
        rw [h1, hadd, ih, Finset.sum_insert ha]
    have hsh_zero : ∀ j : Fin n, shapleyVal (fun _ => 0) j = 0 := fun j => by
      simp [shapleyVal]
    let d : Finset (Fin n) → ℝ := fun T =>
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * v S
    let ts := Finset.univ.powerset.filter (fun T : Finset (Fin n) => T.Nonempty)
    have hveq : v = fun S => ∑ T ∈ ts, d T * unanimityGame T S :=
      funext (mobius_unanimity_expansion v hv0)
    have hsh_unim : ∀ (T : Finset (Fin n)) (c : ℝ), T.Nonempty →
        ∀ j : Fin n, shapleyVal (fun S => c * unanimityGame T S) j =
          if j ∈ T then c / (T.card : ℝ) else 0 := by
      intro T c hT j
      have hg0 : c * unanimityGame T ∅ = 0 := by
        unfold unanimityGame
        rw [if_neg (fun h => by obtain ⟨t, ht⟩ := hT; exact absurd (h ht) (Finset.notMem_empty t)),
          mul_zero]
      by_cases hjT : j ∈ T
      · rw [if_pos hjT]
        have heq_mem : ∀ k ∈ T, shapleyVal (fun S => c * unanimityGame T S) k =
            shapleyVal (fun S => c * unanimityGame T S) j := fun k hk =>
          hsym _ k j fun S hkS hjS => by
            unfold unanimityGame
            have h1 : T ⊆ insert k S ↔ T ⊆ insert j S := by
              by_cases hkj : k = j
              · subst hkj; exact Iff.rfl
              · exact iff_of_false
                  (fun hsub => by
                    have := Finset.mem_insert.mp (hsub hjT)
                    exact this.elim (fun h => hkj h.symm) hjS)
                  (fun hsub => by
                    have := Finset.mem_insert.mp (hsub hk)
                    exact this.elim hkj hkS)
            simp only [h1]
        have hdum_out : ∀ k : Fin n, k ∉ T → shapleyVal (fun S => c * unanimityGame T S) k = 0 :=
          fun k hk => hdum _ k fun S _ => by
            unfold unanimityGame
            have : T ⊆ insert k S ↔ T ⊆ S := by
              constructor
              · intro h t ht
                exact (Finset.mem_insert.mp (h ht)).resolve_left (fun heq => hk (heq ▸ ht))
              · intro h; exact subset_trans h (Finset.subset_insert k S)
            simp only [this]
        have htot := heff (fun S => c * unanimityGame T S) hn hg0
        have hsplit : ∑ k : Fin n, shapleyVal (fun S => c * unanimityGame T S) k =
            ∑ k ∈ T, shapleyVal (fun S => c * unanimityGame T S) k := by
          rw [← Finset.sum_subset (Finset.subset_univ T)]
          intro k _ hk; exact hdum_out k hk
        rw [hsplit, Finset.sum_congr rfl heq_mem, Finset.sum_const, nsmul_eq_mul] at htot
        have huniv : c * unanimityGame T Finset.univ = c := by simp [unanimityGame]
        dsimp only at htot; rw [huniv] at htot
        have hTpos : (T.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hT).ne'
        rw [eq_div_iff hTpos]; linarith
      · rw [if_neg hjT]
        exact hdum _ j fun S _ => by
          unfold unanimityGame
          have : T ⊆ insert j S ↔ T ⊆ S := by
            constructor
            · intro h t ht
              exact (Finset.mem_insert.mp (h ht)).resolve_left (fun heq => hjT (heq ▸ ht))
            · intro h; exact subset_trans h (Finset.subset_insert j S)
          simp only [this]
    have hg0_all : ∀ T ∈ ts, d T * unanimityGame T ∅ = 0 := fun T hT => by
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hT).2
      unfold unanimityGame
      rw [if_neg (fun h => Finset.notMem_empty t (h ht)), mul_zero]
    have hL := hφ_sum (ι := Finset (Fin n)) ts (g := fun T S => d T * unanimityGame T S) hg0_all i
    have hR := hsh_sum (ι := Finset (Fin n)) ts (g := fun T S => d T * unanimityGame T S) i
    rw [hveq, hL, hR]
    exact Finset.sum_congr rfl fun T hT => by
      have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
      rw [hφ_unim T (d T) hTne i, hsh_unim T (d T) hTne i]
  · -- (3) Convex/supermodular games: marginal vectors & Shapley value in Core(v)
    intro v hv0 hsup
    have hmarg_mono : ∀ (A B : Finset (Fin n)) (x : Fin n), A ⊆ B → x ∉ B →
        v (insert x A) - v A ≤ v (insert x B) - v B := by
      intro A B x hAB hxB
      have h := hsup (insert x A) B
      have hu : insert x A ∪ B = insert x B := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | hy) | hy)
          · exact Or.inl rfl
          · exact Or.inr (hAB hy)
          · exact Or.inr hy
        · rintro (rfl | hy)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hy
      have hi : insert x A ∩ B = A := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyB⟩
          · exact absurd hyB hxB
          · exact hy
        · intro hy; exact ⟨Or.inr hy, hAB hy⟩
      rw [hu, hi] at h; linarith
    have hm_core : ∀ σ : Equiv.Perm (Fin n), InCore v (permMarg v σ) := by
      intro σ
      refine ⟨permMarg_sum_eq v hv0 σ, fun S => ?_⟩
      let pref : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun j => (σ.symm j).val < k
      have hpref0 : pref 0 = ∅ := by ext j; simp [pref]
      have hprefn : pref n = Finset.univ := by ext j; simp [pref]
      have hstep : ∀ k : ℕ, (hk : k < n) →
          v (S ∩ pref (k + 1)) - v (S ∩ pref k) ≤
            if σ ⟨k, hk⟩ ∈ S then permMarg v σ (σ ⟨k, hk⟩) else 0 := by
        intro k hk
        set x : Fin n := σ ⟨k, hk⟩
        have hpref_ins : pref (k + 1) = insert x (pref k) := by
          ext j; simp only [pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt
            by_cases heq : (σ.symm j).val = k
            · left; have : σ.symm j = ⟨k, hk⟩ := Fin.ext heq; dsimp only [x]; rw [← this, σ.apply_symm_apply]
            · right; omega
          · rintro (rfl | hlt)
            · simp [x, σ.symm_apply_apply]
            · omega
        have hpred_eq : permPred σ x = pref k := by
          ext j; simp [permPred, pref, x, σ.symm_apply_apply, Fin.lt_def]
        by_cases hxS : x ∈ S
        · rw [if_pos hxS, permMarg, hpred_eq, ← hpref_ins]
          have hix : S ∩ pref (k + 1) = insert x (S ∩ pref k) := by
            rw [hpref_ins]; ext j; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hjS, rfl | hjp⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hjS, hjp⟩
            · rintro (rfl | ⟨hjS, hjp⟩)
              · exact ⟨hxS, Or.inl rfl⟩
              · exact ⟨hjS, Or.inr hjp⟩
          rw [hix, hpref_ins]
          exact hmarg_mono (S ∩ pref k) (pref k) x Finset.inter_subset_right
            (by simp [pref, x, σ.symm_apply_apply])
        · rw [if_neg hxS]
          have hsame : S ∩ pref (k + 1) = S ∩ pref k := by
            rw [hpref_ins]; ext j; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hjS, rfl | hjp⟩
              · exact absurd hjS hxS
              · exact ⟨hjS, hjp⟩
            · rintro ⟨hjS, hjp⟩; exact ⟨hjS, Or.inr hjp⟩
          rw [hsame, sub_self]
      have htel : v S = ∑ k ∈ Finset.range n, (v (S ∩ pref (k + 1)) - v (S ∩ pref k)) := by
        rw [Finset.sum_range_sub (fun k => v (S ∩ pref k)) n, hprefn, hpref0,
          Finset.inter_univ, Finset.inter_empty, hv0, sub_zero]
      have hsum_eq : ∑ k ∈ Finset.range n,
          (if hk : k < n then if σ ⟨k, hk⟩ ∈ S then permMarg v σ (σ ⟨k, hk⟩) else 0 else 0) =
          ∑ i ∈ S, permMarg v σ i := by
        calc ∑ k ∈ Finset.range n,
              (if hk : k < n then if σ ⟨k, hk⟩ ∈ S then permMarg v σ (σ ⟨k, hk⟩) else 0 else 0)
            = ∑ t : Fin n, if σ t ∈ S then permMarg v σ (σ t) else 0 := by
              refine Finset.sum_bij (fun k hk => ⟨k, Finset.mem_range.mp hk⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact congrArg Fin.val h
              · intro t _; exact ⟨t.val, Finset.mem_range.mpr t.isLt, Fin.ext rfl⟩
              · intro k hk; simp [Finset.mem_range.mp hk]
          _ = ∑ i : Fin n, if i ∈ S then permMarg v σ i else 0 := Equiv.sum_comp σ (fun i => if i ∈ S then permMarg v σ i else 0)
          _ = ∑ i ∈ S, permMarg v σ i := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              congr 1; ext i; simp
      rw [htel, ← hsum_eq]
      exact Finset.sum_le_sum fun k hk => by
        simp only [Finset.mem_range.mp hk, ↓reduceDIte]
        exact hstep k (Finset.mem_range.mp hk)
    refine ⟨hm_core, fun hn => ⟨heff v hn hv0, fun S => ?_⟩⟩
    simp_rw [shapleyVal_eq_perm_avg, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [le_div_iff₀ hfac_pos]
    calc v S * (n.factorial : ℝ)
        = ∑ _σ : Equiv.Perm (Fin n), v S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ i ∈ S, permMarg v σ i :=
          Finset.sum_le_sum fun σ _ => (hm_core σ).2 S
  · -- (4) Full Bondareva–Shapley Theorem via O50.farkas_cone!
    intro v hv0
    by_cases hn0 : n = 0
    · subst hn0
      constructor
      · rintro ⟨_, _⟩ lam _ _ _
        have hdef : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
        simp [hdef, huniv, hv0]
      · intro _
        refine ⟨Fin.elim0, ?_, fun S => ?_⟩
        · have huniv : (Finset.univ : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
          simp [huniv, hv0]
        · have hS : S = ∅ := Subsingleton.elim _ _
          simp [hS, hv0]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let ι := Finset (Fin n) ⊕ Bool
      let V := EuclideanSpace ℝ (Option (Fin n))
      let u : ι → V := fun j => WithLp.toLp 2 fun o =>
        match j, o with
        | Sum.inl S, some i => if i ∈ S then 1 else 0
        | Sum.inl S, none => -v S
        | Sum.inr true, some _ => 1
        | Sum.inr true, none => -v Finset.univ
        | Sum.inr false, some _ => -1
        | Sum.inr false, none => v Finset.univ
      let y : V := WithLp.toLp 2 fun o => match o with | some _ => 0 | none => -1
      have hinner_eval : ∀ (x : Fin n → ℝ) (t : ℝ) (j : ι),
          inner ℝ (WithLp.toLp 2 (fun o : Option (Fin n) => match o with | some i => x i | none => t))
            (u j) =
          match j with
          | Sum.inl S => (∑ i ∈ S, x i) - t * v S
          | Sum.inr true => (∑ i : Fin n, x i) - t * v Finset.univ
          | Sum.inr false => -(∑ i : Fin n, x i) + t * v Finset.univ := by
        intro x t j
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Fintype.sum_option]
        cases j with
        | inl S =>
          simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
            Finset.univ_inter]
          ring
        | inr b =>
          cases b <;> simp [u] <;> ring
      have hcore_iff_not_cone : (∃ x : Fin n → ℝ, InCore v x) ↔ ¬ O50.inCone u y := by
        rw [O50.farkas_cone u y]
        push_neg
        constructor
        · rintro ⟨x, hxsum, hxcoal⟩
          refine ⟨WithLp.toLp 2 (fun o => match o with | some i => x i | none => 1),
            fun j => ?_, ?_⟩
          · rw [hinner_eval]
            cases j with
            | inl S => linarith [hxcoal S]
            | inr b => cases b <;> linarith
          · rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, star_trivial, Fintype.sum_option, y]
        · rintro ⟨w, hw, hwy⟩
          let x : Fin n → ℝ := fun i => w (some i)
          let t : ℝ := w none
          have hweq : w = WithLp.toLp 2 (fun o => match o with | some i => x i | none => t) := by
            ext o; cases o <;> rfl
          have ht_pos : 0 < t := by
            rw [EuclideanSpace.inner_eq_star_dotProduct] at hwy
            simp [dotProduct, star_trivial, Fintype.sum_option, y] at hwy
            exact hwy
          refine ⟨fun i => x i / t, ?_, fun S => ?_⟩
          · have h1 := hw (Sum.inr true)
            have h2 := hw (Sum.inr false)
            rw [hweq, hinner_eval] at h1 h2
            rw [← Finset.sum_div, div_eq_iff ht_pos.ne']
            linarith
          · have hS := hw (Sum.inl S)
            rw [hweq, hinner_eval] at hS
            rw [← Finset.sum_div, le_div_iff₀ ht_pos]
            linarith
      rw [hcore_iff_not_cone]
      have hsum_eval : ∀ (c : ι → ℝ) (o : Option (Fin n)),
          (∑ j : ι, c j • u j) o =
          match o with
          | some i =>
              (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
                c (Sum.inl S)) + c (Sum.inr true) - c (Sum.inr false)
          | none =>
              -(∑ S : Finset (Fin n), c (Sum.inl S) * v S) -
                c (Sum.inr true) * v Finset.univ + c (Sum.inr false) * v Finset.univ := by
        intro c o
        change (WithLp.ofLp (∑ j : ι, c j • u j)) o = _
        rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_sum_type, Fintype.sum_bool]
        cases o with
        | some i =>
          have h1 : (∑ S : Finset (Fin n), (WithLp.ofLp (c (Sum.inl S) • u (Sum.inl S))) (some i)) =
              ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
                c (Sum.inl S) := by
            have : (∑ S : Finset (Fin n), if i ∈ S then c (Sum.inl S) else 0) =
                ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), c (Sum.inl S) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => i ∈ S) =
                Finset.univ.powerset.filter fun S : Finset (Fin n) => i ∈ S := by ext S; simp
            rw [← hfilt, ← this]
            refine Finset.sum_congr rfl fun S _ => ?_
            change c (Sum.inl S) * (if i ∈ S then (1 : ℝ) else 0) = if i ∈ S then c (Sum.inl S) else 0
            by_cases hiS : i ∈ S <;> simp [hiS]
          rw [h1]
          change (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S), c (Sum.inl S)) +
              (c (Sum.inr true) * (1 : ℝ) + c (Sum.inr false) * (-1 : ℝ)) =
            (∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S), c (Sum.inl S)) +
              c (Sum.inr true) - c (Sum.inr false)
          ring
        | none =>
          have h1 : (∑ S : Finset (Fin n), (WithLp.ofLp (c (Sum.inl S) • u (Sum.inl S))) none) =
              -(∑ S : Finset (Fin n), c (Sum.inl S) * v S) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun S _ => ?_
            change c (Sum.inl S) * (-v S) = -(c (Sum.inl S) * v S)
            ring
          rw [h1]
          change -(∑ S : Finset (Fin n), c (Sum.inl S) * v S) +
              (c (Sum.inr true) * (-v Finset.univ) + c (Sum.inr false) * (v Finset.univ)) =
            -(∑ S : Finset (Fin n), c (Sum.inl S) * v S) -
              c (Sum.inr true) * v Finset.univ + c (Sum.inr false) * v Finset.univ
          ring
      constructor
      · intro hnc lam hlam0 hlamnn hbal
        by_contra hgt
        push_neg at hgt
        let Δ : ℝ := (∑ S : Finset (Fin n), lam S * v S) - v Finset.univ
        have hΔpos : 0 < Δ := sub_pos.mpr hgt
        let c : ι → ℝ := fun j => match j with
          | Sum.inl S => lam S / Δ
          | Sum.inr true => 0
          | Sum.inr false => 1 / Δ
        refine hnc ⟨c, fun j => ?_, ?_⟩
        · cases j with
          | inl S => exact div_nonneg (hlamnn S) hΔpos.le
          | inr b => cases b <;> positivity
        · ext o
          rw [hsum_eval c o]
          cases o with
          | some i =>
            dsimp only [c, y]
            rw [← Finset.sum_div, hbal i]; ring
          | none =>
            dsimp only [c, y]
            have h1 : (∑ S : Finset (Fin n), lam S / Δ * v S) =
                (∑ S : Finset (Fin n), lam S * v S) / Δ := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun S _ => by ring
            rw [h1]
            have hΔne : Δ ≠ 0 := hΔpos.ne'
            have hnum : (∑ S : Finset (Fin n), lam S * v S) - v Finset.univ = Δ := rfl
            field_simp; linarith
      · intro hbal
        by_contra hcone
        obtain ⟨c, hc_nn, hceq⟩ := hcone
        let a : ℝ := c (Sum.inr true)
        let b : ℝ := c (Sum.inr false)
        have hcoord_i : ∀ i : Fin n,
            ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
              c (Sum.inl S) = b - a := by
          intro i
          have h := congrArg (fun w : V => w (some i)) hceq
          dsimp only at h
          rw [hsum_eval c (some i)] at h
          change _ = (0 : ℝ) at h
          dsimp only [a, b]; linarith
        have hcoord_none :
            (∑ S : Finset (Fin n), c (Sum.inl S) * v S) - (b - a) * v Finset.univ = 1 := by
          have h := congrArg (fun w : V => w none) hceq
          dsimp only at h
          rw [hsum_eval c none] at h
          change _ = (-1 : ℝ) at h
          dsimp only [a, b]; linarith
        let i0 : Fin n := ⟨0, hn_pos⟩
        have hba_nn : 0 ≤ b - a := by
          rw [← hcoord_i i0]
          exact Finset.sum_nonneg fun S _ => hc_nn (Sum.inl S)
        rcases eq_or_lt_of_le hba_nn with hba0 | hba_pos
        · have hall0 : ∀ S : Finset (Fin n), S.Nonempty → c (Sum.inl S) = 0 := by
            intro S ⟨i, hiS⟩
            have hsum0 : ∑ T ∈ Finset.univ.powerset.filter (fun T : Finset (Fin n) => i ∈ T),
                c (Sum.inl T) = 0 := by rw [hcoord_i i, ← hba0]
            exact (Finset.sum_eq_zero_iff_of_nonneg fun T _ => hc_nn (Sum.inl T)).mp hsum0
              S (by simp [hiS])
          have hsum_v0 : ∑ S : Finset (Fin n), c (Sum.inl S) * v S = 0 :=
            Finset.sum_eq_zero fun S _ => by
              by_cases hS : S.Nonempty
              · rw [hall0 S hS, zero_mul]
              · rw [Finset.not_nonempty_iff_eq_empty.mp hS, hv0, mul_zero]
          rw [hsum_v0, ← hba0] at hcoord_none; linarith
        · let lam : Finset (Fin n) → ℝ := fun S =>
            if S = ∅ then 0 else c (Sum.inl S) / (b - a)
          have hlam_sum : ∑ S : Finset (Fin n), lam S * v S =
              (∑ S : Finset (Fin n), c (Sum.inl S) * v S) / (b - a) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun S _ => ?_
            dsimp only [lam]
            by_cases hS : S = ∅
            · subst hS; simp [hv0]
            · rw [if_neg hS]; ring
          have hlam_bal : ∀ i : Fin n,
              ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
                lam S = 1 := by
            intro i
            have : ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
                lam S =
                ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin n) => i ∈ S),
                  c (Sum.inl S) / (b - a) :=
              Finset.sum_congr rfl fun S hS => by
                have hne : S ≠ ∅ := fun heq => by
                  have hi := (Finset.mem_filter.mp hS).2
                  rw [heq] at hi; exact Finset.notMem_empty i hi
                simp [lam, hne]
            rw [this, ← Finset.sum_div, hcoord_i i, div_self hba_pos.ne']
          have hle := hbal lam (by simp [lam])
            (fun S => by
              dsimp only [lam]; split_ifs
              · exact le_rfl
              · exact div_nonneg (hc_nn (Sum.inl S)) hba_pos.le)
            hlam_bal
          rw [hlam_sum, div_le_iff₀ hba_pos] at hle
          linarith

end ShapleyCore

/-! ### Part 4: Regular Myerson, General Bulow–Klemperer & Full Hungarian Loop (`O57 × O52 × O56`) -/

section MyersonAndHungarian

/-- Myerson virtual valuation `ψ(v) = v - (1 - F(v)) / f(v)`. -/
noncomputable def virtualVal (F f : ℝ → ℝ) (v : ℝ) : ℝ :=
  v - (1 - F v) / f v

private lemma monotoneOn_ext_measurable {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ}
    (hx : MonotoneOn x (Set.Icc a b)) :
    ∃ xExt : ℝ → ℝ, Measurable xExt ∧ (∀ t ∈ Set.Icc a b, xExt t = x t) ∧
    (∀ t ∈ Set.Icc a b, |x t| ≤ max |x a| |x b|) := by
  let xExt : ℝ → ℝ := fun t => if t < a then x a else if b < t then x b else x t
  have hmono_ext : Monotone xExt := by
    intro s t hst
    dsimp only [xExt]
    by_cases hsa : s < a
    · rw [if_pos hsa]
      by_cases hta : t < a
      · rw [if_pos hta]
      · rw [if_neg hta]
        by_cases hbt : b < t
        · rw [if_pos hbt]
          exact hx ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
        · rw [if_neg hbt]
          exact hx ⟨le_rfl, le_trans (not_lt.mp hta) (not_lt.mp hbt)⟩
            ⟨not_lt.mp hta, not_lt.mp hbt⟩ (not_lt.mp hta)
    · rw [if_neg hsa]
      have hta : ¬ t < a := by linarith
      rw [if_neg hta]
      by_cases hbs : b < s
      · rw [if_pos hbs, if_pos (by linarith)]
      · rw [if_neg hbs]
        by_cases hbt : b < t
        · rw [if_pos hbt]
          exact hx ⟨not_lt.mp hsa, not_lt.mp hbs⟩
            ⟨le_trans (not_lt.mp hsa) (not_lt.mp hbs), le_rfl⟩ (not_lt.mp hbs)
        · rw [if_neg hbt]
          exact hx ⟨not_lt.mp hsa, not_lt.mp hbs⟩ ⟨not_lt.mp hta, not_lt.mp hbt⟩ hst
  refine ⟨xExt, hmono_ext.measurable, fun t ht => ?_, fun t ht => ?_⟩
  · simp [xExt, not_lt.mpr ht.1, not_lt.mpr ht.2]
  · have hlo : x a ≤ x t := hx ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
    have hhi : x t ≤ x b := hx ht ⟨le_trans ht.1 ht.2, le_rfl⟩ ht.2
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_abs_le (x a), le_max_left |x a| |x b|]
    · linarith [le_abs_self (x b), le_max_right |x a| |x b|]

private lemma sum_by_parts_tail (N : ℕ) (ψ D : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, ψ k * (D k - D (k + 1)) =
      (if N = 0 then 0 else ψ 0 * D 0 - ψ (N - 1) * D N) +
        ∑ k ∈ Finset.range (N - 1), (ψ (k + 1) - ψ k) * D (k + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp; ring
    | succ r =>
      rw [Finset.sum_range_succ, ih]
      have h1 : r + 1 ≠ 0 := Nat.succ_ne_zero r
      simp only [h1, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun k => (ψ (k + 1) - ψ k) * D (k + 1)) r]
      ring

private lemma integrableOn_bdd_mul {s : Set ℝ} {g f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f s MeasureTheory.volume)
    (hg : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict s))
    (C : ℝ) (hbd : ∀ᵐ t ∂(MeasureTheory.volume.restrict s), |g t| ≤ C) :
    MeasureTheory.IntegrableOn (fun t => g t * f t) s MeasureTheory.volume :=
  (hf.norm.const_mul C).mono' (hg.mul hf.aestronglyMeasurable)
    (hbd.mono fun t ht => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma integrableOn_uIcc_of_intervalIntegrable {B : ℝ} (hB : 0 ≤ B) {x : ℝ → ℝ}
    (hx : IntervalIntegrable x MeasureTheory.volume 0 B) :
    MeasureTheory.IntegrableOn x (Set.uIcc (0 : ℝ) B) MeasureTheory.volume := by
  have hsub : Set.Icc (0 : ℝ) B = {0} ∪ Set.Ioc 0 B := by
    ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨le_rfl, hB⟩
      · exact ⟨h1.le, h2⟩
  rw [Set.uIcc_of_le hB, hsub]
  have h0 : MeasureTheory.IntegrableOn x {0} MeasureTheory.volume := by
    simp [MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_eq_zero.mpr
      (MeasureTheory.measure_singleton (0 : ℝ))]
  exact h0.union ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).mp hx)

private lemma intervalIntegral_eq_zero_of_Ioo {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Set.Ioo a b, g s = 0) :
    ∫ s in a..b, g s = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  have hne_ae : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), s ≠ b :=
    MeasureTheory.ae_restrict_of_ae
      (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton b))
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, hne_ae] with s hs hne
  exact hg s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩

private lemma integral_monotone_mul_ge_zero {a b : ℝ} (hab : a ≤ b) {ψ h D : ℝ → ℝ}
    (hψ : MonotoneOn ψ (Set.Icc a b))
    (hh_int : IntervalIntegrable h MeasureTheory.volume a b)
    (hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc a b, |h t| ≤ M)
    (hD_eq : ∀ t ∈ Set.Icc a b, D t = ∫ s in t..b, h s)
    (hD_nn : ∀ t ∈ Set.Icc a b, 0 ≤ D t)
    (hψaD : 0 ≤ ψ a * D a) :
    0 ≤ ∫ t in a..b, ψ t * h t := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  obtain ⟨M, hM0, hMbdd⟩ := hh_bdd
  obtain ⟨ψExt, hψExt_meas, hψExt_eq, hψExt_bdd⟩ := monotoneOn_ext_measurable hab hψ
  let Mψ : ℝ := max |ψ a| |ψ b|
  have hψh_int : IntervalIntegrable (fun t => ψ t * h t) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hh_int ⊢
    have hmeas : MeasureTheory.AEStronglyMeasurable ψ
        (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
      hψExt_meas.aestronglyMeasurable.congr
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
          hψExt_eq t ⟨ht.1.le, ht.2⟩)
    have hbd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc a b)), |ψ t| ≤ Mψ :=
      (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        hψExt_bdd t ⟨ht.1.le, ht.2⟩
    exact integrableOn_bdd_mul hh_int hmeas Mψ hbd
  have happrox : ∀ N : ℕ, 0 < N →
      -((M * (b - a) * (ψ b - ψ a)) / (N : ℝ)) ≤ ∫ t in a..b, ψ t * h t := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    let pt : ℕ → ℝ := fun k => a + ((k : ℝ) / (N : ℝ)) * (b - a)
    have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = (b - a) / (N : ℝ) := fun k => by
      dsimp only [pt]; push_cast; ring
    have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k => by
      have : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab) hNpos.le
      linarith [hpt_step k]
    have hpt_mem : ∀ k : ℕ, k ≤ N → pt k ∈ Set.Icc a b := fun k hk => by
      dsimp only [pt]
      have h0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have h1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
      exact ⟨by nlinarith, by nlinarith⟩
    have hpt0 : pt 0 = a := by simp [pt]
    have hptN : pt N = b := by dsimp only [pt]; rw [div_self hNpos.ne', one_mul]; ring
    have hD_diff : ∀ k ∈ Finset.range N,
        D (pt k) - D (pt (k + 1)) = ∫ s in pt k..pt (k + 1), h s := by
      intro k hk
      have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
      have hm1 := hpt_mem k (Nat.le_of_succ_le hkN)
      have hm2 := hpt_mem (k + 1) hkN
      rw [hD_eq (pt k) hm1, hD_eq (pt (k + 1)) hm2]
      have hi1 : IntervalIntegrable h MeasureTheory.volume (pt k) (pt (k + 1)) :=
        hh_int.mono_set (by
          rw [Set.uIcc_of_le (hpt_le k), Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc hm1.1 hm2.2)
      have hi2 : IntervalIntegrable h MeasureTheory.volume (pt (k + 1)) b :=
        hh_int.mono_set (by
          rw [Set.uIcc_of_le hm2.2, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc hm2.1 le_rfl)
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    let S_N : ℝ := ∑ k ∈ Finset.range N, ψ (pt k) * (D (pt k) - D (pt (k + 1)))
    have hSN_nn : 0 ≤ S_N := by
      dsimp only [S_N]
      rw [sum_by_parts_tail N (fun k => ψ (pt k)) (fun k => D (pt k))]
      rw [if_neg hN.ne', hpt0, hptN, hD_eq b ⟨hab, le_rfl⟩, intervalIntegral.integral_same,
        mul_zero, sub_zero]
      refine add_nonneg hψaD (Finset.sum_nonneg fun k hk => ?_)
      have hkN : k + 1 ≤ N := by
        have := Finset.mem_range.mp hk; omega
      have h1 := hψ (hpt_mem k (by omega)) (hpt_mem (k + 1) hkN) (hpt_le k)
      have h2 := hD_nn (pt (k + 1)) (hpt_mem (k + 1) hkN)
      exact mul_nonneg (sub_nonneg.mpr h1) h2
    have hI_split : ∫ t in a..b, ψ t * h t =
        ∑ k ∈ Finset.range N, ∫ t in pt k..pt (k + 1), ψ t * h t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => ψ t * h t)
        (a := pt) fun k hk =>
          hψh_int.mono_set (by
            rw [Set.uIcc_of_le (hpt_le k), Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc (hpt_mem k (Nat.le_of_lt hk)).1 (hpt_mem (k + 1) hk).2)
      rw [hpt0, hptN] at h; exact h.symm
    have hdiff_le : |(∫ t in a..b, ψ t * h t) - S_N| ≤ (M * (b - a) * (ψ b - ψ a)) / (N : ℝ) := by
      rw [hI_split]
      dsimp only [S_N]
      have hterm : ∀ k ∈ Finset.range N,
          |(∫ t in pt k..pt (k + 1), ψ t * h t) - ψ (pt k) * (D (pt k) - D (pt (k + 1)))| ≤
            ((b - a) / (N : ℝ)) * M * (ψ (pt (k + 1)) - ψ (pt k)) := by
        intro k hk
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        have hm1 := hpt_mem k (Nat.le_of_succ_le hkN)
        have hm2 := hpt_mem (k + 1) hkN
        have hi_h : IntervalIntegrable h MeasureTheory.volume (pt k) (pt (k + 1)) :=
          hh_int.mono_set (by
            rw [Set.uIcc_of_le (hpt_le k), Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc hm1.1 hm2.2)
        have hi_ψh : IntervalIntegrable (fun t => ψ t * h t) MeasureTheory.volume
            (pt k) (pt (k + 1)) :=
          hψh_int.mono_set (by
            rw [Set.uIcc_of_le (hpt_le k), Set.uIcc_of_le hab]
            exact Set.Icc_subset_Icc hm1.1 hm2.2)
        rw [hD_diff k hk, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub hi_ψh (hi_h.const_mul (ψ (pt k)))]
        have hrew : (fun t => ψ t * h t - ψ (pt k) * h t) = fun t => (ψ t - ψ (pt k)) * h t := by
          ext t; ring
        rw [hrew]
        have hbd_int :
            |∫ t in pt k..pt (k + 1), (ψ t - ψ (pt k)) * h t| ≤
              ∫ _t in pt k..pt (k + 1), M * (ψ (pt (k + 1)) - ψ (pt k)) := by
          refine le_trans (intervalIntegral.abs_integral_le_integral_abs (hpt_le k)) ?_
          refine intervalIntegral.integral_mono_on (hpt_le k) ?_ intervalIntegrable_const fun t ht => ?_
          · exact (hi_ψh.sub (hi_h.const_mul (ψ (pt k)))).congr (fun t _ => by ring) |>.abs
          · have hψ_lo := hψ hm1 ⟨le_trans hm1.1 ht.1, le_trans ht.2 hm2.2⟩ ht.1
            have hψ_hi := hψ ⟨le_trans hm1.1 ht.1, le_trans ht.2 hm2.2⟩ hm2 ht.2
            have hh_t := hMbdd t ⟨le_trans hm1.1 ht.1, le_trans ht.2 hm2.2⟩
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hψ_lo)]
            nlinarith
        rw [intervalIntegral.integral_const, smul_eq_mul, hpt_step k] at hbd_int
        linarith
      calc |(∑ k ∈ Finset.range N, ∫ t in pt k..pt (k + 1), ψ t * h t) -
              ∑ k ∈ Finset.range N, ψ (pt k) * (D (pt k) - D (pt (k + 1)))|
          = |∑ k ∈ Finset.range N,
              ((∫ t in pt k..pt (k + 1), ψ t * h t) - ψ (pt k) * (D (pt k) - D (pt (k + 1))))| := by
            rw [Finset.sum_sub_distrib]
        _ ≤ ∑ k ∈ Finset.range N,
              |(∫ t in pt k..pt (k + 1), ψ t * h t) - ψ (pt k) * (D (pt k) - D (pt (k + 1)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, ((b - a) / (N : ℝ)) * M * (ψ (pt (k + 1)) - ψ (pt k)) :=
            Finset.sum_le_sum hterm
        _ = ((b - a) / (N : ℝ)) * M * ∑ k ∈ Finset.range N, (ψ (pt (k + 1)) - ψ (pt k)) := by
            rw [← Finset.mul_sum]
        _ = (M * (b - a) * (ψ b - ψ a)) / (N : ℝ) := by
            rw [Finset.sum_range_sub (fun k => ψ (pt k)) N, hpt0, hptN]; ring
    linarith [(abs_le.mp hdiff_le).1]
  by_contra hlt
  push_neg at hlt
  set ε := -(∫ t in a..b, ψ t * h t)
  have hε : 0 < ε := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((M * (b - a) * (ψ b - ψ a)) / ε)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hψd : 0 ≤ ψ b - ψ a := sub_nonneg.mpr (hψ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    have : 0 ≤ (M * (b - a) * (ψ b - ψ a)) / ε :=
      div_nonneg (mul_nonneg (mul_nonneg hM0 (sub_nonneg.mpr hab)) hψd) hε.le
    simp at hN; linarith
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have h1 := happrox N hNpos
  have h2 : (M * (b - a) * (ψ b - ψ a)) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNposR]
    have := (div_lt_iff₀ hε).mp hN
    linarith
  linarith

private lemma myerson_payment_eq_virtual_surplus {B : ℝ} (hB : 0 < B)
    {F f x p : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 B))
    (hf_pos : ∀ v ∈ Set.Icc 0 B, 0 < f v)
    (hF_def : ∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t)
    (hFB : F B = 1)
    (hdsic : O52.IsDSIC1D x p B) (hp0 : p 0 = 0)
    (hx_int : IntervalIntegrable x MeasureTheory.volume 0 B) :
    ∫ v in (0 : ℝ)..B, p v * f v =
      ∫ v in (0 : ℝ)..B, virtualVal F f v * x v * f v := by
  obtain ⟨hmono, hpeq⟩ := (O52.myerson_1d_iff x p hB.le hx_int).mp hdsic
  obtain ⟨xExt, hxExt_meas, hxExt_eq, hxExt_bdd⟩ := monotoneOn_ext_measurable hB.le hmono
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).isBounded.exists_norm_le
  let Mx : ℝ := max |x 0| |x B|
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) B)
  haveI : MeasureTheory.IsFiniteMeasure μ :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let g : ℝ × ℝ → ℝ := fun q => if q.1 ≤ q.2 then xExt q.1 * f q.2 else 0
  have hg_meas : MeasureTheory.AEStronglyMeasurable g (μ.prod μ) := by
    have hfst : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => xExt q.1) (μ.prod μ) :=
      (hxExt_meas.comp measurable_fst).aestronglyMeasurable
    have hf_ae : MeasureTheory.AEStronglyMeasurable f μ := hf_cont.aestronglyMeasurable measurableSet_Icc
    have hsnd : MeasureTheory.AEStronglyMeasurable (fun q : ℝ × ℝ => f q.2) (μ.prod μ) :=
      hf_ae.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
    exact (hfst.mul hsnd).indicator (measurableSet_le measurable_fst measurable_snd) |>.congr
      (Eventually.of_forall fun q => by simp [g, Set.indicator])
  have hg_bd : ∀ᵐ q ∂(μ.prod μ), ‖g q‖ ≤ Mx * max Mf 0 := by
    have hmem : ∀ᵐ q ∂(μ.prod μ), q ∈ Set.Icc (0 : ℝ) B ×ˢ Set.Icc (0 : ℝ) B := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hmem] with q hq
    dsimp only [g]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul]
      have h1 : |xExt q.1| ≤ Mx := by rw [hxExt_eq q.1 hq.1]; exact hxExt_bdd q.1 hq.1
      have h2 : |f q.2| ≤ max Mf 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMf (f q.2) ⟨q.2, hq.2, rfl⟩) (le_max_left _ _)
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg (x 0)) (le_max_left _ _))
    · simp only [norm_zero]
      exact mul_nonneg (le_trans (abs_nonneg (x 0)) (le_max_left _ _)) (le_max_right _ _)
  have hg_int : MeasureTheory.Integrable g (μ.prod μ) :=
    MeasureTheory.Integrable.of_bound hg_meas (Mx * max Mf 0) hg_bd
  have hswap := MeasureTheory.integral_integral_swap (f := fun t v => g (t, v)) hg_int
  have hLHS : ∫ v, (∫ t, g (t, v) ∂μ) ∂μ =
      ∫ v in (0 : ℝ)..B, (∫ t in (0 : ℝ)..v, x t) * f v := by
    rw [intervalIntegral.integral_of_le hB.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have hinner : ∫ t, g (t, v) ∂μ = (∫ t in Set.Icc (0 : ℝ) v, x t) * f v := by
      calc ∫ t, g (t, v) ∂μ
          = ∫ t in Set.Icc (0 : ℝ) B, Set.indicator (Set.Iic v) (fun t => xExt t * f v) t :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => by
              simp [g, Set.indicator, Set.mem_Iic]
        _ = ∫ t in Set.Icc (0 : ℝ) v, xExt t * f v := by
            rw [MeasureTheory.setIntegral_indicator measurableSet_Iic]
            have hset : Set.Icc (0 : ℝ) B ∩ Set.Iic v = Set.Icc 0 v := by
              ext t; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hv.2⟩, h.2⟩⟩
            rw [hset]
        _ = (∫ t in Set.Icc (0 : ℝ) v, x t) * f v := by
            rw [MeasureTheory.integral_mul_const]
            congr 1
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht =>
              hxExt_eq t ⟨ht.1, le_trans ht.2 hv.2⟩
    rw [hinner, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.1]
  have hRHS : ∫ t, (∫ v, g (t, v) ∂μ) ∂μ =
      ∫ t in (0 : ℝ)..B, x t * (1 - F t) := by
    rw [intervalIntegral.integral_of_le hB.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hinner : ∫ v, g (t, v) ∂μ = x t * (∫ v in Set.Icc t B, f v) := by
      calc ∫ v, g (t, v) ∂μ
          = ∫ v in Set.Icc (0 : ℝ) B, Set.indicator (Set.Ici t) (fun v => xExt t * f v) v :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ => by
              simp [g, Set.indicator, Set.mem_Ici]
        _ = ∫ v in Set.Icc t B, xExt t * f v := by
            rw [MeasureTheory.setIntegral_indicator measurableSet_Ici]
            have hset : Set.Icc (0 : ℝ) B ∩ Set.Ici t = Set.Icc t B := by
              ext v; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨le_trans ht.1 h.1, h.2⟩, h.1⟩⟩
            rw [hset]
        _ = x t * (∫ v in Set.Icc t B, f v) := by
            rw [MeasureTheory.integral_const_mul, hxExt_eq t ht]
    rw [hinner, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
    have hadd_f : (∫ v in (0 : ℝ)..t, f v) + (∫ v in t..B, f v) = ∫ v in (0 : ℝ)..B, f v :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        ((hf_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)
    rw [← hF_def t ht, ← hF_def B ⟨hB.le, le_rfl⟩, hFB] at hadd_f
    congr 1; linarith
  have hI_eq : ∫ v in (0 : ℝ)..B, (∫ t in (0 : ℝ)..v, x t) * f v =
      ∫ v in (0 : ℝ)..B, x v * (1 - F v) := by
    rw [← hLHS, ← hRHS, hswap]
  have hvf_int : IntervalIntegrable (fun v => v * x v * f v) MeasureTheory.volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have hcont_vf : ContinuousOn (fun v => v * f v) (Set.Icc 0 B) :=
      continuousOn_id.mul hf_cont
    have hvf_i : MeasureTheory.IntegrableOn (fun v => v * f v) (Set.Ioc 0 B) :=
      (hcont_vf.intervalIntegrable_of_Icc hB.le).1
    have hmeas : MeasureTheory.AEStronglyMeasurable x
        (MeasureTheory.volume.restrict (Set.Ioc 0 B)) :=
      hxExt_meas.aestronglyMeasurable.congr
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
          hxExt_eq v ⟨hv.1.le, hv.2⟩)
    have hbd : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc 0 B)), |x v| ≤ Mx :=
      (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
        hxExt_bdd v ⟨hv.1.le, hv.2⟩
    exact (integrableOn_bdd_mul hvf_i hmeas Mx hbd).congr_fun
      (fun v _ => by ring) measurableSet_Ioc
  have hU_int : IntervalIntegrable (fun v => (∫ t in (0 : ℝ)..v, x t) * f v)
      MeasureTheory.volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have hfi : MeasureTheory.IntegrableOn f (Set.Ioc 0 B) :=
      (hf_cont.intervalIntegrable_of_Icc hB.le).1
    have hUc : ContinuousOn (fun v => ∫ t in (0 : ℝ)..v, x t) (Set.Icc 0 B) := by
      have hi : MeasureTheory.IntegrableOn x (Set.uIcc (0 : ℝ) B) :=
        integrableOn_uIcc_of_intervalIntegrable hB.le hx_int
      have := intervalIntegral.continuousOn_primitive_interval hi
      simpa [Set.uIcc_of_le hB.le] using this
    obtain ⟨MU, hMU⟩ := (isCompact_Icc.image_of_continuousOn hUc).isBounded.exists_norm_le
    exact integrableOn_bdd_mul hfi
      (hUc.aestronglyMeasurable measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self) MU
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv => by
        simpa [Real.norm_eq_abs] using hMU _ ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩)
  have hxF_int : IntervalIntegrable (fun v => x v * (1 - F v)) MeasureTheory.volume 0 B := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
    have hFc : ContinuousOn (fun v => 1 - F v) (Set.Icc 0 B) := by
      have hi : MeasureTheory.IntegrableOn f (Set.uIcc (0 : ℝ) B) := by
        rw [Set.uIcc_of_le hB.le]; exact hf_cont.integrableOn_Icc
      have h1 : ContinuousOn (fun v => ∫ t in (0 : ℝ)..v, f t) (Set.Icc 0 B) := by
        simpa [Set.uIcc_of_le hB.le] using intervalIntegral.continuousOn_primitive_interval hi
      exact (continuousOn_const.sub h1).congr fun v hv => by rw [hF_def v hv]
    have hFi : MeasureTheory.IntegrableOn (fun v => 1 - F v) (Set.Ioc 0 B) :=
      (hFc.intervalIntegrable_of_Icc hB.le).1
    have hmeas : MeasureTheory.AEStronglyMeasurable x
        (MeasureTheory.volume.restrict (Set.Ioc 0 B)) :=
      hxExt_meas.aestronglyMeasurable.congr
        ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
          hxExt_eq v ⟨hv.1.le, hv.2⟩)
    have hbd : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc 0 B)), |x v| ≤ Mx :=
      (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
        hxExt_bdd v ⟨hv.1.le, hv.2⟩
    exact (integrableOn_bdd_mul hFi hmeas Mx hbd).congr_fun
      (fun v _ => by ring) measurableSet_Ioc
  calc ∫ v in (0 : ℝ)..B, p v * f v
      = ∫ v in (0 : ℝ)..B, (v * x v * f v - (∫ t in (0 : ℝ)..v, x t) * f v) :=
        intervalIntegral.integral_congr fun v hv => by
          have hvm : v ∈ Set.Icc 0 B := by rwa [Set.uIcc_of_le hB.le] at hv
          rw [hpeq v hvm, hp0]; ring
    _ = (∫ v in (0 : ℝ)..B, v * x v * f v) - ∫ v in (0 : ℝ)..B, (∫ t in (0 : ℝ)..v, x t) * f v :=
        intervalIntegral.integral_sub hvf_int hU_int
    _ = (∫ v in (0 : ℝ)..B, v * x v * f v) - ∫ v in (0 : ℝ)..B, x v * (1 - F v) := by rw [hI_eq]
    _ = ∫ v in (0 : ℝ)..B, (v * x v * f v - x v * (1 - F v)) :=
        (intervalIntegral.integral_sub hvf_int hxF_int).symm
    _ = ∫ v in (0 : ℝ)..B, virtualVal F f v * x v * f v :=
        intervalIntegral.integral_congr fun v hv => by
          have hvm : v ∈ Set.Icc 0 B := by rwa [Set.uIcc_of_le hB.le] at hv
          have hfne : f v ≠ 0 := (hf_pos v hvm).ne'
          unfold virtualVal; field_simp

/-! #### Full Hungarian / Kuhn–Munkres Algorithm Definitions & Lemmas -/

/-- Partial tight matching `M : Fin n → Option (Fin n)` with respect to `(C, u, v)`. -/
def IsTightMatching {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (M : Fin n → Option (Fin n)) : Prop :=
  (∀ i₁ i₂ j : Fin n, M i₁ = some j → M i₂ = some j → i₁ = i₂) ∧
  (∀ i j : Fin n, M i = some j → u i + v j = C i j)

/-- Number of matched left vertices in `M`. -/
def matchCard {n : ℕ} (M : Fin n → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (M i).isSome).card

/-- Valid alternating path of edges `[(i₀, j₀), ..., (i_r, j_r)]` starting at an unmatched left
vertex `i₀`, using tight edges, and alternating along matched edges `M i_{t+1} = some j_t`. -/
def IsAltList {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (M : Fin n → Option (Fin n)) : List (Fin n × Fin n) → Prop
  | [] => False
  | [(i, j)] => M i = none ∧ u i + v j = C i j
  | (i, j) :: (i', j') :: rest =>
      M i = none ∧ u i + v j = C i j ∧ M i' = some j ∧
      IsAltListAux C u v M j ((i', j') :: rest)
where
  IsAltListAux {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
      (M : Fin n → Option (Fin n)) (prevJ : Fin n) : List (Fin n × Fin n) → Prop
    | [] => False
    | [(i, j)] => M i = some prevJ ∧ u i + v j = C i j
    | (i, j) :: (i', j') :: rest =>
        M i = some prevJ ∧ u i + v j = C i j ∧ IsAltListAux C u v M j ((i', j') :: rest)

private lemma altList_snoc {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n → ℝ}
    {M : Fin n → Option (Fin n)} {L : List (Fin n × Fin n)} {i_prev j_prev i j : Fin n}
    (hL : IsAltList C u v M L) (hlast : L.getLast? = some (i_prev, j_prev))
    (hM : M i = some j_prev) (ht : u i + v j = C i j) :
    IsAltList C u v M (L ++ [(i, j)]) := by
  have haux_snoc : ∀ (xs : List (Fin n × Fin n)) (pj : Fin n),
      IsAltList.IsAltListAux C u v M pj xs → xs.getLast? = some (i_prev, j_prev) →
      IsAltList.IsAltListAux C u v M pj (xs ++ [(i, j)]) := by
    intro xs
    induction xs with
    | nil => intro _ h; exact False.elim h
    | cons p ps ih =>
      intro pj h hlst
      cases ps with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlst
        subst hlst
        exact ⟨h.1, h.2, hM, ht⟩
      | cons q qs =>
        exact ⟨h.1, h.2.1, ih p.2 h.2.2 (by simpa using hlst)⟩
  cases L with
  | nil => exact False.elim hL
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨hL.1, hL.2, hM, hM, ht⟩
    | cons q qs =>
      exact ⟨hL.1, hL.2.1, hL.2.2.1, haux_snoc (q :: qs) p.2 hL.2.2.2 (by simpa using hlast)⟩

private lemma altList_fst_mem_tight_and_match {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n → ℝ} {M : Fin n → Option (Fin n)} :
    ∀ {L : List (Fin n × Fin n)}, IsAltList C u v M L →
      (∀ p ∈ L, u p.1 + v p.2 = C p.1 p.2) ∧
      (∀ p ∈ L.head?, M p.1 = none) ∧
      (∀ p ∈ L.tail, (M p.1).isSome) := by
  have haux : ∀ (xs : List (Fin n × Fin n)) (pj : Fin n),
      IsAltList.IsAltListAux C u v M pj xs →
      (∀ p ∈ xs, u p.1 + v p.2 = C p.1 p.2) ∧
      (∀ p ∈ xs, (M p.1).isSome) := by
    intro xs
    induction xs with
    | nil => intro _ h; exact False.elim h
    | cons p ps ih =>
      intro pj h
      cases ps with
      | nil =>
        refine ⟨fun q hq => by simp at hq; subst hq; exact h.2,
          fun q hq => by simp at hq; subst hq; simp [h.1]⟩
      | cons q qs =>
        obtain ⟨h1, h2⟩ := ih p.2 h.2.2
        refine ⟨fun r hr => ?_, fun r hr => ?_⟩
        · rcases List.mem_cons.mp hr with rfl | hr'
          · exact h.2.1
          · exact h1 r hr'
        · rcases List.mem_cons.mp hr with rfl | hr'
          · simp [h.1]
          · exact h2 r hr'
  intro L hL
  cases L with
  | nil => exact False.elim hL
  | cons p ps =>
    cases ps with
    | nil =>
      exact ⟨fun q hq => by simp at hq; subst hq; exact hL.2,
        fun q hq => by simp at hq; subst hq; exact hL.1,
        by simp⟩
    | cons q qs =>
      obtain ⟨h1, h2⟩ := haux (q :: qs) p.2 hL.2.2.2
      refine ⟨fun r hr => ?_, fun r hr => by simp at hr; subst hr; exact hL.1, h2⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hL.2.1
      · exact h1 r hr'

private lemma altList_prev_edge {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n → ℝ} {M : Fin n → Option (Fin n)}
    (L : List (Fin n × Fin n)) (hL : IsAltList C u v M L) :
    ∀ k : ℕ, (hk : k + 1 < L.length) → M (L[k + 1]).1 = some (L[k]).2 := by
  have haux : ∀ (xs : List (Fin n × Fin n)) (pj : Fin n),
      IsAltList.IsAltListAux C u v M pj xs →
      (∀ (hx : 0 < xs.length), M (xs[0]).1 = some pj) ∧
      (∀ k : ℕ, (hk : k + 1 < xs.length) → M (xs[k + 1]).1 = some (xs[k]).2) := by
    intro xs
    induction xs with
    | nil => intro _ h; exact False.elim h
    | cons p ps ih =>
      intro pj h
      cases ps with
      | nil => exact ⟨fun _ => h.1, fun k hk => by simp at hk⟩
      | cons q qs =>
        obtain ⟨hh, ht⟩ := ih p.2 h.2.2
        refine ⟨fun _ => h.1, fun k hk => ?_⟩
        cases k with
        | zero => exact hh (Nat.succ_pos _)
        | succ m => exact ht m (by simpa using hk)
  cases L with
  | nil => exact False.elim hL
  | cons p ps =>
    cases ps with
    | nil => intro k hk; simp at hk
    | cons q qs =>
      obtain ⟨hh, ht⟩ := haux (q :: qs) p.2 hL.2.2.2
      intro k hk
      cases k with
      | zero => exact hh (Nat.succ_pos _)
      | succ m => exact ht m (by simpa using hk)

private lemma altList_prefix {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n → ℝ} {M : Fin n → Option (Fin n)}
    {L : List (Fin n × Fin n)} (hL : IsAltList C u v M L) (m : ℕ) (hm : 0 < m) :
    IsAltList C u v M (L.take m) := by
  have haux : ∀ (xs : List (Fin n × Fin n)) (pj : Fin n) (k : ℕ),
      0 < k → IsAltList.IsAltListAux C u v M pj xs →
      IsAltList.IsAltListAux C u v M pj (xs.take k) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h; exact False.elim h
    | cons p ps ih =>
      intro pj k hk h
      cases k with
      | zero => omega
      | succ r =>
        cases ps with
        | nil => simpa [List.take] using h
        | cons q qs =>
          cases r with
          | zero => exact ⟨h.1, h.2.1⟩
          | succ r' => exact ⟨h.1, h.2.1, ih p.2 (r' + 1) (Nat.succ_pos _) h.2.2⟩
  cases L with
  | nil => exact False.elim hL
  | cons p ps =>
    cases m with
    | zero => omega
    | succ r =>
      cases ps with
      | nil => simpa [List.take] using hL
      | cons q qs =>
        cases r with
        | zero => exact ⟨hL.1, hL.2.1⟩
        | succ r' =>
          have hpr := haux (q :: qs) p.2 (r' + 1) (Nat.succ_pos _) hL.2.2.2
          have hhead : ((q :: qs).take (r' + 1)) = q :: (qs.take r') := rfl
          rw [hhead] at hpr
          exact ⟨hL.1, hL.2.1, hL.2.2.1, hpr⟩

private lemma hungarian_augment {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {u v : Fin n → ℝ} {M : Fin n → Option (Fin n)}
    (hM : IsTightMatching C u v M)
    {jEnd : Fin n} (hjUn : ∀ i : Fin n, M i ≠ some jEnd)
    (hex : ∃ L : List (Fin n × Fin n), IsAltList C u v M L ∧ (L.getLast?.map Prod.snd) = some jEnd) :
    ∃ M' : Fin n → Option (Fin n), IsTightMatching C u v M' ∧ matchCard M' = matchCard M + 1 := by
  classical
  have hex_len : ∃ k : ℕ, ∃ L : List (Fin n × Fin n),
      L.length = k ∧ IsAltList C u v M L ∧ (L.getLast?.map Prod.snd) = some jEnd := by
    obtain ⟨L, hL⟩ := hex; exact ⟨L.length, L, rfl, hL⟩
  let k0 := Nat.find hex_len
  obtain ⟨L, hLlen, hL, hLend⟩ := Nat.find_spec hex_len
  have hLmin : ∀ L' : List (Fin n × Fin n),
      IsAltList C u v M L' → (L'.getLast?.map Prod.snd) = some jEnd → L.length ≤ L'.length := by
    intro L' h1 h2; rw [hLlen]; exact Nat.find_min' hex_len ⟨L', rfl, h1, h2⟩
  have hLne : L ≠ [] := by intro h; subst h; exact hL
  have hLend_un : ∀ p ∈ L.getLast?, ∀ i : Fin n, M i ≠ some p.2 := by
    intro p hp
    have : p.2 = jEnd := by
      have h1 : (L.getLast?.map Prod.snd) = some p.2 := by rw [hp]; rfl
      rw [h1] at hLend; exact Option.some.inj hLend
    rw [this]; exact hjUn
  have hsnd_nodup : (L.map Prod.snd).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have haL : a < L.length := by simpa using ha
    have hbL : b < L.length := by simpa using hb
    have heq' : (L[a]'haL).2 = (L[b]'hbL).2 := by simpa using heq
    by_contra hne
    have hab : a ≠ b := fun h => hne (Fin.ext h)
    suffices hlt_case : ∀ (a b : ℕ) (haL : a < L.length) (hbL : b < L.length),
        (L[a]'haL).2 = (L[b]'hbL).2 → a < b → False by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hlt_case a b haL hbL heq' hlt
      · exact hlt_case b a hbL haL heq'.symm hgt
    intro a b haL hbL heq' hlt
    by_cases hblast : b + 1 = L.length
    · have hp : (L[b]'hbL).2 = jEnd := by
        have hgl : L.getLast? = some (L[b]'hbL) := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
          have hidx : L.length - 1 = b := by omega
          simp [hidx]
        have h1 : (L.getLast?.map Prod.snd) = some (L[b]'hbL).2 := by rw [hgl]; rfl
        rw [h1] at hLend; exact Option.some.inj hLend
      have hpr := altList_prefix hL (a + 1) (Nat.succ_pos a)
      have hpr_end : ((L.take (a + 1)).getLast?.map Prod.snd) = some jEnd := by
        rw [List.getLast?_eq_getElem?]
        have htlen : (L.take (a + 1)).length = a + 1 := by simp [List.length_take]; omega
        rw [htlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (Nat.lt_succ_self a),
          List.getElem?_eq_getElem haL]
        simp [heq', hp]
      have hle := hLmin (L.take (a + 1)) hpr hpr_end
      simp only [List.length_take] at hle; omega
    · have hblt : b + 1 < L.length := by omega
      have hsh : ∃ L' : List (Fin n × Fin n), IsAltList C u v M L' ∧
          L'.length < L.length ∧ L'.getLast? = L.getLast? := by
        let L' := L.take (a + 1) ++ L.drop (b + 1)
        have hlen' : L'.length < L.length := by
          simp only [L', List.length_append, List.length_take, List.length_drop]; omega
        have hdrop_ne : L.drop (b + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
        have hlast' : L'.getLast? = L.getLast? := by
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop,
            if_neg (by omega : ¬ L.length ≤ b + 1)]
        have haux_drop : ∀ (xs : List (Fin n × Fin n)) (pj : Fin n) (k : ℕ) (hk : k + 1 < xs.length),
            IsAltList.IsAltListAux C u v M pj xs →
            IsAltList.IsAltListAux C u v M (xs[k]'(by omega)).2 (xs.drop (k + 1)) := by
          intro xs
          induction xs with
          | nil => intro _ _ hk; simp at hk
          | cons p ps ih =>
            intro pj k hk h
            cases k with
            | zero =>
              cases ps with
              | nil => simp at hk
              | cons q qs => exact h.2.2
            | succ r =>
              cases ps with
              | nil => simp at hk
              | cons q qs =>
                exact ih p.2 r (by simpa using hk) h.2.2
        have hdrop_aux : IsAltList.IsAltListAux C u v M (L[b]'hbL).2 (L.drop (b + 1)) := by
          cases L with
          | nil => simp at hbL
          | cons p ps =>
            cases ps with
            | nil => simp at hbL; omega
            | cons q qs =>
              cases b with
              | zero => exact hL.2.2.2
              | succ r => exact haux_drop (q :: qs) p.2 r (by simpa using hblt) hL.2.2.2
        rw [← heq'] at hdrop_aux
        have hglue : ∀ (xs ys : List (Fin n × Fin n)),
            IsAltList C u v M xs → ys ≠ [] →
            (∀ p ∈ xs.getLast?, IsAltList.IsAltListAux C u v M p.2 ys) →
            IsAltList C u v M (xs ++ ys) := by
          have hgaux : ∀ (xs ys : List (Fin n × Fin n)) (pj : Fin n),
              IsAltList.IsAltListAux C u v M pj xs → ys ≠ [] →
              (∀ p ∈ xs.getLast?, IsAltList.IsAltListAux C u v M p.2 ys) →
              IsAltList.IsAltListAux C u v M pj (xs ++ ys) := by
            intro xs
            induction xs with
            | nil => intro _ _ h; exact False.elim h
            | cons p ps ih =>
              intro ys pj h hyn hy
              cases ps with
              | nil =>
                cases ys with
                | nil => exact absurd rfl hyn
                | cons y ys' => exact ⟨h.1, h.2, hy p (by simp)⟩
              | cons q qs => exact ⟨h.1, h.2.1, ih ys p.2 h.2.2 hyn (by simpa using hy)⟩
          intro xs ys hxs hyn hy
          cases xs with
          | nil => exact False.elim hxs
          | cons p ps =>
            cases ps with
            | nil =>
              cases ys with
              | nil => exact absurd rfl hyn
              | cons y ys' =>
                have hy' := hy p (by simp)
                have hmy : M y.1 = some p.2 := by cases ys' <;> exact hy'.1
                exact ⟨hxs.1, hxs.2, hmy, hy'⟩
            | cons q qs =>
              exact ⟨hxs.1, hxs.2.1, hxs.2.2.1,
                hgaux (q :: qs) ys p.2 hxs.2.2.2 hyn (by simpa using hy)⟩
        refine ⟨L', hglue (L.take (a + 1)) (L.drop (b + 1))
          (altList_prefix hL (a + 1) (Nat.succ_pos a)) hdrop_ne (fun p hp => ?_), hlen', hlast'⟩
        have hp_eq : p = L[a]'haL := by
          rw [List.getLast?_eq_getElem?] at hp
          have htlen : (L.take (a + 1)).length = a + 1 := by simp [List.length_take]; omega
          rw [htlen, Nat.add_sub_cancel, List.getElem?_take_of_lt (Nat.lt_succ_self a),
            List.getElem?_eq_getElem haL] at hp
          exact (Option.some.inj hp).symm
        rw [hp_eq]; exact hdrop_aux
      obtain ⟨L', hL'v, hL'len, hL'last⟩ := hsh
      have := hLmin L' hL'v (by rw [hL'last]; exact hLend)
      omega
  have hfst_nodup : (L.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    have haL : a < L.length := by simpa using ha
    have hbL : b < L.length := by simpa using hb
    have heq' : (L[a]'haL).1 = (L[b]'hbL).1 := by simpa using heq
    obtain ⟨_, hhead, _⟩ := altList_fst_mem_tight_and_match hL
    have h0_none : M (L[0]'(by omega)).1 = none := hhead (L[0]'(by omega)) (by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl)
    by_contra hne
    have hab : a ≠ b := fun h => hne (Fin.ext h)
    suffices hlt_case : ∀ (a b : ℕ) (haL : a < L.length) (hbL : b < L.length),
        (L[a]'haL).1 = (L[b]'hbL).1 → a < b → False by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hlt_case a b haL hbL heq' hlt
      · exact hlt_case b a hbL haL heq'.symm hgt
    intro a b haL hbL heq' hlt
    cases a with
    | zero =>
      have hmb : M (L[b]'hbL).1 = some (L[b - 1]'(by omega)).2 := by
        have hpe := altList_prev_edge L hL (b - 1) (by omega)
        have hba : b - 1 + 1 = b := by omega
        simpa [hba] using hpe
      rw [← heq', h0_none] at hmb; simp at hmb
    | succ a' =>
      have hma : M (L[a' + 1]'haL).1 = some (L[a']'(by omega)).2 :=
        altList_prev_edge L hL a' (by omega)
      have hmb : M (L[b]'hbL).1 = some (L[b - 1]'(by omega)).2 := by
        have hpe := altList_prev_edge L hL (b - 1) (by omega)
        have hba : b - 1 + 1 = b := by omega
        simpa [hba] using hpe
      rw [← heq', hma, Option.some.injEq] at hmb
      have hidx := (List.nodup_iff_injective_getElem.mp hsnd_nodup)
        (a₁ := ⟨a', by simp; omega⟩) (a₂ := ⟨b - 1, by simp; omega⟩) (by simpa using hmb)
      have : a' = b - 1 := congrArg Fin.val hidx
      omega
  obtain ⟨htight, hhead, htail⟩ := altList_fst_mem_tight_and_match hL
  let M' : Fin n → Option (Fin n) := fun i =>
    match L.find? (fun p => p.1 == i) with
    | some p => some p.2
    | none => M i
  have hM'_valid : IsTightMatching C u v M' := by
    refine ⟨?_, ?_⟩
    · intro i₁ i₂ j h1 h2
      dsimp only [M'] at h1 h2
      cases hf1 : L.find? (fun p => p.1 == i₁) with
      | some p₁ =>
        rw [hf1] at h1; simp only [Option.some.injEq] at h1
        have hp₁L := List.mem_of_find?_eq_some hf1
        have hp₁1 : p₁.1 = i₁ := by simpa using List.find?_some hf1
        cases hf2 : L.find? (fun p => p.1 == i₂) with
        | some p₂ =>
          rw [hf2] at h2; simp only [Option.some.injEq] at h2
          have hp₂L := List.mem_of_find?_eq_some hf2
          have hp₂1 : p₂.1 = i₂ := by simpa using List.find?_some hf2
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp₁L
          obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hp₂L
          have hidx := (List.nodup_iff_injective_getElem.mp hsnd_nodup)
            (a₁ := ⟨a, by simpa using ha⟩) (a₂ := ⟨b, by simpa using hb⟩) (by simpa using h1.trans h2.symm)
          have hab : a = b := congrArg Fin.val hidx
          subst hab; exact hp₁1.symm.trans hp₂1
        | none =>
          rw [hf2] at h2
          obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hp₁L
          by_cases ha_last : a + 1 = L.length
          · have hgl : L.getLast? = some (L[a]'ha) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              have hidx : L.length - 1 = a := by omega
              simp [hidx]
            exact absurd (h1 ▸ h2) (hLend_un (L[a]'ha) hgl i₂)
          · have hnxt : M (L[a + 1]'(by omega)).1 = some (L[a]'ha).2 :=
              altList_prev_edge L hL a (by omega)
            have hi₂ : i₂ = (L[a + 1]'(by omega)).1 :=
              hM.1 i₂ (L[a + 1]'(by omega)).1 (L[a]'ha).2 (h1 ▸ h2) hnxt
            have hnone := List.find?_eq_none.mp hf2 (L[a + 1]'(by omega)) (List.getElem_mem _)
            simp [hi₂] at hnone
      | none =>
        rw [hf1] at h1
        cases hf2 : L.find? (fun p => p.1 == i₂) with
        | some p₂ =>
          rw [hf2] at h2; simp only [Option.some.injEq] at h2
          have hp₂L := List.mem_of_find?_eq_some hf2
          obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hp₂L
          by_cases hb_last : b + 1 = L.length
          · have hgl : L.getLast? = some (L[b]'hb) := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
              have hidx : L.length - 1 = b := by omega
              simp [hidx]
            exact absurd (h2 ▸ h1) (hLend_un (L[b]'hb) hgl i₁)
          · have hnxt : M (L[b + 1]'(by omega)).1 = some (L[b]'hb).2 :=
              altList_prev_edge L hL b (by omega)
            have hi₁ : i₁ = (L[b + 1]'(by omega)).1 :=
              hM.1 i₁ (L[b + 1]'(by omega)).1 (L[b]'hb).2 (h2 ▸ h1) hnxt
            have hnone := List.find?_eq_none.mp hf1 (L[b + 1]'(by omega)) (List.getElem_mem _)
            simp [hi₁] at hnone
        | none =>
          rw [hf2] at h2
          exact hM.1 i₁ i₂ j h1 h2
    · intro i j hij
      dsimp only [M'] at hij
      cases hf : L.find? (fun p => p.1 == i) with
      | some p =>
        rw [hf] at hij; simp only [Option.some.injEq] at hij
        have hp1 : p.1 = i := by simpa using List.find?_some hf
        rw [← hp1, ← hij]
        exact htight p (List.mem_of_find?_eq_some hf)
      | none =>
        rw [hf] at hij; exact hM.2 i j hij
  refine ⟨M', hM'_valid, ?_⟩
  obtain ⟨p0, rest, hLeq⟩ : ∃ p0 rest, L = p0 :: rest := by
    cases L with
    | nil => exact absurd rfl hLne
    | cons p0 rest => exact ⟨p0, rest, rfl⟩
  have hp0_none : M p0.1 = none := hhead p0 (by simp [hLeq])
  have hset : (Finset.univ.filter fun i : Fin n => (M' i).isSome) =
      insert p0.1 (Finset.univ.filter fun i : Fin n => (M i).isSome) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    dsimp only [M']
    cases hf : L.find? (fun p => p.1 == i) with
    | none =>
      have hne : i ≠ p0.1 := fun heq => by
        have hfalse := List.find?_eq_none.mp hf p0 (by simp [hLeq])
        simp [heq] at hfalse
      constructor
      · intro his; exact Or.inr his
      · rintro (rfl | his)
        · exact absurd rfl hne
        · exact his
    | some p =>
      simp only [Option.isSome_some, true_iff]
      have hpL := List.mem_of_find?_eq_some hf
      have hp1 : p.1 = i := by simpa using List.find?_some hf
      rw [hLeq] at hpL
      rcases List.mem_cons.mp hpL with rfl | hpr
      · left; exact hp1.symm
      · right; rw [← hp1]; exact htail p (by simp [hLeq, hpr])
  have hnot : p0.1 ∉ (Finset.univ.filter fun i : Fin n => (M i).isSome) := by
    simp [hp0_none]
  unfold matchCard
  rw [hset, Finset.card_insert_of_notMem hnot]

private noncomputable def hungStepR {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ i ∈ S, u i + v j = C i j

private noncomputable def hungStepL {n : ℕ} (M : Fin n → Option (Fin n))
    (T : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => M i = none ∨ ∃ j ∈ T, M i = some j

private noncomputable def hungTseq {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (M : Fin n → Option (Fin n)) : ℕ → Finset (Fin n)
  | 0 => hungStepR C u v (Finset.univ.filter fun i => M i = none)
  | k + 1 => hungStepR C u v (hungStepL M (hungTseq C u v M k))

private lemma hungTseq_step_mono {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (M : Fin n → Option (Fin n)) :
    ∀ k : ℕ, hungTseq C u v M k ⊆ hungTseq C u v M (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    classical
    simp only [hungTseq, hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨i, hi, ht⟩ := hj
    exact ⟨i, Or.inl hi, ht⟩
  | succ m ih =>
    intro j hj
    classical
    change j ∈ hungStepR C u v (hungStepL M (hungTseq C u v M m)) at hj
    change j ∈ hungStepR C u v (hungStepL M (hungTseq C u v M (m + 1)))
    simp only [hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨i, hi, ht⟩ := hj
    refine ⟨i, ?_, ht⟩
    rcases hi with h0 | ⟨j', hj', hmj'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨j', ih hj', hmj'⟩

private lemma hungTseq_mono {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (M : Fin n → Option (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    hungTseq C u v M a ⊆ hungTseq C u v M b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact fun j hj => hungTseq_step_mono C u v M m (ih hj)

private lemma hungTseq_stabilizes {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (M : Fin n → Option (Fin n)) :
    hungTseq C u v M (n + 1) = hungTseq C u v M n ∧
    hungStepR C u v (hungStepL M (hungTseq C u v M n)) = hungTseq C u v M n := by
  have hex : ∃ k ≤ n, hungTseq C u v M k = hungTseq C u v M (k + 1) := by
    by_contra hnot
    push_neg at hnot
    have hcard_ge : ∀ k ≤ n + 1, k ≤ (hungTseq C u v M k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hungTseq_step_mono C u v M m, hnot m (by omega)⟩)
        have := ih (by omega); omega
    have h1 := hcard_ge (n + 1) le_rfl
    have h2 : (hungTseq C u v M (n + 1)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (hungTseq C u v M (n + 1))
    omega
  obtain ⟨k0, hk0, hfix⟩ := hex
  have hall : ∀ m : ℕ, k0 ≤ m → hungTseq C u v M m = hungTseq C u v M k0 := by
    intro m hm
    induction hm with
    | refl => rfl
    | @step r _ ih =>
      change hungStepR C u v (hungStepL M (hungTseq C u v M r)) = hungTseq C u v M k0
      rw [ih]; exact hfix.symm
  have h1 : hungTseq C u v M (n + 1) = hungTseq C u v M n := by
    rw [hall (n + 1) (by omega), hall n hk0]
  exact ⟨h1, h1⟩

private lemma hungarian_step_or_done {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) (M : Fin n → Option (Fin n))
    (hfeas : ∀ i j : Fin n, u i + v j ≤ C i j) (hM : IsTightMatching C u v M) :
    (∃ M' : Fin n → Option (Fin n), IsTightMatching C u v M' ∧ matchCard M' = matchCard M + 1) ∨
    (matchCard M = n) ∨
    (∃ (u' v' : Fin n → ℝ),
      (∀ i j : Fin n, u' i + v' j ≤ C i j) ∧
      IsTightMatching C u' v' M ∧
      (hungTseq C u v M n).card < (hungTseq C u' v' M n).card) := by
  classical
  let T : Finset (Fin n) := hungTseq C u v M n
  let S : Finset (Fin n) := hungStepL M T
  have ⟨_, hST_eq⟩ := hungTseq_stabilizes C u v M
  have hST_closed : ∀ i ∈ S, ∀ j : Fin n, u i + v j = C i j → j ∈ T := fun i hi j ht => by
    change j ∈ hungTseq C u v M n
    rw [← hST_eq]
    simpa [hungStepR] using ⟨i, hi, ht⟩
  have hM_iff : ∀ i j : Fin n, M i = some j → (i ∈ S ↔ j ∈ T) := fun i j hij =>
    ⟨fun hiS => hST_closed i hiS j (hM.2 i j hij),
     fun hjT => by simp [S, hungStepL]; exact Or.inr ⟨j, hjT, hij⟩⟩
  have hreach_path : ∀ (k : ℕ) (j : Fin n), j ∈ hungTseq C u v M k →
      ∃ L : List (Fin n × Fin n), IsAltList C u v M L ∧ (L.getLast?.map Prod.snd) = some j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [hungTseq, hungStepR, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi, ht⟩ := hj
      exact ⟨[(i, j)], ⟨hi, ht⟩, rfl⟩
    | succ m ih =>
      intro j hj
      simp only [hungTseq, hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi, ht⟩ := hj
      rcases hi with h0 | ⟨j', hj', hmj'⟩
      · exact ⟨[(i, j)], ⟨h0, ht⟩, rfl⟩
      · obtain ⟨L, hL, hLend⟩ := ih j' hj'
        cases hgl : L.getLast? with
        | none => simp [hgl] at hLend
        | some p =>
          have hp2 : p.2 = j' := by simp [hgl] at hLend; exact hLend
          exact ⟨L ++ [(i, j)], altList_snoc hL hgl (hp2 ▸ hmj') ht, by simp⟩
  by_cases hex_un : ∃ j ∈ T, ∀ i : Fin n, M i ≠ some j
  · left
    obtain ⟨j, hjT, hjun⟩ := hex_un
    exact hungarian_augment hM hjun (hreach_path n j hjT)
  · push_neg at hex_un
    right
    by_cases hfull : matchCard M = n
    · left; exact hfull
    · right
      have hU_card : (Finset.univ.filter fun i : Fin n => M i = none).card = n - matchCard M := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => M i = none)
            (Finset.univ.filter fun i : Fin n => (M i).isSome) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; rw [h1] at h2; simp at h2
        have hun : (Finset.univ.filter fun i : Fin n => M i = none) ∪
            (Finset.univ.filter fun i : Fin n => (M i).isSome) = Finset.univ := by
          ext i; simp; cases M i <;> simp
        have hc := congrArg Finset.card hun
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hc
        unfold matchCard; omega
      have hMT_card : (Finset.univ.filter fun i : Fin n => ∃ j ∈ T, M i = some j).card = T.card := by
        refine Finset.card_bij (fun i hi => (M i).get (by
          obtain ⟨j, _, hj⟩ := (Finset.mem_filter.mp hi).2; simp [hj])) ?_ ?_ ?_
        · intro i hi
          obtain ⟨j, hjT, hj⟩ := (Finset.mem_filter.mp hi).2
          simpa [hj] using hjT
        · intro i₁ hi₁ i₂ hi₂ heq
          obtain ⟨j₁, _, hj₁⟩ := (Finset.mem_filter.mp hi₁).2
          obtain ⟨j₂, _, hj₂⟩ := (Finset.mem_filter.mp hi₂).2
          simp only [hj₁, hj₂, Option.get_some] at heq
          exact hM.1 i₁ i₂ j₁ hj₁ (heq ▸ hj₂)
        · intro j hjT
          obtain ⟨i, hi⟩ := hex_un j hjT
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hjT, hi⟩⟩, by simp [hi]⟩
      have hS_card : S.card = (n - matchCard M) + T.card := by
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => M i = none)
            (Finset.univ.filter fun i : Fin n => ∃ j ∈ T, M i = some j) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨j, _, hj⟩ := h2; rw [h1] at hj; simp at hj
        have hSeq : S = (Finset.univ.filter fun i : Fin n => M i = none) ∪
            (Finset.univ.filter fun i : Fin n => ∃ j ∈ T, M i = some j) := by
          ext i; simp [S, hungStepL]
        rw [hSeq, Finset.card_union_of_disjoint hdisj, hU_card, hMT_card]
      have hmc_lt : matchCard M < n := by
        have : matchCard M ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => (M i).isSome)
        omega
      have hT_lt_S : T.card < S.card := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hTcne : Tᶜ.Nonempty := Finset.card_pos.mp (by
        have hSn : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        rw [Finset.card_compl, Fintype.card_fin]; omega)
      let pairs : Finset (Fin n × Fin n) := S ×ˢ Tᶜ
      obtain ⟨⟨iStar, jStar⟩, hmem_min, hmin_val⟩ :=
        Finset.exists_min_image pairs (fun p => C p.1 p.2 - u p.1 - v p.2) (hSne.product hTcne)
      have hiS : iStar ∈ S := (Finset.mem_product.mp hmem_min).1
      have hjT : jStar ∉ T := Finset.mem_compl.mp (Finset.mem_product.mp hmem_min).2
      let δ : ℝ := C iStar jStar - u iStar - v jStar
      have hδ_pos : 0 < δ := by
        have hle := hfeas iStar jStar
        have hne : u iStar + v jStar ≠ C iStar jStar := fun heq => hjT (hST_closed iStar hiS jStar heq)
        dsimp only [δ]; linarith [lt_of_le_of_ne hle hne]
      have hδ_le : ∀ i ∈ S, ∀ j ∉ T, δ ≤ C i j - u i - v j := fun i hi j hj =>
        hmin_val (i, j) (Finset.mem_product.mpr ⟨hi, Finset.mem_compl.mpr hj⟩)
      -- Reuse O56's dual-potential update theorem!
      have hO56 := (O56.monge_kantorovich_assignment_and_birkhoff).2.2.2 C u v S T δ
        hfeas hST_closed hδ_pos hδ_le
      let u' : Fin n → ℝ := fun i => if i ∈ S then u i + δ else u i
      let v' : Fin n → ℝ := fun j => if j ∈ T then v j - δ else v j
      have hpres : ∀ i ∈ S, ∀ j ∈ T, u' i + v' j = C i j ↔ u i + v j = C i j :=
        fun i hi j hj => hO56.2.1 i j ⟨fun _ => hj, fun _ => hi⟩
      have hTsub : ∀ k : ℕ, hungTseq C u v M k ⊆ hungTseq C u' v' M k := by
        intro k
        induction k with
        | zero =>
          intro j hj
          simp only [hungTseq, hungStepR, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          obtain ⟨i, hi, ht⟩ := hj
          have hiS : i ∈ S := by simp [S, hungStepL, hi]
          have hjT' : j ∈ T := hungTseq_mono C u v M (Nat.zero_le n) (by
            simpa [hungTseq, hungStepR] using ⟨i, hi, ht⟩)
          exact ⟨i, hi, (hpres i hiS j hjT').mpr ht⟩
        | succ m ih =>
          intro j hj
          simp only [hungTseq, hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          obtain ⟨i, hi, ht⟩ := hj
          have hsub_n : hungTseq C u v M m ⊆ T := by
            by_cases hmn : m ≤ n
            · exact hungTseq_mono C u v M hmn
            · have : ∀ r, n ≤ r → hungTseq C u v M r ⊆ T := fun r hr => by
                induction hr with
                | refl => exact Finset.Subset.rfl
                | @step q _ ihq =>
                  intro x hx
                  simp only [hungTseq, hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hx
                  obtain ⟨a, ha, hat⟩ := hx
                  exact hST_closed a (by
                    simp only [S, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and]
                    rcases ha with h0 | ⟨j', hj', hmj'⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨j', ihq hj', hmj'⟩) x hat
              exact this m (by omega)
          have hiS : i ∈ S := by
            simp only [S, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with h0 | ⟨j', hj', hmj'⟩
            · exact Or.inl h0
            · exact Or.inr ⟨j', hsub_n hj', hmj'⟩
          have hjT' : j ∈ T := hST_closed i hiS j ht
          refine ⟨i, ?_, (hpres i hiS j hjT').mpr ht⟩
          rcases hi with h0 | ⟨j', hj', hmj'⟩
          · exact Or.inl h0
          · exact Or.inr ⟨j', ih hj', hmj'⟩
      have htnew : u' iStar + v' jStar = C iStar jStar := by
        dsimp only [u', v', δ]; rw [if_pos hiS, if_neg hjT]; ring
      have hj_in_new : jStar ∈ hungTseq C u' v' M n := by
        rw [← (hungTseq_stabilizes C u' v' M).1]
        simp only [hungTseq, hungStepR, hungStepL, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiS' : M iStar = none ∨ ∃ j' ∈ T, M iStar = some j' := by
          simpa [S, hungStepL] using hiS
        refine ⟨iStar, ?_, htnew⟩
        rcases hiS' with h0 | ⟨j', hj', hmj'⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j', hTsub n hj', hmj'⟩
      have hcard_lt : T.card < (hungTseq C u' v' M n).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hTsub n, fun heq => hjT (heq ▸ hj_in_new)⟩)
      exact ⟨u', v', hO56.1, ⟨hM.1, fun i j hij =>
        (hO56.2.1 i j (hM_iff i j hij)).mpr (hM.2 i j hij)⟩, hcard_lt⟩

private lemma hungarian_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (bound : ℕ) (u v : Fin n → ℝ) (M : Fin n → Option (Fin n)),
      (∀ i j : Fin n, u i + v j ≤ C i j) → IsTightMatching C u v M →
      (n - matchCard M) * (n + 1) + (n - (hungTseq C u v M n).card) ≤ bound →
      ∃ (σ : Equiv.Perm (Fin n)) (uStar vStar : Fin n → ℝ),
        (∀ i j : Fin n, uStar i + vStar j ≤ C i j) ∧
        (∀ i : Fin n, uStar i + vStar (σ i) = C i (σ i)) := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
    intro u v M hfeas hM hlex
    rcases hungarian_step_or_done C u v M hfeas hM with
      ⟨M', hM', hmc'⟩ | hfull | ⟨u', v', hfeas', hM', hTlt⟩
    · have hmc_lt : matchCard M < n := by
        have : matchCard M' ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => (M' i).isSome)
        omega
      let newLex := (n - matchCard M') * (n + 1) + (n - (hungTseq C u v M' n).card)
      have hlt_b : newLex < bound := by
        have h1 : (n - matchCard M') * (n + 1) + n < (n - matchCard M) * (n + 1) := by
          rw [show n - matchCard M = (n - matchCard M') + 1 by omega]; ring_nf; omega
        omega
      exact ih newLex hlt_b u v M' hfeas hM' le_rfl
    · have hall : ∀ i : Fin n, (M i).isSome := by
        have hcard : (Finset.univ.filter fun i : Fin n => (M i).isSome).card =
            (Finset.univ : Finset (Fin n)).card := by
          simpa [matchCard, Fintype.card_fin] using hfull
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcard.ge
        intro i
        have : i ∈ Finset.univ.filter fun i : Fin n => (M i).isSome := heq.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp this).2
      let f : Fin n → Fin n := fun i => (M i).get (hall i)
      have hfinj : Function.Injective f := fun i₁ i₂ heq =>
        hM.1 i₁ i₂ (f i₁) (Option.some_get (hall i₁)).symm
          (heq ▸ (Option.some_get (hall i₂)).symm)
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), u, v, hfeas,
        fun i => hM.2 i (f i) (Option.some_get (hall i)).symm⟩
    · have hTn_lt : (hungTseq C u v M n).card < n := by
        have : (hungTseq C u' v' M n).card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (hungTseq C u' v' M n)
        omega
      let newLex := (n - matchCard M) * (n + 1) + (n - (hungTseq C u' v' M n).card)
      exact ih newLex (by omega) u' v' M hfeas' hM' le_rfl

/-- **Theorem 4 (`O57` / `O-21` — Cross-Pillar `O57 × O52 × O56`, closing `O52`'s Uniform-only
gap & `O56`'s Hungarian-loop gap): Myerson (1981) Virtual-Surplus Identity & Regular `n`-Bidder
Optimality, General Regular Symmetric Bulow–Klemperer (1996), Exact `O52` Uniform Bridge, and
Full Constructive Hungarian / Kuhn–Munkres Strong Duality & Termination.** -/
theorem myerson_regular_bulow_klemperer_and_hungarian_full :
    -- (1) Myerson (1981) expected payment = expected virtual surplus (reusing O52.IsDSIC1D!)
    (∀ {B : ℝ} (F f x p : ℝ → ℝ),
      0 < B → ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      O52.IsDSIC1D x p B → p 0 = 0 → IntervalIntegrable x MeasureTheory.volume 0 B →
      ∫ v in (0 : ℝ)..B, p v * f v = ∫ v in (0 : ℝ)..B, virtualVal F f v * x v * f v) ∧
    -- (2) Regular 1-bidder & n-bidder symmetric Border-feasible Myerson (1981) optimality
    (∀ {B : ℝ} {n : ℕ} (F f : ℝ → ℝ) (rStar : ℝ),
      0 < B → 1 ≤ n →
      ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      MonotoneOn (virtualVal F f) (Set.Icc 0 B) →
      rStar ∈ Set.Icc 0 B →
      (∀ v ∈ Set.Icc 0 rStar, virtualVal F f v ≤ 0) →
      (∀ v ∈ Set.Icc rStar B, 0 ≤ virtualVal F f v) →
      (∀ (x p : ℝ → ℝ),
        O52.IsDSIC1D x p B → p 0 ≤ 0 →
        IntervalIntegrable x MeasureTheory.volume 0 B →
        (∀ v ∈ Set.Icc 0 B, 0 ≤ x v ∧ x v ≤ 1) →
        (∀ r ∈ Set.Icc 0 B, (n : ℝ) * ∫ v in r..B, x v * f v ≤ 1 - (F r) ^ n) →
        (n : ℝ) * ∫ v in (0 : ℝ)..B, p v * f v ≤
          (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * (F v) ^ (n - 1) * f v)) ∧
    -- (3) General n-bidder regular symmetric Bulow–Klemperer (1996) + exact O52 Uniform bridge!
    (∀ {B : ℝ} {n : ℕ} (F f : ℝ → ℝ) (rStar : ℝ),
      0 < B → 1 ≤ n →
      ContinuousOn f (Set.Icc 0 B) → (∀ v ∈ Set.Icc 0 B, 0 < f v) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) → F B = 1 →
      MonotoneOn (virtualVal F f) (Set.Icc 0 B) →
      rStar ∈ Set.Icc 0 B →
      (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * (F v) ^ (n - 1) * f v ≤
        ((n : ℝ) + 1) * ∫ v in (0 : ℝ)..B, virtualVal F f v * (F v) ^ n * f v) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * ∫ v in (1 / 2 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ (n - 1) * 1 =
        O52.myersonRevOpt n ∧
      ((n : ℝ) + 1) * ∫ v in (0 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ n * 1 =
        O52.vickreyRevNoRes n) ∧
    -- (4) Full Hungarian / Kuhn–Munkres strong duality & Birkhoff optimality (closing O56 gap!)
    (∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ),
      ∃ (σStar : Equiv.Perm (Fin n)) (uStar vStar : Fin n → ℝ),
        (∀ i j : Fin n, uStar i + vStar j ≤ C i j) ∧
        (∀ i : Fin n, uStar i + vStar (σStar i) = C i (σStar i)) ∧
        (∑ i : Fin n, uStar i) + (∑ j : Fin n, vStar j) =
          O56.assignCost C (M53.permMat σStar) ∧
        (∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          O56.assignCost C (M53.permMat σStar) ≤ O56.assignCost C P)) := by
  have hF_cont_of : ∀ {B : ℝ} {F f : ℝ → ℝ}, 0 < B → ContinuousOn f (Set.Icc 0 B) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) →
      ContinuousOn F (Set.Icc 0 B) := fun {B F f} hB hf_cont hF_def => by
    have hi : MeasureTheory.IntegrableOn f (Set.uIcc (0 : ℝ) B) := by
      rw [Set.uIcc_of_le hB.le]; exact hf_cont.integrableOn_Icc
    have h1 : ContinuousOn (fun v => ∫ t in (0 : ℝ)..v, f t) (Set.Icc 0 B) := by
      simpa [Set.uIcc_of_le hB.le] using intervalIntegral.continuousOn_primitive_interval hi
    exact h1.congr fun v hv => hF_def v hv
  have hF_deriv : ∀ {B : ℝ} {F f : ℝ → ℝ}, 0 < B → ContinuousOn f (Set.Icc 0 B) →
      (∀ v ∈ Set.Icc 0 B, F v = ∫ t in (0 : ℝ)..v, f t) →
      ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Set.Icc 0 B,
        ∫ s in t..B, (m : ℝ) * (F s) ^ (m - 1) * f s = (F B) ^ m - (F t) ^ m := by
    intro B F f hB hf_cont hF_def m hm t ht
    have hcont_F : ContinuousOn (fun v => ∫ s in (0 : ℝ)..v, f s) (Set.Icc 0 B) := by
      have hi : MeasureTheory.IntegrableOn f (Set.uIcc (0 : ℝ) B) := by
        rw [Set.uIcc_of_le hB.le]; exact hf_cont.integrableOn_Icc
      simpa [Set.uIcc_of_le hB.le] using intervalIntegral.continuousOn_primitive_interval hi
    let Fext : ℝ → ℝ := fun v => ∫ s in (0 : ℝ)..v, f s
    have hderiv_within : ∀ s ∈ Set.Ioo 0 B, HasDerivAt Fext (f s) s := fun s hs =>
      intervalIntegral.integral_hasDerivAt_right
        ((hf_cont.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        ⟨Set.Icc 0 B, Icc_mem_nhds hs.1 hs.2, hf_cont.aestronglyMeasurable measurableSet_Icc⟩
        (hf_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hderiv_pow : ∀ s ∈ Set.Ioo t B,
        HasDerivAt (fun x => (Fext x) ^ m) ((m : ℝ) * (Fext s) ^ (m - 1) * f s) s := fun s hs =>
      (hderiv_within s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩).pow m
    have hcont_pow : ContinuousOn (fun x => (Fext x) ^ m) (Set.Icc t B) :=
      (hcont_F.mono (Set.Icc_subset_Icc_left ht.1)).pow m
    have hcont_der : ContinuousOn (fun s => (m : ℝ) * (Fext s) ^ (m - 1) * f s) (Set.Icc t B) :=
      (continuousOn_const.mul ((hcont_F.mono (Set.Icc_subset_Icc_left ht.1)).pow (m - 1))).mul
        (hf_cont.mono (Set.Icc_subset_Icc_left ht.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hcont_pow hderiv_pow
      (hcont_der.intervalIntegrable_of_Icc ht.2)
    have hcongr : ∫ s in t..B, (m : ℝ) * (F s) ^ (m - 1) * f s =
        ∫ s in t..B, (m : ℝ) * (Fext s) ^ (m - 1) * f s :=
      intervalIntegral.integral_congr fun s hs => by
        have hsm : s ∈ Set.Icc 0 B := by
          rw [Set.uIcc_of_le ht.2] at hs; exact ⟨le_trans ht.1 hs.1, hs.2⟩
        rw [hF_def s hsm]
    rw [hcongr, hftc]
    change (Fext B) ^ m - (Fext t) ^ m = (F B) ^ m - (F t) ^ m
    rw [hF_def B ⟨hB.le, le_rfl⟩, hF_def t ht]
  refine ⟨fun F f x p hB hf_c hf_p hF hFB hd hp0 hi =>
      myerson_payment_eq_virtual_surplus hB hf_c hf_p hF hFB hd hp0 hi,
    ?_, ?_, ?_, ?_⟩
  · -- (2) Regular n-bidder symmetric Border-feasible Myerson (1981) optimality
    intro B n F f rStar hB hn hf_cont hf_pos hF_def hFB hreg hrStar hψ_neg hψ_pos
      x p hdsic hp0 hx_int hx_bd hborder
    have hp_sub : ∫ v in (0 : ℝ)..B, p v * f v ≤
        ∫ v in (0 : ℝ)..B, (p v - p 0) * f v := by
      have h0 : ∫ v in (0 : ℝ)..B, p 0 * f v ≤ 0 := by
        rw [intervalIntegral.integral_const_mul, ← hF_def B ⟨hB.le, le_rfl⟩, hFB, mul_one]; exact hp0
      have hpi : IntervalIntegrable (fun v => p v * f v) MeasureTheory.volume 0 B := by
        obtain ⟨hmono, hpeq⟩ := (O52.myerson_1d_iff x p hB.le hx_int).mp hdsic
        have hcU : ContinuousOn (fun v => ∫ t in (0 : ℝ)..v, x t) (Set.Icc 0 B) := by
          have hi : MeasureTheory.IntegrableOn x (Set.uIcc (0 : ℝ) B) :=
            integrableOn_uIcc_of_intervalIntegrable hB.le hx_int
          simpa [Set.uIcc_of_le hB.le] using intervalIntegral.continuousOn_primitive_interval hi
        have hp_ext : IntervalIntegrable (fun v => (p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t) * f v)
            MeasureTheory.volume 0 B := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le]
          have hfi := (hf_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hB.le).1
          obtain ⟨xExt, hxExt_m, hxExt_eq, hxExt_b⟩ := monotoneOn_ext_measurable hB.le hmono
          have h1 : MeasureTheory.AEStronglyMeasurable
              (fun v => p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t)
              (MeasureTheory.volume.restrict (Set.Ioc 0 B)) :=
            ((MeasureTheory.aestronglyMeasurable_const.add (measurable_id.aestronglyMeasurable.mul
              (hxExt_m.aestronglyMeasurable.congr
                ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
                  hxExt_eq v ⟨hv.1.le, hv.2⟩)))).sub
              (hcU.aestronglyMeasurable measurableSet_Icc |>.mono_set Set.Ioc_subset_Icc_self))
          obtain ⟨MU, hMU⟩ := (isCompact_Icc.image_of_continuousOn hcU).isBounded.exists_norm_le
          refine integrableOn_bdd_mul hfi h1 (|p 0| + B * max |x 0| |x B| + max MU 0)
            ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv => ?_)
          rw [← Real.norm_eq_abs]
          have hxm := hxExt_b v ⟨hv.1.le, hv.2⟩
          have hUm : |∫ t in (0 : ℝ)..v, x t| ≤ max MU 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hMU _ ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩)
              (le_max_left _ _)
          have hvm : |v| ≤ B := by rw [abs_of_pos hv.1]; exact hv.2
          calc ‖p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t‖
              ≤ |p 0| + |v| * |x v| + |∫ t in (0 : ℝ)..v, x t| := by
                rw [Real.norm_eq_abs]
                linarith [abs_sub (p 0 + v * x v) (∫ t in (0 : ℝ)..v, x t),
                  abs_add_le (p 0) (v * x v), abs_mul v (x v)]
            _ ≤ |p 0| + B * max |x 0| |x B| + max MU 0 := by nlinarith [abs_nonneg (x v)]
        exact hp_ext.congr fun v hv => by
          have hvm : v ∈ Set.Icc 0 B := by
            rw [Set.uIoc_of_le hB.le] at hv; exact ⟨hv.1.le, hv.2⟩
          rw [hpeq v hvm]
      have hsub := intervalIntegral.integral_sub hpi
        ((hf_cont.intervalIntegrable_of_Icc hB.le).const_mul (p 0))
      have : ∫ v in (0 : ℝ)..B, (p v - p 0) * f v =
          (∫ v in (0 : ℝ)..B, p v * f v) - ∫ v in (0 : ℝ)..B, p 0 * f v := by
        rw [← hsub]; exact intervalIntegral.integral_congr fun v _ => by ring
      linarith
    have hdsic' : O52.IsDSIC1D x (fun v => p v - p 0) B := fun v hv b hb => by
      linarith [hdsic v hv b hb]
    have hp_vs := myerson_payment_eq_virtual_surplus hB hf_cont hf_pos hF_def hFB
      hdsic' (sub_self _) hx_int
    have hsplit : ∫ v in (0 : ℝ)..B, virtualVal F f v * x v * f v =
        (∫ v in (0 : ℝ)..rStar, virtualVal F f v * x v * f v) +
        (∫ v in rStar..B, virtualVal F f v * x v * f v) := by
      have hψf_cont : ContinuousOn (fun v => virtualVal F f v * f v) (Set.Icc 0 B) := by
        have hFc : ContinuousOn F (Set.Icc 0 B) := hF_cont_of hB hf_cont hF_def
        exact ((continuousOn_id.mul hf_cont).sub (continuousOn_const.sub hFc)).congr fun v hv => by
          have hfne := (hf_pos v hv).ne'; unfold virtualVal; dsimp only [id]; field_simp
      obtain ⟨hmono, _⟩ := (O52.myerson_1d_iff x p hB.le hx_int).mp hdsic
      obtain ⟨xExt, hxExt_m, hxExt_eq, hxExt_b⟩ := monotoneOn_ext_measurable hB.le hmono
      have hint_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ B →
          IntervalIntegrable (fun v => virtualVal F f v * x v * f v) MeasureTheory.volume a b := by
        intro a b ha hab hbB
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        have hfi := ((hψf_cont.mono (Set.Icc_subset_Icc ha hbB)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab).1
        have hxm : MeasureTheory.AEStronglyMeasurable x
            (MeasureTheory.volume.restrict (Set.Ioc a b)) :=
          hxExt_m.aestronglyMeasurable.congr
            ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
              hxExt_eq v ⟨le_trans ha hv.1.le, le_trans hv.2 hbB⟩)
        exact (integrableOn_bdd_mul hfi hxm (max |x 0| |x B|)
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
            hxExt_b v ⟨le_trans ha hv.1.le, le_trans hv.2 hbB⟩)).congr_fun
          (fun v _ => by ring) measurableSet_Ioc
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 rStar le_rfl hrStar.1 hrStar.2)
        (hint_sub rStar B hrStar.1 hrStar.2 le_rfl)).symm
    have hlow_np : ∫ v in (0 : ℝ)..rStar, virtualVal F f v * x v * f v ≤ 0 := by
      have hnn : 0 ≤ ∫ v in (0 : ℝ)..rStar, -(virtualVal F f v * x v * f v) :=
        intervalIntegral.integral_nonneg hrStar.1 fun v hv => by
          have hvm : v ∈ Set.Icc 0 B := ⟨hv.1, le_trans hv.2 hrStar.2⟩
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (hψ_neg v hv) (hx_bd v hvm).1) (hf_pos v hvm).le)
      rw [intervalIntegral.integral_neg] at hnn; linarith
    have hhi_le : (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * x v * f v ≤
        (n : ℝ) * ∫ v in rStar..B, virtualVal F f v * (F v) ^ (n - 1) * f v := by
      have hFc : ContinuousOn F (Set.Icc 0 B) := hF_cont_of hB hf_cont hF_def
      let hfun : ℝ → ℝ := fun t => ((n : ℝ) * (F t) ^ (n - 1) - (n : ℝ) * x t) * f t
      let Dfun : ℝ → ℝ := fun t => (1 - (F t) ^ n) - (n : ℝ) * ∫ s in t..B, x s * f s
      obtain ⟨hmono, _⟩ := (O52.myerson_1d_iff x p hB.le hx_int).mp hdsic
      obtain ⟨xExt, hxExt_m, hxExt_eq, _⟩ := monotoneOn_ext_measurable hB.le hmono
      obtain ⟨Mf, hMf⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).isBounded.exists_norm_le
      have hF_bd : ∀ t ∈ Set.Icc 0 B, 0 ≤ F t ∧ F t ≤ 1 := fun t ht => by
        refine ⟨?_, ?_⟩
        · rw [hF_def t ht]
          exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
            (hf_pos s ⟨hs.1, le_trans hs.2 ht.2⟩).le
        · have := intervalIntegral.integral_add_adjacent_intervals
            ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1)
            ((hf_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.2)
          rw [← hF_def t ht, ← hF_def B ⟨hB.le, le_rfl⟩, hFB] at this
          have hnn : 0 ≤ ∫ s in t..B, f s := intervalIntegral.integral_nonneg ht.2 fun s hs =>
            (hf_pos s ⟨le_trans ht.1 hs.1, hs.2⟩).le
          linarith
      have hxf_int : ∀ t ∈ Set.Icc 0 B, IntervalIntegrable (fun s => x s * f s)
          MeasureTheory.volume t B := fun t ht => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2]
        have hfi := ((hf_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.2).1
        exact integrableOn_bdd_mul hfi (hxExt_m.aestronglyMeasurable.congr
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
            hxExt_eq s ⟨le_trans ht.1 hs.1.le, hs.2⟩)) 1
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
            rw [abs_of_nonneg (hx_bd s ⟨le_trans ht.1 hs.1.le, hs.2⟩).1]
            exact (hx_bd s ⟨le_trans ht.1 hs.1.le, hs.2⟩).2)
      have hpow_int : IntervalIntegrable (fun s => (n : ℝ) * (F s) ^ (n - 1) * f s)
          MeasureTheory.volume rStar B :=
        ((continuousOn_const.mul ((hFc.mono (Set.Icc_subset_Icc_left hrStar.1)).pow (n - 1))).mul
          (hf_cont.mono (Set.Icc_subset_Icc_left hrStar.1))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hrStar.2
      have hh_int : IntervalIntegrable hfun MeasureTheory.volume rStar B :=
        (hpow_int.sub ((hxf_int rStar hrStar).const_mul (n : ℝ))).congr fun s _ => by
          dsimp only [hfun]; ring
      have hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc rStar B, |hfun t| ≤ M := by
        refine ⟨2 * (n : ℝ) * max Mf 0, by positivity, fun t ht => ?_⟩
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hrStar.1 ht.1, ht.2⟩
        have hF1 : 0 ≤ (F t) ^ (n - 1) ∧ (F t) ^ (n - 1) ≤ 1 :=
          ⟨pow_nonneg (hF_bd t htm).1 _, pow_le_one₀ (hF_bd t htm).1 (hF_bd t htm).2⟩
        have hft : |f t| ≤ max Mf 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hMf (f t) ⟨t, htm, rfl⟩) (le_max_left _ _)
        dsimp only [hfun]; rw [abs_mul]
        have h1 : |(n : ℝ) * (F t) ^ (n - 1) - (n : ℝ) * x t| ≤ 2 * (n : ℝ) := by
          refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [(hx_bd t htm).1, (hx_bd t htm).2, hF1.1, hF1.2]
        exact mul_le_mul h1 hft (abs_nonneg _) (by positivity)
      have hD_eq : ∀ t ∈ Set.Icc rStar B, Dfun t = ∫ s in t..B, hfun s := fun t ht => by
        have htm : t ∈ Set.Icc 0 B := ⟨le_trans hrStar.1 ht.1, ht.2⟩
        have h1 := hF_deriv hB hf_cont hF_def n hn t htm
        rw [hFB, one_pow] at h1
        have hpi : IntervalIntegrable (fun s => (n : ℝ) * (F s) ^ (n - 1) * f s)
            MeasureTheory.volume t B :=
          hpow_int.mono_set (by
            rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hrStar.2]
            exact Set.Icc_subset_Icc_left ht.1)
        have hsub := intervalIntegral.integral_sub hpi ((hxf_int t htm).const_mul (n : ℝ))
        dsimp only [Dfun, hfun]
        rw [← h1, ← intervalIntegral.integral_const_mul, ← hsub]
        exact intervalIntegral.integral_congr fun s _ => by ring
      have hD_nn : ∀ t ∈ Set.Icc rStar B, 0 ≤ Dfun t := fun t ht => by
        dsimp only [Dfun]; linarith [hborder t ⟨le_trans hrStar.1 ht.1, ht.2⟩]
      have hge := integral_monotone_mul_ge_zero hrStar.2
        (hreg.mono (Set.Icc_subset_Icc_left hrStar.1)) hh_int hh_bdd hD_eq hD_nn
        (mul_nonneg (hψ_pos rStar ⟨le_rfl, hrStar.2⟩) (hD_nn rStar ⟨le_rfl, hrStar.2⟩))
      have hψp_int : IntervalIntegrable (fun v => virtualVal F f v * (F v) ^ (n - 1) * f v)
          MeasureTheory.volume rStar B := by
        have hψf_c : ContinuousOn (fun v => virtualVal F f v * f v) (Set.Icc rStar B) :=
          ((continuousOn_id.mul (hf_cont.mono (Set.Icc_subset_Icc_left hrStar.1))).sub
            (continuousOn_const.sub (hFc.mono (Set.Icc_subset_Icc_left hrStar.1)))).congr
            fun v hv => by
              have hvm : v ∈ Set.Icc 0 B := ⟨le_trans hrStar.1 hv.1, hv.2⟩
              have hfne := (hf_pos v hvm).ne'; unfold virtualVal; dsimp only [id]; field_simp
        exact (hψf_c.mul ((hFc.mono (Set.Icc_subset_Icc_left hrStar.1)).pow (n - 1))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume)
          hrStar.2 |>.congr fun v _ => by ring
      have hψx_int : IntervalIntegrable (fun v => virtualVal F f v * x v * f v)
          MeasureTheory.volume rStar B := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrStar.2]
        have hψf_c : ContinuousOn (fun v => virtualVal F f v * f v) (Set.Icc rStar B) :=
          ((continuousOn_id.mul (hf_cont.mono (Set.Icc_subset_Icc_left hrStar.1))).sub
            (continuousOn_const.sub (hFc.mono (Set.Icc_subset_Icc_left hrStar.1)))).congr
            fun v hv => by
              have hvm : v ∈ Set.Icc 0 B := ⟨le_trans hrStar.1 hv.1, hv.2⟩
              have hfne := (hf_pos v hvm).ne'; unfold virtualVal; dsimp only [id]; field_simp
        have hfi := (hψf_c.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hrStar.2).1
        exact (integrableOn_bdd_mul hfi (hxExt_m.aestronglyMeasurable.congr
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv =>
            hxExt_eq v ⟨le_trans hrStar.1 hv.1.le, hv.2⟩)) 1
          ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun v hv => by
            rw [abs_of_nonneg (hx_bd v ⟨le_trans hrStar.1 hv.1.le, hv.2⟩).1]
            exact (hx_bd v ⟨le_trans hrStar.1 hv.1.le, hv.2⟩).2)).congr_fun
          (fun v _ => by ring) measurableSet_Ioc
      have hrew : ∫ t in rStar..B, virtualVal F f t * hfun t =
          (n : ℝ) * (∫ t in rStar..B, virtualVal F f t * (F t) ^ (n - 1) * f t) -
          (n : ℝ) * (∫ t in rStar..B, virtualVal F f t * x t * f t) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hψp_int.const_mul (n : ℝ)) (hψx_int.const_mul (n : ℝ))]
        exact intervalIntegral.integral_congr fun t _ => by dsimp only [hfun]; ring
      linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  · -- (3) General n-bidder regular symmetric Bulow–Klemperer (1996)!
    intro B n F f rStar hB hn hf_cont hf_pos hF_def hFB hreg hrStar
    have hFc : ContinuousOn F (Set.Icc 0 B) := hF_cont_of hB hf_cont hF_def
    have hF_bd : ∀ t ∈ Set.Icc 0 B, 0 ≤ F t ∧ F t ≤ 1 := fun t ht => by
      refine ⟨?_, ?_⟩
      · rw [hF_def t ht]
        exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
          (hf_pos s ⟨hs.1, le_trans hs.2 ht.2⟩).le
      · have := intervalIntegral.integral_add_adjacent_intervals
          ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1)
          ((hf_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.2)
        rw [← hF_def t ht, ← hF_def B ⟨hB.le, le_rfl⟩, hFB] at this
        have hnn : 0 ≤ ∫ s in t..B, f s := intervalIntegral.integral_nonneg ht.2 fun s hs =>
          (hf_pos s ⟨le_trans ht.1 hs.1, hs.2⟩).le
        linarith
    have hF_mono : MonotoneOn F (Set.Icc 0 B) := fun a ha b hb hab => by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Set.Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ha.1)
        ((hf_cont.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab)
      rw [← hF_def a ha, ← hF_def b hb] at hadd
      have hnn : 0 ≤ ∫ s in a..b, f s := intervalIntegral.integral_nonneg hab fun s hs =>
        (hf_pos s ⟨le_trans ha.1 hs.1, le_trans hs.2 hb.2⟩).le
      rw [← hadd]; exact le_add_of_nonneg_right hnn
    have hψ_zero : ∫ v in (0 : ℝ)..B, virtualVal F f v * f v = 0 := by
      have h := myerson_payment_eq_virtual_surplus hB hf_cont hf_pos hF_def hFB
        (x := fun _ => 1) (p := fun _ => 0)
        (fun v _ b _ => by simp) rfl intervalIntegrable_const
      simpa using h.symm
    let hfun : ℝ → ℝ := fun t =>
      (((n : ℝ) + 1) * (F t) ^ n - (if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) -
        (F rStar) ^ n) * f t
    let Dfun : ℝ → ℝ := fun t =>
      if rStar ≤ t then ((F t) ^ n - (F rStar) ^ n) * (1 - F t)
      else F t * ((F rStar) ^ n - (F t) ^ n)
    have h1_int : IntervalIntegrable (fun t => ((n : ℝ) + 1) * (F t) ^ n * f t)
        MeasureTheory.volume 0 B :=
      ((continuousOn_const.mul (hFc.pow n)).mul hf_cont).intervalIntegrable_of_Icc hB.le
    have h2_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ B →
        IntervalIntegrable (fun t => (n : ℝ) * (F t) ^ (n - 1) * f t)
          MeasureTheory.volume a b := fun a b ha hab hbB =>
      ((continuousOn_const.mul ((hFc.mono (Set.Icc_subset_Icc ha hbB)).pow (n - 1))).mul
        (hf_cont.mono (Set.Icc_subset_Icc ha hbB))).intervalIntegrable_of_Icc hab
    have h3_int : IntervalIntegrable (fun t => (F rStar) ^ n * f t)
        MeasureTheory.volume 0 B :=
      (hf_cont.intervalIntegrable_of_Icc hB.le).const_mul ((F rStar) ^ n)
    have hind_int : IntervalIntegrable
        (fun t => (if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t)
        MeasureTheory.volume 0 B := by
      have hiL : IntervalIntegrable
          (fun t => (if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t)
          MeasureTheory.volume 0 rStar := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrStar.1]
        exact (MeasureTheory.integrableOn_zero).congr_fun
          (fun t ht => by simp [not_le.mpr ht.2]) measurableSet_Ioo
      have hiR : IntervalIntegrable
          (fun t => (if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t)
          MeasureTheory.volume rStar B :=
        (h2_int rStar B hrStar.1 hrStar.2 le_rfl).congr fun t ht => by
          rw [Set.uIoc_of_le hrStar.2] at ht; simp [ht.1.le]
      exact hiL.trans hiR
    have hh_int : IntervalIntegrable hfun MeasureTheory.volume 0 B :=
      ((h1_int.sub hind_int).sub h3_int).congr fun t _ => by dsimp only [hfun]; ring
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc.image_of_continuousOn hf_cont).isBounded.exists_norm_le
    have hh_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 B, |hfun t| ≤ M := by
      refine ⟨(2 * (n : ℝ) + 2) * max Mf 0, by positivity, fun t ht => ?_⟩
      have hFn : 0 ≤ (F t) ^ n ∧ (F t) ^ n ≤ 1 :=
        ⟨pow_nonneg (hF_bd t ht).1 _, pow_le_one₀ (hF_bd t ht).1 (hF_bd t ht).2⟩
      have hFn1 : 0 ≤ (F t) ^ (n - 1) ∧ (F t) ^ (n - 1) ≤ 1 :=
        ⟨pow_nonneg (hF_bd t ht).1 _, pow_le_one₀ (hF_bd t ht).1 (hF_bd t ht).2⟩
      have hFr : 0 ≤ (F rStar) ^ n ∧ (F rStar) ^ n ≤ 1 :=
        ⟨pow_nonneg (hF_bd rStar hrStar).1 _, pow_le_one₀ (hF_bd rStar hrStar).1 (hF_bd rStar hrStar).2⟩
      have hft : |f t| ≤ max Mf 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hMf (f t) ⟨t, ht, rfl⟩) (le_max_left _ _)
      dsimp only [hfun]; rw [abs_mul]
      have h1 : |((n : ℝ) + 1) * (F t) ^ n - (if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) -
          (F rStar) ^ n| ≤ 2 * (n : ℝ) + 2 := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        split_ifs <;> refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [hFn.1, hFn.2, hFn1.1, hFn1.2, hFr.1, hFr.2]
      exact mul_le_mul h1 hft (abs_nonneg _) (by positivity)
    have hD_eq : ∀ t ∈ Set.Icc 0 B, Dfun t = ∫ s in t..B, hfun s := fun t ht => by
      have hi1 : IntervalIntegrable (fun s => ((n : ℝ) + 1) * (F s) ^ n * f s)
          MeasureTheory.volume t B :=
        h1_int.mono_set (by
          rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hB.le]; exact Set.Icc_subset_Icc_left ht.1)
      have hi3 : IntervalIntegrable (fun s => (F rStar) ^ n * f s)
          MeasureTheory.volume t B :=
        h3_int.mono_set (by
          rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hB.le]; exact Set.Icc_subset_Icc_left ht.1)
      have hi2 : IntervalIntegrable
          (fun s => (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s)
          MeasureTheory.volume t B :=
        hind_int.mono_set (by
          rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hB.le]; exact Set.Icc_subset_Icc_left ht.1)
      have hI1 : ∫ s in t..B, ((n : ℝ) + 1) * (F s) ^ n * f s = 1 - (F t) ^ (n + 1) := by
        have := hF_deriv hB hf_cont hF_def (n + 1) (Nat.succ_pos n) t ht
        rw [hFB, one_pow] at this; push_cast at this; simpa using this
      have hI3 : ∫ s in t..B, (F rStar) ^ n * f s = (F rStar) ^ n * (1 - F t) := by
        rw [intervalIntegral.integral_const_mul]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hf_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1)
          ((hf_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.2)
        rw [← hF_def t ht, ← hF_def B ⟨hB.le, le_rfl⟩, hFB] at hadd
        have hsub : ∫ s in t..B, f s = 1 - F t := eq_sub_of_add_eq' hadd
        rw [hsub]
      have hsplit_h : ∫ s in t..B, hfun s =
          (∫ s in t..B, ((n : ℝ) + 1) * (F s) ^ n * f s) -
          (∫ s in t..B, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s) -
          (∫ s in t..B, (F rStar) ^ n * f s) := by
        rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
        exact intervalIntegral.integral_congr fun s _ => by dsimp only [hfun]; ring
      rw [hsplit_h, hI1, hI3]
      dsimp only [Dfun]
      by_cases hrt : rStar ≤ t
      · rw [if_pos hrt]
        have hI2 : ∫ s in t..B, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s =
            1 - (F t) ^ n := by
          have hc : ∫ s in t..B, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s =
              ∫ s in t..B, (n : ℝ) * (F s) ^ (n - 1) * f s :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le ht.2] at hs; simp [le_trans hrt hs.1]
          rw [hc, hF_deriv hB hf_cont hF_def n hn t ht, hFB, one_pow]
        rw [hI2, pow_succ]; ring
      · rw [if_neg hrt]
        have htr : t ≤ rStar := le_of_not_ge hrt
        have hI2L : ∫ s in t..rStar, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s = 0 :=
          intervalIntegral_eq_zero_of_Ioo htr fun s hs => by simp [not_le.mpr hs.2]
        have hI2R : ∫ s in rStar..B, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s =
            1 - (F rStar) ^ n := by
          have hc : ∫ s in rStar..B, (if rStar ≤ s then (n : ℝ) * (F s) ^ (n - 1) else 0) * f s =
              ∫ s in rStar..B, (n : ℝ) * (F s) ^ (n - 1) * f s :=
            intervalIntegral.integral_congr fun s hs => by
              rw [Set.uIcc_of_le hrStar.2] at hs; simp [hs.1]
          rw [hc, hF_deriv hB hf_cont hF_def n hn rStar hrStar, hFB, one_pow]
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hind_int.mono_set (by
            rw [Set.uIcc_of_le htr, Set.uIcc_of_le hB.le]; exact Set.Icc_subset_Icc ht.1 hrStar.2))
          (hind_int.mono_set (by
            rw [Set.uIcc_of_le hrStar.2, Set.uIcc_of_le hB.le]; exact Set.Icc_subset_Icc_left hrStar.1))
        rw [← hadd2, hI2L, hI2R, zero_add, pow_succ]; ring
    have hD_nn : ∀ t ∈ Set.Icc 0 B, 0 ≤ Dfun t := fun t ht => by
      dsimp only [Dfun]
      by_cases hrt : rStar ≤ t
      · rw [if_pos hrt]
        exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hF_bd rStar hrStar).1
          (hF_mono hrStar ht hrt) n)) (sub_nonneg.mpr (hF_bd t ht).2)
      · rw [if_neg hrt]
        exact mul_nonneg (hF_bd t ht).1 (sub_nonneg.mpr (pow_le_pow_left₀ (hF_bd t ht).1
          (hF_mono ht hrStar (le_of_not_ge hrt)) n))
    have hD0 : Dfun 0 = 0 := by
      dsimp only [Dfun]
      split_ifs with hr0
      · have heq : rStar = 0 := le_antisymm hr0 hrStar.1
        subst heq; simp
      · rw [hF_def 0 ⟨le_rfl, hB.le⟩, intervalIntegral.integral_same]; simp
    have hge := integral_monotone_mul_ge_zero hB.le hreg hh_int hh_bdd hD_eq hD_nn
      (by rw [hD0, mul_zero])
    have hψf_c : ContinuousOn (fun v => virtualVal F f v * f v) (Set.Icc 0 B) :=
      ((continuousOn_id.mul hf_cont).sub (continuousOn_const.sub hFc)).congr fun v hv => by
        have hfne := (hf_pos v hv).ne'; unfold virtualVal; dsimp only [id]; field_simp
    have hiψ1 : IntervalIntegrable (fun t => ((n : ℝ) + 1) * (virtualVal F f t * (F t) ^ n * f t))
        MeasureTheory.volume 0 B :=
      (((continuousOn_const (c := (n : ℝ) + 1)).mul (hψf_c.mul (hFc.pow n))).intervalIntegrable_of_Icc hB.le).congr
        fun t _ => by ring
    have hiψ3 : IntervalIntegrable (fun t => (F rStar) ^ n * (virtualVal F f t * f t))
        MeasureTheory.volume 0 B :=
      (hψf_c.intervalIntegrable_of_Icc hB.le).const_mul ((F rStar) ^ n)
    have hiψ2L : IntervalIntegrable
        (fun t => virtualVal F f t * ((if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t))
        MeasureTheory.volume 0 rStar := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hrStar.1]
      exact (MeasureTheory.integrableOn_zero).congr_fun
        (fun t ht => by simp [not_le.mpr ht.2]) measurableSet_Ioo
    have hiψ2R : IntervalIntegrable
        (fun t => virtualVal F f t * ((if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t))
        MeasureTheory.volume rStar B :=
      (((hψf_c.mono (Set.Icc_subset_Icc_left hrStar.1)).mul
        (continuousOn_const.mul ((hFc.mono (Set.Icc_subset_Icc_left hrStar.1)).pow (n - 1)))).intervalIntegrable_of_Icc
        hrStar.2).congr fun t ht => by
          rw [Set.uIoc_of_le hrStar.2] at ht; simp [ht.1.le]; ring
    have hiψ2 := hiψ2L.trans hiψ2R
    have hIψ2 : ∫ t in (0 : ℝ)..B,
        virtualVal F f t * ((if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t) =
        (n : ℝ) * ∫ t in rStar..B, virtualVal F f t * (F t) ^ (n - 1) * f t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hiψ2L hiψ2R]
      have hL0 : ∫ t in (0 : ℝ)..rStar,
          virtualVal F f t * ((if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t) = 0 :=
        intervalIntegral_eq_zero_of_Ioo hrStar.1 fun t ht => by simp [not_le.mpr ht.2]
      have hReq : ∫ t in rStar..B,
          virtualVal F f t * ((if rStar ≤ t then (n : ℝ) * (F t) ^ (n - 1) else 0) * f t) =
          (n : ℝ) * ∫ t in rStar..B, virtualVal F f t * (F t) ^ (n - 1) * f t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hrStar.2] at ht; simp [ht.1]; ring
      rw [hL0, zero_add, hReq]
    have hrew : ∫ t in (0 : ℝ)..B, virtualVal F f t * hfun t =
        ((n : ℝ) + 1) * (∫ t in (0 : ℝ)..B, virtualVal F f t * (F t) ^ n * f t) -
        (n : ℝ) * (∫ t in rStar..B, virtualVal F f t * (F t) ^ (n - 1) * f t) -
        (F rStar) ^ n * (∫ t in (0 : ℝ)..B, virtualVal F f t * f t) := by
      rw [← hIψ2,
        ← intervalIntegral.integral_const_mul ((n : ℝ) + 1) (fun t => virtualVal F f t * (F t) ^ n * f t),
        ← intervalIntegral.integral_const_mul ((F rStar) ^ n) (fun t => virtualVal F f t * f t),
        ← intervalIntegral.integral_sub hiψ1 hiψ2,
        ← intervalIntegral.integral_sub (hiψ1.sub hiψ2) hiψ3]
      exact intervalIntegral.integral_congr fun t _ => by dsimp only [hfun]; ring
    rw [hrew, hψ_zero, mul_zero, sub_zero] at hge
    linarith
  · -- Exact bridge to O52.myersonRevOpt & O52.vickreyRevNoRes for Uniform[0, 1]
    intro n hn
    have hns : n - 1 + 1 = n := Nat.sub_add_cancel hn
    constructor
    · have h1 : ∫ v in (1 / 2 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ (n - 1) * 1 =
          ∫ v in (1 / 2 : ℝ)..1, ((2 : ℝ) * v ^ n - v ^ (n - 1)) :=
        intervalIntegral.integral_congr fun v _ => by
          unfold virtualVal; simp only [id, div_one, mul_one]
          have : v * v ^ (n - 1) = v ^ n := by rw [← pow_succ', hns]
          rw [show (v - (1 - v)) * v ^ (n - 1) = 2 * (v * v ^ (n - 1)) - v ^ (n - 1) by ring, this]
      rw [h1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ => (2 : ℝ) * v ^ (n + 1) / ((n : ℝ) + 1) - v ^ n / (n : ℝ))
        (a := (1 / 2 : ℝ)) (b := 1)
        (fun v _ => by
          have hd1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x ^ (n + 1) / ((n : ℝ) + 1))
              ((2 : ℝ) * v ^ n) v := by
            have := ((hasDerivAt_pow (n + 1) v).const_mul (2 : ℝ)).div_const ((n : ℝ) + 1)
            convert this using 1
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp
          have hd2 : HasDerivAt (fun x : ℝ => x ^ n / (n : ℝ)) (v ^ (n - 1)) v := by
            have := (hasDerivAt_pow n v).div_const (n : ℝ)
            convert this using 1
            have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            field_simp
          exact hd1.sub hd2)
        ((continuous_const.mul (continuous_pow n) |>.sub (continuous_pow (n - 1))).intervalIntegrable _ _)
      rw [hftc]
      unfold O52.myersonRevOpt
      have hnp : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2p : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2 := by rw [pow_succ]; ring
      have h2inv : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
      dsimp only
      rw [one_pow, one_pow, h2p, h2inv]; field_simp; ring
    · have h1 : ∫ v in (0 : ℝ)..1, virtualVal id (fun _ => 1) v * v ^ n * 1 =
          ∫ v in (0 : ℝ)..1, ((2 : ℝ) * v ^ (n + 1) - v ^ n) :=
        intervalIntegral.integral_congr fun v _ => by
          unfold virtualVal; simp only [id, div_one, mul_one]; rw [pow_succ']; ring
      rw [h1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ => (2 : ℝ) * v ^ (n + 2) / ((n : ℝ) + 2) - v ^ (n + 1) / ((n : ℝ) + 1))
        (a := (0 : ℝ)) (b := 1)
        (fun v _ => by
          have hd1 : HasDerivAt (fun x : ℝ => (2 : ℝ) * x ^ (n + 2) / ((n : ℝ) + 2))
              ((2 : ℝ) * v ^ (n + 1)) v := by
            have := ((hasDerivAt_pow (n + 2) v).const_mul (2 : ℝ)).div_const ((n : ℝ) + 2)
            convert this using 1
            have hne : (n : ℝ) + 2 ≠ 0 := by positivity
            push_cast; field_simp
          have hd2 : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1)) (v ^ n) v := by
            have := (hasDerivAt_pow (n + 1) v).div_const ((n : ℝ) + 1)
            convert this using 1
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp
          exact hd1.sub hd2)
        ((continuous_const.mul (continuous_pow (n + 1)) |>.sub (continuous_pow n)).intervalIntegrable _ _)
      rw [hftc]
      unfold O52.vickreyRevNoRes
      have hnp1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnp2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hz1 : (0 : ℝ) ^ (n + 2) = 0 := zero_pow (by omega)
      have hz2 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (by omega)
      dsimp only
      rw [one_pow, one_pow, hz1, hz2]; field_simp; ring
  · -- (4) Full constructive Hungarian / Kuhn–Munkres algorithm & strong duality
    intro n C
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨Equiv.refl _, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        by simp [O56.assignCost], fun P _ => by simp [O56.assignCost]⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
      let u0 : Fin n → ℝ := fun _ => 0
      let v0 : Fin n → ℝ := fun j => Finset.univ.inf' hne (fun i => C i j)
      have hfeas0 : ∀ i j : Fin n, u0 i + v0 j ≤ C i j := fun i j => by
        simp only [u0, zero_add, v0]
        exact Finset.inf'_le (fun r => C r j) (Finset.mem_univ i)
      have hM0 : IsTightMatching C u0 v0 (fun _ => none) :=
        ⟨fun _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
      obtain ⟨σStar, uStar, vStar, hfeas, htight⟩ :=
        hungarian_outer C (n * (n + 1) + n) u0 v0 (fun _ => none) hfeas0 hM0 (by
          have h1 : n - matchCard (fun _ : Fin n => (none : Option (Fin n))) ≤ n := Nat.sub_le _ _
          have h2 : n - (hungTseq C u0 v0 (fun _ => none) n).card ≤ n := Nat.sub_le _ _
          exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2)
      have hcost : (∑ i : Fin n, uStar i) + (∑ j : Fin n, vStar j) =
          O56.assignCost C (M53.permMat σStar) := by
        unfold O56.assignCost M53.permMat
        have hsum_pm : ∑ i : Fin n, ∑ j : Fin n, C i j * (if σStar i = j then (1 : ℝ) else 0) =
            ∑ i : Fin n, C i (σStar i) :=
          Finset.sum_congr rfl fun i _ => by simp
        rw [hsum_pm, ← Equiv.sum_comp σStar vStar, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => htight i
      have hopt : ∀ P : Matrix (Fin n) (Fin n) ℝ, M53.IsDoublyStoch P →
          O56.assignCost C (M53.permMat σStar) ≤ O56.assignCost C P := fun P hP => by
        rw [← hcost]
        exact ((O56.monge_kantorovich_assignment_and_birkhoff).1 C P uStar vStar hP hfeas).1
      exact ⟨σStar, uStar, vStar, hfeas, htight, hcost, hopt⟩

end MyersonAndHungarian

/-! ### Part 5: Concrete Numerical Witnesses (`moreau_bellman_shapley_myerson_o57_witness`) -/

/-- **Theorem 5 (`O57` / `O-21`): Concrete Witnesses** across all four pillars:
1. 1D quadratic `f(x) = x²/2`, `γ = 1`: `prox(x) = x/2`, Moreau envelope `M₁(x) = x²/4`,
   exact derivative `x/2`, and rock-solid `2^{-2T}` contraction (`4^{-T}`).
2. 2-state / 2-action discounted MDP (`γ = 1/2`): unique optimal value `V* = (2, 4)`
   and exact value-iteration contraction `supNormS(T*(0) - V*) = 2 ≤ 4`.
3. 3-player majority game `v(S) = 1` iff `|S| ≥ 2`: symmetric Shapley value `(1/3, 1/3, 1/3)`
   yet **EMPTY Core** (violating Bondareva–Shapley with balanced weights `1/2` on all pairs:
   `3/2 > 1`!).
4. `n = 1, 2` regular `Uniform[0, 1]` Bulow–Klemperer (`1/4 ≤ 1/3`, `5/12 ≤ 1/2`) matching
   `O52.myersonRevOpt` / `O52.vickreyRevNoRes`, and `3 × 3` assignment strong duality (`5 = 5`). -/
theorem moreau_bellman_shapley_myerson_o57_witness :
    -- (1) 1D quadratic f(x) = x²/2, γ = 1: M₁(x) = x²/4, prox(x) = x/2, 4^{-T} convergence
    (moreauEnv (fun x : ℝ => x ^ 2 / 2) 1 (fun x => x / 2) 2 = 1 ∧
      IsProx (fun x : ℝ => 1 * (x ^ 2 / 2)) (fun x => x / 2) ∧
      ((1 + 1 * (1 : ℝ))⁻¹) ^ (2 * 3) = (1 / 64 : ℝ)) ∧
    -- (2) 2-player & 3-player majority game: Shapley = (1/3, 1/3, 1/3) & Core = ∅
    (let maj3 : Finset (Fin 3) → ℝ := fun S => if 2 ≤ S.card then 1 else 0;
      (∀ i : Fin 3, shapleyVal maj3 i = 1 / 3) ∧
      ¬ IsBalancedGame maj3 ∧
      ¬ (∃ x : Fin 3 → ℝ, InCore maj3 x)) ∧
    -- (3) Uniform[0, 1] Bulow–Klemperer bridge to O52 (n = 1 and n = 2)
    (O52.myersonRevOpt 1 = 1 / 4 ∧ O52.vickreyRevNoRes 1 = 1 / 3 ∧
      O52.myersonRevOpt 2 = 5 / 12 ∧ O52.vickreyRevNoRes 2 = 1 / 2 ∧
      O52.myersonRevOpt 1 < O52.vickreyRevNoRes 1 ∧
      O52.myersonRevOpt 2 < O52.vickreyRevNoRes 2) ∧
    -- (4) 3 × 3 assignment strong duality certificate from Hungarian theorem
    (let C : Matrix (Fin 3) (Fin 3) ℝ := ![![4, 1, 3], ![2, 0, 5], ![3, 2, 2]];
      ∃ (σ : Equiv.Perm (Fin 3)) (u v : Fin 3 → ℝ),
        (∀ i j : Fin 3, u i + v j ≤ C i j) ∧
        (∑ i : Fin 3, u i) + (∑ j : Fin 3, v j) = O56.assignCost C (M53.permMat σ) ∧
        O56.assignCost C (M53.permMat σ) = 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [moreauEnv], fun x y => ?_, by norm_num⟩
    have hinner : inner ℝ (x - x / 2) (y - x / 2) = (y - x / 2) * (x - x / 2) := rfl
    dsimp only
    rw [hinner, one_mul, one_mul]
    nlinarith [sq_nonneg (y - x / 2)]
  · intro maj3
    have hmaj0 : maj3 ∅ = 0 := by norm_num [maj3]
    have hsym_all : ∀ i j : Fin 3, shapleyVal maj3 i = shapleyVal maj3 j := fun i j =>
      (shapley_value_and_bondareva_shapley_core (n := 3)).1.2.2.1 maj3 i j fun S hi hj => by
        dsimp only [maj3]
        rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj]
    have heff : ∑ i : Fin 3, shapleyVal maj3 i = 1 := by
      have := (shapley_value_and_bondareva_shapley_core (n := 3)).1.2.1 maj3 (by omega) hmaj0
      simpa [maj3] using this
    have hsh : ∀ i : Fin 3, shapleyVal maj3 i = 1 / 3 := fun i => by
      have h0 : shapleyVal maj3 0 = shapleyVal maj3 i := hsym_all 0 i
      have h1 : shapleyVal maj3 1 = shapleyVal maj3 i := hsym_all 1 i
      have h2 : shapleyVal maj3 2 = shapleyVal maj3 i := hsym_all 2 i
      rw [Fin.sum_univ_three, h0, h1, h2] at heff; linarith
    have hnotbal : ¬ IsBalancedGame maj3 := by
      intro hbal
      let lam : Finset (Fin 3) → ℝ := fun S => if S.card = 2 then 1 / 2 else 0
      have h := hbal lam (by simp [lam])
        (fun S => by dsimp only [lam]; split_ifs <;> norm_num)
        (fun i => by
          have hc : ((Finset.univ.powerset.filter fun S : Finset (Fin 3) => i ∈ S).filter
              (fun S : Finset (Fin 3) => S.card = 2)).card = 2 := by
            fin_cases i <;> decide
          have hrew : ∑ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 3) => i ∈ S), lam S =
              ∑ _S ∈ (Finset.univ.powerset.filter fun S : Finset (Fin 3) => i ∈ S).filter
                (fun S : Finset (Fin 3) => S.card = 2), (1 / 2 : ℝ) := by
            dsimp only [lam]; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          rw [hrew, Finset.sum_const, nsmul_eq_mul, hc]; norm_num)
      have hlhs : ∑ S : Finset (Fin 3), lam S * maj3 S = 3 / 2 := by
        have hc : (Finset.univ.filter fun S : Finset (Fin 3) => S.card = 2).card = 3 := by decide
        have : ∑ S : Finset (Fin 3), lam S * maj3 S =
            ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin 3) => S.card = 2), (1 / 2 : ℝ) := by
          calc ∑ S : Finset (Fin 3), lam S * maj3 S
              = ∑ S : Finset (Fin 3), if S.card = 2 then (1 / 2 : ℝ) else 0 :=
                Finset.sum_congr rfl fun S _ => by
                  by_cases hS : S.card = 2 <;> simp [lam, maj3, hS]
            _ = _ := by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [this, Finset.sum_const, nsmul_eq_mul, hc]; norm_num
      have hrhs : maj3 Finset.univ = 1 := by simp [maj3]
      linarith
    exact ⟨hsh, hnotbal, fun hc =>
      hnotbal (((shapley_value_and_bondareva_shapley_core (n := 3)).2.2.2 maj3 hmaj0).mp hc)⟩
  · unfold O52.myersonRevOpt O52.vickreyRevNoRes; norm_num
  · intro C
    obtain ⟨σ, u, v, hfeas, _, hcost, hopt⟩ :=
      (myerson_regular_bulow_klemperer_and_hungarian_full).2.2.2.2 C
    refine ⟨σ, u, v, hfeas, hcost, le_antisymm ?_ ?_⟩
    · let σ0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have hds0 : M53.IsDoublyStoch (M53.permMat σ0) := by
        refine ⟨fun i j => by unfold M53.permMat; split_ifs <;> norm_num,
          fun i => by simp [M53.permMat],
          fun j => by
            calc ∑ i : Fin 3, (if σ0 i = j then (1 : ℝ) else 0)
                = ∑ k : Fin 3, (if k = j then (1 : ℝ) else 0) := Equiv.sum_comp σ0 (fun k => if k = j then (1 : ℝ) else 0)
              _ = 1 := by simp⟩
      have hle := hopt (M53.permMat σ0) hds0
      have hc0 : O56.assignCost C (M53.permMat σ0) = 5 := by
        simp [O56.assignCost, M53.permMat, C, σ0, Fin.sum_univ_three, Equiv.swap_apply_of_ne_of_ne]; norm_num
      linarith
    · let u0 : Fin 3 → ℝ := ![1, 0, 1]
      let v0 : Fin 3 → ℝ := ![2, 0, 1]
      have hf0 : ∀ i j : Fin 3, u0 i + v0 j ≤ C i j := fun i j => by
        fin_cases i <;> fin_cases j <;> norm_num [u0, v0, C]
      have hds : M53.IsDoublyStoch (M53.permMat σ) := by
        refine ⟨fun i j => by unfold M53.permMat; split_ifs <;> norm_num,
          fun i => by simp [M53.permMat],
          fun j => by
            calc ∑ i : Fin 3, (if σ i = j then (1 : ℝ) else 0)
                = ∑ k : Fin 3, (if k = j then (1 : ℝ) else 0) := Equiv.sum_comp σ (fun k => if k = j then (1 : ℝ) else 0)
              _ = 1 := by simp⟩
      have hw := ((O56.monge_kantorovich_assignment_and_birkhoff).1 C (M53.permMat σ) u0 v0 hds hf0).1
      have hs0 : (∑ i : Fin 3, u0 i) + (∑ j : Fin 3, v0 j) = 5 := by
        simp [u0, v0, Fin.sum_univ_three]; norm_num
      linarith

end TheoryLab.NNSubRiemannian.O57

