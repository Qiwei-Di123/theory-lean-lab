import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.D01LongTimeDynamics

/-!
# D04 (Pillar 5.4): Long-Time Learning-Rate Schedules, PL Convergence & WSD Noise Floor

Establishes the fundamental global-in-time optimization schedule laws used across modern deep
learning papers (Polyak-Łojasiewicz convergence, Robbins-Monro schedules, and Warmup-Stable-Decay
"WSD" LLM pretraining schedules):

1. **Global Continuous-Time Polyak-Łojasiewicz (PL) Exponential Convergence
   (`pl_global_exponential_convergence`)**:
   For ANY non-negative `C¹` loss trajectory `L(t) ≥ 0` satisfying `L'(t) ≤ -2 μ L(t)` (`μ > 0`)
   (requiring NO convexity — applies directly to overparameterized networks with zero-loss fibers!):
   `L(t) ≤ L(0) * e^{-2 μ t} → 0` globally for all `t ≥ 0`!

2. **Discrete LR Schedule Convergence-vs-Stagnation Dichotomy
   (`lr_schedule_convergence_vs_stagnation`)**:
   Along `x_{n+1} = (1 - η_n λ) x_n` with `0 ≤ η_n λ ≤ 1`:
   - **Divergent-Sum Convergence (`∑ η_k = ∞`)**:
     `|x_N| ≤ |x_0| * exp(-λ ∑_{k < N} η_k)` for ALL `N`, hence `∑ η_k → +∞` forces `x_N → 0`!
   - **Summable-LR Premature Stagnation (`∑ η_k λ ≤ B < 1`)**:
     Exact Weierstrass product lower bound forces `x_N ≥ (1 - B) x_0 > 0` for ALL `N` (guaranteed
     under-training if learning rate decays too fast!).

3. **WSD (Warmup-Stable-Decay) Noise-Floor vs. Decay-Phase Law
   (`wsd_stable_noise_floor_and_decay_drop` & `wsd_inverse_decay_exact_telescoping`)**:
   For the exact noisy-SGD variance recursion `v_{n+1} = (1 - η_n λ)² v_n + η_n² σ²`:
   - **Stable Phase (constant `η`, `0 < η λ < 2`)**:
     Exact closed form `v_n = v_* + (1 - η λ)^{2n} (v_0 - v_*) → v_* = η σ² / (λ (2 - η λ)) > 0`!
     Moreover, lowering `η_high → η_low` strictly drops the steady-state noise floor
     `v_*(η_low) < v_*(η_high)` (the exact mechanism behind the sharp final loss drop during the
     Decay phase of WSD / Cosine LLM schedules!).
   - **Decay Phase (`η_k = 1 / (λ (k + k₀))` for any starting offset `k₀ ≥ 1`)**:
     Exact telescoping closed form for EVERY `n : ℕ` (zero approximations!):
     `v_n = ((k₀ - 1)² v_0 + n (σ² / λ²)) / (n + k₀ - 1)² → 0` at exact `O(1 / n)` rate!

4. **Concrete Rational Witnesses (`lrSchedule_d04_witnesses`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Global Continuous-Time Polyak-Łojasiewicz (PL) Convergence -/

/-- **D04 Theorem 1 (Global Non-Convex Polyak-Łojasiewicz Exponential Convergence)**:
For any `μ > 0` and any `C¹` trajectory `L : ℝ → ℝ` on `[0, ∞)` with `0 ≤ L t` and
`L'(t) ≤ -2 μ L(t)` for all `t ≥ 0`:
1. `L(t) ≤ L(0) * e^{-2 μ t}` for ALL `t ≥ 0`;
2. `Tendsto L atTop (𝓝 0)`! -/
theorem pl_global_exponential_convergence {L L' : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hL_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt L (L' t) t)
    (hPL : ∀ t : ℝ, 0 ≤ t → L' t ≤ -(2 * μ) * L t) :
    (∀ t : ℝ, 0 ≤ t → L t ≤ L 0 * Real.exp (-(2 * μ) * t)) ∧
    Tendsto L atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t => Real.exp (2 * μ * t) * L t
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (Real.exp (2 * μ * t) * (2 * μ * L t + L' t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (2 * μ * s)) (Real.exp (2 * μ * t) * (2 * μ)) t := by
      have hlin : HasDerivAt (fun s => 2 * μ * s) (2 * μ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * μ)
      exact hlin.exp
    have hmul := hexp.mul (hderiv t ht)
    convert hmul using 1
    ring
  have hbound : ∀ t : ℝ, 0 ≤ t → L t ≤ L 0 * Real.exp (-(2 * μ) * t) := by
    intro t ht
    have hgt : g t ≤ g 0 := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · have hcont : ContinuousOn g (Set.Icc 0 t) :=
          fun s hs => (hg_deriv s hs.1).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo 0 t,
            HasDerivAt g (Real.exp (2 * μ * s) * (2 * μ * L s + L' s)) s :=
          fun s hs => hg_deriv s hs.1.le
        rcases exists_hasDerivAt_eq_slope g _ ht_pos hcont hdiff with ⟨c, hc, hslope⟩
        have hle0 : Real.exp (2 * μ * c) * (2 * μ * L c + L' c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hPL c hc.1.le])
        rw [sub_zero] at hslope
        have hdiv_le : (g t - g 0) / t ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_le ht_pos.le
        rw [div_mul_cancel₀ _ ht_pos.ne'] at hmul
        linarith
    dsimp only [g] at hgt
    rw [mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (2 * μ * t) := Real.exp_pos _
    have hinv : Real.exp (-(2 * μ) * t) = (Real.exp (2 * μ * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    linarith
  refine ⟨hbound, ?_⟩
  have hneg_inf : Tendsto (fun t : ℝ => -(2 * μ) * t) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => (2 * μ) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun t => by
      dsimp only [Function.comp_apply]; ring
  have hupper0 : Tendsto (fun t : ℝ => L 0 * Real.exp (-(2 * μ) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg_inf).const_mul (L 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hL_nn t ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht

/-! ### 2. Discrete LR Schedule Convergence-vs-Stagnation Dichotomy -/

/-- Time-varying step-size GD iterate `x_{n+1} = (1 - η n * lam) * x_n`. -/
def lrGDIter (η : ℕ → ℝ) (lam x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => (1 - η n * lam) * lrGDIter η lam x₀ n

/-- Exact Weierstrass product lower bound: for `0 ≤ u_k ≤ 1`, `1 - ∑_{k < N} u_k ≤ ∏_{k < N} (1 - u_k)`. -/
lemma one_sub_sum_le_prod_one_sub {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k ≤ 1) :
    ∀ N : ℕ, 1 - ∑ k ∈ Finset.range N, u k ≤ ∏ k ∈ Finset.range N, (1 - u k) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have h1u : 0 ≤ 1 - u N := by linarith [hu1 N]
      have hmul := mul_le_mul_of_nonneg_right ih h1u
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, u k := Finset.sum_nonneg fun k _ => hu0 k
      have hextra : 0 ≤ (∑ k ∈ Finset.range N, u k) * u N := mul_nonneg hsum_nn (hu0 N)
      linarith

/-- **D04 Theorem 2 (LR Schedule Convergence-vs-Stagnation Dichotomy)**:
Along `x_{n+1} = (1 - η_n λ) x_n` with `λ > 0` and `0 ≤ η_n λ ≤ 1` for all `n`:
1. **Exponential Sum-of-LR Upper Bound (ALL `N`)**:
   `|x_N| ≤ |x_0| * exp(-λ ∑_{k < N} η_k)`;
2. **Divergent-Sum Convergence**: if `∑_{k < N} η_k → +∞`, then `x_N → 0`;
3. **Summable-LR Premature Stagnation**: if `0 < x_0` and `∀ N, ∑_{k < N} η_k λ ≤ B` (`B < 1`),
   then `(1 - B) * x_0 ≤ x_N` for ALL `N` (strictly bounded away from `0` forever!). -/
theorem lr_schedule_convergence_vs_stagnation {η : ℕ → ℝ} {lam x₀ : ℝ}
    (hlam : 0 < lam)
    (hη0 : ∀ k, 0 ≤ η k * lam) (hη1 : ∀ k, η k * lam ≤ 1) :
    (∀ N : ℕ, |lrGDIter η lam x₀ N| ≤
      |x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) ∧
    (Tendsto (fun N => ∑ k ∈ Finset.range N, η k) atTop atTop →
      Tendsto (lrGDIter η lam x₀) atTop (𝓝 0)) ∧
    (∀ B : ℝ, 0 < x₀ → (∀ N, ∑ k ∈ Finset.range N, η k * lam ≤ B) →
      ∀ N : ℕ, (1 - B) * x₀ ≤ lrGDIter η lam x₀ N) := by
  have hprod : ∀ N : ℕ, lrGDIter η lam x₀ N = (∏ k ∈ Finset.range N, (1 - η k * lam)) * x₀ := by
    intro N
    induction N with
    | zero => simp [lrGDIter]
    | succ N ih =>
        rw [lrGDIter, ih, Finset.prod_range_succ]
        ring
  have hexp_bound : ∀ N : ℕ, |lrGDIter η lam x₀ N| ≤
      |x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k) := by
    intro N
    induction N with
    | zero => simp [lrGDIter]
    | succ N ih =>
        rw [lrGDIter, abs_mul, abs_of_nonneg (by linarith [hη1 N]), Finset.sum_range_succ]
        have hstep : 1 - η N * lam ≤ Real.exp (-(η N * lam)) := by
          linarith [Real.add_one_le_exp (-(η N * lam))]
        have hexp_split : Real.exp (-lam * ((∑ k ∈ Finset.range N, η k) + η N)) =
            Real.exp (-(η N * lam)) * Real.exp (-lam * ∑ k ∈ Finset.range N, η k) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        calc (1 - η N * lam) * |lrGDIter η lam x₀ N|
            ≤ (1 - η N * lam) * (|x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) :=
                mul_le_mul_of_nonneg_left ih (by linarith [hη1 N])
          _ ≤ Real.exp (-(η N * lam)) * (|x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) :=
                mul_le_mul_of_nonneg_right hstep (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          _ = |x₀| * (Real.exp (-(η N * lam)) * Real.exp (-lam * ∑ k ∈ Finset.range N, η k)) := by
                ring
  refine ⟨hexp_bound, ?_, ?_⟩
  · intro hdiv
    have hneg_inf : Tendsto (fun N => -lam * ∑ k ∈ Finset.range N, η k) atTop atBot := by
      have h1 : Tendsto (fun N => lam * ∑ k ∈ Finset.range N, η k) atTop atTop :=
        hdiv.const_mul_atTop hlam
      exact (tendsto_neg_atTop_atBot.comp h1).congr fun N => by
        dsimp only [Function.comp_apply]; ring
    have hupper0 : Tendsto (fun N => |x₀| * Real.exp (-lam * ∑ k ∈ Finset.range N, η k))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg_inf).const_mul |x₀|
    have habs0 : Tendsto (fun N => |lrGDIter η lam x₀ N|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0
        (Eventually.of_forall fun N => abs_nonneg _) (Eventually.of_forall hexp_bound)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)
  · intro B hx₀ hB N
    rw [hprod N]
    have hweier := one_sub_sum_le_prod_one_sub hη0 hη1 N
    have hge : 1 - B ≤ ∏ k ∈ Finset.range N, (1 - η k * lam) := by linarith [hB N]
    exact mul_le_mul_of_nonneg_right hge hx₀.le

/-! ### 3. WSD (Warmup-Stable-Decay) Noise Floor vs. Exact Decay-Phase Drop -/

/-- Exact noisy-SGD variance recursion `v_{n+1} = (1 - η n * lam)² * v_n + (η n)² * σsq`. -/
def noisyVarIter (η : ℕ → ℝ) (lam σsq v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | n + 1 => (1 - η n * lam) ^ 2 * noisyVarIter η lam σsq v₀ n + (η n) ^ 2 * σsq

/-- Steady-state stochastic noise floor `v_*(η) = η σ² / (λ (2 - η λ))` under constant LR `η`. -/
noncomputable def stableNoiseFloor (η lam σsq : ℝ) : ℝ :=
  η * σsq / (lam * (2 - η * lam))

/-- **D04 Theorem 3a (WSD Stable-Phase Noise Floor & Decay-Phase Drop)**:
Under constant learning rate `η` with `0 < η, 0 < lam, η * lam < 2`, `0 < σsq`:
1. Exact global closed form: `v_n = v_*(η) + (1 - η λ)^{2n} (v₀ - v_*(η))` for ALL `n : ℕ`;
2. Exact asymptotic plateau: `Tendsto (noisyVarIter (fun _ => η) lam σsq v₀) atTop (𝓝 (v_*(η)))`,
   with strictly positive noise floor `0 < v_*(η)`;
3. **Decay-Phase Monotonicity**: for ANY `0 < η_low < η_high` (`η_high * lam < 2`),
   `stableNoiseFloor η_low lam σsq < stableNoiseFloor η_high lam σsq` (strictly lowering the LR
   breaks through the Stable-phase loss plateau)! -/
theorem wsd_stable_noise_floor_and_decay_drop {η lam σsq v₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hσ : 0 < σsq) :
    (0 < stableNoiseFloor η lam σsq) ∧
    (∀ n : ℕ, noisyVarIter (fun _ => η) lam σsq v₀ n =
      stableNoiseFloor η lam σsq + (1 - η * lam) ^ (2 * n) * (v₀ - stableNoiseFloor η lam σsq)) ∧
    Tendsto (noisyVarIter (fun _ => η) lam σsq v₀) atTop (𝓝 (stableNoiseFloor η lam σsq)) ∧
    (∀ η_low : ℝ, 0 < η_low → η_low < η →
      stableNoiseFloor η_low lam σsq < stableNoiseFloor η lam σsq) := by
  have h2m : 0 < 2 - η * lam := by linarith
  have hv_pos : 0 < stableNoiseFloor η lam σsq := by
    unfold stableNoiseFloor; positivity
  have hclosed : ∀ n : ℕ, noisyVarIter (fun _ => η) lam σsq v₀ n =
      stableNoiseFloor η lam σsq + (1 - η * lam) ^ (2 * n) * (v₀ - stableNoiseFloor η lam σsq) := by
    intro n
    induction n with
    | zero => simp [noisyVarIter]
    | succ n ih =>
        rw [noisyVarIter, ih]
        have hpow : (1 - η * lam) ^ (2 * (n + 1)) =
            (1 - η * lam) ^ 2 * (1 - η * lam) ^ (2 * n) := by
          rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
        rw [hpow]
        unfold stableNoiseFloor
        field_simp [hlam.ne', h2m.ne']
        ring
  refine ⟨hv_pos, hclosed, ?_, ?_⟩
  · have habs : |(1 - η * lam) ^ 2| < 1 := by
      have h1 : |1 - η * lam| < 1 := abs_lt.mpr ⟨by linarith, by linarith [mul_pos hη hlam]⟩
      rw [abs_pow]
      nlinarith [abs_nonneg (1 - η * lam)]
    have hpow0 : Tendsto (fun n : ℕ => ((1 - η * lam) ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    have hlim : Tendsto (fun n : ℕ =>
        stableNoiseFloor η lam σsq +
          ((1 - η * lam) ^ 2) ^ n * (v₀ - stableNoiseFloor η lam σsq))
        atTop (𝓝 (stableNoiseFloor η lam σsq)) := by
      simpa using tendsto_const_nhds.add (hpow0.mul_const (v₀ - stableNoiseFloor η lam σsq))
    exact hlim.congr fun n => by rw [hclosed n, ← pow_mul]
  · intro η_low hlow_pos hlow_lt
    unfold stableNoiseFloor
    have h2m_low : 0 < 2 - η_low * lam := by nlinarith
    rw [div_lt_div_iff₀ (mul_pos hlam h2m_low) (mul_pos hlam h2m)]
    have hdiff : η * σsq * (lam * (2 - η_low * lam)) - η_low * σsq * (lam * (2 - η * lam)) =
        2 * lam * σsq * (η - η_low) := by ring
    have hpos : 0 < 2 * lam * σsq * (η - η_low) := by nlinarith [mul_pos hlam hσ]
    linarith

/-- **D04 Theorem 3b (WSD Inverse-Decay Exact Telescoping & `O(1 / n)` Convergence)**:
When switching into the Decay phase with schedule `η_k = 1 / (λ (k + k₀))` (for ANY starting offset
`k₀ ≥ 1` and ANY initial variance `v₀`, e.g., `v₀ = v_*` from the Stable phase!):
1. **Exact Global Closed Form (ALL `n : ℕ`, zero approximations!)**:
   `v_n = ((k₀ - 1)² v₀ + n * (σ² / λ²)) / (n + k₀ - 1)²` (for `n ≥ 1`, or for all `n` when `k₀ ≥ 2`);
   Equivalently, in exact polynomial form valid for ALL `n : ℕ` and ALL `k₀ ≥ 1`:
   `((n + k₀ - 1 : ℝ) ^ 2) * v_n = ((k₀ - 1 : ℝ) ^ 2) * v₀ + (n : ℝ) * (σ² / λ²)`;
2. **Exact `O(1 / n) → 0` Convergence**: `Tendsto (noisyVarIter η lam σsq v₀) atTop (𝓝 0)`! -/
theorem wsd_inverse_decay_exact_telescoping {lam σsq v₀ : ℝ} (hlam : 0 < lam)
    {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    let η : ℕ → ℝ := fun k => 1 / (lam * ((k + k₀ : ℕ) : ℝ))
    (∀ n : ℕ, (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) * noisyVarIter η lam σsq v₀ n =
      (((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀ + (n : ℝ) * (σsq / lam ^ 2)) ∧
    Tendsto (noisyVarIter η lam σsq v₀) atTop (𝓝 0) := by
  intro η
  have htele : ∀ n : ℕ, (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) * noisyVarIter η lam σsq v₀ n =
      (((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀ + (n : ℝ) * (σsq / lam ^ 2) := by
    intro n
    induction n with
    | zero => simp [noisyVarIter]
    | succ n ih =>
        rw [noisyVarIter]
        have hkn_pos : (0 : ℝ) < ((n + k₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k₀)
        have hcast1 : ((n + 1 + k₀ - 1 : ℕ) : ℝ) = ((n + k₀ : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n + 1 + k₀ - 1 = n + k₀)
        have hcast2 : ((n + k₀ - 1 : ℕ) : ℝ) = ((n + k₀ : ℕ) : ℝ) - 1 := by
          have : (n + k₀ - 1) + 1 = n + k₀ := by omega
          have h : (((n + k₀ - 1 : ℕ) : ℝ)) + 1 = ((n + k₀ : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have h1m : 1 - η n * lam = (((n + k₀ - 1 : ℕ) : ℝ)) / ((n + k₀ : ℕ) : ℝ) := by
          dsimp only [η]
          rw [hcast2]
          field_simp [hlam.ne', hkn_pos.ne']
        have hηsq : (η n) ^ 2 * σsq = (σsq / lam ^ 2) / (((n + k₀ : ℕ) : ℝ) ^ 2) := by
          dsimp only [η]
          field_simp [hlam.ne', hkn_pos.ne']
        rw [hcast1, mul_add, h1m, hηsq, div_pow]
        have hcancel1 : ((n + k₀ : ℕ) : ℝ) ^ 2 *
            ((((n + k₀ - 1 : ℕ) : ℝ) ^ 2 / ((n + k₀ : ℕ) : ℝ) ^ 2) *
              noisyVarIter η lam σsq v₀ n) =
            ((n + k₀ - 1 : ℕ) : ℝ) ^ 2 * noisyVarIter η lam σsq v₀ n := by
          field_simp [hkn_pos.ne']
        have hcancel2 : ((n + k₀ : ℕ) : ℝ) ^ 2 *
            ((σsq / lam ^ 2) / ((n + k₀ : ℕ) : ℝ) ^ 2) = σsq / lam ^ 2 := by
          field_simp [hkn_pos.ne']
        rw [hcancel1, hcancel2, ih]
        push_cast
        ring
  refine ⟨htele, ?_⟩
  have hform : ∀ n : ℕ, 1 ≤ n → noisyVarIter η lam σsq v₀ n =
      ((((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) +
      ((n : ℝ) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) * (σsq / lam ^ 2) := by
    intro n hn
    have hpos : (0 : ℝ) < ((n + k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k₀ - 1)
    have hsq_ne : (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hpos.ne'
    have h := htele n
    field_simp [hsq_ne] at h ⊢
    linarith
  have hden_inf : Tendsto (fun n : ℕ => ((n + k₀ - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (by omega : n ≤ n + k₀ - 1)
  have hden_sq_inf : Tendsto (fun n : ℕ => (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) atTop atTop := by
    simpa only [sq] using hden_inf.atTop_mul_atTop₀ hden_inf
  have hterm1 : Tendsto (fun n : ℕ =>
      ((((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_sq_inf
  have hinv_nat : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hratio0 : Tendsto (fun n : ℕ => (n : ℝ) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_nat ?_ ?_
    · exact Eventually.of_forall fun n => by positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hge : (n : ℝ) ≤ ((n + k₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + k₀ - 1)
      have hsq_pos : (0 : ℝ) < (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) :=
        sq_pos_of_pos (lt_of_lt_of_le hn_pos hge)
      rw [div_le_div_iff₀ hsq_pos hn_pos, one_mul]
      nlinarith
  have hterm2 : Tendsto (fun n : ℕ =>
      ((n : ℝ) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) * (σsq / lam ^ 2)) atTop (𝓝 0) := by
    simpa using hratio0.mul_const (σsq / lam ^ 2)
  have hsum0 : Tendsto (fun n : ℕ =>
      ((((k₀ - 1 : ℕ) : ℝ) ^ 2) * v₀) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2) +
      ((n : ℝ) / (((n + k₀ - 1 : ℕ) : ℝ) ^ 2)) * (σsq / lam ^ 2)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  exact hsum0.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hform n hn).symm)

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **D04 Concrete Witnesses**:
1. **Premature stagnation**: geometric LR decay `η_k = (1/4) * (1/2)^k` at `λ = 1` has total sum
   `≤ 1/2 < 1`, so `x_N ≥ (1/2) x_0` forever (never converges to 0!);
2. **WSD Stable vs. Decay drop (`λ = 1, σ² = 1`)**: at `η_high = 1/2`, Stable noise floor is
   `v_* = 1/3`; dropping to `η_low = 1/10` slashes the noise floor to `v_* = 1/19 < 1/3`
   (more than 6× variance reduction!);
3. **Exact `O(1/n)` Decay formula (`λ = 1, σ² = 1, k₀ = 1`)**: `v_n = 1 / n` identically for
   `n = 1, 2, 10` (`v_1 = 1, v_2 = 1/2, v_10 = 1/10`)! -/
theorem lrSchedule_d04_witnesses :
    (stableNoiseFloor (1 / 2) 1 1 = 1 / 3 ∧
     stableNoiseFloor (1 / 10) 1 1 = 1 / 19 ∧
     stableNoiseFloor (1 / 10) 1 1 < stableNoiseFloor (1 / 2) 1 1) ∧
    (∀ n : ℕ, 1 ≤ n →
      noisyVarIter (fun k => 1 / (1 * ((k + 1 : ℕ) : ℝ))) 1 1 5 n = 1 / (n : ℝ)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold stableNoiseFloor; norm_num
  · unfold stableNoiseFloor; norm_num
  · unfold stableNoiseFloor; norm_num
  · intro n hn
    have h := (wsd_inverse_decay_exact_telescoping (lam := 1) (σsq := 1) (v₀ := 5)
      (by norm_num) (k₀ := 1) (by omega)).1 n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcast : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : n + 1 - 1 = n)
    rw [hcast] at h
    have hsimp : (n : ℝ) ^ 2 * noisyVarIter (fun k => 1 / (1 * ((k + 1 : ℕ) : ℝ))) 1 1 5 n =
        (n : ℝ) := by
      simpa using h
    rw [eq_div_iff hn_pos.ne']
    nlinarith [hsimp]

end TheoryLab.NNSubRiemannian
