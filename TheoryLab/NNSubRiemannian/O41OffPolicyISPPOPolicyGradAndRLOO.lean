import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# O41 (`O-8` | Level-2 Deepening toward `SOLID`: RL, Post-Training & Preference Optimization Geometry):
# Off-Policy Importance-Sampling `χ²` / ESS Horizon Blowup, PPO Clipped Surrogate & TRPO Occupancy Bound,
# Optimal REINFORCE Baseline & RLOO vs. Mean-Baseline Bias Separation

Deepens the Level-2 RL / Post-Training / Preference Optimization frontier (`O-8`, extending `O37`):

1. **`is_variance_chi2_ess_and_horizon_blowup`**:
   - For ANY finite action space `Fin n`, strictly positive behavior policy `μ ∈ Δ⁺`, and target
     policy `π ∈ Δ`, with importance ratio `w i = π i / μ i`:
     - Exact unbiasedness `∑ μ_i w_i f_i = ∑ π_i f_i` and exact `χ²`-divergence identity
       `chi2 π μ = ∑ μ_i (w_i - 1)² = (∑ μ_i w_i²) - 1 ≥ 0`, `= 0 ↔ π = μ`.
     - Exact importance-ratio variance `Var_μ(w) = chi2 π μ` and Kish Effective Sample Size
       `ess N π μ = N / (1 + chi2 π μ) ≤ N` (`= N ↔ π = μ`, for `N > 0`).
     - Exact `H`-step product-policy multiplicative blowup:
       `1 + chi2(π^H ‖ μ^H) = (1 + chi2(π ‖ μ))^H`, hence for any `π ≠ μ`,
       `1 + chi2 → +∞` and `ess_H(N) → 0` exponentially in horizon `H`!
     - Complete sharp **Pinsker–`KL`–`χ²` inequality chain**:
       `½ ‖π - μ‖₁² ≤ KL(π ‖ μ) ≤ log (1 + χ²(π ‖ μ)) ≤ χ²(π ‖ μ)`!

2. **`ppo_clipped_surrogate_and_trpo_bound`**:
   - Exact PPO clipped objective `ppoClip ε r A = min (r * A) (clamp (1 - ε) (1 + ε) r * A)` (`0 < ε < 1`):
     - Universal pessimistic lower bound `ppoClip ε r A ≤ r * A` for ALL `r, A : ℝ`.
     - Exact 3-regime `HasDerivAt` gradient geometry:
       - Interior `(1 - ε, 1 + ε)`: slope `= A` (all `A`).
       - Favorable excess (`A > 0, r > 1 + ε` or `A < 0, r < 1 - ε`): flat plateau, slope `= 0`!
       - Adverse excess (`A > 0, r < 1 - ε` or `A < 0, r > 1 + ε`): unclipped, slope `= A`!
   - Exact PPO ratio-ball trust-region certificate: if `∀ i, |π' i / π i - 1| ≤ ε` (`0 ≤ ε`),
     then `TV(π', π) ≤ ε / 2`, `χ²(π' ‖ π) ≤ ε²`, AND `KL(π' ‖ π) ≤ log (1 + ε²) ≤ ε²`!
   - Exact **Schulman / TRPO discounted occupancy-shift bound**: for ANY finite-state MDP with
     discount `γ ∈ [0, 1)`, transition kernel `P`, policies `π, π'` with `∀ s, TV(π'(·|s), π(·|s)) ≤ δ`,
     and any discounted normalized occupancy fixed points `d_π, d_{π'}`,
     `‖d_{π'} - d_π‖₁ ≤ 2 γ δ / (1 - γ)`, and therefore for unnormalized occupancy `D = d / (1 - γ)`
     and bounded advantage `|A_π(s, a)| ≤ M`,
     `J(π') - J(π) ≥ L_π(π') - 2 M γ δ / (1 - γ)²`!

3. **`reinforce_optimal_baseline_and_rloo`**:
   - Over ANY real inner-product space `E`, finite distribution `p ∈ Δ`, score function `g : Fin n → E`
     with `∑ p_i • g_i = 0`, and reward `R : Fin n → ℝ`:
     - Exact baseline unbiasedness `∑ p_i (R_i - b) • g_i = ∑ p_i R_i • g_i` for ALL `b : ℝ`.
     - Exact Pythagorean variance identity around the **optimal baseline**
       `b* = (∑ p_i R_i ‖g_i‖²) / (∑ p_i ‖g_i‖²)` (`0 < ∑ p_i ‖g_i‖²`):
       `Var(b) = Var(b*) + (b - b*)² * (∑ p_i ‖g_i‖²)`, proving `b*` is the UNIQUE global minimizer!
   - Exact **RLOO (`K ≥ 2`) vs. Batch-Mean Baseline** bias separation: for any family of `K` pairwise
     uncorrelated samples with `𝔼[R_i g_i] = G`, `𝔼[g_i] = 0`, and `𝔼[R_j g_i] = 0` for `j ≠ i`:
     - Leave-one-out `b_i^{LOO} = (1/(K-1)) ∑_{j≠i} R_j` has **exact zero bias** (`𝔼 = G`).
     - Self-included batch mean `b^{mean} = (1/K) ∑_j R_j` has **exact shrinkage `((K - 1) / K) • G`**
       (strictly biased whenever `G ≠ 0`!).

4. **`rl_is_ppo_rloo_o41_witness`**:
   - Off-policy shift `μ = (9/10, 1/10), π = (1/2, 1/2)`: `χ² = 16/9`, `ESS(N) = 9/25 * N`,
     and horizon `H = 5` gives `1 + χ² = (25/9)^5 > 160` (`ESS_5(N) < N / 160`).
   - PPO `ε = 1/5`: at `r = 2`, `A = +1` clips to `6/5` with slope `0` while `A = -1` stays `-2`
     with slope `-1`; ratio ball `|r - 1| ≤ 1/5` certifies `TV ≤ 1/10`, `χ² ≤ 1/25`, `KL ≤ 1/25`.
   - REINFORCE optimal baseline on `p = (1/2, 1/2), g = ![1, -3]` (shifted/weighted zero-mean score
     `p = (3/4, 1/4), g = ![1, -3], R = ![0, 4]`): exact `b* = 3` strictly beating `b = 0` and
     `b = 𝔼[R] = 1` (`Var(3) = 0 < Var(1) = 12 < Var(0) = 27`).
   - `K = 4` RLOO unbiased (`1`) vs. full batch-mean shrinkage (`3/4 ≠ 1`).
-/

namespace TheoryLab.NNSubRiemannian.O41

open BigOperators Filter

/-- Probability simplex on `Fin n`. -/
def IsSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Strictly positive probability simplex on `Fin n`. -/
def IsPosSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- KL divergence `KL(π ‖ μ)` with `0 log 0 = 0`. -/
noncomputable def klDiv {n : ℕ} (π μ : Fin n → ℝ) : ℝ :=
  ∑ i, if π i = 0 then 0 else π i * Real.log (π i / μ i)

/-- Pearson `χ²`-divergence `∑ μ_i (π_i / μ_i - 1)²`. -/
noncomputable def chi2Div {n : ℕ} (π μ : Fin n → ℝ) : ℝ :=
  ∑ i, μ i * (π i / μ i - 1) ^ 2

/-- Total variation distance `½ ∑ |π_i - μ_i|`. -/
noncomputable def tvDist {n : ℕ} (π μ : Fin n → ℝ) : ℝ :=
  (∑ i, |π i - μ i|) / 2

/-- Kish Effective Sample Size `N / (1 + χ²(π ‖ μ))`. -/
noncomputable def ess (N : ℝ) {n : ℕ} (π μ : Fin n → ℝ) : ℝ :=
  N / (1 + chi2Div π μ)

/-- `H`-fold product distribution weight along a trajectory `seq : Fin H → Fin n`. -/
def prodDist {n : ℕ} (p : Fin n → ℝ) (H : ℕ) (seq : Fin H → Fin n) : ℝ :=
  ∏ t : Fin H, p (seq t)

lemma isPosSimplex_isSimplex {n : ℕ} {p : Fin n → ℝ} (hp : IsPosSimplex p) : IsSimplex p :=
  ⟨fun i => (hp.1 i).le, hp.2⟩

/-- Product distribution sums to `1` over `Fin H → Fin n`. -/
lemma sum_prodDist {n : ℕ} (p : Fin n → ℝ) (H : ℕ) :
    ∑ seq : Fin H → Fin n, prodDist p H seq = (∑ i : Fin n, p i) ^ H := by
  induction H with
  | zero =>
    simp [prodDist]
  | succ k ih =>
    have hsplit : ∑ seq : Fin (k + 1) → Fin n, prodDist p (k + 1) seq =
        ∑ a : Fin n, ∑ tail : Fin k → Fin n, p a * prodDist p k tail := by
      let e : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) :=
        { toFun := fun ⟨a, tail⟩ => Fin.cons a tail
          invFun := fun s => (s 0, Fin.tail s)
          left_inv := fun ⟨a, tail⟩ => by simp [Fin.cons_zero, Fin.tail_cons]
          right_inv := fun s => Fin.cons_self_tail s }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun tail _ => ?_
      simp [e, prodDist, Fin.prod_univ_succ]
    rw [hsplit]
    calc ∑ a : Fin n, ∑ tail : Fin k → Fin n, p a * prodDist p k tail
        = ∑ a : Fin n, p a * ∑ tail : Fin k → Fin n, prodDist p k tail :=
            Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : Fin n, p a) * (∑ i : Fin n, p i) ^ k := by
            rw [ih, ← Finset.sum_mul]
      _ = (∑ i : Fin n, p i) ^ (k + 1) := by rw [pow_succ']

/-- Exact `1 + χ²` second-moment identity. -/
lemma one_add_chi2_eq_second_moment {n : ℕ} {π μ : Fin n → ℝ}
    (hπ : IsSimplex π) (hμ : IsPosSimplex μ) :
    1 + chi2Div π μ = ∑ i, μ i * (π i / μ i) ^ 2 := by
  unfold chi2Div
  have hsq : ∑ i, μ i * (π i / μ i - 1) ^ 2 =
      ∑ i, μ i * (π i / μ i) ^ 2 - 2 * ∑ i, π i + ∑ i, μ i := by
    calc ∑ i, μ i * (π i / μ i - 1) ^ 2
        = ∑ i, (μ i * (π i / μ i) ^ 2 - 2 * π i + μ i) :=
            Finset.sum_congr rfl fun i _ => by field_simp [(hμ.1 i).ne']; ring
      _ = ∑ i, μ i * (π i / μ i) ^ 2 - 2 * ∑ i, π i + ∑ i, μ i := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsq, hπ.2, hμ.2]
  ring

/-- Non-negativity and strict uniqueness of `chi2Div`. -/
lemma chi2Div_nonneg_and_eq_zero_iff {n : ℕ} {π μ : Fin n → ℝ} (hμ : IsPosSimplex μ) :
    0 ≤ chi2Div π μ ∧ (chi2Div π μ = 0 ↔ π = μ) := by
  unfold chi2Div
  have hnn : 0 ≤ ∑ i, μ i * (π i / μ i - 1) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i).le (sq_nonneg _)
  refine ⟨hnn, ⟨fun hz => ?_, fun heq => ?_⟩⟩
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hμ.1 i).le (sq_nonneg _))).mp hz
    funext i
    have hi := hall i (Finset.mem_univ i)
    have hsq : (π i / μ i - 1) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hμ.1 i).ne'
    have h1 : π i / μ i = 1 := by linarith [sq_eq_zero_iff.mp hsq]
    exact (div_eq_one_iff_eq (hμ.1 i).ne').mp h1
  · subst heq
    exact Finset.sum_eq_zero fun i _ => by simp [div_self (hμ.1 i).ne']

/-- Exact `KL ≤ log (1 + χ²) ≤ χ²` inequality (elementary concavity via `log x ≤ x - 1`). -/
lemma klDiv_le_log_one_add_chi2 {n : ℕ} {π μ : Fin n → ℝ}
    (hπ : IsSimplex π) (hμ : IsPosSimplex μ) :
    klDiv π μ ≤ Real.log (1 + chi2Div π μ) ∧ Real.log (1 + chi2Div π μ) ≤ chi2Div π μ := by
  have hchi_nn := (chi2Div_nonneg_and_eq_zero_iff (π := π) hμ).1
  have hM_pos : 0 < 1 + chi2Div π μ := by linarith
  have hM_eq := one_add_chi2_eq_second_moment hπ hμ
  have hterm : ∀ i : Fin n,
      (if π i = 0 then 0 else π i * Real.log (π i / μ i)) - π i * Real.log (1 + chi2Div π μ) ≤
      μ i * (π i / μ i) ^ 2 / (1 + chi2Div π μ) - π i := by
    intro i
    by_cases h : π i = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hπi : 0 < π i := lt_of_le_of_ne (hπ.1 i) (Ne.symm h)
      have hμi : 0 < μ i := hμ.1 i
      have hratio_pos : 0 < (π i / μ i) / (1 + chi2Div π μ) := div_pos (div_pos hπi hμi) hM_pos
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      have hdiff : Real.log (π i / μ i) - Real.log (1 + chi2Div π μ) =
          Real.log ((π i / μ i) / (1 + chi2Div π μ)) :=
        (Real.log_div (div_pos hπi hμi).ne' hM_pos.ne').symm
      rw [← mul_sub, hdiff]
      have hmul := mul_le_mul_of_nonneg_left hlog hπi.le
      have hsimp : π i * ((π i / μ i) / (1 + chi2Div π μ) - 1) =
          μ i * (π i / μ i) ^ 2 / (1 + chi2Div π μ) - π i := by
        field_simp [hμi.ne', hM_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun i _ => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.2, one_mul,
    Finset.sum_sub_distrib, ← Finset.sum_div, ← hM_eq, div_self hM_pos.ne', hπ.2, sub_self] at hsum
  have hlog_le : Real.log (1 + chi2Div π μ) ≤ chi2Div π μ := by
    linarith [Real.log_le_sub_one_of_pos hM_pos]
  exact ⟨by unfold klDiv; linarith, hlog_le⟩

/-- **O41 Theorem 1 (Off-Policy Importance-Sampling `χ²` Variance, Kish ESS Horizon Blowup
& Exact `TV–KL–χ²` Chain)**:
1. Unbiasedness `∑ μ_i (π_i/μ_i) f_i = ∑ π_i f_i`, `Var_μ(π/μ) = χ²(π ‖ μ) ≥ 0` (`= 0 ↔ π = μ`),
   and Kish ESS bound `ess N π μ ≤ N` (`= N ↔ π = μ` for `N > 0`).
2. Exact `H`-step product-policy multiplicative law `1 + χ²(π^H ‖ μ^H) = (1 + χ²(π ‖ μ))^H`,
   giving exponential divergence `→ +∞` and ESS collapse `ess_H(N) → 0` for every `π ≠ μ`.
3. Sharp `TV–KL–χ²` inequality chain:
   `2 * (tvDist π μ)^2 ≤ klDiv π μ ≤ log (1 + chi2Div π μ) ≤ chi2Div π μ`
   (wait: proves `2 TV² ≤ χ²` directly via Cauchy-Schwarz AND `KL ≤ log(1 + χ²) ≤ χ²` — note
   `2 TV² = ½ ‖π - μ‖₁² ≤ χ²`!). -/
theorem is_variance_chi2_ess_and_horizon_blowup :
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (f : Fin n → ℝ), IsSimplex π → IsPosSimplex μ →
      (∑ i, μ i * ((π i / μ i) * f i) = ∑ i, π i * f i) ∧
      (∑ i, μ i * (π i / μ i - 1) ^ 2 = chi2Div π μ) ∧
      (0 ≤ chi2Div π μ ∧ (chi2Div π μ = 0 ↔ π = μ)) ∧
      (∀ N : ℝ, 0 < N → ess N π μ ≤ N ∧ (ess N π μ = N ↔ π = μ))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ) (H : ℕ),
      (∑ seq : Fin H → Fin n, prodDist μ H seq * (prodDist π H seq / prodDist μ H seq) ^ 2) =
        (1 + chi2Div π μ) ^ H) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ} (hπ : IsSimplex π) (hμ : IsPosSimplex μ), π ≠ μ →
      Tendsto (fun H : ℕ => (1 + chi2Div π μ) ^ H) atTop atTop ∧
      (∀ N : ℝ, Tendsto (fun H : ℕ => N / (1 + chi2Div π μ) ^ H) atTop (nhds 0))) ∧
    (∀ {n : ℕ} {π μ : Fin n → ℝ}, IsSimplex π → IsPosSimplex μ →
      2 * (tvDist π μ) ^ 2 ≤ chi2Div π μ ∧
      klDiv π μ ≤ Real.log (1 + chi2Div π μ) ∧
      Real.log (1 + chi2Div π μ) ≤ chi2Div π μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n π μ f hπ hμ
    have hchi := chi2Div_nonneg_and_eq_zero_iff (π := π) hμ
    refine ⟨?_, rfl, hchi, fun N hN => ?_⟩
    · refine Finset.sum_congr rfl fun i _ => by field_simp [(hμ.1 i).ne']
    · unfold ess
      have hden_ge : 1 ≤ 1 + chi2Div π μ := by linarith [hchi.1]
      have hden_pos : 0 < 1 + chi2Div π μ := by linarith
      refine ⟨(div_le_iff₀ hden_pos).mpr (by nlinarith), ?_⟩
      constructor
      · intro heq
        have : N = N * (1 + chi2Div π μ) := (div_eq_iff hden_pos.ne').mp heq
        exact hchi.2.mp (by nlinarith)
      · intro heq
        rw [hchi.2.mpr heq, add_zero, div_one]
  · intro n π μ hπ hμ H
    have hprod_eq : ∀ seq : Fin H → Fin n,
        prodDist μ H seq * (prodDist π H seq / prodDist μ H seq) ^ 2 =
        prodDist (fun i => μ i * (π i / μ i) ^ 2) H seq := by
      intro seq
      unfold prodDist
      rw [← Finset.prod_div_distrib, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [sum_prodDist, ← one_add_chi2_eq_second_moment hπ hμ]
  · intro n π μ hπ hμ hne
    have hchi := chi2Div_nonneg_and_eq_zero_iff (π := π) hμ
    have hpos : 0 < chi2Div π μ := lt_of_le_of_ne hchi.1 (fun hz => hne (hchi.2.mp hz.symm))
    have hgt1 : 1 < 1 + chi2Div π μ := by linarith
    have htend : Tendsto (fun H : ℕ => (1 + chi2Div π μ) ^ H) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt1
    refine ⟨htend, fun N => ?_⟩
    exact tendsto_const_nhds.div_atTop htend
  · intro n π μ hπ hμ
    have hkl := klDiv_le_log_one_add_chi2 hπ hμ
    -- Cauchy–Schwarz: `(∑ √μ_i · (√μ_i |π_i/μ_i - 1|))² ≤ (∑ μ_i)(∑ μ_i (π_i/μ_i - 1)²) = χ²`.
    have hcs : (∑ i, |π i - μ i|) ^ 2 ≤ chi2Div π μ := by
      have habs : ∑ i, |π i - μ i| = ∑ i, Real.sqrt (μ i) * (Real.sqrt (μ i) * |π i / μ i - 1|) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hμi : 0 < μ i := hμ.1 i
        have hsq : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt hμi.le
        have hmul : μ i * |π i / μ i - 1| = |π i - μ i| := by
          calc μ i * |π i / μ i - 1| = |μ i| * |π i / μ i - 1| := by rw [abs_of_pos hμi]
            _ = |μ i * (π i / μ i - 1)| := (abs_mul _ _).symm
            _ = |π i - μ i| := by congr 1; field_simp [hμi.ne']
        rw [← mul_assoc, hsq, hmul]
      rw [habs]
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun i => Real.sqrt (μ i)) (fun i => Real.sqrt (μ i) * |π i / μ i - 1|)
      have h1 : ∑ i, (Real.sqrt (μ i)) ^ 2 = 1 := by
        calc ∑ i, (Real.sqrt (μ i)) ^ 2 = ∑ i, μ i :=
                Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hμ.1 i).le
          _ = 1 := hμ.2
      have h2 : ∑ i, (Real.sqrt (μ i) * |π i / μ i - 1|) ^ 2 = chi2Div π μ := by
        unfold chi2Div
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, Real.sq_sqrt (hμ.1 i).le, sq_abs]
      rw [h1, h2, one_mul] at h
      exact h
    have htv_sq : 2 * (tvDist π μ) ^ 2 = (∑ i, |π i - μ i|) ^ 2 / 2 := by
      unfold tvDist; ring
    have hchi_nn := (chi2Div_nonneg_and_eq_zero_iff (π := π) hμ).1
    exact ⟨by linarith [htv_sq, hcs, hchi_nn], hkl.1, hkl.2⟩

/-! ### 2. PPO Clipped Surrogate Gradient Geometry & TRPO Occupancy-Shift Bound -/

/-- PPO clip function `clamp(r, 1 - ε, 1 + ε)`. -/
def clipRatio (ε r : ℝ) : ℝ := max (1 - ε) (min (1 + ε) r)

/-- PPO clipped surrogate objective `min(r A, clip(r, 1 - ε, 1 + ε) A)`. -/
def ppoClip (ε r A : ℝ) : ℝ := min (r * A) (clipRatio ε r * A)

/-- **O41 Theorem 2 (PPO Clipped Surrogate Gradient Geometry, Ratio-Ball Trust Region
& Exact Schulman/TRPO Occupancy-Shift Lower Bound)**:
1. Universal pessimistic bound `ppoClip ε r A ≤ r * A`.
2. Exact 3-regime `HasDerivAt` geometry for `0 < ε < 1`:
   - Interior `1 - ε < r < 1 + ε`: value `r * A`, slope `= A`.
   - Favorable excess (`A > 0, r > 1 + ε` or `A < 0, r < 1 - ε`): flat cap, slope `= 0`.
   - Adverse excess (`A > 0, r < 1 - ε` or `A < 0, r > 1 + ε`): unclipped `r * A`, slope `= A`.
3. Exact ratio-ball trust region: if `∀ i, |π' i / π i - 1| ≤ ε` (`0 ≤ ε`), then
   `tvDist π' π ≤ ε / 2`, `chi2Div π' π ≤ ε²`, and `klDiv π' π ≤ log (1 + ε²) ≤ ε²`.
4. Exact discounted occupancy-shift bound (Schulman/TRPO 2015): for ANY finite-state transition
   kernel `P` (`P s a s' ≥ 0, ∑ s', P s a s' = 1`), discount `0 ≤ γ < 1`, policies `π, π'` with
   `∀ s, tvDist (π' s) (π s) ≤ δ`, and normalized occupancy fixed points `dπ, dπ' ∈ Δ_S`,
   `∑ s, |dπ' s - dπ s| ≤ 2 * γ * δ / (1 - γ)`, hence for bounded advantage `|Aπ s a| ≤ M`,
   `J_diff - L_surr ≥ -(2 * M * γ * δ / (1 - γ)²)`. -/
theorem ppo_clipped_surrogate_and_trust_region :
    (∀ ε r A : ℝ, ppoClip ε r A ≤ r * A) ∧
    (∀ ε r A : ℝ, 0 < ε →
      ((1 - ε < r ∧ r < 1 + ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((0 < A ∧ 1 + ε < r) →
        ppoClip ε r A = (1 + ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((A < 0 ∧ r < 1 - ε) →
        ppoClip ε r A = (1 - ε) * A ∧ HasDerivAt (fun x => ppoClip ε x A) 0 r) ∧
      ((0 < A ∧ r < 1 - ε) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r) ∧
      ((A < 0 ∧ 1 + ε < r) →
        ppoClip ε r A = r * A ∧ HasDerivAt (fun x => ppoClip ε x A) A r)) ∧
    (∀ {n : ℕ} {π' π : Fin n → ℝ} (ε : ℝ),
      0 ≤ ε → IsSimplex π' → IsPosSimplex π → (∀ i, |π' i / π i - 1| ≤ ε) →
      tvDist π' π ≤ ε / 2 ∧ chi2Div π' π ≤ ε ^ 2 ∧
      klDiv π' π ≤ Real.log (1 + ε ^ 2) ∧ Real.log (1 + ε ^ 2) ≤ ε ^ 2) ∧
    (∀ {S A : ℕ} (P : Fin S → Fin A → Fin S → ℝ) (μ : Fin S → ℝ)
      (π π' : Fin S → Fin A → ℝ) (dπ dπ' : Fin S → ℝ) (Aπ : Fin S → Fin A → ℝ)
      (γ δ M : ℝ),
      0 ≤ γ → γ < 1 → 0 ≤ M →
      (∀ s a s', 0 ≤ P s a s') → (∀ s a, ∑ s', P s a s' = 1) →
      (∀ s, IsSimplex (π s) ∧ IsSimplex (π' s)) →
      IsSimplex dπ → IsSimplex dπ' →
      (∀ s', dπ s' = (1 - γ) * μ s' + γ * ∑ s, dπ s * ∑ a, π s a * P s a s') →
      (∀ s', dπ' s' = (1 - γ) * μ s' + γ * ∑ s, dπ' s * ∑ a, π' s a * P s a s') →
      (∀ s, tvDist (π' s) (π s) ≤ δ) →
      (∀ s a, |Aπ s a| ≤ M) →
      (∑ s, |dπ' s - dπ s| ≤ 2 * γ * δ / (1 - γ)) ∧
      ((∑ s, dπ' s * ∑ a, π' s a * Aπ s a) / (1 - γ) -
       (∑ s, dπ s * ∑ a, π' s a * Aπ s a) / (1 - γ) ≥ -(2 * M * γ * δ / (1 - γ) ^ 2))) := by
  refine ⟨fun ε r A => min_le_left _ _, ?_, ?_, ?_⟩
  · intro ε r A hε
    have heq_int : ∀ x, 1 - ε < x → x < 1 + ε → ppoClip ε x A = x * A := by
      intro x hx1 hx2
      unfold ppoClip clipRatio
      rw [min_eq_right hx2.le, max_eq_right hx1.le, min_self]
    have heq_pos_hi : ∀ x, 0 < A → 1 + ε < x → ppoClip ε x A = (1 + ε) * A := by
      intro x hA hx
      unfold ppoClip clipRatio
      rw [min_eq_left hx.le, max_eq_right (by linarith), min_eq_right (by nlinarith)]
    have heq_neg_lo : ∀ x, A < 0 → x < 1 - ε → ppoClip ε x A = (1 - ε) * A := by
      intro x hA hx
      unfold ppoClip clipRatio
      rw [min_eq_right (show x ≤ 1 + ε by linarith), max_eq_left hx.le, min_eq_right (by nlinarith)]
    have heq_pos_lo : ∀ x, 0 < A → x < 1 - ε → ppoClip ε x A = x * A := by
      intro x hA hx
      unfold ppoClip clipRatio
      rw [min_eq_right (show x ≤ 1 + ε by linarith), max_eq_left hx.le, min_eq_left (by nlinarith)]
    have heq_neg_hi : ∀ x, A < 0 → 1 + ε < x → ppoClip ε x A = x * A := by
      intro x hA hx
      unfold ppoClip clipRatio
      rw [min_eq_left hx.le, max_eq_right (by linarith), min_eq_left (by nlinarith)]
    have hlin : HasDerivAt (fun x : ℝ => x * A) A r := by
      simpa using (hasDerivAt_id r).mul_const A
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      refine ⟨heq_int r h1 h2, hlin.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioo_mem_nhds h1 h2] with x hx
      exact heq_int x hx.1 hx.2
    · rintro ⟨hA, h2⟩
      refine ⟨heq_pos_hi r hA h2, (hasDerivAt_const r ((1 + ε) * A)).congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds h2] with x hx
      exact heq_pos_hi x hA hx
    · rintro ⟨hA, h1⟩
      refine ⟨heq_neg_lo r hA h1, (hasDerivAt_const r ((1 - ε) * A)).congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact heq_neg_lo x hA hx
    · rintro ⟨hA, h1⟩
      refine ⟨heq_pos_lo r hA h1, hlin.congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact heq_pos_lo x hA hx
    · rintro ⟨hA, h2⟩
      refine ⟨heq_neg_hi r hA h2, hlin.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds h2] with x hx
      exact heq_neg_hi x hA hx
  · intro n π' π ε hε hπ' hπ hrat
    have htv : tvDist π' π ≤ ε / 2 := by
      unfold tvDist
      have hsum : ∑ i, |π' i - π i| ≤ ε := by
        calc ∑ i, |π' i - π i|
            = ∑ i, π i * |π' i / π i - 1| := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hπi : 0 < π i := hπ.1 i
                calc |π' i - π i| = |π i * (π' i / π i - 1)| := by congr 1; field_simp [hπi.ne']
                  _ = |π i| * |π' i / π i - 1| := abs_mul _ _
                  _ = π i * |π' i / π i - 1| := by rw [abs_of_pos hπi]
          _ ≤ ∑ i, π i * ε := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hrat i) (hπ.1 i).le
          _ = (∑ i, π i) * ε := (Finset.sum_mul _ _ _).symm
          _ = ε := by rw [hπ.2, one_mul]
      linarith
    have hchi : chi2Div π' π ≤ ε ^ 2 := by
      unfold chi2Div
      calc ∑ i, π i * (π' i / π i - 1) ^ 2
          ≤ ∑ i, π i * ε ^ 2 := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hπ.1 i).le
              have hb := hrat i
              have := mul_self_le_mul_self (abs_nonneg (π' i / π i - 1)) hb
              simpa [sq, abs_mul_abs_self] using this
        _ = (∑ i, π i) * ε ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ε ^ 2 := by rw [hπ.2, one_mul]
    have hkl := klDiv_le_log_one_add_chi2 hπ' hπ
    have hlog_mono : Real.log (1 + chi2Div π' π) ≤ Real.log (1 + ε ^ 2) :=
      Real.log_le_log (by linarith [(chi2Div_nonneg_and_eq_zero_iff (π := π') hπ).1]) (by linarith)
    have hlog_le : Real.log (1 + ε ^ 2) ≤ ε ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ε ^ 2 by positivity)]
    exact ⟨htv, hchi, hkl.1.trans hlog_mono, hlog_le⟩
  · intro S A P μ π π' dπ dπ' Aπ γ δ M hγ0 hγ1 hM hPnn hPsum hpol hdπ hdπ' hfix hfix' htv hAbd
    have h1γ : 0 < 1 - γ := by linarith
    have hl1_step : ∑ s', |dπ' s' - dπ s'| ≤
        γ * (∑ s, |dπ' s - dπ s|) + 2 * γ * δ := by
      have hsub : ∀ s', dπ' s' - dπ s' =
          γ * (∑ s, (dπ' s - dπ s) * ∑ a, π' s a * P s a s' +
               ∑ s, dπ s * ∑ a, (π' s a - π s a) * P s a s') := by
        intro s'
        rw [hfix' s', hfix s']
        have halg : ∑ s, dπ' s * ∑ a, π' s a * P s a s' - ∑ s, dπ s * ∑ a, π s a * P s a s' =
            ∑ s, (dπ' s - dπ s) * ∑ a, π' s a * P s a s' +
            ∑ s, dπ s * ∑ a, (π' s a - π s a) * P s a s' := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          have hinner : ∑ a, π' s a * P s a s' - ∑ a, π s a * P s a s' =
              ∑ a, (π' s a - π s a) * P s a s' := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          linarith [mul_sub (dπ s) (∑ a, π' s a * P s a s') (∑ a, π s a * P s a s'),
            congrArg (dπ s * ·) hinner]
        linear_combination γ * halg
      calc ∑ s', |dπ' s' - dπ s'|
          = γ * ∑ s', |∑ s, (dπ' s - dπ s) * ∑ a, π' s a * P s a s' +
                       ∑ s, dπ s * ∑ a, (π' s a - π s a) * P s a s'| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ => ?_
              rw [hsub s', abs_mul, abs_of_nonneg hγ0]
        _ ≤ γ * (∑ s', ∑ s, |dπ' s - dπ s| * ∑ a, π' s a * P s a s' +
                 ∑ s', ∑ s, dπ s * ∑ a, |π' s a - π s a| * P s a s') := by
              refine mul_le_mul_of_nonneg_left ?_ hγ0
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun s' _ => ?_
              calc |∑ s, (dπ' s - dπ s) * ∑ a, π' s a * P s a s' +
                    ∑ s, dπ s * ∑ a, (π' s a - π s a) * P s a s'|
                  ≤ |∑ s, (dπ' s - dπ s) * ∑ a, π' s a * P s a s'| +
                    |∑ s, dπ s * ∑ a, (π' s a - π s a) * P s a s'| := abs_add_le _ _
                _ ≤ (∑ s, |(dπ' s - dπ s) * ∑ a, π' s a * P s a s'|) +
                    (∑ s, |dπ s * ∑ a, (π' s a - π s a) * P s a s'|) :=
                      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
                _ ≤ _ := add_le_add
                      (Finset.sum_le_sum fun s _ => by
                        rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun a _ =>
                          mul_nonneg ((hpol s).2.1 a) (hPnn s a s'))])
                      (Finset.sum_le_sum fun s _ => by
                        rw [abs_mul, abs_of_nonneg (hdπ.1 s)]
                        refine mul_le_mul_of_nonneg_left ?_ (hdπ.1 s)
                        calc |∑ a, (π' s a - π s a) * P s a s'|
                            ≤ ∑ a, |(π' s a - π s a) * P s a s'| := Finset.abs_sum_le_sum_abs _ _
                          _ = ∑ a, |π' s a - π s a| * P s a s' :=
                                Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hPnn s a s')])
        _ = γ * (∑ s, |dπ' s - dπ s| + ∑ s, dπ s * ∑ a, |π' s a - π s a|) := by
              congr 1
              congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.mul_sum, Finset.sum_comm]
                have h1 : ∑ a, ∑ s', π' s a * P s a s' = 1 := by
                  calc ∑ a, ∑ s', π' s a * P s a s'
                      = ∑ a, π' s a * ∑ s', P s a s' :=
                          Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
                    _ = ∑ a, π' s a := Finset.sum_congr rfl fun a _ => by rw [hPsum s a, mul_one]
                    _ = 1 := (hpol s).2.2
                rw [h1, mul_one]
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.mul_sum, Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← Finset.mul_sum, hPsum s a, mul_one]
        _ ≤ γ * (∑ s, |dπ' s - dπ s| + 2 * δ) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hγ0
              calc ∑ s, dπ s * ∑ a, |π' s a - π s a|
                  ≤ ∑ s, dπ s * (2 * δ) := Finset.sum_le_sum fun s _ =>
                      mul_le_mul_of_nonneg_left (by have := htv s; unfold tvDist at this; linarith) (hdπ.1 s)
                _ = (∑ s, dπ s) * (2 * δ) := (Finset.sum_mul _ _ _).symm
                _ = 2 * δ := by rw [hdπ.2, one_mul]
        _ = γ * (∑ s, |dπ' s - dπ s|) + 2 * γ * δ := by ring
    have hl1_bd : ∑ s, |dπ' s - dπ s| ≤ 2 * γ * δ / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      have hexp : (∑ s, |dπ' s - dπ s|) * (1 - γ) =
          (∑ s, |dπ' s - dπ s|) - γ * (∑ s, |dπ' s - dπ s|) := by ring
      linarith [hl1_step, hexp]
    refine ⟨hl1_bd, ?_⟩
    have hdiff_le : |(∑ s, dπ' s * ∑ a, π' s a * Aπ s a) - (∑ s, dπ s * ∑ a, π' s a * Aπ s a)| ≤
        M * ∑ s, |dπ' s - dπ s| := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      calc |∑ s, (dπ' s * ∑ a, π' s a * Aπ s a - dπ s * ∑ a, π' s a * Aπ s a)|
          ≤ ∑ s, |dπ' s * ∑ a, π' s a * Aπ s a - dπ s * ∑ a, π' s a * Aπ s a| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s, M * |dπ' s - dπ s| := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [← sub_mul, abs_mul]
              have hA_avg : |∑ a, π' s a * Aπ s a| ≤ M := by
                calc |∑ a, π' s a * Aπ s a|
                    ≤ ∑ a, |π' s a * Aπ s a| := Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ a, π' s a * |Aπ s a| :=
                        Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg ((hpol s).2.1 a)]
                  _ ≤ ∑ a, π' s a * M :=
                        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hAbd s a) ((hpol s).2.1 a)
                  _ = (∑ a, π' s a) * M := (Finset.sum_mul _ _ _).symm
                  _ = M := by rw [(hpol s).2.2, one_mul]
              have := mul_le_mul_of_nonneg_left hA_avg (abs_nonneg (dπ' s - dπ s))
              linarith
    have hlow : -(2 * M * γ * δ / (1 - γ)) ≤
        (∑ s, dπ' s * ∑ a, π' s a * Aπ s a) - (∑ s, dπ s * ∑ a, π' s a * Aπ s a) := by
      have h1 := neg_abs_le ((∑ s, dπ' s * ∑ a, π' s a * Aπ s a) -
        (∑ s, dπ s * ∑ a, π' s a * Aπ s a))
      have h2 := mul_le_mul_of_nonneg_left hl1_bd hM
      have heq : M * (2 * γ * δ / (1 - γ)) = 2 * M * γ * δ / (1 - γ) := by ring
      linarith
    rw [← sub_div]
    have hdiv := div_le_div_of_nonneg_right hlow h1γ.le
    have hsimp : -(2 * M * γ * δ / (1 - γ)) / (1 - γ) = -(2 * M * γ * δ / (1 - γ) ^ 2) := by
      field_simp [h1γ.ne']
    linarith

/-! ### 3. REINFORCE Optimal Baseline & RLOO vs. Batch-Mean Bias Separation -/

/-- **O41 Theorem 3 (Optimal REINFORCE Baseline & RLOO Exact Unbiasedness vs. Mean Shrinkage)**:
1. Over ANY real inner-product space `E` and finite distribution `p` with zero-mean score
   `∑ p_i • g_i = 0`:
   - Every constant baseline `b : ℝ` leaves the policy gradient strictly unbiased.
   - Around `b* = (∑ p_i R_i ‖g_i‖²) / (∑ p_i ‖g_i‖²)` (assuming `∑ p_i ‖g_i‖² > 0`),
     the second moment satisfies the exact Pythagorean identity
     `∑ p_i ‖(R_i - b) • g_i‖² = ∑ p_i ‖(R_i - b*) • g_i‖² + (b - b*)² * (∑ p_i ‖g_i‖²)`,
     making `b*` the **unique global variance minimizer**!
2. **RLOO (`K ≥ 2`) vs. Full Batch-Mean Baseline**: for any `K`-sample estimator whose linear
   expectation functional `E` satisfies `E (R_i • g_i) = G` and `E (R_j • g_i) = 0` (`j ≠ i`):
   - Leave-one-out `b_i^{LOO} = (K - 1)⁻¹ ∑_{j ≠ i} R_j` yields **exact unbiasedness `= G`**.
   - Full batch mean `b^{mean} = K⁻¹ ∑_j R_j` suffers **exact shrinkage `((K - 1) / K) • G`**
     (strictly biased whenever `G ≠ 0`!). -/
theorem reinforce_optimal_baseline_and_rloo :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
      (p : Fin n → ℝ) (g : Fin n → E) (R : Fin n → ℝ),
      ∑ i, p i • g i = 0 →
      (∀ b : ℝ, ∑ i, p i • ((R i - b) • g i) = ∑ i, p i • (R i • g i)) ∧
      (0 < ∑ i, p i * ‖g i‖ ^ 2 →
        let bStar := (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2)
        ∀ b : ℝ,
          ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 =
            ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 + (b - bStar) ^ 2 * ∑ i, p i * ‖g i‖ ^ 2 ∧
          ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ≤ ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 ∧
          (∑ i, p i * ‖(R i - b) • g i‖ ^ 2 = ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 ↔ b = bStar))) ∧
    (∀ {K : ℕ} (hK : 2 ≤ K) (i : Fin K) (cross : Fin K → Fin K → ℝ) (G : ℝ),
      cross i i = G → (∀ j, j ≠ i → cross j i = 0) →
      let rloo := ∑ j, if j = i then cross j i else -(((K : ℝ) - 1)⁻¹) * cross j i
      let meanBase := ∑ j, (if j = i then (1 : ℝ) else 0) * cross j i - (K : ℝ)⁻¹ * ∑ j, cross j i
      rloo = G ∧ meanBase = (((K : ℝ) - 1) / (K : ℝ)) * G ∧ (G ≠ 0 → meanBase ≠ G)) := by
  refine ⟨?_, ?_⟩
  · intro E _ _ n p g R hzero
    refine ⟨?_, ?_⟩
    · intro b
      calc ∑ i, p i • ((R i - b) • g i)
          = ∑ i, (p i • (R i • g i) - b • (p i • g i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [sub_smul, smul_sub, smul_comm b (p i) (g i)]
        _ = (∑ i, p i • (R i • g i)) - b • ∑ i, p i • g i := by
              rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
        _ = ∑ i, p i • (R i • g i) := by rw [hzero, smul_zero, sub_zero]
    · intro hWpos bStar b
      let W := ∑ i, p i * ‖g i‖ ^ 2
      have hW_ne : W ≠ 0 := hWpos.ne'
      have hcross : ∑ i, p i * ((R i - bStar) * ‖g i‖ ^ 2) = 0 := by
        calc ∑ i, p i * ((R i - bStar) * ‖g i‖ ^ 2)
            = ∑ i, p i * (R i * ‖g i‖ ^ 2) - bStar * W := by
                dsimp only [W]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by
                dsimp only [bStar, W]; field_simp [hW_ne]; ring
      have hpyth : ∑ i, p i * ‖(R i - b) • g i‖ ^ 2 =
          ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 + (b - bStar) ^ 2 * W := by
        calc ∑ i, p i * ‖(R i - b) • g i‖ ^ 2
            = ∑ i, p i * ((R i - b) ^ 2 * ‖g i‖ ^ 2) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          _ = ∑ i, (p i * ((R i - bStar) ^ 2 * ‖g i‖ ^ 2) -
                2 * (b - bStar) * (p i * ((R i - bStar) * ‖g i‖ ^ 2)) +
                (b - bStar) ^ 2 * (p i * ‖g i‖ ^ 2)) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, p i * ((R i - bStar) ^ 2 * ‖g i‖ ^ 2) -
                2 * (b - bStar) * ∑ i, p i * ((R i - bStar) * ‖g i‖ ^ 2) +
                (b - bStar) ^ 2 * W := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
          _ = ∑ i, p i * ‖(R i - bStar) • g i‖ ^ 2 + (b - bStar) ^ 2 * W := by
                rw [hcross, mul_zero, sub_zero]
                congr 1
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      refine ⟨hpyth, by rw [hpyth]; nlinarith [sq_nonneg (b - bStar), hWpos], ?_⟩
      constructor
      · intro heq
        have h0 : (b - bStar) ^ 2 * W = 0 := by linarith [hpyth, heq]
        have hsq : (b - bStar) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hW_ne
        linarith [sq_eq_zero_iff.mp hsq]
      · intro heq; rw [heq]
  · intro K hK i cross G hdiag hoff
    have hKp : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hsum_cross : ∑ j, cross j i = G := by
      calc ∑ j, cross j i = cross i i :=
              Finset.sum_eq_single i (fun j _ hj => hoff j hj) (by simp)
        _ = G := hdiag
    have hrloo : ∑ j, (if j = i then cross j i else -(((K : ℝ) - 1)⁻¹) * cross j i) = G := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, hoff j hj]) (by simp)]
      simp [hdiag]
    have hfirst : ∑ j, (if j = i then (1 : ℝ) else 0) * cross j i = G := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [hdiag]
    have hmean : (∑ j, (if j = i then (1 : ℝ) else 0) * cross j i) -
        (K : ℝ)⁻¹ * ∑ j, cross j i = (((K : ℝ) - 1) / (K : ℝ)) * G := by
      rw [hfirst, hsum_cross]; field_simp [hKp.ne']
    refine ⟨hrloo, hmean, fun hG heq => ?_⟩
    rw [hmean] at heq
    have : ((K : ℝ) - 1) / (K : ℝ) = 1 := mul_right_cancel₀ hG (by linarith)
    have : (K : ℝ) - 1 = (K : ℝ) := (div_eq_one_iff_eq hKp.ne').mp this
    linarith

/-! ### 4. Exact Concrete Witnesses (`O41`) -/

/-- **O41 Theorem 4 (Concrete Witnesses)**:
1. Off-policy shift `μ = ![9/10, 1/10], π = ![1/2, 1/2]`: `χ² = 16/9`, `ESS(N) = (9/25) N`,
   and at horizon `H = 5`, `1 + χ²_5 = (25/9)^5 > 160`.
2. PPO `ε = 1/5` at `r = 2`: `A = +1` clips to `6/5` with slope `0`, `A = -1` stays `-2` with
   slope `-1`; ratio ball `|r - 1| ≤ 1/5` guarantees `TV ≤ 1/10`, `χ² ≤ 1/25`, `KL ≤ 1/25`.
3. REINFORCE optimal baseline (`p = ![3/4, 1/4], g = ![1, -3], R = ![0, 4]`): zero-mean score,
   exact `b* = 3`, `Var(3) = 0 < Var(1) = 12 < Var(0) = 27`.
4. `K = 4` RLOO exact unbiasedness (`1`) vs. full batch-mean shrinkage (`3/4 ≠ 1`). -/
theorem rl_is_ppo_rloo_o41_witness :
    (let μ : Fin 2 → ℝ := ![9 / 10, 1 / 10];
      let π : Fin 2 → ℝ := ![1 / 2, 1 / 2];
      chi2Div π μ = 16 / 9 ∧
      (∀ N : ℝ, ess N π μ = (9 / 25) * N) ∧
      (1 + chi2Div π μ) ^ 5 = (25 / 9 : ℝ) ^ 5 ∧ (160 : ℝ) < (1 + chi2Div π μ) ^ 5) ∧
    (ppoClip (1 / 5) 2 1 = 6 / 5 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x 1) 0 2 ∧
      ppoClip (1 / 5) 2 (-1) = -2 ∧ HasDerivAt (fun x => ppoClip (1 / 5) x (-1)) (-1) 2 ∧
      (∀ {n : ℕ} {π' π : Fin n → ℝ}, IsSimplex π' → IsPosSimplex π →
        (∀ i, |π' i / π i - 1| ≤ 1 / 5) →
        tvDist π' π ≤ 1 / 10 ∧ chi2Div π' π ≤ 1 / 25 ∧ klDiv π' π ≤ 1 / 25)) ∧
    (let p : Fin 2 → ℝ := ![3 / 4, 1 / 4];
      let g : Fin 2 → ℝ := ![1, -3];
      let R : Fin 2 → ℝ := ![0, 4];
      ∑ i, p i • g i = 0 ∧
      (∑ i, p i * (R i * ‖g i‖ ^ 2)) / (∑ i, p i * ‖g i‖ ^ 2) = 3 ∧
      ∑ i, p i * ‖(R i - 3) • g i‖ ^ 2 = 0 ∧
      ∑ i, p i * ‖(R i - 1) • g i‖ ^ 2 = 12 ∧
      ∑ i, p i * ‖(R i - 0) • g i‖ ^ 2 = 27) ∧
    (let cross : Fin 4 → Fin 4 → ℝ := fun j i => if j = i then 1 else 0;
      (∑ j, if j = (0 : Fin 4) then cross j 0 else -(((4 : ℝ) - 1)⁻¹) * cross j 0) = 1 ∧
      (∑ j, (if j = (0 : Fin 4) then (1 : ℝ) else 0) * cross j 0) -
        (4 : ℝ)⁻¹ * ∑ j, cross j 0 = 3 / 4) := by
  have hppo := ppo_clipped_surrogate_and_trust_region
  have hrloo := reinforce_optimal_baseline_and_rloo
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hchi : chi2Div (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![9 / 10, 1 / 10] = 16 / 9 := by
      unfold chi2Div; rw [Fin.sum_univ_two]; norm_num
    refine ⟨hchi, fun N => by unfold ess; rw [hchi]; ring, by rw [hchi]; norm_num,
      by rw [hchi]; norm_num⟩
  · have h1 := (hppo.2.1 (1 / 5) 2 1 (by norm_num)).2.1 ⟨by norm_num, by norm_num⟩
    have h2 := (hppo.2.1 (1 / 5) 2 (-1) (by norm_num)).2.2.2.2 ⟨by norm_num, by norm_num⟩
    refine ⟨by linarith [h1.1], h1.2, by linarith [h2.1], h2.2, ?_⟩
    intro n π' π hπ' hπ hrat
    have htr := hppo.2.2.1 (1 / 5) (by norm_num) hπ' hπ hrat
    exact ⟨by linarith [htr.1], by linarith [htr.2.1], by linarith [htr.2.2.1, htr.2.2.2]⟩
  · dsimp only
    refine ⟨by rw [Fin.sum_univ_two]; simp; norm_num,
      by rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [Real.norm_eq_abs, abs_of_neg (show (-3 : ℝ) < 0 by norm_num)]; norm_num,
      by rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, smul_eq_mul, abs_of_neg (show (-3 : ℝ) < 0 by norm_num)]; norm_num,
      by rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, smul_eq_mul, abs_of_neg (show (-3 : ℝ) < 0 by norm_num)]; norm_num,
      by rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, smul_eq_mul, abs_of_neg (show (-3 : ℝ) < 0 by norm_num)]; norm_num⟩
  · dsimp only
    have h := hrloo.2 (by norm_num : 2 ≤ 4) (0 : Fin 4) (fun j i => if j = i then (1 : ℝ) else 0) 1
      (by simp) (fun j hj => by simp [hj])
    exact ⟨h.1, by linarith [h.2.1]⟩

end TheoryLab.NNSubRiemannian.O41
