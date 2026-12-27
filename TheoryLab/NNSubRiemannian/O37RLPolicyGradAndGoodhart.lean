import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# O37 (`O-8` | Level-2 Frontier: RL Policy-Gradient, Trust-Region Monotonic Improvement & Reward Hacking):
# Exact Performance-Difference Lemma, KL-Mirror Symmetric Ascent & Goodhart Divergence

First module in the Level-2 RL / Post-Training / Preference Optimization frontier (`O-8`):

1. **`performance_difference_lemma`** (Kakade-Langford 2002):
   - For ANY finite state/action spaces `(S, A)`, discount `γ ∈ ℝ`, reward `r : S → A → ℝ`,
     transition kernel `P : S → A → S → ℝ`, initial distribution `μ : S → ℝ`, policy `π` with
     Bellman value `V_π`, and policy `π'` with discounted occupancy measure `d_{π'}`:
     - Exact identity `J(π') - J(π) = ∑ s, d_{π'} s * ∑ a, π' s a * A_π s a`
       where `A_π s a = Q_π s a - V_π s`.
   - Plus **`finite_horizon_performance_difference`**: explicit constructive `T`-step rollout
     version by induction on `T : ℕ` (no Bellman/occupancy existence assumptions needed!).

2. **`kl_mirror_policy_improvement`** (Exact Mirror-Descent / Softmax Policy Ascent):
   - For ANY finite action space `A`, strictly positive simplex policy `π : A → ℝ`, reward
     `r : A → ℝ`, and step size `η > 0`, let `π' a = π a * exp (η * r a) / Z`:
     - `π'` is a strictly positive probability distribution on `A`.
     - **Exact symmetric-KL equality**:
       `klDiv π' π + klDiv π π' = η * (𝔼_{π'}[r] - 𝔼_π[r])`.
     - Therefore `𝔼_{π'}[r] - 𝔼_π[r] = (1 / η) * (klDiv π' π + klDiv π π') ≥ 0`.
     - **Gibbs' inequality** (proved from scratch via `log x ≤ x - 1` with strict equality iff):
       `klDiv p q ≥ 0`, with `klDiv p q = 0 ↔ p = q`.
     - **Strict ascent iff**: `𝔼_{π'}[r] > 𝔼_π[r] ↔ ∃ a b : A, r a ≠ r b`.
     - **Donsker-Varadhan exact variational optimality**: for any simplex policy `q` and `β = 1/η`,
       `𝔼_q[r] - β * klDiv q π = β * log Z - β * klDiv q π' ≤ β * log Z`, uniquely attained at `π'`.

3. **`goodhart_reward_hacking_dichotomy`**:
   - For ANY finite action space `A`, strictly positive reference policy `π_ref`, true reward
     `r_true : A → ℝ`, and misspecified proxy reward `r_hat : A → ℝ`, let
     `π_β a = π_ref a * exp (r_hat a / β) / Z_β` be the unique KL-regularized RLHF optimum:
     - **Exact initial improvement slope (`u = 1/β`)**:
       `HasDerivAt (fun u => 𝔼_{q(u)}[r_true]) (Cov_{π_ref}(r_true, r_hat)) 0`!
       Hence whenever `Cov_{π_ref}(r_true, r_hat) > 0`, there EXISTS a finite threshold `β_* > 0`
       such that for ALL `β ≥ β_*`, `𝔼_{π_β}[r_true] > 𝔼_{π_ref}[r_true]`!
     - **Exact `β → 0⁺` Goodhart / Reward-Hacking collapse**:
       Whenever `r_hat` has a unique maximizer `aHat`, prove
       `Tendsto (fun β => 𝔼_{π_β}[r_true]) (nhdsWithin 0 (Set.Ioi 0)) (nhds (r_true aHat))`!
       Therefore, if `r_true aHat < 𝔼_{π_ref}[r_true]`, there EXISTS `β_0 > 0` such that for ALL
       `0 < β < β_0`, `𝔼_{π_β}[r_true] < 𝔼_{π_ref}[r_true]` (reward hacking strictly hurts the
       true objective compared to the untrained reference policy!).
     - **Combined non-monotonicity**: if `Cov_{π_ref}(r_true, r_hat) > 0` AND
       `r_true aHat < 𝔼_{π_ref}[r_true]`, RLHF strictly helps at large finite `β` and strictly
       collapses below baseline as `β → 0⁺`!

4. **`rl_goodhart_o37_witness`**:
   - Concrete 3-action witness (`π_ref = (1/3, 1/3, 1/3)`, `r_true = (3, 0, -1)`,
     `r_hat = (2, -2, 3)`):
     - Baseline `𝔼_{π_ref}[r_true] = 2/3`.
     - Exact positive covariance `Cov_{π_ref}(r_true, r_hat) = 1/3 > 0` → strictly beats `2/3`
       for all sufficiently large finite `β`!
     - Unique proxy maximizer `a = 2` has `r_true 2 = -1 < 2/3` → collapses to `-1` as `β → 0⁺`!
     - Explicit concrete KL penalty `β = 40` strictly improves true reward (`> 2/3`), while
       `β = 1/2` strictly degrades true reward (`< 2/3`)!
   - Concrete 2-action KL-mirror step witness (`π = (1/2, 1/2)`, `r = (0, 1)`, `η = 1`) locking
     exact symmetric-KL identity `klDiv π' π + klDiv π π' = 𝔼_{π'}[r] - 1/2 > 0`.
-/

namespace TheoryLab.NNSubRiemannian.O37

open BigOperators Filter Topology

variable {S A : Type*}

/-- KL divergence `∑ a, p a * log (p a / q a)` on a finite type `A`. -/
noncomputable def klDiv [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ a : A, p a * Real.log (p a / q a)

/-- Expected value `∑ a, p a * f a` on a finite type `A`. -/
def expect [Fintype A] (p f : A → ℝ) : ℝ :=
  ∑ a : A, p a * f a

/-- Softmax-tilted policy `p a * exp (u * r a) / Z(u)`. -/
noncomputable def tiltedZ [Fintype A] (p r : A → ℝ) (u : ℝ) : ℝ :=
  ∑ a : A, p a * Real.exp (u * r a)

noncomputable def tiltedPolicy [Fintype A] (p r : A → ℝ) (u : ℝ) (a : A) : ℝ :=
  p a * Real.exp (u * r a) / tiltedZ p r u

/-- Finite-horizon recursive policy value function `V_π^{(T)}(s)`. -/
def finiteValue [Fintype S] [Fintype A] (r : S → A → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) (γ : ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | T + 1, s => ∑ a : A, π s a * (r s a + γ * ∑ s' : S, P s a s' * finiteValue r P π γ T s')

/-- Finite-horizon state distribution `d_{π'}^{(t)}(s)` at step `t`. -/
def stateDist [Fintype S] [Fintype A] (μ : S → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) : ℕ → S → ℝ
  | 0, s => μ s
  | t + 1, s' => ∑ s : S, stateDist μ P π t s * ∑ a : A, π s a * P s a s'

/-! ### Theorem 1: Exact Performance-Difference Lemma (Infinite-Horizon & Finite-Horizon) -/

/-- Exact discounted tabular Performance-Difference Lemma (Kakade-Langford 2002):
for any Bellman value function `V` of policy `π` and any discounted occupancy measure `d`
of policy `π'`, `J(π') - J(π) = ∑ s, d s * ∑ a, π' s a * A_π(s, a)`. -/
theorem performance_difference_lemma [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (_π π' : S → A → ℝ) (γ : ℝ)
    (V d : S → ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1)
    (hocc : ∀ s', d s' = μ s' + γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') :
    let Q : S → A → ℝ := fun s a => r s a + γ * ∑ s' : S, P s a s' * V s'
    let adv : S → A → ℝ := fun s a => Q s a - V s
    let J' : ℝ := ∑ s : S, d s * ∑ a : A, π' s a * r s a
    let J : ℝ := ∑ s : S, μ s * V s
    J' - J = ∑ s : S, d s * ∑ a : A, π' s a * adv s a := by
  intro Q adv J' J
  have h1 : ∑ s : S, d s * ∑ a : A, π' s a * adv s a =
      J' + (∑ s : S, d s * ∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')) -
      ∑ s : S, d s * V s := by
    dsimp only [J', adv, Q]
    have hinner : ∀ s : S,
        d s * ∑ a : A, π' s a * (r s a + γ * ∑ s' : S, P s a s' * V s' - V s) =
          d s * (∑ a : A, π' s a * r s a) +
          d s * (∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')) -
          d s * V s := by
      intro s
      have hsub : ∑ a : A, π' s a * (r s a + γ * ∑ s' : S, P s a s' * V s' - V s) =
          (∑ a : A, π' s a * r s a) +
          (∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')) -
          (∑ a : A, π' s a) * V s := by
        calc ∑ a : A, π' s a * (r s a + γ * ∑ s' : S, P s a s' * V s' - V s)
            = ∑ a : A, (π' s a * r s a +
                π' s a * (γ * ∑ s' : S, P s a s' * V s') - π' s a * V s) :=
              Finset.sum_congr rfl fun a _ => by ring
          _ = (∑ a : A, π' s a * r s a) +
              (∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')) -
              (∑ a : A, π' s a) * V s := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsub, hπ'_sum s, one_mul]; ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap : ∑ s : S, d s * ∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s') =
      ∑ s' : S, (γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') * V s' := by
    calc ∑ s : S, d s * ∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')
        = ∑ s : S, ∑ a : A, ∑ s' : S, γ * d s * π' s a * P s a s' * V s' := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ => by ring
      _ = ∑ s : S, ∑ s' : S, ∑ a : A, γ * d s * π' s a * P s a s' * V s' :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s' : S, ∑ s : S, ∑ a : A, γ * d s * π' s a * P s a s' * V s' := Finset.sum_comm
      _ = ∑ s' : S, (γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') * V s' := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hcancel : (∑ s' : S, (γ * ∑ s : S, d s * ∑ a : A, π' s a * P s a s') * V s') -
      ∑ s' : S, d s' * V s' = -J := by
    dsimp only [J]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hocc s']; ring
  linarith [h1, hswap, hcancel]

/-- Constructive finite-horizon Performance-Difference Lemma by induction on `T : ℕ`
(zero existence assumptions on value functions or occupancy measures). -/
theorem finite_horizon_performance_difference [Fintype S] [Fintype A]
    (r : S → A → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (π π' : S → A → ℝ) (γ : ℝ)
    (hπ'_sum : ∀ s, ∑ a : A, π' s a = 1) (T : ℕ) :
    (∑ s : S, μ s * finiteValue r P π' γ T s) - (∑ s : S, μ s * finiteValue r P π γ T s) =
      ∑ t ∈ Finset.range T, γ ^ t * ∑ s : S, stateDist μ P π' t s *
        ∑ a : A, π' s a *
          (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ (T - 1 - t) s') -
            finiteValue r P π γ (T - t) s) := by
  induction T generalizing μ with
  | zero => simp [finiteValue]
  | succ T ih =>
    let μ' : S → ℝ := fun s' => ∑ s : S, μ s * ∑ a : A, π' s a * P s a s'
    have hstep0 :
        (∑ s : S, μ s * finiteValue r P π' γ (T + 1) s) -
          (∑ s : S, μ s * finiteValue r P π γ (T + 1) s) =
        (∑ s : S, μ s * ∑ a : A, π' s a *
          (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ T s') -
            finiteValue r P π γ (T + 1) s)) +
        γ * ((∑ s' : S, μ' s' * finiteValue r P π' γ T s') -
          (∑ s' : S, μ' s' * finiteValue r P π γ T s')) := by
      have hswap : ∀ V : S → ℝ,
          ∑ s : S, μ s * ∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s') =
            γ * ∑ s' : S, μ' s' * V s' := by
        intro V
        calc ∑ s : S, μ s * ∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * V s')
            = ∑ s : S, ∑ a : A, ∑ s' : S, γ * μ s * π' s a * P s a s' * V s' := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ => by ring
          _ = ∑ s' : S, ∑ s : S, ∑ a : A, γ * μ s * π' s a * P s a s' * V s' := by
              rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
          _ = γ * ∑ s' : S, μ' s' * V s' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s' _ => ?_
              dsimp only [μ']
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => by ring
      have hexp' : ∑ s : S, μ s * finiteValue r P π' γ (T + 1) s =
          (∑ s : S, μ s * ∑ a : A, π' s a * r s a) +
          γ * ∑ s' : S, μ' s' * finiteValue r P π' γ T s' := by
        rw [← hswap (finiteValue r P π' γ T), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [finiteValue, ← mul_add, ← Finset.sum_add_distrib]
      have hterm0 : ∑ s : S, μ s * ∑ a : A, π' s a *
          (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ T s') -
            finiteValue r P π γ (T + 1) s) =
          (∑ s : S, μ s * ∑ a : A, π' s a * r s a) +
          γ * (∑ s' : S, μ' s' * finiteValue r P π γ T s') -
          ∑ s : S, μ s * finiteValue r P π γ (T + 1) s := by
        rw [← hswap (finiteValue r P π γ T), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hsub : ∑ a : A, π' s a *
            (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ T s') -
              finiteValue r P π γ (T + 1) s) =
            (∑ a : A, π' s a * r s a) +
            (∑ a : A, π' s a * (γ * ∑ s' : S, P s a s' * finiteValue r P π γ T s')) -
            (∑ a : A, π' s a) * finiteValue r P π γ (T + 1) s := by
          calc ∑ a : A, π' s a *
                (r s a + γ * (∑ s' : S, P s a s' * finiteValue r P π γ T s') -
                  finiteValue r P π γ (T + 1) s)
              = ∑ a : A, (π' s a * r s a +
                  π' s a * (γ * ∑ s' : S, P s a s' * finiteValue r P π γ T s') -
                  π' s a * finiteValue r P π γ (T + 1) s) :=
                Finset.sum_congr rfl fun a _ => by ring
            _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [hsub, hπ'_sum s, one_mul]; ring
      linarith [hexp', hterm0]
    have hdist_shift : ∀ t : ℕ, stateDist μ' P π' t = stateDist μ P π' (t + 1) := by
      intro t; induction t with
      | zero => rfl
      | succ t iht => funext s'; simp only [stateDist, iht]
    rw [hstep0, ih μ', Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero, stateDist]
    rw [add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hdist_shift t, show T - 1 - t = T - (t + 1) by omega,
      show T - t = T + 1 - (t + 1) by omega, pow_succ', mul_assoc]
    rfl

/-! ### Theorem 2: Exact Gibbs' Inequality, KL-Mirror Symmetric Ascent & Donsker-Varadhan -/

lemma klDiv_nonneg_and_eq_zero_iff [Fintype A] (p q : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hpsum : ∑ a : A, p a = 1) (hqsum : ∑ a : A, q a = 1) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q) := by
  have hterm : ∀ a : A, p a - q a ≤ p a * Real.log (p a / q a) := by
    intro a
    by_cases hpa : p a = 0
    · simp only [hpa, zero_mul, zero_sub]; linarith [hq a]
    · have hpos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq a) hpos)
      have hneg : Real.log (q a / p a) = -Real.log (p a / q a) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hcancel : p a * (q a / p a - 1) = q a - p a := by field_simp [hpos.ne']
      linarith
  have hge : 0 ≤ klDiv p q := by
    calc (0 : ℝ) = (∑ a : A, p a) - ∑ a : A, q a := by rw [hpsum, hqsum, sub_self]
      _ = ∑ a : A, (p a - q a) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ a : A, p a * Real.log (p a / q a) := Finset.sum_le_sum fun a _ => hterm a
  refine ⟨hge, ?_, fun heq => ?_⟩
  · intro hkl0
    have hdiff0 : ∑ a : A, (p a * Real.log (p a / q a) - (p a - q a)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpsum, hqsum, sub_self, sub_zero]
      exact hkl0
    ext a
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.mpr (hterm b)).mp hdiff0
      a (Finset.mem_univ a)
    by_cases hpa : p a = 0
    · simp only [hpa, zero_mul, zero_sub, sub_neg_eq_add, zero_add] at ha0
      linarith [hq a]
    · have hpos : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hpa)
      have hratio : q a / p a = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos (div_pos (hq a) hpos) hne
        have hneg : Real.log (q a / p a) = -Real.log (p a / q a) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg] at hlt
        have hmul := mul_lt_mul_of_pos_left hlt hpos
        have hcancel : p a * (q a / p a - 1) = q a - p a := by field_simp [hpos.ne']
        linarith
      exact ((div_eq_one_iff_eq hpos.ne').mp hratio).symm
  · subst heq
    exact Finset.sum_eq_zero fun a _ => by
      by_cases hpa : p a = 0
      · simp [hpa]
      · simp [div_self hpa]

lemma tiltedZ_pos [Fintype A] [Nonempty A] (p r : A → ℝ) (hp : ∀ a, 0 < p a) (u : ℝ) :
    0 < tiltedZ p r u :=
  Finset.sum_pos (fun a _ => mul_pos (hp a) (Real.exp_pos _)) Finset.univ_nonempty

lemma tiltedPolicy_pos_and_sum [Fintype A] [Nonempty A] (p r : A → ℝ)
    (hp : ∀ a, 0 < p a) (u : ℝ) :
    (∀ a, 0 < tiltedPolicy p r u a) ∧ ∑ a : A, tiltedPolicy p r u a = 1 := by
  have hZ := tiltedZ_pos p r hp u
  refine ⟨fun a => div_pos (mul_pos (hp a) (Real.exp_pos _)) hZ, ?_⟩
  unfold tiltedPolicy
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

/-- Exact KL-mirror policy improvement (symmetric-KL equality, Gibbs strict ascent iff, and
Donsker-Varadhan exact variational optimality of the softmax-tilted update). -/
theorem kl_mirror_policy_improvement [Fintype A] [Nonempty A]
    (π r : A → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a : A, π a = 1) {η : ℝ} (hη : 0 < η) :
    let π' := tiltedPolicy π r η
    let Z := tiltedZ π r η
    (∀ a, 0 < π' a) ∧ (∑ a : A, π' a = 1) ∧
    klDiv π' π = η * expect π' r - Real.log Z ∧
    klDiv π π' = Real.log Z - η * expect π r ∧
    -- Exact symmetric-KL equality (log Z cancels!)
    klDiv π' π + klDiv π π' = η * (expect π' r - expect π r) ∧
    expect π' r - expect π r = (1 / η) * (klDiv π' π + klDiv π π') ∧
    expect π r ≤ expect π' r ∧
    (expect π r < expect π' r ↔ ∃ a b : A, r a ≠ r b) ∧
    -- Donsker-Varadhan exact variational optimality at β = 1/η
    (∀ q : A → ℝ, (∀ a, 0 ≤ q a) → (∑ a : A, q a = 1) →
      expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z - (1 / η) * klDiv q π' ∧
      expect q r - (1 / η) * klDiv q π ≤ (1 / η) * Real.log Z ∧
      (expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z ↔ q = π')) := by
  intro π' Z
  have hZ : 0 < Z := tiltedZ_pos π r hπ η
  obtain ⟨hπ'_pos, hπ'_sum⟩ := tiltedPolicy_pos_and_sum π r hπ η
  have hlog_ratio : ∀ a : A, Real.log (π' a / π a) = η * r a - Real.log Z := by
    intro a
    have heq : π' a / π a = Real.exp (η * r a) / Z := by
      dsimp only [π', tiltedPolicy, Z]; field_simp [(hπ a).ne', hZ.ne']
    rw [heq, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hkl_fwd : klDiv π' π = η * expect π' r - Real.log Z := by
    unfold klDiv expect
    calc ∑ a : A, π' a * Real.log (π' a / π a)
        = ∑ a : A, (η * (π' a * r a) - π' a * Real.log Z) :=
          Finset.sum_congr rfl fun a _ => by rw [hlog_ratio a]; ring
      _ = η * (∑ a : A, π' a * r a) - (∑ a : A, π' a) * Real.log Z := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = η * (∑ a : A, π' a * r a) - Real.log Z := by rw [hπ'_sum, one_mul]
  have hkl_bwd : klDiv π π' = Real.log Z - η * expect π r := by
    unfold klDiv expect
    calc ∑ a : A, π a * Real.log (π a / π' a)
        = ∑ a : A, (π a * Real.log Z - η * (π a * r a)) :=
          Finset.sum_congr rfl fun a _ => by
            have hneg : Real.log (π a / π' a) = -Real.log (π' a / π a) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg, hlog_ratio a]; ring
      _ = (∑ a : A, π a) * Real.log Z - η * (∑ a : A, π a * r a) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = Real.log Z - η * (∑ a : A, π a * r a) := by rw [hsum, one_mul]
  have hsym : klDiv π' π + klDiv π π' = η * (expect π' r - expect π r) := by linarith
  have hgain : expect π' r - expect π r = (1 / η) * (klDiv π' π + klDiv π π') := by
    field_simp [hη.ne']; linarith
  obtain ⟨hfwd_nn, hfwd_iff⟩ := klDiv_nonneg_and_eq_zero_iff π' π (fun a => (hπ'_pos a).le) hπ hπ'_sum hsum
  obtain ⟨hbwd_nn, _⟩ := klDiv_nonneg_and_eq_zero_iff π π' (fun a => (hπ a).le) hπ'_pos hsum hπ'_sum
  have hmono : expect π r ≤ expect π' r := by
    have : 0 ≤ (1 / η) * (klDiv π' π + klDiv π π') := mul_nonneg (by positivity) (by linarith)
    linarith
  have hstrict : expect π r < expect π' r ↔ ∃ a b : A, r a ≠ r b := by
    constructor
    · intro hlt
      by_contra hconst; push_neg at hconst
      have hne_eq : π' = π := by
        ext a
        have heqZ : Z = Real.exp (η * r a) := by
          dsimp only [Z, tiltedZ]
          calc ∑ b : A, π b * Real.exp (η * r b)
              = ∑ b : A, π b * Real.exp (η * r a) :=
                Finset.sum_congr rfl fun b _ => by rw [hconst b a]
            _ = (∑ b : A, π b) * Real.exp (η * r a) := (Finset.sum_mul _ _ _).symm
            _ = Real.exp (η * r a) := by rw [hsum, one_mul]
        dsimp only [π', tiltedPolicy]
        rw [show tiltedZ π r η = Z from rfl, heqZ, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
      rw [hne_eq] at hlt; exact lt_irrefl _ hlt
    · rintro ⟨a, b, hab⟩
      have hne : π' ≠ π := by
        intro heq
        have ha : Real.log (π' a / π a) = 0 := by rw [heq, div_self (hπ a).ne', Real.log_one]
        have hb : Real.log (π' b / π b) = 0 := by rw [heq, div_self (hπ b).ne', Real.log_one]
        rw [hlog_ratio a] at ha; rw [hlog_ratio b] at hb
        have : r a = r b := by nlinarith
        exact hab this
      have hpos_kl : 0 < klDiv π' π := lt_of_le_of_ne hfwd_nn fun h0 => hne (hfwd_iff.mp h0.symm)
      have : 0 < (1 / η) * (klDiv π' π + klDiv π π') := mul_pos (by positivity) (by linarith)
      linarith
  refine ⟨hπ'_pos, hπ'_sum, hkl_fwd, hkl_bwd, hsym, hgain, hmono, hstrict, ?_⟩
  intro q hq hqsum
  have hdv : expect q r - (1 / η) * klDiv q π = (1 / η) * Real.log Z - (1 / η) * klDiv q π' := by
    have hkl_diff : klDiv q π - klDiv q π' = η * expect q r - Real.log Z := by
      unfold klDiv expect
      rw [← Finset.sum_sub_distrib]
      calc ∑ a : A, (q a * Real.log (q a / π a) - q a * Real.log (q a / π' a))
          = ∑ a : A, (η * (q a * r a) - q a * Real.log Z) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hqa : q a = 0
            · simp [hqa]
            · have hqpos : 0 < q a := lt_of_le_of_ne (hq a) (Ne.symm hqa)
              have hdiv : Real.log (q a / π a) - Real.log (q a / π' a) =
                  Real.log (π' a / π a) := by
                rw [← Real.log_div (div_pos hqpos (hπ a)).ne' (div_pos hqpos (hπ'_pos a)).ne']
                congr 1; change q a / π a / (q a / tiltedPolicy π r η a) = tiltedPolicy π r η a / π a
                field_simp [hqpos.ne', (hπ a).ne', (hπ'_pos a).ne']
              calc q a * Real.log (q a / π a) - q a * Real.log (q a / π' a)
                  = q a * (Real.log (q a / π a) - Real.log (q a / π' a)) := by ring
                _ = q a * (η * r a - Real.log Z) := by rw [hdiv, hlog_ratio a]
                _ = η * (q a * r a) - q a * Real.log Z := by ring
        _ = η * (∑ a : A, q a * r a) - (∑ a : A, q a) * Real.log Z := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = η * (∑ a : A, q a * r a) - Real.log Z := by rw [hqsum, one_mul]
    field_simp [hη.ne']; linarith
  obtain ⟨hq_nn, hq_iff⟩ := klDiv_nonneg_and_eq_zero_iff q π' hq hπ'_pos hqsum hπ'_sum
  refine ⟨hdv, by linarith [mul_nonneg (show 0 ≤ 1 / η by positivity) hq_nn], ?_⟩
  constructor
  · intro heq
    have h0 : (1 / η) * klDiv q π' = 0 := by linarith
    exact hq_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
  · intro heq
    have h0 : klDiv q π' = 0 := hq_iff.mpr heq
    rw [h0, mul_zero, sub_zero] at hdv
    exact hdv

/-! ### Theorem 3: Exact Goodhart / Reward-Hacking Dichotomy under KL-Regularized RLHF -/

/-- Exact Goodhart / reward-hacking dichotomy under KL-regularized RLHF `π_β ∝ π_ref exp(r_hat/β)`:
1. Initial slope in inverse penalty `u = 1/β` equals `Cov_{π_ref}(r_true, r_hat)`, so positive
   covariance guarantees strict true-reward improvement over `π_ref` for all `β ≥ β_*`.
2. As `β → 0⁺`, `𝔼_{π_β}[r_true] → r_true aHat` for the unique proxy maximizer `aHat`, so if
   `r_true aHat < 𝔼_{π_ref}[r_true]`, over-optimization (`0 < β < β_0`) strictly degrades true
   reward below the baseline! -/
theorem goodhart_reward_hacking_dichotomy [Fintype A] [Nonempty A]
    (πRef rTrue rHat : A → ℝ) (hπ : ∀ a, 0 < πRef a) (hsum : ∑ a : A, πRef a = 1) :
    let baseT := expect πRef rTrue
    let baseH := expect πRef rHat
    let cov := expect πRef (fun a => (rTrue a - baseT) * (rHat a - baseH))
    -- (a) Exact initial derivative at u = 0 equals Cov_{π_ref}(r_true, r_hat)
    HasDerivAt (fun u : ℝ => expect (tiltedPolicy πRef rHat u) rTrue) cov 0 ∧
    -- (b) Positive covariance guarantees strict improvement for all sufficiently large β
    (0 < cov → ∃ βStar > 0, ∀ β ≥ βStar,
      baseT < expect (tiltedPolicy πRef rHat (1 / β)) rTrue) ∧
    -- (c) Unique proxy argmax collapse as β → 0⁺ (Goodhart inversion)
    (∀ aHat : A, (∀ a : A, a ≠ aHat → rHat a < rHat aHat) →
      Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rTrue aHat)) ∧
      (rTrue aHat < baseT → ∃ β0 > 0, ∀ β ∈ Set.Ioo 0 β0,
        expect (tiltedPolicy πRef rHat (1 / β)) rTrue < baseT)) := by
  intro baseT baseH cov
  have hZ0 : tiltedZ πRef rHat 0 = 1 := by
    unfold tiltedZ; simpa using hsum
  have hN0 : ∑ a : A, πRef a * Real.exp (0 * rHat a) * rTrue a = baseT := by
    unfold baseT expect; simp
  have hZd : HasDerivAt (tiltedZ πRef rHat) baseH 0 := by
    have hterm : ∀ a ∈ (Finset.univ : Finset A),
        HasDerivAt (fun u : ℝ => πRef a * Real.exp (u * rHat a)) (πRef a * rHat a) 0 := by
      intro a _
      have hlin : HasDerivAt (fun u : ℝ => u * rHat a) (rHat a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (rHat a)
      have he := (Real.hasDerivAt_exp (0 * rHat a)).comp (0 : ℝ) hlin
      simpa using he.const_mul (πRef a)
    convert HasDerivAt.sum hterm using 1
    funext u; simp [tiltedZ]
  have hNd : HasDerivAt (fun u : ℝ => ∑ a : A, πRef a * Real.exp (u * rHat a) * rTrue a)
      (∑ a : A, πRef a * rHat a * rTrue a) 0 := by
    have hterm : ∀ a ∈ (Finset.univ : Finset A),
        HasDerivAt (fun u : ℝ => πRef a * Real.exp (u * rHat a) * rTrue a)
          (πRef a * rHat a * rTrue a) 0 := by
      intro a _
      have hlin : HasDerivAt (fun u : ℝ => u * rHat a) (rHat a) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (rHat a)
      have he := (Real.hasDerivAt_exp (0 * rHat a)).comp (0 : ℝ) hlin
      simpa [mul_assoc] using (he.const_mul (πRef a)).mul_const (rTrue a)
    convert HasDerivAt.sum hterm using 1
    funext u; simp
  have hcov_eq : (∑ a : A, πRef a * rHat a * rTrue a) - baseT * baseH = cov := by
    unfold cov expect
    have hpt : ∀ a : A, πRef a * ((rTrue a - baseT) * (rHat a - baseH)) =
        πRef a * rHat a * rTrue a - baseH * (πRef a * rTrue a) -
        baseT * (πRef a * rHat a) + (baseT * baseH) * πRef a := fun a => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    change _ = (∑ a : A, πRef a * rHat a * rTrue a) - baseH * baseT - baseT * baseH +
      baseT * baseH * 1
    ring
  have hderiv : HasDerivAt (fun u : ℝ => expect (tiltedPolicy πRef rHat u) rTrue) cov 0 := by
    have hq := hNd.div hZd (by rw [hZ0]; exact one_ne_zero)
    have hfn : (fun u : ℝ => expect (tiltedPolicy πRef rHat u) rTrue) =
        fun u : ℝ => (∑ a : A, πRef a * Real.exp (u * rHat a) * rTrue a) /
          tiltedZ πRef rHat u := by
      funext u; unfold expect tiltedPolicy
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hfn]
    convert hq using 1
    rw [hZ0, hN0]; linarith [hcov_eq]
  refine ⟨hderiv, ?_, ?_⟩
  · intro hcov_pos
    have hslope := hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < u⁻¹ • (expect (tiltedPolicy πRef rHat (0 + u)) rTrue -
          expect (tiltedPolicy πRef rHat 0) rTrue) :=
      hslope.eventually (Ioi_mem_nhds hcov_pos)
    have hval0 : expect (tiltedPolicy πRef rHat 0) rTrue = baseT := by
      unfold expect tiltedPolicy; rw [hZ0]; simp [baseT, expect]
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
    refine ⟨2 / δ, by positivity, fun β hβ => ?_⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
    have hu_pos : 0 < 1 / β := by positivity
    have hu_lt : 1 / β < δ := by
      have : 2 / δ ≤ β := hβ
      rw [div_lt_iff₀ hβ_pos]
      have : 2 ≤ β * δ := (div_le_iff₀ hδ).mp this
      linarith
    have hpos := hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact hu_lt,
      hu_pos⟩
    simp only [zero_add, hval0, smul_eq_mul] at hpos
    have : 0 < expect (tiltedPolicy πRef rHat (1 / β)) rTrue - baseT :=
      pos_of_mul_pos_right hpos (inv_pos.mpr hu_pos).le
    linarith
  · intro aHat huniq
    have hlim : Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (rTrue aHat)) := by
      have hterm_shift : ∀ (β : ℝ) (a : A),
          πRef a * Real.exp ((1 / β) * rHat a) * Real.exp (-((1 / β) * rHat aHat)) =
            πRef a * Real.exp ((rHat a - rHat aHat) / β) := fun β a => by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have heq_fn : ∀ β : ℝ,
          expect (tiltedPolicy πRef rHat (1 / β)) rTrue =
            (∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β) * rTrue a) /
            (∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β)) := by
        intro β
        set c := Real.exp (-((1 / β) * rHat aHat))
        have hc_ne : c ≠ 0 := (Real.exp_pos _).ne'
        unfold expect tiltedPolicy tiltedZ
        rw [Finset.sum_div]
        have hnum : ∑ a : A, πRef a * Real.exp ((1 / β) * rHat a) * rTrue a * c =
            ∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β) * rTrue a :=
          Finset.sum_congr rfl fun a _ => by
            calc πRef a * Real.exp ((1 / β) * rHat a) * rTrue a * c
                = (πRef a * Real.exp ((1 / β) * rHat a) * c) * rTrue a := by ring
              _ = πRef a * Real.exp ((rHat a - rHat aHat) / β) * rTrue a := by
                  rw [hterm_shift β a]
        have hden : (∑ a : A, πRef a * Real.exp ((1 / β) * rHat a)) * c =
            ∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => hterm_shift β a
        calc ∑ a : A, πRef a * Real.exp ((1 / β) * rHat a) /
              (∑ b : A, πRef b * Real.exp ((1 / β) * rHat b)) * rTrue a
            = (∑ a : A, πRef a * Real.exp ((1 / β) * rHat a) * rTrue a) /
              (∑ b : A, πRef b * Real.exp ((1 / β) * rHat b)) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = ((∑ a : A, πRef a * Real.exp ((1 / β) * rHat a) * rTrue a) * c) /
              ((∑ b : A, πRef b * Real.exp ((1 / β) * rHat b)) * c) :=
              (mul_div_mul_right _ _ hc_ne).symm
          _ = _ := by rw [Finset.sum_mul, hnum, hden, Finset.sum_div]
      classical
      have hterm_lim : ∀ a : A,
          Tendsto (fun β : ℝ => πRef a * Real.exp ((rHat a - rHat aHat) / β))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (if a = aHat then πRef aHat else 0)) := by
        intro a
        by_cases ha : a = aHat
        · subst ha; simp only [↓reduceIte, sub_self, zero_div, Real.exp_zero, mul_one]
          exact tendsto_const_nhds
        · simp only [ha, ↓reduceIte]
          have hneg : rHat a - rHat aHat < 0 := sub_neg.mpr (huniq a ha)
          have hdiv : Tendsto (fun β : ℝ => (rHat a - rHat aHat) / β)
              (nhdsWithin 0 (Set.Ioi 0)) atBot := by
            have hmul := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hneg
            simpa [div_eq_mul_inv] using hmul
          have hexp : Tendsto (fun β : ℝ => Real.exp ((rHat a - rHat aHat) / β))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := Real.tendsto_exp_atBot.comp hdiv
          simpa using hexp.const_mul (πRef a)
      have hnum_lim : Tendsto
          (fun β : ℝ => ∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β) * rTrue a)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (πRef aHat * rTrue aHat)) := by
        have := tendsto_finset_sum Finset.univ fun a _ => (hterm_lim a).mul_const (rTrue a)
        simpa using this
      have hden_lim : Tendsto
          (fun β : ℝ => ∑ a : A, πRef a * Real.exp ((rHat a - rHat aHat) / β))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (πRef aHat)) := by
        simpa using tendsto_finset_sum Finset.univ fun a _ => hterm_lim a
      have hquot := hnum_lim.div hden_lim (hπ aHat).ne'
      rw [mul_div_cancel_left₀ _ (hπ aHat).ne'] at hquot
      simpa only [heq_fn] using hquot
    refine ⟨hlim, fun hlt => ?_⟩
    have hev := hlim.eventually (Iio_mem_nhds hlt)
    rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
    exact ⟨δ, hδ, fun β hβ =>
      hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ.1]; exact hβ.2, hβ.1⟩⟩

/-! ### Theorem 4: Concrete 3-Action Goodhart Inversion & 2-Action KL-Mirror Witnesses -/

/-- Concrete 3-action RLHF Goodhart witness (`π_ref = (1/3,1/3,1/3)`, `r_true = (3,0,-1)`,
`r_hat = (2,-2,3)`) proving strict improvement over baseline `2/3` at finite `β = 40`, exact
positive initial slope `Cov = 1/3`, and strict collapse below baseline (`→ -1`) at `β = 1/2`
and `β → 0⁺`; plus a concrete 2-action KL-mirror step witness. -/
theorem rl_goodhart_o37_witness :
    let πRef : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let rTrue : Fin 3 → ℝ := ![3, 0, -1]
    let rHat : Fin 3 → ℝ := ![2, -2, 3]
    expect πRef rTrue = 2 / 3 ∧
    expect πRef (fun a => (rTrue a - 2 / 3) * (rHat a - 1)) = 1 / 3 ∧
    Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) ∧
    2 / 3 < expect (tiltedPolicy πRef rHat (1 / 40)) rTrue ∧
    expect (tiltedPolicy πRef rHat 2) rTrue < 2 / 3 ∧
    (let π2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let r2 : Fin 2 → ℝ := ![0, 1]
     let π2' := tiltedPolicy π2 r2 1
     klDiv π2' π2 + klDiv π2 π2' = expect π2' r2 - 1 / 2 ∧
     1 / 2 < expect π2' r2) := by
  intro πRef rTrue rHat
  have hπ : ∀ a : Fin 3, 0 < πRef a := fun a => by fin_cases a <;> simp [πRef]
  have hsum : ∑ a : Fin 3, πRef a = 1 := by simp [Fin.sum_univ_three, πRef]; norm_num
  have hbaseT : expect πRef rTrue = 2 / 3 := by
    simp [expect, Fin.sum_univ_three, πRef, rTrue]; norm_num
  have hbaseH : expect πRef rHat = 1 := by
    simp [expect, Fin.sum_univ_three, πRef, rHat]
  have hcov : expect πRef (fun a => (rTrue a - 2 / 3) * (rHat a - 1)) = 1 / 3 := by
    simp [expect, Fin.sum_univ_three, πRef, rTrue, rHat]; norm_num
  have hT3 := goodhart_reward_hacking_dichotomy πRef rTrue rHat hπ hsum
  have hlim : Tendsto (fun β : ℝ => expect (tiltedPolicy πRef rHat (1 / β)) rTrue)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
    have := (hT3.2.2 2 (fun a ha => by fin_cases a <;> simp [rHat] at ha ⊢ <;> norm_num)).1
    simpa [rTrue] using this
  -- Concrete β = 40 strictly beats 2/3 using 1 + x ≤ exp x
  have hβ40 : 2 / 3 < expect (tiltedPolicy πRef rHat (1 / 40)) rTrue := by
    have hZ : 0 < tiltedZ πRef rHat (1 / 40) := tiltedZ_pos πRef rHat hπ (1 / 40)
    have hiff : 2 / 3 < expect (tiltedPolicy πRef rHat (1 / 40)) rTrue ↔
        0 < (7 / 3 : ℝ) * Real.exp (1 / 20) - (2 / 3) * Real.exp (-1 / 20) -
          (5 / 3) * Real.exp (3 / 40) := by
      have hrew : expect (tiltedPolicy πRef rHat (1 / 40)) rTrue =
          (∑ a : Fin 3, πRef a * Real.exp (1 / 40 * rHat a) * rTrue a) /
          tiltedZ πRef rHat (1 / 40) := by
        unfold expect tiltedPolicy; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hrew, lt_div_iff₀ hZ]
      unfold tiltedZ
      simp only [Fin.sum_univ_three, πRef, rTrue, rHat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have he1 : (1 / 40 : ℝ) * 2 = 1 / 20 := by norm_num
      have he2 : (1 / 40 : ℝ) * -2 = -1 / 20 := by norm_num
      have he3 : (1 / 40 : ℝ) * 3 = 3 / 40 := by norm_num
      rw [he1, he2, he3]; constructor <;> intro h <;> linarith
    rw [hiff]
    have hlo1 : (21 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
      linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
    have hhi2 : Real.exp (-1 / 20) ≤ 20 / 21 := by
      have hm : Real.exp (-1 / 20) * Real.exp (1 / 20) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-1 / 20 : ℝ)]
    have hhi3 : Real.exp (3 / 40) ≤ 40 / 37 := by
      have h1 : (37 / 40 : ℝ) ≤ Real.exp (-3 / 40) := by
        linarith [Real.add_one_le_exp (-3 / 40 : ℝ)]
      have hm : Real.exp (3 / 40) * Real.exp (-3 / 40) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (3 / 40 : ℝ)]
    linarith
  -- Concrete β = 1/2 (u = 2) strictly falls below 2/3
  have hβhalf : expect (tiltedPolicy πRef rHat 2) rTrue < 2 / 3 := by
    have hZ : 0 < tiltedZ πRef rHat 2 := tiltedZ_pos πRef rHat hπ 2
    have hiff : expect (tiltedPolicy πRef rHat 2) rTrue < 2 / 3 ↔
        (7 / 3 : ℝ) * Real.exp 4 < (2 / 3) * Real.exp (-4) + (5 / 3) * Real.exp 6 := by
      have hrew : expect (tiltedPolicy πRef rHat 2) rTrue =
          (∑ a : Fin 3, πRef a * Real.exp (2 * rHat a) * rTrue a) /
          tiltedZ πRef rHat 2 := by
        unfold expect tiltedPolicy; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [hrew, div_lt_iff₀ hZ]
      unfold tiltedZ
      simp only [Fin.sum_univ_three, πRef, rTrue, rHat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have he1 : (2 : ℝ) * 2 = 4 := by norm_num
      have he2 : (2 : ℝ) * -2 = -4 := by norm_num
      have he3 : (2 : ℝ) * 3 = 6 := by norm_num
      rw [he1, he2, he3]; constructor <;> intro h <;> linarith
    rw [hiff]
    have he2_gt : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have he6_eq : Real.exp 6 = Real.exp 2 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    have hpos4 : 0 < Real.exp 4 := Real.exp_pos 4
    have hposm4 : 0 < Real.exp (-4) := Real.exp_pos (-4)
    nlinarith [he2_gt, he6_eq, hpos4, hposm4]
  refine ⟨hbaseT, hcov, hlim, hβ40, hβhalf, ?_⟩
  intro π2 r2 π2'
  have hπ2 : ∀ a : Fin 2, 0 < π2 a := fun a => by fin_cases a <;> simp [π2]
  have hsum2 : ∑ a : Fin 2, π2 a = 1 := by simp [Fin.sum_univ_two, π2]; norm_num
  have hexp2 : expect π2 r2 = 1 / 2 := by simp [expect, Fin.sum_univ_two, π2, r2]
  have hT2 := kl_mirror_policy_improvement π2 r2 hπ2 hsum2 one_pos
  exact ⟨by simpa [hexp2] using hT2.2.2.2.2.1,
    by rw [← hexp2]; exact hT2.2.2.2.2.2.2.2.1.mpr ⟨0, 1, by simp [r2]⟩⟩

end TheoryLab.NNSubRiemannian.O37
