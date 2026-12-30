import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE
import TheoryLab.NNSubRiemannian.A40CoupledMoEJointTraining
import TheoryLab.Support.BooleanFourierHypercontractivityAndArrow

/-!
# A42 (`A-5` | `A07 × A40`): Multi-Token Input-Dependent Soft-Mixture MoE
# & Data-Dependent Selective-SSM (Mamba) Copy-With-Distractors Training Trajectories

Closes both remaining open gaps in `FRAMEWORK.md` **`A-5`** (*"open: multi-token weighted-sum
`∑ p_e(x) w_e x` MoE & data-dependent selective-SSM training trajectories"*):

1. **General Multi-Token Input-Dependent Soft-Mixture MoE (`N, E, d`)**
   (`mtMoeProb`, `mtMoePred`, `mtMoeAvgLoad`, `mtMoeTaskLoss`, `mtMoeBatchAuxLoss`,
   `mtMoeAvgLoad_simplex`, `mtMoeBatchAuxLoss_bounds`, `hasDerivAt_mtMoeTaskLoss_expert`,
   `hasDerivAt_mtMoeTaskLoss_router`, `hasDerivAt_mtMoeBatchAuxLoss_router`):
   - Reuses `A07.moeRouter` & `A07.moeAuxLoss` directly on token-dependent logits `⟨R e, x i⟩`
     and batch-averaged load `p̄_e = (1/N) ∑_i p_e(x_i)`.
2. **Dense-Linear vs. Input-Dependent 2-Expert MoE Task-Switching Separation (`y = c · s`)**
   (`dense_linear_task_switch_lower`, `moe2_task_switch_exact`, `hasDerivAt_moe2Loss`,
   `moe2_zero_wd_global_exp_conv`, `moe2_with_wd_hard_routing_emergence`):
   - Every linear model `w_s s + w_c c + b` suffers exact MSE `≥ 1/2` on `y = c · s` over `{±1}²`.
   - Input-dependent 2-expert MoE auto-balances `p̄ = (1/2, 1/2)`, `L_aux = 1` identically for ALL
     `β ∈ ℝ`, and reduces to `½ (tanh β · w - 1)²`.
   - Without WD (`lamW = 0`): global exponential convergence `0 ≤ r_t ≤ (1 - η tanh² β₀)^t r_0`.
   - With WD (`0 < lamW ≤ 1/4` on `w`, unregularized router `β`): permanent residual floor
     `r_t ≥ lamW / 4` drives **emergent hard routing** `p_0(+1) ≥ 1 - (e^{2 β₀} + η lamW t / 4)⁻¹ → 1`!
3. **Data-Dependent Selective-SSM (Mamba) vs. Stable LTI SSM Copy-With-Distractors**
   (`ltiCopyLoss_exact`, `lti_stable_copy_loss_lower`, `lti_unstable_sensitivity_blowup`,
   `selCopyLoss_exact`, `selState_bibo_stable`, `hasDerivAt_selCopyLoss`,
   `sel_ssm_gd_global_convergence`):
   - Every **stable** LTI SSM (`|a| ≤ 1`, arbitrary `b ∈ ℝ`, arbitrary `T ≥ 1`) collapses to
     `L_LTI(T, a, b) ≥ T / (T + 1)` over uniform `{±1}^{T+1}` signal+distractor sequences;
     meanwhile unstable `|a| > 1` with `b a^T = 1` suffers exponential sensitivity blowup `2 |a|^T`
     at horizon `2 T`.
   - Input-dependent gated recurrence `a(c) = σ(α c), b(c) = 1 - a(c)` stays strictly convex /
     BIBO-stable (`|h_T| ≤ 1`) for ALL `α ∈ ℝ`, has **strictly negative gradient for ALL `α ∈ ℝ`**
     (zero saddles, zero local minima!), and GD achieves exact tight `O(t^{-1/2})` convergence:
     `e^{2 α_t} ≥ e^{2 α₀} + η t / 8` and `L_sel(α_t) ≤ ((T + 1)² + 1) / √(e^{2 α₀} + η t / 8) → 0`!
4. **Quantitative Witness (`a42_mtmoe_and_selssm_witness`)**.
-/

open scoped BigOperators Classical
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A51

namespace TheoryLab.NNSubRiemannian.A42MoESSM

/-! ### Part 1: Multi-Token Input-Dependent Soft-Mixture MoE (`N, E, d`) -/

/-- Token-dependent softmax router probability `p_e(x_i) = softmax_e(⟨R e, x_i⟩)`. -/
noncomputable def mtMoeProb {N E d : ℕ} (R : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (i : Fin N) (e : Fin E) : ℝ :=
  moeRouter (fun e' => dotProduct (R e') (x i)) e

/-- Multi-token weighted-sum MoE prediction `f_i = ∑_e p_e(x_i) ⟨W e, x_i⟩`. -/
noncomputable def mtMoePred {N E d : ℕ} (R W : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (i : Fin N) : ℝ :=
  ∑ e : Fin E, mtMoeProb R x i e * dotProduct (W e) (x i)

/-- Batch-averaged expert routing load `p̄_e = (1/N) ∑_i p_e(x_i)`. -/
noncomputable def mtMoeAvgLoad {N E d : ℕ} (R : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (e : Fin E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, mtMoeProb R x i e

/-- Multi-token MSE task loss `(2N)⁻¹ ∑_i (f_i - y_i)²`. -/
noncomputable def mtMoeTaskLoss {N E d : ℕ} (R W : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) ^ 2

/-- Multi-token Switch batch load-balancing auxiliary loss `E ∑_e p̄_e²`. -/
noncomputable def mtMoeBatchAuxLoss {N E d : ℕ} (R : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) : ℝ :=
  moeAuxLoss (mtMoeAvgLoad R x) (mtMoeAvgLoad R x)

lemma mtMoeProb_pos {N E d : ℕ} (hE : 0 < E) (R : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (i : Fin N) (e : Fin E) :
    0 < mtMoeProb R x i e := by
  unfold mtMoeProb moeRouter
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hE⟩, Finset.mem_univ _⟩)

lemma mtMoeProb_sum_one {N E d : ℕ} (hE : 0 < E) (R : Fin E → Fin d → ℝ)
    (x : Fin N → Fin d → ℝ) (i : Fin N) :
    ∑ e : Fin E, mtMoeProb R x i e = 1 := by
  unfold mtMoeProb moeRouter
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hE⟩, Finset.mem_univ _⟩).ne'

/-- Batch-averaged routing load lies in the strict probability simplex. -/
lemma mtMoeAvgLoad_simplex {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    (∀ e : Fin E, 0 < mtMoeAvgLoad R x e) ∧ ∑ e : Fin E, mtMoeAvgLoad R x e = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun e => ?_, ?_⟩
  · unfold mtMoeAvgLoad
    exact mul_pos (by positivity)
      (Finset.sum_pos (fun i _ => mtMoeProb_pos hE R x i e) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  · unfold mtMoeAvgLoad
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [mtMoeProb_sum_one hE R x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN_pos.ne'

/-- Reusing `A07.moe_aux_loss_variance_and_bounds`: `1 ≤ L_aux(p̄) ≤ E`. -/
theorem mtMoeBatchAuxLoss_bounds {N E d : ℕ} (hN : 0 < N) (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) :
    1 ≤ mtMoeBatchAuxLoss R x ∧ mtMoeBatchAuxLoss R x ≤ (E : ℝ) := by
  obtain ⟨hpos, hsum⟩ := mtMoeAvgLoad_simplex hN hE R x
  have h := moe_aux_loss_variance_and_bounds hE (mtMoeAvgLoad R x) (fun e => (hpos e).le) hsum
  have hub : mtMoeBatchAuxLoss R x ≤ (E : ℝ) := by
    unfold mtMoeBatchAuxLoss moeAuxLoss
    have hle1 : ∀ e : Fin E, mtMoeAvgLoad R x e ≤ 1 := fun e => by
      have := Finset.single_le_sum (fun k _ => (hpos k).le) (Finset.mem_univ e)
      linarith [hsum]
    have hsum_le : ∑ e : Fin E, mtMoeAvgLoad R x e * mtMoeAvgLoad R x e ≤
        ∑ e : Fin E, mtMoeAvgLoad R x e :=
      Finset.sum_le_sum fun e _ => by nlinarith [hpos e, hle1 e]
    have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
    nlinarith [hsum_le, hsum, hE_nn]
  exact ⟨h.2.1, hub⟩

private lemma hasDerivAt_dot_update {d : ℕ} (w x : Fin d → ℝ) (k₀ : Fin d) :
    HasDerivAt (fun t : ℝ => dotProduct (Function.update w k₀ t) x) (x k₀) (w k₀) := by
  unfold dotProduct
  have hs : HasDerivAt (fun t : ℝ => ∑ k : Fin d, Function.update w k₀ t k * x k)
      (∑ k : Fin d, if k = k₀ then x k else 0) (w k₀) := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = k₀
    · subst hk; simpa using (hasDerivAt_id (w k)).mul_const (x k)
    · simpa [Function.update_of_ne hk, hk] using
        hasDerivAt_const (w k₀) (w k * x k)
  simpa using hs

private lemma hasDerivAt_moeRouter_coord {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) (e₀ e : Fin E) :
    HasDerivAt (fun t : ℝ => moeRouter (Function.update s e₀ t) e)
      (moeRouter s e * ((if e = e₀ then 1 else 0) - moeRouter s e₀)) (s e₀) := by
  have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hnum : HasDerivAt (fun t : ℝ => Real.exp (Function.update s e₀ t e))
      (if e = e₀ then Real.exp (s e₀) else 0) (s e₀) := by
    by_cases he : e = e₀
    · subst he; simpa using Real.hasDerivAt_exp (s e)
    · simpa [Function.update_of_ne he, he] using hasDerivAt_const (s e₀) (Real.exp (s e))
  have hden : HasDerivAt (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e₀ t k))
      (Real.exp (s e₀)) (s e₀) := by
    have hs : HasDerivAt (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e₀ t k))
        (∑ k : Fin E, if k = e₀ then Real.exp (s e₀) else 0) (s e₀) := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      by_cases hk : k = e₀
      · subst hk; simpa using Real.hasDerivAt_exp (s k)
      · simpa [Function.update_of_ne hk, hk] using hasDerivAt_const (s e₀) (Real.exp (s k))
    simpa using hs
  have hZ_ne : ∑ k : Fin E, Real.exp (Function.update s e₀ (s e₀) k) ≠ 0 := by
    simpa only [Function.update_eq_self] using hZ_pos.ne'
  have hdiv := hnum.div hden hZ_ne
  refine hdiv.congr_deriv ?_
  dsimp only [moeRouter]
  by_cases he : e = e₀
  · subst he; simp; field_simp [hZ_pos.ne']
  · simp [he]; field_simp [hZ_pos.ne']

/-- Exact entrywise expert gradient `∂_{W_{e₀, k₀}} L_task = N⁻¹ ∑_i r_i p_{i,e₀} x_{i,k₀}`. -/
theorem hasDerivAt_mtMoeTaskLoss_expert {N E d : ℕ}
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀)
      (W e₀ k₀) := by
  have hpred : ∀ i : Fin N,
      HasDerivAt
        (fun t : ℝ => mtMoePred R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x i - y i)
        (mtMoeProb R x i e₀ * x i k₀) (W e₀ k₀) := fun i => by
    have hs : HasDerivAt
        (fun t : ℝ => ∑ e : Fin E,
          mtMoeProb R x i e * dotProduct (Function.update W e₀ (Function.update (W e₀) k₀ t) e) (x i))
        (∑ e : Fin E, if e = e₀ then mtMoeProb R x i e₀ * x i k₀ else 0) (W e₀ k₀) := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      by_cases he : e = e₀
      · subst he
        simpa using (hasDerivAt_dot_update (W e) (x i) k₀).const_mul (mtMoeProb R x i e)
      · simpa [Function.update_of_ne he, he] using
          hasDerivAt_const (W e₀ k₀) (mtMoeProb R x i e * dotProduct (W e) (x i))
    simpa [mtMoePred] using hs.sub_const (y i)
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin N,
        (mtMoePred R (Function.update W e₀ (Function.update (W e₀) k₀ t)) x i - y i) ^ 2)
      (∑ i : Fin N, 2 * (mtMoePred R W x i - y i) * (mtMoeProb R x i e₀ * x i k₀))
      (W e₀ k₀) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hsq := (hpred i).pow 2
    have hupd : Function.update W e₀ (Function.update (W e₀) k₀ (W e₀ k₀)) = W := by
      simp
    refine hsq.congr_deriv ?_
    rw [hupd]; ring
  have hmul := hsum.const_mul (2 * (N : ℝ))⁻¹
  refine hmul.congr_deriv ?_
  calc (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, 2 * (mtMoePred R W x i - y i) * (mtMoeProb R x i e₀ * x i k₀)
      = (2 * (N : ℝ))⁻¹ * (2 * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ * x i k₀ := by
          by_cases h0 : (N : ℝ) = 0
          · simp [h0]
          · field_simp [h0]

/-- Exact entrywise router gradient
`∂_{R_{e₀, k₀}} L_task = N⁻¹ ∑_i r_i p_{i,e₀} (⟨W_{e₀}, x_i⟩ - f_i) x_{i,k₀}`. -/
theorem hasDerivAt_mtMoeTaskLoss_router {N E d : ℕ} (hE : 0 < E)
    (R W : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => mtMoeTaskLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x y)
      ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
          (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      (R e₀ k₀) := by
  have hprob : ∀ (i : Fin N) (e : Fin E),
      HasDerivAt
        (fun t : ℝ => mtMoeProb (Function.update R e₀ (Function.update (R e₀) k₀ t)) x i e)
        (mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀)
        (R e₀ k₀) := fun i e => by
    let s : Fin E → ℝ := fun e' => dotProduct (R e') (x i)
    have hcomp : ∀ t : ℝ,
        (fun e' => dotProduct (Function.update R e₀ (Function.update (R e₀) k₀ t) e') (x i)) =
          Function.update s e₀ (dotProduct (Function.update (R e₀) k₀ t) (x i)) := fun t => by
      ext e'; by_cases he : e' = e₀
      · subst he; simp [s]
      · simp [s, Function.update_of_ne he]
    have hfn : (fun t : ℝ => mtMoeProb (Function.update R e₀ (Function.update (R e₀) k₀ t)) x i e) =
        fun t : ℝ => moeRouter (Function.update s e₀ (dotProduct (Function.update (R e₀) k₀ t) (x i))) e :=
      funext fun t => by dsimp only [mtMoeProb]; rw [hcomp t]
    rw [hfn]
    have hd1 := hasDerivAt_dot_update (R e₀) (x i) k₀
    have hd2 := hasDerivAt_moeRouter_coord hE s e₀ e
    have hval : dotProduct (Function.update (R e₀) k₀ (R e₀ k₀)) (x i) = s e₀ := by simp [s]
    have hd2' : HasDerivAt (fun t : ℝ => moeRouter (Function.update s e₀ t) e)
        (moeRouter s e * ((if e = e₀ then 1 else 0) - moeRouter s e₀))
        (dotProduct (Function.update (R e₀) k₀ (R e₀ k₀)) (x i)) := by rwa [hval]
    have hcompd := hd2'.comp (R e₀ k₀) hd1
    exact hcompd.congr_deriv (by rfl)
  have hpred : ∀ i : Fin N,
      HasDerivAt
        (fun t : ℝ => mtMoePred (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x i - y i)
        (mtMoeProb R x i e₀ * (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
        (R e₀ k₀) := fun i => by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (hprob i e).mul_const (dotProduct (W e) (x i))
    refine (hs.sub_const (y i)).congr_deriv ?_
    calc ∑ e : Fin E, mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) *
            x i k₀ * dotProduct (W e) (x i)
        = (∑ e : Fin E, (if e = e₀ then mtMoeProb R x i e * dotProduct (W e) (x i) else 0) -
            mtMoeProb R x i e₀ * ∑ e : Fin E, mtMoeProb R x i e * dotProduct (W e) (x i)) * x i k₀ := by
            rw [sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases he : e = e₀ <;> simp [he] <;> ring
      _ = mtMoeProb R x i e₀ * (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀ := by
            simp only [mtMoePred, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ i : Fin N,
        (mtMoePred (Function.update R e₀ (Function.update (R e₀) k₀ t)) W x i - y i) ^ 2)
      (∑ i : Fin N, 2 * (mtMoePred R W x i - y i) *
        (mtMoeProb R x i e₀ * (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀))
      (R e₀ k₀) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hsq := (hpred i).pow 2
    have hupd : Function.update R e₀ (Function.update (R e₀) k₀ (R e₀ k₀)) = R := by simp
    refine hsq.congr_deriv ?_
    rw [hupd]; ring
  refine (hsum.const_mul (2 * (N : ℝ))⁻¹).congr_deriv ?_
  calc (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, 2 * (mtMoePred R W x i - y i) *
          (mtMoeProb R x i e₀ * (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀)
      = (2 * (N : ℝ))⁻¹ * (2 * ∑ i : Fin N,
          (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
            (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N,
          (mtMoePred R W x i - y i) * mtMoeProb R x i e₀ *
            (dotProduct (W e₀) (x i) - mtMoePred R W x i) * x i k₀ := by
          by_cases h0 : (N : ℝ) = 0
          · simp [h0]
          · field_simp [h0]

/-- Exact entrywise router gradient of the Switch batch load-balancing potential
`½ L_aux(p̄, p̄) = (E / 2) ∑_e p̄_e²`. -/
theorem hasDerivAt_mtMoeBatchAuxLoss_router {N E d : ℕ} (hE : 0 < E)
    (R : Fin E → Fin d → ℝ) (x : Fin N → Fin d → ℝ) (e₀ : Fin E) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x)
      (((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
        mtMoeProb R x i e₀ *
          (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀)
      (R e₀ k₀) := by
  have hload : ∀ e : Fin E,
      HasDerivAt
        (fun t : ℝ => mtMoeAvgLoad (Function.update R e₀ (Function.update (R e₀) k₀ t)) x e)
        ((N : ℝ)⁻¹ * ∑ i : Fin N,
          mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀)
        (R e₀ k₀) := fun e => by
    have hprob : ∀ i : Fin N,
        HasDerivAt
          (fun t : ℝ => mtMoeProb (Function.update R e₀ (Function.update (R e₀) k₀ t)) x i e)
          (mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀)
          (R e₀ k₀) := fun i => by
      let s : Fin E → ℝ := fun e' => dotProduct (R e') (x i)
      have hfn : (fun t : ℝ => mtMoeProb (Function.update R e₀ (Function.update (R e₀) k₀ t)) x i e) =
          fun t : ℝ => moeRouter (Function.update s e₀ (dotProduct (Function.update (R e₀) k₀ t) (x i))) e :=
        funext fun t => by
          dsimp only [mtMoeProb]; congr 1; ext e'
          by_cases he : e' = e₀
          · subst he; simp [s]
          · simp [s, Function.update_of_ne he]
      rw [hfn]
      have hd1 := hasDerivAt_dot_update (R e₀) (x i) k₀
      have hd2 := hasDerivAt_moeRouter_coord hE s e₀ e
      have hval : dotProduct (Function.update (R e₀) k₀ (R e₀ k₀)) (x i) = s e₀ := by simp [s]
      have hd2' : HasDerivAt (fun t : ℝ => moeRouter (Function.update s e₀ t) e)
          (moeRouter s e * ((if e = e₀ then 1 else 0) - moeRouter s e₀))
          (dotProduct (Function.update (R e₀) k₀ (R e₀ k₀)) (x i)) := by rwa [hval]
      exact (hd2'.comp (R e₀ k₀) hd1).congr_deriv rfl
    exact (HasDerivAt.fun_sum fun i _ => hprob i).const_mul (N : ℝ)⁻¹
  have hfn : (fun t : ℝ => (2 : ℝ)⁻¹ *
        mtMoeBatchAuxLoss (Function.update R e₀ (Function.update (R e₀) k₀ t)) x) =
      fun t : ℝ => (2 : ℝ)⁻¹ * (E : ℝ) *
        ∑ e : Fin E, (mtMoeAvgLoad (Function.update R e₀ (Function.update (R e₀) k₀ t)) x e) ^ 2 :=
    funext fun t => by unfold mtMoeBatchAuxLoss moeAuxLoss; simp_rw [← sq]; ring
  rw [hfn]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (hload e).pow 2
  have hupd : Function.update R e₀ (Function.update (R e₀) k₀ (R e₀ k₀)) = R := by simp
  refine (hsum.const_mul ((2 : ℝ)⁻¹ * (E : ℝ))).congr_deriv ?_
  rw [hupd]
  calc (2 : ℝ)⁻¹ * (E : ℝ) * ∑ e : Fin E, 2 * mtMoeAvgLoad R x e ^ 1 *
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
            mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀)
      = ((E : ℝ) / (N : ℝ)) * ∑ e : Fin E, ∑ i : Fin N,
          mtMoeAvgLoad R x e * mtMoeProb R x i e *
            ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [pow_one]
          have hlhs : (2 : ℝ)⁻¹ * (E : ℝ) * (2 * mtMoeAvgLoad R x e * ((N : ℝ)⁻¹ *
                ∑ i : Fin N, mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀)) =
              ((E : ℝ) / (N : ℝ) * mtMoeAvgLoad R x e) *
                ∑ i : Fin N, mtMoeProb R x i e * ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀ := by
            rw [div_eq_mul_inv]; ring
          rw [hlhs, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ((E : ℝ) / (N : ℝ)) * ∑ i : Fin N,
          mtMoeProb R x i e₀ *
            (mtMoeAvgLoad R x e₀ - ∑ a : Fin E, mtMoeAvgLoad R x a * mtMoeProb R x i a) * x i k₀ := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsplit : ∑ e : Fin E, mtMoeAvgLoad R x e * mtMoeProb R x i e *
              ((if e = e₀ then 1 else 0) - mtMoeProb R x i e₀) * x i k₀ =
              ((∑ e : Fin E, if e = e₀ then mtMoeAvgLoad R x e * mtMoeProb R x i e else 0) -
                mtMoeProb R x i e₀ * ∑ e : Fin E, mtMoeAvgLoad R x e * mtMoeProb R x i e) * x i k₀ := by
            rw [sub_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => by
              by_cases he : e = e₀
              · simp only [he, ↓reduceIte]; ring
              · simp only [he, ↓reduceIte]; ring
          rw [hsplit]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-! ### Part 2: Dense-vs-MoE Task-Switching Separation & Hard-Routing Emergence -/

/-- The 4 context-switching tokens `(s, c) ∈ {±1}²` (`x_0=(1,1), x_1=(-1,1), x_2=(1,-1), x_3=(-1,-1)`). -/
def switchX : Fin 4 → Fin 2 → ℝ :=
  ![![1, 1], ![-1, 1], ![1, -1], ![-1, -1]]

/-- Task-switching labels `y = s · c` (XOR / sign-flipping linear task). -/
def switchY : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- **Dense Linear Conflict Floor**: EVERY linear predictor `w_s s + w_c c + b` has exact MSE
`½ (w_s² + w_c² + b² + 1) ≥ 1/2` on `switchX, switchY`. -/
theorem dense_linear_task_switch_lower (ws wc b : ℝ) :
    (2 * (4 : ℝ))⁻¹ * ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) ∧
    (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 := by
  have heq : (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2 =
      (2 : ℝ)⁻¹ * (ws ^ 2 + wc ^ 2 + b ^ 2 + 1) := by
    simp [Fin.sum_univ_four, switchX, switchY]; ring
  exact ⟨heq, by rw [heq]; nlinarith [sq_nonneg ws, sq_nonneg wc, sq_nonneg b]⟩

/-- Symmetric 2-expert input-dependent MoE achieves **exact load balance `p̄ = (1/2, 1/2)`,
`L_aux = 1` identically for ALL `β ∈ ℝ`**, and exact task loss `½ (tanh β · w - 1)²`. -/
theorem moe2_task_switch_exact (β w : ℝ) :
    let R : Fin 2 → Fin 2 → ℝ := ![![0, β], ![0, -β]]
    let W : Fin 2 → Fin 2 → ℝ := ![![w, 0], ![-w, 0]]
    (∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ)) ∧
    mtMoeBatchAuxLoss R switchX = 1 ∧
    mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2 := by
  intro R W
  have htanh : (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) = Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp β + Real.exp (-β) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    field_simp [hpos.ne']
  have htanh_neg : (Real.exp (-β) - Real.exp β) / (Real.exp (-β) + Real.exp β) = -Real.tanh β := by
    rw [← htanh, add_comm (Real.exp (-β))]; ring
  have hpos : 0 < Real.exp β + Real.exp (-β) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hload : ∀ e : Fin 2, mtMoeAvgLoad R switchX e = (1 / 2 : ℝ) := fun e => by
    unfold mtMoeAvgLoad mtMoeProb moeRouter
    fin_cases e
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, dotProduct, R, switchX]
      field_simp [hpos.ne']; ring
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, dotProduct, R, switchX]
      field_simp [hpos.ne']; ring
  have haux : mtMoeBatchAuxLoss R switchX = 1 := by
    unfold mtMoeBatchAuxLoss moeAuxLoss
    simp [hload]
  have htask : mtMoeTaskLoss R W switchX switchY = (2 : ℝ)⁻¹ * (Real.tanh β * w - 1) ^ 2 := by
    unfold mtMoeTaskLoss mtMoePred mtMoeProb moeRouter
    simp [Fin.sum_univ_four, Fin.sum_univ_two, dotProduct, R, W, switchX, switchY]
    have hpos' : 0 < Real.exp (-β) + Real.exp β := add_pos (Real.exp_pos _) (Real.exp_pos _)
    rw [← htanh]
    field_simp [hpos.ne', hpos'.ne']
    ring
  exact ⟨hload, haux, htask⟩

/-- Exact coupled GD step on `½ (tanh β · w - 1)² + (lamW / 2) w²` (unregularized router `β`). -/
noncomputable def moe2Step (η lamW : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := 1 - Real.tanh p.1 * p.2
  (p.1 + η * r * p.2 * (Real.cosh p.1)⁻¹ ^ 2,
   p.2 + η * (r * Real.tanh p.1 - lamW * p.2))

/-- Exact `HasDerivAt` verification that `moe2Step` uses true gradients in both `β` and `w`. -/
lemma hasDerivAt_moe2Loss (lamW β w : ℝ) :
    HasDerivAt (fun b : ℝ => (2 : ℝ)⁻¹ * (Real.tanh b * w - 1) ^ 2 + (lamW / 2) * w ^ 2)
      (-((1 - Real.tanh β * w) * w * (Real.cosh β)⁻¹ ^ 2)) β ∧
    HasDerivAt (fun u : ℝ => (2 : ℝ)⁻¹ * (Real.tanh β * u - 1) ^ 2 + (lamW / 2) * u ^ 2)
      (-((1 - Real.tanh β * w) * Real.tanh β - lamW * w)) w := by
  have ht : HasDerivAt Real.tanh ((Real.cosh β)⁻¹ ^ 2) β := by
    have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
    have hfn : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
    rw [hfn]
    refine ((Real.hasDerivAt_sinh β).div (Real.hasDerivAt_cosh β) hc).congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq β
    field_simp [hc]; linarith [hid]
  constructor
  · have h1 := (((ht.mul_const w).sub_const 1).pow 2).const_mul (2 : ℝ)⁻¹
    exact (h1.add_const ((lamW / 2) * w ^ 2)).congr_deriv (by ring)
  · have h1 := ((((hasDerivAt_id w).const_mul (Real.tanh β)).sub_const 1).pow 2).const_mul (2 : ℝ)⁻¹
    have h2 := ((hasDerivAt_pow 2 w).const_mul (lamW / 2))
    exact (h1.add h2).congr_deriv (by dsimp only [id]; ring)

private lemma hasDerivAt_tanh' (z : ℝ) : HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc).congr_deriv ?_
  have hid := Real.cosh_sq_sub_sinh_sq z
  field_simp [hc]; linarith [hid]

private lemma tanh_nonneg_of_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hz) (Real.cosh_pos z).le

private lemma tanh_mono {a b : ℝ} (hab : a ≤ b) : Real.tanh a ≤ Real.tanh b := by
  have hmono : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun z => (hasDerivAt_tanh' z).differentiableAt)
      (fun z => by rw [(hasDerivAt_tanh' z).deriv]; positivity)
  exact hmono hab

private lemma tanh_lt_one (z : ℝ) : Real.tanh z < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos z), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-z)]

private lemma sech_sq_eq_one_sub_tanh_sq (z : ℝ) :
    (Real.cosh z)⁻¹ ^ 2 = 1 - Real.tanh z ^ 2 := by
  have hc : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq z]

private lemma tanh_add_le_lin {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    Real.tanh (β + δ) ≤ Real.tanh β + δ * (Real.cosh β)⁻¹ ^ 2 := by
  let g : ℝ → ℝ := fun u => Real.tanh β + u * (Real.cosh β)⁻¹ ^ 2 - Real.tanh (β + u)
  have hgd : ∀ u : ℝ, HasDerivAt g ((Real.cosh β)⁻¹ ^ 2 - (Real.cosh (β + u))⁻¹ ^ 2) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => Real.tanh β + v * (Real.cosh β)⁻¹ ^ 2)
        ((Real.cosh β)⁻¹ ^ 2) u :=
      ((hasDerivAt_const u (Real.tanh β)).add ((hasDerivAt_id u).mul_const ((Real.cosh β)⁻¹ ^ 2))).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun v : ℝ => Real.tanh (β + v)) ((Real.cosh (β + u))⁻¹ ^ 2) u := by
      have hc := (hasDerivAt_tanh' (β + u)).comp u ((hasDerivAt_id u).const_add β)
      simpa using hc
    exact h1.sub h2
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hgd u).continuousAt.continuousWithinAt)
      (fun u _ => (hgd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        rw [(hgd u).deriv, sech_sq_eq_one_sub_tanh_sq, sech_sq_eq_one_sub_tanh_sq]
        have ht1 := tanh_mono (show β ≤ β + u by linarith)
        have ht0 := tanh_nonneg_of_nonneg hβ
        nlinarith)
  have hle := hg_mono Set.left_mem_Ici hδ hδ
  simp only [g, zero_mul, add_zero, sub_self] at hle
  linarith

private lemma tanh_one_gt_three_fourths : (3 / 4 : ℝ) < Real.tanh 1 := by
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (7 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
  have hne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hneg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hneg]
  have hden : 0 < Real.exp 1 + (Real.exp 1)⁻¹ := by positivity
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : 0 < (Real.exp 1 + (Real.exp 1)⁻¹) / 2)]
  have hmul : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hne
  nlinarith

private lemma moe2_zero_wd_step_alg {τ₀ τk sk q2 τ' Wmax η : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτk_ge : τ₀ ≤ τk) (hτk_lt1 : τk < 1)
    (hsk_nn : 0 ≤ sk) (hsk_le1 : sk ≤ 1)
    (hq2_nn : 0 ≤ q2) (hq2_le : q2 ≤ Wmax) (hWmax_ge1 : 1 ≤ Wmax)
    (hrk_nn : 0 ≤ 1 - τk * q2)
    (hη_pos : 0 < η) (hη_ub : η * (Wmax + 1) ^ 2 ≤ 1)
    (hτ'_ge : τk ≤ τ')
    (hτ'_up : τ' ≤ τk + (η * (1 - τk * q2) * q2 * sk) * sk) :
    let rk := 1 - τk * q2
    0 ≤ 1 - τ' * (q2 + η * rk * τk) ∧
    1 - τ' * (q2 + η * rk * τk) ≤ (1 - η * τ₀ ^ 2) * rk := by
  intro rk
  have hτk_pos : 0 < τk := lt_of_lt_of_le hτ₀_pos hτk_ge
  have hη_le1 : η ≤ 1 := by
    have : 1 ≤ (Wmax + 1) ^ 2 := by nlinarith
    nlinarith
  have hrk_le1 : rk ≤ 1 := by dsimp only [rk]; nlinarith
  have hηr_nn : 0 ≤ η * rk := mul_nonneg hη_pos.le hrk_nn
  have hηr_le1 : η * rk ≤ 1 := by nlinarith
  have hw'_nn : 0 ≤ q2 + η * rk * τk := by positivity
  have hq2sk_le : q2 * sk ≤ Wmax :=
    (mul_le_mul_of_nonneg_left hsk_le1 hq2_nn).trans (by linarith)
  have h1 : (q2 * sk) ^ 2 ≤ Wmax ^ 2 := pow_le_pow_left₀ (mul_nonneg hq2_nn hsk_nn) hq2sk_le 2
  have h2 : τk ^ 2 ≤ 1 := by nlinarith
  have h3 : q2 * sk ^ 2 * τk ≤ Wmax := by
    have hs2 : sk ^ 2 ≤ 1 := by nlinarith
    have ha : q2 * sk ^ 2 ≤ Wmax :=
      (mul_le_mul_of_nonneg_left hs2 hq2_nn).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right ha hτk_pos.le).trans (by nlinarith)
  have h4 : η * rk * (q2 * sk ^ 2 * τk) ≤ Wmax := by
    calc η * rk * (q2 * sk ^ 2 * τk)
        ≤ 1 * Wmax := mul_le_mul hηr_le1 h3 (by positivity) zero_le_one
      _ = Wmax := one_mul Wmax
  have hbd : (q2 * sk) ^ 2 + τk ^ 2 + η * rk * (q2 * sk ^ 2 * τk) ≤ (Wmax + 1) ^ 2 := by
    linarith [h1, h2, h4, hWmax_ge1]
  have hmul_up : τ' * (q2 + η * rk * τk) ≤ (τk + η * rk * q2 * sk * sk) * (q2 + η * rk * τk) :=
    mul_le_mul_of_nonneg_right hτ'_up hw'_nn
  have hexp : (τk + η * rk * q2 * sk * sk) * (q2 + η * rk * τk) =
      τk * q2 + η * rk * ((q2 * sk) ^ 2 + τk ^ 2 + η * rk * (q2 * sk ^ 2 * τk)) := by ring
  have hmul_bd := mul_le_mul_of_nonneg_left hbd hηr_nn
  have hstep1 : η * rk * (Wmax + 1) ^ 2 ≤ rk := by
    have := mul_le_mul_of_nonneg_right hη_ub hrk_nn
    linarith
  have hlo : 0 ≤ 1 - τ' * (q2 + η * rk * τk) := by
    dsimp only [rk] at hmul_up hexp hmul_bd hstep1 ⊢
    linarith
  have hmul_ge : τk * (q2 + η * rk * τk) ≤ τ' * (q2 + η * rk * τk) :=
    mul_le_mul_of_nonneg_right hτ'_ge hw'_nn
  have hτsq : τ₀ ^ 2 ≤ τk ^ 2 := pow_le_pow_left₀ hτ₀_pos.le hτk_ge 2
  have hτmul := mul_le_mul_of_nonneg_right hτsq hηr_nn
  have hhi : 1 - τ' * (q2 + η * rk * τk) ≤ (1 - η * τ₀ ^ 2) * rk := by
    dsimp only [rk] at hmul_ge hτmul ⊢
    linarith
  exact ⟨hlo, hhi⟩

/-- **Zero-WD 2-Expert Input-Dependent MoE Global Exponential Convergence**:
starting from ANY `(β₀, w₀)` with `β₀ > 0, w₀ ≥ 0, tanh β₀ · w₀ ≤ 1` and
`0 < η ≤ (1 / tanh β₀ + 1)⁻²`, simultaneous `(β_t, w_t)` GD keeps `β_t ↑ ≥ β₀`, `w_t ↑`,
`0 ≤ 1 - tanh β_t · w_t ≤ (1 - η tanh² β₀)^t (1 - tanh β₀ · w₀)` (exponential loss decay to `0`!). -/
theorem moe2_zero_wd_global_exp_conv {η β₀ w₀ : ℝ}
    (hβ₀ : 0 < β₀) (hw₀ : 0 ≤ w₀) (hr₀ : Real.tanh β₀ * w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_ub : η * ((Real.tanh β₀)⁻¹ + 1) ^ 2 ≤ 1) (t : ℕ) :
    let p := (moe2Step η 0)^[t] (β₀, w₀)
    let τ₀ := Real.tanh β₀
    β₀ ≤ p.1 ∧ w₀ ≤ p.2 ∧ 0 ≤ 1 - Real.tanh p.1 * p.2 ∧
    1 - Real.tanh p.1 * p.2 ≤ (1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀) ∧
    (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
      (1 - η * τ₀ ^ 2) ^ (2 * t) * ((2 : ℝ)⁻¹ * (τ₀ * w₀ - 1) ^ 2) := by
  intro p τ₀
  have hτ₀_pos : 0 < τ₀ := by
    dsimp only [τ₀]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ₀) (Real.cosh_pos β₀)
  have hτ₀_lt1 : τ₀ < 1 := tanh_lt_one β₀
  set Wmax : ℝ := τ₀⁻¹
  have hWmax_ge1 : 1 ≤ Wmax := one_le_inv₀ hτ₀_pos |>.mpr hτ₀_lt1.le
  have hη_le1 : η ≤ 1 := by
    have hsq : 1 ≤ (Wmax + 1) ^ 2 := by nlinarith
    nlinarith
  have hρ_nn : 0 ≤ 1 - η * τ₀ ^ 2 := by
    have : τ₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hind : ∀ k : ℕ,
      let q := (moe2Step η 0)^[k] (β₀, w₀)
      β₀ ≤ q.1 ∧ w₀ ≤ q.2 ∧ 0 ≤ 1 - Real.tanh q.1 * q.2 ∧
      1 - Real.tanh q.1 * q.2 ≤ (1 - η * τ₀ ^ 2) ^ k * (1 - τ₀ * w₀) := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        exact ⟨le_rfl, le_rfl, by linarith, le_rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hβk, hwk, hrk_nn, hrk_le⟩ := ih
        set q := (moe2Step η 0)^[k] (β₀, w₀)
        set rk := 1 - Real.tanh q.1 * q.2
        set τk := Real.tanh q.1
        set sk := (Real.cosh q.1)⁻¹ ^ 2
        have hτk_ge : τ₀ ≤ τk := tanh_mono hβk
        have hτk_pos : 0 < τk := lt_of_lt_of_le hτ₀_pos hτk_ge
        have hτk_lt1 : τk < 1 := tanh_lt_one q.1
        have hwk_nn : 0 ≤ q.2 := le_trans hw₀ hwk
        have hwk_le : q.2 ≤ Wmax := by
          dsimp only [Wmax]
          rw [← one_div, le_div_iff₀ hτ₀_pos]
          have : q.2 * τ₀ ≤ q.2 * τk := mul_le_mul_of_nonneg_left hτk_ge hwk_nn
          linarith
        have hsk_nn : 0 ≤ sk := sq_nonneg _
        have hsk_le1 : sk ≤ 1 := by
          dsimp only [sk]; rw [sech_sq_eq_one_sub_tanh_sq]; nlinarith
        have hδβ_nn : 0 ≤ η * rk * q.2 * sk := by positivity
        have hδw_nn : 0 ≤ η * (rk * τk - 0 * q.2) := by simp only [zero_mul, sub_zero]; positivity
        have hβ' : β₀ ≤ q.1 + η * rk * q.2 * sk := by linarith
        have hw' : w₀ ≤ q.2 + η * (rk * τk - 0 * q.2) := by linarith
        have ht_ge : τk ≤ Real.tanh (q.1 + η * rk * q.2 * sk) := tanh_mono (by linarith)
        have ht_up := tanh_add_le_lin (le_trans hβ₀.le hβk) hδβ_nn
        obtain ⟨hr'_nn0, hr'_step⟩ :=
          moe2_zero_wd_step_alg hτ₀_pos hτk_ge hτk_lt1 hsk_nn hsk_le1 hwk_nn hwk_le
            hWmax_ge1 hrk_nn hη_pos hη_ub ht_ge ht_up
        have hassoc : q.2 + η * (rk * τk) = q.2 + η * rk * τk := by ring
        have hr'_nn : 0 ≤ 1 - Real.tanh (q.1 + η * rk * q.2 * sk) * (q.2 + η * (rk * τk - 0 * q.2)) := by
          simp only [zero_mul, sub_zero, hassoc]; exact hr'_nn0
        have hr'_le : 1 - Real.tanh (q.1 + η * rk * q.2 * sk) * (q.2 + η * (rk * τk - 0 * q.2)) ≤
            (1 - η * τ₀ ^ 2) ^ (k + 1) * (1 - τ₀ * w₀) := by
          simp only [zero_mul, sub_zero, hassoc]
          calc 1 - Real.tanh (q.1 + η * rk * q.2 * sk) * (q.2 + η * rk * τk)
              ≤ (1 - η * τ₀ ^ 2) * rk := hr'_step
            _ ≤ (1 - η * τ₀ ^ 2) * ((1 - η * τ₀ ^ 2) ^ k * (1 - τ₀ * w₀)) :=
                mul_le_mul_of_nonneg_left hrk_le hρ_nn
            _ = (1 - η * τ₀ ^ 2) ^ (k + 1) * (1 - τ₀ * w₀) := by rw [pow_succ']; ring
        exact ⟨hβ', hw', hr'_nn, hr'_le⟩
  obtain ⟨h1, h2, h3, h4⟩ := hind t
  refine ⟨h1, h2, h3, h4, ?_⟩
  have hsq : (1 - Real.tanh p.1 * p.2) ^ 2 ≤ ((1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀)) ^ 2 :=
    pow_le_pow_left₀ h3 h4 2
  have heq1 : (Real.tanh p.1 * p.2 - 1) ^ 2 = (1 - Real.tanh p.1 * p.2) ^ 2 := by ring
  have heq2 : ((1 - η * τ₀ ^ 2) ^ t * (1 - τ₀ * w₀)) ^ 2 =
      (1 - η * τ₀ ^ 2) ^ (2 * t) * (τ₀ * w₀ - 1) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm t 2]; ring
  rw [heq1]; linarith [hsq, heq2]

private lemma moe2_wd_step_alg {τk sk q2 τ' lamW η : ℝ}
    (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16)
    (hτk_lo : 3 / 4 < τk) (hτk_lt1 : τk < 1)
    (hsk_pos : 0 < sk) (hsk_le : sk ≤ 7 / 16)
    (hq2_lo : 1 / 2 ≤ q2) (hq2_hi : q2 ≤ 4 / 3)
    (hrk_lo : lamW / 4 ≤ 1 - τk * q2)
    (hτ'_lo : 3 / 4 < τ')
    (hτ'_up : τ' ≤ τk + (η * (1 - τk * q2) * q2 * sk) * sk) :
    let rk := 1 - τk * q2
    let w' := q2 + η * (rk * τk - lamW * q2)
    1 / 2 ≤ w' ∧ w' ≤ 4 / 3 ∧ lamW / 4 ≤ 1 - τ' * w' := by
  intro rk w'
  have hη_le : η ≤ 1 / 64 := by linarith
  have hrk_pos : 0 < rk := by linarith
  have hrk_le1 : rk ≤ 1 := by dsimp only [rk]; nlinarith
  have hw'_lo : 1 / 2 ≤ w' := by
    dsimp only [w']
    by_cases hw34 : q2 ≤ 3 / 4
    · have hr34 : (1 / 4 : ℝ) ≤ rk := by dsimp only [rk]; nlinarith
      have hd : 0 ≤ rk * τk - lamW * q2 := by nlinarith
      have hmul : 0 ≤ η * (rk * τk - lamW * q2) := mul_nonneg hη_pos.le hd
      linarith
    · push_neg at hw34
      have h1 : (1 - η * lamW) * q2 ≤ q2 + η * (rk * τk - lamW * q2) := by
        have : 0 ≤ η * (rk * τk) := by positivity
        linarith
      have hηlam_le : η * lamW ≤ 1 / 256 :=
        (mul_le_mul hη_le hlam1 hlam0.le (by norm_num)).trans_eq (by norm_num)
      have h2 : (1 / 2 : ℝ) ≤ (1 - η * lamW) * q2 :=
        (by norm_num : (1 / 2 : ℝ) ≤ (1 - 1 / 256) * (3 / 4)).trans
          (mul_le_mul (by linarith) hw34.le (by norm_num) (by linarith))
      linarith
  have hw'_nn : 0 ≤ w' := by linarith
  have hr'_lo : lamW / 4 ≤ 1 - τ' * w' := by
    by_cases hcase : lamW / 2 ≤ rk
    · have hδτ : η * rk * q2 * sk * sk ≤ η := by
        have h1 : q2 * sk ≤ 7 / 12 :=
          (mul_le_mul hq2_hi hsk_le hsk_pos.le (by norm_num)).trans_eq (by norm_num)
        have h2a : rk * (q2 * sk) ≤ 7 / 12 :=
          (mul_le_mul hrk_le1 h1 (by positivity) zero_le_one).trans_eq (by norm_num)
        have h2 : rk * (q2 * sk) * sk ≤ 1 :=
          (mul_le_mul h2a hsk_le hsk_pos.le (by norm_num)).trans (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left h2 hη_pos.le
        linarith
      have hδw : η * (rk * τk - lamW * q2) ≤ η := by
        have : rk * τk - lamW * q2 ≤ 1 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left this hη_pos.le
        linarith
      have hprod : τ' * w' ≤ (τk + η) * (q2 + η) :=
        mul_le_mul (by linarith) (by dsimp only [w']; linarith) hw'_nn (by linarith)
      have hup : (τk + η) * (q2 + η) ≤ τk * q2 + 4 * η := by
        have hsum : τk + q2 + η ≤ 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsum hη_pos.le
        linarith
      dsimp only [rk] at hcase ⊢
      linarith
    · push_neg at hcase
      have hw78 : (7 / 8 : ℝ) ≤ q2 := by
        have : 1 - lamW / 2 ≤ τk * q2 := by dsimp only [rk] at hcase; linarith
        nlinarith
      have hΔw_le : rk * τk - lamW * q2 ≤ -(3 / 8 : ℝ) * lamW := by nlinarith
      have hδw_neg : η * (rk * τk - lamW * q2) ≤ -(3 / 8 : ℝ) * η * lamW := by
        have hmul := mul_le_mul_of_nonneg_left hΔw_le hη_pos.le
        linarith
      have hw'_le : w' ≤ q2 := by dsimp only [w']; nlinarith
      have hprod : τ' * w' ≤ (τk + η * rk * q2 * sk * sk) * w' :=
        mul_le_mul_of_nonneg_right hτ'_up hw'_nn
      have hcross : (η * rk * q2 * sk * sk) * w' ≤ (η * rk * q2 * sk * sk) * q2 :=
        mul_le_mul_of_nonneg_left hw'_le (by positivity)
      have hpos_term : (η * rk * q2 * sk * sk) * q2 ≤ (49 / 288 : ℝ) * η * lamW := by
        have hq2_sq : q2 ^ 2 ≤ 16 / 9 :=
          (pow_le_pow_left₀ (by linarith) hq2_hi 2).trans_eq (by norm_num)
        have hsk_sq : sk ^ 2 ≤ 49 / 256 :=
          (pow_le_pow_left₀ hsk_pos.le hsk_le 2).trans_eq (by norm_num)
        have hq2s2 : q2 ^ 2 * sk ^ 2 ≤ (16 / 9) * (49 / 256) :=
          mul_le_mul hq2_sq hsk_sq (sq_nonneg _) (by positivity)
        calc (η * rk * q2 * sk * sk) * q2
            = (η * rk) * (q2 ^ 2 * sk ^ 2) := by ring
          _ ≤ (η * rk) * ((16 / 9) * (49 / 256)) :=
              mul_le_mul_of_nonneg_left hq2s2 (by positivity)
          _ ≤ (η * (lamW / 2)) * ((16 / 9) * (49 / 256)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcase.le hη_pos.le) (by positivity)
          _ = (49 / 288 : ℝ) * η * lamW := by ring
      have hηlam_nn : 0 ≤ η * lamW := mul_nonneg hη_pos.le hlam0.le
      have hneg_term : τk * w' ≤ τk * q2 - (9 / 32 : ℝ) * η * lamW := by
        have hτk_nn : 0 ≤ τk := by linarith only [hτk_lo]
        have hmul := mul_le_mul_of_nonneg_left hδw_neg hτk_nn
        have h1 : τk * (-(3 / 8 : ℝ) * η * lamW) ≤ -(9 / 32 : ℝ) * η * lamW := by
          calc τk * (-(3 / 8 : ℝ) * η * lamW)
              = -(3 / 8 : ℝ) * (τk * (η * lamW)) := by ring
            _ ≤ -(3 / 8 : ℝ) * ((3 / 4 : ℝ) * (η * lamW)) :=
                mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_right hτk_lo.le hηlam_nn) (by norm_num)
            _ = -(9 / 32 : ℝ) * η * lamW := by ring
        calc τk * w' = τk * q2 + τk * (η * (rk * τk - lamW * q2)) := by dsimp only [w']; ring
          _ ≤ τk * q2 + τk * (-(3 / 8 : ℝ) * η * lamW) := add_le_add le_rfl hmul
          _ ≤ τk * q2 + (-(9 / 32 : ℝ) * η * lamW) := add_le_add le_rfl h1
          _ = τk * q2 - (9 / 32 : ℝ) * η * lamW := by ring
      have h49 : (49 / 288 : ℝ) * η * lamW ≤ (9 / 32 : ℝ) * η * lamW := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num : (49 / 288 : ℝ) ≤ 9 / 32) hηlam_nn
      have hcomb : τ' * w' ≤ τk * q2 := by
        calc τ' * w'
            ≤ (τk + η * rk * q2 * sk * sk) * w' := hprod
          _ = τk * w' + (η * rk * q2 * sk * sk) * w' := by ring
          _ ≤ (τk * q2 - (9 / 32 : ℝ) * η * lamW) + (η * rk * q2 * sk * sk) * q2 :=
              add_le_add hneg_term hcross
          _ ≤ (τk * q2 - (9 / 32 : ℝ) * η * lamW) + (49 / 288 : ℝ) * η * lamW :=
              add_le_add le_rfl hpos_term
          _ ≤ (τk * q2 - (9 / 32 : ℝ) * η * lamW) + (9 / 32 : ℝ) * η * lamW :=
              add_le_add le_rfl h49
          _ = τk * q2 := by ring
      dsimp only [rk] at hrk_lo ⊢
      linarith only [hrk_lo, hcomb]
  have hw'_hi : w' ≤ 4 / 3 := by nlinarith
  exact ⟨hw'_lo, hw'_hi, hr'_lo⟩

/-- **Emergent Hard Routing Under Weight Decay on Experts (`w`) Only**:
for `β₀ ≥ 1`, `0 < lamW ≤ 1/4`, `1/2 ≤ w₀`, `lamW / 4 ≤ 1 - tanh β₀ · w₀`, and `0 < η ≤ lamW / 16`:
1. Residual stays permanently bounded below `lamW / 4 ≤ 1 - tanh β_t · w_t`;
2. Experts remain non-extinct and bounded `1/2 ≤ w_t ≤ 4/3`;
3. `e^{2 β_t} ≥ e^{2 β₀} + (η lamW / 4) t → +∞`, driving **hard routing**
   `p_0(+1) = moeRouter ![β_t, -β_t] 0 ≥ 1 - (e^{2 β₀} + η lamW t / 4)⁻¹ → 1`! -/
theorem moe2_with_wd_hard_routing_emergence {η lamW β₀ w₀ : ℝ}
    (hβ₀ : 1 ≤ β₀) (hlam0 : 0 < lamW) (hlam1 : lamW ≤ 1 / 4)
    (hw₀ : 1 / 2 ≤ w₀) (hr₀ : lamW / 4 ≤ 1 - Real.tanh β₀ * w₀)
    (hη_pos : 0 < η) (hη_ub : η ≤ lamW / 16) (t : ℕ) :
    let p := (moe2Step η lamW)^[t] (β₀, w₀)
    1 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 4 / 3 ∧
    lamW / 4 ≤ 1 - Real.tanh p.1 * p.2 ∧
    Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) ≤ Real.exp (2 * p.1) ∧
    1 - (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ ≤ moeRouter ![p.1, -p.1] 0 := by
  intro p
  have hτ1 : (3 / 4 : ℝ) < Real.tanh 1 := tanh_one_gt_three_fourths
  have hη_le : η ≤ 1 / 64 := by linarith
  have hind : ∀ k : ℕ,
      let q := (moe2Step η lamW)^[k] (β₀, w₀)
      1 ≤ q.1 ∧ 1 / 2 ≤ q.2 ∧ q.2 ≤ 4 / 3 ∧
      lamW / 4 ≤ 1 - Real.tanh q.1 * q.2 ∧
      Real.exp (2 * β₀) + (η * lamW / 4) * (k : ℝ) ≤ Real.exp (2 * q.1) := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero, add_zero]
        have hτ0 : (3 / 4 : ℝ) < Real.tanh β₀ := lt_of_lt_of_le hτ1 (tanh_mono hβ₀)
        exact ⟨hβ₀, hw₀, by nlinarith, hr₀, le_rfl⟩
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hβk, hwk_lo, hwk_hi, hrk_lo, hexpk⟩ := ih
        set q := (moe2Step η lamW)^[k] (β₀, w₀)
        set τk := Real.tanh q.1
        set sk := (Real.cosh q.1)⁻¹ ^ 2
        set rk := 1 - τk * q.2
        have hτk_lo : (3 / 4 : ℝ) < τk := lt_of_lt_of_le hτ1 (tanh_mono hβk)
        have hτk_lt1 : τk < 1 := tanh_lt_one q.1
        have hsk_pos : 0 < sk := by positivity
        have hsk_le : sk ≤ 7 / 16 := by
          dsimp only [sk]; rw [sech_sq_eq_one_sub_tanh_sq]; nlinarith
        have hrk_pos : 0 < rk := by linarith
        have hδβ_nn : 0 ≤ η * rk * q.2 * sk := by positivity
        set β' := q.1 + η * rk * q.2 * sk
        set w' := q.2 + η * (rk * τk - lamW * q.2)
        have hβ'_ge : 1 ≤ β' := by dsimp only [β']; linarith
        have hτ'_lo : (3 / 4 : ℝ) < Real.tanh β' := lt_of_lt_of_le hτ1 (tanh_mono hβ'_ge)
        have hτ'_up : Real.tanh β' ≤ τk + (η * rk * q.2 * sk) * sk :=
          tanh_add_le_lin (by linarith) hδβ_nn
        obtain ⟨hw'_lo, hw'_hi, hr'_lo⟩ :=
          moe2_wd_step_alg hlam0 hlam1 hη_pos hη_ub hτk_lo hτk_lt1 hsk_pos hsk_le
            hwk_lo hwk_hi hrk_lo hτ'_lo hτ'_up
        have hsech_ge : Real.exp (-(2 * q.1)) ≤ sk := by
          dsimp only [sk]
          have hcosh_le : Real.cosh q.1 ≤ Real.exp q.1 := by
            rw [Real.cosh_eq]
            have : Real.exp (-q.1) ≤ Real.exp q.1 := Real.exp_le_exp.mpr (by linarith)
            linarith
          have hexp_sq : Real.exp (-(2 * q.1)) = (Real.exp q.1)⁻¹ ^ 2 := by
            rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1
          rw [hexp_sq]
          exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.cosh_pos _) hcosh_le) 2
        have hδβ_ge : (η * lamW / 8) * Real.exp (-(2 * q.1)) ≤ η * rk * q.2 * sk := by
          have hrq : lamW / 8 ≤ rk * q.2 := by
            have := mul_le_mul hrk_lo hwk_lo (by norm_num) (by linarith)
            linarith
          have h1 : η * lamW / 8 ≤ η * rk * q.2 := by
            have := mul_le_mul_of_nonneg_left hrq hη_pos.le
            linarith
          exact mul_le_mul h1 hsech_ge (by positivity) (by positivity)
        have hexp' : Real.exp (2 * β₀) + (η * lamW / 4) * ((k + 1 : ℕ) : ℝ) ≤
            Real.exp (2 * β') := by
          have hlin : 1 + 2 * (η * rk * q.2 * sk) ≤ Real.exp (2 * (η * rk * q.2 * sk)) := by
            linarith [Real.add_one_le_exp (2 * (η * rk * q.2 * sk))]
          calc Real.exp (2 * β₀) + (η * lamW / 4) * ((k + 1 : ℕ) : ℝ)
              = (Real.exp (2 * β₀) + (η * lamW / 4) * (k : ℝ)) + η * lamW / 4 := by
                  push_cast; ring
            _ ≤ Real.exp (2 * q.1) + η * lamW / 4 := by linarith
            _ = Real.exp (2 * q.1) * (1 + (η * lamW / 4) * Real.exp (-(2 * q.1))) := by
                  rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel,
                    Real.exp_zero, mul_one]
            _ ≤ Real.exp (2 * q.1) * (1 + 2 * (η * rk * q.2 * sk)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ ≤ Real.exp (2 * q.1) * Real.exp (2 * (η * rk * q.2 * sk)) :=
                  mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
            _ = Real.exp (2 * β') := by rw [← Real.exp_add]; congr 1; dsimp only [β']; ring
        exact ⟨hβ'_ge, hw'_lo, hw'_hi, hr'_lo, hexp'⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hind t
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have hden_pos : 0 < Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ) := by positivity
  have hrouter : moeRouter ![p.1, -p.1] 0 = 1 - (Real.exp (2 * p.1) + 1)⁻¹ := by
    unfold moeRouter; simp [Fin.sum_univ_two]
    have hpos : 0 < Real.exp p.1 + Real.exp (-p.1) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hpos2 : 0 < Real.exp (2 * p.1) + 1 := add_pos (Real.exp_pos _) one_pos
    have hmul : Real.exp (-p.1) * Real.exp (2 * p.1) = Real.exp p.1 := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [hpos.ne', hpos2.ne']
    rw [mul_comm p.1 2]
    calc Real.exp p.1 * (Real.exp (2 * p.1) + 1)
        = Real.exp p.1 * Real.exp (2 * p.1) + Real.exp (-p.1) * Real.exp (2 * p.1) := by
            rw [hmul]; ring
      _ = (Real.exp p.1 + Real.exp (-p.1)) * Real.exp (2 * p.1) := by ring
      _ = (Real.exp p.1 + Real.exp (-p.1)) * (Real.exp (2 * p.1) + 1 - 1) := by ring
  rw [hrouter]
  have hinv : (Real.exp (2 * p.1) + 1)⁻¹ ≤ (Real.exp (2 * β₀) + (η * lamW / 4) * (t : ℝ))⁻¹ :=
    inv_anti₀ hden_pos (by linarith)
  linarith

/-! ### Part 3: Data-Dependent Selective-SSM (Mamba) vs. Stable LTI Copy-With-Distractors -/

private lemma one_sub_mul_geom_sum (r : ℝ) (T : ℕ) :
    (1 - r) * ∑ k : Fin T, r ^ k.val = 1 - r ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih, pow_succ]; ring

/-- Exact final state of an LTI scalar SSM `h_0 = b · s, h_{t+1} = a h_t + b d_t` over
signal `s` and `T` distractors `d : Fin T → ℝ`. -/
def ltiState (T : ℕ) (a b s : ℝ) (d : Fin T → ℝ) : ℝ :=
  b * a ^ T * s + b * ∑ k : Fin T, a ^ k.val * d k

/-- Expected squared error `𝔼_{s, d ∈ {±1}^{T+1}}[(h_T - s)²]` of the LTI scalar SSM. -/
noncomputable def ltiCopyLoss (T : ℕ) (a b : ℝ) : ℝ :=
  bExp (fun x : Fin (T + 1) → Bool =>
    (ltiState T a b (sgnB (x 0)) (fun k => sgnB (x k.succ)) - sgnB (x 0)) ^ 2)

private lemma bExp_linear_sq {m : ℕ} (c : Fin m → ℝ) :
    bExp (fun x : Fin m → Bool => (∑ i : Fin m, c i * sgnB (x i)) ^ 2) =
      ∑ i : Fin m, c i ^ 2 := by
  have horth : ∀ i j : Fin m, bExp (fun x => sgnB (x i) * sgnB (x j)) =
      if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hsq : ∀ x : Fin m → Bool, sgnB (x i) * sgnB (x i) = 1 := fun x => by
        dsimp only [sgnB]; cases x i <;> norm_num
      simp_rw [hsq, bExp_const]
    · simp only [hij, ↓reduceIte]
      let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun x => Function.update x i (!(x i))
          invFun := fun x => Function.update x i (!(x i))
          left_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun x => by ext k; by_cases hk : k = i <;> simp [hk] }
      have heq : bExp (fun x => sgnB (x i) * sgnB (x j)) =
          -bExp (fun x => sgnB (x i) * sgnB (x j)) := by
        unfold bExp
        calc ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, sgnB (x i) * sgnB (x j)
            = ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, sgnB (e x i) * sgnB (e x j) := by
                congr 1; exact (Equiv.sum_comp e (fun x => sgnB (x i) * sgnB (x j))).symm
          _ = ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, -(sgnB (x i) * sgnB (x j)) := by
                congr 1; refine Finset.sum_congr rfl fun x _ => ?_
                have hsg : sgnB (!(x i)) = -sgnB (x i) := by cases x i <;> norm_num [sgnB]
                simp [e, Function.update_of_ne (Ne.symm hij), hsg]
          _ = -(((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, sgnB (x i) * sgnB (x j)) := by
                rw [Finset.sum_neg_distrib, mul_neg]
      linarith
  have hsq_exp : ∀ x : Fin m → Bool,
      (∑ i : Fin m, c i * sgnB (x i)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (c i * sgnB (x i)) * (c j * sgnB (x j)) := fun x => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq_exp]
  calc bExp (fun x => ∑ i, ∑ j, (c i * sgnB (x i)) * (c j * sgnB (x j)))
      = ∑ i : Fin m, ∑ j : Fin m, c i * c j * bExp (fun x => sgnB (x i) * sgnB (x j)) := by
          unfold bExp
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ i : Fin m, c i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [horth i]; simp; exact (sq (c i)).symm

/-- Exact closed form `L_LTI(T, a, b) = (b a^T - 1)² + b² ∑_{k<T} a^{2k}`. -/
theorem ltiCopyLoss_exact (T : ℕ) (a b : ℝ) :
    ltiCopyLoss T a b = (b * a ^ T - 1) ^ 2 + b ^ 2 * ∑ k : Fin T, a ^ (2 * k.val) := by
  let c : Fin (T + 1) → ℝ := Fin.cons (b * a ^ T - 1) (fun k => b * a ^ k.val)
  have hsum : ∀ x : Fin (T + 1) → Bool,
      ltiState T a b (sgnB (x 0)) (fun k => sgnB (x k.succ)) - sgnB (x 0) =
        ∑ i : Fin (T + 1), c i * sgnB (x i) := fun x => by
    rw [Fin.sum_univ_succ]; simp only [c, Fin.cons_zero, Fin.cons_succ, ltiState]
    rw [Finset.mul_sum]; ring
  unfold ltiCopyLoss
  simp_rw [hsum]
  rw [bExp_linear_sq c, Fin.sum_univ_succ]
  simp only [c, Fin.cons_zero, Fin.cons_succ]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm k.val 2]

/-- **Universal Stable-LTI Collapse Theorem**: for ALL `T ≥ 1`, ALL `|a| ≤ 1`, and ALL `b ∈ ℝ`,
`L_LTI(T, a, b) ≥ T / (T + 1)` (random guessing collapse!). -/
theorem lti_stable_copy_loss_lower (T : ℕ) (a b : ℝ) (ha : |a| ≤ 1) :
    (T : ℝ) / ((T : ℝ) + 1) ≤ ltiCopyLoss T a b := by
  rw [ltiCopyLoss_exact]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  set S : ℝ := ∑ k : Fin T, a ^ (2 * k.val)
  have hS_ge : (T : ℝ) * a ^ (2 * T) ≤ S := by
    calc (T : ℝ) * a ^ (2 * T)
        = ∑ _k : Fin T, a ^ (2 * T) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin T, a ^ (2 * k.val) := Finset.sum_le_sum fun k _ => by
            have hk : k.val ≤ T := k.isLt.le
            have : (a ^ 2) ^ T ≤ (a ^ 2) ^ k.val := pow_le_pow_of_le_one (sq_nonneg a) ha2 hk
            simpa only [← pow_mul] using this
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hpow_nn : 0 ≤ a ^ (2 * T) := by rw [pow_mul]; positivity
  -- Show `(b a^T - 1)² + T b² a^{2T} ≥ T / (T + 1)` by exact completing the square!
  have hsq : 0 ≤ ((T : ℝ) + 1) * (b * a ^ T - 1 / ((T : ℝ) + 1)) ^ 2 := by positivity
  have hid : (b * a ^ T - 1) ^ 2 + b ^ 2 * ((T : ℝ) * a ^ (2 * T)) - (T : ℝ) / ((T : ℝ) + 1) =
      ((T : ℝ) + 1) * (b * a ^ T - 1 / ((T : ℝ) + 1)) ^ 2 := by
    have hpow2 : a ^ (2 * T) = (a ^ T) ^ 2 := by rw [mul_comm, pow_mul]
    have hne : (T : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hne]; rw [hpow2]; ring
  have hmul : b ^ 2 * ((T : ℝ) * a ^ (2 * T)) ≤ b ^ 2 * S :=
    mul_le_mul_of_nonneg_left hS_ge (sq_nonneg b)
  linarith [hsq, hid, hmul]

/-- Sharp contrast for unstable LTI poles `1 < |a|` with `b a^T = 1`: exact zero-distractor signal
recall at `T`, yet exponential sensitivity blowup `|h_{2T}(s,0) - h_{2T}(-s,0)| = 2 |a|^T`! -/
theorem lti_unstable_sensitivity_blowup (T : ℕ) {a b : ℝ} (hb : b * a ^ T = 1) (s : ℝ) :
    |ltiState (2 * T) a b s (fun _ => 0) - ltiState (2 * T) a b (-s) (fun _ => 0)| =
      2 * |a| ^ T * |s| := by
  simp only [ltiState, mul_zero, Finset.sum_const_zero, add_zero]
  have hsplit : a ^ (2 * T) = a ^ T * a ^ T := by rw [← pow_add, two_mul]
  rw [hsplit, show b * (a ^ T * a ^ T) * s - b * (a ^ T * a ^ T) * (-s) =
      2 * (b * a ^ T) * a ^ T * s by ring, hb, mul_one, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]

/-- Logistic sigmoid `σ(z) = (1 + exp (-z))⁻¹`. -/
noncomputable def selSigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

lemma selSigmoid_bounds (z : ℝ) : 0 < selSigmoid z ∧ selSigmoid z < 1 := by
  unfold selSigmoid
  have hp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

lemma one_sub_selSigmoid (z : ℝ) : 1 - selSigmoid z = selSigmoid (-z) := by
  unfold selSigmoid
  have h1 : 0 < 1 + Real.exp (-z) := by positivity
  rw [neg_neg]
  have h2 : 0 < 1 + Real.exp z := by positivity
  field_simp [h1.ne', h2.ne']
  have hmul : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith

lemma hasDerivAt_selSigmoid (z : ℝ) :
    HasDerivAt selSigmoid (selSigmoid z * (1 - selSigmoid z)) z := by
  unfold selSigmoid
  have hd : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t)) (-Real.exp (-z)) z :=
    (((hasDerivAt_id z).neg.exp).const_add 1).congr_deriv (by simp)
  have hinv := hd.inv (by positivity : 1 + Real.exp (-z) ≠ 0)
  refine hinv.congr_deriv ?_
  have hne : 1 + Real.exp (-z) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Closed-form final state of the input-dependent gated selective-SSM (`a(c) = σ(α c), b = 1 - a`)
on token `0` (`c = -1`, write) and tokens `1..T` (`c = +1`, hold). -/
noncomputable def selState (T : ℕ) (α s : ℝ) (d : Fin T → ℝ) : ℝ :=
  let p := selSigmoid α
  p ^ (T + 1) * s + (1 - p) * ∑ k : Fin T, p ^ k.val * d k

/-- **Universal BIBO Stability**: for ALL `T, α` and ALL `|s| ≤ 1, |d_k| ≤ 1`, `|selState| ≤ 1`. -/
theorem selState_bibo_stable (T : ℕ) (α s : ℝ) (d : Fin T → ℝ)
    (hs : |s| ≤ 1) (hd : ∀ k : Fin T, |d k| ≤ 1) :
    |selState T α s d| ≤ 1 := by
  dsimp only [selState]
  set p := selSigmoid α
  obtain ⟨hp0, hp1⟩ := selSigmoid_bounds α
  have hgeom : (1 - p) * ∑ k : Fin T, p ^ k.val = 1 - p ^ T :=
    one_sub_mul_geom_sum p T
  calc |p ^ (T + 1) * s + (1 - p) * ∑ k : Fin T, p ^ k.val * d k|
      ≤ |p ^ (T + 1) * s| + |(1 - p) * ∑ k : Fin T, p ^ k.val * d k| := abs_add_le _ _
    _ ≤ p ^ (T + 1) * 1 + (1 - p) * ∑ k : Fin T, p ^ k.val * 1 := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hp0.le _)]
            exact mul_le_mul_of_nonneg_left hs (pow_nonneg hp0.le _)
          · rw [abs_mul, abs_of_nonneg (by linarith)]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            calc |∑ k : Fin T, p ^ k.val * d k|
                ≤ ∑ k : Fin T, |p ^ k.val * d k| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : Fin T, p ^ k.val * 1 := Finset.sum_le_sum fun k _ => by
                    rw [abs_mul, abs_of_nonneg (pow_nonneg hp0.le _)]
                    exact mul_le_mul_of_nonneg_left (hd k) (pow_nonneg hp0.le _)
    _ = p ^ (T + 1) + (1 - p ^ T) := by simp_rw [mul_one]; rw [hgeom]
    _ ≤ 1 := by
          have : p ^ (T + 1) ≤ p ^ T := by rw [pow_succ]; nlinarith [pow_nonneg hp0.le T]
          linarith

/-- Expected copy-with-distractors MSE `𝔼[(selState - s)²]` over uniform `{±1}^{T+1}`. -/
noncomputable def selCopyLoss (T : ℕ) (α : ℝ) : ℝ :=
  bExp (fun x : Fin (T + 1) → Bool =>
    (selState T α (sgnB (x 0)) (fun k => sgnB (x k.succ)) - sgnB (x 0)) ^ 2)

/-- Exact closed form in `p = σ(α)`:
`L_sel(T, α) = (1 - p^{T+1})² + ((1 - p) / (1 + p)) (1 - p^{2T})`. -/
theorem selCopyLoss_exact (T : ℕ) (α : ℝ) :
    let p := selSigmoid α
    selCopyLoss T α = (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T)) := by
  intro p
  obtain ⟨hp0, hp1⟩ := selSigmoid_bounds α
  let c : Fin (T + 1) → ℝ := Fin.cons (p ^ (T + 1) - 1) (fun k => (1 - p) * p ^ k.val)
  have hsum : ∀ x : Fin (T + 1) → Bool,
      selState T α (sgnB (x 0)) (fun k => sgnB (x k.succ)) - sgnB (x 0) =
        ∑ i : Fin (T + 1), c i * sgnB (x i) := fun x => by
    rw [Fin.sum_univ_succ]; simp only [c, Fin.cons_zero, Fin.cons_succ, selState]
    rw [Finset.mul_sum]; simp_rw [mul_assoc]; ring
  unfold selCopyLoss
  simp_rw [hsum]
  rw [bExp_linear_sq c, Fin.sum_univ_succ]
  simp only [c, Fin.cons_zero, Fin.cons_succ]
  have hterm1 : (p ^ (T + 1) - 1) ^ 2 = (1 - p ^ (T + 1)) ^ 2 := by ring
  have hgeom : (1 - p ^ 2) * ∑ k : Fin T, (p ^ 2) ^ k.val = 1 - p ^ (2 * T) := by
    have h := one_sub_mul_geom_sum (p ^ 2) T
    rwa [← pow_mul] at h
  have hterm2 : ∑ k : Fin T, ((1 - p) * p ^ k.val) ^ 2 =
      ((1 - p) / (1 + p)) * (1 - p ^ (2 * T)) := by
    have hsum_eq : ∑ k : Fin T, ((1 - p) * p ^ k.val) ^ 2 =
        (1 - p) ^ 2 * ∑ k : Fin T, (p ^ 2) ^ k.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm k.val 2, pow_mul]
    rw [hsum_eq]
    have h1p : 0 < 1 + p := by linarith
    have h1mp : 0 < 1 - p := by linarith
    have h1p2 : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
    have hdiv : ∑ k : Fin T, (p ^ 2) ^ k.val = (1 - p ^ (2 * T)) / ((1 - p) * (1 + p)) := by
      rw [eq_div_iff (mul_ne_zero h1mp.ne' h1p.ne'), mul_comm, ← h1p2, hgeom]
    rw [hdiv]; field_simp [h1mp.ne', h1p.ne']
  rw [hterm1, hterm2]

/-- Exact derivative of the selective-SSM loss w.r.t. `α`:
**strictly negative for ALL `T ≥ 1` and ALL `α ∈ ℝ` (zero saddles, zero local minima!)**. -/
noncomputable def selCopyGrad (T : ℕ) (α : ℝ) : ℝ :=
  let p := selSigmoid α
  (-2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1)) -
    2 * (1 - p ^ (2 * T)) / (1 + p) ^ 2 -
    2 * (T : ℝ) * p ^ (2 * T - 1) * ((1 - p) / (1 + p))) * (p * (1 - p))

theorem hasDerivAt_selCopyLoss (T : ℕ) (hT : 1 ≤ T) (α : ℝ) :
    HasDerivAt (selCopyLoss T) (selCopyGrad T α) α ∧ selCopyGrad T α < 0 := by
  let g : ℝ → ℝ := fun p => (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))
  have hfn : selCopyLoss T = fun z => g (selSigmoid z) :=
    funext fun z => selCopyLoss_exact T z
  rw [hfn]
  set p := selSigmoid α
  obtain ⟨hp0, hp1⟩ := selSigmoid_bounds α
  have h1p : 0 < 1 + p := by linarith
  have hg1 : HasDerivAt (fun q : ℝ => (1 - q ^ (T + 1)) ^ 2)
      (-2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1))) p := by
    have h := ((hasDerivAt_pow (T + 1) p).const_sub 1).pow 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]; ring
  have hrat : HasDerivAt (fun q : ℝ => (1 - q) / (1 + q)) (-2 / (1 + p) ^ 2) p := by
    have h := ((hasDerivAt_id p).const_sub 1).div ((hasDerivAt_id p).const_add 1) h1p.ne'
    refine h.congr_deriv ?_
    dsimp only [id]; field_simp [h1p.ne']; ring
  have hg2 := hrat.mul ((hasDerivAt_pow (2 * T) p).const_sub 1)
  have hg : HasDerivAt g
      (-2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1)) -
        2 * (1 - p ^ (2 * T)) / (1 + p) ^ 2 -
        2 * (T : ℝ) * p ^ (2 * T - 1) * ((1 - p) / (1 + p))) p := by
    refine (hg1.add hg2).congr_deriv ?_
    simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
  have hcomp := hg.comp α (hasDerivAt_selSigmoid α)
  have hd : HasDerivAt (fun z => g (selSigmoid z)) (selCopyGrad T α) α :=
    hcomp.congr_deriv rfl
  have hneg : selCopyGrad T α < 0 := by
    dsimp only [selCopyGrad]
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have h1mp : 0 < 1 - p := by linarith
    have h1m1 : 0 < 1 - p ^ (T + 1) := by linarith [pow_lt_one₀ hp0.le hp1 (n := T + 1) (by omega)]
    have h1m2 : 0 < 1 - p ^ (2 * T) := by linarith [pow_lt_one₀ hp0.le hp1 (n := 2 * T) (by omega)]
    have h1 : 0 < 2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1)) := by positivity
    have h2 : 0 < 2 * (1 - p ^ (2 * T)) / (1 + p) ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (T : ℝ) * p ^ (2 * T - 1) * ((1 - p) / (1 + p)) := by positivity
    have h4 : 0 < p * (1 - p) := by positivity
    nlinarith
  exact ⟨hd, hneg⟩

/-- One GD step on the selective-SSM gating parameter `α`. -/
noncomputable def selStep (T : ℕ) (η α : ℝ) : ℝ := α - η * selCopyGrad T α

/-- **Global `O(t^{-1/2})` GD Convergence of Data-Dependent Selective-SSM (Mamba)**:
for ALL `T ≥ 1`, ALL `α₀ ≥ 0`, and ALL `η > 0`, GD strictly increases `α_t`, guarantees
`e^{2 α_t} ≥ e^{2 α₀} + (η / 8) t`, `1 - σ(α_t) ≤ (e^{2 α₀} + η t / 8)^{-1/2}`, and
`L_sel(T, α_t) ≤ ((T + 1)² + 1) / √(e^{2 α₀} + η t / 8) → 0`! -/
theorem sel_ssm_gd_global_convergence (T : ℕ) (hT : 1 ≤ T) {η α₀ : ℝ}
    (hη : 0 < η) (hα₀ : 0 ≤ α₀) (t : ℕ) :
    let α := (selStep T η)^[t] α₀
    α₀ ≤ α ∧
    Real.exp (2 * α₀) + (η / 8) * (t : ℝ) ≤ Real.exp (2 * α) ∧
    1 - selSigmoid α ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ ∧
    selCopyLoss T α ≤ (((T : ℝ) + 1) ^ 2 + 1) /
      Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)) := by
  intro α
  have hind : ∀ k : ℕ,
      let ak := (selStep T η)^[k] α₀
      α₀ ≤ ak ∧ Real.exp (2 * α₀) + (η / 8) * (k : ℝ) ≤ Real.exp (2 * ak) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨hαk, hexpk⟩ := ih
        set ak := (selStep T η)^[k] α₀
        set p := selSigmoid ak
        obtain ⟨hp0, hp1⟩ := selSigmoid_bounds ak
        have hp_half : (1 / 2 : ℝ) ≤ p := by
          dsimp only [p, selSigmoid]
          have h1 : Real.exp (-ak) ≤ 1 :=
            (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by positivity) (by linarith)
        have h1mp_ge : (1 / 2 : ℝ) * Real.exp (-ak) ≤ 1 - p := by
          rw [show 1 - p = Real.exp (-ak) / (1 + Real.exp (-ak)) by
            dsimp only [p, selSigmoid]
            have hne : 1 + Real.exp (-ak) ≠ 0 := by positivity
            field_simp [hne]; ring]
          have h1 : Real.exp (-ak) ≤ 1 :=
            (Real.exp_le_exp.mpr (by linarith)).trans_eq Real.exp_zero
          rw [div_eq_mul_inv]
          calc (1 / 2 : ℝ) * Real.exp (-ak) = Real.exp (-ak) * (2 : ℝ)⁻¹ := by ring
            _ ≤ Real.exp (-ak) * (1 + Real.exp (-ak))⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith))
                  (Real.exp_pos _).le
        have hgrad_le : selCopyGrad T ak ≤ -((1 / 4 : ℝ) * (1 - p) ^ 2) := by
          dsimp only [selCopyGrad]
          have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
          have hpT_le : p ^ (2 * T) ≤ p := by
            have : 1 ≤ 2 * T := by omega
            simpa only [pow_one] using pow_le_pow_of_le_one hp0.le hp1.le this
          have h1mp_nn : 0 ≤ 1 - p := by linarith
          have h1mp1_nn : 0 ≤ 1 - p ^ (T + 1) := by linarith [pow_le_one₀ hp0.le hp1.le (n := T + 1)]
          have hterm1 : 0 ≤ 2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1)) := by positivity
          have hterm3 : 0 ≤ 2 * (T : ℝ) * p ^ (2 * T - 1) * ((1 - p) / (1 + p)) := by positivity
          have hterm2 : (1 / 2 : ℝ) * (1 - p) ≤ 2 * (1 - p ^ (2 * T)) / (1 + p) ^ 2 := by
            have hnum : 1 - p ≤ 1 - p ^ (2 * T) := by linarith
            have hden : (1 + p) ^ 2 ≤ 4 := by nlinarith
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have hmag : (1 / 2 : ℝ) * (1 - p) ≤
              2 * ((T : ℝ) + 1) * p ^ T * (1 - p ^ (T + 1)) +
              2 * (1 - p ^ (2 * T)) / (1 + p) ^ 2 +
              2 * (T : ℝ) * p ^ (2 * T - 1) * ((1 - p) / (1 + p)) := by linarith
          have hmul := mul_le_mul hmag (by nlinarith : (1 / 2 : ℝ) * (1 - p) ≤ p * (1 - p))
            (by positivity) (by linarith [hterm1, hterm2, hterm3])
          nlinarith
        have hstep_ge : (η / 16) * Real.exp (-(2 * ak)) ≤ -(η * selCopyGrad T ak) := by
          have hsq : (1 / 4 : ℝ) * Real.exp (-(2 * ak)) ≤ (1 - p) ^ 2 := by
            have h := pow_le_pow_left₀ (by positivity) h1mp_ge 2
            rw [mul_pow, ← Real.exp_nat_mul] at h
            norm_num at h; exact h
          nlinarith
        have hα' : α₀ ≤ selStep T η ak := by dsimp only [selStep]; nlinarith
        have hexp' : Real.exp (2 * α₀) + (η / 8) * ((k + 1 : ℕ) : ℝ) ≤
            Real.exp (2 * selStep T η ak) := by
          dsimp only [selStep]
          have hlin : 1 + 2 * (-(η * selCopyGrad T ak)) ≤
              Real.exp (2 * (-(η * selCopyGrad T ak))) := by
            linarith [Real.add_one_le_exp (2 * (-(η * selCopyGrad T ak)))]
          calc Real.exp (2 * α₀) + (η / 8) * ((k + 1 : ℕ) : ℝ)
              = (Real.exp (2 * α₀) + (η / 8) * (k : ℝ)) + η / 8 := by push_cast; ring
            _ ≤ Real.exp (2 * ak) + η / 8 := by linarith
            _ = Real.exp (2 * ak) * (1 + (η / 8) * Real.exp (-(2 * ak))) := by
                  rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add, add_neg_cancel,
                    Real.exp_zero, mul_one]
            _ ≤ Real.exp (2 * ak) * (1 + 2 * (-(η * selCopyGrad T ak))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ ≤ Real.exp (2 * ak) * Real.exp (2 * (-(η * selCopyGrad T ak))) :=
                  mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
            _ = Real.exp (2 * (ak - η * selCopyGrad T ak)) := by
                  rw [← Real.exp_add]; congr 1; ring
        exact ⟨hα', hexp'⟩
  obtain ⟨hα, hexp⟩ := hind t
  set p := selSigmoid α
  obtain ⟨hp0, hp1⟩ := selSigmoid_bounds α
  have h1mp_le : 1 - p ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ := by
    have h1 : 1 - p ≤ Real.exp (-α) := by
      rw [show 1 - p = Real.exp (-α) / (1 + Real.exp (-α)) by
        dsimp only [p, selSigmoid]
        have hne : 1 + Real.exp (-α) ≠ 0 := by positivity
        field_simp [hne]; ring]
      exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-α)])
    have hsq : Real.exp (-α) ^ 2 ≤ (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))⁻¹ := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * -α = -(2 * α) by push_cast; ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) hexp
    have h2 : Real.exp (-α) ≤ (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ := by
      have hrhs_sq : ((Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹) ^ 2 =
          (Real.exp (2 * α₀) + (η / 8) * (t : ℝ))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      exact le_of_sq_le_sq (hsq.trans_eq hrhs_sq.symm) (by positivity)
    exact h1.trans h2
  have hloss : selCopyLoss T α ≤
      (((T : ℝ) + 1) ^ 2 + 1) / Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)) := by
    rw [selCopyLoss_exact]
    have hbern : 1 - p ^ (T + 1) ≤ ((T : ℝ) + 1) * (1 - p) := by
      have h : ∀ m : ℕ, 1 - p ^ m ≤ (m : ℝ) * (1 - p) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, Nat.cast_succ]
            have : p ^ m ≤ 1 := pow_le_one₀ hp0.le hp1.le
            nlinarith
      simpa only [Nat.cast_add, Nat.cast_one] using h (T + 1)
    have hterm1 : (1 - p ^ (T + 1)) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 * (1 - p) := by
      have hnn : 0 ≤ 1 - p ^ (T + 1) := by linarith [pow_le_one₀ hp0.le hp1.le (n := T + 1)]
      have hsq : (1 - p ^ (T + 1)) ^ 2 ≤ (((T : ℝ) + 1) * (1 - p)) ^ 2 :=
        pow_le_pow_left₀ hnn hbern 2
      have h1mp_sq : (1 - p) ^ 2 ≤ 1 - p := by nlinarith
      rw [mul_pow] at hsq
      nlinarith [sq_nonneg ((T : ℝ) + 1)]
    have hterm2 : ((1 - p) / (1 + p)) * (1 - p ^ (2 * T)) ≤ 1 - p := by
      have h1 : (1 - p) / (1 + p) ≤ 1 - p := div_le_self (by linarith) (by linarith)
      have h2 : 1 - p ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hp0.le (2 * T)]
      have h3 : 0 ≤ 1 - p ^ (2 * T) := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]
      exact (mul_le_mul h1 h2 h3 (by linarith)).trans_eq (mul_one _)
    calc (1 - p ^ (T + 1)) ^ 2 + ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))
        ≤ (((T : ℝ) + 1) ^ 2 + 1) * (1 - p) := by linarith
      _ ≤ (((T : ℝ) + 1) ^ 2 + 1) * (Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left h1mp_le (by positivity)
      _ = (((T : ℝ) + 1) ^ 2 + 1) / Real.sqrt (Real.exp (2 * α₀) + (η / 8) * (t : ℝ)) :=
          (div_eq_mul_inv _ _).symm
  exact ⟨hα, hexp, h1mp_le, hloss⟩

/-- **A42 Concrete Quantitative Witness (`y = c · s` MoE & `T = 10` Selective-SSM)**:
1. Dense linear predictor has exact conflict floor `≥ 1/2` on `switchX, switchY`, while symmetric
   2-expert input-dependent MoE auto-balances `L_aux = 1` identically, achieves global exponential
   convergence `L_t ≤ (1 - 9/256)^{2t} L₀` at `lamW = 0, η = 1/16, (β₀, w₀) = (1, 1/2)`, and
   under WD `lamW = 1/4, η = 1/64` drives emergent hard routing `p_0(+1) ≥ 1 - (e² + t/1024)⁻¹ → 1`!
2. For copy-with-distractors horizon `T = 10`, EVERY stable LTI SSM (`|a| ≤ 1`) collapses to
   `L_LTI ≥ 10/11`, while input-dependent selective-SSM stays `|h_t| ≤ 1` globally, achieves strict
   descent at every step from `α₀ = 0, η = 1`, and beats `1/2 < 10/11` explicitly once `t ≥ 480000`
   (and `L_sel → 0` as `t → ∞`)! -/
theorem a42_mtmoe_and_selssm_witness :
    (∀ ws wc b : ℝ, (2 : ℝ)⁻¹ ≤ (2 * (4 : ℝ))⁻¹ *
      ∑ i : Fin 4, (ws * switchX i 0 + wc * switchX i 1 + b - switchY i) ^ 2) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 16) 0)^[t] (1, 1 / 2)
      mtMoeBatchAuxLoss ![![0, p.1], ![0, -p.1]] switchX = 1 ∧
      (2 : ℝ)⁻¹ * (Real.tanh p.1 * p.2 - 1) ^ 2 ≤
        (1 - (9 / 256 : ℝ)) ^ (2 * t) * ((2 : ℝ)⁻¹ * (Real.tanh 1 * (1 / 2) - 1) ^ 2)) ∧
    (∀ t : ℕ,
      let p := (moe2Step (1 / 64) (1 / 4))^[t] (1, 1 / 2)
      1 - (Real.exp 2 + (t : ℝ) / 1024)⁻¹ ≤ moeRouter ![p.1, -p.1] 0) ∧
    (∀ a b : ℝ, |a| ≤ 1 → (10 / 11 : ℝ) ≤ ltiCopyLoss 10 a b) ∧
    (∀ t : ℕ,
      let α := (selStep 10 1)^[t] 0
      (∀ s d, |s| ≤ 1 → (∀ k : Fin 10, |d k| ≤ 1) → |selState 10 α s d| ≤ 1) ∧
      selCopyLoss 10 α ≤ (122 : ℝ) / Real.sqrt (1 + (t : ℝ) / 8)) ∧
    (∃ t : ℕ, selCopyLoss 10 ((selStep 10 1)^[t] 0) < (1 / 2 : ℝ)) := by
  refine ⟨fun ws wc b => (dense_linear_task_switch_lower ws wc b).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro t p
    have hτ1 : (3 / 4 : ℝ) < Real.tanh 1 := tanh_one_gt_three_fourths
    have hτ1_pos : 0 < Real.tanh 1 := by linarith
    have hη_ub : (1 / 16 : ℝ) * ((Real.tanh 1)⁻¹ + 1) ^ 2 ≤ 1 := by
      have hinv : (Real.tanh 1)⁻¹ ≤ 4 / 3 := by
        rw [inv_le_iff_one_le_mul₀ hτ1_pos]; linarith
      nlinarith [inv_nonneg.mpr hτ1_pos.le]
    have hres := moe2_zero_wd_global_exp_conv (η := 1 / 16) (β₀ := 1) (w₀ := 1 / 2)
      one_pos (by norm_num) (by linarith [tanh_lt_one 1]) (by norm_num) hη_ub t
    refine ⟨(moe2_task_switch_exact p.1 p.2).2.1, hres.2.2.2.2.trans ?_⟩
    have hbase : 1 - (1 / 16 : ℝ) * Real.tanh 1 ^ 2 ≤ 1 - 9 / 256 := by nlinarith
    have hnn : 0 ≤ 1 - (1 / 16 : ℝ) * Real.tanh 1 ^ 2 := by nlinarith [tanh_lt_one 1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hbase (2 * t)) (by positivity)
  · intro t p
    have hr₀ : (1 / 4 : ℝ) / 4 ≤ 1 - Real.tanh 1 * (1 / 2) := by linarith [tanh_lt_one 1]
    have hres := moe2_with_wd_hard_routing_emergence (η := 1 / 64) (lamW := 1 / 4)
      (β₀ := 1) (w₀ := 1 / 2) le_rfl (by norm_num) (by norm_num) le_rfl hr₀
      (by norm_num) (by norm_num) t
    have h := hres.2.2.2.2.2
    have heq : Real.exp (2 * (1 : ℝ)) + ((1 / 64 : ℝ) * (1 / 4 : ℝ) / 4) * (t : ℝ) =
        Real.exp 2 + (t : ℝ) / 1024 := by rw [mul_one]; ring
    rwa [heq] at h
  · intro a b ha
    have := lti_stable_copy_loss_lower 10 a b ha
    norm_num at this; exact this
  · intro t α
    refine ⟨fun s d hs hd => selState_bibo_stable 10 α s d hs hd, ?_⟩
    have h := (sel_ssm_gd_global_convergence 10 (by norm_num) (η := 1) (α₀ := 0)
      one_pos le_rfl t).2.2.2
    refine h.trans_eq ?_
    have hnum : ((10 : ℝ) + 1) ^ 2 + 1 = 122 := by norm_num
    have hden : Real.exp (2 * (0 : ℝ)) + (1 / 8 : ℝ) * (t : ℝ) = 1 + (t : ℝ) / 8 := by
      rw [mul_zero, Real.exp_zero]; ring
    simp only [Nat.cast_ofNat, hnum, hden]
  · refine ⟨480000, ?_⟩
    have h := (sel_ssm_gd_global_convergence 10 (by norm_num) (η := 1) (α₀ := 0)
      one_pos le_rfl 480000).2.2.2
    have hbd : (122 : ℝ) / Real.sqrt (1 + (480000 : ℝ) / 8) < 1 / 2 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have hsq : (244 : ℝ) ^ 2 < 1 + (480000 : ℝ) / 8 := by norm_num
      have : (244 : ℝ) < Real.sqrt (1 + (480000 : ℝ) / 8) := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (480000 : ℝ) / 8),
                   Real.sqrt_nonneg (1 + (480000 : ℝ) / 8)]
      linarith
    have h' : selCopyLoss 10 ((selStep 10 1)^[480000] 0) ≤
        (122 : ℝ) / Real.sqrt (1 + (480000 : ℝ) / 8) :=
      h.trans_eq (by norm_num)
    exact h'.trans_lt hbd

end TheoryLab.NNSubRiemannian.A42MoESSM
