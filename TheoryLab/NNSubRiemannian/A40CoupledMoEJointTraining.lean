import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE
import TheoryLab.NNSubRiemannian.A37SelectiveSSMAndLearnedMoE

/-!
# A40 (`A-5` | `A07 × A37`):
# Coupled Task + Load-Balancing MoE Joint Training Trajectories,
# Exact `λ_crit` Phase Transition, KL Lyapunov & Starved-Expert Extinction

Advances `FRAMEWORK.md` **`A-5`** (*"open: coupled task+aux MoE trajectories with jointly trained
expert weights"*), directly reusing `A07` (`moeAuxLoss`, `moeRouter`,
`moe_aux_loss_variance_and_bounds`, `moe_aux_loss_grad_and_restoring_force`) and `A37`
(`moeTaskLoss`, `moeRouterStep`, `hasDerivAt_moeTaskLoss_plus_aux`).

**Self-Correction Caught by Lean 4**:
During formalization, Lean 4 refuted an initial draft claim that the softmax partition ratio
`Z' = ∑ p_k exp(δ_k) ≤ 1` (counterexample: `E = 3, r = (0, 0, 1), λ = 1.01, p = (0.001, 0.399, 0.6)`
yields `∑ p_k δ_k > 0` and `Z' > 1`, temporarily dipping `p₀` before recovery!). Replacing it with
the **exact KL Lyapunov identity**
`D_KL(p* ‖ p') - D_KL(p* ‖ p) ≤ -(η λ E / 2) Var_p(p - p*) ≤ 0`
simultaneously removes the bug, eliminates the `1/72` and `1/288` step-size constants, and
strengthens Theorem 2a/2b to the **exact sharp threshold** `lam > r̄_unif - r_min`!

1. **Exact Potential Equivalence & Sharp Simplex Minimizers**:
   - `hasDerivAt_moeJointPotential`: `moeRouterStep` is exact GD on
     `moeJointPotential lam r p = moeTaskLoss r p + (lam / 2) * moeAuxLoss p p`.
   - `moeJointPotential_strong_convex_diff`, `moeJointPotential_interior_minimizer`
     (exact Pareto `moeAuxLoss = 1 + Var(r)/lam²`, `moeTaskLoss = -r̄_unif - Var(r)/lam`),
     `moeJointPotential_collapse_minimizer` (vertex `e_{e₀}` for `lam * E < Δ`).
2. **KL-Lyapunov Global Convergence & Subcritical Collapse (Exact `λ_crit` Phase Transition)**:
   - `klDiv`, `klDiv_pinsker_l2` (`(1/2) ‖p - q‖₂² ≤ D_KL(q ‖ p)`), `klDiv_chi2_upper`,
     `klDiv_coord_lower` (exact positive floor from bounded KL).
   - `moeRouterStep_kl_descent`: exact universal KL descent
     `D_KL(p* ‖ p') - D_KL(p* ‖ p) ≤ -(η λ E / 2) Var_p(p - p*)` for ALL `lam > r̄_unif - r_min`,
     `0 < η ≤ 1/(4 λ E)`, `η (λ E + R) ≤ 1/2`.
   - `moe_coupled_aux_noncollapse_and_convergence`: universal invariant floor `c₀ > 0`, global
     geometric decay of `D_KL(p* ‖ p_t)` and `‖p_t - p*‖₂²`, and `moeAuxLoss → 1 + Var(r)/lam²`.
   - `moe_coupled_subcritical_collapse`: for `E ≥ 2, 0 ≤ lam, lam * E < Δ`, basin
     `G * (1 - p_{e₀}(0)) ≤ Δ - lam * E` (`G = lam * E + R`), proves monotonic `p_{e₀}(t)`,
     explicit `O(1/t)` collapse in `D_KL(e_{e₀} ‖ p_t)`, `p_{e₀}(t) → 1`, and `moeAuxLoss → E`.
3. **Jointly Trained `(s_t, w_t)` Experts + Router + Weight Decay + Aux Loss**:
   - `moeJointLoss`, `moeJointStep`, `hasDerivAt_moeJointLoss_w_and_s`.
   - `moe_joint_no_aux_collapse_and_extinction`: at `lam = 0`, `0 < lamW ≤ 1/6`, symmetric target
     `‖y_e‖₂² = M > 0`, zero expert init `w_e(0) = 0`, equal non-winner initial logits, and
     `p_{e₀}(0) ≥ 1 - lamW/2`, proves monotonic `p_{e₀}(t) → 1` (`O(1/t)`), `moeAuxLoss → E`,
     `w_{e₀}(t) → (1/(1+lamW)) y_{e₀}`, and **complete starved-expert extinction**
     `∀ e ≠ e₀, ‖w_e(t)‖₂² → 0`.
   - `moe_joint_aux_noncollapse`: for `D_KL(unif ‖ p₀) ≤ 1/(2E)`, `w₀ = 0`, `∀ e, ‖y_e‖₂² ≤ B²`,
     and `200 * E * (B²/2)² ≤ lam²`, proves uniform ball invariance, invariant floor
     `p_e(t) ≥ 1/(5E)`, and explicit weight-decay non-extinction lower bound on `α_t e`.
   - `moe_joint_aux_zero_wd_convergence`: at `lamW = 0`, arbitrary `w₀` in the `B`-ball around `y`,
     proves simultaneous exponential learning `‖w_t e - y e‖₂² → 0`, exponential KL balancing
     `D_KL(unif ‖ p_t) ≤ C γ^t → 0`, `p_t e → 1/E`, and `moeAuxLoss → 1`.
4. **Concrete Witness (`a40_coupled_moe_witness`)**.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A37
open Filter

namespace TheoryLab.NNSubRiemannian.A40MoECoupled

/-! ### Elementary Helpers & KL Divergence API -/

private lemma moeRouter_pos' {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) (e : Fin E) :
    0 < moeRouter s e := by
  unfold moeRouter
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩)

private lemma moeRouter_sum' {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    ∑ e : Fin E, moeRouter s e = 1 := by
  have hZ : (∑ k : Fin E, Real.exp (s k)) ≠ 0 :=
    (Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩).ne'
  simp only [moeRouter, ← Finset.sum_div, div_self hZ]

private lemma moeRouter_le_one' {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) (e : Fin E) :
    moeRouter s e ≤ 1 := by
  calc moeRouter s e
      ≤ ∑ k : Fin E, moeRouter s k :=
        Finset.single_le_sum (fun k _ => (moeRouter_pos' hE s k).le) (Finset.mem_univ e)
    _ = 1 := moeRouter_sum' hE s

private lemma moeAuxLoss_le_card {E : ℕ} (p : Fin E → ℝ)
    (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    moeAuxLoss p p ≤ (E : ℝ) := by
  have hsq : ∑ e : Fin E, p e * p e ≤ ∑ e : Fin E, p e :=
    Finset.sum_le_sum fun e _ => by
      have hle1 : p e ≤ 1 :=
        (Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ e)).trans_eq hp_sum
      nlinarith only [hp_nn e, hle1]
  unfold moeAuxLoss
  nlinarith only [hsq, hp_sum, Nat.cast_nonneg (α := ℝ) E]

private lemma exp_le_quad_half {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hmul : Real.exp u * (1 - u) ≤ 1 := by
    calc Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 + u + 2 * u ^ 2) * (1 - u) := by nlinarith only [sq_nonneg u, hu]
  nlinarith only [h1, hmul, hpoly]

private lemma vecSqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ ∑ i : Fin d, v i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma vecSqNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, (c * v i) ^ 2 = c ^ 2 * ∑ i : Fin d, v i ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private lemma vecSqNorm_add_le_triangle {d : ℕ} (u v : Fin d → ℝ) :
    Real.sqrt (∑ i : Fin d, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i : Fin d, u i ^ 2) + Real.sqrt (∑ i : Fin d, v i ^ 2) := by
  have hu : 0 ≤ ∑ i : Fin d, u i ^ 2 := vecSqNorm_nonneg u
  have hv : 0 ≤ ∑ i : Fin d, v i ^ 2 := vecSqNorm_nonneg v
  have hcs : ∑ i : Fin d, u i * v i ≤
      Real.sqrt (∑ i : Fin d, u i ^ 2) * Real.sqrt (∑ i : Fin d, v i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v
    have hsq : (∑ i : Fin d, u i * v i) ^ 2 ≤
        (Real.sqrt (∑ i : Fin d, u i ^ 2) * Real.sqrt (∑ i : Fin d, v i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]; exact h
    have hnn : 0 ≤ Real.sqrt (∑ i : Fin d, u i ^ 2) * Real.sqrt (∑ i : Fin d, v i ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hnn]
  have hexp : ∑ i : Fin d, (u i + v i) ^ 2 =
      (∑ i : Fin d, u i ^ 2) + 2 * (∑ i : Fin d, u i * v i) + (∑ i : Fin d, v i ^ 2) := by
    have h : ∀ i : Fin d, (u i + v i) ^ 2 = u i ^ 2 + 2 * (u i * v i) + v i ^ 2 := fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt hu, Real.sq_sqrt hv, hexp, hcs]

private lemma quad_decay_inv_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha_nn : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ a t - c * a t ^ 2) (t : ℕ) :
    a t ≤ a 0 / (1 + c * a 0 * (t : ℝ)) := by
  by_cases h0 : a 0 = 0
  · have hz : ∀ k, a k = 0 := by
      intro k; induction k with
      | zero => exact h0
      | succ k ih => have := hstep k; rw [ih] at this; linarith [ha_nn (k + 1)]
    rw [hz t, h0]; simp
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm h0)
    induction t with
    | zero => simp
    | succ k ih =>
        have hden_k : 0 < 1 + c * a 0 * (k : ℝ) := by positivity
        have hden_k1 : 0 < 1 + c * a 0 * ((k + 1 : ℕ) : ℝ) := by positivity
        by_cases hk : a k = 0
        · have := hstep k; rw [hk] at this
          rw [show a (k + 1) = 0 by linarith [ha_nn (k + 1)]]; positivity
        · have hak_pos : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm hk)
          by_cases hk1 : a (k + 1) = 0
          · rw [hk1]; positivity
          · have hak1_pos : 0 < a (k + 1) := lt_of_le_of_ne (ha_nn (k + 1)) (Ne.symm hk1)
            have hinv_k : (a 0)⁻¹ + c * (k : ℝ) ≤ (a k)⁻¹ := by
              have h1 := (le_div_iff₀ hden_k).mp ih
              have h2 : (1 + c * a 0 * (k : ℝ)) / a 0 ≤ (a k)⁻¹ := by
                rw [div_le_iff₀ ha0_pos]
                have : (a k)⁻¹ * a 0 = a 0 / a k := by ring
                rw [this, le_div_iff₀ hak_pos]; linarith
              have h3 : (1 + c * a 0 * (k : ℝ)) / a 0 = (a 0)⁻¹ + c * (k : ℝ) := by
                field_simp [ha0_pos.ne']
              linarith
            have hstep_inv : (a k)⁻¹ + c ≤ (a (k + 1))⁻¹ := by
              have h1 : a (k + 1) * (1 + c * a k) ≤ a k := by
                have hca : 0 ≤ 1 - c * a k := by nlinarith only [hstep k, ha_nn (k + 1), hak_pos]
                have hmul : (1 - c * a k) * (1 + c * a k) ≤ 1 := by
                  nlinarith only [sq_nonneg (c * a k)]
                calc a (k + 1) * (1 + c * a k)
                    ≤ (a k * (1 - c * a k)) * (1 + c * a k) :=
                      mul_le_mul_of_nonneg_right (by linarith [hstep k]) (by positivity)
                  _ = a k * ((1 - c * a k) * (1 + c * a k)) := by ring
                  _ ≤ a k * 1 := mul_le_mul_of_nonneg_left hmul hak_pos.le
                  _ = a k := mul_one _
              have heq : (a k)⁻¹ + c = (1 + c * a k) / a k := by field_simp [hak_pos.ne']
              rw [heq, div_le_iff₀ hak_pos]
              calc 1 + c * a k = ((1 + c * a k) * a (k + 1)) / a (k + 1) := by
                    field_simp [hak1_pos.ne']
                _ ≤ a k / a (k + 1) := div_le_div_of_nonneg_right (by linarith) hak1_pos.le
                _ = (a (k + 1))⁻¹ * a k := by ring
            have hinv_k1 : (a 0)⁻¹ + c * ((k + 1 : ℕ) : ℝ) ≤ (a (k + 1))⁻¹ := by
              push_cast; linarith
            rw [le_div_iff₀ hden_k1]
            have heq : (a 0)⁻¹ + c * ((k + 1 : ℕ) : ℝ) =
                (1 + c * a 0 * ((k + 1 : ℕ) : ℝ)) / a 0 := by field_simp [ha0_pos.ne']
            rw [heq, div_le_iff₀ ha0_pos] at hinv_k1
            have := mul_le_mul_of_nonneg_right hinv_k1 hak1_pos.le
            field_simp [hak1_pos.ne'] at this; linarith

private lemma linear_recurrence_geom_bound {a : ℕ → ℝ} {α β q : ℝ}
    (ha0 : 0 ≤ a 0) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hq0 : 0 ≤ q)
    (hα1 : α < 1) (hq1 : q < 1)
    (hrec : ∀ t, a (t + 1) ≤ α * a t + β * q ^ t) :
    let M := max α q
    let γ := (1 + M) / 2
    M < γ ∧ γ < 1 ∧ 0 < γ ∧ ∀ t, a t ≤ (a 0 + β / (γ - M)) * γ ^ t := by
  intro M γ
  have hM0 : 0 ≤ M := le_trans hα0 (le_max_left α q)
  have hM1 : M < 1 := max_lt hα1 hq1
  have hMγ : M < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hγ0 : 0 < γ := by linarith
  refine ⟨hMγ, hγ1, hγ0, fun t => ?_⟩
  have hgap : 0 < γ - M := by linarith
  induction t with
  | zero => simp only [pow_zero, mul_one]; linarith [div_nonneg hβ0 hgap.le]
  | succ t ih =>
      have hqt : q ^ t ≤ γ ^ t := pow_le_pow_left₀ hq0 ((le_max_right α q).trans hMγ.le) t
      have hstep1 : α * a t ≤ M * ((a 0 + β / (γ - M)) * γ ^ t) :=
        (mul_le_mul_of_nonneg_left ih hα0).trans
          (mul_le_mul_of_nonneg_right (le_max_left α q) (by have := div_nonneg hβ0 hgap.le; positivity))
      have hstep2 : β * q ^ t ≤ β * γ ^ t := mul_le_mul_of_nonneg_left hqt hβ0
      have hcoeff : M * (a 0 + β / (γ - M)) + β ≤ γ * (a 0 + β / (γ - M)) := by
        have heq : M * (β / (γ - M)) + β = γ * (β / (γ - M)) := by
          field_simp [hgap.ne']; ring
        nlinarith only [heq, hMγ, ha0]
      calc a (t + 1) ≤ α * a t + β * q ^ t := hrec t
        _ ≤ (M * (a 0 + β / (γ - M)) + β) * γ ^ t := by linarith
        _ ≤ (γ * (a 0 + β / (γ - M))) * γ ^ t :=
            mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hγ0.le t)
        _ = (a 0 + β / (γ - M)) * γ ^ (t + 1) := by ring

private lemma tendsto_zero_of_rec_forcing {a b : ℕ → ℝ} {α β : ℝ}
    (ha_nn : ∀ t, 0 ≤ a t) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β)
    (hb_nn : ∀ t, 0 ≤ b t) (hb_lim : Tendsto b atTop (nhds 0))
    (hrec : ∀ t, a (t + 1) ≤ α * a t + β * b t) :
    Tendsto a atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hb_lim ⊢
  intro ε hε
  have h1m : 0 < 1 - α := by linarith
  rcases hb_lim (ε * (1 - α) / (2 * (β + 1))) (by positivity) with ⟨T, hT⟩
  have hbound : ∀ k : ℕ, a (T + k) ≤ α ^ k * a T + ε / 2 := by
    intro k; induction k with
    | zero => simp; linarith
    | succ k ih =>
        have hbk : b (T + k) < ε * (1 - α) / (2 * (β + 1)) := by
          have := hT (T + k) (Nat.le_add_right T k)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nn (T + k))] at this
        have hβb : β * b (T + k) ≤ (1 - α) * (ε / 2) := by
          have h1 : β * b (T + k) ≤ (β + 1) * b (T + k) := by nlinarith only [hb_nn (T + k)]
          have h2 := mul_lt_mul_of_pos_left hbk (show 0 < β + 1 by linarith)
          have h3 : (β + 1) * (ε * (1 - α) / (2 * (β + 1))) = (1 - α) * (ε / 2) := by
            field_simp [(show β + 1 ≠ 0 by linarith)]
          linarith
        calc a (T + (k + 1)) = a ((T + k) + 1) := by ring_nf
          _ ≤ α * a (T + k) + β * b (T + k) := hrec (T + k)
          _ ≤ α * (α ^ k * a T + ε / 2) + (1 - α) * (ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left ih hα0) hβb
          _ = α ^ (k + 1) * a T + ε / 2 := by ring
  have hpow : Tendsto (fun k : ℕ => α ^ k * a T) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const (a T)
  rcases Metric.tendsto_atTop.mp hpow (ε / 2) (by linarith) with ⟨K, hK⟩
  refine ⟨T + K, fun n hn => ?_⟩
  have hpk : α ^ (n - T) * a T < ε / 2 := by
    have := hK (n - T) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hα0 _) (ha_nn T))] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn n), show n = T + (n - T) by omega]
  linarith [hbound (n - T)]

/-- KL divergence `D_KL(q ‖ p) = ∑_e q_e log(q_e / p_e)` for positive simplex vectors. -/
noncomputable def klDiv {E : ℕ} (q p : Fin E → ℝ) : ℝ :=
  ∑ e : Fin E, q e * Real.log (q e / p e)

/-- Exact scalar Pinsker lower bound: `q log(q/p) + p - q ≥ (p - q)² / 2` for `0 < p ≤ 1, 0 < q ≤ 1`. -/
private lemma scalar_pinsker_lb {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (p - q) ^ 2 / 2 ≤ q * Real.log (q / p) + p - q := by
  set f : ℝ → ℝ := fun x => q * Real.log (q / x) + x - q - (x - q) ^ 2 / 2
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f ((x - q) * (1 - x) / x) x := by
    intro x hx
    have hlog : HasDerivAt (fun x : ℝ => Real.log (q / x)) (-x⁻¹) x := by
      have h1 : HasDerivAt (fun x : ℝ => Real.log q - Real.log x) (-x⁻¹) x := by
        simpa using (hasDerivAt_const x (Real.log q)).sub (Real.hasDerivAt_log hx.ne')
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => Real.log_div hq0.ne' ht.ne')
    have hsq : HasDerivAt (fun x : ℝ => (x - q) ^ 2 / 2) (x - q) x := by
      have h1 : HasDerivAt (fun x : ℝ => x - q) 1 x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_const x q)).congr_deriv (by ring)
      exact ((h1.pow 2).div_const 2).congr_deriv (by ring)
    have htot := (((hlog.const_mul q).add (hasDerivAt_id' x)).sub (hasDerivAt_const x q)).sub hsq
    refine htot.congr_deriv ?_; field_simp [hx.ne']; ring
  have hfq : f q = 0 := by simp [f, div_self hq0.ne']
  have hge : 0 ≤ f p := by
    by_cases hle : p ≤ q
    · have hanti : AntitoneOn f (Set.Icc p q) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc p q) ?_ ?_ ?_
        · intro x hx; exact (hderiv x (lt_of_lt_of_le hp0 hx.1)).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hp0 hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hp0 hx.1
          rw [(hderiv x hxpos).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2, hq1])) hxpos.le
      linarith [hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle, hfq]
    · push_neg at hle
      have hmono : MonotoneOn f (Set.Icc q p) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc q p) ?_ ?_ ?_
        · intro x hx; exact (hderiv x (lt_of_lt_of_le hq0 hx.1)).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hq0 hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxpos : 0 < x := lt_trans hq0 hx.1
          rw [(hderiv x hxpos).deriv]
          exact div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2, hp1])) hxpos.le
      linarith [hmono ⟨le_rfl, hle.le⟩ ⟨hle.le, le_rfl⟩ hle.le, hfq]
  dsimp only [f] at hge; linarith

/-- **Exact Elementary Pinsker Inequality**: `(1/2) ‖p - q‖₂² ≤ D_KL(q ‖ p)` on the interior simplex. -/
lemma klDiv_pinsker_l2 {E : ℕ} (q p : Fin E → ℝ)
    (hq0 : ∀ e, 0 < q e) (hq_sum : ∑ e : Fin E, q e = 1)
    (hp0 : ∀ e, 0 < p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    (1 / 2 : ℝ) * ∑ e : Fin E, (p e - q e) ^ 2 ≤ klDiv q p := by
  have hq1 : ∀ e, q e ≤ 1 := fun e =>
    (Finset.single_le_sum (fun k _ => (hq0 k).le) (Finset.mem_univ e)).trans_eq hq_sum
  have hp1 : ∀ e, p e ≤ 1 := fun e =>
    (Finset.single_le_sum (fun k _ => (hp0 k).le) (Finset.mem_univ e)).trans_eq hp_sum
  have hsum : ∑ e : Fin E, (p e - q e) ^ 2 / 2 ≤
      ∑ e : Fin E, (q e * Real.log (q e / p e) + p e - q e) :=
    Finset.sum_le_sum fun e _ => scalar_pinsker_lb (hq0 e) (hq1 e) (hp0 e) (hp1 e)
  have hl : ∑ e : Fin E, (p e - q e) ^ 2 / 2 = (1 / 2 : ℝ) * ∑ e : Fin E, (p e - q e) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  have hr : ∑ e : Fin E, (q e * Real.log (q e / p e) + p e - q e) = klDiv q p := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_sum, hq_sum]; unfold klDiv; ring
  linarith

/-- Exact `χ²` upper bound on KL divergence: `D_KL(q ‖ p) ≤ c₀⁻¹ ‖p - q‖₂²` whenever `∀ e, c₀ ≤ p e`. -/
lemma klDiv_chi2_upper {E : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀) (q p : Fin E → ℝ)
    (hq0 : ∀ e, 0 < q e) (hq_sum : ∑ e : Fin E, q e = 1)
    (hp_lo : ∀ e, c₀ ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    klDiv q p ≤ c₀⁻¹ * ∑ e : Fin E, (p e - q e) ^ 2 := by
  have hp0 : ∀ e, 0 < p e := fun e => lt_of_lt_of_le hc₀ (hp_lo e)
  have hle : ∀ e, q e * Real.log (q e / p e) + p e - q e ≤ c₀⁻¹ * (p e - q e) ^ 2 := fun e => by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq0 e) (hp0 e))
    have h1 : q e * Real.log (q e / p e) ≤ q e * (q e / p e - 1) :=
      mul_le_mul_of_nonneg_left hlog (hq0 e).le
    have heq : q e * (q e / p e - 1) + p e - q e = (p e - q e) ^ 2 / p e := by
      field_simp [(hp0 e).ne']; ring
    have hdiv : (p e - q e) ^ 2 / p e ≤ c₀⁻¹ * (p e - q e) ^ 2 := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hp_lo e)) (sq_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hle e
  have hr : ∑ e : Fin E, (q e * Real.log (q e / p e) + p e - q e) = klDiv q p := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp_sum, hq_sum]; unfold klDiv; ring
  rw [hr, ← Finset.mul_sum] at hsum; exact hsum

/-- Coordinatewise positivity floor from any upper bound on `D_KL(q ‖ p)`. -/
lemma klDiv_coord_lower {E : ℕ} (q p : Fin E → ℝ)
    (hq0 : ∀ e, 0 < q e) (hq_sum : ∑ e : Fin E, q e = 1)
    (hp0 : ∀ e, 0 < p e) (hp_sum : ∑ e : Fin E, p e = 1) (e : Fin E) :
    q e * Real.exp (-(klDiv q p / q e + 1)) ≤ p e := by
  have hterm : ∀ k : Fin E, -(p k - q k) ≤ q k * Real.log (q k / p k) := fun k => by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hp0 k) (hq0 k))
    have hneg : Real.log (q k / p k) = -Real.log (p k / q k) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg]
    have := mul_le_mul_of_nonneg_left hlog (hq0 k).le
    have : q k * (p k / q k - 1) = p k - q k := by field_simp [(hq0 k).ne']
    linarith
  have hrest : ∑ k ∈ Finset.univ.erase e, -(p k - q k) ≤
      ∑ k ∈ Finset.univ.erase e, q k * Real.log (q k / p k) :=
    Finset.sum_le_sum fun k _ => hterm k
  have hsum_er : ∑ k ∈ Finset.univ.erase e, -(p k - q k) = p e - q e := by
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e)
    have h2 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ e)
    simp only [neg_sub, Finset.sum_sub_distrib]; linarith
  have hqe_log : q e * Real.log (q e / p e) ≤ klDiv q p + q e := by
    have hsplit : klDiv q p = q e * Real.log (q e / p e) +
        ∑ k ∈ Finset.univ.erase e, q k * Real.log (q k / p k) :=
      (Finset.add_sum_erase Finset.univ (fun k => q k * Real.log (q k / p k)) (Finset.mem_univ e)).symm
    linarith [hrest, hsum_er, hp0 e]
  have hdiv : Real.log (q e / p e) ≤ klDiv q p / q e + 1 := by
    rw [show klDiv q p / q e + 1 = (klDiv q p + q e) / q e by field_simp [(hq0 e).ne']]
    exact (le_div_iff₀ (hq0 e)).mpr (by linarith)
  have hexp : q e / p e ≤ Real.exp (klDiv q p / q e + 1) := by
    calc q e / p e = Real.exp (Real.log (q e / p e)) := (Real.exp_log (div_pos (hq0 e) (hp0 e))).symm
      _ ≤ Real.exp (klDiv q p / q e + 1) := Real.exp_le_exp.mpr hdiv
  have hmul : q e * Real.exp (-(klDiv q p / q e + 1)) ≤
      (p e * Real.exp (klDiv q p / q e + 1)) * Real.exp (-(klDiv q p / q e + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith [(div_le_iff₀ (hp0 e)).mp hexp]) (Real.exp_pos _).le
  have hcancel : (p e * Real.exp (klDiv q p / q e + 1)) * Real.exp (-(klDiv q p / q e + 1)) =
      p e := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- Reusable algebraic rewrite for `moeRouterStep η lam r s k - s k`. -/
private lemma moeRouterStep_delta_eq {E : ℕ} (η lam : ℝ) (r s : Fin E → ℝ) (k : Fin E) :
    let p := moeRouter s
    let g : Fin E → ℝ := fun j => lam * (E : ℝ) * p j - r j
    let gBar : ℝ := ∑ j : Fin E, p j * g j
    moeRouterStep η lam r s k - s k = -η * p k * (g k - gBar) := by
  intro p g gBar
  have hgb : gBar =
      lam * (E : ℝ) * (∑ j : Fin E, p j * p j) - ∑ j : Fin E, p j * r j := by
    dsimp only [gBar, g]
    have hx : ∀ j : Fin E, p j * (lam * (E : ℝ) * p j - r j) =
        lam * (E : ℝ) * (p j * p j) - p j * r j := fun j => by ring
    simp_rw [hx, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [moeRouterStep]; rw [hgb]; dsimp only [g, p]; ring

/-- Reusable bound `|g k - gBar| ≤ lam * E + R`. -/
private lemma moeRouter_g_diff_le {E : ℕ} (hE : 0 < E) {lam R : ℝ}
    (hlam : 0 ≤ lam) (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R) (k : Fin E) :
    let p := moeRouter s
    let g : Fin E → ℝ := fun j => lam * (E : ℝ) * p j - r j
    let gBar : ℝ := ∑ j : Fin E, p j * g j
    |g k - gBar| ≤ lam * (E : ℝ) + R := by
  intro p g gBar
  have hp_pos : ∀ j, 0 < p j := moeRouter_pos' hE s
  have hp_sum : ∑ j : Fin E, p j = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ j, p j ≤ 1 := moeRouter_le_one' hE s
  have h1 : g k - gBar = ∑ j : Fin E, p j * (g k - g j) := by
    have hx : ∀ j : Fin E, p j * (g k - g j) = p j * g k - p j * g j := fun j => by ring
    simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
  rw [h1]
  calc |∑ j : Fin E, p j * (g k - g j)|
      ≤ ∑ j : Fin E, p j * |g k - g j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_pos (hp_pos j)]
    _ ≤ ∑ j : Fin E, p j * (lam * (E : ℝ) + R) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hp_pos j).le
        have hpd : |p k - p j| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith [hp_pos k, hp_le1 j], by linarith [hp_pos j, hp_le1 k]⟩
        have hrd : |r k - r j| ≤ R := by rw [abs_le]; exact ⟨by linarith [hr j k], hr k j⟩
        rw [show g k - g j = lam * (E : ℝ) * (p k - p j) - (r k - r j) by dsimp [g]; ring]
        calc |lam * (E : ℝ) * (p k - p j) - (r k - r j)|
            ≤ |lam * (E : ℝ) * (p k - p j)| + |r k - r j| := abs_sub _ _
          _ = lam * (E : ℝ) * |p k - p j| + |r k - r j| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hlam (Nat.cast_nonneg E))]
          _ ≤ lam * (E : ℝ) * 1 + R :=
              add_le_add (mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam (Nat.cast_nonneg E))) hrd
          _ = lam * (E : ℝ) + R := by ring
    _ = lam * (E : ℝ) + R := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Exact universal KL step inequality:
`D_KL(q ‖ p') - D_KL(q ‖ p) ≤ ∑_k (p_k - q_k) δ_k + 2 ∑_k p_k δ_k²` whenever `∀ k, δ_k ≤ 1/2`. -/
private lemma moeRouter_kl_step_ub {E : ℕ} (hE : 0 < E) (q s s' : Fin E → ℝ)
    (hq_sum : ∑ k : Fin E, q k = 1) (hδ : ∀ k, s' k - s k ≤ 1 / 2) :
    klDiv q (moeRouter s') - klDiv q (moeRouter s) ≤
      (∑ k : Fin E, (moeRouter s k - q k) * (s' k - s k)) +
        2 * ∑ k : Fin E, moeRouter s k * (s' k - s k) ^ 2 := by
  set p := moeRouter s
  set Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hZ_pos : 0 < Z' :=
    Finset.sum_pos (fun k _ => mul_pos (hp_pos k) (Real.exp_pos _)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hZ₀_pos : 0 < ∑ j : Fin E, Real.exp (s j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos (s j)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hratio : ∀ k, moeRouter s k / moeRouter s' k = Z' * Real.exp (-(s' k - s k)) := by
    intro k
    have hnum : ∀ j, p j * Real.exp (s' j - s j) = Real.exp (s' j) / ∑ i : Fin E, Real.exp (s i) := by
      intro j; dsimp only [p, moeRouter]; rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
    have hZ_eq : Z' = (∑ j : Fin E, Real.exp (s' j)) / ∑ i : Fin E, Real.exp (s i) := by
      dsimp only [Z']; simp_rw [hnum]; rw [← Finset.sum_div]
    have hp' : moeRouter s' k = p k * Real.exp (s' k - s k) / Z' := by
      rw [hnum k, hZ_eq, div_div_div_cancel_right₀ hZ₀_pos.ne']; rfl
    rw [hp']; field_simp [(hp_pos k).ne', hZ_pos.ne', (Real.exp_pos _).ne']
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hkl_eq : klDiv q (moeRouter s') - klDiv q p =
      -(∑ k : Fin E, q k * (s' k - s k)) + Real.log Z' := by
    unfold klDiv
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k, q k * Real.log (q k / moeRouter s' k) - q k * Real.log (q k / p k) =
        q k * Real.log Z' - q k * (s' k - s k) := by
      intro k
      by_cases hqk : q k = 0
      · simp [hqk]
      · rw [← mul_sub, ← Real.log_div (div_ne_zero hqk (moeRouter_pos' hE s' k).ne')
          (div_ne_zero hqk (hp_pos k).ne'),
          show (q k / moeRouter s' k) / (q k / p k) = p k / moeRouter s' k by
            field_simp [hqk, (moeRouter_pos' hE s' k).ne', (hp_pos k).ne'],
          hratio k, Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]; ring
  have hlogZ : Real.log Z' ≤ (∑ k : Fin E, p k * (s' k - s k)) +
      2 * ∑ k : Fin E, p k * (s' k - s k) ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hZ_pos
    have h2 : Z' ≤ ∑ k : Fin E, p k * (1 + (s' k - s k) + 2 * (s' k - s k) ^ 2) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (exp_le_quad_half (hδ k)) (hp_pos k).le
    have h3 : ∑ k : Fin E, p k * (1 + (s' k - s k) + 2 * (s' k - s k) ^ 2) =
        1 + (∑ k : Fin E, p k * (s' k - s k)) + 2 * ∑ k : Fin E, p k * (s' k - s k) ^ 2 := by
      have hx : ∀ k, p k * (1 + (s' k - s k) + 2 * (s' k - s k) ^ 2) =
          p k + p k * (s' k - s k) + 2 * (p k * (s' k - s k) ^ 2) := fun k => by ring
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
    linarith
  have hlin : (∑ k : Fin E, p k * (s' k - s k)) - (∑ k : Fin E, q k * (s' k - s k)) =
      ∑ k : Fin E, (p k - q k) * (s' k - s k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  linarith [hkl_eq, hlogZ, hlin]

/-! ### 1. Exact Potential Equivalence & Sharp Simplex Minimizers -/

/-- Exact convex-in-`p` potential whose gradient matches `A37.moeRouterStep`. -/
noncomputable def moeJointPotential {E : ℕ} (lam : ℝ) (r p : Fin E → ℝ) : ℝ :=
  moeTaskLoss r p + (lam / 2) * moeAuxLoss p p

/-- **A40 Theorem 1a (Exact Potential Equivalence)**:
Switch Transformer stop-gradient aux-loss GD equals exact GD on `moeJointPotential`. -/
theorem hasDerivAt_moeJointPotential {E : ℕ} (hE : 0 < E) (lam : ℝ)
    (r s : Fin E → ℝ) (e : Fin E) :
    let p := moeRouter s
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointPotential lam r (moeRouter (Function.update s e (s e + t))))
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0 := by
  intro p rBar pBar
  have htask := hasDerivAt_moeTaskLoss_plus_aux hE 0 r s e
  simp only [zero_mul, add_zero] at htask
  set Z : ℝ := ∑ k : Fin E, Real.exp (s k) with hZ_def
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hZ_deriv : HasDerivAt (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k))
      (Real.exp (s e)) 0 := by
    have heq : (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) =
        fun t => Real.exp (s e + t) + ∑ k ∈ Finset.univ.erase e, Real.exp (s k) := by
      ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (s e + t)) (Real.exp (s e)) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp.congr_deriv
        (by simp)
    exact (h1.add (hasDerivAt_const (0 : ℝ)
      (∑ k ∈ Finset.univ.erase e, Real.exp (s k)))).congr_deriv (by ring)
  have hZ_0 : ∑ k : Fin E, Real.exp (Function.update s e (s e + 0) k) = Z := by simp [hZ_def]
  have hsq_deriv : HasDerivAt
      (fun t : ℝ => ∑ k : Fin E, (Real.exp (Function.update s e (s e + t) k)) ^ 2)
      (2 * (Real.exp (s e)) ^ 2) 0 := by
    have heq : (fun t : ℝ => ∑ k : Fin E, (Real.exp (Function.update s e (s e + t) k)) ^ 2) =
        fun t => (Real.exp (s e + t)) ^ 2 + ∑ k ∈ Finset.univ.erase e, (Real.exp (s k)) ^ 2 := by
      ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (s e + t)) (Real.exp (s e)) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp.congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun t : ℝ => (Real.exp (s e + t)) ^ 2) (2 * (Real.exp (s e)) ^ 2) 0 :=
      (h1.pow 2).congr_deriv (by rw [add_zero]; ring)
    exact (h2.add
      (hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase e, (Real.exp (s k)) ^ 2))).congr_deriv
      (by ring)
  have hsq_0 : ∑ k : Fin E, (Real.exp (Function.update s e (s e + 0) k)) ^ 2 = Z ^ 2 * pBar := by
    simp only [add_zero, Function.update_eq_self, pBar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpk : p k = Real.exp (s k) / Z := rfl
    rw [hpk]; field_simp [hZ_pos.ne']
  have hZsq_deriv : HasDerivAt
      (fun t : ℝ => (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) ^ 2)
      (2 * Z * Real.exp (s e)) 0 := by
    have h := hZ_deriv.pow 2; rw [hZ_0] at h; exact h.congr_deriv (by ring)
  have hZsq_ne : (∑ k : Fin E, Real.exp (Function.update s e (s e + 0) k)) ^ 2 ≠ 0 := by
    rw [hZ_0]; exact pow_ne_zero 2 hZ_pos.ne'
  have hquot := hsq_deriv.div hZsq_deriv hZsq_ne; rw [hsq_0, hZ_0] at hquot
  have hsum_eq : (fun t : ℝ => ∑ k : Fin E, (moeRouter (Function.update s e (s e + t)) k) ^ 2) =
      fun t => (∑ k : Fin E, (Real.exp (Function.update s e (s e + t) k)) ^ 2) /
        (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) ^ 2 := by
    ext t; simp only [moeRouter, div_pow, ← Finset.sum_div]
  have hp_sq_deriv : HasDerivAt
      (fun t : ℝ => ∑ k : Fin E, (moeRouter (Function.update s e (s e + t)) k) ^ 2)
      (2 * p e * (p e - pBar)) 0 := by
    rw [hsum_eq]; refine hquot.congr_deriv ?_
    have hpe : p e = Real.exp (s e) / Z := rfl
    rw [hpe]; field_simp [hZ_pos.ne']
  have haux_half : HasDerivAt
      (fun t : ℝ => (lam / 2) * moeAuxLoss (moeRouter (Function.update s e (s e + t)))
        (moeRouter (Function.update s e (s e + t))))
      (lam * (E : ℝ) * p e * (p e - pBar)) 0 := by
    have heq : (fun t : ℝ => (lam / 2) * moeAuxLoss (moeRouter (Function.update s e (s e + t)))
        (moeRouter (Function.update s e (s e + t)))) =
        fun t => (lam * (E : ℝ) / 2) *
          ∑ k : Fin E, (moeRouter (Function.update s e (s e + t)) k) ^ 2 := by
      ext t; simp only [moeAuxLoss, sq]; ring
    rw [heq]; exact (hp_sq_deriv.const_mul (lam * (E : ℝ) / 2)).congr_deriv (by ring)
  exact (htask.add haux_half).congr_deriv (by ring)

/-- Exact quadratic strong-convexity expansion of `moeJointPotential`. -/
theorem moeJointPotential_strong_convex_diff {E : ℕ} (lam : ℝ) (r p q : Fin E → ℝ) :
    moeJointPotential lam r p - moeJointPotential lam r q =
      (∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e)) +
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2 := by
  simp only [moeJointPotential, moeTaskLoss, moeAuxLoss]
  have h1 : ∀ u : Fin E → ℝ, -(∑ e : Fin E, r e * u e) + lam / 2 * ((E : ℝ) * ∑ e : Fin E, u e * u e) =
      ∑ e : Fin E, (-r e * u e + lam * (E : ℝ) / 2 * (u e * u e)) := fun u => by
    rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => by ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1 p, h1 q, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- **A40 Theorem 1b (Unique Interior Pareto Equilibrium)**: -/
theorem moeJointPotential_interior_minimizer {E : ℕ} (hE : 0 < E) {lam : ℝ}
    (r : Fin E → ℝ)
    (hlam : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let rVar := (E : ℝ)⁻¹ * ∑ k : Fin E, (r k - rMean) ^ 2
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    (∀ e, 0 < pStar e) ∧
    (∑ e : Fin E, pStar e = 1) ∧
    (∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2) ∧
    (moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2) ∧
    (moeTaskLoss r pStar = -rMean - rVar / lam) := by
  intro rMean rVar pStar
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hlam_pos : 0 < lam := by
    rcases Finset.exists_min_image Finset.univ r ⟨⟨0, hE⟩, Finset.mem_univ _⟩ with ⟨e₀, _, he₀⟩
    have hs : (E : ℝ) * r e₀ ≤ ∑ k : Fin E, r k :=
      calc (E : ℝ) * r e₀ = ∑ _k : Fin E, r e₀ := by simp
        _ ≤ ∑ k : Fin E, r k := Finset.sum_le_sum fun k _ => he₀ k (Finset.mem_univ k)
    have havg : r e₀ ≤ rMean := by
      dsimp only [rMean]
      calc r e₀ = (E : ℝ)⁻¹ * ((E : ℝ) * r e₀) := by field_simp [hEpos.ne']
        _ ≤ (E : ℝ)⁻¹ * ∑ k : Fin E, r k := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hEpos.le)
    linarith [hlam e₀]
  have hpos : ∀ e, 0 < pStar e := fun e => by
    dsimp only [pStar]
    rw [show (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ)) =
      (lam - (rMean - r e)) / (lam * (E : ℝ)) by field_simp [hlam_pos.ne', hEpos.ne']; ring]
    exact div_pos (by linarith [hlam e]) (mul_pos hlam_pos hEpos)
  have hsum_dev : ∑ e : Fin E, (r e - rMean) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, rMean]; field_simp [hEpos.ne']; ring
  have hsum : ∑ e : Fin E, pStar e = 1 := by
    simp only [pStar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hsum_dev, zero_div, add_zero]; field_simp [hEpos.ne']
  have hdiff : ∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2 := fun p hp_sum => by
    rw [moeJointPotential_strong_convex_diff lam r p pStar]
    have hlin : ∑ e : Fin E, (p e - pStar e) * (lam * (E : ℝ) * pStar e - r e) = 0 := by
      have hconst : ∀ e : Fin E, lam * (E : ℝ) * pStar e - r e = lam - rMean := fun e => by
        dsimp only [pStar]; field_simp [hlam_pos.ne', hEpos.ne']; ring
      simp_rw [hconst, ← Finset.sum_mul, Finset.sum_sub_distrib, hp_sum, hsum, sub_self, zero_mul]
    rw [hlin, zero_add]
  have haux : moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2 := by
    rw [(moe_aux_loss_variance_and_bounds hE pStar (fun e => (hpos e).le) hsum).1]; congr 1
    dsimp only [pStar, rVar]
    have h : ∀ e : Fin E, ((E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ)) - (E : ℝ)⁻¹) ^ 2 =
        (r e - rMean) ^ 2 / (lam ^ 2 * (E : ℝ) ^ 2) := fun e => by ring
    simp_rw [h, ← Finset.sum_div]; field_simp [hlam_pos.ne', hEpos.ne']
  have htask : moeTaskLoss r pStar = -rMean - rVar / lam := by
    simp only [moeTaskLoss, pStar]
    have h : ∀ e : Fin E, r e * ((E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))) =
        (E : ℝ)⁻¹ * r e + (r e - rMean) ^ 2 / (lam * (E : ℝ)) +
          (rMean / (lam * (E : ℝ))) * (r e - rMean) :=
      fun e => by field_simp [hlam_pos.ne', hEpos.ne']; ring
    have hsum_eq : ∑ e : Fin E, r e * ((E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))) =
        rMean + rVar / lam := by
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hsum_dev,
        mul_zero, add_zero]
      dsimp only [rMean, rVar]; field_simp [hlam_pos.ne', hEpos.ne']
    rw [hsum_eq]; ring
  exact ⟨hpos, hsum, hdiff, haux, htask⟩

/-- **A40 Theorem 1c (Subcritical Vertex Collapse Minimizer)**: -/
theorem moeJointPotential_collapse_minimizer {E : ℕ} {lam Δ : ℝ}
    (hlam : 0 ≤ lam) (r : Fin E → ℝ) (e₀ : Fin E)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (p : Fin E → ℝ) (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤
      moeJointPotential lam r p - moeJointPotential lam r (Pi.single (M := fun _ => ℝ) e₀ 1) := by
  let q : Fin E → ℝ := Pi.single (M := fun _ => ℝ) e₀ 1
  rw [moeJointPotential_strong_convex_diff lam r p q]
  have hq_nn : 0 ≤ (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => sq_nonneg _)
  have hsum_er : ∑ e ∈ Finset.univ.erase e₀, p e = 1 - p e₀ := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀); linarith [hp_sum]
  have hlin : (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤
      ∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e) := by
    have hsplit : ∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e) =
        ∑ e ∈ Finset.univ.erase e₀, p e * ((r e₀ - r e) - lam * (E : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), show q e₀ = 1 from Pi.single_eq_same e₀ 1,
        show p e₀ - 1 = -(∑ e ∈ Finset.univ.erase e₀, p e) by linarith, mul_one,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hrest : ∑ e ∈ Finset.univ.erase e₀, (p e - q e) * (lam * (E : ℝ) * q e - r e) =
          ∑ e ∈ Finset.univ.erase e₀, p e * (-r e) :=
        Finset.sum_congr rfl fun e he => by
          rw [show q e = 0 from Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase he) 1]
          ring
      rw [hrest, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hsplit, ← hsum_er, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [mul_comm (Δ - lam * (E : ℝ))]
    exact mul_le_mul_of_nonneg_left (by linarith [hΔ e (Finset.ne_of_mem_erase he)]) (hp_nn e)
  linarith

/-! ### 2. Exact KL-Lyapunov Global Convergence & Subcritical Collapse -/

/-- **A40 Theorem 2a (Universal Exact KL Descent — Sharp `lam > r̄_unif - r_min`!)**:
For ALL `E ≥ 1`, `r`, `lam > r̄_unif - r_min`, `0 < η ≤ 1/(4 λ E)`, and `η (λ E + R) ≤ 1/2`,
`D_KL(p* ‖ p') - D_KL(p* ‖ p) ≤ -(η λ E / 2) Var_p(p - p*) ≤ 0`. -/
theorem moeRouterStep_kl_descent {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    let u : Fin E → ℝ := fun k => p k - pStar k
    let uBar := ∑ k : Fin E, p k * u k
    klDiv pStar (moeRouter s') - klDiv pStar p ≤
      -(η * lam * (E : ℝ) / 2) * ∑ k : Fin E, p k * (u k - uBar) ^ 2 := by
  intro rMean pStar p s' u uBar
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  have hpS_sum : ∑ k : Fin E, pStar k = 1 := (moeJointPotential_interior_minimizer hE r hlam_int).2.1
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  have hδ_eq : ∀ k, s' k - s k = -η * p k * (g k - gBar) := moeRouterStep_delta_eq η lam r s
  have hδ_le : ∀ k, s' k - s k ≤ 1 / 2 := fun k => by
    have hg := moeRouter_g_diff_le hE hlam.le r s hr k
    have habs : |s' k - s k| ≤ 1 / 2 := by
      rw [hδ_eq k, abs_mul, abs_mul, abs_neg, abs_of_pos hη0, abs_of_pos (hp_pos k)]
      calc η * p k * |g k - gBar| ≤ η * (lam * (E : ℝ) + R) :=
            mul_le_mul (by nlinarith only [hη0, hp_le1 k]) hg (abs_nonneg _) hη0.le
        _ ≤ 1 / 2 := hηG
    exact (le_abs_self _).trans habs
  have hgu : ∀ k, g k - gBar = lam * (E : ℝ) * (u k - uBar) := fun k => by
    have hconst : ∀ j, g j = lam * (E : ℝ) * u j + (lam - rMean) := fun j => by
      dsimp only [g, u, pStar]; field_simp [hlam.ne', hEpos.ne']; ring
    have hgb : gBar = lam * (E : ℝ) * uBar + (lam - rMean) := by
      have hs : ∑ j : Fin E, p j * g j =
          ∑ j : Fin E, (lam * (E : ℝ) * (p j * u j) + p j * (lam - rMean)) :=
        Finset.sum_congr rfl fun j _ => by rw [hconst j]; ring
      dsimp only [gBar, uBar]
      rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
    rw [hconst k, hgb]; ring
  have hkl := moeRouter_kl_step_ub hE pStar s s' hpS_sum hδ_le
  set V : ℝ := ∑ k : Fin E, p k * (u k - uBar) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le (sq_nonneg _)
  have hlin : ∑ k : Fin E, (p k - pStar k) * (s' k - s k) = -(η * lam * (E : ℝ)) * V := by
    have h1 : ∑ k : Fin E, u k * (s' k - s k) =
        -(η * lam * (E : ℝ)) * ∑ k : Fin E, p k * u k * (u k - uBar) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hδ_eq k, hgu k]; ring
    have h2 : ∑ k : Fin E, p k * u k * (u k - uBar) = V := by
      have hz : ∑ k : Fin E, p k * uBar * (u k - uBar) = 0 := by
        have hx : ∀ k, p k * uBar * (u k - uBar) = uBar * (p k * u k - uBar * p k) := fun k => by ring
        simp_rw [hx, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
        dsimp only [uBar]; ring
      dsimp only [V]
      have hx : ∀ k, p k * (u k - uBar) ^ 2 = p k * u k * (u k - uBar) - p k * uBar * (u k - uBar) :=
        fun k => by ring
      simp_rw [hx, Finset.sum_sub_distrib, hz, sub_zero]
    rw [h1, h2]
  have hquad : 2 * ∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤
      2 * (η * lam * (E : ℝ)) ^ 2 * V := by
    rw [show 2 * (η * lam * (E : ℝ)) ^ 2 * V = 2 * ∑ k : Fin E, (η * lam * (E : ℝ)) ^ 2 *
        (p k * (u k - uBar) ^ 2) by rw [← Finset.mul_sum]; dsimp only [V]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
    rw [hδ_eq k, hgu k]
    have hp2 : p k ^ 2 ≤ 1 := by nlinarith only [hp_pos k, hp_le1 k]
    have hp3 : p k ^ 3 ≤ p k := by nlinarith only [hp_pos k, hp2]
    have heq : p k * (-η * p k * (lam * (E : ℝ) * (u k - uBar))) ^ 2 =
        (η * lam * (E : ℝ)) ^ 2 * (p k ^ 3 * (u k - uBar) ^ 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp3 (sq_nonneg _)) (sq_nonneg _)
  have hηV : 0 ≤ η * lam * (E : ℝ) * V := mul_nonneg (by positivity) hV_nn
  have hcoef : 2 * (η * lam * (E : ℝ)) ^ 2 * V ≤ (η * lam * (E : ℝ) / 2) * V := by
    have : 2 * (η * lam * (E : ℝ)) ≤ 1 / 2 := by linarith [hη_lam]
    calc 2 * (η * lam * (E : ℝ)) ^ 2 * V = (2 * (η * lam * (E : ℝ))) * (η * lam * (E : ℝ) * V) := by ring
      _ ≤ (1 / 2) * (η * lam * (E : ℝ) * V) := mul_le_mul_of_nonneg_right this hηV
      _ = (η * lam * (E : ℝ) / 2) * V := by ring
  linarith [hkl, hlin, hquad, hcoef]

/-- **A40 Theorem 2b (Global Non-Collapse Floor & Exponential Convergence for ALL `lam > r̄_unif - r_min`)**: -/
theorem moe_coupled_aux_noncollapse_and_convergence {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hlam : 0 < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hlam_int : ∀ e : Fin E, (E : ℝ)⁻¹ * (∑ k : Fin E, r k) - r e < lam)
    (hη_lam : η * lam * (E : ℝ) ≤ 1 / 4)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    ∃ c₀ : ℝ, 0 < c₀ ∧ 0 < η * lam * (E : ℝ) * c₀ ^ 2 / 2 ∧ η * lam * (E : ℝ) * c₀ ^ 2 / 2 < 1 ∧
      (∀ t e, c₀ ≤ moeRouter (traj t) e) ∧
      (∀ t, klDiv pStar (moeRouter (traj t)) ≤
        (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀)) ∧
      (∀ t, ∑ e : Fin E, (moeRouter (traj t) e - pStar e) ^ 2 ≤
        2 * (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) ^ t * klDiv pStar (moeRouter s₀)) := by
  intro traj rMean pStar
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hmin := moeJointPotential_interior_minimizer hE r hlam_int
  have hpS_pos : ∀ e, 0 < pStar e := hmin.1
  have hpS_sum : ∑ e : Fin E, pStar e = 1 := hmin.2.1
  have hkl_mono : ∀ t, klDiv pStar (moeRouter (traj t)) ≤ klDiv pStar (moeRouter s₀) := by
    intro t; induction t with
    | zero => simp [traj]
    | succ t ih =>
        rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
          dsimp only [traj]; rw [Function.iterate_succ_apply']]
        have hd := moeRouterStep_kl_descent hE hη0 hlam r (traj t) hr hlam_int hη_lam hηG
        have hV_nn : 0 ≤ ∑ k : Fin E, moeRouter (traj t) k *
            ((moeRouter (traj t) k - pStar k) - ∑ j, moeRouter (traj t) j * (moeRouter (traj t) j - pStar j)) ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (moeRouter_pos' hE _ k).le (sq_nonneg _)
        linarith [hd, mul_nonneg (show 0 ≤ η * lam * (E : ℝ) / 2 by positivity) hV_nn]
  rcases Finset.exists_min_image Finset.univ pStar ⟨⟨0, hE⟩, Finset.mem_univ _⟩ with ⟨e_m, _, he_m⟩
  set m := pStar e_m
  have hm_pos : 0 < m := hpS_pos e_m
  have hm_le1 : m ≤ 1 :=
    (Finset.single_le_sum (fun k _ => (hpS_pos k).le) (Finset.mem_univ e_m)).trans_eq hpS_sum
  have hkl0_nn : 0 ≤ klDiv pStar (moeRouter s₀) :=
    le_trans (by positivity) (klDiv_pinsker_l2 pStar (moeRouter s₀) hpS_pos hpS_sum
      (moeRouter_pos' hE s₀) (moeRouter_sum' hE s₀))
  set c₀ := m * Real.exp (-(klDiv pStar (moeRouter s₀) / m + 1))
  have hc₀_pos : 0 < c₀ := mul_pos hm_pos (Real.exp_pos _)
  have hc₀_le1 : c₀ ≤ 1 :=
    (mul_le_of_le_one_right hm_pos.le (Real.exp_le_one_iff.mpr
      (by linarith [div_nonneg hkl0_nn hm_pos.le]))).trans hm_le1
  have hfloor : ∀ t e, c₀ ≤ moeRouter (traj t) e := fun t e => by
    have h1 := klDiv_coord_lower pStar (moeRouter (traj t)) hpS_pos hpS_sum
      (moeRouter_pos' hE _) (moeRouter_sum' hE _) e
    have hme : m ≤ pStar e := he_m e (Finset.mem_univ e)
    have harg : -(klDiv pStar (moeRouter s₀) / m + 1) ≤
        -(klDiv pStar (moeRouter (traj t)) / pStar e + 1) := by
      have hkl_nn : 0 ≤ klDiv pStar (moeRouter (traj t)) :=
        le_trans (by positivity) (klDiv_pinsker_l2 pStar (moeRouter (traj t)) hpS_pos hpS_sum
          (moeRouter_pos' hE _) (moeRouter_sum' hE _))
      have hd1 : klDiv pStar (moeRouter (traj t)) / pStar e ≤
          klDiv pStar (moeRouter (traj t)) / m :=
        div_le_div_of_nonneg_left hkl_nn hm_pos hme
      have hd2 : klDiv pStar (moeRouter (traj t)) / m ≤ klDiv pStar (moeRouter s₀) / m :=
        div_le_div_of_nonneg_right (hkl_mono t) hm_pos.le
      linarith
    exact (mul_le_mul hme (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (hpS_pos e).le).trans h1
  set ρ := η * lam * (E : ℝ) * c₀ ^ 2 / 2
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith only [hc₀_pos, hc₀_le1]
    dsimp [ρ]; linarith [mul_le_mul_of_nonneg_left hc2 (show 0 ≤ η * lam * (E : ℝ) by positivity), hη_lam]
  have hkl_exp : ∀ t, klDiv pStar (moeRouter (traj t)) ≤ (1 - ρ) ^ t * klDiv pStar (moeRouter s₀) := by
    intro t; induction t with
    | zero => simp [traj]
    | succ t ih =>
        rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
          dsimp only [traj]; rw [Function.iterate_succ_apply']]
        set p := moeRouter (traj t)
        set u : Fin E → ℝ := fun k => p k - pStar k
        set uBar := ∑ k : Fin E, p k * u k
        have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE (traj t)
        have hd := moeRouterStep_kl_descent hE hη0 hlam r (traj t) hr hlam_int hη_lam hηG
        have hV_ge : c₀ * ∑ k : Fin E, (u k) ^ 2 ≤ ∑ k : Fin E, p k * (u k - uBar) ^ 2 := by
          have h1 : c₀ * ∑ k : Fin E, (u k - uBar) ^ 2 ≤ ∑ k : Fin E, p k * (u k - uBar) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfloor t k) (sq_nonneg _)
          have h2 : ∑ k : Fin E, (u k) ^ 2 ≤ ∑ k : Fin E, (u k - uBar) ^ 2 := by
            have hz : ∑ k : Fin E, u k = 0 := by
              simp only [u, Finset.sum_sub_distrib, hp_sum, hpS_sum, sub_self]
            have hexp : ∑ k : Fin E, (u k - uBar) ^ 2 =
                (∑ k : Fin E, (u k) ^ 2) + (E : ℝ) * uBar ^ 2 := by
              have hx : ∀ k, (u k - uBar) ^ 2 = (u k) ^ 2 - 2 * uBar * u k + uBar ^ 2 := fun k => by ring
              simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                hz, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith [mul_nonneg hEpos.le (sq_nonneg uBar)]
          exact (mul_le_mul_of_nonneg_left h2 hc₀_pos.le).trans h1
        have hchi := klDiv_chi2_upper hc₀_pos pStar p hpS_pos hpS_sum (hfloor t) hp_sum
        have hV_kl : c₀ ^ 2 * klDiv pStar p ≤ ∑ k : Fin E, p k * (u k - uBar) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hchi (sq_nonneg c₀)
          have hsimp : c₀ ^ 2 * (c₀⁻¹ * ∑ k : Fin E, (p k - pStar k) ^ 2) =
              c₀ * ∑ k : Fin E, (u k) ^ 2 := by field_simp [hc₀_pos.ne']; rfl
          linarith
        have hstep : klDiv pStar (moeRouter (moeRouterStep η lam r (traj t))) ≤ (1 - ρ) * klDiv pStar p := by
          have := mul_le_mul_of_nonneg_left hV_kl (show 0 ≤ η * lam * (E : ℝ) / 2 by positivity)
          dsimp [ρ]; linarith [hd, this]
        exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (by ring))
  refine ⟨c₀, hc₀_pos, hρ_pos, hρ_lt1, hfloor, hkl_exp, fun t => ?_⟩
  linarith [klDiv_pinsker_l2 pStar (moeRouter (traj t)) hpS_pos hpS_sum
    (moeRouter_pos' hE _) (moeRouter_sum' hE _), hkl_exp t]

/-- Core single-step vertex-collapse KL inequality (reusable in both 2c and 3b!). -/
private lemma moeRouterStep_vertex_collapse_step {E : ℕ} (hE : 0 < E) {η lam R δGap : ℝ}
    (hη0 : 0 < η) (hlam : 0 ≤ lam) (hδGap0 : 0 < δGap)
    (r s : Fin E → ℝ) (e₀ : Fin E) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 4)
    (hwin : ∀ e ≠ e₀, δGap ≤ (lam * (E : ℝ) * moeRouter s e - r e) -
        (lam * (E : ℝ) * moeRouter s e₀ - r e₀))
    (hsmall : (lam * (E : ℝ) + R) * (1 - moeRouter s e₀) ≤ δGap) :
    let p := moeRouter s;
    let s' := moeRouterStep η lam r s;
    -Real.log (moeRouter s' e₀) - (-Real.log (p e₀)) ≤
      -(η / 2) * δGap * p e₀ * (1 - p e₀) ^ 2 := by
  intro p s'
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  set G := lam * (E : ℝ) + R
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  have hδ_eq : ∀ k, s' k - s k = -η * p k * (g k - gBar) := moeRouterStep_delta_eq η lam r s
  have hg_abs : ∀ k, |g k - gBar| ≤ G := moeRouter_g_diff_le hE hlam r s hr
  have hδ_le : ∀ k, s' k - s k ≤ 1 / 2 := fun k => by
    have habs : |s' k - s k| ≤ 1 / 4 := by
      rw [hδ_eq k, abs_mul, abs_mul, abs_neg, abs_of_pos hη0, abs_of_pos (hp_pos k)]
      calc η * p k * |g k - gBar| ≤ η * G :=
            mul_le_mul (by nlinarith only [hη0, hp_le1 k]) (hg_abs k) (abs_nonneg _) hη0.le
        _ ≤ 1 / 4 := hηG
    linarith [(le_abs_self _).trans habs]
  have hkl_eq : ∀ q : Fin E → ℝ, (∀ k, 0 < q k) → klDiv (Pi.single (M := fun _ => ℝ) e₀ 1) q = -Real.log (q e₀) := by
    intro q _
    unfold klDiv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), Pi.single_eq_same, one_mul, one_div, Real.log_inv]
    have hrest : ∑ k ∈ Finset.univ.erase e₀, Pi.single (M := fun _ => ℝ) e₀ (1 : ℝ) k *
        Real.log (Pi.single (M := fun _ => ℝ) e₀ (1 : ℝ) k / q k) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase hk) 1, zero_mul]
    rw [hrest, add_zero]
  have hkl := moeRouter_kl_step_ub hE (Pi.single (M := fun _ => ℝ) e₀ 1) s s'
    (by simp) hδ_le
  rw [hkl_eq (moeRouter s') (moeRouter_pos' hE s'), hkl_eq p hp_pos] at hkl
  have hsum_er : ∑ k ∈ Finset.univ.erase e₀, p k = 1 - p e₀ := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀); linarith [hp_sum]
  have hgb_lo : δGap * (1 - p e₀) ≤ gBar - g e₀ := by
    have h1 : gBar - g e₀ = ∑ k : Fin E, p k * (g k - g e₀) := by
      have hx : ∀ k, p k * (g k - g e₀) = p k * g k - p k * g e₀ := fun k => by ring
      simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), sub_self, mul_zero, zero_add,
      ← hsum_er, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [mul_comm δGap]; exact mul_le_mul_of_nonneg_left (hwin k (Finset.ne_of_mem_erase hk)) (hp_pos k).le
  have hgb_hi : gBar - g e₀ ≤ G * (1 - p e₀) := by
    have h1 : gBar - g e₀ = ∑ k : Fin E, p k * (g k - g e₀) := by
      have hx : ∀ k, p k * (g k - g e₀) = p k * g k - p k * g e₀ := fun k => by ring
      simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), sub_self, mul_zero, zero_add,
      ← hsum_er, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hgk : g k - g e₀ ≤ G := by
      have hpd : p k - p e₀ ≤ 1 := by linarith [hp_le1 k, hp_pos e₀]
      have hrd : r e₀ - r k ≤ R := hr e₀ k
      have heq : g k - g e₀ = lam * (E : ℝ) * (p k - p e₀) + (r e₀ - r k) := by dsimp [g]; ring
      rw [heq]; dsimp [G]
      linarith [mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) E)), hrd]
    rw [mul_comm G]; exact mul_le_mul_of_nonneg_left hgk (hp_pos k).le
  have hsplit_lin : ∑ k : Fin E, (p k - Pi.single (M := fun _ => ℝ) e₀ (1 : ℝ) k) * (s' k - s k) =
      -(1 - p e₀) * (s' e₀ - s e₀) + ∑ k ∈ Finset.univ.erase e₀, p k * (s' k - s k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), Pi.single_eq_same]
    have hrest : ∑ k ∈ Finset.univ.erase e₀,
        (p k - Pi.single (M := fun _ => ℝ) e₀ (1 : ℝ) k) * (s' k - s k) =
        ∑ k ∈ Finset.univ.erase e₀, p k * (s' k - s k) :=
      Finset.sum_congr rfl fun k hk => by
        rw [Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase hk) 1, sub_zero]
    rw [hrest]; ring
  have hsplit_q : 2 * ∑ k : Fin E, p k * (s' k - s k) ^ 2 =
      2 * p e₀ * (s' e₀ - s e₀) ^ 2 + 2 * ∑ k ∈ Finset.univ.erase e₀, p k * (s' k - s k) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), mul_add]; ring
  have he0_term : -(1 - p e₀) * (s' e₀ - s e₀) + 2 * p e₀ * (s' e₀ - s e₀) ^ 2 ≤
      -(η / 2) * δGap * p e₀ * (1 - p e₀) ^ 2 := by
    have hd0 : s' e₀ - s e₀ = η * p e₀ * (gBar - g e₀) := by rw [hδ_eq e₀]; ring
    have hgb_nn : 0 ≤ gBar - g e₀ := le_trans (mul_nonneg hδGap0.le (by linarith [hp_le1 e₀])) hgb_lo
    have hq_le : 2 * p e₀ * (s' e₀ - s e₀) ^ 2 ≤ (1 / 2) * (1 - p e₀) * (s' e₀ - s e₀) := by
      have habs0 : 0 ≤ s' e₀ - s e₀ := by rw [hd0]; exact mul_nonneg (mul_nonneg hη0.le (hp_pos e₀).le) hgb_nn
      have hb1 : 2 * p e₀ * (s' e₀ - s e₀) ≤ 2 * (η * G) * (1 - p e₀) := by
        rw [hd0]
        have h1 : p e₀ ^ 2 ≤ 1 := by nlinarith only [hp_pos e₀, hp_le1 e₀]
        calc 2 * p e₀ * (η * p e₀ * (gBar - g e₀))
            = 2 * η * p e₀ ^ 2 * (gBar - g e₀) := by ring
          _ ≤ 2 * η * 1 * (G * (1 - p e₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hgb_hi hgb_nn (by positivity)
          _ = 2 * (η * G) * (1 - p e₀) := by ring
      have hb2 : 2 * (η * G) * (1 - p e₀) ≤ (1 / 2) * (1 - p e₀) :=
        mul_le_mul_of_nonneg_right (by linarith [hηG]) (by linarith [hp_le1 e₀])
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb1.trans hb2) habs0
    have hmain : -(1 / 2) * (1 - p e₀) * (s' e₀ - s e₀) ≤
        -(η / 2) * δGap * p e₀ * (1 - p e₀) ^ 2 := by
      rw [hd0]
      have := mul_le_mul_of_nonneg_left hgb_lo (show 0 ≤ (η / 2) * p e₀ * (1 - p e₀) by
        exact mul_nonneg (mul_nonneg (by positivity) (hp_pos e₀).le) (by linarith [hp_le1 e₀]))
      linarith
    linarith
  have hrest_term : (∑ k ∈ Finset.univ.erase e₀, p k * (s' k - s k)) +
      2 * ∑ k ∈ Finset.univ.erase e₀, p k * (s' k - s k) ^ 2 ≤ 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun k hk => ?_
    have hgk_nn : 0 ≤ g k - gBar := by
      have h1 := hwin k (Finset.ne_of_mem_erase hk)
      linarith [hgb_hi, hsmall]
    have hδk : s' k - s k = -η * p k * (g k - gBar) := hδ_eq k
    have hδk_abs : -(s' k - s k) ≤ 1 / 4 := by
      rw [hδk]
      have h1 : η * p k * (g k - gBar) ≤ η * G :=
        mul_le_mul (by nlinarith only [hη0, hp_le1 k]) ((le_abs_self _).trans (hg_abs k)) hgk_nn hη0.le
      linarith [hηG]
    have hδk_np : s' k - s k ≤ 0 := by
      rw [hδk]; linarith [mul_nonneg (mul_nonneg hη0.le (hp_pos k).le) hgk_nn]
    have hfac : (s' k - s k) + 2 * (s' k - s k) ^ 2 ≤ 0 := by
      have h1 : 2 * (s' k - s k) ≤ 1 := by linarith [hδk_np]
      nlinarith only [hδk_np, hδk_abs]
    calc p k * (s' k - s k) + 2 * (p k * (s' k - s k) ^ 2)
        = p k * ((s' k - s k) + 2 * (s' k - s k) ^ 2) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp_pos k).le hfac
  linarith [hkl, hsplit_lin, hsplit_q, he0_term, hrest_term]

private lemma tendsto_of_inv_linear_ub {a : ℕ → ℝ} {a0 c : ℝ} (hc : 0 < c) (ha0 : 0 ≤ a0)
    (ha_nn : ∀ t, 0 ≤ a t) (hub : ∀ t, a t ≤ a0 / (1 + c * a0 * (t : ℝ))) :
    Tendsto a atTop (nhds 0) := by
  by_cases h0 : a0 = 0
  · have hz : a = fun _ => 0 := funext fun t =>
      le_antisymm (by have := hub t; rw [h0, zero_div] at this; exact this) (ha_nn t)
    rw [hz]; exact tendsto_const_nhds
  · have ha0_pos : 0 < a0 := lt_of_le_of_ne ha0 (Ne.symm h0)
    have hlim : Tendsto (fun t : ℕ => a0 / (1 + c * a0 * (t : ℝ))) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (1 / (c * ε)) + 1, fun n hn => ?_⟩
      have hn_ge : 1 / (c * ε) < (n : ℝ) := by
        have := Nat.le_ceil (1 / (c * ε))
        have hcast : (Nat.ceil (1 / (c * ε)) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
        linarith
      have hden : 0 < 1 + c * a0 * (n : ℝ) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ha0_pos.le hden.le), div_lt_iff₀ hden]
      have hmul := mul_lt_mul_of_pos_left hn_ge (show 0 < c * ε by positivity)
      have hsimp : c * ε * (1 / (c * ε)) = 1 := by field_simp [hc.ne', hε.ne']
      have hmul2 := mul_lt_mul_of_pos_left (show 1 < c * ε * (n : ℝ) by linarith) ha0_pos
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ha_nn hub

private lemma tendsto_p_one_and_aux_E {E : ℕ} (_hE : 0 < E) (p : ℕ → Fin E → ℝ) (e₀ : Fin E)
    (hp_pos : ∀ t e, 0 < p t e) (hp_sum : ∀ t, ∑ e : Fin E, p t e = 1)
    (ha_lim : Tendsto (fun t => -Real.log (p t e₀)) atTop (nhds 0)) :
    Tendsto (fun t => p t e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) := by
  have h1mp_nn : ∀ t, 0 ≤ 1 - p t e₀ := fun t => by
    have hle1 : p t e₀ ≤ 1 :=
      (Finset.single_le_sum (fun k _ => (hp_pos t k).le) (Finset.mem_univ e₀)).trans_eq (hp_sum t)
    linarith
  have h1mp_le : ∀ t, 1 - p t e₀ ≤ -Real.log (p t e₀) := fun t => by
    linarith [Real.log_le_sub_one_of_pos (hp_pos t e₀)]
  have h1mp_lim : Tendsto (fun t => 1 - p t e₀) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_lim h1mp_nn h1mp_le
  have hp_lim : Tendsto (fun t => p t e₀) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h1mp_lim
    simpa [sub_sub_cancel] using h
  have haux_lo : ∀ t, (E : ℝ) * (p t e₀) ^ 2 ≤ moeAuxLoss (p t) (p t) := fun t => by
    unfold moeAuxLoss
    have hsq : (p t e₀) ^ 2 ≤ ∑ e : Fin E, p t e * p t e := by
      rw [sq]
      exact Finset.single_le_sum (fun k _ => mul_nonneg (hp_pos t k).le (hp_pos t k).le) (Finset.mem_univ e₀)
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg E)
  have haux_hi : ∀ t, moeAuxLoss (p t) (p t) ≤ (E : ℝ) := fun t =>
    moeAuxLoss_le_card (p t) (fun e => (hp_pos t e).le) (hp_sum t)
  have hlo_lim : Tendsto (fun t => (E : ℝ) * (p t e₀) ^ 2) atTop (nhds (E : ℝ)) := by
    simpa using (hp_lim.pow 2).const_mul (E : ℝ)
  exact ⟨hp_lim, tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds haux_lo haux_hi⟩

private lemma exp_neg_three_halves_ge : (1 / 5 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have hmul : Real.exp (1 / 8 : ℝ) * (7 / 8 : ℝ) ≤ 1 := by
    calc Real.exp (1 / 8 : ℝ) * (7 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hle87 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by linarith
  have hpow : Real.exp (3 / 2 : ℝ) ≤ (8 / 7 : ℝ) ^ 12 := by
    rw [show (3 / 2 : ℝ) = (12 : ℕ) * (1 / 8 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle87 12
  have h5 : (8 / 7 : ℝ) ^ 12 ≤ 5 := by norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos _) (hpow.trans h5)

/-- **A40 Theorem 2c (Subcritical `O(1/t)` Total Collapse)**:
For ALL `E ≥ 2`, `0 ≤ lam`, `lam * E < Δ ≤ min_{e ≠ e₀} (r e₀ - r e)`, `G = lam * E + R`,
`η * G ≤ 1/4`, and initial basin `G * (1 - p_{e₀}(0)) ≤ Δ - lam * E`:
`p_{e₀}(t)` stays `≥ p_{e₀}(0)`, `D_KL(e_{e₀} ‖ p_t) = O(1/t) → 0`, `p_{e₀}(t) → 1`,
and `moeAuxLoss (p_t) (p_t) → E`. -/
theorem moe_coupled_subcritical_collapse {E : ℕ} (hE : 2 ≤ E) {η lam R Δ : ℝ}
    (hη0 : 0 < η) (hlam : 0 ≤ lam)
    (r s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hr : ∀ i j, r i - r j ≤ R)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 4)
    (hbasin : (lam * (E : ℝ) + R) * (1 - moeRouter s₀ e₀) ≤ Δ - lam * (E : ℝ)) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let a : ℕ → ℝ := fun t => -Real.log (moeRouter (traj t) e₀)
    let c := (η / 2) * (Δ - lam * (E : ℝ)) * (moeRouter s₀ e₀) ^ 3
    0 < c ∧
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀) ∧
    (∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ))) ∧
    Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t))) atTop (nhds (E : ℝ)) := by
  intro traj a c
  have hEpos : 0 < E := by omega
  have hEposR : (0 : ℝ) < E := Nat.cast_pos.mpr hEpos
  have hgap : 0 < Δ - lam * (E : ℝ) := by linarith
  have hp0_pos : 0 < moeRouter s₀ e₀ := moeRouter_pos' hEpos s₀ e₀
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hG_nn : 0 ≤ lam * (E : ℝ) + R := by
    have hother : ∃ e : Fin E, e ≠ e₀ := by
      have hne : (⟨0, by omega⟩ : Fin E) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h0 : (⟨0, by omega⟩ : Fin E) = e₀
      · exact ⟨⟨1, by omega⟩, by rw [← h0]; exact hne.symm⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hother with ⟨e₁, he₁⟩
    linarith [hΔ e₁ he₁, hr e₀ e₁, mul_nonneg hlam hEposR.le, hsub]
  have hstep_all : ∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀ ∧
      a (t + 1) - a t ≤ -(η / 2) * (Δ - lam * (E : ℝ)) * moeRouter (traj t) e₀ *
        (1 - moeRouter (traj t) e₀) ^ 2 := by
    have hmono : ∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀ := by
      intro t; induction t with
      | zero => simp [traj]
      | succ t ih =>
          rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
            dsimp only [traj]; rw [Function.iterate_succ_apply']]
          have hwin : ∀ e ≠ e₀, Δ - lam * (E : ℝ) ≤
              (lam * (E : ℝ) * moeRouter (traj t) e - r e) -
              (lam * (E : ℝ) * moeRouter (traj t) e₀ - r e₀) := fun e he => by
            have hpd : -1 ≤ moeRouter (traj t) e - moeRouter (traj t) e₀ := by
              linarith [moeRouter_pos' hEpos (traj t) e, moeRouter_le_one' hEpos (traj t) e₀]
            have hmul := mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam hEposR.le)
            linarith [hΔ e he]
          have hsm : (lam * (E : ℝ) + R) * (1 - moeRouter (traj t) e₀) ≤ Δ - lam * (E : ℝ) :=
            (mul_le_mul_of_nonneg_left (by linarith [ih]) hG_nn).trans hbasin
          have hd := moeRouterStep_vertex_collapse_step hEpos hη0 hlam hgap r (traj t) e₀ hr hηG hwin hsm
          have hlog_le : Real.log (moeRouter (traj t) e₀) ≤
              Real.log (moeRouter (moeRouterStep η lam r (traj t)) e₀) := by
            have hnn : 0 ≤ (η / 2) * (Δ - lam * (E : ℝ)) * moeRouter (traj t) e₀ *
                (1 - moeRouter (traj t) e₀) ^ 2 := by
              have := moeRouter_pos' hEpos (traj t) e₀; positivity
            linarith
          exact ih.trans ((Real.log_le_log_iff (moeRouter_pos' hEpos _ e₀) (moeRouter_pos' hEpos _ e₀)).mp hlog_le)
    intro t; refine ⟨hmono t, ?_⟩
    have hwin : ∀ e ≠ e₀, Δ - lam * (E : ℝ) ≤
        (lam * (E : ℝ) * moeRouter (traj t) e - r e) -
        (lam * (E : ℝ) * moeRouter (traj t) e₀ - r e₀) := fun e he => by
      have hpd : -1 ≤ moeRouter (traj t) e - moeRouter (traj t) e₀ := by
        linarith [moeRouter_pos' hEpos (traj t) e, moeRouter_le_one' hEpos (traj t) e₀]
      have hmul := mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam hEposR.le)
      linarith [hΔ e he]
    have hsm : (lam * (E : ℝ) + R) * (1 - moeRouter (traj t) e₀) ≤ Δ - lam * (E : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith [hmono t]) hG_nn).trans hbasin
    have hd := moeRouterStep_vertex_collapse_step hEpos hη0 hlam hgap r (traj t) e₀ hr hηG hwin hsm
    dsimp only [a]
    rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
      dsimp only [traj]; rw [Function.iterate_succ_apply']]
    exact hd
  have ha_nn : ∀ t, 0 ≤ a t := fun t => by
    dsimp only [a]; linarith [Real.log_nonpos (moeRouter_pos' hEpos (traj t) e₀).le
      (moeRouter_le_one' hEpos (traj t) e₀)]
  have hrec : ∀ t, a (t + 1) ≤ a t - c * (a t) ^ 2 := fun t => by
    have hpt : 0 < moeRouter (traj t) e₀ := moeRouter_pos' hEpos _ e₀
    have hlog_ub : a t ≤ (1 - moeRouter (traj t) e₀) / moeRouter s₀ e₀ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpt)
      rw [Real.log_inv] at h1
      have h2 : (moeRouter (traj t) e₀)⁻¹ - 1 = (1 - moeRouter (traj t) e₀) / moeRouter (traj t) e₀ := by
        field_simp [hpt.ne']
      have h3 : (1 - moeRouter (traj t) e₀) / moeRouter (traj t) e₀ ≤
          (1 - moeRouter (traj t) e₀) / moeRouter s₀ e₀ :=
        div_le_div_of_nonneg_left (by linarith [moeRouter_le_one' hEpos (traj t) e₀]) hp0_pos (hstep_all t).1
      dsimp only [a]; linarith
    have hpa : moeRouter s₀ e₀ * a t ≤ 1 - moeRouter (traj t) e₀ := by
      have := mul_le_mul_of_nonneg_left hlog_ub hp0_pos.le
      have hcancel : moeRouter s₀ e₀ * ((1 - moeRouter (traj t) e₀) / moeRouter s₀ e₀) =
          1 - moeRouter (traj t) e₀ := by field_simp [hp0_pos.ne']
      linarith
    have hsq : (moeRouter s₀ e₀) ^ 2 * (a t) ^ 2 ≤ (1 - moeRouter (traj t) e₀) ^ 2 := by
      have hnn : 0 ≤ moeRouter s₀ e₀ * a t := mul_nonneg hp0_pos.le (ha_nn t)
      nlinarith only [hpa, hnn]
    have hprod : c * (a t) ^ 2 ≤
        (η / 2) * (Δ - lam * (E : ℝ)) * moeRouter (traj t) e₀ * (1 - moeRouter (traj t) e₀) ^ 2 := by
      calc c * (a t) ^ 2
          = ((η / 2) * (Δ - lam * (E : ℝ))) * moeRouter s₀ e₀ * ((moeRouter s₀ e₀) ^ 2 * (a t) ^ 2) := by
            dsimp [c]; ring
        _ ≤ ((η / 2) * (Δ - lam * (E : ℝ))) * moeRouter (traj t) e₀ * (1 - moeRouter (traj t) e₀) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hstep_all t).1 (by positivity))
              hsq (by positivity) (by positivity)
    linarith [(hstep_all t).2, hprod]
  have hinv := quad_decay_inv_bound hc_pos ha_nn hrec
  have ha_lim := tendsto_of_inv_linear_ub hc_pos (ha_nn 0) ha_nn hinv
  have hlims := tendsto_p_one_and_aux_E hEpos (fun t => moeRouter (traj t)) e₀
    (fun t => moeRouter_pos' hEpos (traj t)) (fun t => moeRouter_sum' hEpos (traj t)) ha_lim
  exact ⟨hc_pos, fun t => (hstep_all t).1, hinv, hlims.1, hlims.2⟩

/-! ### 3. Jointly Trained `(s_t, w_t)` Experts + Router + Weight Decay + Aux Loss -/

/-- Coupled joint MoE loss with router logits `s`, expert vectors `w`, weight decay `lamW`,
and Switch-style load-balancing aux coefficient `lam`. -/
noncomputable def moeJointLoss {E d : ℕ} (lam lamW : ℝ) (y : Fin E → Fin d → ℝ)
    (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ e : Fin E, moeRouter s e * ∑ i : Fin d, (w e i - y e i) ^ 2) +
    (lamW / 2) * (∑ e : Fin E, ∑ i : Fin d, w e i ^ 2) +
    (lam / 2) * moeAuxLoss (moeRouter s) (moeRouter s)

/-- Coupled one-step simultaneous GD update on router logits `s` and expert vectors `w`. -/
noncomputable def moeJointStep {E d : ℕ} (ηs ηw lam lamW : ℝ) (y : Fin E → Fin d → ℝ)
    (state : (Fin E → ℝ) × (Fin E → Fin d → ℝ)) : (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
  let s := state.1
  let w := state.2
  let p := moeRouter s
  let r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, (w e i - y e i) ^ 2
  let s' := moeRouterStep ηs lam r s
  let w' : Fin E → Fin d → ℝ := fun e i => w e i - ηw * (p e * (w e i - y e i) + lamW * w e i)
  (s', w')

/-- **A40 Theorem 3a (Exact Joint Loss Gradients in Both `w` and `s`)**:
`moeJointStep` is exact simultaneous gradient descent on `moeJointLoss`. -/
theorem hasDerivAt_moeJointLoss_w_and_s {E d : ℕ} (hE : 0 < E) (lam lamW : ℝ)
    (y : Fin E → Fin d → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ)
    (e : Fin E) (i : Fin d) :
    let p := moeRouter s
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y s
        (Function.update w e (Function.update (w e) i (w e i + t))))
      (p e * (w e i - y e i) + lamW * w e i) 0 ∧
    HasDerivAt
      (fun t : ℝ => moeJointLoss lam lamW y (Function.update s e (s e + t)) w)
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0 := by
  intro p r rBar pBar
  constructor
  · let wt : ℝ → Fin E → Fin d → ℝ := fun t =>
      Function.update w e (Function.update (w e) i (w e i + t))
    have hsq_coord : HasDerivAt (fun t : ℝ => (w e i + t - y e i) ^ 2)
        (2 * (w e i - y e i)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w e i + t - y e i) 1 0 :=
        (((hasDerivAt_const (0 : ℝ) (w e i)).add (hasDerivAt_id (0 : ℝ))).sub
          (hasDerivAt_const (0 : ℝ) (y e i))).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by simp)
    have hsq_w : HasDerivAt (fun t : ℝ => (w e i + t) ^ 2) (2 * w e i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w e i + t) 1 0 :=
        ((hasDerivAt_const (0 : ℝ) (w e i)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
      exact (h1.pow 2).congr_deriv (by simp)
    have htask_eq : (fun t : ℝ => ∑ k : Fin E, p k * ∑ j : Fin d, (wt t k j - y k j) ^ 2) =
        fun t => p e * ((w e i + t - y e i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2 := by
      ext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      congr 1
      · simp only [wt, Function.update_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 2; exact Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · exact Finset.sum_congr rfl fun k hk => by
          simp only [wt, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hwd_eq : (fun t : ℝ => ∑ k : Fin E, ∑ j : Fin d, (wt t k j) ^ 2) =
        fun t => ((w e i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (w e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2 := by
      ext t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      congr 1
      · simp only [wt, Function.update_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        congr 1; exact Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      · exact Finset.sum_congr rfl fun k hk => by
          simp only [wt, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hd1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * ∑ k : Fin E, p k * ∑ j : Fin d, (wt t k j - y k j) ^ 2)
        (p e * (w e i - y e i)) 0 := by
      have heq1 : (fun t : ℝ => (1 / 2 : ℝ) * ∑ k : Fin E, p k * ∑ j : Fin d, (wt t k j - y k j) ^ 2) =
          fun t => (1 / 2 : ℝ) * (p e * ((w e i + t - y e i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2) +
            ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2) :=
        funext fun t => congrArg ((1 / 2 : ℝ) * ·) (congrFun htask_eq t)
      rw [heq1]
      have hinner := hsq_coord.add (hasDerivAt_const (0 : ℝ) (∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2))
      have houter := (hinner.const_mul (p e)).add
        (hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2))
      exact (houter.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ => (lamW / 2) * ∑ k : Fin E, ∑ j : Fin d, (wt t k j) ^ 2)
        (lamW * w e i) 0 := by
      have heq2 : (fun t : ℝ => (lamW / 2) * ∑ k : Fin E, ∑ j : Fin d, (wt t k j) ^ 2) =
          fun t => (lamW / 2) * (((w e i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, (w e j) ^ 2) +
            ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2) :=
        funext fun t => congrArg ((lamW / 2) * ·) (congrFun hwd_eq t)
      rw [heq2]
      have hinner := hsq_w.add (hasDerivAt_const (0 : ℝ) (∑ j ∈ Finset.univ.erase i, (w e j) ^ 2))
      have houter := hinner.add (hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2))
      exact (houter.const_mul (lamW / 2)).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun _ : ℝ => (lam / 2) * moeAuxLoss p p) 0 0 :=
      hasDerivAt_const (0 : ℝ) ((lam / 2) * moeAuxLoss p p)
    exact ((hd1.add hd2).add hd3).congr_deriv (by ring)
  · have heq : (fun t : ℝ => moeJointLoss lam lamW y (Function.update s e (s e + t)) w) =
        fun t => moeJointPotential lam r (moeRouter (Function.update s e (s e + t))) +
          (lamW / 2) * ∑ k : Fin E, ∑ j : Fin d, w k j ^ 2 := by
      ext t
      simp only [moeJointLoss, moeJointPotential, moeTaskLoss, r]
      have htask : (1 / 2 : ℝ) * ∑ k : Fin E, moeRouter (Function.update s e (s e + t)) k *
            ∑ j : Fin d, (w k j - y k j) ^ 2 =
          -(∑ k : Fin E, (-(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2) *
            moeRouter (Function.update s e (s e + t)) k) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    rw [heq]
    exact ((hasDerivAt_moeJointPotential hE lam r s e).add
      (hasDerivAt_const (0 : ℝ) ((lamW / 2) * ∑ k : Fin E, ∑ j : Fin d, w k j ^ 2))).congr_deriv (by ring)

/-- Exact scalar tracking recursion for zero-initialized experts under `moeJointStep`. -/
private lemma moeJoint_alpha_tracking {E d : ℕ} (hE : 0 < E) {ηs ηw lam lamW : ℝ}
    (hηw : 0 < ηw) (hlamW : 0 ≤ lamW) (hstep : ηw * (1 + lamW) ≤ 1)
    (y : Fin E → Fin d → ℝ) (s₀ : Fin E → ℝ) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
    (∀ t e i, (traj t).2 e i = α t e * y e i) ∧
    (∀ t e, 0 ≤ α t e ∧ α t e ≤ 1) := by
  intro traj p α
  have hα_zero : ∀ e, α 0 e = 0 := fun _ => rfl
  have hα_succ : ∀ t e, α (t + 1) e = (1 - ηw * (p t e + lamW)) * α t e + ηw * p t e := fun _ _ => rfl
  have hw_eq : ∀ t e i, (traj t).2 e i = α t e * y e i := by
    intro t; induction t with
    | zero => intro e i; simp [traj, hα_zero]
    | succ t ih =>
        intro e i
        rw [show traj (t + 1) = moeJointStep ηs ηw lam lamW y (traj t) by
          dsimp only [traj]; rw [Function.iterate_succ_apply']]
        dsimp only [moeJointStep]
        rw [ih e i, hα_succ]; dsimp only [p]; ring
  have hα_bd : ∀ t e, 0 ≤ α t e ∧ α t e ≤ 1 := by
    intro t; induction t with
    | zero => intro e; rw [hα_zero]; exact ⟨le_rfl, by norm_num⟩
    | succ t ih =>
        intro e; rw [hα_succ]
        have hp_pos : 0 < p t e := moeRouter_pos' hE (traj t).1 e
        have hp_le1 : p t e ≤ 1 := moeRouter_le_one' hE (traj t).1 e
        have hfac_nn : 0 ≤ 1 - ηw * (p t e + lamW) := by nlinarith only [hηw, hp_le1, hstep]
        constructor
        · exact add_nonneg (mul_nonneg hfac_nn (ih e).1) (mul_nonneg hηw.le hp_pos.le)
        · have h1 := mul_le_mul_of_nonneg_left (ih e).2 hfac_nn
          nlinarith only [h1, hηw, hlamW]
  exact ⟨hw_eq, hα_bd⟩

/-- **A40 Theorem 3b (Joint No-Aux Collapse & Complete Starved-Expert Extinction)**:
At `lam = 0`, `0 < lamW ≤ 1/6`, symmetric target norms `‖y_e‖₂² = M > 0`, zero expert init `w₀ = 0`,
equal non-winner initial logits (automatic for `E = 2`), and initial winner mass
`1 - lamW/2 ≤ p_{e₀}(0)`:
`p_{e₀}(t)` is monotone non-decreasing, collapses at explicit `O(1/t)` rate after a finite burn-in
`T₀`, `p_{e₀}(t) → 1`, `moeAuxLoss → E`, the winning expert converges to `(1 + lamW)⁻¹ y_{e₀}`,
and **every non-winning expert is extinguished**: `∀ e ≠ e₀, ‖w_t e‖₂² → 0`. -/
theorem moe_joint_no_aux_collapse_and_extinction {E d : ℕ} (hE : 2 ≤ E)
    {ηs ηw lamW M : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlamW0 : 0 < lamW) (hlamW1 : lamW ≤ 1 / 6) (hM : 0 < M)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 = M)
    (s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hsym : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → s₀ e₁ = s₀ e₂)
    (hp₀ : 1 - lamW / 2 ≤ moeRouter s₀ e₀)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_step : ηs * (M / 2) ≤ 1 / 4) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw 0 lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    (∀ t, p t e₀ ≤ p (t + 1) e₀) ∧
    (∃ T₀ : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ k : ℕ, -Real.log (p (T₀ + k) e₀) ≤
        (-Real.log (p T₀ e₀)) / (1 + c * (-Real.log (p T₀ e₀)) * (k : ℝ))) ∧
    Tendsto (fun t => p t e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) ∧
    Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) atTop (nhds 0) ∧
    (∀ e ≠ e₀, Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0)) := by
  intro traj p
  have hEpos : 0 < E := by omega
  have htrack := moeJoint_alpha_tracking hEpos (ηs := ηs) (lam := 0) hηw hlamW0.le hηw_step y s₀
  let α : ℕ → Fin E → ℝ :=
    Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
  have hw_eq : ∀ t e i, (traj t).2 e i = α t e * y e i := htrack.1
  have hα_bd : ∀ t e, 0 ≤ α t e ∧ α t e ≤ 1 := htrack.2
  have hα_succ : ∀ t e, α (t + 1) e = (1 - ηw * (p t e + lamW)) * α t e + ηw * p t e := fun _ _ => rfl
  let r : ℕ → Fin E → ℝ := fun t e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
  have hr_eq : ∀ t e, r t e = -(M / 2) * (1 - α t e) ^ 2 := fun t e => by
    dsimp only [r]
    have hsq : ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 = (1 - α t e) ^ 2 * M := by
      rw [← hy e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw_eq t e i]; ring
    rw [hsq]; ring
  have hr_diff : ∀ t i j, r t i - r t j ≤ M / 2 := fun t i j => by
    rw [hr_eq t i, hr_eq t j]
    have hi : 0 ≤ (1 - α t i) ^ 2 := sq_nonneg _
    have hj : (1 - α t j) ^ 2 ≤ 1 := by nlinarith only [(hα_bd t j).1, (hα_bd t j).2]
    nlinarith only [hM, hi, hj]
  have hs_succ : ∀ t, (traj (t + 1)).1 = moeRouterStep ηs 0 (r t) (traj t).1 := fun t => by
    rw [show traj (t + 1) = moeJointStep ηs ηw 0 lamW y (traj t) by
      dsimp only [traj]; rw [Function.iterate_succ_apply']]; rfl
  have hinv : ∀ t, (∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → (traj t).1 e₁ = (traj t).1 e₂ ∧ α t e₁ = α t e₂) ∧
      (∀ e ≠ e₀, α t e ≤ α t e₀) ∧
      1 - lamW / 2 ≤ p t e₀ := by
    intro t; induction t with
    | zero =>
        exact ⟨fun e₁ e₂ h1 h2 => ⟨hsym e₁ e₂ h1 h2, rfl⟩, fun _ _ => le_rfl, hp₀⟩
    | succ t ih =>
        rcases ih with ⟨hsym_t, hdom_t, hp_t⟩
        have hp_eq : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → p t e₁ = p t e₂ := fun e₁ e₂ h1 h2 => by
          dsimp only [p, moeRouter]; rw [(hsym_t e₁ e₂ h1 h2).1]
        have hr_eq_ne : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → r t e₁ = r t e₂ := fun e₁ e₂ h1 h2 => by
          rw [hr_eq t e₁, hr_eq t e₂, (hsym_t e₁ e₂ h1 h2).2]
        have hp_other_le : ∀ e ≠ e₀, p t e ≤ 1 - p t e₀ := fun e he => by
          have hsum := Finset.add_sum_erase Finset.univ (p t) (Finset.mem_univ e₀)
          have hle := Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos (traj t).1 k).le)
            (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
          linarith [moeRouter_sum' hEpos (traj t).1]
        have hr_ge : ∀ e ≠ e₀, r t e ≤ r t e₀ := fun e he => by
          rw [hr_eq t e, hr_eq t e₀]
          have h1 : 1 - α t e₀ ≤ 1 - α t e := by linarith [hdom_t e he]
          have h2 : 0 ≤ 1 - α t e₀ := by linarith [(hα_bd t e₀).2]
          have hsq : (1 - α t e₀) ^ 2 ≤ (1 - α t e) ^ 2 := by nlinarith only [h1, h2]
          nlinarith only [hM, hsq]
        have hsym_next : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ →
            (traj (t + 1)).1 e₁ = (traj (t + 1)).1 e₂ ∧ α (t + 1) e₁ = α (t + 1) e₂ := by
          intro e₁ e₂ h1 h2
          constructor
          · rw [hs_succ t]; dsimp only [moeRouterStep]
            rw [(hsym_t e₁ e₂ h1 h2).1, show moeRouter (traj t).1 e₁ = moeRouter (traj t).1 e₂ from hp_eq e₁ e₂ h1 h2,
              hr_eq_ne e₁ e₂ h1 h2]
          · rw [hα_succ t e₁, hα_succ t e₂, hp_eq e₁ e₂ h1 h2, (hsym_t e₁ e₂ h1 h2).2]
        have hdom_next : ∀ e ≠ e₀, α (t + 1) e ≤ α (t + 1) e₀ := fun e he => by
          rw [hα_succ t e, hα_succ t e₀]
          have hpg : p t e ≤ p t e₀ := by linarith [hp_other_le e he, hp_t, hlamW1]
          have hfac_nn : 0 ≤ 1 - ηw * (p t e₀ + lamW) := by
            nlinarith only [hηw, moeRouter_le_one' hEpos (traj t).1 e₀, hηw_step]
          have hdiff : α (t + 1) e₀ - α (t + 1) e =
              (1 - ηw * (p t e₀ + lamW)) * (α t e₀ - α t e) + ηw * (p t e₀ - p t e) * (1 - α t e) := by
            rw [hα_succ t e₀, hα_succ t e]; ring
          have hnn : 0 ≤ (1 - ηw * (p t e₀ + lamW)) * (α t e₀ - α t e) +
              ηw * (p t e₀ - p t e) * (1 - α t e) :=
            add_nonneg (mul_nonneg hfac_nn (by linarith [hdom_t e he]))
              (mul_nonneg (mul_nonneg hηw.le (by linarith)) (by linarith [(hα_bd t e).2]))
          rw [hα_succ t e, hα_succ t e₀] at hdiff; linarith
        have hpmono_t : p t e₀ ≤ p (t + 1) e₀ := by
          have hrBar_ge : ∀ e ≠ e₀, r t e ≤ ∑ j : Fin E, p t j * r t j := fun e he => by
            have h1 : ∑ j : Fin E, p t j * r t e = r t e := by
              rw [← Finset.sum_mul, moeRouter_sum' hEpos (traj t).1, one_mul]
            rw [← h1]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (if hj : j = e₀ then hj ▸ hr_ge e he else (hr_eq_ne e j he hj).le)
              (moeRouter_pos' hEpos (traj t).1 j).le
          have hrBar_le : ∑ j : Fin E, p t j * r t j ≤ r t e₀ := by
            have h1 : ∑ j : Fin E, p t j * r t e₀ = r t e₀ := by
              rw [← Finset.sum_mul, moeRouter_sum' hEpos (traj t).1, one_mul]
            rw [← h1]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (if hj : j = e₀ then hj ▸ le_rfl else hr_ge j hj)
              (moeRouter_pos' hEpos (traj t).1 j).le
          have hδ_e0 : 0 ≤ (traj (t + 1)).1 e₀ - (traj t).1 e₀ := by
            have hδ := moeRouterStep_delta_eq ηs 0 (r t) (traj t).1 e₀
            rw [hs_succ t]
            have hrew : -ηs * p t e₀ * ((0 : ℝ) * (E : ℝ) * p t e₀ - r t e₀ -
                ∑ j : Fin E, p t j * ((0 : ℝ) * (E : ℝ) * p t j - r t j)) =
                ηs * p t e₀ * (r t e₀ - ∑ j : Fin E, p t j * r t j) := by
              simp only [zero_mul, zero_sub]
              rw [show ∑ j : Fin E, p t j * -r t j = -(∑ j : Fin E, p t j * r t j) by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
            dsimp only at hδ; rw [show moeRouter (traj t).1 = p t from rfl] at hδ
            have hδ' := hδ.trans hrew
            have hnn := mul_nonneg (mul_nonneg hηs.le (moeRouter_pos' hEpos (traj t).1 e₀).le)
              (show 0 ≤ r t e₀ - ∑ j : Fin E, p t j * r t j by linarith [hrBar_le])
            linarith
          have hδ_ne : ∀ e ≠ e₀, (traj (t + 1)).1 e ≤ (traj t).1 e := fun e he => by
            have hδ := moeRouterStep_delta_eq ηs 0 (r t) (traj t).1 e
            rw [hs_succ t]
            have hrew : -ηs * p t e * ((0 : ℝ) * (E : ℝ) * p t e - r t e -
                ∑ j : Fin E, p t j * ((0 : ℝ) * (E : ℝ) * p t j - r t j)) =
                -ηs * p t e * ((∑ j : Fin E, p t j * r t j) - r t e) := by
              simp only [zero_mul, zero_sub]
              rw [show ∑ j : Fin E, p t j * -r t j = -(∑ j : Fin E, p t j * r t j) by
                rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
            dsimp only at hδ; rw [show moeRouter (traj t).1 = p t from rfl] at hδ
            have hδ' := hδ.trans hrew
            have hnn := mul_nonneg (mul_nonneg hηs.le (moeRouter_pos' hEpos (traj t).1 e).le)
              (show 0 ≤ (∑ j : Fin E, p t j * r t j) - r t e by linarith [hrBar_ge e he])
            linarith
          have hnum : Real.exp ((traj t).1 e₀) ≤ Real.exp ((traj (t + 1)).1 e₀) :=
            Real.exp_le_exp.mpr (by linarith)
          have hcross : Real.exp ((traj t).1 e₀) * ∑ k ∈ Finset.univ.erase e₀, Real.exp ((traj (t + 1)).1 k) ≤
              Real.exp ((traj (t + 1)).1 e₀) * ∑ k ∈ Finset.univ.erase e₀, Real.exp ((traj t).1 k) :=
            mul_le_mul hnum (Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr (hδ_ne k (Finset.ne_of_mem_erase hk)))
              (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le) (Real.exp_pos _).le
          have hZ : 0 < ∑ k : Fin E, Real.exp ((traj t).1 k) :=
            Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨e₀, Finset.mem_univ e₀⟩
          have hZ' : 0 < ∑ k : Fin E, Real.exp ((traj (t + 1)).1 k) :=
            Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨e₀, Finset.mem_univ e₀⟩
          dsimp only [p, moeRouter]
          rw [div_le_div_iff₀ hZ hZ']
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
              ← Finset.add_sum_erase Finset.univ (fun k => Real.exp ((traj t).1 k)) (Finset.mem_univ e₀)]
          linarith [hcross]
        exact ⟨hsym_next, hdom_next, hp_t.trans hpmono_t⟩
  have hpmono : ∀ t, p t e₀ ≤ p (t + 1) e₀ := fun t => by
    have hsym_t := (hinv t).1
    have hdom_t := (hinv t).2.1
    have hr_eq_ne : ∀ e₁ e₂, e₁ ≠ e₀ → e₂ ≠ e₀ → r t e₁ = r t e₂ := fun e₁ e₂ h1 h2 => by
      rw [hr_eq t e₁, hr_eq t e₂, (hsym_t e₁ e₂ h1 h2).2]
    have hr_ge : ∀ e ≠ e₀, r t e ≤ r t e₀ := fun e he => by
      rw [hr_eq t e, hr_eq t e₀]
      have h1 : 1 - α t e₀ ≤ 1 - α t e := by linarith [hdom_t e he]
      have h2 : 0 ≤ 1 - α t e₀ := by linarith [(hα_bd t e₀).2]
      have hsq : (1 - α t e₀) ^ 2 ≤ (1 - α t e) ^ 2 := by nlinarith only [h1, h2]
      nlinarith only [hM, hsq]
    have hrBar_ge : ∀ e ≠ e₀, r t e ≤ ∑ j : Fin E, p t j * r t j := fun e he => by
      have h1 : ∑ j : Fin E, p t j * r t e = r t e := by
        rw [← Finset.sum_mul, moeRouter_sum' hEpos (traj t).1, one_mul]
      rw [← h1]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (if hj : j = e₀ then hj ▸ hr_ge e he else (hr_eq_ne e j he hj).le)
        (moeRouter_pos' hEpos (traj t).1 j).le
    have hrBar_le : ∑ j : Fin E, p t j * r t j ≤ r t e₀ := by
      have h1 : ∑ j : Fin E, p t j * r t e₀ = r t e₀ := by
        rw [← Finset.sum_mul, moeRouter_sum' hEpos (traj t).1, one_mul]
      rw [← h1]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (if hj : j = e₀ then hj ▸ le_rfl else hr_ge j hj)
        (moeRouter_pos' hEpos (traj t).1 j).le
    have hδ_e0 : 0 ≤ (traj (t + 1)).1 e₀ - (traj t).1 e₀ := by
      have hδ := moeRouterStep_delta_eq ηs 0 (r t) (traj t).1 e₀
      rw [hs_succ t]
      have hrew : -ηs * p t e₀ * ((0 : ℝ) * (E : ℝ) * p t e₀ - r t e₀ -
          ∑ j : Fin E, p t j * ((0 : ℝ) * (E : ℝ) * p t j - r t j)) =
          ηs * p t e₀ * (r t e₀ - ∑ j : Fin E, p t j * r t j) := by
        simp only [zero_mul, zero_sub]
        rw [show ∑ j : Fin E, p t j * -r t j = -(∑ j : Fin E, p t j * r t j) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
      dsimp only at hδ; rw [show moeRouter (traj t).1 = p t from rfl] at hδ
      have hδ' := hδ.trans hrew
      have hnn := mul_nonneg (mul_nonneg hηs.le (moeRouter_pos' hEpos (traj t).1 e₀).le)
        (show 0 ≤ r t e₀ - ∑ j : Fin E, p t j * r t j by linarith [hrBar_le])
      linarith
    have hδ_ne : ∀ e ≠ e₀, (traj (t + 1)).1 e ≤ (traj t).1 e := fun e he => by
      have hδ := moeRouterStep_delta_eq ηs 0 (r t) (traj t).1 e
      rw [hs_succ t]
      have hrew : -ηs * p t e * ((0 : ℝ) * (E : ℝ) * p t e - r t e -
          ∑ j : Fin E, p t j * ((0 : ℝ) * (E : ℝ) * p t j - r t j)) =
          -ηs * p t e * ((∑ j : Fin E, p t j * r t j) - r t e) := by
        simp only [zero_mul, zero_sub]
        rw [show ∑ j : Fin E, p t j * -r t j = -(∑ j : Fin E, p t j * r t j) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
      dsimp only at hδ; rw [show moeRouter (traj t).1 = p t from rfl] at hδ
      have hδ' := hδ.trans hrew
      have hnn := mul_nonneg (mul_nonneg hηs.le (moeRouter_pos' hEpos (traj t).1 e).le)
        (show 0 ≤ (∑ j : Fin E, p t j * r t j) - r t e by linarith [hrBar_ge e he])
      linarith
    have hcross : Real.exp ((traj t).1 e₀) * ∑ k ∈ Finset.univ.erase e₀, Real.exp ((traj (t + 1)).1 k) ≤
        Real.exp ((traj (t + 1)).1 e₀) * ∑ k ∈ Finset.univ.erase e₀, Real.exp ((traj t).1 k) :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith))
        (Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr (hδ_ne k (Finset.ne_of_mem_erase hk)))
        (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    have hZ : 0 < ∑ k : Fin E, Real.exp ((traj t).1 k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨e₀, Finset.mem_univ e₀⟩
    have hZ' : 0 < ∑ k : Fin E, Real.exp ((traj (t + 1)).1 k) :=
      Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨e₀, Finset.mem_univ e₀⟩
    dsimp only [p, moeRouter]
    rw [div_le_div_iff₀ hZ hZ',
        ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀),
        ← Finset.add_sum_erase Finset.univ (fun k => Real.exp ((traj t).1 k)) (Finset.mem_univ e₀)]
    linarith [hcross]
  have hp_other_le : ∀ t, ∀ e ≠ e₀, p t e ≤ lamW / 2 := fun t e he => by
    have hsum := Finset.add_sum_erase Finset.univ (p t) (Finset.mem_univ e₀)
    have hle := Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos (traj t).1 k).le)
      (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
    linarith [moeRouter_sum' hEpos (traj t).1, (hinv t).2.2]
  -- Starved experts satisfy α_t e ≤ 1/3 for all t
  have hα_starved : ∀ t, ∀ e ≠ e₀, α t e ≤ 1 / 3 := by
    intro t; induction t with
    | zero => intro e _; change (0 : ℝ) ≤ 1 / 3; norm_num
    | succ t ih =>
        intro e he; rw [hα_succ t e]
        have hfac_nn : 0 ≤ 1 - ηw * (p t e + lamW) := by
          nlinarith only [hηw, moeRouter_le_one' hEpos (traj t).1 e, hηw_step]
        have h1 : (1 - ηw * (p t e + lamW)) * α t e + ηw * p t e ≤
            (1 - ηw * lamW) * (1 / 3) + ηw * (2 / 3) * p t e := by
          nlinarith only [mul_le_mul_of_nonneg_left (ih e he) hfac_nn, hηw, (hα_bd t e).2]
        have h2 := hp_other_le t e he
        nlinarith only [h1, h2, hηw]
  -- Winning expert reaches α_t e₀ ≥ 2/3 after finite T₀
  set ρw := ηw * (1 + lamW / 2)
  have hρw_pos : 0 < ρw := by dsimp [ρw]; positivity
  have hρw_le1 : ρw ≤ 1 := by dsimp [ρw]; nlinarith only [hηw, hlamW0, hηw_step]
  have hwin_dec : ∀ t, (5 / 6 : ℝ) - α t e₀ ≤ (1 - ρw) ^ t * (5 / 6) := by
    intro t; induction t with
    | zero => change (5 / 6 : ℝ) - 0 ≤ 1 * (5 / 6); linarith
    | succ t ih =>
        rw [hα_succ t e₀]
        have hpt := (hinv t).2.2
        have hstep1 : (1 - ηw * (p t e₀ + lamW)) * α t e₀ + ηw * p t e₀ ≥
            (1 - ρw) * α t e₀ + ηw * (1 - lamW / 2) := by
          have hdiff : ((1 - ηw * (p t e₀ + lamW)) * α t e₀ + ηw * p t e₀) -
              ((1 - ρw) * α t e₀ + ηw * (1 - lamW / 2)) =
              ηw * (1 - α t e₀) * (p t e₀ - (1 - lamW / 2)) := by dsimp [ρw]; ring
          have hnn : 0 ≤ ηw * (1 - α t e₀) * (p t e₀ - (1 - lamW / 2)) :=
            mul_nonneg (mul_nonneg hηw.le (by linarith [(hα_bd t e₀).2])) (by linarith [hpt])
          linarith
        have hconst : (5 / 6 : ℝ) - ηw * (1 - lamW / 2) ≤ (1 - ρw) * (5 / 6) := by
          dsimp [ρw]; nlinarith only [hηw, hlamW1]
        have hstep2 : (5 / 6 : ℝ) - α (t + 1) e₀ ≤ (1 - ρw) * ((5 / 6 : ℝ) - α t e₀) := by
          rw [hα_succ t e₀]; linarith
        exact hstep2.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq (by ring))
  have hpow_lim : Tendsto (fun t : ℕ => (1 - ρw) ^ t * (5 / 6 : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const (5 / 6 : ℝ)
  rcases Metric.tendsto_atTop.mp hpow_lim (1 / 6) (by norm_num) with ⟨T₀, hT₀⟩
  have hα_win : ∀ k : ℕ, 2 / 3 ≤ α (T₀ + k) e₀ := fun k => by
    have hlt := hT₀ (T₀ + k) (Nat.le_add_right T₀ k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by norm_num))] at hlt
    linarith [hwin_dec (T₀ + k)]
  -- Post-burn-in O(1/k) collapse using moeRouterStep_vertex_collapse_step with lam = 0, δGap = M / 9
  set c := (ηs / 2) * (M / 9) * (1 / 2 : ℝ) ^ 3
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let a : ℕ → ℝ := fun k => -Real.log (p (T₀ + k) e₀)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by
    dsimp only [a]; linarith [Real.log_nonpos (moeRouter_pos' hEpos (traj (T₀ + k)).1 e₀).le
      (moeRouter_le_one' hEpos (traj (T₀ + k)).1 e₀)]
  have hrec : ∀ k, a (k + 1) ≤ a k - c * (a k) ^ 2 := fun k => by
    set t := T₀ + k
    have hwin_gap : ∀ e ≠ e₀, M / 9 ≤ (0 * (E : ℝ) * p t e - r t e) - (0 * (E : ℝ) * p t e₀ - r t e₀) := by
      intro e he; simp only [zero_mul, zero_sub, sub_neg_eq_add, hr_eq t e, hr_eq t e₀]
      have h1 : 2 / 3 ≤ α t e₀ := hα_win k
      have h2 : α t e₀ ≤ 1 := (hα_bd t e₀).2
      have h3 : 0 ≤ α t e := (hα_bd t e).1
      have h4 : α t e ≤ 1 / 3 := hα_starved t e he
      have hdiff_sq : (2 / 9 : ℝ) ≤ (1 - α t e) ^ 2 - (1 - α t e₀) ^ 2 := by
        nlinarith only [h1, h2, h3, h4]
      nlinarith only [hM, hdiff_sq]
    have hsmall : (0 * (E : ℝ) + M / 2) * (1 - p t e₀) ≤ M / 9 := by
      have := (hinv t).2.2; nlinarith only [hM, hlamW1, this]
    have hd := moeRouterStep_vertex_collapse_step hEpos hηs (le_rfl : (0 : ℝ) ≤ 0)
      (show 0 < M / 9 by positivity) (r t) (traj t).1 e₀ (hr_diff t)
      (by linarith [hηs_step]) hwin_gap hsmall
    have hp_ge_half : (1 / 2 : ℝ) ≤ p t e₀ := by linarith [(hinv t).2.2, hlamW1]
    have hpt_pos : 0 < p t e₀ := moeRouter_pos' hEpos (traj t).1 e₀
    have hlog_ub : a k ≤ (1 - p t e₀) / (1 / 2 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpt_pos)
      rw [Real.log_inv] at h1
      have h2 : (p t e₀)⁻¹ - 1 = (1 - p t e₀) / p t e₀ := by field_simp [hpt_pos.ne']
      have h3 : (1 - p t e₀) / p t e₀ ≤ (1 - p t e₀) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith [moeRouter_le_one' hEpos (traj t).1 e₀])
          (by norm_num) hp_ge_half
      dsimp only [a]; linarith
    have hsq : (1 / 2 : ℝ) ^ 2 * (a k) ^ 2 ≤ (1 - p t e₀) ^ 2 := by
      have hpa : (1 / 2 : ℝ) * a k ≤ 1 - p t e₀ := by linarith
      nlinarith only [hpa, ha_nn k]
    have hprod : c * (a k) ^ 2 ≤ (ηs / 2) * (M / 9) * p t e₀ * (1 - p t e₀) ^ 2 := by
      calc c * (a k) ^ 2
          = ((ηs / 2) * (M / 9)) * (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 * (a k) ^ 2) := by dsimp [c]; ring
        _ ≤ ((ηs / 2) * (M / 9)) * p t e₀ * (1 - p t e₀) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp_ge_half (by positivity)) hsq (by positivity) (by positivity)
    dsimp only [a]
    rw [show T₀ + (k + 1) = t + 1 by omega]
    dsimp only [p]; rw [hs_succ t]; linarith [hd, hprod]
  have hinv_bd := quad_decay_inv_bound hc_pos ha_nn hrec
  have ha_lim_shift := tendsto_of_inv_linear_ub hc_pos (ha_nn 0) ha_nn hinv_bd
  have hlims_shift := tendsto_p_one_and_aux_E hEpos (fun k => p (T₀ + k)) e₀
    (fun k => moeRouter_pos' hEpos (traj (T₀ + k)).1)
    (fun k => moeRouter_sum' hEpos (traj (T₀ + k)).1) ha_lim_shift
  have hp_lim : Tendsto (fun t => p t e₀) atTop (nhds 1) :=
    (tendsto_add_atTop_iff_nat T₀).mp (by simpa [Nat.add_comm] using hlims_shift.1)
  have haux_lim : Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds (E : ℝ)) :=
    (tendsto_add_atTop_iff_nat T₀).mp (by simpa [Nat.add_comm] using hlims_shift.2)
  have h1mp_lim : Tendsto (fun t => 1 - p t e₀) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim
  -- Winner convergence to (1 + lamW)⁻¹ y e₀
  have hα_win_lim : Tendsto (fun t => |α t e₀ - (1 + lamW)⁻¹|) atTop (nhds 0) := by
    refine tendsto_zero_of_rec_forcing (α := 1 - ηw * (1 + lamW)) (β := ηw)
      (fun _ => abs_nonneg _)
      (by linarith [hηw_step]) (by linarith [mul_pos hηw (show 0 < 1 + lamW by linarith)]) hηw.le
      (fun t => by linarith [moeRouter_le_one' hEpos (traj t).1 e₀]) h1mp_lim (fun t => ?_)
    have hrec_eq : α (t + 1) e₀ - (1 + lamW)⁻¹ =
        (1 - ηw * (1 + lamW)) * (α t e₀ - (1 + lamW)⁻¹) - ηw * (1 - p t e₀) * (1 - α t e₀) := by
      rw [hα_succ t e₀]; field_simp [(show 1 + lamW ≠ 0 by linarith)]; ring
    rw [hrec_eq]
    calc |(1 - ηw * (1 + lamW)) * (α t e₀ - (1 + lamW)⁻¹) - ηw * (1 - p t e₀) * (1 - α t e₀)|
        ≤ |(1 - ηw * (1 + lamW)) * (α t e₀ - (1 + lamW)⁻¹)| + |ηw * (1 - p t e₀) * (1 - α t e₀)| :=
          abs_sub _ _
      _ = (1 - ηw * (1 + lamW)) * |α t e₀ - (1 + lamW)⁻¹| + ηw * (1 - p t e₀) * (1 - α t e₀) := by
          rw [abs_mul, abs_of_nonneg (by linarith [hηw_step]), abs_of_nonneg
            (mul_nonneg (mul_nonneg hηw.le (by linarith [moeRouter_le_one' hEpos (traj t).1 e₀]))
              (by linarith [(hα_bd t e₀).2]))]
      _ ≤ (1 - ηw * (1 + lamW)) * |α t e₀ - (1 + lamW)⁻¹| + ηw * (1 - p t e₀) := by
          have h1 : 1 - α t e₀ ≤ 1 := by linarith [(hα_bd t e₀).1]
          have h2 : ηw * (1 - p t e₀) * (1 - α t e₀) ≤ ηw * (1 - p t e₀) * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hηw.le (sub_nonneg.mpr (moeRouter_le_one' hEpos (traj t).1 e₀)))
          linarith
  have hw_win_lim : Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2)
      atTop (nhds 0) := by
    have heq : (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) =
        fun t => |α t e₀ - (1 + lamW)⁻¹| ^ 2 * M := by
      ext t; rw [sq_abs, ← hy e₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw_eq t e₀ i]; ring
    rw [heq]; simpa using (hα_win_lim.pow 2).mul_const M
  -- Complete starved-expert extinction: ∀ e ≠ e₀, ‖w_t e‖₂² → 0
  have hw_ext_lim : ∀ e ≠ e₀, Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0) := by
    intro e he
    have hα_ext_lim : Tendsto (fun t => α t e) atTop (nhds 0) := by
      refine tendsto_zero_of_rec_forcing (α := 1 - ηw * lamW) (β := ηw)
        (fun t => (hα_bd t e).1)
        (by nlinarith only [hηw, hlamW0, hηw_step]) (by linarith [mul_pos hηw hlamW0]) hηw.le
        (fun t => by linarith [moeRouter_le_one' hEpos (traj t).1 e₀]) h1mp_lim (fun t => ?_)
      rw [hα_succ t e]
      have hpe : p t e ≤ 1 - p t e₀ := by
        have hsum := Finset.add_sum_erase Finset.univ (p t) (Finset.mem_univ e₀)
        have hle := Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos (traj t).1 k).le)
          (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
        linarith [moeRouter_sum' hEpos (traj t).1]
      have h1 : (1 - ηw * (p t e + lamW)) * α t e ≤ (1 - ηw * lamW) * α t e := by
        have hd : (1 - ηw * lamW) * α t e - (1 - ηw * (p t e + lamW)) * α t e =
            ηw * p t e * α t e := by ring
        linarith [mul_nonneg (mul_nonneg hηw.le (moeRouter_pos' hEpos (traj t).1 e).le) (hα_bd t e).1]
      linarith [mul_le_mul_of_nonneg_left hpe hηw.le]
    have heq : (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) = fun t => (α t e) ^ 2 * M := by
      ext t; rw [← hy e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hw_eq t e i]; ring
    rw [heq]; simpa using (hα_ext_lim.pow 2).mul_const M
  exact ⟨hpmono, ⟨T₀, c, hc_pos, hinv_bd⟩, hp_lim, haux_lim, hw_win_lim, hw_ext_lim⟩

/-- Reusable KL-to-uniform drift inequality for `moeRouterStep` under bounded rewards `-R ≤ r_k ≤ 0`. -/
private lemma moeRouterStep_unif_kl_drift {E : ℕ} (hE : 0 < E) {ηs lam R : ℝ}
    (hηs : 0 < ηs) (hlam : 0 < lam)
    (r s : Fin E → ℝ) (hr_lo : ∀ k, -R ≤ r k) (hr_hi : ∀ k, r k ≤ 0)
    (hη_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηG : ηs * (lam * (E : ℝ) + R) ≤ 1 / 2)
    (hkl_in : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s) ≤ 1 / (2 * (E : ℝ))) :
    let unif : Fin E → ℝ := fun _ => (E : ℝ)⁻¹
    let p := moeRouter s
    let s' := moeRouterStep ηs lam r s
    let rBar := ∑ k : Fin E, p k * r k
    (∀ k, 1 / (5 * (E : ℝ)) ≤ moeRouter s k) ∧
    klDiv unif (moeRouter s') ≤
      (1 - ηs * lam / (50 * (E : ℝ))) * klDiv unif p +
        (2 * ηs / (lam * (E : ℝ))) * ∑ k : Fin E, p k * (r k - rBar) ^ 2 := by
  intro unif p s' rBar
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  have hu_pos : ∀ k, 0 < unif k := fun _ => inv_pos.mpr hEpos
  have hu_sum : ∑ k : Fin E, unif k = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hEpos.ne']
  set c₀ := 1 / (5 * (E : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have hfloor : ∀ k, c₀ ≤ p k := fun k => by
    have h1 := klDiv_coord_lower unif p hu_pos hu_sum hp_pos hp_sum k
    have hexp_arg : -(3 / 2 : ℝ) ≤ -(klDiv unif p / unif k + 1) := by
      have : klDiv unif p / unif k = (E : ℝ) * klDiv unif p := by dsimp [unif]; field_simp [hEpos.ne']
      rw [this]
      have hmul := mul_le_mul_of_nonneg_left hkl_in hEpos.le
      have hsimp : (E : ℝ) * (1 / (2 * (E : ℝ))) = 1 / 2 := by field_simp [hEpos.ne']
      linarith
    have hlo : c₀ ≤ unif k * Real.exp (-(3 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left exp_neg_three_halves_ge (hu_pos k).le
      dsimp [c₀, unif] at this ⊢; linarith [show (E : ℝ)⁻¹ * (1 / 5) = 1 / (5 * (E : ℝ)) by ring]
    exact hlo.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (hu_pos k).le).trans h1)
  have hr_diff : ∀ i j, r i - r j ≤ R := fun i j => by linarith [hr_lo j, hr_hi i]
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  have hδ_eq : ∀ k, s' k - s k = -ηs * p k * (g k - gBar) := moeRouterStep_delta_eq ηs lam r s
  have hδ_le : ∀ k, s' k - s k ≤ 1 / 2 := fun k => by
    have hg := moeRouter_g_diff_le hE hlam.le r s hr_diff k
    have habs : |s' k - s k| ≤ 1 / 2 := by
      rw [hδ_eq k, abs_mul, abs_mul, abs_neg, abs_of_pos hηs, abs_of_pos (hp_pos k)]
      calc ηs * p k * |g k - gBar| ≤ ηs * (lam * (E : ℝ) + R) :=
            mul_le_mul (by nlinarith only [hηs, hp_le1 k]) hg (abs_nonneg _) hηs.le
        _ ≤ 1 / 2 := hηG
    linarith [(le_abs_self _).trans habs]
  have hkl := moeRouter_kl_step_ub hE unif s s' hu_sum hδ_le
  set u : Fin E → ℝ := fun k => p k - unif k
  set uBar := ∑ k : Fin E, p k * u k
  set V : ℝ := ∑ k : Fin E, p k * (u k - uBar) ^ 2
  set W : ℝ := ∑ k : Fin E, p k * (r k - rBar) ^ 2
  have hgu : ∀ k, g k - gBar = lam * (E : ℝ) * (u k - uBar) - (r k - rBar) := fun k => by
    have hconst : ∀ j, g j = lam * (E : ℝ) * u j - r j + lam := fun j => by
      dsimp only [g, u, unif]; field_simp [hEpos.ne']; ring
    have hgb : gBar = lam * (E : ℝ) * uBar - rBar + lam := by
      have hs : ∑ j : Fin E, p j * g j =
          ∑ j : Fin E, (lam * (E : ℝ) * (p j * u j) - p j * r j + p j * lam) :=
        Finset.sum_congr rfl fun j _ => by rw [hconst j]; ring
      dsimp only [gBar, uBar, rBar]
      rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hp_sum, one_mul]
    rw [hconst k, hgb]; ring
  have hlin : ∑ k : Fin E, u k * (s' k - s k) ≤
      -(3 / 4 : ℝ) * (ηs * lam * (E : ℝ)) * V + (ηs / (lam * (E : ℝ))) * W := by
    have h1 : ∑ k : Fin E, u k * (s' k - s k) =
        -ηs * lam * (E : ℝ) * (∑ k : Fin E, p k * u k * (u k - uBar)) +
          ηs * (∑ k : Fin E, p k * u k * (r k - rBar)) := by
      have hx : ∀ k, u k * (s' k - s k) =
          -ηs * lam * (E : ℝ) * (p k * u k * (u k - uBar)) + ηs * (p k * u k * (r k - rBar)) :=
        fun k => by rw [hδ_eq k, hgu k]; ring
      simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ k : Fin E, p k * u k * (u k - uBar) = V := by
      have hz : ∑ k : Fin E, p k * uBar * (u k - uBar) = 0 := by
        have hx : ∀ k, p k * uBar * (u k - uBar) = uBar * (p k * u k - uBar * p k) := fun k => by ring
        simp_rw [hx, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
        dsimp only [uBar]; ring
      dsimp only [V]
      have hx : ∀ k, p k * (u k - uBar) ^ 2 = p k * u k * (u k - uBar) - p k * uBar * (u k - uBar) :=
        fun k => by ring
      simp_rw [hx, Finset.sum_sub_distrib, hz, sub_zero]
    have h3 : ∑ k : Fin E, p k * u k * (r k - rBar) = ∑ k : Fin E, p k * (u k - uBar) * (r k - rBar) := by
      have hz : ∑ k : Fin E, p k * uBar * (r k - rBar) = 0 := by
        have hx : ∀ k, p k * uBar * (r k - rBar) = uBar * (p k * r k - rBar * p k) := fun k => by ring
        simp_rw [hx, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one]
        dsimp only [rBar]; ring
      have hx : ∀ k, p k * (u k - uBar) * (r k - rBar) =
          p k * u k * (r k - rBar) - p k * uBar * (r k - rBar) := fun k => by ring
      simp_rw [hx, Finset.sum_sub_distrib, hz, sub_zero]
    have hyoung : ∑ k : Fin E, p k * (u k - uBar) * (r k - rBar) ≤
        (lam * (E : ℝ) / 4) * V + (1 / (lam * (E : ℝ))) * W := by
      dsimp only [V, W]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hlamE : 0 < lam * (E : ℝ) := mul_pos hlam hEpos
      have hsq : 0 ≤ (lam * (E : ℝ) * (u k - uBar) - 2 * (r k - rBar)) ^ 2 := sq_nonneg _
      have hsc : (u k - uBar) * (r k - rBar) ≤
          (lam * (E : ℝ) / 4) * (u k - uBar) ^ 2 + (1 / (lam * (E : ℝ))) * (r k - rBar) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 / (4 * (lam * (E : ℝ))) by positivity)
        have heq : 1 / (4 * (lam * (E : ℝ))) * (lam * (E : ℝ) * (u k - uBar) - 2 * (r k - rBar)) ^ 2 =
            (lam * (E : ℝ) / 4) * (u k - uBar) ^ 2 + (1 / (lam * (E : ℝ))) * (r k - rBar) ^ 2 -
              (u k - uBar) * (r k - rBar) := by field_simp [hlamE.ne']; ring
        linarith
      have := mul_le_mul_of_nonneg_left hsc (hp_pos k).le
      linarith
    rw [h1, h2, h3]
    have hm := mul_le_mul_of_nonneg_left hyoung hηs.le
    have : ηs * ((lam * (E : ℝ) / 4) * V + (1 / (lam * (E : ℝ))) * W) =
        (1 / 4 : ℝ) * (ηs * lam * (E : ℝ)) * V + (ηs / (lam * (E : ℝ))) * W := by ring
    linarith
  have hquad : 2 * ∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤
      4 * (ηs * lam * (E : ℝ)) ^ 2 * V + 4 * ηs ^ 2 * W := by
    have hsum_le : ∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤
        2 * (ηs * lam * (E : ℝ)) ^ 2 * V + 2 * ηs ^ 2 * W := by
      dsimp only [V, W]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hδ_eq k, hgu k]
      have hp2 : p k ^ 2 ≤ 1 := by nlinarith only [hp_pos k, hp_le1 k]
      have hp3 : p k ^ 3 ≤ p k := by nlinarith only [hp_pos k, hp2]
      have hsq2 : (lam * (E : ℝ) * (u k - uBar) - (r k - rBar)) ^ 2 ≤
          2 * (lam * (E : ℝ)) ^ 2 * (u k - uBar) ^ 2 + 2 * (r k - rBar) ^ 2 := by
        nlinarith only [sq_nonneg (lam * (E : ℝ) * (u k - uBar) + (r k - rBar))]
      calc p k * (-ηs * p k * (lam * (E : ℝ) * (u k - uBar) - (r k - rBar))) ^ 2
          = ηs ^ 2 * p k ^ 3 * (lam * (E : ℝ) * (u k - uBar) - (r k - rBar)) ^ 2 := by ring
        _ ≤ ηs ^ 2 * p k * (2 * (lam * (E : ℝ)) ^ 2 * (u k - uBar) ^ 2 + 2 * (r k - rBar) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp3 (sq_nonneg ηs)) hsq2 (sq_nonneg _)
              (mul_nonneg (sq_nonneg ηs) (hp_pos k).le)
        _ = 2 * (ηs * lam * (E : ℝ)) ^ 2 * (p k * (u k - uBar) ^ 2) + 2 * ηs ^ 2 * (p k * (r k - rBar) ^ 2) := by
            ring
    linarith
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le (sq_nonneg _)
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le (sq_nonneg _)
  have hV_coef : 4 * (ηs * lam * (E : ℝ)) ^ 2 * V ≤ (1 / 4 : ℝ) * (ηs * lam * (E : ℝ)) * V := by
    have : 4 * (ηs * lam * (E : ℝ)) ≤ 1 / 4 := by linarith [hη_lam]
    nlinarith only [this, mul_nonneg (show 0 ≤ ηs * lam * (E : ℝ) by positivity) hV_nn]
  have hW_coef : 4 * ηs ^ 2 * W ≤ (ηs / (lam * (E : ℝ))) * W := by
    have hlamE : 0 < lam * (E : ℝ) := mul_pos hlam hEpos
    have : 4 * ηs ≤ 1 / (lam * (E : ℝ)) := by
      rw [le_div_iff₀ hlamE]; linarith [hη_lam]
    have hm := mul_le_mul_of_nonneg_right this (mul_nonneg hηs.le hW_nn)
    have hl : 4 * ηs * (ηs * W) = 4 * ηs ^ 2 * W := by ring
    have hr' : 1 / (lam * (E : ℝ)) * (ηs * W) = (ηs / (lam * (E : ℝ))) * W := by ring
    linarith
  have hV_kl : c₀ ^ 2 * klDiv unif p ≤ V := by
    have h1 : c₀ * ∑ k : Fin E, (u k - uBar) ^ 2 ≤ V := by
      dsimp only [V]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfloor k) (sq_nonneg _)
    have h2 : ∑ k : Fin E, (u k) ^ 2 ≤ ∑ k : Fin E, (u k - uBar) ^ 2 := by
      have hz : ∑ k : Fin E, u k = 0 := by
        simp only [u, Finset.sum_sub_distrib, hp_sum, hu_sum, sub_self]
      have hexp : ∑ k : Fin E, (u k - uBar) ^ 2 = (∑ k : Fin E, (u k) ^ 2) + (E : ℝ) * uBar ^ 2 := by
        have hx : ∀ k, (u k - uBar) ^ 2 = (u k) ^ 2 - 2 * uBar * u k + uBar ^ 2 := fun k => by ring
        simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hz, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_nonneg hEpos.le (sq_nonneg uBar)]
    have hchi := klDiv_chi2_upper hc₀_pos unif p hu_pos hu_sum hfloor hp_sum
    have hmul := mul_le_mul_of_nonneg_left hchi (sq_nonneg c₀)
    have hsimp : c₀ ^ 2 * (c₀⁻¹ * ∑ k : Fin E, (p k - unif k) ^ 2) = c₀ * ∑ k : Fin E, (u k) ^ 2 := by
      field_simp [hc₀_pos.ne']; rfl
    linarith [mul_le_mul_of_nonneg_left h2 hc₀_pos.le]
  have hdec : (ηs * lam / (50 * (E : ℝ))) * klDiv unif p ≤ (1 / 2 : ℝ) * (ηs * lam * (E : ℝ)) * V := by
    have hmul := mul_le_mul_of_nonneg_left hV_kl (show 0 ≤ (1 / 2 : ℝ) * (ηs * lam * (E : ℝ)) by positivity)
    have heq : (1 / 2 : ℝ) * (ηs * lam * (E : ℝ)) * (c₀ ^ 2 * klDiv unif p) =
        (ηs * lam / (50 * (E : ℝ))) * klDiv unif p := by
      dsimp [c₀]; field_simp [hEpos.ne']; ring
    linarith
  have hW_add : (ηs / (lam * (E : ℝ))) * W + (ηs / (lam * (E : ℝ))) * W =
      (2 * ηs / (lam * (E : ℝ))) * W := by ring
  refine ⟨hfloor, ?_⟩
  dsimp only [p, u, rBar] at hkl hlin hquad hV_coef hW_coef hdec hW_add ⊢
  linarith [hkl, hlin, hquad, hV_coef, hW_coef, hdec, hW_add]

/-- **A40 Theorem 3c (Joint Aux-Loss Non-Collapse & Weight-Decay Extinction Prevention)**:
For `w₀ = 0`, `∀ e, ‖y_e‖₂² ≤ B²`, `D_KL(unif ‖ p₀) ≤ 1/(2E)`, and `200 * E * (B²/2)² ≤ lam²`,
all experts stay inside the `B`-ball around `y`, `p_t e ≥ 1/(5E)` uniformly for all `t, e`, and
every expert satisfies the explicit non-extinction lower bound
`α_t e ≥ (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW))^t)`. -/
theorem moe_joint_aux_noncollapse {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam lamW B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hlamW : 0 ≤ lamW) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, y e i ^ 2 ≤ B ^ 2)
    (s₀ : Fin E → ℝ)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw * (1 + lamW) ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam lamW y)^[t] (s₀, fun _ _ => 0)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t prev e => (1 - ηw * (p t e + lamW)) * prev e + ηw * p t e)
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
    (∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ))) ∧
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e) := by
  intro traj p c₀ α
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have htrack := moeJoint_alpha_tracking hE (ηs := ηs) (lam := lam) hηw hlamW hηw_step y s₀
  have hball : ∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2 := fun t e => by
    have hsq : ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 = (1 - α t e) ^ 2 * ∑ i : Fin d, y e i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [htrack.1 t e i]; ring
    rw [hsq]
    have h1 : (1 - α t e) ^ 2 ≤ 1 := by nlinarith only [(htrack.2 t e).1, (htrack.2 t e).2]
    nlinarith only [h1, hy e, vecSqNorm_nonneg (y e)]
  have hkl_inv : ∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ)) := by
    intro t; induction t with
    | zero => exact hkl₀
    | succ t ih =>
        let r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
        have hr_lo : ∀ k, -(B ^ 2 / 2) ≤ r k := fun k => by dsimp [r]; linarith [hball t k]
        have hr_hi : ∀ k, r k ≤ 0 := fun k => by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)]
        have hdrift := (moeRouterStep_unif_kl_drift hE hηs hlam r (traj t).1 hr_lo hr_hi hηs_lam hηs_G ih).2
        have hW_le : ∑ k : Fin E, p t k * (r k - ∑ j, p t j * r j) ^ 2 ≤ (B ^ 2 / 2) ^ 2 := by
          set rBar := ∑ j : Fin E, p t j * r j
          have hexp : ∑ k : Fin E, p t k * (r k - rBar) ^ 2 =
              (∑ k : Fin E, p t k * r k ^ 2) - rBar ^ 2 := by
            have hx : ∀ k, p t k * (r k - rBar) ^ 2 =
                p t k * r k ^ 2 - 2 * rBar * (p t k * r k) + rBar ^ 2 * p t k := fun k => by ring
            have hsum_p : ∑ k : Fin E, p t k = 1 := moeRouter_sum' hE (traj t).1
            simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hsum_p, mul_one]; dsimp only [rBar]; ring
          have hr2 : ∑ k : Fin E, p t k * r k ^ 2 ≤ (B ^ 2 / 2) ^ 2 :=
            calc ∑ k : Fin E, p t k * r k ^ 2
                ≤ ∑ k : Fin E, p t k * (B ^ 2 / 2) ^ 2 := Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left (by nlinarith only [hr_lo k, hr_hi k])
                    (moeRouter_pos' hE (traj t).1 k).le
              _ = (B ^ 2 / 2) ^ 2 := by rw [← Finset.sum_mul, moeRouter_sum' hE (traj t).1, one_mul]
          linarith [sq_nonneg rBar]
        have hdecay_nn : 0 ≤ 1 - ηs * lam / (50 * (E : ℝ)) := by
          have : ηs * lam / (50 * (E : ℝ)) ≤ ηs * lam * (E : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : (1 : ℝ) ≤ 50 * (E : ℝ) ^ 2 := by
              have hE1 : (1 : ℝ) ≤ E := Nat.one_le_cast.mpr hE; nlinarith only [hE1]
            nlinarith only [h1, mul_pos hηs hlam]
          linarith [hηs_lam]
        have hbal : (2 * ηs / (lam * (E : ℝ))) * (B ^ 2 / 2) ^ 2 ≤
            (ηs * lam / (50 * (E : ℝ))) * (1 / (2 * (E : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_left hlam_bd (show 0 ≤ ηs / (100 * lam * (E : ℝ) ^ 2) by positivity)
          have hl : ηs / (100 * lam * (E : ℝ) ^ 2) * (200 * (E : ℝ) * (B ^ 2 / 2) ^ 2) =
              (2 * ηs / (lam * (E : ℝ))) * (B ^ 2 / 2) ^ 2 := by field_simp [hlam.ne', hEpos.ne']; ring
          have hr' : ηs / (100 * lam * (E : ℝ) ^ 2) * lam ^ 2 =
              (ηs * lam / (50 * (E : ℝ))) * (1 / (2 * (E : ℝ))) := by field_simp [hlam.ne', hEpos.ne']; ring
          linarith
        dsimp only [p] at hdrift ih hW_le ⊢
        rw [show traj (t + 1) = moeJointStep ηs ηw lam lamW y (traj t) by
          dsimp only [traj]; rw [Function.iterate_succ_apply']]
        have h1 := mul_le_mul_of_nonneg_left ih hdecay_nn
        have h2 := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ 2 * ηs / (lam * (E : ℝ)) by positivity)
        exact hdrift.trans (by linarith [h1, h2, hbal])
  have hfloor : ∀ t e, c₀ ≤ p t e := fun t e => by
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 k i - y k i) ^ 2
    exact (moeRouterStep_unif_kl_drift hE hηs hlam r (traj t).1
      (fun k => by dsimp [r]; linarith [hball t k])
      (fun k => by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)])
      hηs_lam hηs_G (hkl_inv t)).1 e
  have hα_lb : ∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e := by
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hcl_pos : 0 < c₀ + lamW := by linarith
    have hc₀_le1 : c₀ ≤ 1 := by
      dsimp [c₀]; rw [div_le_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hE]
    have hfac_nn : 0 ≤ 1 - ηw * (c₀ + lamW) := by nlinarith only [hηw, hc₀_le1, hηw_step]
    intro t; induction t with
    | zero => intro e; simp; exact (htrack.2 0 e).1
    | succ t ih =>
        intro e
        have hstep1 : (1 - ηw * (c₀ + lamW)) * α t e + ηw * c₀ ≤ α (t + 1) e := by
          change (1 - ηw * (c₀ + lamW)) * α t e + ηw * c₀ ≤ (1 - ηw * (p t e + lamW)) * α t e + ηw * p t e
          have hdiff : ((1 - ηw * (p t e + lamW)) * α t e + ηw * p t e) -
              ((1 - ηw * (c₀ + lamW)) * α t e + ηw * c₀) =
              ηw * (1 - α t e) * (p t e - c₀) := by ring
          have hnn : 0 ≤ ηw * (1 - α t e) * (p t e - c₀) :=
            mul_nonneg (mul_nonneg hηw.le (by linarith [(htrack.2 t e).2])) (by linarith [hfloor t e])
          linarith [hdiff, hnn]
        have hstep2 := mul_le_mul_of_nonneg_left (ih e) hfac_nn
        have heq : (1 - ηw * (c₀ + lamW)) * ((c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t)) +
            ηw * c₀ = (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ (t + 1)) := by
          field_simp [hcl_pos.ne']; ring
        linarith
  exact ⟨hball, hkl_inv, hfloor, hα_lb⟩

/-- **A40 Theorem 3d (Joint Zero-WD Simultaneous Exponential Convergence)**:
At `lamW = 0`, for arbitrary `w₀` in the `B`-ball around `y`, `D_KL(unif ‖ p₀) ≤ 1/(2E)`, and
`200 * E * (B²/2)² ≤ lam²`, **both** expert weights and router probabilities converge exponentially:
`‖w_t e - y e‖₂² ≤ (1 - ηw c₀)^{2t} ‖w₀ e - y e‖₂² → 0`,
`D_KL(unif ‖ p_t) ≤ C γ^t → 0`, `p_t e → 1/E`, and `moeAuxLoss → 1`. -/
theorem moe_joint_aux_zero_wd_convergence {E d : ℕ} (hE : 0 < E)
    {ηs ηw lam B : ℝ}
    (hηs : 0 < ηs) (hηw : 0 < ηw) (hlam : 0 < lam) (hB : 0 < B)
    (y : Fin E → Fin d → ℝ) (s₀ : Fin E → ℝ) (w₀ : Fin E → Fin d → ℝ)
    (hw₀ : ∀ e, ∑ i : Fin d, (w₀ e i - y e i) ^ 2 ≤ B ^ 2)
    (hkl₀ : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (moeRouter s₀) ≤ 1 / (2 * (E : ℝ)))
    (hlam_bd : 200 * (E : ℝ) * (B ^ 2 / 2) ^ 2 ≤ lam ^ 2)
    (hηw_step : ηw ≤ 1)
    (hηs_lam : ηs * lam * (E : ℝ) ≤ 1 / 16)
    (hηs_G : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lam 0 y)^[t] (s₀, w₀)
    let p : ℕ → Fin E → ℝ := fun t => moeRouter (traj t).1
    let c₀ := 1 / (5 * (E : ℝ))
    (∀ t e, c₀ ≤ p t e) ∧
    (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
      (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
    (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
      ∀ t, klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ C * γ ^ t) ∧
    (∀ e, Tendsto (fun t => p t e) atTop (nhds (E : ℝ)⁻¹)) ∧
    Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds 1) := by
  intro traj p c₀
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp [c₀]; rw [div_le_one (by positivity)]; linarith [Nat.one_le_cast (α := ℝ).mpr hE]
  have hw_step : ∀ t e, ∑ i : Fin d, ((traj (t + 1)).2 e i - y e i) ^ 2 =
      (1 - ηw * p t e) ^ 2 * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 := fun t e => by
    rw [show traj (t + 1) = moeJointStep ηs ηw lam 0 y (traj t) by
      dsimp only [traj]; rw [Function.iterate_succ_apply']]
    dsimp only [moeJointStep, p]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hjoint_inv : ∀ t,
      (∀ e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
      klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p t) ≤ 1 / (2 * (E : ℝ)) := by
    intro t; induction t with
    | zero => exact ⟨hw₀, hkl₀⟩
    | succ t ih =>
        rcases ih with ⟨hbt, hklt⟩
        have hbn : ∀ e, ∑ i : Fin d, ((traj (t + 1)).2 e i - y e i) ^ 2 ≤ B ^ 2 := fun e => by
          rw [hw_step t e]
          have h1 : (1 - ηw * p t e) ^ 2 ≤ 1 := by
            have hp0 := moeRouter_pos' hE (traj t).1 e
            have hp1 := moeRouter_le_one' hE (traj t).1 e
            have ha : 0 ≤ ηw * p t e := mul_nonneg hηw.le hp0.le
            have hb : ηw * p t e ≤ 1 := by nlinarith only [hηw, hηw_step, hp1]
            nlinarith only [ha, hb]
          nlinarith only [h1, hbt e, vecSqNorm_nonneg (fun i => (traj t).2 e i - y e i)]
        let r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
        have hr_lo : ∀ k, -(B ^ 2 / 2) ≤ r k := fun k => by dsimp [r]; linarith [hbt k]
        have hr_hi : ∀ k, r k ≤ 0 := fun k => by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)]
        have hdrift := (moeRouterStep_unif_kl_drift hE hηs hlam r (traj t).1 hr_lo hr_hi hηs_lam hηs_G hklt).2
        have hW_le : ∑ k : Fin E, p t k * (r k - ∑ j, p t j * r j) ^ 2 ≤ (B ^ 2 / 2) ^ 2 := by
          set rBar := ∑ j : Fin E, p t j * r j
          have hexp : ∑ k : Fin E, p t k * (r k - rBar) ^ 2 =
              (∑ k : Fin E, p t k * r k ^ 2) - rBar ^ 2 := by
            have hx : ∀ k, p t k * (r k - rBar) ^ 2 =
                p t k * r k ^ 2 - 2 * rBar * (p t k * r k) + rBar ^ 2 * p t k := fun k => by ring
            have hsum_p : ∑ k : Fin E, p t k = 1 := moeRouter_sum' hE (traj t).1
            simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              hsum_p, mul_one]; dsimp only [rBar]; ring
          have hr2 : ∑ k : Fin E, p t k * r k ^ 2 ≤ (B ^ 2 / 2) ^ 2 :=
            calc ∑ k : Fin E, p t k * r k ^ 2
                ≤ ∑ k : Fin E, p t k * (B ^ 2 / 2) ^ 2 := Finset.sum_le_sum fun k _ =>
                  mul_le_mul_of_nonneg_left (by nlinarith only [hr_lo k, hr_hi k])
                    (moeRouter_pos' hE (traj t).1 k).le
              _ = (B ^ 2 / 2) ^ 2 := by rw [← Finset.sum_mul, moeRouter_sum' hE (traj t).1, one_mul]
          linarith [sq_nonneg rBar]
        have hdecay_nn : 0 ≤ 1 - ηs * lam / (50 * (E : ℝ)) := by
          have : ηs * lam / (50 * (E : ℝ)) ≤ ηs * lam * (E : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have h1 : (1 : ℝ) ≤ 50 * (E : ℝ) ^ 2 := by
              have hE1 : (1 : ℝ) ≤ E := Nat.one_le_cast.mpr hE; nlinarith only [hE1]
            nlinarith only [h1, mul_pos hηs hlam]
          linarith [hηs_lam]
        have hbal : (2 * ηs / (lam * (E : ℝ))) * (B ^ 2 / 2) ^ 2 ≤
            (ηs * lam / (50 * (E : ℝ))) * (1 / (2 * (E : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_left hlam_bd (show 0 ≤ ηs / (100 * lam * (E : ℝ) ^ 2) by positivity)
          have hl : ηs / (100 * lam * (E : ℝ) ^ 2) * (200 * (E : ℝ) * (B ^ 2 / 2) ^ 2) =
              (2 * ηs / (lam * (E : ℝ))) * (B ^ 2 / 2) ^ 2 := by field_simp [hlam.ne', hEpos.ne']; ring
          have hr' : ηs / (100 * lam * (E : ℝ) ^ 2) * lam ^ 2 =
              (ηs * lam / (50 * (E : ℝ))) * (1 / (2 * (E : ℝ))) := by field_simp [hlam.ne', hEpos.ne']; ring
          linarith
        have hkln : klDiv (fun _ : Fin E => (E : ℝ)⁻¹) (p (t + 1)) ≤ 1 / (2 * (E : ℝ)) := by
          dsimp only [p] at hdrift hklt hW_le ⊢
          rw [show traj (t + 1) = moeJointStep ηs ηw lam 0 y (traj t) by
            dsimp only [traj]; rw [Function.iterate_succ_apply']]
          have h1 := mul_le_mul_of_nonneg_left hklt hdecay_nn
          have h2 := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ 2 * ηs / (lam * (E : ℝ)) by positivity)
          exact hdrift.trans (by linarith [h1, h2, hbal])
        exact ⟨hbn, hkln⟩
  have hfloor : ∀ t e, c₀ ≤ p t e := fun t e => by
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 k i - y k i) ^ 2
    exact (moeRouterStep_unif_kl_drift hE hηs hlam r (traj t).1
      (fun k => by dsimp [r]; linarith [(hjoint_inv t).1 k])
      (fun k => by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)])
      hηs_lam hηs_G (hjoint_inv t).2).1 e
  have hw_exp : ∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
      (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2 := by
    intro t; induction t with
    | zero => intro e; simp [traj]
    | succ t ih =>
        intro e; rw [hw_step t e]
        have hfac : (1 - ηw * p t e) ^ 2 ≤ (1 - ηw * c₀) ^ 2 := by
          have h1 : 0 ≤ 1 - ηw * p t e := by nlinarith only [hηw, hηw_step, moeRouter_le_one' hE (traj t).1 e]
          have h2 : 1 - ηw * p t e ≤ 1 - ηw * c₀ := by nlinarith only [hηw, hfloor t e]
          nlinarith only [h1, h2]
        calc (1 - ηw * p t e) ^ 2 * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
            ≤ (1 - ηw * c₀) ^ 2 * ((1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) :=
              mul_le_mul hfac (ih e) (vecSqNorm_nonneg _) (sq_nonneg _)
          _ = (1 - ηw * c₀) ^ (2 * (t + 1)) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2 := by ring
  let unif : Fin E → ℝ := fun _ => (E : ℝ)⁻¹
  have hu_pos : ∀ k, 0 < unif k := fun _ => inv_pos.mpr hEpos
  have hu_sum : ∑ k : Fin E, unif k = 1 := by
    simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hEpos.ne']
  have hkl_nn : ∀ t, 0 ≤ klDiv unif (p t) := fun t =>
    le_trans (by positivity) (klDiv_pinsker_l2 unif (p t) hu_pos hu_sum
      (moeRouter_pos' hE (traj t).1) (moeRouter_sum' hE (traj t).1))
  set α := 1 - ηs * lam / (50 * (E : ℝ))
  set β := (2 * ηs / (lam * (E : ℝ))) * (B ^ 2 / 2) ^ 2
  set q := (1 - ηw * c₀) ^ 4
  have hα0 : 0 ≤ α := by
    have : ηs * lam / (50 * (E : ℝ)) ≤ ηs * lam * (E : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ 50 * (E : ℝ) ^ 2 := by
        have hE1 : (1 : ℝ) ≤ E := Nat.one_le_cast.mpr hE; nlinarith only [hE1]
      nlinarith only [h1, mul_pos hηs hlam]
    dsimp [α]; linarith [hηs_lam]
  have hα1 : α < 1 := by dsimp [α]; linarith [show 0 < ηs * lam / (50 * (E : ℝ)) by positivity]
  have hβ0 : 0 ≤ β := by dsimp [β]; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have h1 : 0 ≤ 1 - ηw * c₀ := by nlinarith only [hηw, hηw_step, hc₀_le1]
    have h2 : 1 - ηw * c₀ < 1 := by linarith [mul_pos hηw hc₀_pos]
    dsimp [q]; exact pow_lt_one₀ h1 h2 (by norm_num)
  have hkl_rec : ∀ t, klDiv unif (p (t + 1)) ≤ α * klDiv unif (p t) + β * q ^ t := fun t => by
    let r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
    have hdrift := (moeRouterStep_unif_kl_drift hE hηs hlam r (traj t).1
      (fun k => by dsimp [r]; linarith [(hjoint_inv t).1 k])
      (fun k => by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)])
      hηs_lam hηs_G (hjoint_inv t).2).2
    have hW_le : ∑ k : Fin E, p t k * (r k - ∑ j, p t j * r j) ^ 2 ≤ (B ^ 2 / 2) ^ 2 * q ^ t := by
      set rBar := ∑ j : Fin E, p t j * r j
      have hexp : ∑ k : Fin E, p t k * (r k - rBar) ^ 2 =
          (∑ k : Fin E, p t k * r k ^ 2) - rBar ^ 2 := by
        have hx : ∀ k, p t k * (r k - rBar) ^ 2 =
            p t k * r k ^ 2 - 2 * rBar * (p t k * r k) + rBar ^ 2 * p t k := fun k => by ring
        have hsum_p : ∑ k : Fin E, p t k = 1 := moeRouter_sum' hE (traj t).1
        simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hsum_p, mul_one]; dsimp only [rBar]; ring
      have hr2 : ∀ k, r k ^ 2 ≤ (B ^ 2 / 2) ^ 2 * q ^ t := fun k => by
        have hwk : ∑ i : Fin d, ((traj t).2 k i - y k i) ^ 2 ≤ (1 - ηw * c₀) ^ (2 * t) * B ^ 2 :=
          (hw_exp t k).trans (mul_le_mul_of_nonneg_left (hw₀ k) (pow_nonneg (by nlinarith only [hηw, hηw_step, hc₀_le1]) _))
        have hlo : -((1 - ηw * c₀) ^ (2 * t) * (B ^ 2 / 2)) ≤ r k := by dsimp [r]; linarith
        have hhi : r k ≤ 0 := by dsimp [r]; linarith [vecSqNorm_nonneg (fun i => (traj t).2 k i - y k i)]
        have hsq : r k ^ 2 ≤ ((1 - ηw * c₀) ^ (2 * t) * (B ^ 2 / 2)) ^ 2 := by nlinarith only [hlo, hhi]
        exact hsq.trans_eq (by dsimp [q]; rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf)
      have hsum_le : ∑ k : Fin E, p t k * r k ^ 2 ≤ (B ^ 2 / 2) ^ 2 * q ^ t :=
        calc ∑ k : Fin E, p t k * r k ^ 2
            ≤ ∑ k : Fin E, p t k * ((B ^ 2 / 2) ^ 2 * q ^ t) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr2 k) (moeRouter_pos' hE (traj t).1 k).le
          _ = (B ^ 2 / 2) ^ 2 * q ^ t := by rw [← Finset.sum_mul, moeRouter_sum' hE (traj t).1, one_mul]
      linarith [sq_nonneg rBar]
    dsimp only [p, α, β] at hdrift hW_le ⊢
    rw [show traj (t + 1) = moeJointStep ηs ηw lam 0 y (traj t) by
      dsimp only [traj]; rw [Function.iterate_succ_apply']]
    have h2 := mul_le_mul_of_nonneg_left hW_le (show 0 ≤ 2 * ηs / (lam * (E : ℝ)) by positivity)
    exact hdrift.trans (by dsimp only [unif]; linarith [h2])
  have hgeom := linear_recurrence_geom_bound (a := fun t => klDiv unif (p t))
    (hkl_nn 0) hα0 hβ0 hq0 hα1 hq1 hkl_rec
  rcases hgeom with ⟨hMγ, hγ1, hγ0, hkl_exp⟩
  set γ := (1 + max α q) / 2
  set C := klDiv unif (p 0) + β / (γ - max α q)
  have hC_nn : 0 ≤ C := add_nonneg (hkl_nn 0) (div_nonneg hβ0 (by linarith))
  have hkl_lim : Tendsto (fun t => klDiv unif (p t)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul C)
      hkl_nn hkl_exp
  have hsq_lim : Tendsto (fun t => ∑ e : Fin E, (p t e - unif e) ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hkl_lim.const_mul 2)
      (fun t => Finset.sum_nonneg fun e _ => sq_nonneg _)
      (fun t => by
        have hp := klDiv_pinsker_l2 unif (p t) hu_pos hu_sum (moeRouter_pos' hE (traj t).1) (moeRouter_sum' hE (traj t).1)
        linarith)
  have hp_lim : ∀ e, Tendsto (fun t => p t e) atTop (nhds (E : ℝ)⁻¹) := fun e => by
    have hdiff_lim : Tendsto (fun t => (p t e - unif e) ^ 2) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq_lim
        (fun _ => sq_nonneg _)
        (fun t => Finset.single_le_sum (fun k _ => sq_nonneg (p t k - unif k)) (Finset.mem_univ e))
    have habs_lim : Tendsto (fun t => |p t e - unif e|) atTop (nhds 0) := by
      simpa [Real.sqrt_sq_eq_abs] using hdiff_lim.sqrt
    have hsub_lim : Tendsto (fun t => p t e - unif e) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
    simpa [sub_add_cancel, unif] using hsub_lim.add_const (unif e)
  have haux_lim : Tendsto (fun t => moeAuxLoss (p t) (p t)) atTop (nhds 1) := by
    have heq : (fun t => moeAuxLoss (p t) (p t)) =
        fun t => 1 + (E : ℝ) * ∑ e : Fin E, (p t e - unif e) ^ 2 := by
      ext t; exact (moe_aux_loss_variance_and_bounds hE (p t)
        (fun e => (moeRouter_pos' hE (traj t).1 e).le) (moeRouter_sum' hE (traj t).1)).1
    rw [heq]; simpa using (hsq_lim.const_mul (E : ℝ)).const_add 1
  exact ⟨hfloor, hw_exp, ⟨C, γ, hC_nn, hγ0, hγ1, hkl_exp⟩, hp_lim, haux_lim⟩

/-! ### 4. Concrete `E = 2` Phase-Transition & Joint-Training Witness -/

/-- **A40 Witness**: Concrete `E = 2` separation across the exact critical threshold `λ_crit = 1/2`
(`λ = 1/4` total collapse vs `λ = 1, 2` interior Pareto non-collapse) AND concrete jointly trained
`E = 2, d = 1` separation (`λ = 0` starved-expert extinction vs `λ = 1` non-collapse & convergence). -/
theorem a40_coupled_moe_witness :
    let r : Fin 2 → ℝ := ![1, 0]
    let sSub : Fin 2 → ℝ := ![Real.log 4, 0]
    let yExt : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let sExt : Fin 2 → ℝ := ![Real.log 11, 0]
    let yAux : Fin 2 → Fin 1 → ℝ := fun _ _ => 1 / 4
    let sAux : Fin 2 → ℝ := ![Real.log 2, 0]
    (Tendsto (fun t => moeAuxLoss (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))
        (moeRouter ((moeRouterStep (1 / 10) (1 / 4) r)^[t] sSub))) atTop (nhds 2)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ t e, c₁ ≤ moeRouter ((moeRouterStep (1 / 12) 1 r)^[t] 0) e) ∧
    (∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t e, c₂ ≤ moeRouter ((moeRouterStep (1 / 20) 2 r)^[t] 0) e) ∧
    (Tendsto (fun t => ∑ i : Fin 1, (((moeJointStep (1 / 2) (1 / 2) 0 (1 / 6) yExt)^[t]
        (sExt, fun _ _ => 0)).2 1 i) ^ 2) atTop (nhds 0)) ∧
    (∀ t e, (1 / 10 : ℝ) ≤ moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 (1 / 6) yAux)^[t]
        (sAux, fun _ _ => 0)).1 e) ∧
    (Tendsto (fun t => moeAuxLoss
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1)
        (moeRouter ((moeJointStep (1 / 32) (1 / 2) 1 0 yAux)^[t] (sAux, fun _ _ => 0)).1))
      atTop (nhds 1)) := by
  intro r sSub yExt sExt yAux sAux
  have hr : ∀ i j : Fin 2, r i - r j ≤ 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [r]
  have hpSub0 : moeRouter sSub 0 = 4 / 5 := by
    unfold moeRouter; simp [sSub, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hsub := moe_coupled_subcritical_collapse (E := 2) (by norm_num) (η := 1 / 10) (lam := 1 / 4)
    (R := 1) (Δ := 1) (by norm_num) (by norm_num) r sSub 0 hr
    (fun e he => by fin_cases e <;> simp_all [r])
    (by norm_num) (by norm_num) (by rw [hpSub0]; norm_num)
  have hsup1 := moe_coupled_aux_noncollapse_and_convergence (E := 2) (by norm_num)
    (η := 1 / 12) (lam := 1) (R := 1) (by norm_num) (by norm_num) r 0 hr
    (fun e => by fin_cases e <;> simp [r, Fin.sum_univ_two] <;> norm_num) (by norm_num) (by norm_num)
  have hsup2 := moe_coupled_aux_noncollapse_and_convergence (E := 2) (by norm_num)
    (η := 1 / 20) (lam := 2) (R := 1) (by norm_num) (by norm_num) r 0 hr
    (fun e => by fin_cases e <;> simp [r, Fin.sum_univ_two] <;> norm_num) (by norm_num) (by norm_num)
  have hpExt0 : moeRouter sExt 0 = 11 / 12 := by
    unfold moeRouter; simp [sExt, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 11)]; norm_num
  have hext := moe_joint_no_aux_collapse_and_extinction (E := 2) (d := 1) (by norm_num)
    (ηs := 1 / 2) (ηw := 1 / 2) (lamW := 1 / 6) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    yExt (fun _ => by simp [yExt]) sExt 0
    (fun e₁ e₂ h1 h2 => by fin_cases e₁ <;> fin_cases e₂ <;> simp_all)
    (by rw [hpExt0]; norm_num) (by norm_num) (by norm_num)
  have hklAux : klDiv (fun _ : Fin 2 => (2 : ℝ)⁻¹) (moeRouter sAux) ≤ 1 / (2 * (2 : ℝ)) := by
    have hp0 : moeRouter sAux 0 = 2 / 3 := by
      unfold moeRouter; simp [sAux, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hp1 : moeRouter sAux 1 = 1 / 3 := by
      unfold moeRouter; simp [sAux, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    unfold klDiv
    rw [Fin.sum_univ_two, hp0, hp1]
    have hlog : Real.log ((2 : ℝ)⁻¹ / (2 / 3)) + Real.log ((2 : ℝ)⁻¹ / (1 / 3)) = Real.log (9 / 8) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hle : Real.log (9 / 8 : ℝ) ≤ 1 / 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    linarith [hlog, hle]
  have haux_nc := moe_joint_aux_noncollapse (E := 2) (d := 1) (by norm_num)
    (ηs := 1 / 32) (ηw := 1 / 2) (lam := 1) (lamW := 1 / 6) (B := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    yAux (fun _ => by simp [yAux]) sAux hklAux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have haux_conv := moe_joint_aux_zero_wd_convergence (E := 2) (d := 1) (by norm_num)
    (ηs := 1 / 32) (ηw := 1 / 2) (lam := 1) (B := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    yAux sAux (fun _ _ => 0) (fun _ => by simp [yAux]) hklAux
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hsup1 with ⟨c₁, hc₁, _, _, hfl₁, _, _⟩
  rcases hsup2 with ⟨c₂, hc₂, _, _, hfl₂, _, _⟩
  refine ⟨by simpa using hsub.2.2.2.2, ⟨c₁, hc₁, hfl₁⟩, ⟨c₂, hc₂, hfl₂⟩,
    hext.2.2.2.2.2 1 (by decide), ?_, haux_conv.2.2.2.2⟩
  intro t e; have := haux_nc.2.2.1 t e; norm_num at this; exact this

end TheoryLab.NNSubRiemannian.A40MoECoupled
