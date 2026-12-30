import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE
import TheoryLab.NNSubRiemannian.A37SelectiveSSMAndLearnedMoE

/-!
# A40 (`A-5` | `A07 × A37`):
# Coupled Task + Load-Balancing MoE Joint Training Trajectories,
# Exact `λ_crit` Phase Transition & Starved-Expert Extinction

Advances `FRAMEWORK.md` **`A-5`** (*"open: coupled task+aux MoE trajectories with jointly trained
expert weights"*), directly reusing `A07` (`moeAuxLoss`, `moeRouter`,
`moe_aux_loss_variance_and_bounds`, `moe_aux_loss_grad_and_restoring_force`) and `A37`
(`moeTaskLoss`, `moeRouterStep`, `hasDerivAt_moeTaskLoss_plus_aux`):

1. **Exact Potential Equivalence & Sharp Simplex Minimizers**:
   - `moeJointPotential lam r p := moeTaskLoss r p + (lam / 2) * moeAuxLoss p p`:
     exact proof (`hasDerivAt_moeJointPotential`) that the Switch Transformer stop-gradient
     auxiliary-loss update `A37.moeRouterStep η lam r s` is exact gradient descent on
     `moeJointPotential lam r (moeRouter s)`.
   - `moeJointPotential_strong_convex_diff`: exact quadratic expansion on the simplex.
   - `moeJointPotential_interior_minimizer`: for ALL `E ≥ 1`, `r`, and `lam > r̄_unif - r_min`,
     the unique global minimizer is `p*_e = 1/E + (r_e - r̄_unif)/(lam * E)` (strictly interior),
     with exact Pareto trade-off `moeAuxLoss p* p* = 1 + Var(r)/lam²` and
     `moeTaskLoss r p* = -r̄_unif - Var(r)/lam`.
   - `moeJointPotential_collapse_minimizer`: for ALL `0 ≤ lam` with
     `lam * E < Δ ≤ min_{e ≠ e₀} (r e₀ - r e)`, the winner vertex `e_{e₀}` is the unique global
     minimizer with linear gap `Φ(p) - Φ(e_{e₀}) ≥ (Δ - lam * E) * (1 - p e₀)`.

2. **Coupled Task + Aux-Loss Router GD Phase Transition (Closing `A37`'s `r ≠ 0` Open Gap)**:
   - `moeRouterStep_Z_le_one`: exact partition-function bound `Z' ≤ 1` for `0 < η ≤ 1/2, η G ≤ 1/2`.
   - `moe_coupled_aux_noncollapse_floor`: for ALL `E ≥ 1, r, s₀, lam > R`, universal invariant
     floor `∀ t e, c₀ ≤ p_e(t)` with `c₀ = min (min_e p_e(0)) ((lam - R)/(4 lam E)) > 0`.
   - `moe_coupled_aux_global_exp_convergence`: global geometric convergence of `Φ(p_t) - Φ(p*)`
     and `‖p_t - p*‖₂²` to `p*`.
   - `moe_coupled_subcritical_collapse`: for ALL `E ≥ 2` and `0 ≤ lam` with `lam * E < Δ`,
     monotonic `p_{e₀}(t)`, explicit `O(1/t)` collapse `Φ(p_t) - Φ(e_{e₀}) ≤ a₀ / (1 + c a₀ t)`,
     `p_{e₀}(t) → 1`, and `moeAuxLoss → E`.

3. **Jointly Trained `(s_t, w_t)` MoE Experts + Router + Weight Decay + Aux Loss**:
   - `moeJointLoss`, `moeJointStep`, `hasDerivAt_moeJointLoss_w_and_s`:
     exact joint gradient descent on
     `(1/2) ∑_e p_e(s) ‖w_e - y_e‖₂² + (lamW/2) ∑_e ‖w_e‖₂² + lam * moeAuxLoss (sg p) p`.
   - `moe_joint_no_aux_collapse_and_extinction`: at `lam = 0`, `0 < lamW ≤ 1/6`, symmetric target
     energy `‖y_e‖₂² = M > 0`, and pure zero expert init `w_e(0) = 0`, any slight initial routing
     edge (`p_{e₀}(0) ≥ 1 - lamW/2`) forces permanent symmetry breaking: `p_{e₀}(t) → 1` (`O(1/t)`),
     `moeAuxLoss → E`, `w_{e₀}(t) → (1 / (1 + lamW)) y_{e₀}`, AND **complete starved-expert
     extinction** `∀ e ≠ e₀, ‖w_e(t)‖₂² → 0`!
   - `moe_joint_aux_noncollapse_and_convergence`: for ALL `E ≥ 1, d ≥ 1`, arbitrary targets `y`,
     arbitrary init `(s₀, w₀)` inside ball `B`, and `lam > B²/2`:
     (1) uniform ball invariance & universal floor `c₀ ≤ p_e(t)` for ALL `t, e`;
     (2) for `lamW > 0` and `w_e(0) = 0`, permanent non-extinction
         `α_e(t) ≥ (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW))^t)`;
     (3) for `lamW = 0` and arbitrary `w₀`, simultaneous exponential expert learning
         `‖w_t e - y e‖₂² ≤ (1 - ηw * c₀)^{2t} * ‖w₀ e - y e‖₂² → 0` AND exponential router
         self-balancing `moeAuxLoss (p_t) (p_t) - 1 ≤ C * γ^t → 0` and `p_e(t) → 1/E`!

4. **Concrete Quantitative Witness (`a40_coupled_moe_witness`)**.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A37
open Filter

namespace TheoryLab.NNSubRiemannian.A40MoECoupled

/-! ### Elementary Helpers -/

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
  have hsq : ∑ e : Fin E, p e * p e ≤ ∑ e : Fin E, p e := by
    refine Finset.sum_le_sum fun e _ => ?_
    have hle1 : p e ≤ 1 :=
      (Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ e)).trans_eq hp_sum
    nlinarith only [hp_nn e, hle1]
  unfold moeAuxLoss
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  nlinarith only [hsq, hp_sum, hE0]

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

private lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hlo : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hhi : Real.exp u - 1 ≤ u + 2 * u ^ 2 := by
    linarith [exp_le_quad_half ((le_abs_self u).trans hu)]
  have hsq : u ^ 2 ≤ (1 / 2) * |u| := by
    rw [← sq_abs]
    nlinarith only [abs_nonneg u, hu]
  rw [abs_le]
  exact ⟨by nlinarith only [hlo, neg_abs_le u, abs_nonneg u],
    by nlinarith only [hhi, hsq, le_abs_self u, abs_nonneg u]⟩

private lemma sum_sq_ge_one_div_card {E : ℕ} (hE : 0 < E) (p : Fin E → ℝ)
    (hp_sum : ∑ e : Fin E, p e = 1) :
    (E : ℝ)⁻¹ ≤ ∑ e : Fin E, p e ^ 2 := by
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin E)) (fun _ => (1 : ℝ)) p
  have hl : (∑ e : Fin E, (1 : ℝ) * p e) ^ 2 = 1 := by simp [hp_sum]
  have hr : ∑ _e : Fin E, (1 : ℝ) ^ 2 = (E : ℝ) := by simp
  rw [hl, hr] at hcs
  rw [inv_le_iff_one_le_mul₀ hEpos]
  linarith

private lemma vecSqNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ ∑ i : Fin d, v i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma vecSqNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    ∑ i : Fin d, (c * v i) ^ 2 = c ^ 2 * ∑ i : Fin d, v i ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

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

private lemma inv_seq_linear_growth {x : ℕ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hx_pos : ∀ t, 0 < x t)
    (hstep : ∀ t, x (t + 1) ≤ x t * Real.exp (-κ * x t)) (t : ℕ) :
    (x 0)⁻¹ + κ * (t : ℝ) ≤ (x t)⁻¹ := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hxt : 0 < x t := hx_pos t
      have hxt1 : 0 < x (t + 1) := hx_pos (t + 1)
      have hexp : 1 + κ * x t ≤ Real.exp (κ * x t) := by
        linarith [Real.add_one_le_exp (κ * x t)]
      have hmul : x (t + 1) * Real.exp (κ * x t) ≤ x t := by
        calc x (t + 1) * Real.exp (κ * x t)
            ≤ (x t * Real.exp (-κ * x t)) * Real.exp (κ * x t) :=
              mul_le_mul_of_nonneg_right (hstep t) (Real.exp_pos _).le
          _ = x t := by rw [mul_assoc, ← Real.exp_add]; simp
      have h1 : x (t + 1) * (1 + κ * x t) ≤ x t :=
        (mul_le_mul_of_nonneg_left hexp hxt1.le).trans hmul
      have hinv1 : (x t)⁻¹ + κ ≤ (x (t + 1))⁻¹ := by
        have heq : (x t)⁻¹ + κ = (1 + κ * x t) / x t := by field_simp [hxt.ne']
        rw [heq, div_le_iff₀ hxt]
        calc 1 + κ * x t = ((1 + κ * x t) * x (t + 1)) / x (t + 1) := by field_simp [hxt1.ne']
          _ ≤ x t / x (t + 1) := div_le_div_of_nonneg_right (by linarith) hxt1.le
          _ = (x (t + 1))⁻¹ * x t := by ring
      push_cast
      linarith

private lemma quad_decay_inv_bound {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (ha_nn : ∀ t, 0 ≤ a t)
    (hstep : ∀ t, a (t + 1) ≤ a t - c * a t ^ 2) (t : ℕ) :
    a t ≤ a 0 / (1 + c * a 0 * (t : ℝ)) := by
  by_cases h0 : a 0 = 0
  · have ha_zero : ∀ k, a k = 0 := by
      intro k; induction k with
      | zero => exact h0
      | succ k ih =>
          have := hstep k; rw [ih] at this
          linarith [ha_nn (k + 1)]
    rw [ha_zero t, h0]; simp
  · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm h0)
    induction t with
    | zero => simp
    | succ k ih =>
        have hden_k : 0 < 1 + c * a 0 * (k : ℝ) := by positivity
        have hden_k1 : 0 < 1 + c * a 0 * ((k + 1 : ℕ) : ℝ) := by positivity
        by_cases hk : a k = 0
        · have := hstep k; rw [hk] at this
          have hz : a (k + 1) = 0 := by linarith [ha_nn (k + 1)]
          rw [hz]; exact div_nonneg ha0_pos.le hden_k1.le
        · have hak_pos : 0 < a k := lt_of_le_of_ne (ha_nn k) (Ne.symm hk)
          by_cases hk1 : a (k + 1) = 0
          · rw [hk1]; exact div_nonneg ha0_pos.le hden_k1.le
          · have hak1_pos : 0 < a (k + 1) := lt_of_le_of_ne (ha_nn (k + 1)) (Ne.symm hk1)
            have hinv_k : (a 0)⁻¹ + c * (k : ℝ) ≤ (a k)⁻¹ := by
              have h1 := (le_div_iff₀ hden_k).mp ih
              have h2 : 1 + c * a 0 * (k : ℝ) ≤ a 0 / a k := by
                rw [le_div_iff₀ hak_pos]; linarith
              have h3 : (1 + c * a 0 * (k : ℝ)) / a 0 ≤ (a k)⁻¹ := by
                rw [div_le_iff₀ ha0_pos]; linarith [(le_div_iff₀ hak_pos).mp h2,
                  show (a k)⁻¹ * a 0 = a 0 / a k by ring]
              have h4 : (1 + c * a 0 * (k : ℝ)) / a 0 = (a 0)⁻¹ + c * (k : ℝ) := by
                field_simp [ha0_pos.ne']
              linarith
            have hstep_inv : (a k)⁻¹ + c ≤ (a (k + 1))⁻¹ := by
              have h1 : a (k + 1) * (1 + c * a k) ≤ a k := by
                have hca : 0 ≤ 1 - c * a k := by nlinarith only [hstep k, ha_nn (k + 1), hak_pos]
                have hmul : (1 - c * a k) * (1 + c * a k) ≤ 1 := by nlinarith only [sq_nonneg (c * a k)]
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
            field_simp [hak1_pos.ne'] at this
            linarith

private lemma linear_recurrence_geom_bound {a : ℕ → ℝ} {α β q : ℝ}
    (ha0 : 0 ≤ a 0) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hq0 : 0 ≤ q)
    (hα1 : α < 1) (hq1 : q < 1)
    (hrec : ∀ t, a (t + 1) ≤ α * a t + β * q ^ t) :
    let M := max α q
    let γ := (1 + M) / 2
    M < γ ∧ γ < 1 ∧ 0 < γ ∧
      ∀ t, a t ≤ (a 0 + β / (γ - M)) * γ ^ t := by
  intro M γ
  have hM0 : 0 ≤ M := le_trans hα0 (le_max_left α q)
  have hM1 : M < 1 := max_lt hα1 hq1
  have hMγ : M < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hγ0 : 0 < γ := by linarith
  refine ⟨hMγ, hγ1, hγ0, fun t => ?_⟩
  have hgap : 0 < γ - M := by linarith
  induction t with
  | zero =>
      simp only [pow_zero, mul_one]
      linarith [div_nonneg hβ0 hgap.le]
  | succ t ih =>
      have hqt : q ^ t ≤ γ ^ t :=
        pow_le_pow_left₀ hq0 ((le_max_right α q).trans hMγ.le) t
      have hMα : α ≤ M := le_max_left α q
      have hstep1 : α * a t ≤ M * ((a 0 + β / (γ - M)) * γ ^ t) := by
        have hnn : 0 ≤ (a 0 + β / (γ - M)) * γ ^ t := by
          have := div_nonneg hβ0 hgap.le; positivity
        exact (mul_le_mul_of_nonneg_left ih hα0).trans (mul_le_mul_of_nonneg_right hMα hnn)
      have hstep2 : β * q ^ t ≤ β * γ ^ t := mul_le_mul_of_nonneg_left hqt hβ0
      have hcoeff : M * (a 0 + β / (γ - M)) + β ≤ γ * (a 0 + β / (γ - M)) := by
        have heq : M * (β / (γ - M)) + β = γ * (β / (γ - M)) := by
          field_simp [hgap.ne']; ring
        nlinarith only [heq, hMγ, ha0]
      calc a (t + 1)
          ≤ α * a t + β * q ^ t := hrec t
        _ ≤ M * ((a 0 + β / (γ - M)) * γ ^ t) + β * γ ^ t := add_le_add hstep1 hstep2
        _ = (M * (a 0 + β / (γ - M)) + β) * γ ^ t := by ring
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
  have hδ : 0 < ε * (1 - α) / (2 * (β + 1)) := by positivity
  rcases hb_lim _ hδ with ⟨T, hT⟩
  have hbound : ∀ k : ℕ, a (T + k) ≤ α ^ k * a T + ε / 2 := by
    intro k; induction k with
    | zero => simp; linarith
    | succ k ih =>
        have hbk : b (T + k) < ε * (1 - α) / (2 * (β + 1)) := by
          have := hT (T + k) (Nat.le_add_right T k)
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nn (T + k))] at this
        have hβb : β * b (T + k) ≤ (1 - α) * (ε / 2) := by
          have h1 : β * b (T + k) ≤ (β + 1) * b (T + k) := by nlinarith only [hb_nn (T + k)]
          have h2 : (β + 1) * b (T + k) < (β + 1) * (ε * (1 - α) / (2 * (β + 1))) :=
            mul_lt_mul_of_pos_left hbk (by linarith)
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
  have hge : n = T + (n - T) := by omega
  have hpk : α ^ (n - T) * a T < ε / 2 := by
    have := hK (n - T) (by omega)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hα0 _) (ha_nn T))] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn n), hge]
  linarith [hbound (n - T)]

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
  dsimp only [moeRouterStep]
  rw [hgb]
  dsimp only [g, p]
  ring

/-- Reusable bound `|g k - gBar| ≤ lam * E + R`. -/
private lemma moeRouter_g_diff_le {E : ℕ} (hE : 0 < E) {lam R : ℝ}
    (hlam : 0 ≤ lam) (_hR : 0 ≤ R) (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R) (k : Fin E) :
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
    simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    rfl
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
        have heq : g k - g j = lam * (E : ℝ) * (p k - p j) - (r k - r j) := by
          dsimp only [g]; ring
        rw [heq]
        calc |lam * (E : ℝ) * (p k - p j) - (r k - r j)|
            ≤ |lam * (E : ℝ) * (p k - p j)| + |r k - r j| := abs_sub _ _
          _ = lam * (E : ℝ) * |p k - p j| + |r k - r j| := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hlam (Nat.cast_nonneg E))]
          _ ≤ lam * (E : ℝ) * 1 + R :=
              add_le_add (mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam (Nat.cast_nonneg E))) hrd
          _ = lam * (E : ℝ) + R := by ring
    _ = lam * (E : ℝ) + R := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Reusable exact shift identity for `∑ (p' - p) * h`. -/
private lemma moeRouterStep_linear_shift {E : ℕ} (hE : 0 < E) (s s' : Fin E → ℝ)
    (h : Fin E → ℝ) :
    let p := moeRouter s
    let p' := moeRouter s'
    let Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
    let hBar := ∑ k : Fin E, p k * h k
    (∀ k, p' k = p k * Real.exp (s' k - s k) / Z') →
    0 < Z' →
    ∑ k : Fin E, (p' k - p k) * h k =
      (∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (h k - hBar)) / Z' := by
  intro p p' Z' hBar hp'_eq hZ_pos
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp'_sum : ∑ k : Fin E, p' k = 1 := moeRouter_sum' hE s'
  have h1 : ∑ k : Fin E, (p' k - p k) * h k = ∑ k : Fin E, (p' k - p k) * (h k - hBar) := by
    have hx : ∀ k, (p' k - p k) * (h k - hBar) = (p' k - p k) * h k - (p' k - p k) * hBar :=
      fun k => by ring
    simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hp'_sum, hp_sum, sub_self, zero_mul, sub_zero]
  have h2 : ∑ k : Fin E, p k * (h k - hBar) = 0 := by
    have hx : ∀ k, p k * (h k - hBar) = p k * h k - p k * hBar := fun k => by ring
    simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    exact sub_self hBar
  have h3 : ∑ k : Fin E, (p' k - p k) * (h k - hBar) =
      (∑ k : Fin E, p k * (Real.exp (s' k - s k) - Z') * (h k - hBar)) / Z' := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hp'_eq k]; field_simp [hZ_pos.ne']
  rw [h1, h3]; congr 1
  have h4 : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - Z') * (h k - hBar) =
      (∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (h k - hBar)) +
        (1 - Z') * ∑ k : Fin E, p k * (h k - hBar) := by
    have hx : ∀ k, p k * (Real.exp (s' k - s k) - Z') * (h k - hBar) =
        p k * (Real.exp (s' k - s k) - 1) * (h k - hBar) +
          (1 - Z') * (p k * (h k - hBar)) := fun k => by ring
    simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h4, h2, mul_zero, add_zero]

/-! ### 1. Exact Potential Equivalence & Sharp Simplex Minimizers -/

/-- Exact convex-in-`p` potential whose gradient matches the Switch Transformer
stop-gradient auxiliary-loss router update `A37.moeRouterStep`. -/
noncomputable def moeJointPotential {E : ℕ} (lam : ℝ) (r p : Fin E → ℝ) : ℝ :=
  moeTaskLoss r p + (lam / 2) * moeAuxLoss p p

/-- **A40 Theorem 1a (Exact Potential Equivalence)**:
The Switch Transformer stop-gradient gradient `∇_s (moeTaskLoss r p + lam * moeAuxLoss (sg p) p)`
equals the exact gradient `∇_s (moeJointPotential lam r (moeRouter s))` for all `E ≥ 1, lam, r, s, e`. -/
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
      (h1.pow 2).congr_deriv (by simp; ring)
    exact (h2.add (hasDerivAt_const (0 : ℝ)
      (∑ k ∈ Finset.univ.erase e, (Real.exp (s k)) ^ 2))).congr_deriv (by ring)
  have hsq_0 : ∑ k : Fin E, (Real.exp (Function.update s e (s e + 0) k)) ^ 2 = Z ^ 2 * pBar := by
    simp only [add_zero, Function.update_eq_self, pBar, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpk : p k = Real.exp (s k) / Z := rfl
    rw [hpk]; field_simp [hZ_pos.ne']
  have hZsq_deriv : HasDerivAt
      (fun t : ℝ => (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) ^ 2)
      (2 * Z * Real.exp (s e)) 0 := by
    have h := hZ_deriv.pow 2
    rw [hZ_0] at h
    exact h.congr_deriv (by ring)
  have hZsq_ne : (∑ k : Fin E, Real.exp (Function.update s e (s e + 0) k)) ^ 2 ≠ 0 := by
    rw [hZ_0]; exact pow_ne_zero 2 hZ_pos.ne'
  have hquot := hsq_deriv.div hZsq_deriv hZsq_ne
  rw [hsq_0, hZ_0] at hquot
  have hsum_eq : (fun t : ℝ =>
      ∑ k : Fin E, (moeRouter (Function.update s e (s e + t)) k) ^ 2) =
      fun t => (∑ k : Fin E, (Real.exp (Function.update s e (s e + t) k)) ^ 2) /
        (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) ^ 2 := by
    ext t; simp only [moeRouter, div_pow, ← Finset.sum_div]
  have hp_sq_deriv : HasDerivAt
      (fun t : ℝ => ∑ k : Fin E, (moeRouter (Function.update s e (s e + t)) k) ^ 2)
      (2 * p e * (p e - pBar)) 0 := by
    rw [hsum_eq]
    refine hquot.congr_deriv ?_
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
    rw [heq]
    exact (hp_sq_deriv.const_mul (lam * (E : ℝ) / 2)).congr_deriv (by ring)
  exact (htask.add haux_half).congr_deriv (by ring)

/-- Exact quadratic strong-convexity expansion of `moeJointPotential`. -/
theorem moeJointPotential_strong_convex_diff {E : ℕ} (lam : ℝ) (r p q : Fin E → ℝ) :
    moeJointPotential lam r p - moeJointPotential lam r q =
      (∑ e : Fin E, (p e - q e) * (lam * (E : ℝ) * q e - r e)) +
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - q e) ^ 2 := by
  simp only [moeJointPotential, moeTaskLoss, moeAuxLoss]
  have h1 : ∀ u : Fin E → ℝ, -(∑ e : Fin E, r e * u e) + lam / 2 * ((E : ℝ) * ∑ e : Fin E, u e * u e) =
      ∑ e : Fin E, (-r e * u e + lam * (E : ℝ) / 2 * (u e * u e)) := by
    intro u
    rw [Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => by ring
    · exact Finset.sum_congr rfl fun e _ => by ring
  rw [h1 p, h1 q, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => by ring

/-- **A40 Theorem 1b (Unique Interior Pareto Equilibrium)**:
For ANY `E ≥ 1`, reward vector `r`, and `lam > r̄_unif - r_min`:
1. `p*_e = 1/E + (r_e - r̄_unif) / (lam * E)` lies strictly in the interior simplex;
2. `p*` is the unique global minimizer of `moeJointPotential lam r` on the simplex;
3. Exact Pareto balance-vs-task trade-off:
   `moeAuxLoss p* p* = 1 + Var(r) / lam²` and `moeTaskLoss r p* = -r̄_unif - Var(r) / lam`. -/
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
    have hs : (E : ℝ) * r e₀ ≤ ∑ k : Fin E, r k := by
      calc (E : ℝ) * r e₀ = ∑ _k : Fin E, r e₀ := by simp
        _ ≤ ∑ k : Fin E, r k := Finset.sum_le_sum fun k _ => he₀ k (Finset.mem_univ k)
    have havg : r e₀ ≤ rMean := by
      dsimp only [rMean]
      calc r e₀ = (E : ℝ)⁻¹ * ((E : ℝ) * r e₀) := by field_simp [hEpos.ne']
        _ ≤ (E : ℝ)⁻¹ * ∑ k : Fin E, r k := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hEpos.le)
    linarith [hlam e₀]
  have hpos : ∀ e, 0 < pStar e := by
    intro e; dsimp only [pStar]
    have hgap : 0 < lam - (rMean - r e) := by linarith [hlam e]
    have heq : (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ)) =
        (lam - (rMean - r e)) / (lam * (E : ℝ)) := by field_simp [hlam_pos.ne', hEpos.ne']; ring
    rw [heq]; exact div_pos hgap (mul_pos hlam_pos hEpos)
  have hsum_dev : ∑ e : Fin E, (r e - rMean) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, rMean]
    field_simp [hEpos.ne']; ring
  have hsum : ∑ e : Fin E, pStar e = 1 := by
    simp only [pStar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hsum_dev, zero_div, add_zero]
    field_simp [hEpos.ne']
  have hdiff : ∀ p : Fin E → ℝ, (∑ e : Fin E, p e = 1) →
      moeJointPotential lam r p - moeJointPotential lam r pStar =
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (p e - pStar e) ^ 2 := by
    intro p hp_sum
    rw [moeJointPotential_strong_convex_diff lam r p pStar]
    have hlin : ∑ e : Fin E, (p e - pStar e) * (lam * (E : ℝ) * pStar e - r e) = 0 := by
      have hconst : ∀ e : Fin E, lam * (E : ℝ) * pStar e - r e = lam - rMean := by
        intro e; dsimp only [pStar]; field_simp [hlam_pos.ne', hEpos.ne']; ring
      simp_rw [hconst, ← Finset.sum_mul, Finset.sum_sub_distrib, hp_sum, hsum, sub_self, zero_mul]
    rw [hlin, zero_add]
  have haux : moeAuxLoss pStar pStar = 1 + rVar / lam ^ 2 := by
    rw [(moe_aux_loss_variance_and_bounds hE pStar (fun e => (hpos e).le) hsum).1]
    congr 1; dsimp only [pStar, rVar]
    have h : ∀ e : Fin E, ((E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ)) - (E : ℝ)⁻¹) ^ 2 =
        (r e - rMean) ^ 2 / (lam ^ 2 * (E : ℝ) ^ 2) := fun e => by ring
    simp_rw [h, ← Finset.sum_div]
    field_simp [hlam_pos.ne', hEpos.ne']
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

/-- **A40 Theorem 1c (Subcritical Vertex Collapse Minimizer)**:
For ANY `0 ≤ lam` and winner `e₀` satisfying `lam * E < Δ ≤ min_{e ≠ e₀} (r e₀ - r e)`,
the degenerate vertex `Pi.single e₀ 1` is the unique global minimizer of `moeJointPotential lam r`
on the simplex, with exact linear lower bound `Φ(p) - Φ(e_{e₀}) ≥ (Δ - lam * E) * (1 - p e₀)`. -/
theorem moeJointPotential_collapse_minimizer {E : ℕ} {lam Δ : ℝ}
    (hlam : 0 ≤ lam) (r : Fin E → ℝ) (e₀ : Fin E)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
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
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have hqe0 : q e₀ = 1 := Pi.single_eq_same e₀ 1
      rw [hqe0, show p e₀ - 1 = -(∑ e ∈ Finset.univ.erase e₀, p e) by linarith, mul_one,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hrest : ∑ e ∈ Finset.univ.erase e₀, (p e - q e) * (lam * (E : ℝ) * q e - r e) =
          ∑ e ∈ Finset.univ.erase e₀, p e * (-r e) :=
        Finset.sum_congr rfl fun e he => by
          rw [show q e = 0 from Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase he) 1]; ring
      rw [hrest, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hsplit, ← hsum_er, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [mul_comm (Δ - lam * (E : ℝ))]
    exact mul_le_mul_of_nonneg_left (by linarith [hΔ e (Finset.ne_of_mem_erase he)]) (hp_nn e)
  linarith

/-! ### 2. Coupled Task + Aux-Loss Router GD Phase Transition -/

/-- Exact partition-function contraction `Z' = ∑_k p_k exp(δ_k) ≤ 1` for `A37.moeRouterStep`. -/
lemma moeRouterStep_Z_le_one {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    (∑ k : Fin E, p k * Real.exp (s' k - s k)) ≤ 1 ∧
    (∀ k : Fin E, moeRouter s' k =
      p k * Real.exp (s' k - s k) / ∑ j : Fin E, p j * Real.exp (s' j - s j)) ∧
    (1 / 2 : ℝ) ≤ ∑ k : Fin E, p k * Real.exp (s' k - s k) := by
  intro p s'
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  have hδ_eq : ∀ k, s' k - s k = -η * p k * (g k - gBar) :=
    moeRouterStep_delta_eq η lam r s
  have hg_diff : ∀ k, |g k - gBar| ≤ lam * (E : ℝ) + R :=
    moeRouter_g_diff_le hE hlam hR r s hr
  have hδ_abs : ∀ k, |s' k - s k| ≤ 1 / 2 := by
    intro k
    rw [hδ_eq k, abs_mul, abs_mul, abs_neg, abs_of_pos hη0, abs_of_pos (hp_pos k)]
    have h1 : η * p k ≤ η := by nlinarith only [hη0, hp_le1 k]
    calc η * p k * |g k - gBar| ≤ η * (lam * (E : ℝ) + R) :=
          mul_le_mul h1 (hg_diff k) (abs_nonneg _) hη0.le
      _ ≤ 1 / 2 := hηG
  set S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hlin_sum : ∑ k : Fin E, p k * (s' k - s k) = -η * S := by
    dsimp only [S]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hδ_eq k]; ring_nf; rfl
  have hsq_sum : ∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤ η ^ 2 * S := by
    dsimp only [S]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hδ_eq k]
    have hcube : p k ^ 3 ≤ p k ^ 2 := by nlinarith only [hp_pos k, hp_le1 k]
    have : p k * (-η * p k * (g k - gBar)) ^ 2 = η ^ 2 * (p k ^ 3 * (g k - gBar) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube (sq_nonneg _)) (sq_nonneg η)
  have hZ_le : ∑ k : Fin E, p k * Real.exp (s' k - s k) ≤ 1 := by
    calc ∑ k : Fin E, p k * Real.exp (s' k - s k)
        ≤ ∑ k : Fin E, p k * (1 + (s' k - s k) + 2 * (s' k - s k) ^ 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (exp_le_quad_half ((le_abs_self _).trans (hδ_abs k))) (hp_pos k).le
      _ = (∑ k : Fin E, p k) + (∑ k : Fin E, p k * (s' k - s k)) +
          2 * (∑ k : Fin E, p k * (s' k - s k) ^ 2) := by
          have hx : ∀ k : Fin E, p k * (1 + (s' k - s k) + 2 * (s' k - s k) ^ 2) =
              p k + p k * (s' k - s k) + 2 * (p k * (s' k - s k) ^ 2) := fun k => by ring
          simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 1 + (-η * S) + 2 * (η ^ 2 * S) := by rw [hp_sum, hlin_sum]; linarith [hsq_sum]
      _ = 1 - η * (1 - 2 * η) * S := by ring
      _ ≤ 1 := by linarith [mul_nonneg (mul_nonneg hη0.le (show 0 ≤ 1 - 2 * η by linarith)) hS_nn]
  have hZ_ge : (1 / 2 : ℝ) ≤ ∑ k : Fin E, p k * Real.exp (s' k - s k) := by
    calc (1 / 2 : ℝ) = ∑ k : Fin E, p k * (1 / 2 : ℝ) := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ k : Fin E, p k * Real.exp (s' k - s k) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp_pos k).le
          linarith [(abs_le.mp (hδ_abs k)).1, Real.add_one_le_exp (s' k - s k)]
  have hrouter_eq : ∀ k : Fin E, moeRouter s' k =
      p k * Real.exp (s' k - s k) / ∑ j : Fin E, p j * Real.exp (s' j - s j) := by
    intro k
    set Z₀ : ℝ := ∑ j : Fin E, Real.exp (s j)
    have hZ₀ : 0 < Z₀ :=
      Finset.sum_pos (fun j _ => Real.exp_pos (s j)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
    have hnum : ∀ j, p j * Real.exp (s' j - s j) = Real.exp (s' j) / Z₀ := by
      intro j
      have hpj : p j = Real.exp (s j) / Z₀ := rfl
      rw [hpj, div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
    rw [hnum k]
    simp_rw [hnum, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hZ₀.ne']; rfl
  exact ⟨hZ_le, hrouter_eq, hZ_ge⟩

/-- Core quadratic displacement and step bounds for one step of `moeRouterStep`. -/
private lemma moeRouterStep_pdiff_and_lin {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG2 : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let p := moeRouter s
    let s' := moeRouterStep η lam r s
    let p' := moeRouter s'
    let Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
    let g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
    let gBar : ℝ := ∑ k : Fin E, p k * g k
    let S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
    (1 / 2 : ℝ) ≤ Z' ∧ Z' ≤ 1 ∧
    (∑ k : Fin E, (p' k - p k) ^ 2 ≤ 64 * η ^ 2 * S) ∧
    (∀ k, s' k - s k = -η * p k * (g k - gBar)) ∧
    (∀ k, |s' k - s k| ≤ 1 / 2) ∧
    (∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤ η ^ 2 * S) ∧
    (∀ k, p' k = p k * Real.exp (s' k - s k) / Z') := by
  intro p s' p' Z' g gBar S
  have hZ := moeRouterStep_Z_le_one hE hη0 hη_half hlam hR r s hr hηG2
  have hZ_le : Z' ≤ 1 := hZ.1
  have hZ_ge : (1 / 2 : ℝ) ≤ Z' := hZ.2.2
  have hZ_pos : 0 < Z' := by linarith
  have hp'_eq : ∀ k, p' k = p k * Real.exp (s' k - s k) / Z' := hZ.2.1
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  have hδ_eq : ∀ k, s' k - s k = -η * p k * (g k - gBar) :=
    moeRouterStep_delta_eq η lam r s
  have hg_diff : ∀ k, |g k - gBar| ≤ lam * (E : ℝ) + R :=
    moeRouter_g_diff_le hE hlam hR r s hr
  have hδ_abs : ∀ k, |s' k - s k| ≤ 1 / 2 := by
    intro k
    rw [hδ_eq k, abs_mul, abs_mul, abs_neg, abs_of_pos hη0, abs_of_pos (hp_pos k)]
    have h1 : η * p k ≤ η := by nlinarith only [hη0, hp_le1 k]
    calc η * p k * |g k - gBar| ≤ η * (lam * (E : ℝ) + R) :=
          mul_le_mul h1 (hg_diff k) (abs_nonneg _) hη0.le
      _ ≤ 1 / 2 := hηG2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hsum_pδ2 : ∑ k : Fin E, p k * (s' k - s k) ^ 2 ≤ η ^ 2 * S := by
    dsimp only [S]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hδ_eq k]
    have hcube : p k ^ 3 ≤ p k ^ 2 := by nlinarith only [hp_pos k, hp_le1 k]
    have : p k * (-η * p k * (g k - gBar)) ^ 2 = η ^ 2 * (p k ^ 3 * (g k - gBar) ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcube (sq_nonneg _)) (sq_nonneg η)
  have hZ_sub : (Z' - 1) ^ 2 ≤ 4 * η ^ 2 * S := by
    have habs : |Z' - 1| ≤ 2 * ∑ k : Fin E, p k * |s' k - s k| := by
      have heq : Z' - 1 = ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) := by
        have hx : ∀ k : Fin E, p k * (Real.exp (s' k - s k) - 1) =
            p k * Real.exp (s' k - s k) - p k := fun k => by ring
        simp_rw [hx, Finset.sum_sub_distrib, hp_sum]; rfl
      rw [heq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_pos (hp_pos k)]
      nlinarith only [abs_exp_sub_one_le (hδ_abs k), hp_pos k]
    have hcs : (∑ k : Fin E, p k * |s' k - s k|) ^ 2 ≤ ∑ k : Fin E, p k * (s' k - s k) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin E))
        (fun k => Real.sqrt (p k)) (fun k => Real.sqrt (p k) * |s' k - s k|)
      have hl : ∑ k : Fin E, Real.sqrt (p k) * (Real.sqrt (p k) * |s' k - s k|) =
          ∑ k : Fin E, p k * |s' k - s k| :=
        Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp_pos k).le]
      have hr1 : ∑ k : Fin E, (Real.sqrt (p k)) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt (hp_pos _).le]; exact hp_sum
      have hr2 : ∑ k : Fin E, (Real.sqrt (p k) * |s' k - s k|) ^ 2 =
          ∑ k : Fin E, p k * (s' k - s k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hp_pos k).le, sq_abs]
      rw [hl, hr1, hr2, one_mul] at h1; exact h1
    have hsq : (Z' - 1) ^ 2 ≤ (2 * ∑ k : Fin E, p k * |s' k - s k|) ^ 2 := by
      rw [← sq_abs (Z' - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith only [hsq, hcs, hsum_pδ2]
  have hterm1 : ∑ k : Fin E, p k ^ 2 * (Real.exp (s' k - s k) - 1) ^ 2 ≤ 4 * η ^ 2 * S := by
    dsimp only [S]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have he : (Real.exp (s' k - s k) - 1) ^ 2 ≤ 4 * (s' k - s k) ^ 2 := by
      rw [← sq_abs (Real.exp (s' k - s k) - 1), ← sq_abs (s' k - s k)]
      nlinarith only [abs_exp_sub_one_le (hδ_abs k), abs_nonneg (Real.exp (s' k - s k) - 1),
        abs_nonneg (s' k - s k)]
    have hδ2 : (s' k - s k) ^ 2 = η ^ 2 * (p k ^ 2 * (g k - gBar) ^ 2) := by
      rw [hδ_eq k]; ring
    have hp2 : p k ^ 2 ≤ 1 := by nlinarith only [hp_pos k, hp_le1 k]
    calc p k ^ 2 * (Real.exp (s' k - s k) - 1) ^ 2
        ≤ p k ^ 2 * (4 * (s' k - s k) ^ 2) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ ≤ 1 * (4 * (s' k - s k) ^ 2) := mul_le_mul_of_nonneg_right hp2 (by positivity)
      _ = 4 * η ^ 2 * (p k ^ 2 * (g k - gBar) ^ 2) := by rw [hδ2]; ring
  have hsum_p2 : ∑ k : Fin E, p k ^ 2 ≤ 1 :=
    (Finset.sum_le_sum fun k _ => by nlinarith only [hp_pos k, hp_le1 k]).trans_eq hp_sum
  have hp_diff_sq : ∑ k : Fin E, (p' k - p k) ^ 2 ≤ 64 * η ^ 2 * S := by
    have hle : ∑ k : Fin E, (p' k - p k) ^ 2 ≤
        8 * (∑ k : Fin E, p k ^ 2 * (Real.exp (s' k - s k) - 1) ^ 2) +
        8 * (∑ k : Fin E, p k ^ 2) * (Z' - 1) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hEq : p' k - p k = p k * ((Real.exp (s' k - s k) - 1) - (Z' - 1)) / Z' := by
        rw [hp'_eq k]; field_simp [hZ_pos.ne']; ring
      rw [hEq, div_pow, mul_pow]
      have hZ2 : (1 / 4 : ℝ) ≤ Z' ^ 2 := by nlinarith only [hZ_ge]
      have hsub : ((Real.exp (s' k - s k) - 1) - (Z' - 1)) ^ 2 ≤
          2 * (Real.exp (s' k - s k) - 1) ^ 2 + 2 * (Z' - 1) ^ 2 := by
        nlinarith only [sq_nonneg ((Real.exp (s' k - s k) - 1) + (Z' - 1))]
      have hdiv : p k ^ 2 * ((Real.exp (s' k - s k) - 1) - (Z' - 1)) ^ 2 / Z' ^ 2 ≤
          4 * (p k ^ 2 * ((Real.exp (s' k - s k) - 1) - (Z' - 1)) ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        have hnn : 0 ≤ p k ^ 2 * ((Real.exp (s' k - s k) - 1) - (Z' - 1)) ^ 2 := by positivity
        nlinarith only [hZ2, hnn]
      nlinarith only [sq_nonneg (p k), hsub, hdiv]
    have hZ_sub_nn : 0 ≤ (Z' - 1) ^ 2 := sq_nonneg _
    nlinarith only [hle, hterm1, hsum_p2, hZ_sub, hZ_sub_nn]
  exact ⟨hZ_ge, hZ_le, hp_diff_sq, hδ_eq, hδ_abs, hsum_pδ2, hp'_eq⟩

private lemma moeRouterStep_quad_descent {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 72) :
    let p := moeRouter s
    let p' := moeRouter (moeRouterStep η lam r s)
    let g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
    let gBar : ℝ := ∑ k : Fin E, p k * g k
    let S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
    moeJointPotential lam r p' - moeJointPotential lam r p ≤ -(η / 2) * S := by
  intro p p' g gBar S
  set s' := moeRouterStep η lam r s
  set Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
  set G := lam * (E : ℝ) + R
  have hG_nn : 0 ≤ G := by positivity
  rcases moeRouterStep_pdiff_and_lin hE hη0 hη_half hlam hR r s hr (by linarith) with
    ⟨hZ_ge, hZ_le, hp_diff_sq, hδ_eq, hδ_abs, hsum_pδ2, hp'_eq⟩
  have hZ_pos : 0 < Z' := by linarith
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hg_diff : ∀ k, |g k - gBar| ≤ G := moeRouter_g_diff_le hE hlam hR r s hr
  have hshift := moeRouterStep_linear_shift hE s s' g hp'_eq hZ_pos
  have hnum_le : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g k - gBar) ≤
      -η * S + 2 * G * η ^ 2 * S := by
    have hsplit : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g k - gBar) =
        (∑ k : Fin E, p k * (s' k - s k) * (g k - gBar)) +
          ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g k - gBar) := by
      have hx : ∀ k, p k * (Real.exp (s' k - s k) - 1) * (g k - gBar) =
          p k * (s' k - s k) * (g k - gBar) +
            p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g k - gBar) := fun k => by ring
      simp_rw [hx, Finset.sum_add_distrib]
    have hmain : ∑ k : Fin E, p k * (s' k - s k) * (g k - gBar) = -η * S := by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hδ_eq k]; ring
    have hrem : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g k - gBar) ≤
        2 * G * η ^ 2 * S := by
      calc ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g k - gBar)
          ≤ ∑ k : Fin E, p k * (2 * (s' k - s k) ^ 2) * G := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hρ_nn : 0 ≤ Real.exp (s' k - s k) - 1 - (s' k - s k) := by
              linarith [Real.add_one_le_exp (s' k - s k)]
            have hρ_hi : Real.exp (s' k - s k) - 1 - (s' k - s k) ≤ 2 * (s' k - s k) ^ 2 := by
              linarith [exp_le_quad_half ((le_abs_self _).trans (hδ_abs k))]
            calc p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g k - gBar)
                ≤ p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * G :=
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg_diff k))
                    (mul_nonneg (hp_pos k).le hρ_nn)
              _ ≤ p k * (2 * (s' k - s k) ^ 2) * G :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hρ_hi (hp_pos k).le) hG_nn
        _ = 2 * G * ∑ k : Fin E, p k * (s' k - s k) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 2 * G * (η ^ 2 * S) := mul_le_mul_of_nonneg_left hsum_pδ2 (by positivity)
        _ = 2 * G * η ^ 2 * S := by ring
    linarith [hsplit, hmain, hrem]
  have hlin_term : ∑ k : Fin E, (p' k - p k) * g k ≤ -η * S + 4 * G * η ^ 2 * S := by
    rw [hshift]
    have hηS : 0 ≤ η * S := mul_nonneg hη0.le hS_nn
    have hGηS : 0 ≤ G * η ^ 2 * S := by positivity
    have hdiv1 : (-η * S) / Z' ≤ -η * S := by
      rw [div_le_iff₀ hZ_pos]; nlinarith only [hZ_le, hηS]
    have hdiv2 : (2 * G * η ^ 2 * S) / Z' ≤ 4 * G * η ^ 2 * S := by
      rw [div_le_iff₀ hZ_pos]; nlinarith only [hZ_ge, hGηS]
    calc (∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g k - gBar)) / Z'
        ≤ (-η * S + 2 * G * η ^ 2 * S) / Z' := div_le_div_of_nonneg_right hnum_le hZ_pos.le
      _ = (-η * S) / Z' + (2 * G * η ^ 2 * S) / Z' := add_div _ _ _
      _ ≤ -η * S + 4 * G * η ^ 2 * S := add_le_add hdiv1 hdiv2
  rw [moeJointPotential_strong_convex_diff lam r p' p]
  have hquad : (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p' k - p k) ^ 2 ≤ 32 * G * η ^ 2 * S := by
    have hle : lam * (E : ℝ) ≤ G := by dsimp [G]; linarith
    have h1 : (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p' k - p k) ^ 2 ≤
        (G / 2) * (64 * η ^ 2 * S) :=
      mul_le_mul (by linarith) hp_diff_sq
        (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    linarith
  have hcoeff : 36 * (η * G) ≤ 1 / 2 := by linarith [hηG]
  have hηS : 0 ≤ η * S := mul_nonneg hη0.le hS_nn
  have hfin : 36 * G * η ^ 2 * S ≤ (η / 2) * S := by
    calc 36 * G * η ^ 2 * S = (36 * (η * G)) * (η * S) := by ring
      _ ≤ (1 / 2) * (η * S) := mul_le_mul_of_nonneg_right hcoeff hηS
      _ = (η / 2) * S := by ring
  linarith [hlin_term, hquad, hfin]

/-- Single-step auxiliary-loss contraction under an arbitrary time-varying reward vector `r`. -/
private lemma moeRouterStep_aux_forcing_step {E : ℕ} (hE : 0 < E) {η lam R c₀ : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hlam : 0 < lam) (hR : 0 ≤ R) (hc₀ : 0 < c₀)
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hfloor : ∀ k, c₀ ≤ moeRouter s k)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 288) :
    let Φ₀ : (Fin E → ℝ) → ℝ := fun p => (lam / 2) * (moeAuxLoss p p - 1)
    Φ₀ (moeRouter (moeRouterStep η lam r s)) ≤
      (1 - η * lam * (E : ℝ) * c₀ ^ 2 / 2) * Φ₀ (moeRouter s) +
        (5 * η / 4) * ∑ k : Fin E, (r k) ^ 2 := by
  intro Φ₀
  set p := moeRouter s
  set s' := moeRouterStep η lam r s
  set p' := moeRouter s'
  set Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
  set G := lam * (E : ℝ) + R
  set g0 : Fin E → ℝ := fun k => lam * (E : ℝ) * p k
  set g0Bar : ℝ := ∑ k : Fin E, p k * g0 k
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  set rBar : ℝ := ∑ k : Fin E, p k * r k
  set S₀ : ℝ := ∑ k : Fin E, p k ^ 2 * (g0 k - g0Bar) ^ 2
  set S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
  set Br : ℝ := ∑ k : Fin E, p k ^ 2 * (r k - rBar) ^ 2
  have hG_nn : 0 ≤ G := by positivity
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  rcases moeRouterStep_pdiff_and_lin hE hη0 hη_half hlam.le hR r s hr (by linarith) with
    ⟨hZ_ge, hZ_le, hp_diff_sq, hδ_eq, hδ_abs, hsum_pδ2, hp'_eq⟩
  have hZ_pos : 0 < Z' := by linarith
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hS0_nn : 0 ≤ S₀ := Finset.sum_nonneg fun k _ => by positivity
  have hBr_nn : 0 ≤ Br := Finset.sum_nonneg fun k _ => by positivity
  have hgb : gBar = g0Bar - rBar := by
    dsimp only [gBar, g0Bar, rBar, g]
    have hx : ∀ k, p k * (lam * (E : ℝ) * p k - r k) =
        p k * (lam * (E : ℝ) * p k) - p k * r k := fun k => by ring
    simp_rw [hx, Finset.sum_sub_distrib]; rfl
  have hΦ_eq : ∀ q : Fin E → ℝ, Φ₀ q = moeJointPotential lam (fun _ => 0) q - lam / 2 := by
    intro q; simp only [Φ₀, moeJointPotential, moeTaskLoss, zero_mul, Finset.sum_const_zero,
      neg_zero, zero_add]; ring
  have hΦ_diff : Φ₀ p' - Φ₀ p =
      (∑ k : Fin E, (p' k - p k) * g0 k) + (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p' k - p k) ^ 2 := by
    rw [hΦ_eq p', hΦ_eq p]
    have := moeJointPotential_strong_convex_diff lam (fun _ => 0) p' p
    simp only [sub_zero] at this
    dsimp only [g0]; linarith
  have hS_le : S ≤ 2 * S₀ + 2 * Br := by
    dsimp only [S, S₀, Br]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hg_sub : g k - gBar = (g0 k - g0Bar) - (r k - rBar) := by
      rw [hgb]; dsimp only [g, g0]; ring
    rw [hg_sub]
    nlinarith only [sq_nonneg (p k), sq_nonneg ((g0 k - g0Bar) + (r k - rBar))]
  have hBr_le : Br ≤ ∑ k : Fin E, (r k) ^ 2 := by
    have h1 : Br ≤ ∑ k : Fin E, p k * (r k - rBar) ^ 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (by nlinarith only [hp_pos k, hp_le1 k]) (sq_nonneg _)
    have h2 : ∑ k : Fin E, p k * (r k - rBar) ^ 2 = (∑ k : Fin E, p k * (r k) ^ 2) - rBar ^ 2 := by
      have hx : ∀ k, p k * (r k - rBar) ^ 2 =
          p k * (r k) ^ 2 - 2 * rBar * (p k * r k) + rBar ^ 2 * p k := fun k => by ring
      simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
      dsimp only [rBar]; ring
    have h3 : ∑ k : Fin E, p k * (r k) ^ 2 ≤ ∑ k : Fin E, (r k) ^ 2 :=
      Finset.sum_le_sum fun k _ => by nlinarith only [hp_le1 k, sq_nonneg (r k)]
    nlinarith only [h1, h2, h3, sq_nonneg rBar]
  have hg0_abs : ∀ k, |g0 k - g0Bar| ≤ G := by
    intro k
    have h := moeRouter_g_diff_le hE hlam.le le_rfl (fun _ => 0) s (fun _ _ => by norm_num) k
    simp only [sub_zero, add_zero] at h
    exact h.trans (by dsimp [G]; linarith)
  have hshift := moeRouterStep_linear_shift hE s s' g0 hp'_eq hZ_pos
  have hnum_le : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g0 k - g0Bar) ≤
      -(η / 2) * S₀ + (η / 2) * Br + 2 * G * η ^ 2 * S := by
    have hsplit : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g0 k - g0Bar) =
        (∑ k : Fin E, p k * (s' k - s k) * (g0 k - g0Bar)) +
          ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g0 k - g0Bar) := by
      have hx : ∀ k, p k * (Real.exp (s' k - s k) - 1) * (g0 k - g0Bar) =
          p k * (s' k - s k) * (g0 k - g0Bar) +
            p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g0 k - g0Bar) := fun k => by ring
      simp_rw [hx, Finset.sum_add_distrib]
    have hmain : ∑ k : Fin E, p k * (s' k - s k) * (g0 k - g0Bar) ≤ -(η / 2) * S₀ + (η / 2) * Br := by
      calc ∑ k : Fin E, p k * (s' k - s k) * (g0 k - g0Bar)
          ≤ ∑ k : Fin E, (-(η / 2) * (p k ^ 2 * (g0 k - g0Bar) ^ 2) +
              (η / 2) * (p k ^ 2 * (r k - rBar) ^ 2)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [hδ_eq k]
            have hsub : g k - gBar = (g0 k - g0Bar) - (r k - rBar) := by
              rw [hgb]; dsimp only [g, g0]; ring
            rw [hsub]
            have ham : -(g0 k - g0Bar - (r k - rBar)) * (g0 k - g0Bar) ≤
                -(1 / 2) * (g0 k - g0Bar) ^ 2 + (1 / 2) * (r k - rBar) ^ 2 := by
              nlinarith only [sq_nonneg ((g0 k - g0Bar) - (r k - rBar))]
            have hmul := mul_le_mul_of_nonneg_left ham (mul_nonneg hη0.le (sq_nonneg (p k)))
            linarith
        _ = -(η / 2) * S₀ + (η / 2) * Br := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [S₀, Br]
    have hrem : ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g0 k - g0Bar) ≤
        2 * G * η ^ 2 * S := by
      calc ∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g0 k - g0Bar)
          ≤ ∑ k : Fin E, p k * (2 * (s' k - s k) ^ 2) * G := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hρ_nn : 0 ≤ Real.exp (s' k - s k) - 1 - (s' k - s k) := by
              linarith [Real.add_one_le_exp (s' k - s k)]
            have hρ_hi : Real.exp (s' k - s k) - 1 - (s' k - s k) ≤ 2 * (s' k - s k) ^ 2 := by
              linarith [exp_le_quad_half ((le_abs_self _).trans (hδ_abs k))]
            calc p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * (g0 k - g0Bar)
                ≤ p k * (Real.exp (s' k - s k) - 1 - (s' k - s k)) * G :=
                  mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg0_abs k))
                    (mul_nonneg (hp_pos k).le hρ_nn)
              _ ≤ p k * (2 * (s' k - s k) ^ 2) * G :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hρ_hi (hp_pos k).le) hG_nn
        _ = 2 * G * ∑ k : Fin E, p k * (s' k - s k) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 2 * G * (η ^ 2 * S) := mul_le_mul_of_nonneg_left hsum_pδ2 (by positivity)
        _ = 2 * G * η ^ 2 * S := by ring
    linarith [hsplit, hmain, hrem]
  have hlin_le : ∑ k : Fin E, (p' k - p k) * g0 k ≤
      -(η / 2) * S₀ + η * Br + 4 * G * η ^ 2 * S := by
    rw [hshift]
    have hηS0 : 0 ≤ η * S₀ := mul_nonneg hη0.le hS0_nn
    have hηBr : 0 ≤ η * Br := mul_nonneg hη0.le hBr_nn
    have hGηS : 0 ≤ G * η ^ 2 * S := by positivity
    have hd1 : (-(η / 2) * S₀) / Z' ≤ -(η / 2) * S₀ := by
      rw [div_le_iff₀ hZ_pos]; nlinarith only [hZ_le, hηS0]
    have hd2 : ((η / 2) * Br) / Z' ≤ η * Br := by
      rw [div_le_iff₀ hZ_pos]; nlinarith only [hZ_ge, hηBr]
    have hd3 : (2 * G * η ^ 2 * S) / Z' ≤ 4 * G * η ^ 2 * S := by
      rw [div_le_iff₀ hZ_pos]; nlinarith only [hZ_ge, hGηS]
    calc (∑ k : Fin E, p k * (Real.exp (s' k - s k) - 1) * (g0 k - g0Bar)) / Z'
        ≤ (-(η / 2) * S₀ + (η / 2) * Br + 2 * G * η ^ 2 * S) / Z' :=
          div_le_div_of_nonneg_right hnum_le hZ_pos.le
      _ = (-(η / 2) * S₀) / Z' + ((η / 2) * Br) / Z' + (2 * G * η ^ 2 * S) / Z' := by ring
      _ ≤ -(η / 2) * S₀ + η * Br + 4 * G * η ^ 2 * S := by linarith
  have hquad : (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p' k - p k) ^ 2 ≤ 32 * G * η ^ 2 * S := by
    have h1 : (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p' k - p k) ^ 2 ≤
        (G / 2) * (64 * η ^ 2 * S) :=
      mul_le_mul (by dsimp [G]; linarith) hp_diff_sq
        (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
    linarith
  have hdrop : Φ₀ p' - Φ₀ p ≤ -(η / 4) * S₀ + (5 * η / 4) * Br := by
    rw [hΦ_diff]
    have h36 : 36 * G * η ^ 2 * S ≤ 72 * (η * G) * η * (S₀ + Br) := by
      have h1 : 36 * G * η ^ 2 * S ≤ 36 * G * η ^ 2 * (2 * S₀ + 2 * Br) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
      linarith
    have hc : 72 * (η * G) ≤ 1 / 4 := by linarith [hηG]
    have h2 : 72 * (η * G) * η * (S₀ + Br) ≤ (η / 4) * (S₀ + Br) := by
      calc 72 * (η * G) * η * (S₀ + Br) = (72 * (η * G)) * (η * (S₀ + Br)) := by ring
        _ ≤ (1 / 4) * (η * (S₀ + Br)) := mul_le_mul_of_nonneg_right hc (mul_nonneg hη0.le (add_nonneg hS0_nn hBr_nn))
        _ = (η / 4) * (S₀ + Br) := by ring
    linarith [hlin_le, hquad, h36, h2]
  have hS0_ge : 2 * lam * (E : ℝ) * c₀ ^ 2 * Φ₀ p ≤ S₀ := by
    have h1 : c₀ ^ 2 * ∑ k : Fin E, (g0 k - g0Bar) ^ 2 ≤ S₀ := by
      dsimp only [S₀]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (by nlinarith only [hfloor k, hc₀]) (sq_nonneg _)
    have h2 : ∑ k : Fin E, (g0 k - lam) ^ 2 ≤ ∑ k : Fin E, (g0 k - g0Bar) ^ 2 := by
      have hexp : ∑ k : Fin E, (g0 k - g0Bar) ^ 2 =
          (∑ k : Fin E, (g0 k - lam) ^ 2) + (E : ℝ) * (lam - g0Bar) ^ 2 := by
        have hx : ∀ k, (g0 k - g0Bar) ^ 2 =
            (g0 k - lam) ^ 2 + 2 * (lam - g0Bar) * (g0 k - lam) + (lam - g0Bar) ^ 2 :=
          fun k => by ring
        simp_rw [hx, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hz : ∑ k : Fin E, (g0 k - lam) = 0 := by
          simp only [g0, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        rw [hz, mul_zero, add_zero]
      linarith [mul_nonneg hEpos.le (sq_nonneg (lam - g0Bar))]
    have h3 : ∑ k : Fin E, (g0 k - lam) ^ 2 = 2 * lam * (E : ℝ) * Φ₀ p := by
      rw [show Φ₀ p = (lam * (E : ℝ) / 2) * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 by
        dsimp only [Φ₀]
        rw [(moe_aux_loss_variance_and_bounds hE p (fun k => (hp_pos k).le) hp_sum).1]; ring]
      rw [show 2 * lam * (E : ℝ) * ((lam * (E : ℝ) / 2) * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2) =
          (lam * (E : ℝ)) ^ 2 * ∑ k : Fin E, (p k - (E : ℝ)⁻¹) ^ 2 by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [g0]; field_simp [hEpos.ne']
    calc 2 * lam * (E : ℝ) * c₀ ^ 2 * Φ₀ p
        = c₀ ^ 2 * ∑ k : Fin E, (g0 k - lam) ^ 2 := by rw [h3]; ring
      _ ≤ c₀ ^ 2 * ∑ k : Fin E, (g0 k - g0Bar) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg c₀)
      _ ≤ S₀ := h1
  have hS0_mul := mul_le_mul_of_nonneg_left hS0_ge (show 0 ≤ η / 4 by positivity)
  have hBr_mul := mul_le_mul_of_nonneg_left hBr_le (show 0 ≤ 5 * η / 4 by positivity)
  linarith [hdrop, hS0_mul, hBr_mul]

/-- Single-step universal non-collapse floor lemma (reusable for time-varying `r_t`!). -/
private lemma moeRouterStep_floor_step {E : ℕ} (hE : 0 < E) {η lam R c₀ : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hR : 0 ≤ R) (hlamR : R < lam)
    (hc₀_le : c₀ ≤ (lam - R) / (4 * lam * (E : ℝ)))
    (r s : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2)
    (hih : ∀ e : Fin E, c₀ ≤ moeRouter s e) :
    ∀ e : Fin E, c₀ ≤ moeRouter (moeRouterStep η lam r s) e := by
  intro e
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hlam_pos : 0 < lam := by linarith
  set γ : ℝ := (lam - R) / (2 * lam * (E : ℝ))
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  set s' := moeRouterStep η lam r s
  set p := moeRouter s
  have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hE s
  have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
  have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hE s
  have hZ := moeRouterStep_Z_le_one hE hη0 hη_half hlam_pos.le hR r s hr hηG
  set Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
  have hZ_le : Z' ≤ 1 := hZ.1
  have hZ_pos : 0 < Z' := by linarith [hZ.2.2]
  rw [hZ.2.1 e]
  set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
  set gBar : ℝ := ∑ k : Fin E, p k * g k
  have hδ_eq : s' e - s e = -η * p e * (g e - gBar) := moeRouterStep_delta_eq η lam r s e
  by_cases hle : p e ≤ γ
  · have hrbar_le : ∑ k : Fin E, p k * r k ≤ r e + R := by
      calc ∑ k : Fin E, p k * r k
          ≤ ∑ k : Fin E, p k * (r e + R) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [hr k e]) (hp_pos k).le
        _ = r e + R := by rw [← Finset.sum_mul, hp_sum, one_mul]
    have hgBar_ge : lam - r e - R ≤ gBar := by
      have hgb : gBar = lam * (E : ℝ) * (∑ k : Fin E, p k ^ 2) - ∑ k : Fin E, p k * r k := by
        dsimp only [gBar, g]
        have hx : ∀ k, p k * (lam * (E : ℝ) * p k - r k) =
            lam * (E : ℝ) * p k ^ 2 - p k * r k := fun k => by ring
        simp_rw [hx, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum2 : (E : ℝ)⁻¹ ≤ ∑ k : Fin E, p k ^ 2 := sum_sq_ge_one_div_card hE p hp_sum
      have h1 : lam ≤ lam * (E : ℝ) * (∑ k : Fin E, p k ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hlam_pos.le hEpos.le)
        have hsimp : lam * (E : ℝ) * (E : ℝ)⁻¹ = lam := by field_simp [hEpos.ne']
        linarith
      linarith
    have hge_le : g e ≤ (lam - R) / 2 - r e := by
      have h1 : lam * (E : ℝ) * p e ≤ (lam - R) / 2 := by
        calc lam * (E : ℝ) * p e ≤ lam * (E : ℝ) * γ :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (lam - R) / 2 := by dsimp [γ]; field_simp [hlam_pos.ne', hEpos.ne']
      dsimp only [g]; linarith
    have hδ_nn : 0 ≤ s' e - s e := by
      rw [hδ_eq]
      have h1 : 0 ≤ η * p e * (gBar - g e) :=
        mul_nonneg (mul_nonneg hη0.le (hp_pos e).le) (by linarith)
      linarith
    calc c₀ ≤ p e := hih e
      _ ≤ p e * Real.exp (s' e - s e) :=
          le_mul_of_one_le_right (hp_pos e).le (Real.one_le_exp hδ_nn)
      _ ≤ p e * Real.exp (s' e - s e) / Z' := by
          rw [le_div_iff₀ hZ_pos]
          exact mul_le_of_le_one_right (mul_nonneg (hp_pos e).le (Real.exp_pos _).le) hZ_le
  · push_neg at hle
    have hgb_diff : g e - gBar ≤ lam * (E : ℝ) + R :=
      (le_abs_self _).trans (moeRouter_g_diff_le hE hlam_pos.le hR r s hr e)
    have hδ_lo : -(1 / 2 : ℝ) ≤ s' e - s e := by
      rw [hδ_eq]
      have h1 : η * p e ≤ η := by nlinarith only [hη0, hp_le1 e]
      have h2 : η * p e * (g e - gBar) ≤ η * (lam * (E : ℝ) + R) := by
        by_cases hgn : 0 ≤ g e - gBar
        · exact mul_le_mul h1 hgb_diff hgn hη0.le
        · have hneg : η * p e * (g e - gBar) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη0.le (hp_pos e).le) (by linarith)
          have hnn : 0 ≤ η * (lam * (E : ℝ) + R) := by positivity
          linarith
      linarith
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (s' e - s e) := by
      linarith [Real.add_one_le_exp (s' e - s e)]
    have hc₀_γ2 : c₀ ≤ γ / 2 := by
      calc c₀ ≤ (lam - R) / (4 * lam * (E : ℝ)) := hc₀_le
        _ = γ / 2 := by dsimp [γ]; ring
    calc c₀ ≤ γ / 2 := hc₀_γ2
      _ ≤ p e * Real.exp (s' e - s e) := by nlinarith only [hle, hexp_half, hγ_pos]
      _ ≤ p e * Real.exp (s' e - s e) / Z' := by
          rw [le_div_iff₀ hZ_pos]
          exact mul_le_of_le_one_right (mul_nonneg (hp_pos e).le (Real.exp_pos _).le) hZ_le

/-- **A40 Theorem 2a (Universal Non-Collapse Floor for Coupled Task + Aux-Loss MoE)**: -/
theorem moe_coupled_aux_noncollapse_floor {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hR : 0 ≤ R) (hlamR : R < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 2) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ (lam - R) / (4 * lam * (E : ℝ)) ∧
      (∀ e : Fin E, c₀ ≤ moeRouter s₀ e) ∧
      ∀ t : ℕ, ∀ e : Fin E, c₀ ≤ moeRouter (traj t) e := by
  intro traj
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hlam_pos : 0 < lam := by linarith
  rcases Finset.exists_min_image Finset.univ (moeRouter s₀) ⟨⟨0, hE⟩, Finset.mem_univ _⟩ with
    ⟨e_min, _, he_min⟩
  set c₀ : ℝ := min (moeRouter s₀ e_min) ((lam - R) / (4 * lam * (E : ℝ)))
  have hc₀_pos : 0 < c₀ := lt_min (moeRouter_pos' hE s₀ e_min) (div_pos (by linarith) (by positivity))
  have hc₀_le : c₀ ≤ (lam - R) / (4 * lam * (E : ℝ)) := min_le_right _ _
  have hc₀_init : ∀ e, c₀ ≤ moeRouter s₀ e := fun e =>
    (min_le_left _ _).trans (he_min e (Finset.mem_univ e))
  refine ⟨c₀, hc₀_pos, hc₀_le, hc₀_init, fun t => ?_⟩
  induction t with
  | zero => exact hc₀_init
  | succ t ih =>
      rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
        dsimp only [traj]; rw [Function.iterate_succ_apply']]
      exact moeRouterStep_floor_step hE hη0 hη_half hR hlamR hc₀_le r (traj t) hr hηG ih

/-- **A40 Theorem 2b (Global Exponential Convergence to Unique Pareto Equilibrium)**: -/
theorem moe_coupled_aux_global_exp_convergence {E : ℕ} (hE : 0 < E) {η lam R : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hR : 0 ≤ R) (hlamR : R < lam)
    (r s₀ : Fin E → ℝ) (hr : ∀ i j, r i - r j ≤ R)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 72) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let rMean := (E : ℝ)⁻¹ * ∑ k : Fin E, r k
    let pStar : Fin E → ℝ := fun e => (E : ℝ)⁻¹ + (r e - rMean) / (lam * (E : ℝ))
    ∃ c₀ : ℝ, 0 < c₀ ∧ 0 < η * lam * (E : ℝ) * c₀ ^ 2 ∧ η * lam * (E : ℝ) * c₀ ^ 2 < 1 ∧
      ∀ t : ℕ,
        moeJointPotential lam r (moeRouter (traj t)) - moeJointPotential lam r pStar ≤
          (1 - η * lam * (E : ℝ) * c₀ ^ 2) ^ t *
            (moeJointPotential lam r (moeRouter s₀) - moeJointPotential lam r pStar) ∧
        (lam * (E : ℝ) / 2) * ∑ e : Fin E, (moeRouter (traj t) e - pStar e) ^ 2 ≤
          (1 - η * lam * (E : ℝ) * c₀ ^ 2) ^ t *
            (moeJointPotential lam r (moeRouter s₀) - moeJointPotential lam r pStar) := by
  intro traj rMean pStar
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hlam_pos : 0 < lam := by linarith
  rcases moe_coupled_aux_noncollapse_floor hE hη0 hη_half hR hlamR r s₀ hr (by linarith) with
    ⟨c₀, hc₀_pos, hc₀_le, _, hfloor⟩
  have hlam_int : ∀ e : Fin E, rMean - r e < lam := by
    intro e
    have hs : ∑ k : Fin E, r k ≤ (E : ℝ) * (r e + R) := by
      calc ∑ k : Fin E, r k ≤ ∑ _k : Fin E, (r e + R) :=
            Finset.sum_le_sum fun k _ => by linarith [hr k e]
        _ = (E : ℝ) * (r e + R) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have havg : rMean ≤ r e + R := by
      dsimp [rMean]
      calc (E : ℝ)⁻¹ * ∑ k : Fin E, r k ≤ (E : ℝ)⁻¹ * ((E : ℝ) * (r e + R)) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hEpos.le)
        _ = r e + R := by field_simp [hEpos.ne']
    linarith
  have hmin := moeJointPotential_interior_minimizer hE r hlam_int
  have hpot_eq := hmin.2.2.1
  have hpS_sum : ∑ e : Fin E, pStar e = 1 := hmin.2.1
  have hc₀_le1 : c₀ ≤ 1 := by
    have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hnum : lam - R ≤ lam := by linarith
    have hden : 4 * lam ≤ 4 * lam * (E : ℝ) := by nlinarith only [hlam_pos, hE1]
    have hdiv : (lam - R) / (4 * lam * (E : ℝ)) ≤ lam / (4 * lam) :=
      div_le_div₀ hlam_pos.le hnum (by positivity) hden
    have hq : lam / (4 * lam) = 1 / 4 := by field_simp [hlam_pos.ne']
    linarith [hc₀_le, hdiv, hq]
  set ρ := η * lam * (E : ℝ) * c₀ ^ 2
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith only [hc₀_pos, hc₀_le1]
    have h1 : lam * (E : ℝ) * c₀ ^ 2 ≤ lam * (E : ℝ) + R := by
      have : lam * (E : ℝ) * c₀ ^ 2 ≤ lam * (E : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
      linarith
    linarith [mul_le_mul_of_nonneg_left h1 hη0.le, hηG]
  have hmain : ∀ t : ℕ,
      moeJointPotential lam r (moeRouter (traj t)) - moeJointPotential lam r pStar ≤
        (1 - ρ) ^ t *
          (moeJointPotential lam r (moeRouter s₀) - moeJointPotential lam r pStar) := by
    intro t; induction t with
    | zero => simp [traj]
    | succ t ih =>
        set s := traj t
        have htraj_succ : traj (t + 1) = moeRouterStep η lam r s := by
          dsimp only [traj, s]; rw [Function.iterate_succ_apply']
        rw [htraj_succ]
        set p := moeRouter s
        set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
        set gBar : ℝ := ∑ k : Fin E, p k * g k
        set S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
        have hdesc := moeRouterStep_quad_descent hE hη0 hη_half hlam_pos.le hR r s hr hηG
        have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hE s
        have hconst : ∀ e : Fin E, g e - (lam - rMean) = lam * (E : ℝ) * (p e - pStar e) := by
          intro e; dsimp only [g, pStar]; field_simp [hlam_pos.ne', hEpos.ne']; ring
        have hvar : ∑ e : Fin E, (g e - (lam - rMean)) ^ 2 ≤ ∑ e : Fin E, (g e - gBar) ^ 2 := by
          have hexp : ∑ e : Fin E, (g e - gBar) ^ 2 =
              (∑ e : Fin E, (g e - (lam - rMean)) ^ 2) +
                (E : ℝ) * ((lam - rMean) - gBar) ^ 2 := by
            have h : ∀ e : Fin E, (g e - gBar) ^ 2 =
                (g e - (lam - rMean)) ^ 2 +
                  2 * ((lam - rMean) - gBar) * (g e - (lam - rMean)) +
                  ((lam - rMean) - gBar) ^ 2 := fun e => by ring
            simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hz : ∑ e : Fin E, (g e - (lam - rMean)) = 0 := by
              simp_rw [hconst, ← Finset.mul_sum, Finset.sum_sub_distrib, hp_sum, hpS_sum,
                sub_self, mul_zero]
            rw [hz, mul_zero, add_zero]
          linarith [mul_nonneg hEpos.le (sq_nonneg ((lam - rMean) - gBar))]
        have hS_ge : 2 * lam * (E : ℝ) * c₀ ^ 2 *
            (moeJointPotential lam r p - moeJointPotential lam r pStar) ≤ S := by
          have h1 : c₀ ^ 2 * ∑ e : Fin E, (g e - gBar) ^ 2 ≤ S := by
            dsimp only [S]; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_right (by nlinarith only [hfloor t e, hc₀_pos]) (sq_nonneg _)
          have h2 : ∑ e : Fin E, (g e - (lam - rMean)) ^ 2 =
              2 * lam * (E : ℝ) * (moeJointPotential lam r p - moeJointPotential lam r pStar) := by
            rw [hpot_eq p hp_sum]
            simp_rw [hconst, mul_pow, ← Finset.mul_sum]; ring
          calc 2 * lam * (E : ℝ) * c₀ ^ 2 *
                (moeJointPotential lam r p - moeJointPotential lam r pStar)
              = c₀ ^ 2 * ∑ e : Fin E, (g e - (lam - rMean)) ^ 2 := by rw [h2]; ring
            _ ≤ c₀ ^ 2 * ∑ e : Fin E, (g e - gBar) ^ 2 := mul_le_mul_of_nonneg_left hvar (sq_nonneg c₀)
            _ ≤ S := h1
        have hS_mul := mul_le_mul_of_nonneg_left hS_ge (show 0 ≤ η / 2 by positivity)
        have hstep_le : moeJointPotential lam r (moeRouter (moeRouterStep η lam r s)) -
            moeJointPotential lam r pStar ≤
            (1 - ρ) * (moeJointPotential lam r p - moeJointPotential lam r pStar) := by
          dsimp only [ρ]; linarith [hdesc, hS_mul]
        calc moeJointPotential lam r (moeRouter (moeRouterStep η lam r s)) -
              moeJointPotential lam r pStar
            ≤ (1 - ρ) * (moeJointPotential lam r p - moeJointPotential lam r pStar) := hstep_le
          _ ≤ (1 - ρ) * ((1 - ρ) ^ t *
                (moeJointPotential lam r (moeRouter s₀) - moeJointPotential lam r pStar)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - ρ) ^ (t + 1) *
                (moeJointPotential lam r (moeRouter s₀) - moeJointPotential lam r pStar) := by ring
  refine ⟨c₀, hc₀_pos, hρ_pos, hρ_lt1, fun t => ?_⟩
  exact ⟨hmain t, by rw [← hpot_eq (moeRouter (traj t)) (moeRouter_sum' hE _)]; exact hmain t⟩

/-- **A40 Theorem 2c (Subcritical `O(1/t)` Total Collapse)**: -/
theorem moe_coupled_subcritical_collapse {E : ℕ} (hE : 2 ≤ E) {η lam R Δ : ℝ}
    (hη0 : 0 < η) (hη_half : η ≤ 1 / 2) (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hΔ0 : 0 < Δ)
    (r s₀ : Fin E → ℝ) (e₀ : Fin E)
    (hr : ∀ i j, r i - r j ≤ R)
    (hΔ : ∀ e : Fin E, e ≠ e₀ → Δ ≤ r e₀ - r e)
    (hsub : lam * (E : ℝ) < Δ)
    (hηG : η * (lam * (E : ℝ) + R) ≤ 1 / 72) :
    let traj : ℕ → Fin E → ℝ := fun t => (moeRouterStep η lam r)^[t] s₀
    let q₀ : Fin E → ℝ := Pi.single (M := fun _ => ℝ) e₀ 1
    let a : ℕ → ℝ := fun t =>
      moeJointPotential lam r (moeRouter (traj t)) - moeJointPotential lam r q₀
    let G := lam * (E : ℝ) + R
    let c := η * (moeRouter s₀ e₀) ^ 2 * (Δ - lam * (E : ℝ)) ^ 2 / (2 * G ^ 2)
    0 < c ∧
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀) ∧
    (∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ))) ∧
    Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t))) atTop (nhds (E : ℝ)) := by
  intro traj q₀ a G c
  have hEpos : 0 < E := by omega
  have hEposR : (0 : ℝ) < E := Nat.cast_pos.mpr hEpos
  have hgap : 0 < Δ - lam * (E : ℝ) := by linarith
  have hG_pos : 0 < G := by
    have hother : ∃ e : Fin E, e ≠ e₀ := by
      have hne : (⟨0, by omega⟩ : Fin E) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h0 : (⟨0, by omega⟩ : Fin E) = e₀
      · exact ⟨⟨1, by omega⟩, by rw [← h0]; exact hne.symm⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hother with ⟨e₁, he₁⟩
    dsimp [G]; linarith [hΔ e₁ he₁, hr e₀ e₁, mul_nonneg hlam hEposR.le, hΔ0]
  have hp0_pos : 0 < moeRouter s₀ e₀ := moeRouter_pos' hEpos s₀ e₀
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hmono : ∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t) e₀ := by
    intro t; induction t with
    | zero => simp [traj]
    | succ t ih =>
        rw [show traj (t + 1) = moeRouterStep η lam r (traj t) by
          dsimp only [traj]; rw [Function.iterate_succ_apply']]
        set s := traj t
        set s' := moeRouterStep η lam r s
        set p := moeRouter s
        have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hEpos s
        have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hEpos s
        have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hEpos s
        have hZ := moeRouterStep_Z_le_one hEpos hη0 hη_half hlam hR r s hr (by linarith)
        set Z' := ∑ k : Fin E, p k * Real.exp (s' k - s k)
        have hZ_pos : 0 < Z' := by linarith [hZ.2.2]
        rw [hZ.2.1 e₀]
        have hδ_nn : 0 ≤ s' e₀ - s e₀ := by
          set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
          set gBar : ℝ := ∑ k : Fin E, p k * g k
          have hδ_eq : s' e₀ - s e₀ = -η * p e₀ * (g e₀ - gBar) :=
            moeRouterStep_delta_eq η lam r s e₀
          have hgb_ge : 0 ≤ gBar - g e₀ := by
            have h1 : gBar - g e₀ = ∑ k : Fin E, p k * (g k - g e₀) := by
              have hx : ∀ k, p k * (g k - g e₀) = p k * g k - p k * g e₀ := fun k => by ring
              simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
            rw [h1]
            refine Finset.sum_nonneg fun k _ => mul_nonneg (hp_pos k).le ?_
            by_cases hk : k = e₀
            · subst hk; simp
            · have hpd : -1 ≤ p k - p e₀ := by linarith [hp_pos k, hp_le1 e₀]
              have hmul : -(lam * (E : ℝ)) ≤ lam * (E : ℝ) * (p k - p e₀) := by
                have := mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam hEposR.le); linarith
              dsimp only [g]; linarith [hΔ k hk, hsub]
          rw [hδ_eq]
          have := mul_nonneg (mul_nonneg hη0.le (hp_pos e₀).le) hgb_ge
          linarith
        calc moeRouter s₀ e₀ ≤ p e₀ := ih
          _ ≤ p e₀ * Real.exp (s' e₀ - s e₀) :=
              le_mul_of_one_le_right (hp_pos e₀).le (Real.one_le_exp hδ_nn)
          _ ≤ p e₀ * Real.exp (s' e₀ - s e₀) / Z' := by
              rw [le_div_iff₀ hZ_pos]
              exact mul_le_of_le_one_right (mul_nonneg (hp_pos e₀).le (Real.exp_pos _).le) hZ.1
  have ha_nn : ∀ t, 0 ≤ a t := fun t => by
    have hlow := moeJointPotential_collapse_minimizer hlam r e₀ hΔ hsub
      (moeRouter (traj t)) (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)
    have h1 : 0 ≤ 1 - moeRouter (traj t) e₀ := by linarith [moeRouter_le_one' hEpos (traj t) e₀]
    nlinarith only [hlow, hgap, h1]
  have ha_hi : ∀ t, a t ≤ G * (1 - moeRouter (traj t) e₀) := by
    intro t
    set p := moeRouter (traj t)
    have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hEpos (traj t)
    have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hEpos (traj t)
    have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hEpos (traj t)
    have hsum_er : ∑ e ∈ Finset.univ.erase e₀, p e = 1 - p e₀ := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀); linarith [hp_sum]
    rw [show a t = moeJointPotential lam r p - moeJointPotential lam r q₀ from rfl,
      moeJointPotential_strong_convex_diff lam r p q₀]
    have hlin : ∑ e : Fin E, (p e - q₀ e) * (lam * (E : ℝ) * q₀ e - r e) ≤ R * (1 - p e₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have hqe0 : q₀ e₀ = 1 := Pi.single_eq_same e₀ 1
      rw [hqe0, show p e₀ - 1 = -(∑ e ∈ Finset.univ.erase e₀, p e) by linarith, mul_one,
        neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      have hrest : ∑ e ∈ Finset.univ.erase e₀, (p e - q₀ e) * (lam * (E : ℝ) * q₀ e - r e) =
          ∑ e ∈ Finset.univ.erase e₀, p e * (-r e) :=
        Finset.sum_congr rfl fun e he => by
          rw [show q₀ e = 0 from Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase he) 1]; ring
      rw [hrest, ← Finset.sum_add_distrib, ← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have : -(p e * (lam * (E : ℝ) - r e₀)) + p e * (-r e) =
          p e * ((r e₀ - r e) - lam * (E : ℝ)) := by ring
      rw [this, mul_comm R]
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hr e₀ e, hlam, hEposR]) (hp_pos e).le
    have hquad : ∑ e : Fin E, (p e - q₀ e) ^ 2 ≤ 2 * (1 - p e₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have hqe0 : q₀ e₀ = 1 := Pi.single_eq_same e₀ 1
      rw [hqe0]
      have h1 : (p e₀ - 1) ^ 2 ≤ 1 - p e₀ := by nlinarith only [hp_pos e₀, hp_le1 e₀]
      have h2 : ∑ e ∈ Finset.univ.erase e₀, (p e - q₀ e) ^ 2 ≤
          ∑ e ∈ Finset.univ.erase e₀, p e := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [show q₀ e = 0 from Pi.single_eq_of_ne (M := fun _ => ℝ) (Finset.ne_of_mem_erase he) 1, sub_zero]
        nlinarith only [hp_pos e, hp_le1 e]
      linarith [hsum_er]
    have hq_mul := mul_le_mul_of_nonneg_left hquad (show 0 ≤ lam * (E : ℝ) / 2 by positivity)
    dsimp [G]; linarith [hlin, hq_mul]
  have hqstep : ∀ t, a (t + 1) ≤ a t - c * (a t) ^ 2 := by
    intro t
    set s := traj t
    set p := moeRouter s
    have htraj_succ : traj (t + 1) = moeRouterStep η lam r s := by
      dsimp only [traj, s]; rw [Function.iterate_succ_apply']
    have hdesc := moeRouterStep_quad_descent hEpos hη0 hη_half hlam hR r s hr hηG
    set g : Fin E → ℝ := fun k => lam * (E : ℝ) * p k - r k
    set gBar : ℝ := ∑ k : Fin E, p k * g k
    set S : ℝ := ∑ k : Fin E, p k ^ 2 * (g k - gBar) ^ 2
    have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hEpos s
    have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hEpos s
    have hp_le1 : ∀ k, p k ≤ 1 := moeRouter_le_one' hEpos s
    have hgb_e0 : (Δ - lam * (E : ℝ)) * (1 - p e₀) ≤ gBar - g e₀ := by
      have h1 : gBar - g e₀ = ∑ k : Fin E, p k * (g k - g e₀) := by
        have hx : ∀ k, p k * (g k - g e₀) = p k * g k - p k * g e₀ := fun k => by ring
        simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]; rfl
      have hsum_er : ∑ k ∈ Finset.univ.erase e₀, p k = 1 - p e₀ := by
        have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀); linarith [hp_sum]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), sub_self, mul_zero, zero_add,
        ← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_comm (Δ - lam * (E : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (hp_pos k).le
      have hpd : -1 ≤ p k - p e₀ := by linarith [hp_pos k, hp_le1 e₀]
      have hmul : -(lam * (E : ℝ)) ≤ lam * (E : ℝ) * (p k - p e₀) := by
        have := mul_le_mul_of_nonneg_left hpd (mul_nonneg hlam hEposR.le); linarith
      dsimp only [g]; linarith [hΔ k (Finset.ne_of_mem_erase hk)]
    have hS_ge : (moeRouter s₀ e₀) ^ 2 * (Δ - lam * (E : ℝ)) ^ 2 * (1 - p e₀) ^ 2 ≤ S := by
      have hsingle : p e₀ ^ 2 * (g e₀ - gBar) ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun k => p k ^ 2 * (g k - gBar) ^ 2)
          (fun k _ => by positivity) (Finset.mem_univ e₀)
      have hpe : (moeRouter s₀ e₀) ^ 2 ≤ p e₀ ^ 2 := by nlinarith only [hmono t, hp0_pos]
      have hge : ((Δ - lam * (E : ℝ)) * (1 - p e₀)) ^ 2 ≤ (g e₀ - gBar) ^ 2 := by
        have h1 : 0 ≤ (Δ - lam * (E : ℝ)) * (1 - p e₀) := by nlinarith only [hgap, hp_le1 e₀]
        nlinarith only [hgb_e0, h1]
      calc (moeRouter s₀ e₀) ^ 2 * (Δ - lam * (E : ℝ)) ^ 2 * (1 - p e₀) ^ 2
          = (moeRouter s₀ e₀) ^ 2 * ((Δ - lam * (E : ℝ)) * (1 - p e₀)) ^ 2 := by ring
        _ ≤ p e₀ ^ 2 * (g e₀ - gBar) ^ 2 := mul_le_mul hpe hge (sq_nonneg _) (sq_nonneg _)
        _ ≤ S := hsingle
    have hS_a : (moeRouter s₀ e₀) ^ 2 * (Δ - lam * (E : ℝ)) ^ 2 * (a t / G) ^ 2 ≤ S := by
      have hε : a t / G ≤ 1 - p e₀ := (div_le_iff₀ hG_pos).mpr (by linarith [ha_hi t])
      have hε2 : (a t / G) ^ 2 ≤ (1 - p e₀) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (ha_nn t) hG_pos.le) hε 2
      exact (mul_le_mul_of_nonneg_left hε2 (by positivity)).trans hS_ge
    have hdiff : a (t + 1) - a t ≤ -(η / 2) * S := by
      dsimp only [a]; rw [htraj_succ]; linarith [hdesc]
    have heq : c * a t ^ 2 =
        (η / 2) * ((moeRouter s₀ e₀) ^ 2 * (Δ - lam * (E : ℝ)) ^ 2 * (a t / G) ^ 2) := by
      dsimp only [c]; field_simp [hG_pos.ne']
    linarith [hdiff, mul_le_mul_of_nonneg_left hS_a (show 0 ≤ η / 2 by positivity), heq]
  have hrate : ∀ t, a t ≤ a 0 / (1 + c * a 0 * (t : ℝ)) :=
    quad_decay_inv_bound hc_pos ha_nn hqstep
  have ha_tendsto : Tendsto a atTop (nhds 0) := by
    by_cases h0 : a 0 = 0
    · have hz : ∀ t, a t = 0 := fun t => by
        have := hrate t; rw [h0, zero_div] at this; linarith [ha_nn t]
      exact (show a = fun _ => 0 from funext hz) ▸ tendsto_const_nhds
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nn 0) (Ne.symm h0)
      refine squeeze_zero ha_nn hrate ?_
      have h1 : Tendsto (fun t : ℕ => 1 + c * a 0 * (t : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ 1
          (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop h1
  have hp_tendsto : Tendsto (fun t => moeRouter (traj t) e₀) atTop (nhds 1) := by
    have hgap_lim : Tendsto (fun t => 1 - moeRouter (traj t) e₀) atTop (nhds 0) := by
      refine squeeze_zero (fun t => by linarith [moeRouter_le_one' hEpos (traj t) e₀])
        (fun t => ?_) (by simpa using ha_tendsto.div_const (Δ - lam * (E : ℝ)))
      have hlow := moeJointPotential_collapse_minimizer hlam r e₀ hΔ hsub
        (moeRouter (traj t)) (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)
      exact (le_div_iff₀ hgap).mpr (by dsimp [a]; linarith)
    simpa using hgap_lim.const_sub 1
  have haux_tendsto : Tendsto (fun t => moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t)))
      atTop (nhds (E : ℝ)) := by
    have hlo : ∀ t, (E : ℝ) * (moeRouter (traj t) e₀) ^ 2 ≤
        moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t)) := fun t => by
      have := (moe_aux_loss_variance_and_bounds hEpos (moeRouter (traj t))
        (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)).2.2.2 e₀
        (1 - moeRouter (traj t) e₀) (by linarith [moeRouter_le_one' hEpos (traj t) e₀])
        (by linarith [moeRouter_pos' hEpos (traj t) e₀]) (by linarith)
      simpa using this
    have hhi : ∀ t, moeAuxLoss (moeRouter (traj t)) (moeRouter (traj t)) ≤ (E : ℝ) := fun t =>
      moeAuxLoss_le_card _ (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)
    have hlo_lim : Tendsto (fun t => (E : ℝ) * (moeRouter (traj t) e₀) ^ 2) atTop (nhds (E : ℝ)) := by
      simpa using (hp_tendsto.pow 2).const_mul (E : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlo hhi
  exact ⟨hc_pos, hmono, hrate, hp_tendsto, haux_tendsto⟩

/-! ### 3. Jointly Trained `(s_t, w_t)` MoE Experts + Router + Weight Decay + Aux Loss -/

/-- Joint coupled MoE objective with trainable expert vectors `w_e ∈ ℝ^d`, softmax router logits `s`,
expert weight decay `lamW`, and Switch Transformer stop-gradient aux loss `lam * moeAuxLoss (sg p) p`. -/
noncomputable def moeJointLoss {E d : ℕ} (lamW lam : ℝ)
    (y : Fin E → Fin d → ℝ) (pSg : Fin E → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ e : Fin E, moeRouter s e * ∑ i : Fin d, (w e i - y e i) ^ 2) +
    (lamW / 2) * (∑ e : Fin E, ∑ i : Fin d, (w e i) ^ 2) +
    lam * moeAuxLoss pSg (moeRouter s)

/-- One simultaneous gradient-descent step on `(s, w)` with router LR `ηs` and expert LR `ηw`. -/
noncomputable def moeJointStep {E d : ℕ} (ηs ηw lamW lam : ℝ) (y : Fin E → Fin d → ℝ)
    (st : (Fin E → ℝ) × (Fin E → Fin d → ℝ)) : (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
  let s := st.1
  let w := st.2
  let p := moeRouter s
  let r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, (w e i - y e i) ^ 2
  let s' := moeRouterStep ηs lam r s
  let w' : Fin E → Fin d → ℝ := fun e i => w e i - ηw * (p e * (w e i - y e i) + lamW * w e i)
  (s', w')

/-- **A40 Theorem 3a (Exact Joint `HasDerivAt` Gradients in Both `w` and `s`)**. -/
theorem hasDerivAt_moeJointLoss_w_and_s {E d : ℕ} (hE : 0 < E) (lamW lam : ℝ)
    (y : Fin E → Fin d → ℝ) (s : Fin E → ℝ) (w : Fin E → Fin d → ℝ)
    (e : Fin E) (i : Fin d) :
    let p := moeRouter s
    let r : Fin E → ℝ := fun k => -(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2
    let rBar := ∑ k : Fin E, p k * r k
    let pBar := ∑ k : Fin E, p k * p k
    HasDerivAt
      (fun t : ℝ => moeJointLoss lamW lam y p s
        (Function.update w e (Function.update (w e) i (w e i + t))))
      (p e * (w e i - y e i) + lamW * w e i) 0 ∧
    HasDerivAt
      (fun t : ℝ => moeJointLoss lamW lam y p (Function.update s e (s e + t)) w)
      (-(p e * (r e - rBar)) + lam * (E : ℝ) * p e * (p e - pBar)) 0 := by
  intro p r rBar pBar
  constructor
  · have hcoord : ∀ (c y₀ w₀ : ℝ),
        HasDerivAt (fun t : ℝ => c * ((w₀ + t - y₀) ^ 2)) (2 * c * (w₀ - y₀)) 0 := by
      intro c y₀ w₀
      have h1 : HasDerivAt (fun t : ℝ => w₀ + t - y₀) 1 0 :=
        (((hasDerivAt_const (0 : ℝ) w₀).add (hasDerivAt_id (0 : ℝ))).sub
          (hasDerivAt_const (0 : ℝ) y₀)).congr_deriv (by ring)
      exact ((h1.pow 2).const_mul c).congr_deriv (by simp; ring)
    have htask_eq : ∀ t : ℝ,
        ∑ k : Fin E, p k * ∑ j : Fin d,
          (Function.update w e (Function.update (w e) i (w e i + t)) k j - y k j) ^ 2 =
        p e * (w e i + t - y e i) ^ 2 +
          p e * (∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2 := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, mul_add, add_assoc]
      have h1 : ∑ j ∈ Finset.univ.erase i,
          (Function.update (w e) i (w e i + t) j - y e j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h2 : ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d,
          (Function.update w e (Function.update (w e) i (w e i + t)) k j - y k j) ^ 2 =
          ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [h1, h2]; ring
    have hwd_eq : ∀ t : ℝ,
        ∑ k : Fin E, ∑ j : Fin d,
          (Function.update w e (Function.update (w e) i (w e i + t)) k j) ^ 2 =
        (w e i + t) ^ 2 +
          (∑ j ∈ Finset.univ.erase i, (w e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2 := by
      intro t
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, add_assoc]
      have h1 : ∑ j ∈ Finset.univ.erase i,
          (Function.update (w e) i (w e i + t) j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (w e j) ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have h2 : ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d,
          (Function.update w e (Function.update (w e) i (w e i + t)) k j) ^ 2 =
          ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [h1, h2]; ring
    have ht1 : HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) * (p e * (w e i + t - y e i) ^ 2 +
          p e * (∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2))
        (p e * (w e i - y e i)) 0 := by
      have h := ((hcoord (p e) (y e i) (w e i)).add
          (hasDerivAt_const (0 : ℝ) (p e * ∑ j ∈ Finset.univ.erase i, (w e j - y e j) ^ 2))).add
        (hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase e, p k * ∑ j : Fin d, (w k j - y k j) ^ 2))
      exact (h.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have ht2 : HasDerivAt
        (fun t : ℝ => (lamW / 2) * ((w e i + t) ^ 2 +
          (∑ j ∈ Finset.univ.erase i, (w e j) ^ 2) +
          ∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2))
        (lamW * w e i) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => (w e i + t) ^ 2) (2 * w e i) 0 := by
        simpa using (hcoord 1 0 (w e i)).congr_deriv (by ring)
      have h := (hsq.add (hasDerivAt_const (0 : ℝ) (∑ j ∈ Finset.univ.erase i, (w e j) ^ 2))).add
        (hasDerivAt_const (0 : ℝ) (∑ k ∈ Finset.univ.erase e, ∑ j : Fin d, (w k j) ^ 2))
      exact (h.const_mul (lamW / 2)).congr_deriv (by ring)
    have htot := (ht1.add ht2).add (hasDerivAt_const (0 : ℝ) (lam * moeAuxLoss p p))
    refine (htot.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only [moeJointLoss]
    rw [show moeRouter s = p from rfl, htask_eq t, hwd_eq t]
  · have h := hasDerivAt_moeTaskLoss_plus_aux hE lam r s e
    have hconst := hasDerivAt_const (0 : ℝ) ((lamW / 2) * ∑ k : Fin E, ∑ j : Fin d, (w k j) ^ 2)
    refine ((h.add hconst).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    dsimp only [moeJointLoss, moeTaskLoss, r]
    have hsum : (1 / 2 : ℝ) * ∑ k : Fin E, moeRouter (Function.update s e (s e + t)) k *
          ∑ j : Fin d, (w k j - y k j) ^ 2 =
        -(∑ k : Fin E, (-(1 / 2 : ℝ) * ∑ j : Fin d, (w k j - y k j) ^ 2) *
          moeRouter (Function.update s e (s e + t)) k) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring

/-- **A40 Theorem 3b (No-Aux Joint Symmetry Breaking, Total Collapse & Starved-Expert Extinction)**: -/
theorem moe_joint_no_aux_collapse_and_extinction {E d : ℕ} (hE : 2 ≤ E)
    {ηs ηw lamW M : ℝ}
    (hηs0 : 0 < ηs) (hηs_half : ηs ≤ 1 / 2)
    (hηw0 : 0 < ηw) (hlamW0 : 0 < lamW) (hlamW_le : lamW ≤ 1 / 6)
    (hηw_le : ηw * (1 + lamW) ≤ 1)
    (hM0 : 0 < M) (hηsM : ηs * (M / 2) ≤ 1 / 2)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, (y e i) ^ 2 = M)
    (s₀ : Fin E → ℝ) (e₀ : Fin E) (hp₀ : 1 - lamW / 2 ≤ moeRouter s₀ e₀) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lamW 0 y)^[t] (s₀, fun _ _ => 0)
    (∀ t, moeRouter s₀ e₀ ≤ moeRouter (traj t).1 e₀) ∧
    (∃ T₀ : ℕ, ∀ k : ℕ,
      1 - moeRouter (traj (T₀ + k)).1 e₀ ≤
        (((1 - moeRouter (traj T₀).1 e₀) / moeRouter (traj T₀).1 e₀)⁻¹ +
          (ηs * M / 24) * (k : ℝ))⁻¹) ∧
    Tendsto (fun t => moeRouter (traj t).1 e₀) atTop (nhds 1) ∧
    Tendsto (fun t => moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1)) atTop (nhds (E : ℝ)) ∧
    Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2) atTop (nhds 0) ∧
    (∀ e : Fin E, e ≠ e₀ →
      Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0)) := by
  intro traj
  have hEpos : 0 < E := by omega
  let α : ℕ → Fin E → ℝ :=
    Nat.rec (fun _ => 0) (fun t a e =>
      (1 - ηw * (moeRouter (traj t).1 e + lamW)) * a e + ηw * moeRouter (traj t).1 e)
  have hα_eq : ∀ t e i, (traj t).2 e i = α t e * y e i := by
    intro t; induction t with
    | zero => intro e i; simp [traj, α]
    | succ t ih =>
        intro e i
        have hstep : (traj (t + 1)).2 e i =
            (traj t).2 e i - ηw * (moeRouter (traj t).1 e * ((traj t).2 e i - y e i) +
              lamW * (traj t).2 e i) := by
          dsimp only [traj]; rw [Function.iterate_succ_apply']; rfl
        rw [hstep, ih e i]
        change _ = ((1 - ηw * (moeRouter (traj t).1 e + lamW)) * α t e +
          ηw * moeRouter (traj t).1 e) * y e i
        ring
  have hα_bounds : ∀ t e, 0 ≤ α t e ∧ α t e ≤ 1 := by
    intro t; induction t with
    | zero => intro e; simp [α]
    | succ t ih =>
        intro e
        set pe := moeRouter (traj t).1 e
        have hpe0 : 0 ≤ pe := (moeRouter_pos' hEpos _ e).le
        have hpe1 : pe ≤ 1 := moeRouter_le_one' hEpos _ e
        have hc_nn : 0 ≤ 1 - ηw * (pe + lamW) := by nlinarith only [hηw0, hηw_le, hpe1]
        change 0 ≤ (1 - ηw * (pe + lamW)) * α t e + ηw * pe ∧
          (1 - ηw * (pe + lamW)) * α t e + ηw * pe ≤ 1
        exact ⟨add_nonneg (mul_nonneg hc_nn (ih e).1) (mul_nonneg hηw0.le hpe0),
          by nlinarith only [(ih e).2, hηw0, hlamW0, hpe0, hc_nn]⟩
  have hr_eq : ∀ t e,
      -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 =
        -(1 / 2 : ℝ) * (1 - α t e) ^ 2 * M := by
    intro t e
    have h1 : ∀ i, ((traj t).2 e i - y e i) ^ 2 = (1 - α t e) ^ 2 * (y e i) ^ 2 := by
      intro i; rw [hα_eq t e i]; ring
    simp_rw [h1, ← Finset.mul_sum, hy e]; ring
  have hr_range : ∀ t i j,
      (-(1 / 2 : ℝ) * (1 - α t i) ^ 2 * M) - (-(1 / 2 : ℝ) * (1 - α t j) ^ 2 * M) ≤ M / 2 := by
    intro t i j
    have hj := hα_bounds t j
    have hsq : (1 - α t j) ^ 2 ≤ 1 := by nlinarith only [hj.1, hj.2]
    nlinarith only [sq_nonneg (1 - α t i), hsq, hM0]
  have hinv : ∀ t,
      moeRouter s₀ e₀ ≤ moeRouter (traj t).1 e₀ ∧
      (∀ e : Fin E, e ≠ e₀ → α t e ≤ α t e₀) := by
    intro t; induction t with
    | zero => exact ⟨le_rfl, fun _ _ => le_rfl⟩
    | succ t ih =>
        set s := (traj t).1
        set p := moeRouter s
        set r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * (1 - α t e) ^ 2 * M
        have hs' : (traj (t + 1)).1 = moeRouterStep ηs 0 r s := by
          dsimp only [traj]; rw [Function.iterate_succ_apply']
          dsimp only [moeJointStep, s, r]; congr 1; ext e; exact hr_eq t e
        have hp_pos : ∀ k, 0 < p k := moeRouter_pos' hEpos s
        have hp_sum : ∑ k : Fin E, p k = 1 := moeRouter_sum' hEpos s
        have hp_e0_ge : 1 - lamW / 2 ≤ p e₀ := hp₀.trans ih.1
        have hp_other_le : ∀ e ≠ e₀, p e ≤ lamW / 2 := fun e he => by
          have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀)
          have hmem : p e ≤ ∑ k ∈ Finset.univ.erase e₀, p k :=
            Finset.single_le_sum (fun k _ => (hp_pos k).le)
              (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
          linarith [hp_sum, hp_e0_ge]
        have hp_mono : moeRouter s₀ e₀ ≤ moeRouter (traj (t + 1)).1 e₀ := by
          rw [hs']
          have hZ := moeRouterStep_Z_le_one hEpos hηs0 hηs_half le_rfl (by positivity : 0 ≤ M / 2)
            r s (hr_range t) (by simpa using hηsM)
          set Z' := ∑ k : Fin E, p k * Real.exp (moeRouterStep ηs 0 r s k - s k)
          have hZ_pos : 0 < Z' := by linarith [hZ.2.2]
          rw [hZ.2.1 e₀]
          have hr_max : ∀ k, r k ≤ r e₀ := by
            intro k; by_cases hk : k = e₀
            · subst hk; exact le_rfl
            · have hk_le := ih.2 k hk
              have hbe := hα_bounds t e₀; have hbk := hα_bounds t k
              have hsq : (1 - α t e₀) ^ 2 ≤ (1 - α t k) ^ 2 :=
                pow_le_pow_left₀ (by linarith [hbe.2]) (by linarith [hk_le]) 2
              dsimp only [r]; nlinarith only [hM0, hsq]
          have hδ_nn : 0 ≤ moeRouterStep ηs 0 r s e₀ - s e₀ := by
            rw [moeRouterStep_delta_eq ηs 0 r s e₀]
            have hrb : ∑ k : Fin E, p k * r k ≤ r e₀ := by
              calc ∑ k : Fin E, p k * r k ≤ ∑ k : Fin E, p k * r e₀ :=
                    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr_max k) (hp_pos k).le
                _ = r e₀ := by rw [← Finset.sum_mul, hp_sum, one_mul]
            have hge : 0 ≤ (∑ k : Fin E, p k * (0 * (E : ℝ) * p k - r k)) -
                (0 * (E : ℝ) * p e₀ - r e₀) := by
              simp only [zero_mul, zero_sub, mul_neg, Finset.sum_neg_distrib]; linarith [hrb]
            have := mul_nonneg (mul_nonneg hηs0.le (hp_pos e₀).le) hge
            linarith
          calc moeRouter s₀ e₀ ≤ p e₀ := ih.1
            _ ≤ p e₀ * Real.exp (moeRouterStep ηs 0 r s e₀ - s e₀) :=
                le_mul_of_one_le_right (hp_pos e₀).le (Real.one_le_exp hδ_nn)
            _ ≤ p e₀ * Real.exp (moeRouterStep ηs 0 r s e₀ - s e₀) / Z' := by
                rw [le_div_iff₀ hZ_pos]
                exact mul_le_of_le_one_right (mul_nonneg (hp_pos e₀).le (Real.exp_pos _).le) hZ.1
        have hα_ord : ∀ e ≠ e₀, α (t + 1) e ≤ α (t + 1) e₀ := by
          intro e he
          have hpe_le : p e ≤ p e₀ := by linarith [hp_other_le e he, hp_e0_ge, hlamW_le]
          have hc_nn : 0 ≤ 1 - ηw * (p e₀ + lamW) := by
            nlinarith only [hηw0, hηw_le, moeRouter_le_one' hEpos s e₀]
          change (1 - ηw * (p e + lamW)) * α t e + ηw * p e ≤
            (1 - ηw * (p e₀ + lamW)) * α t e₀ + ηw * p e₀
          have hdiff : ((1 - ηw * (p e₀ + lamW)) * α t e₀ + ηw * p e₀) -
              ((1 - ηw * (p e + lamW)) * α t e + ηw * p e) =
              (1 - ηw * (p e₀ + lamW)) * (α t e₀ - α t e) +
                ηw * (p e₀ - p e) * (1 - α t e) := by ring
          have ht1 : 0 ≤ (1 - ηw * (p e₀ + lamW)) * (α t e₀ - α t e) :=
            mul_nonneg hc_nn (by linarith [ih.2 e he])
          have ht2 : 0 ≤ ηw * (p e₀ - p e) * (1 - α t e) :=
            mul_nonneg (mul_nonneg hηw0.le (by linarith)) (by linarith [(hα_bounds t e).2])
          linarith
        exact ⟨hp_mono, hα_ord⟩
  have hpe0_ge : ∀ t, 1 - lamW / 2 ≤ moeRouter (traj t).1 e₀ := fun t => hp₀.trans (hinv t).1
  have hpe_le : ∀ t e, e ≠ e₀ → moeRouter (traj t).1 e ≤ lamW / 2 := fun t e he => by
    have hsum := moeRouter_sum' hEpos (traj t).1
    have := Finset.add_sum_erase Finset.univ (moeRouter (traj t).1) (Finset.mem_univ e₀)
    have hmem : moeRouter (traj t).1 e ≤ ∑ k ∈ Finset.univ.erase e₀, moeRouter (traj t).1 k :=
      Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos _ k).le)
        (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
    linarith [hpe0_ge t]
  have hα_starved : ∀ t e, e ≠ e₀ → α t e ≤ 1 / 3 := by
    intro t; induction t with
    | zero => intro e _; simp [α]
    | succ t ih =>
        intro e he
        set pe := moeRouter (traj t).1 e
        have hpe1 : pe ≤ lamW / 2 := hpe_le t e he
        have hc_nn : 0 ≤ 1 - ηw * (pe + lamW) := by
          nlinarith only [hηw0, hηw_le, moeRouter_le_one' hEpos (traj t).1 e]
        change (1 - ηw * (pe + lamW)) * α t e + ηw * pe ≤ 1 / 3
        have h1 := mul_le_mul_of_nonneg_left (ih e he) hc_nn
        have h2 : ηw * (2 * pe - lamW) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hηw0.le (by linarith)
        linarith
  set q₀ : ℝ := 1 - ηw * (11 / 12 : ℝ)
  have hq₀_nn : 0 ≤ q₀ := by dsimp [q₀]; nlinarith only [hηw0, hηw_le, hlamW0]
  have hq₀_lt1 : q₀ < 1 := by dsimp [q₀]; linarith
  have hα_win : ∀ t, max 0 (3 / 4 - α t e₀) ≤ (3 / 4 : ℝ) * q₀ ^ t := by
    intro t; induction t with
    | zero => simp [α]; norm_num
    | succ t ih =>
        set p0 := moeRouter (traj t).1 e₀
        have hp0_11 : (11 / 12 : ℝ) ≤ p0 := by linarith [hpe0_ge t, hlamW_le]
        have hp0_1 : p0 ≤ 1 := moeRouter_le_one' hEpos (traj t).1 e₀
        have hc_nn : 0 ≤ 1 - ηw * (p0 + lamW) := by nlinarith only [hηw0, hηw_le, hp0_1]
        have hc_le : 1 - ηw * (p0 + lamW) ≤ q₀ := by dsimp [q₀]; nlinarith only [hηw0, hlamW0, hp0_11]
        have hdrift : 0 ≤ ηw * (p0 - (3 / 4 : ℝ) * (p0 + lamW)) :=
          mul_nonneg hηw0.le (by linarith [hp0_11, hlamW_le])
        change max 0 (3 / 4 - ((1 - ηw * (p0 + lamW)) * α t e₀ + ηw * p0)) ≤ (3 / 4 : ℝ) * q₀ ^ (t + 1)
        refine max_le (by positivity) ?_
        have h1 : 3 / 4 - ((1 - ηw * (p0 + lamW)) * α t e₀ + ηw * p0) =
            (1 - ηw * (p0 + lamW)) * (3 / 4 - α t e₀) -
              ηw * (p0 - (3 / 4 : ℝ) * (p0 + lamW)) := by ring
        have h2 : (1 - ηw * (p0 + lamW)) * (3 / 4 - α t e₀) ≤ q₀ * max 0 (3 / 4 - α t e₀) := by
          by_cases hneg : 3 / 4 - α t e₀ ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos hc_nn hneg).trans (by positivity)
          · push_neg at hneg; rw [max_eq_right hneg.le]
            exact mul_le_mul_of_nonneg_right hc_le hneg.le
        have h3 : q₀ * max 0 (3 / 4 - α t e₀) ≤ q₀ * ((3 / 4 : ℝ) * q₀ ^ t) :=
          mul_le_mul_of_nonneg_left ih hq₀_nn
        have h4 : q₀ * ((3 / 4 : ℝ) * q₀ ^ t) = (3 / 4 : ℝ) * q₀ ^ (t + 1) := by ring
        linarith
  rcases exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 9 by norm_num) hq₀_lt1 with ⟨T₀, hT₀⟩
  have hα_win_ge : ∀ t ≥ T₀, (2 / 3 : ℝ) ≤ α t e₀ := by
    intro t ht
    have hpow : q₀ ^ t ≤ q₀ ^ T₀ := pow_le_pow_of_le_one hq₀_nn hq₀_lt1.le ht
    have : 3 / 4 - α t e₀ ≤ 1 / 12 :=
      (le_max_right 0 _).trans ((hα_win t).trans (by linarith))
    linarith
  set x : ℕ → ℝ := fun k => (1 - moeRouter (traj (T₀ + k)).1 e₀) / moeRouter (traj (T₀ + k)).1 e₀
  have h1m_pos : ∀ t, 0 < 1 - moeRouter (traj t).1 e₀ := fun t => by
    have hother : ∃ e : Fin E, e ≠ e₀ := by
      have hne : (⟨0, by omega⟩ : Fin E) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      by_cases h0 : (⟨0, by omega⟩ : Fin E) = e₀
      · exact ⟨⟨1, by omega⟩, by rw [← h0]; exact hne.symm⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hother with ⟨e₁, he₁⟩
    have hsum := moeRouter_sum' hEpos (traj t).1
    have := Finset.add_sum_erase Finset.univ (moeRouter (traj t).1) (Finset.mem_univ e₀)
    have hmem : moeRouter (traj t).1 e₁ ≤ ∑ k ∈ Finset.univ.erase e₀, moeRouter (traj t).1 k :=
      Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos _ k).le)
        (Finset.mem_erase.mpr ⟨he₁, Finset.mem_univ e₁⟩)
    linarith [moeRouter_pos' hEpos (traj t).1 e₁]
  have hx_pos : ∀ k, 0 < x k := fun k => div_pos (h1m_pos (T₀ + k)) (moeRouter_pos' hEpos _ e₀)
  have hx_step : ∀ k, x (k + 1) ≤ x k * Real.exp (-(ηs * M / 24) * x k) := by
    intro k
    set t := T₀ + k
    set s := (traj t).1
    set p := moeRouter s
    set r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * (1 - α t e) ^ 2 * M
    set s' := moeRouterStep ηs 0 r s
    have hs' : (traj (T₀ + (k + 1))).1 = s' := by
      rw [show T₀ + (k + 1) = t + 1 by omega]
      dsimp only [traj]; rw [Function.iterate_succ_apply']
      dsimp only [moeJointStep, s, r]; congr 1; ext e; exact hr_eq t e
    have hp_pos : ∀ e, 0 < p e := moeRouter_pos' hEpos s
    have hp_sum : ∑ e : Fin E, p e = 1 := moeRouter_sum' hEpos s
    have hsum_er : ∑ e ∈ Finset.univ.erase e₀, p e = 1 - p e₀ := by
      have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ e₀); linarith [hp_sum]
    have hgap_r : ∀ e ≠ e₀, M / 6 ≤ r e₀ - r e := by
      intro e he
      have hw : (2 / 3 : ℝ) ≤ α t e₀ := hα_win_ge t (Nat.le_add_right T₀ k)
      have hw1 : α t e₀ ≤ 1 := (hα_bounds t e₀).2
      have hs1 : α t e ≤ 1 / 3 := hα_starved t e he
      have hsq1 : (1 - α t e₀) ^ 2 ≤ 1 / 9 := by nlinarith only [hw, hw1]
      have hsq2 : (4 / 9 : ℝ) ≤ (1 - α t e) ^ 2 := by nlinarith only [hs1]
      dsimp only [r]; nlinarith only [hM0, hsq1, hsq2]
    have hrb_gap : (M / 6) * (1 - p e₀) ≤ r e₀ - ∑ j : Fin E, p j * r j := by
      have h1 : r e₀ - ∑ j : Fin E, p j * r j = ∑ j : Fin E, p j * (r e₀ - r j) := by
        have hx : ∀ j, p j * (r e₀ - r j) = p j * r e₀ - p j * r j := fun j => by ring
        simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), sub_self, mul_zero, zero_add,
        ← hsum_er, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mul_comm (M / 6)]
      exact mul_le_mul_of_nonneg_left (hgap_r j (Finset.ne_of_mem_erase hj)) (hp_pos j).le
    have hδ_gap : ∀ e ≠ e₀, (ηs * M / 24) * x k ≤ (s' e₀ - s e₀) - (s' e - s e) := by
      intro e he
      have hrb_hi : r e₀ - ∑ j : Fin E, p j * r j ≤ (M / 2) * (1 - p e₀) := by
        have h1 : r e₀ - ∑ j : Fin E, p j * r j = ∑ j : Fin E, p j * (r e₀ - r j) := by
          have hx : ∀ j, p j * (r e₀ - r j) = p j * r e₀ - p j * r j := fun j => by ring
          simp_rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), sub_self, mul_zero, zero_add,
          ← hsum_er, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_comm (M / 2)]
        exact mul_le_mul_of_nonneg_left (hr_range t e₀ j) (hp_pos j).le
      have hpe0_half : (1 / 2 : ℝ) ≤ p e₀ := by linarith [hpe0_ge t, hlamW_le]
      have h1m : 1 - p e₀ ≤ 1 / 12 := by linarith [hpe0_ge t, hlamW_le]
      have hterm_e : 0 ≤ (∑ j : Fin E, p j * r j) - r e := by
        nlinarith only [hgap_r e he, hrb_hi, hM0, h1m]
      have hδ_eq : (s' e₀ - s e₀) - (s' e - s e) =
          ηs * (p e₀ * (r e₀ - ∑ j : Fin E, p j * r j) +
            p e * ((∑ j : Fin E, p j * r j) - r e)) := by
        rw [moeRouterStep_delta_eq ηs 0 r s e₀, moeRouterStep_delta_eq ηs 0 r s e]
        simp only [zero_mul, zero_sub, mul_neg, Finset.sum_neg_distrib]; ring
      have hx_le : x k ≤ 2 * (1 - p e₀) := by
        dsimp only [x]; rw [div_le_iff₀ (hp_pos e₀)]
        have := mul_le_mul_of_nonneg_right hpe0_half (h1m_pos t).le; linarith
      rw [hδ_eq]
      have ht1 : (M / 12) * (1 - p e₀) ≤ p e₀ * (r e₀ - ∑ j : Fin E, p j * r j) :=
        calc (M / 12) * (1 - p e₀) = (1 / 2) * ((M / 6) * (1 - p e₀)) := by ring
          _ ≤ p e₀ * (r e₀ - ∑ j : Fin E, p j * r j) :=
              mul_le_mul hpe0_half hrb_gap (mul_nonneg (by positivity) (h1m_pos t).le) (hp_pos e₀).le
      have ht2 : 0 ≤ p e * ((∑ j : Fin E, p j * r j) - r e) :=
        mul_nonneg (hp_pos e).le hterm_e
      have hmain : (ηs * M / 12) * (1 - p e₀) ≤
          ηs * (p e₀ * (r e₀ - ∑ j : Fin E, p j * r j) +
            p e * ((∑ j : Fin E, p j * r j) - r e)) := by
        have hsum_ge : (M / 12) * (1 - p e₀) ≤
            p e₀ * (r e₀ - ∑ j : Fin E, p j * r j) +
              p e * ((∑ j : Fin E, p j * r j) - r e) := by linarith [ht1, ht2]
        linarith [mul_le_mul_of_nonneg_left hsum_ge hηs0.le]
      have hx_mul := mul_le_mul_of_nonneg_left hx_le (show 0 ≤ ηs * M / 24 by positivity)
      linarith
    have hZ := moeRouterStep_Z_le_one hEpos hηs0 hηs_half le_rfl (by positivity : 0 ≤ M / 2)
      r s (hr_range t) (by simpa using hηsM)
    have hratio : ∀ e, moeRouter s' e / moeRouter s' e₀ =
        (p e / p e₀) * Real.exp (-((s' e₀ - s e₀) - (s' e - s e))) := by
      intro e
      set Z' := ∑ j : Fin E, p j * Real.exp (s' j - s j)
      have hZ_pos : 0 < Z' := by linarith [hZ.2.2]
      rw [hZ.2.1 e, hZ.2.1 e₀, div_div_div_cancel_right₀ hZ_pos.ne']
      have : (p e * Real.exp (s' e - s e)) / (p e₀ * Real.exp (s' e₀ - s e₀)) =
          (p e / p e₀) * (Real.exp (s' e - s e) / Real.exp (s' e₀ - s e₀)) := by ring
      rw [this, ← Real.exp_sub]; ring_nf
    have hx_eq : ∀ q : Fin E → ℝ, (∑ e : Fin E, q e = 1) →
        (1 - q e₀) / q e₀ = ∑ e ∈ Finset.univ.erase e₀, q e / q e₀ := by
      intro q hq
      rw [← Finset.sum_div]; congr 1
      have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ e₀); linarith
    have hx_def : ∑ e ∈ Finset.univ.erase e₀, p e / p e₀ = x k :=
      (hx_eq p hp_sum).symm
    dsimp only [x]; rw [hs', hx_eq (moeRouter s') (moeRouter_sum' hEpos _),
      hx_eq p hp_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    rw [hratio e, show -(ηs * M / 24) * ∑ e ∈ Finset.univ.erase e₀, p e / p e₀ =
        -((ηs * M / 24) * x k) by rw [hx_def]; ring]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hδ_gap e (Finset.ne_of_mem_erase he))))
      (div_nonneg (hp_pos e).le (hp_pos e₀).le)
  have hcollapse_rate : ∀ k : ℕ,
      1 - moeRouter (traj (T₀ + k)).1 e₀ ≤ ((x 0)⁻¹ + (ηs * M / 24) * (k : ℝ))⁻¹ := by
    intro k
    have hinv_k := inv_seq_linear_growth (by positivity : 0 < ηs * M / 24) hx_pos hx_step k
    have hden_pos : 0 < (x 0)⁻¹ + (ηs * M / 24) * (k : ℝ) :=
      add_pos_of_pos_of_nonneg (inv_pos.mpr (hx_pos 0)) (mul_nonneg (by positivity) (Nat.cast_nonneg k))
    have hxk : x k ≤ ((x 0)⁻¹ + (ηs * M / 24) * (k : ℝ))⁻¹ :=
      (le_inv_comm₀ hden_pos (hx_pos k)).mp hinv_k
    have h1m_le : 1 - moeRouter (traj (T₀ + k)).1 e₀ ≤ x k := by
      dsimp only [x]; rw [le_div_iff₀ (moeRouter_pos' hEpos _ e₀)]
      exact mul_le_of_le_one_right (h1m_pos (T₀ + k)).le (moeRouter_le_one' hEpos _ e₀)
    exact h1m_le.trans hxk
  have hp_lim : Tendsto (fun t => moeRouter (traj t).1 e₀) atTop (nhds 1) := by
    have hgap_lim : Tendsto (fun t => 1 - moeRouter (traj t).1 e₀) atTop (nhds 0) := by
      have hshift : Tendsto (fun k : ℕ => 1 - moeRouter (traj (T₀ + k)).1 e₀) atTop (nhds 0) := by
        refine squeeze_zero (fun k => (h1m_pos (T₀ + k)).le) hcollapse_rate ?_
        have htop : Tendsto (fun k : ℕ => (x 0)⁻¹ + (ηs * M / 24) * (k : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_left _ _
            (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
        exact tendsto_inv_atTop_zero.comp htop
      rw [← tendsto_add_atTop_iff_nat T₀]
      simpa [Nat.add_comm] using hshift
    simpa using hgap_lim.const_sub 1
  have haux_lim : Tendsto (fun t => moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1))
      atTop (nhds (E : ℝ)) := by
    have hlo : ∀ t, (E : ℝ) * (moeRouter (traj t).1 e₀) ^ 2 ≤
        moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) := fun t => by
      have := (moe_aux_loss_variance_and_bounds hEpos (moeRouter (traj t).1)
        (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)).2.2.2 e₀
        (1 - moeRouter (traj t).1 e₀) (h1m_pos t).le
        (by linarith [moeRouter_pos' hEpos (traj t).1 e₀]) (by linarith)
      simpa using this
    have hhi : ∀ t, moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) ≤ (E : ℝ) := fun t =>
      moeAuxLoss_le_card _ (fun e => (moeRouter_pos' hEpos _ e).le) (moeRouter_sum' hEpos _)
    have hlo_lim : Tendsto (fun t => (E : ℝ) * (moeRouter (traj t).1 e₀) ^ 2) atTop (nhds (E : ℝ)) := by
      simpa using (hp_lim.pow 2).const_mul (E : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds hlo hhi
  have hw0_lim : Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - (1 + lamW)⁻¹ * y e₀ i) ^ 2)
      atTop (nhds 0) := by
    set αStar := (1 + lamW)⁻¹
    set a : ℕ → ℝ := fun t => |α t e₀ - αStar|
    have hrec : ∀ t, a (t + 1) ≤ (1 - ηw * lamW) * a t + ηw * (1 - moeRouter (traj t).1 e₀) := by
      intro t
      set p0 := moeRouter (traj t).1 e₀
      have h1 : α (t + 1) e₀ - αStar =
          (1 - ηw * (p0 + lamW)) * (α t e₀ - αStar) - ηw * (1 - p0) * (1 - αStar) := by
        change ((1 - ηw * (p0 + lamW)) * α t e₀ + ηw * p0) - αStar = _
        dsimp only [αStar]; field_simp [(show 1 + lamW ≠ 0 by linarith)]; ring
      have hc_nn : 0 ≤ 1 - ηw * (p0 + lamW) := by
        nlinarith only [hηw0, hηw_le, moeRouter_le_one' hEpos (traj t).1 e₀]
      have hc_le : 1 - ηw * (p0 + lamW) ≤ 1 - ηw * lamW := by
        nlinarith only [hηw0, moeRouter_pos' hEpos (traj t).1 e₀]
      have h1a : 0 ≤ 1 - αStar ∧ 1 - αStar ≤ 1 := by
        dsimp only [αStar]
        have hpos : 0 < 1 + lamW := by linarith
        exact ⟨by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith),
          by linarith [inv_pos.mpr hpos]⟩
      dsimp only [a]; rw [h1]
      calc |(1 - ηw * (p0 + lamW)) * (α t e₀ - αStar) - ηw * (1 - p0) * (1 - αStar)|
          ≤ |(1 - ηw * (p0 + lamW)) * (α t e₀ - αStar)| + |ηw * (1 - p0) * (1 - αStar)| := abs_sub _ _
        _ = (1 - ηw * (p0 + lamW)) * |α t e₀ - αStar| + ηw * (1 - p0) * (1 - αStar) := by
            rw [abs_mul, abs_of_nonneg hc_nn,
              abs_of_nonneg (mul_nonneg (mul_nonneg hηw0.le (h1m_pos t).le) h1a.1)]
        _ ≤ (1 - ηw * lamW) * |α t e₀ - αStar| + ηw * (1 - p0) :=
            add_le_add (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
              (mul_le_of_le_one_right (mul_nonneg hηw0.le (h1m_pos t).le) h1a.2)
    have ha_lim : Tendsto a atTop (nhds 0) :=
      tendsto_zero_of_rec_forcing (fun t => abs_nonneg _) (by nlinarith only [hηw0, hηw_le])
        (by nlinarith only [hηw0, hlamW0]) hηw0.le (fun t => (h1m_pos t).le)
        (by simpa using hp_lim.const_sub 1) hrec
    have heq : (fun t => ∑ i : Fin d, ((traj t).2 e₀ i - αStar * y e₀ i) ^ 2) =
        fun t => (a t) ^ 2 * M := by
      ext t
      have h : ∀ i, ((traj t).2 e₀ i - αStar * y e₀ i) ^ 2 = (α t e₀ - αStar) ^ 2 * (y e₀ i) ^ 2 := by
        intro i; rw [hα_eq t e₀ i]; ring
      simp_rw [h, ← Finset.mul_sum, hy e₀, a, sq_abs]
    rw [heq]; simpa using (ha_lim.pow 2).mul_const M
  have hw_extinct : ∀ e : Fin E, e ≠ e₀ →
      Tendsto (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) atTop (nhds 0) := by
    intro e he
    have hrec : ∀ t, α (t + 1) e ≤ (1 - ηw * lamW) * α t e + ηw * (1 - moeRouter (traj t).1 e₀) := by
      intro t
      set pe := moeRouter (traj t).1 e
      have hpe_le1 : pe ≤ 1 - moeRouter (traj t).1 e₀ := by
        have hsum := moeRouter_sum' hEpos (traj t).1
        have := Finset.add_sum_erase Finset.univ (moeRouter (traj t).1) (Finset.mem_univ e₀)
        have hmem : pe ≤ ∑ k ∈ Finset.univ.erase e₀, moeRouter (traj t).1 k :=
          Finset.single_le_sum (fun k _ => (moeRouter_pos' hEpos _ k).le)
            (Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩)
        linarith
      change (1 - ηw * (pe + lamW)) * α t e + ηw * pe ≤ _
      have ht1 : (1 - ηw * (pe + lamW)) * α t e ≤ (1 - ηw * lamW) * α t e :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hηw0, moeRouter_pos' hEpos (traj t).1 e])
          (hα_bounds t e).1
      have ht2 : ηw * pe ≤ ηw * (1 - moeRouter (traj t).1 e₀) :=
        mul_le_mul_of_nonneg_left hpe_le1 hηw0.le
      linarith
    have hα_lim : Tendsto (fun t => α t e) atTop (nhds 0) :=
      tendsto_zero_of_rec_forcing (fun t => (hα_bounds t e).1) (by nlinarith only [hηw0, hηw_le])
        (by nlinarith only [hηw0, hlamW0]) hηw0.le (fun t => (h1m_pos t).le)
        (by simpa using hp_lim.const_sub 1) hrec
    have heq : (fun t => ∑ i : Fin d, ((traj t).2 e i) ^ 2) = fun t => (α t e) ^ 2 * M := by
      ext t
      have h : ∀ i, ((traj t).2 e i) ^ 2 = (α t e) ^ 2 * (y e i) ^ 2 := by
        intro i; rw [hα_eq t e i]; ring
      simp_rw [h, ← Finset.mul_sum, hy e]
    rw [heq]; simpa using (hα_lim.pow 2).mul_const M
  exact ⟨fun t => (hinv t).1, ⟨T₀, hcollapse_rate⟩, hp_lim, haux_lim, hw0_lim, hw_extinct⟩

/-- **A40 Theorem 3c (Aux-Loss Joint Non-Collapse, Non-Extinction & Global Convergence)**: -/
theorem moe_joint_aux_noncollapse_and_convergence {E d : ℕ} (hE : 0 < E)
    {ηs ηw lamW lam B : ℝ}
    (hηs0 : 0 < ηs) (hηs_half : ηs ≤ 1 / 2)
    (hηw0 : 0 < ηw) (hlamW0 : 0 ≤ lamW) (hηw_le : ηw * (1 + lamW) ≤ 1)
    (hB0 : 0 ≤ B) (hlamB : B ^ 2 / 2 < lam)
    (hηG : ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 2)
    (y : Fin E → Fin d → ℝ) (hy : ∀ e, ∑ i : Fin d, (y e i) ^ 2 ≤ B ^ 2)
    (s₀ : Fin E → ℝ) (w₀ : Fin E → Fin d → ℝ)
    (hw₀ : ∀ e, ∑ i : Fin d, (w₀ e i - y e i) ^ 2 ≤ B ^ 2) :
    let traj : ℕ → (Fin E → ℝ) × (Fin E → Fin d → ℝ) :=
      fun t => (moeJointStep ηs ηw lamW lam y)^[t] (s₀, w₀)
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ (lam - B ^ 2 / 2) / (4 * lam * (E : ℝ)) ∧
      (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
      (∀ t e, c₀ ≤ moeRouter (traj t).1 e) ∧
      (lamW > 0 → (∀ e i, w₀ e i = 0) →
        ∀ t e, ∃ α : ℝ, (∀ i, (traj t).2 e i = α * y e i) ∧
          (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α) ∧
      (lamW = 0 → ηs * (lam * (E : ℝ) + B ^ 2 / 2) ≤ 1 / 288 →
        (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
          (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
        (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
          ∀ t, moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1 ≤ C * γ ^ t) ∧
        (∀ e, Tendsto (fun t => moeRouter (traj t).1 e) atTop (nhds ((E : ℝ)⁻¹)))) := by
  intro traj
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hlam_pos : 0 < lam := by nlinarith only [sq_nonneg B, hlamB]
  rcases Finset.exists_min_image Finset.univ (moeRouter s₀) ⟨⟨0, hE⟩, Finset.mem_univ _⟩ with
    ⟨e_min, _, he_min⟩
  set R := B ^ 2 / 2
  set c₀ : ℝ := min (moeRouter s₀ e_min) ((lam - R) / (4 * lam * (E : ℝ)))
  have hc₀_pos : 0 < c₀ := lt_min (moeRouter_pos' hE s₀ e_min) (div_pos (by linarith) (by positivity))
  have hc₀_le : c₀ ≤ (lam - R) / (4 * lam * (E : ℝ)) := min_le_right _ _
  have hc₀_init : ∀ e, c₀ ≤ moeRouter s₀ e := fun e =>
    (min_le_left _ _).trans (he_min e (Finset.mem_univ e))
  have hc₀_le1 : c₀ ≤ 1 := by
    have hE1 : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hnum : lam - R ≤ lam := by dsimp [R]; nlinarith only [sq_nonneg B]
    have hden : 4 * lam ≤ 4 * lam * (E : ℝ) := by nlinarith only [hlam_pos, hE1]
    have hdiv : (lam - R) / (4 * lam * (E : ℝ)) ≤ lam / (4 * lam) :=
      div_le_div₀ hlam_pos.le hnum (by positivity) hden
    have hq : lam / (4 * lam) = 1 / 4 := by field_simp [hlam_pos.ne']
    linarith [hc₀_le, hdiv, hq]
  have hinv : ∀ t,
      (∀ e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤ B ^ 2) ∧
      (∀ e, c₀ ≤ moeRouter (traj t).1 e) := by
    intro t; induction t with
    | zero => exact ⟨hw₀, hc₀_init⟩
    | succ t ih =>
        have hstep : traj (t + 1) = moeJointStep ηs ηw lamW lam y (traj t) := by
          dsimp only [traj]; rw [Function.iterate_succ_apply']
        rw [hstep]
        have hw_next : ∀ e, ∑ i : Fin d,
            ((moeJointStep ηs ηw lamW lam y (traj t)).2 e i - y e i) ^ 2 ≤ B ^ 2 := by
          intro e
          set pe := moeRouter (traj t).1 e
          have hpe0 : 0 ≤ pe := (moeRouter_pos' hE _ e).le
          have hpe1 : pe ≤ 1 := moeRouter_le_one' hE _ e
          have hc_nn : 0 ≤ 1 - ηw * (pe + lamW) := by nlinarith only [hηw0, hηw_le, hpe1]
          have hdecomp : ∀ i,
              (moeJointStep ηs ηw lamW lam y (traj t)).2 e i - y e i =
                (1 - ηw * (pe + lamW)) * ((traj t).2 e i - y e i) + (-(ηw * lamW)) * y e i := by
            intro i; dsimp only [moeJointStep, pe]; ring
          simp_rw [hdecomp]
          have htri := vecSqNorm_add_le_triangle
            (fun i => (1 - ηw * (pe + lamW)) * ((traj t).2 e i - y e i))
            (fun i => (-(ηw * lamW)) * y e i)
          rw [vecSqNorm_smul, vecSqNorm_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq hc_nn, neg_sq, Real.sqrt_sq (mul_nonneg hηw0.le hlamW0)] at htri
          have hs1 : Real.sqrt (∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2) ≤ B :=
            Real.sqrt_le_iff.mpr ⟨hB0, ih.1 e⟩
          have hs2 : Real.sqrt (∑ i : Fin d, (y e i) ^ 2) ≤ B :=
            Real.sqrt_le_iff.mpr ⟨hB0, hy e⟩
          have hnorm_le : Real.sqrt (∑ i : Fin d,
              ((1 - ηw * (pe + lamW)) * ((traj t).2 e i - y e i) + (-(ηw * lamW)) * y e i) ^ 2) ≤ B := by
            have hm1 := mul_le_mul_of_nonneg_left hs1 hc_nn
            have hm2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg hηw0.le hlamW0)
            have hsum_coeff : (1 - ηw * (pe + lamW)) * B + ηw * lamW * B ≤ B := by
              have heq : (1 - ηw * (pe + lamW)) * B + ηw * lamW * B = B - ηw * pe * B := by ring
              rw [heq]
              linarith [mul_nonneg (mul_nonneg hηw0.le hpe0) hB0]
            linarith
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_le 2
          rwa [Real.sq_sqrt (vecSqNorm_nonneg _)] at hsq
        have hp_next : ∀ e, c₀ ≤ moeRouter (moeJointStep ηs ηw lamW lam y (traj t)).1 e := by
          set r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
          have hr : ∀ i j, r i - r j ≤ R := fun i j => by
            dsimp only [r, R]
            linarith [vecSqNorm_nonneg (fun k => (traj t).2 i k - y i k), ih.1 j]
          exact moeRouterStep_floor_step hE hηs0 hηs_half (by positivity) hlamB hc₀_le r
            (traj t).1 hr hηG ih.2
        exact ⟨hw_next, hp_next⟩
  have hnon_ext : lamW > 0 → (∀ e i, w₀ e i = 0) →
      ∀ t e, ∃ α : ℝ, (∀ i, (traj t).2 e i = α * y e i) ∧
        (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α := by
    intro _ hwz
    let α : ℕ → Fin E → ℝ :=
      Nat.rec (fun _ => 0) (fun t a e =>
        (1 - ηw * (moeRouter (traj t).1 e + lamW)) * a e + ηw * moeRouter (traj t).1 e)
    have hα_eq : ∀ t e i, (traj t).2 e i = α t e * y e i := by
      intro t; induction t with
      | zero => intro e i; simp [traj, α, hwz e i]
      | succ t ih =>
          intro e i
          have hstep : (traj (t + 1)).2 e i =
              (traj t).2 e i - ηw * (moeRouter (traj t).1 e * ((traj t).2 e i - y e i) +
                lamW * (traj t).2 e i) := by
            dsimp only [traj]; rw [Function.iterate_succ_apply']; rfl
          rw [hstep, ih e i]
          change _ = ((1 - ηw * (moeRouter (traj t).1 e + lamW)) * α t e +
            ηw * moeRouter (traj t).1 e) * y e i
          ring
    have hα_lo : ∀ t e, (c₀ / (c₀ + lamW)) * (1 - (1 - ηw * (c₀ + lamW)) ^ t) ≤ α t e := by
      intro t; induction t with
      | zero => intro e; simp [α]
      | succ t ih =>
          intro e
          set pe := moeRouter (traj t).1 e
          set αStar := c₀ / (c₀ + lamW)
          set ρ := 1 - ηw * (c₀ + lamW)
          set u := αStar * (1 - ρ ^ t)
          have hcl_pos : 0 < c₀ + lamW := by linarith
          have hαS_nn : 0 ≤ αStar := div_nonneg hc₀_pos.le hcl_pos.le
          have hαS_le1 : αStar ≤ 1 := (div_le_one hcl_pos).mpr (by linarith)
          have hpe_ge : c₀ ≤ pe := (hinv t).2 e
          have hpe_le1 : pe ≤ 1 := moeRouter_le_one' hE _ e
          have hc_nn : 0 ≤ 1 - ηw * (pe + lamW) := by nlinarith only [hηw0, hηw_le, hpe_le1]
          have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; nlinarith only [hc_nn, hηw0, hpe_ge]
          have hρ_le1 : ρ ≤ 1 := by dsimp [ρ]; nlinarith only [hηw0, hcl_pos]
          have hu_le1 : u ≤ 1 := by
            dsimp [u]
            have h1 : 1 - ρ ^ t ≤ 1 := by linarith [pow_nonneg hρ_nn t]
            have h2 : 0 ≤ 1 - ρ ^ t := by linarith [pow_le_one₀ (n := t) hρ_nn hρ_le1]
            exact (mul_le_mul hαS_le1 h1 h2 zero_le_one).trans_eq (mul_one 1)
          have hbal : ηw * c₀ = (1 - ρ) * αStar := by
            dsimp [ρ, αStar]; field_simp [hcl_pos.ne']; ring
          have hstep_id : (1 - ηw * (pe + lamW)) * u + ηw * pe - αStar * (1 - ρ ^ (t + 1)) =
              ηw * (pe - c₀) * (1 - u) := by
            have hcore : ρ * u + ηw * c₀ = αStar * (1 - ρ ^ (t + 1)) := by
              rw [hbal]; dsimp [u]; ring
            have hrew : 1 - ηw * (pe + lamW) = ρ - ηw * (pe - c₀) := by dsimp [ρ]; ring
            rw [hrew]; linarith
          have hnonneg : 0 ≤ ηw * (pe - c₀) * (1 - u) :=
            mul_nonneg (mul_nonneg hηw0.le (by linarith)) (by linarith)
          have h2 := mul_le_mul_of_nonneg_left (ih e) hc_nn
          change αStar * (1 - ρ ^ (t + 1)) ≤ (1 - ηw * (pe + lamW)) * α t e + ηw * pe
          linarith
    intro t e; exact ⟨α t e, hα_eq t e, hα_lo t e⟩
  have hzero_wd : lamW = 0 → ηs * (lam * (E : ℝ) + R) ≤ 1 / 288 →
      (∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
        (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) ∧
      (∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ < 1 ∧
        ∀ t, moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1 ≤ C * γ ^ t) ∧
      (∀ e, Tendsto (fun t => moeRouter (traj t).1 e) atTop (nhds ((E : ℝ)⁻¹))) := by
    intro hlamWz hηG288
    have hηw1 : ηw ≤ 1 := by simpa [hlamWz] using hηw_le
    have hq_nn : 0 ≤ 1 - ηw * c₀ := by nlinarith only [hηw0, hηw1, hc₀_le1]
    have hq_lt1 : 1 - ηw * c₀ < 1 := by nlinarith only [hηw0, hc₀_pos]
    have hw_exp : ∀ t e, ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2 ≤
        (1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2 := by
      intro t; induction t with
      | zero => intro e; simp [traj]
      | succ t ih =>
          intro e
          set pe := moeRouter (traj t).1 e
          have hstep : ∀ i, (traj (t + 1)).2 e i - y e i =
              (1 - ηw * pe) * ((traj t).2 e i - y e i) := by
            intro i
            have : (traj (t + 1)).2 e i =
                (traj t).2 e i - ηw * (pe * ((traj t).2 e i - y e i) + lamW * (traj t).2 e i) := by
              dsimp only [traj]; rw [Function.iterate_succ_apply']; rfl
            rw [this, hlamWz]; ring
          simp_rw [hstep]; rw [vecSqNorm_smul]
          have h1m_nn : 0 ≤ 1 - ηw * pe := by nlinarith only [hηw0, hηw1, moeRouter_le_one' hE _ e]
          have h1m_le : 1 - ηw * pe ≤ 1 - ηw * c₀ := by nlinarith only [hηw0, (hinv t).2 e]
          calc (1 - ηw * pe) ^ 2 * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
              ≤ (1 - ηw * c₀) ^ 2 * ((1 - ηw * c₀) ^ (2 * t) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2) :=
                mul_le_mul (pow_le_pow_left₀ h1m_nn h1m_le 2) (ih e) (vecSqNorm_nonneg _) (sq_nonneg _)
            _ = (1 - ηw * c₀) ^ (2 * (t + 1)) * ∑ i : Fin d, (w₀ e i - y e i) ^ 2 := by
                rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]; ring
    set Φ₀ : (Fin E → ℝ) → ℝ := fun p => (lam / 2) * (moeAuxLoss p p - 1)
    set a : ℕ → ℝ := fun t => Φ₀ (moeRouter (traj t).1)
    set α : ℝ := 1 - ηs * lam * (E : ℝ) * c₀ ^ 2 / 2
    set q : ℝ := (1 - ηw * c₀) ^ 4
    set β : ℝ := (5 * ηs / 4) * ((E : ℝ) * (B ^ 4 / 4))
    have ha_nn : ∀ t, 0 ≤ a t := fun t => by
      dsimp only [a, Φ₀]
      have hge := (moe_aux_loss_variance_and_bounds hE (moeRouter (traj t).1)
        (fun e => (moeRouter_pos' hE _ e).le) (moeRouter_sum' hE _)).1
      have hss_nn : 0 ≤ ∑ e : Fin E, (moeRouter (traj t).1 e - (E : ℝ)⁻¹) ^ 2 :=
        Finset.sum_nonneg fun e _ => sq_nonneg _
      have : 0 ≤ (E : ℝ) * ∑ e : Fin E, (moeRouter (traj t).1 e - (E : ℝ)⁻¹) ^ 2 :=
        mul_nonneg hEpos.le hss_nn
      exact mul_nonneg (by positivity) (by linarith)
    have hα0 : 0 ≤ α := by
      dsimp only [α]
      have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith only [hc₀_pos, hc₀_le1]
      have h1 : lam * (E : ℝ) * c₀ ^ 2 ≤ lam * (E : ℝ) + R := by
        have := mul_le_mul_of_nonneg_left hc2 (mul_nonneg hlam_pos.le hEpos.le)
        dsimp [R]; linarith [sq_nonneg B]
      linarith [mul_le_mul_of_nonneg_left h1 hηs0.le, hηG288]
    have hα1 : α < 1 := by
      dsimp only [α]; linarith [show 0 < ηs * lam * (E : ℝ) * c₀ ^ 2 / 2 by positivity]
    have hβ0 : 0 ≤ β := by dsimp only [β]; positivity
    have hq0 : 0 ≤ q := pow_nonneg hq_nn 4
    have hq1 : q < 1 := pow_lt_one₀ hq_nn hq_lt1 (by norm_num)
    have hrec : ∀ t, a (t + 1) ≤ α * a t + β * q ^ t := by
      intro t
      set r : Fin E → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin d, ((traj t).2 e i - y e i) ^ 2
      have hr : ∀ i j, r i - r j ≤ R := fun i j => by
        dsimp only [r, R]
        linarith [vecSqNorm_nonneg (fun k => (traj t).2 i k - y i k), (hinv t).1 j]
      have hstep_s : (traj (t + 1)).1 = moeRouterStep ηs lam r (traj t).1 := by
        dsimp only [traj]; rw [Function.iterate_succ_apply']; rfl
      have hforce := moeRouterStep_aux_forcing_step hE hηs0 hηs_half hlam_pos (by positivity)
        hc₀_pos r (traj t).1 hr ((hinv t).2) hηG288
      have hsum_r2 : ∑ e : Fin E, (r e) ^ 2 ≤ ((E : ℝ) * (B ^ 4 / 4)) * q ^ t := by
        calc ∑ e : Fin E, (r e) ^ 2
            ≤ ∑ _e : Fin E, (B ^ 4 / 4) * q ^ t := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hre_le : -(r e) ≤ (1 - ηw * c₀) ^ (2 * t) * (B ^ 2 / 2) := by
                dsimp only [r]
                have h1 := hw_exp t e
                have h2 := mul_le_mul_of_nonneg_left (hw₀ e) (pow_nonneg hq_nn (2 * t))
                linarith
              have hre_nn : 0 ≤ -(r e) := by
                dsimp only [r]; linarith [vecSqNorm_nonneg (fun k => (traj t).2 e k - y e k)]
              have hsq := pow_le_pow_left₀ hre_nn hre_le 2
              calc (r e) ^ 2 = (-(r e)) ^ 2 := by ring
                _ ≤ ((1 - ηw * c₀) ^ (2 * t) * (B ^ 2 / 2)) ^ 2 := hsq
                _ = (B ^ 4 / 4) * ((1 - ηw * c₀) ^ 4) ^ t := by
                    rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
          _ = ((E : ℝ) * (B ^ 4 / 4)) * q ^ t := by simp [q]; ring
      dsimp only [a, α, β]; rw [hstep_s]
      have h54 := mul_le_mul_of_nonneg_left hsum_r2 (show 0 ≤ 5 * ηs / 4 by positivity)
      have hβ_eq : β * q ^ t = (5 * ηs / 4) * (((E : ℝ) * (B ^ 4 / 4)) * q ^ t) := by dsimp [β]; ring
      linarith [hforce, h54, hβ_eq]
    rcases linear_recurrence_geom_bound (ha_nn 0) hα0 hβ0 hq0 hα1 hq1 hrec with
      ⟨hMγ, hγ1, hγ0, hgeom⟩
    set M' := max α q
    set γ := (1 + M') / 2
    set C := (2 / lam) * (a 0 + β / (γ - M'))
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (add_nonneg (ha_nn 0) (div_nonneg hβ0 (by linarith)))
    have haux_bound : ∀ t, moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1 ≤ C * γ ^ t := by
      intro t
      have ht := hgeom t
      have : a t = (lam / 2) * (moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1) := rfl
      rw [this] at ht
      have hmul := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 / lam by positivity)
      have hsimp : (2 / lam) * ((lam / 2) *
          (moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1)) =
          moeAuxLoss (moeRouter (traj t).1) (moeRouter (traj t).1) - 1 := by
        field_simp [hlam_pos.ne']
      rw [hsimp] at hmul
      exact hmul.trans_eq (by dsimp [C]; ring)
    have hp_unif : ∀ e, Tendsto (fun t => moeRouter (traj t).1 e) atTop (nhds ((E : ℝ)⁻¹)) := by
      intro e
      have hsq_lim : Tendsto (fun t => (moeRouter (traj t).1 e - (E : ℝ)⁻¹) ^ 2) atTop (nhds 0) := by
        refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_)
          (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul C).div_const (E : ℝ))
        have hvar := (moe_aux_loss_variance_and_bounds hE (moeRouter (traj t).1)
          (fun k => (moeRouter_pos' hE _ k).le) (moeRouter_sum' hE _)).1
        have hsingle : (moeRouter (traj t).1 e - (E : ℝ)⁻¹) ^ 2 ≤
            ∑ k : Fin E, (moeRouter (traj t).1 k - (E : ℝ)⁻¹) ^ 2 :=
          Finset.single_le_sum (f := fun k => (moeRouter (traj t).1 k - (E : ℝ)⁻¹) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ e)
        rw [le_div_iff₀ hEpos]
        have := mul_le_mul_of_nonneg_left hsingle hEpos.le
        linarith [haux_bound t, hvar]
      have habs_lim : Tendsto (fun t => |moeRouter (traj t).1 e - (E : ℝ)⁻¹|) atTop (nhds 0) := by
        simpa [Real.sqrt_sq_eq_abs] using hsq_lim.sqrt
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
    exact ⟨hw_exp, ⟨C, γ, hC_nn, hγ0, hγ1, haux_bound⟩, hp_unif⟩
  exact ⟨c₀, hc₀_pos, hc₀_le, fun t => (hinv t).1, fun t => (hinv t).2, hnon_ext, hzero_wd⟩

/-! ### 4. Concrete Quantitative Witness -/

/-- **A40 Quantitative Witness (`E = 2`)**. -/
theorem a40_coupled_moe_witness :
    let r : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
    let s₀ : Fin 2 → ℝ := ![Real.log 11, 0]
    (∀ p : Fin 2 → ℝ, (∀ e, 0 ≤ p e) → (∑ e : Fin 2, p e = 1) →
      (1 / 2 : ℝ) * (1 - p 0) ≤
        moeJointPotential (1 / 4) r p -
          moeJointPotential (1 / 4) r (Pi.single (M := fun _ => ℝ) 0 1)) ∧
    (moeAuxLoss (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] = 5 / 4 ∧
      moeTaskLoss r ![3 / 4, 1 / 4] = -3 / 4) ∧
    (moeAuxLoss (![5 / 8, 3 / 8] : Fin 2 → ℝ) ![5 / 8, 3 / 8] = 17 / 16 ∧
      moeTaskLoss r ![5 / 8, 3 / 8] = -5 / 8) ∧
    (moeRouter s₀ 0 = 11 / 12 ∧ moeRouter s₀ 1 = 1 / 12) ∧
    (Tendsto (fun t => moeRouter ((moeJointStep (1 / 2) (1 / 2) (1 / 6) 0 y)^[t]
        (s₀, fun _ _ => 0)).1 0) atTop (nhds 1) ∧
      Tendsto (fun t => ∑ i : Fin 1, (((moeJointStep (1 / 2) (1 / 2) (1 / 6) 0 y)^[t]
        (s₀, fun _ _ => 0)).2 1 i) ^ 2) atTop (nhds 0)) ∧
    (∀ t e, (1 / 16 : ℝ) ≤ moeRouter ((moeJointStep (1 / 1000) (1 / 2) (1 / 6) 1 y)^[t]
        (s₀, fun _ _ => 0)).1 e) ∧
    (∀ e, Tendsto (fun t => moeRouter ((moeJointStep (1 / 1000) (1 / 2) 0 1 y)^[t]
        (s₀, fun _ _ => 0)).1 e) atTop (nhds (1 / 2))) := by
  intro r y s₀
  have hs0 : moeRouter s₀ 0 = 11 / 12 ∧ moeRouter s₀ 1 = 1 / 12 := by
    have hlog : Real.exp (Real.log 11) = 11 := Real.exp_log (by norm_num)
    constructor <;> simp [moeRouter, s₀, Fin.sum_univ_two, hlog] <;> norm_num
  have hcol : ∀ p : Fin 2 → ℝ, (∀ e, 0 ≤ p e) → (∑ e : Fin 2, p e = 1) →
      (1 / 2 : ℝ) * (1 - p 0) ≤
        moeJointPotential (1 / 4) r p -
          moeJointPotential (1 / 4) r (Pi.single (M := fun _ => ℝ) 0 1) := by
    intro p hp hsum
    have := moeJointPotential_collapse_minimizer (E := 2) (lam := 1 / 4) (Δ := 1)
      (by norm_num) r 0 (fun e he => by fin_cases e <;> simp_all [r]) (by norm_num) p hp hsum
    linarith
  have hpareto1 : moeAuxLoss (![3 / 4, 1 / 4] : Fin 2 → ℝ) ![3 / 4, 1 / 4] = 5 / 4 ∧
      moeTaskLoss r ![3 / 4, 1 / 4] = -3 / 4 := by
    simp [moeAuxLoss, moeTaskLoss, r, Fin.sum_univ_two]; norm_num
  have hpareto2 : moeAuxLoss (![5 / 8, 3 / 8] : Fin 2 → ℝ) ![5 / 8, 3 / 8] = 17 / 16 ∧
      moeTaskLoss r ![5 / 8, 3 / 8] = -5 / 8 := by
    simp [moeAuxLoss, moeTaskLoss, r, Fin.sum_univ_two]; norm_num
  have hext := moe_joint_no_aux_collapse_and_extinction (E := 2) (d := 1) (by omega)
    (ηs := 1 / 2) (ηw := 1 / 2) (lamW := 1 / 6) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) y (fun _ => by simp [y]) s₀ 0 (by rw [hs0.1]; norm_num)
  have hwd := moe_joint_aux_noncollapse_and_convergence (E := 2) (d := 1) (by omega)
    (ηs := 1 / 1000) (ηw := 1 / 2) (lamW := 1 / 6) (lam := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) y (fun _ => by simp [y]) s₀ (fun _ _ => 0) (fun _ => by simp [y])
  rcases hwd with ⟨_, _, _, hball_all, _, _, _⟩
  have hnoncoll_16 : ∀ t e, (1 / 16 : ℝ) ≤ moeRouter ((moeJointStep (1 / 1000) (1 / 2) (1 / 6) 1 y)^[t]
      (s₀, fun _ _ => 0)).1 e := by
    intro t; induction t with
    | zero => intro e; fin_cases e <;> simp [hs0.1, hs0.2] <;> norm_num
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        set st := (moeJointStep (1 / 1000) (1 / 2) (1 / 6) 1 y)^[t] (s₀, fun _ _ => 0)
        set r' : Fin 2 → ℝ := fun e => -(1 / 2 : ℝ) * ∑ i : Fin 1, (st.2 e i - y e i) ^ 2
        have hr' : ∀ i j, r' i - r' j ≤ 1 / 2 := fun i j => by
          dsimp only [r']
          linarith [vecSqNorm_nonneg (fun k => st.2 i k - y i k), hball_all t j]
        exact moeRouterStep_floor_step (by omega) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) r' st.1 hr' (by norm_num) ih
  have hzwd := moe_joint_aux_noncollapse_and_convergence (E := 2) (d := 1) (by omega)
    (ηs := 1 / 1000) (ηw := 1 / 2) (lamW := 0) (lam := 1) (B := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) y (fun _ => by simp [y]) s₀ (fun _ _ => 0) (fun _ => by simp [y])
  rcases hzwd with ⟨_, _, _, _, _, _, hzw⟩
  have hpunif : ∀ e, Tendsto (fun t => moeRouter ((moeJointStep (1 / 1000) (1 / 2) 0 1 y)^[t]
      (s₀, fun _ _ => 0)).1 e) atTop (nhds (1 / 2)) := by
    simpa using (hzw rfl (by norm_num)).2.2
  exact ⟨hcol, hpareto1, hpareto2, hs0, ⟨hext.2.2.1, hext.2.2.2.2.2 1 (by decide)⟩, hnoncoll_16, hpunif⟩

end TheoryLab.NNSubRiemannian.A40MoECoupled
