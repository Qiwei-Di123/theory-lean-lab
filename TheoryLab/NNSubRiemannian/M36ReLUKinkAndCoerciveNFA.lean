import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M31NonlinearNFAClosureControl

/-!
# M36 (`M-2` | `M05 × M31`):
# Coercive Regularized-MSE Energy Bounds, ReLU Kink-Crossing Trajectories & Post-Crossing NFA Decay

Closes the two remaining open clauses of `FRAMEWORK.md` **`M-2`** (*"open: ReLU kink-crossing
trajectories & coercivity-derived active-weight bounds"*), directly extending `M05`
(`nlPreAct`, `nlEval`, `nlInputGrad`, `nlAGOP`, `nlImbalance`, `nlHorizW`) and `M31`
(`frobNorm_sq_eq_sum`, `frobNorm_nonneg`, `frobNorm_add_le`, `frobNorm_mul_le`,
`frobNorm_transpose`, `frobNorm_wt_mul_mul_le`, `smooth_nfa_agop_frob_bound`):

1. **Piecewise-Smooth Calculus Helpers Across Finite Kink Sets (`Finset ℝ`)**:
   - `antitoneOn_Icc_of_hasDerivAt_except_finset`
   - `exp_decay_Icc_of_hasDerivAt_except_finset`
   - `hasDerivAt_relu_pos`, `hasDerivAt_relu_neg`
2. **Coercive Regularized-MSE Energy Dissipation & Weight Bounds (Discharging `M31` Hypotheses)**:
   - `regMSE_hasDerivAt_dissipation_subgrad`: exact `d/dt L_λ = -‖ȧ‖₂² - ‖Ẇ‖_F² ≤ 0` for any
     1-homogeneous / differentiable activation subgradient `g` (covering ReLU on smooth pieces).
   - `regMSE_piecewise_nonincreasing`: `L_λ(t) ≤ L_λ(0)` across ANY finite set `S : Finset ℝ` of
     kink-crossing times.
   - `regMSE_coercive_weight_bounds`: proves `‖a(t)‖₂² ≤ B²`, `‖W(t)‖_F² ≤ B²`, any masked row
     slice `‖W_mask(t)‖_F ≤ B`, and `|z_{jα}(t)| ≤ B ‖x_α‖₂` with `B = √(2 L_λ(0) / λ)`!
   - `coercive_smooth_nfa_agop_frob_bound`: discharges ALL assumed `‖W‖_F`, `‖a‖₂`, and `Z_max`
     bounds in `M31.smooth_nfa_agop_frob_bound`.
3. **Cross-Pattern Imbalance ODE, Piecewise Diagonal Balance & Dead-Neuron Trapping**:
   - `imbalance_cross_pattern_hasDerivAt`: exact master identity
     `Ċ_{j₁ j₂} = -2λ C_{j₁ j₂} + ∑_α u_α (g_{j₁ α} - g_{j₂ α})(a_{j₁} z_{j₂ α} - a_{j₂} z_{j₁ α})`.
   - `shared_pattern_imbalance_wd_decay_Icc`: generalizes `M31.active_cone_imbalance_wd_decay` from
     all-1s to ANY shared activation pattern `g_{j₁ α} = g_{j₂ α}`.
   - `relu_diagonal_balance_decay_across_kinks`: `‖w_j(t)‖² - a_j(t)² = e^{-2λt}(‖w_j(0)‖² - a_j(0)²)`
     holds across arbitrarily many ReLU kink crossings!
   - `dead_neuron_trapping_relu`: once `∀ α, z_{jα}(t₀) < 0`, neuron `j` is permanently trapped
     strictly dead for ALL `t ≥ t₀` and decays as `e^{-λ(t - t₀)}`.
4. **Coercive Post-Crossing Mixed Active + Dead ReLU NFA `O(e^{-2λ(t - t_*)})` Decay**:
   - `coercive_post_crossing_mixed_nfa_decay`: discharges BOTH `M31`'s assumed `hbound` AND its
     assumed permanent-dead hypothesis after arbitrary finitely many kink crossings on `[0, t_*]`,
     proving exact `e^{-2λ(t - t_*)}` matrix factorization and coercive Frobenius decay.
5. **Concrete Autonomous Regularized-MSE ReLU Kink-Crossing Trajectory & Defect Witnesses**:
   - `relu_autonomous_kink_crossing_exact`: exact closed-form `m = 1, d = 2, N = 2` autonomous
     regularized-MSE ReLU flow crossing `z₀₁(t_*) = 0` at a unique `t_* ∈ (0, log(3/2))`.
   - `relu_post_crossing_positive_cone_invariance`: proves ANY continuation entering the positive
     cone via the active subgradient `g(0) = 1` at `t_*` is permanently trapped in `{a₀, z₀₀, z₀₁ > 0}`
     for all `t > t_*`, automatically yielding exact `M₁² - AGOP = e^{-2(t-t_*)} W(t)ᵀ C(t_*) W(t)`
     and `‖M₁² - AGOP‖_F ≤ (181/4)(9/4) e^{-2t}`!
   - `relu_kink_offdiag_imbalance_generation_witness`: `m = 2, d = 2, N = 2` witness with
     `C₀₁(0) = 0` yet `Ċ₀₁(0) = 4 ≠ 0` under mismatched ReLU patterns `(1, 0)` vs `(0, 1)`.
-/

open scoped Matrix BigOperators
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.M36

/-! ### 1. Core Definitions & Piecewise-Smooth Calculus Helpers -/

/-- Scalar ReLU activation `max z 0`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- General subgradient horizontal velocity for first-layer weights `W`:
`Ẇ_{j k} = a_j ∑_α u_α g_{j α} X_{k α}`. Matches `M05.nlHorizW` when `g = deriv σ ∘ nlPreAct`. -/
def nlHorizWG {m d N : ℕ} (a : Fin m → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (g : Fin m → Fin N → ℝ) (u : Fin N → ℝ)
    (j : Fin m) (k : Fin d) : ℝ :=
  a j * ∑ α : Fin N, u α * g j α * X k α

lemma nlHorizWG_eq_nlHorizW {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (u : Fin N → ℝ)
    (j : Fin m) (k : Fin d) :
    nlHorizWG a X (fun j' α => deriv σ (nlPreAct W X j' α)) u j k =
      nlHorizW σ a W X u j k := rfl

/-- Regularized MSE objective
`L_λ(a, W) = (1/2) ∑_α (f_α - y_α)² + (λ/2) (‖a‖₂² + ‖W‖_F²)`. -/
noncomputable def regMSE {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ α : Fin N, (nlEval σ a W X α - y α) ^ 2) +
    (lam / 2) * ((∑ j : Fin m, a j ^ 2) + frobNorm W ^ 2)

lemma hasDerivAt_relu_pos {z : ℝ} (hz : 0 < z) : HasDerivAt relu 1 z := by
  have hev : relu =ᶠ[nhds z] id :=
    Filter.eventually_of_mem (Ioi_mem_nhds hz) fun x hx => max_eq_left (le_of_lt hx)
  exact (hasDerivAt_id z).congr_of_eventuallyEq hev

lemma hasDerivAt_relu_neg {z : ℝ} (hz : z < 0) : HasDerivAt relu 0 z := by
  have hev : relu =ᶠ[nhds z] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hz) fun x hx => max_eq_right (le_of_lt hx)
  exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

lemma deriv_relu_pos {z : ℝ} (hz : 0 < z) : deriv relu z = 1 :=
  (hasDerivAt_relu_pos hz).deriv

lemma deriv_relu_neg {z : ℝ} (hz : z < 0) : deriv relu z = 0 :=
  (hasDerivAt_relu_neg hz).deriv

/-- Nonincreasing property on `[a, b]` when a continuous function has nonpositive derivative
outside a finite set `S : Finset ℝ` of kink times. -/
lemma le_of_hasDerivAt_nonpos_except_finset {f : ℝ → ℝ} (S : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ S → ∃ d : ℝ, HasDerivAt f d t ∧ d ≤ 0) :
    f b ≤ f a := by
  induction hn : S.card using Nat.strong_induction_on generalizing S a b with
  | h n ih =>
    by_cases hex : ∃ s ∈ S, a < s ∧ s < b
    · rcases hex with ⟨s, hsS, has, hsb⟩
      have hcard : (S.erase s).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hsS
      have h1 : f s ≤ f a := ih (S.erase s).card hcard (S.erase s) has.le
        (hcont.mono (Set.Icc_subset_Icc le_rfl hsb.le))
        (fun t ht htS => hderiv t ⟨ht.1, ht.2.trans hsb⟩ fun hmem =>
          htS (Finset.mem_erase.mpr ⟨ht.2.ne, hmem⟩)) rfl
      have h2 : f b ≤ f s := ih (S.erase s).card hcard (S.erase s) hsb.le
        (hcont.mono (Set.Icc_subset_Icc has.le le_rfl))
        (fun t ht htS => hderiv t ⟨has.trans ht.1, ht.2⟩ fun hmem =>
          htS (Finset.mem_erase.mpr ⟨ht.1.ne', hmem⟩)) rfl
      exact h2.trans h1
    · push_neg at hex
      have hanti : AntitoneOn f (Set.Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
          (fun t ht => by
            rw [interior_Icc] at ht
            have htS : t ∉ S := fun hm => not_le_of_gt ht.2 (hex t hm ht.1)
            exact (hderiv t ht htS).choose_spec.1.differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have htS : t ∉ S := fun hm => not_le_of_gt ht.2 (hex t hm ht.1)
            rcases (hderiv t ht htS).choose_spec with ⟨hd, hle⟩
            rwa [hd.deriv])
      exact hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- Exact exponential decay on `[a, b]` when a continuous function satisfies `f' = -c f`
outside a finite set `S : Finset ℝ` of kink times. -/
lemma exp_decay_Icc_of_hasDerivAt_except_finset {f : ℝ → ℝ} {c : ℝ} (S : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, t ∉ S → HasDerivAt f (-c * f t) t) :
    f b = Real.exp (-c * (b - a)) * f a := by
  let h : ℝ → ℝ := fun s => Real.exp (c * (s - a)) * f s
  have hcont_h : ContinuousOn h (Set.Icc a b) :=
    (Continuous.continuousOn (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).mul hcont
  have hderiv_h : ∀ t ∈ Set.Ioo a b, t ∉ S → HasDerivAt h 0 t := fun t ht htS => by
    have he : HasDerivAt (fun s => Real.exp (c * (s - a))) (Real.exp (c * (t - a)) * c) t :=
      (((hasDerivAt_id t).sub_const a).const_mul c).exp.congr_deriv (by dsimp only [id_eq]; ring)
    exact (he.mul (hderiv t ht htS)).congr_deriv (by ring)
  have hle1 : h b ≤ h a :=
    le_of_hasDerivAt_nonpos_except_finset S hab hcont_h fun t ht htS =>
      ⟨0, hderiv_h t ht htS, le_rfl⟩
  have hle2 : -h b ≤ -h a :=
    le_of_hasDerivAt_nonpos_except_finset (f := fun s => -h s) S hab hcont_h.neg fun t ht htS =>
      ⟨0, (hderiv_h t ht htS).neg.congr_deriv neg_zero, le_rfl⟩
  have heq : h b = h a := le_antisymm hle1 (by linarith)
  dsimp only [h] at heq
  rw [sub_self, mul_zero, Real.exp_zero, one_mul] at heq
  have hinv := congrArg (fun x => Real.exp (-c * (b - a)) * x) heq
  simp only at hinv
  rw [← mul_assoc, ← Real.exp_add, show -c * (b - a) + c * (b - a) = 0 by ring,
    Real.exp_zero, one_mul] at hinv
  exact hinv

/-! ### 2. Coercive Regularized-MSE Dissipation & Weight Bounds -/

/-- **M36 Lemma 1 (Exact Regularized-MSE Subgradient Dissipation)**:
Along any point `t` where `a, W` obey regularized-MSE gradient flow with negative residual costate
`u_α = -(f_α - y_α)` and subgradient `g` satisfying `d/dt σ(z_{jα}) = g_{jα} ż_{jα}` (which holds
for any differentiable `σ`, and for ReLU on every open interval away from `z_{jα} = 0`),
`d/dt L_λ(a(t), W(t)) = -‖ȧ(t)‖₂² - ‖Ẇ(t)‖_F² ≤ 0`. -/
theorem regMSE_hasDerivAt_dissipation_subgrad {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : Fin m → Fin N → ℝ} {t : ℝ}
    (ha : ∀ j, HasDerivAt (fun s => a s j)
      (-lam * a t j + ∑ α : Fin N, (y α - nlEval σ (a t) (W t) X α) *
        σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ j k, HasDerivAt (fun s => W s j k)
      (-lam * W t j k +
        nlHorizWG (a t) X g (fun α => y α - nlEval σ (a t) (W t) X α) j k) t)
    (hσz : ∀ j α, HasDerivAt (fun s => σ (nlPreAct (W s) X j α))
      (g j α * ∑ k : Fin d,
        (-lam * W t j k +
          nlHorizWG (a t) X g (fun β => y β - nlEval σ (a t) (W t) X β) j k) * X k α) t) :
    let u : Fin N → ℝ := fun α => y α - nlEval σ (a t) (W t) X α
    let adot : Fin m → ℝ := fun j =>
      -lam * a t j + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j α)
    let Wdot : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => -lam * W t j k + nlHorizWG (a t) X g u j k
    HasDerivAt (fun s => regMSE σ lam X y (a s) (W s))
      (-(∑ j : Fin m, adot j ^ 2) - frobNorm Wdot ^ 2) t := by
  intro u adot Wdot
  have hf : ∀ α : Fin N, HasDerivAt (fun s => nlEval σ (a s) (W s) X α)
      (∑ j : Fin m, (adot j * σ (nlPreAct (W t) X j α) +
        a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α))) t := fun α =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (ha j).mul (hσz j α)
  have hmse : HasDerivAt
      (fun s => (1 / 2 : ℝ) * ∑ α : Fin N, (nlEval σ (a s) (W s) X α - y α) ^ 2)
      (∑ α : Fin N, (nlEval σ (a t) (W t) X α - y α) *
        ∑ j : Fin m, (adot j * σ (nlPreAct (W t) X j α) +
          a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α))) t := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun α _ =>
      (((hf α).sub_const (y α)).pow 2).congr_deriv (by dsimp only)
    exact (hsum.const_mul (1 / 2 : ℝ)).congr_deriv (by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring)
  have hwd_a : HasDerivAt (fun s => ∑ j : Fin m, a s j ^ 2)
      (∑ j : Fin m, 2 * a t j * adot j) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((ha j).pow 2).congr_deriv (by ring)
  have hwd_W : HasDerivAt (fun s => frobNorm (W s) ^ 2)
      (∑ j : Fin m, ∑ k : Fin d, 2 * W t j k * Wdot j k) t := by
    have hfun : (fun s => frobNorm (W s) ^ 2) =
        fun s => ∑ j : Fin m, ∑ k : Fin d, W s j k ^ 2 := by
      ext s; exact M31.frobNorm_sq_eq_sum (W s)
    rw [hfun]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((hW j k).pow 2).congr_deriv (by dsimp only [Wdot]; simp only [Matrix.of_apply]; ring)
  have hreg : HasDerivAt (fun s => (lam / 2) * ((∑ j : Fin m, a s j ^ 2) + frobNorm (W s) ^ 2))
      (lam * (∑ j : Fin m, a t j * adot j) +
        lam * (∑ j : Fin m, ∑ k : Fin d, W t j k * Wdot j k)) t :=
    ((hwd_a.add hwd_W).const_mul (lam / 2)).congr_deriv (by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring)
  refine (hmse.add hreg).congr_deriv ?_
  have hpartA : ∑ α : Fin N, (-u α) * ∑ j : Fin m, adot j * σ (nlPreAct (W t) X j α) =
      -(∑ j : Fin m, adot j * ∑ α : Fin N, u α * σ (nlPreAct (W t) X j α)) := by
    calc ∑ α : Fin N, (-u α) * ∑ j : Fin m, adot j * σ (nlPreAct (W t) X j α)
        = ∑ α : Fin N, ∑ j : Fin m, -(adot j * (u α * σ (nlPreAct (W t) X j α))) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin m, ∑ α : Fin N, -(adot j * (u α * σ (nlPreAct (W t) X j α))) :=
          Finset.sum_comm
      _ = -(∑ j : Fin m, adot j * ∑ α : Fin N, u α * σ (nlPreAct (W t) X j α)) := by
          simp_rw [Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hpartW : ∑ α : Fin N, (-u α) *
        ∑ j : Fin m, a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α) =
      -(∑ j : Fin m, ∑ k : Fin d, Wdot j k * nlHorizWG (a t) X g u j k) := by
    calc ∑ α : Fin N, (-u α) *
            ∑ j : Fin m, a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α)
        = ∑ α : Fin N, ∑ j : Fin m, ∑ k : Fin d,
            -(Wdot j k * (a t j * (u α * g j α * X k α))) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin m, ∑ α : Fin N, ∑ k : Fin d,
            -(Wdot j k * (a t j * (u α * g j α * X k α))) := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin d, ∑ α : Fin N,
            -(Wdot j k * (a t j * (u α * g j α * X k α))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = -(∑ j : Fin m, ∑ k : Fin d, Wdot j k * nlHorizWG (a t) X g u j k) := by
          simp_rw [Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [nlHorizWG, Finset.mul_sum]
  have hmse_split : ∑ α : Fin N, (nlEval σ (a t) (W t) X α - y α) *
        ∑ j : Fin m, (adot j * σ (nlPreAct (W t) X j α) +
          a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α)) =
      (∑ α : Fin N, (-u α) * ∑ j : Fin m, adot j * σ (nlPreAct (W t) X j α)) +
      (∑ α : Fin N, (-u α) * ∑ j : Fin m, a t j * (g j α * ∑ k : Fin d, Wdot j k * X k α)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_add_distrib, ← mul_add]; dsimp only [u]; ring
  have hA_comb : -(∑ j : Fin m, adot j * ∑ α : Fin N, u α * σ (nlPreAct (W t) X j α)) +
      lam * ∑ j : Fin m, a t j * adot j = -(∑ j : Fin m, adot j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [adot]; ring
  have hW_comb : -(∑ j : Fin m, ∑ k : Fin d, Wdot j k * nlHorizWG (a t) X g u j k) +
      lam * ∑ j : Fin m, ∑ k : Fin d, W t j k * Wdot j k = -frobNorm Wdot ^ 2 := by
    rw [M31.frobNorm_sq_eq_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Wdot]; simp only [Matrix.of_apply]; ring
  rw [hmse_split, hpartA, hpartW]
  linarith [hA_comb, hW_comb]

/-- **M36 Theorem 1 (Piecewise Regularized-MSE Energy Monotonicity Across Finite Kink Sets)**:
For any continuous trajectory `(a, W)` on `[t₀, t₁]` satisfying the regularized-MSE flow outside
a finite set `S : Finset ℝ` of kink times (e.g., ReLU kink crossings), `L_λ(t₁) ≤ L_λ(t₀)`. -/
theorem regMSE_piecewise_nonincreasing {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁)
    (hσ_cont : Continuous σ)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, (y α - nlEval σ (a t) (W t) X α) *
          σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k)
        (-lam * W t j k +
          nlHorizWG (a t) X (g t) (fun α => y α - nlEval σ (a t) (W t) X α) j k) t)
    (hσz : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j α,
      HasDerivAt (fun s => σ (nlPreAct (W s) X j α))
        (g t j α * ∑ k : Fin d,
          (-lam * W t j k +
            nlHorizWG (a t) X (g t) (fun β => y β - nlEval σ (a t) (W t) X β) j k) * X k α) t) :
    regMSE σ lam X y (a t₁) (W t₁) ≤ regMSE σ lam X y (a t₀) (W t₀) := by
  have hpre_cont : ∀ j α, ContinuousOn (fun s => nlPreAct (W s) X j α) (Set.Icc t₀ t₁) :=
    fun j α => continuousOn_finset_sum Finset.univ fun k _ => (hW_cont j k).mul continuousOn_const
  have heval_cont : ∀ α, ContinuousOn (fun s => nlEval σ (a s) (W s) X α) (Set.Icc t₀ t₁) :=
    fun α => continuousOn_finset_sum Finset.univ fun j _ =>
      (ha_cont j).mul (hσ_cont.comp_continuousOn (hpre_cont j α))
  have hmse_cont : ContinuousOn
      (fun s => (1 / 2 : ℝ) * ∑ α : Fin N, (nlEval σ (a s) (W s) X α - y α) ^ 2)
      (Set.Icc t₀ t₁) :=
    continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun α _ =>
      ((heval_cont α).sub continuousOn_const).pow 2)
  have hfrob_cont : ContinuousOn (fun s => frobNorm (W s) ^ 2) (Set.Icc t₀ t₁) := by
    have hfun : (fun s => frobNorm (W s) ^ 2) =
        fun s => ∑ j : Fin m, ∑ k : Fin d, W s j k ^ 2 := by
      ext s; exact M31.frobNorm_sq_eq_sum (W s)
    rw [hfun]
    exact continuousOn_finset_sum Finset.univ fun j _ =>
      continuousOn_finset_sum Finset.univ fun k _ => (hW_cont j k).pow 2
  have hcont : ContinuousOn (fun s => regMSE σ lam X y (a s) (W s)) (Set.Icc t₀ t₁) :=
    hmse_cont.add (continuousOn_const.mul
      ((continuousOn_finset_sum Finset.univ fun j _ => (ha_cont j).pow 2).add hfrob_cont))
  refine le_of_hasDerivAt_nonpos_except_finset S ht hcont fun t ht' htS => ?_
  refine ⟨_, regMSE_hasDerivAt_dissipation_subgrad σ lam X y (ha t ht' htS) (hW t ht' htS)
    (hσz t ht' htS), ?_⟩
  have h1 : 0 ≤ ∑ j : Fin m,
      (-lam * a t j + ∑ α : Fin N, (y α - nlEval σ (a t) (W t) X α) *
        σ (nlPreAct (W t) X j α)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ frobNorm
      (Matrix.of fun j k => -lam * W t j k +
        nlHorizWG (a t) X (g t) (fun α => y α - nlEval σ (a t) (W t) X α) j k) ^ 2 := sq_nonneg _
  linarith

/-- **M36 Theorem 2 (Coercivity-Derived Weight, Active-Mask & Pre-Activation Bounds)**:
For ANY `λ > 0`, `L_λ(a, W) ≤ E₀` automatically enforces all four bounds with
`B = √(2 E₀ / λ)` — directly discharging `M31.mixed_active_dead_nfa_exp_decay`'s `hbound` AND
`M31.smooth_nfa_agop_frob_bound`'s `Z_max` without assuming any weight bound! -/
theorem regMSE_coercive_weight_bounds {m d N : ℕ} (σ : ℝ → ℝ) {lam E₀ : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (hE : regMSE σ lam X y a W ≤ E₀) :
    let B : ℝ := Real.sqrt (2 * E₀ / lam)
    (∑ j : Fin m, a j ^ 2) ≤ 2 * E₀ / lam ∧
    frobNorm W ^ 2 ≤ 2 * E₀ / lam ∧
    (∀ mask : Fin m → Bool,
      frobNorm (Matrix.of fun j k => if mask j then W j k else 0) ≤ B) ∧
    (∀ j α, |nlPreAct W X j α| ≤ B * Real.sqrt (∑ k : Fin d, X k α ^ 2)) := by
  intro B
  have hmse_nn : 0 ≤ (1 / 2 : ℝ) * ∑ α : Fin N, (nlEval σ a W X α - y α) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_le : (∑ j : Fin m, a j ^ 2) + frobNorm W ^ 2 ≤ 2 * E₀ / lam := by
    unfold regMSE at hE
    rw [le_div_iff₀ hlam]
    linarith
  have ha_nn : 0 ≤ ∑ j : Fin m, a j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_nn : 0 ≤ frobNorm W ^ 2 := sq_nonneg _
  have ha_le : ∑ j : Fin m, a j ^ 2 ≤ 2 * E₀ / lam := by linarith
  have hW_sq_le : frobNorm W ^ 2 ≤ 2 * E₀ / lam := by linarith
  have hE_div_nn : 0 ≤ 2 * E₀ / lam := le_trans hW_nn hW_sq_le
  refine ⟨ha_le, hW_sq_le, ?_, ?_⟩
  · intro mask
    have hmask_sq : frobNorm (Matrix.of fun j k => if mask j then W j k else 0) ^ 2 ≤
        2 * E₀ / lam := by
      refine le_trans ?_ hW_sq_le
      rw [M31.frobNorm_sq_eq_sum, M31.frobNorm_sq_eq_sum]
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      simp only [Matrix.of_apply]
      cases mask j <;> simp [sq_nonneg]
    have hsr := Real.sqrt_le_sqrt hmask_sq
    rwa [Real.sqrt_sq (M31.frobNorm_nonneg _)] at hsr
  · intro j α
    have hrow_sq : ∑ k : Fin d, W j k ^ 2 ≤ 2 * E₀ / lam := by
      refine le_trans ?_ hW_sq_le
      rw [M31.frobNorm_sq_eq_sum]
      exact Finset.single_le_sum (f := fun j' => ∑ k : Fin d, W j' k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hcs : nlPreAct W X j α ^ 2 ≤
        (∑ k : Fin d, W j k ^ 2) * (∑ k : Fin d, X k α ^ 2) := by
      unfold nlPreAct; simp only [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => W j k) (fun k => X k α)
    have hsq : nlPreAct W X j α ^ 2 ≤ (2 * E₀ / lam) * (∑ k : Fin d, X k α ^ 2) :=
      le_trans hcs (mul_le_mul_of_nonneg_right hrow_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hE_div_nn] at hsr

/-- **M36 Corollary 1 (Coercive Smooth-`C²` NFA Defect Bound)**:
Chains `regMSE_coercive_weight_bounds` directly into `M31.smooth_nfa_agop_frob_bound`, eliminating
all externally assumed `‖W‖_F`, `‖a‖₂`, and `Z_max` bounds in favor of `E₀ = L_λ(0)`, `λ`, and
`X_max ≥ ‖x_α‖₂`. -/
theorem coercive_smooth_nfa_agop_frob_bound {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    {lam E₀ L₁ L₂ X_max : ℝ} (hlam : 0 < lam) (hX : 0 ≤ X_max)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (hE : regMSE σ lam X y a W ≤ E₀)
    (hσ' : Differentiable ℝ (deriv σ))
    (h0 : deriv σ 0 = 1)
    (hb1 : ∀ ξ : ℝ, |deriv σ ξ| ≤ L₁)
    (hb2 : ∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂)
    (hXmax : ∀ α : Fin N, Real.sqrt (∑ k : Fin d, X k α ^ 2) ≤ X_max) :
    let B2 : ℝ := 2 * E₀ / lam
    frobNorm (featGram W * featGram W - nlAGOP σ a W X) ≤
      B2 * (frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * (Real.sqrt B2 * X_max) * B2) := by
  intro B2
  have hc := regMSE_coercive_weight_bounds σ hlam X y a W hE
  have hB_nn : 0 ≤ Real.sqrt B2 := Real.sqrt_nonneg _
  have hL₂_nn : 0 ≤ L₂ := le_trans (abs_nonneg _) (hb2 0)
  have hL₁_nn : 0 ≤ L₁ := le_trans (abs_nonneg _) (hb1 0)
  have hz : ∀ j α, |nlPreAct W X j α| ≤ Real.sqrt B2 * X_max := fun j α =>
    le_trans (hc.2.2.2 j α) (mul_le_mul_of_nonneg_left (hXmax α) hB_nn)
  have hsm := M31.smooth_nfa_agop_frob_bound hN σ a W X (mul_nonneg hB_nn hX) hσ' h0 hb1 hb2 hz
  have hinner : frobNorm (nlImbalance a W) +
        2 * L₁ * L₂ * (Real.sqrt B2 * X_max) * ∑ j : Fin m, a j ^ 2 ≤
      frobNorm (nlImbalance a W) + 2 * L₁ * L₂ * (Real.sqrt B2 * X_max) * B2 := by
    have hcoeff : 0 ≤ 2 * L₁ * L₂ * (Real.sqrt B2 * X_max) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL₁_nn) hL₂_nn) (mul_nonneg hB_nn hX)
    linarith [mul_le_mul_of_nonneg_left hc.1 hcoeff]
  have hinner_nn : 0 ≤ frobNorm (nlImbalance a W) +
      2 * L₁ * L₂ * (Real.sqrt B2 * X_max) * B2 :=
    add_nonneg (M31.frobNorm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL₁_nn) hL₂_nn)
        (mul_nonneg hB_nn hX)) (le_trans (sq_nonneg _) hc.2.1))
  exact le_trans hsm (mul_le_mul hc.2.1 hinner
    (add_nonneg (M31.frobNorm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL₁_nn) hL₂_nn)
        (mul_nonneg hB_nn hX)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    (le_trans (sq_nonneg _) hc.2.1))

/-! ### 3. Cross-Pattern Imbalance ODE, Piecewise Balance & Dead-Neuron Trapping -/

/-- **M36 Theorem 3 (Exact Cross-Pattern Imbalance Master ODE)**:
For ANY 1-homogeneous activation/subgradient pair satisfying `σ(z_{jα}) = z_{jα} * g_{jα}`
(including ReLU at ALL points, even `z = 0` for any `g(0) ∈ [0, 1]`!), the imbalance matrix obeys:
`Ċ_{j₁ j₂} = -2 λ C_{j₁ j₂} + ∑_α u_α (g_{j₁ α} - g_{j₂ α}) (a_{j₁} z_{j₂ α} - a_{j₂} z_{j₁ α})`.
Consequently, diagonal balance (`j₁ = j₂`) and any shared-pattern pair (`g_{j₁ α} = g_{j₂ α}`)
have **zero** cross-pattern forcing, while mismatched ReLU patterns generate off-diagonal defect! -/
theorem imbalance_cross_pattern_hasDerivAt {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : Fin m → Fin N → ℝ} {u : Fin N → ℝ} {t : ℝ} {j₁ j₂ : Fin m}
    (hhom₁ : ∀ α : Fin N, σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α * g j₁ α)
    (hhom₂ : ∀ α : Fin N, σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α * g j₂ α)
    (ha₁ : HasDerivAt (fun s => a s j₁)
      (-lam * a t j₁ + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j₁ α)) t)
    (ha₂ : HasDerivAt (fun s => a s j₂)
      (-lam * a t j₂ + ∑ α : Fin N, u α * σ (nlPreAct (W t) X j₂ α)) t)
    (hW₁ : ∀ k, HasDerivAt (fun s => W s j₁ k)
      (-lam * W t j₁ k + nlHorizWG (a t) X g u j₁ k) t)
    (hW₂ : ∀ k, HasDerivAt (fun s => W s j₂ k)
      (-lam * W t j₂ k + nlHorizWG (a t) X g u j₂ k) t) :
    HasDerivAt (fun s => nlImbalance (a s) (W s) j₁ j₂)
      (-(2 * lam) * nlImbalance (a t) (W t) j₁ j₂ +
        ∑ α : Fin N, u α * (g j₁ α - g j₂ α) *
          (a t j₁ * nlPreAct (W t) X j₂ α - a t j₂ * nlPreAct (W t) X j₁ α)) t := by
  have hWW : HasDerivAt (fun s => ∑ k : Fin d, W s j₁ k * W s j₂ k)
      (∑ k : Fin d, ((-lam * W t j₁ k + nlHorizWG (a t) X g u j₁ k) * W t j₂ k +
        W t j₁ k * (-lam * W t j₂ k + nlHorizWG (a t) X g u j₂ k))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW₁ k).mul (hW₂ k)
  have haa := ha₁.mul ha₂
  have hfun : ((fun s => ∑ k : Fin d, W s j₁ k * W s j₂ k) - (fun s => a s j₁) * fun s => a s j₂) =
      fun s => nlImbalance (a s) (W s) j₁ j₂ := by
    ext s; simp [nlImbalance, Matrix.mul_apply, Matrix.transpose_apply]
  have hd := hWW.sub haa
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have h1 : ∑ k : Fin d, nlHorizWG (a t) X g u j₁ k * W t j₂ k =
      ∑ α : Fin N, u α * a t j₁ * g j₁ α * nlPreAct (W t) X j₂ α := by
    simp only [nlHorizWG]
    calc ∑ k : Fin d, (a t j₁ * ∑ α : Fin N, u α * g j₁ α * X k α) * W t j₂ k
        = ∑ k : Fin d, ∑ α : Fin N, u α * a t j₁ * g j₁ α * (W t j₂ k * X k α) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin N, ∑ k : Fin d, u α * a t j₁ * g j₁ α * (W t j₂ k * X k α) := Finset.sum_comm
      _ = ∑ α : Fin N, u α * a t j₁ * g j₁ α * nlPreAct (W t) X j₂ α := by
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∑ k : Fin d, W t j₁ k * nlHorizWG (a t) X g u j₂ k =
      ∑ α : Fin N, u α * a t j₂ * g j₂ α * nlPreAct (W t) X j₁ α := by
    simp only [nlHorizWG]
    calc ∑ k : Fin d, W t j₁ k * (a t j₂ * ∑ α : Fin N, u α * g j₂ α * X k α)
        = ∑ k : Fin d, ∑ α : Fin N, u α * a t j₂ * g j₂ α * (W t j₁ k * X k α) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin N, ∑ k : Fin d, u α * a t j₂ * g j₂ α * (W t j₁ k * X k α) := Finset.sum_comm
      _ = ∑ α : Fin N, u α * a t j₂ * g j₂ α * nlPreAct (W t) X j₁ α := by
          refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
  have hsplit : ∑ k : Fin d, ((-lam * W t j₁ k + nlHorizWG (a t) X g u j₁ k) * W t j₂ k +
        W t j₁ k * (-lam * W t j₂ k + nlHorizWG (a t) X g u j₂ k)) =
      -(2 * lam) * (∑ k : Fin d, W t j₁ k * W t j₂ k) +
        (∑ k : Fin d, nlHorizWG (a t) X g u j₁ k * W t j₂ k) +
        (∑ k : Fin d, W t j₁ k * nlHorizWG (a t) X g u j₂ k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, h1, h2]
  have hcross :
      (∑ α : Fin N, u α * a t j₁ * g j₁ α * nlPreAct (W t) X j₂ α) +
      (∑ α : Fin N, u α * a t j₂ * g j₂ α * nlPreAct (W t) X j₁ α) -
      ((∑ α : Fin N, u α * σ (nlPreAct (W t) X j₁ α)) * a t j₂ +
        a t j₁ * ∑ α : Fin N, u α * σ (nlPreAct (W t) X j₂ α)) =
      ∑ α : Fin N, u α * (g j₁ α - g j₂ α) *
        (a t j₁ * nlPreAct (W t) X j₂ α - a t j₂ * nlPreAct (W t) X j₁ α) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hhom₁ α, hhom₂ α]; ring
  simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  linarith [hcross]

/-- **M36 Corollary 2 (Shared-Pattern Imbalance Decay)**:
Generalizes `M31.active_cone_imbalance_wd_decay` from all-active (`g ≡ 1`) to ANY shared binary
or real activation pattern `g_{j₁ α} = g_{j₂ α}` on `(t₀, t₁) \ S` (even across finite kinks). -/
theorem shared_pattern_imbalance_wd_decay_Icc {m d N : ℕ} (σ : ℝ → ℝ) (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j₁ j₂ : Fin m} (ht : t₀ ≤ t₁)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hhom₁ : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      σ (nlPreAct (W t) X j₁ α) = nlPreAct (W t) X j₁ α * g t j₁ α)
    (hhom₂ : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      σ (nlPreAct (W t) X j₂ α) = nlPreAct (W t) X j₂ α * g t j₂ α)
    (hshare : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α, g t j₁ α = g t j₂ α)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * σ (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    nlImbalance (a t₁) (W t₁) j₁ j₂ =
      Real.exp (-(2 * lam) * (t₁ - t₀)) * nlImbalance (a t₀) (W t₀) j₁ j₂ := by
  have hcont : ContinuousOn (fun s => nlImbalance (a s) (W s) j₁ j₂) (Set.Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun s => ∑ k : Fin d, W s j₁ k * W s j₂ k) (Set.Icc t₀ t₁) :=
      continuousOn_finset_sum Finset.univ fun k _ => (hW_cont j₁ k).mul (hW_cont j₂ k)
    simpa [nlImbalance, Matrix.mul_apply, Matrix.transpose_apply] using
      h1.sub ((ha_cont j₁).mul (ha_cont j₂))
  refine exp_decay_Icc_of_hasDerivAt_except_finset S ht hcont fun t ht' htS => ?_
  have hd := imbalance_cross_pattern_hasDerivAt σ lam X
    (hhom₁ t ht' htS) (hhom₂ t ht' htS)
    (ha t ht' htS j₁) (ha t ht' htS j₂) (hW t ht' htS j₁) (hW t ht' htS j₂)
  refine hd.congr_deriv ?_
  have hzero : ∑ α : Fin N, u t α * (g t j₁ α - g t j₂ α) *
      (a t j₁ * nlPreAct (W t) X j₂ α - a t j₂ * nlPreAct (W t) X j₁ α) = 0 :=
    Finset.sum_eq_zero fun α _ => by rw [hshare t ht' htS α]; ring
  rw [hzero, add_zero]

/-- **M36 Corollary 3 (ReLU Diagonal Balance Decay Across Arbitrarily Many Kink Crossings)**:
For ANY ReLU subgradient flow (`relu z = z * g` with `g(z) = 1` on `z > 0`, `0` on `z < 0`, any
`g(0) ∈ [0, 1]` at kinks!), every neuron's diagonal balance `‖w_j(t)‖² - a_j(t)²` decays as
`e^{-2λt}` across ANY finite set `S` of kink crossings! -/
theorem relu_diagonal_balance_decay_across_kinks {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j : Fin m} (ht : t₀ ≤ t₁)
    (ha_cont : ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hrelu_g : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      relu (nlPreAct (W t) X j α) = nlPreAct (W t) X j α * g t j α)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S →
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    nlImbalance (a t₁) (W t₁) j j =
      Real.exp (-(2 * lam) * (t₁ - t₀)) * nlImbalance (a t₀) (W t₀) j j := by
  have hcont : ContinuousOn (fun s => nlImbalance (a s) (W s) j j) (Set.Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun s => ∑ k : Fin d, W s j k * W s j k) (Set.Icc t₀ t₁) :=
      continuousOn_finset_sum Finset.univ fun k _ => (hW_cont k).mul (hW_cont k)
    simpa [nlImbalance, Matrix.mul_apply, Matrix.transpose_apply] using
      h1.sub (ha_cont.mul ha_cont)
  refine exp_decay_Icc_of_hasDerivAt_except_finset S ht hcont fun t ht' htS => ?_
  have hd := imbalance_cross_pattern_hasDerivAt relu lam X
    (hrelu_g t ht' htS) (hrelu_g t ht' htS)
    (ha t ht' htS) (ha t ht' htS) (hW t ht' htS) (hW t ht' htS)
  exact hd.congr_deriv (by simp)

/-- **M36 Theorem 4 (Permanent Dead-Neuron Trapping Lemma for ReLU)**:
For ANY `lam : ℝ` (even `lam = 0`!), if neuron `j` has strictly negative pre-activations on all
samples at `t₀` (`∀ α, z_{jα}(t₀) < 0`), then along ANY continuous piecewise-C¹ ReLU flow on
`[t₀, t₁]` (with `g = 0` on `z < 0`), neuron `j` is **permanently trapped strictly dead** on
`[t₀, t₁]` and decays identically as `e^{-λ(t - t₀)}`. -/
theorem dead_neuron_trapping_relu {m d N : ℕ} (lam : ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {u : ℝ → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    {j : Fin m} (_ht : t₀ ≤ t₁)
    (hinit : ∀ α : Fin N, nlPreAct (W t₀) X j α < 0)
    (ha_cont : ContinuousOn (fun s => a s j) (Set.Icc t₀ t₁))
    (hW_cont : ∀ k, ContinuousOn (fun s => W s j k) (Set.Icc t₀ t₁))
    (hg_neg : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ α,
      nlPreAct (W t) X j α < 0 → g t j α = 0)
    (ha : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S →
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, u t α * relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo t₀ t₁, t ∉ S → ∀ k,
      HasDerivAt (fun s => W s j k) (-lam * W t j k + nlHorizWG (a t) X (g t) (u t) j k) t) :
    ∀ t ∈ Set.Icc t₀ t₁,
      (∀ α : Fin N, nlPreAct (W t) X j α < 0) ∧
      a t j = Real.exp (-lam * (t - t₀)) * a t₀ j ∧
      (∀ k : Fin d, W t j k = Real.exp (-lam * (t - t₀)) * W t₀ j k) := by
  have hpre_cont : ∀ α, ContinuousOn (fun s => nlPreAct (W s) X j α) (Set.Icc t₀ t₁) :=
    fun α => continuousOn_finset_sum Finset.univ fun k _ => (hW_cont k).mul continuousOn_const
  let B : Set ℝ := {t ∈ Set.Icc t₀ t₁ | ∃ α : Fin N, 0 ≤ nlPreAct (W t) X j α}
  have hB_closed : IsClosed B := by
    have hBeq : B = ⋃ α : Fin N, (Set.Icc t₀ t₁ ∩ (fun t => nlPreAct (W t) X j α) ⁻¹' Set.Ici 0) := by
      ext t; simp [B]
    rw [hBeq]
    exact isClosed_iUnion_of_finite fun α =>
      (hpre_cont α).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hB_empty : B = ∅ := by
    by_contra hne
    have hne' : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hbdd : BddBelow B := ⟨t₀, fun _ h => h.1.1⟩
    let te : ℝ := sInf B
    have hte_mem : te ∈ B := hB_closed.csInf_mem hne' hbdd
    have hte_gt : t₀ < te := by
      refine lt_of_le_of_ne hte_mem.1.1 ?_
      intro heq
      rcases hte_mem.2 with ⟨α₀, hα₀⟩
      linarith [hinit α₀, heq ▸ hα₀]
    have hneg_lt : ∀ s ∈ Set.Ioo t₀ te, ∀ α, nlPreAct (W s) X j α < 0 := fun s hs α => by
      by_contra hge
      push_neg at hge
      have hsB : s ∈ B := ⟨⟨hs.1.le, hs.2.le.trans hte_mem.1.2⟩, ⟨α, hge⟩⟩
      exact not_le_of_gt hs.2 (csInf_le hbdd hsB)
    have hW_te : ∀ k, W te j k = Real.exp (-lam * (te - t₀)) * W t₀ j k := fun k =>
      exp_decay_Icc_of_hasDerivAt_except_finset S hte_gt.le
        ((hW_cont k).mono (Set.Icc_subset_Icc le_rfl hte_mem.1.2))
        fun s hs hsS => by
          have hs' : s ∈ Set.Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 hte_mem.1.2⟩
          refine (hW s hs' hsS k).congr_deriv ?_
          have hdz : nlHorizWG (a s) X (g s) (u s) j k = 0 := by
            unfold nlHorizWG
            simp [fun α => hg_neg s hs' hsS α (hneg_lt s hs α)]
          rw [hdz, add_zero]
    rcases hte_mem.2 with ⟨α₀, hα₀⟩
    have hpre_eq : nlPreAct (W te) X j α₀ =
        Real.exp (-lam * (te - t₀)) * nlPreAct (W t₀) X j α₀ := by
      simp only [nlPreAct, Matrix.mul_apply, hW_te, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hlt : nlPreAct (W te) X j α₀ < 0 := by
      rw [hpre_eq]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hinit α₀)
    linarith
  have hall_neg : ∀ t ∈ Set.Icc t₀ t₁, ∀ α, nlPreAct (W t) X j α < 0 := fun t ht' α => by
    by_contra hge
    push_neg at hge
    have hmem : t ∈ B := ⟨ht', ⟨α, hge⟩⟩
    rw [hB_empty] at hmem
    exact hmem
  intro t ht'
  refine ⟨hall_neg t ht', ?_, ?_⟩
  · exact exp_decay_Icc_of_hasDerivAt_except_finset S ht'.1
      (ha_cont.mono (Set.Icc_subset_Icc le_rfl ht'.2))
      fun s hs hsS => by
        have hs' : s ∈ Set.Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht'.2⟩
        refine (ha s hs' hsS).congr_deriv ?_
        have hzero : ∑ α : Fin N, u s α * relu (nlPreAct (W s) X j α) = 0 :=
          Finset.sum_eq_zero fun α _ => by
            rw [relu, max_eq_right (hall_neg s ⟨hs'.1.le, hs'.2.le⟩ α).le, mul_zero]
        rw [hzero, add_zero]
  · intro k
    exact exp_decay_Icc_of_hasDerivAt_except_finset S ht'.1
      ((hW_cont k).mono (Set.Icc_subset_Icc le_rfl ht'.2))
      fun s hs hsS => by
        have hs' : s ∈ Set.Ioo t₀ t₁ := ⟨hs.1, lt_of_lt_of_le hs.2 ht'.2⟩
        refine (hW s hs' hsS k).congr_deriv ?_
        have hdz : nlHorizWG (a s) X (g s) (u s) j k = 0 := by
          unfold nlHorizWG
          simp [fun α => hg_neg s hs' hsS α (hall_neg s ⟨hs'.1.le, hs'.2.le⟩ α)]
        rw [hdz, add_zero]

/-! ### 4. Coercive Post-Crossing Mixed Active + Dead ReLU NFA Decay -/

/-- **M36 Theorem 5 (Coercive Post-Crossing Mixed Active + Dead ReLU NFA Decay)**:
Discharges **both** external assumptions of `M31.mixed_active_dead_nfa_exp_decay`
(`hbound : ‖W_A(t)‖_F ≤ B` AND `∀ t ≥ t_*, dead`):
Starting from `t = 0` across ANY finite set `S` of ReLU kink crossings during `[0, t₁]`, once at
time `t_* ∈ [0, t₁]` every neuron is partitioned into `isActive j = true` (strictly positive on
all samples for `t ∈ (t_*, t₁) \ S`) or `isActive j = false` (strictly negative at `t_*`),
1. dead neurons are **automatically trapped dead** on `[t_*, t₁]`,
2. active weights are **automatically bounded** by `B = √(2 L_λ(0) / λ)` via coercivity,
3. the exact matrix factorization
   `M₁(t)² - AGOP(t) = e^{-2λ(t - t_*)} (W_A(t)ᵀ C_A(t_*) W_A(t) + G_A(t) G_{D,t_*} + G_{D,t_*} G_A(t) + e^{-2λ(t - t_*)} G_{D,t_*}²)`
   holds for ALL `t ∈ [t_*, t₁]`, AND
4. quantitative Frobenius decay holds with `B² = 2 L_λ(0) / λ`! -/
theorem coercive_post_crossing_mixed_nfa_decay {m d N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix (Fin d) (Fin N) ℝ) (y : Fin N → ℝ) (isActive : Fin m → Bool)
    {a : ℝ → Fin m → ℝ} {W : ℝ → Matrix (Fin m) (Fin d) ℝ}
    {g : ℝ → Fin m → Fin N → ℝ} {S : Finset ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁)
    (ha_cont : ∀ j, ContinuousOn (fun s => a s j) (Set.Icc 0 t₁))
    (hW_cont : ∀ j k, ContinuousOn (fun s => W s j k) (Set.Icc 0 t₁))
    (hg_pos : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      0 < nlPreAct (W t) X j α → g t j α = 1)
    (hg_neg : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      nlPreAct (W t) X j α < 0 → g t j α = 0)
    (ha : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j,
      HasDerivAt (fun s => a s j)
        (-lam * a t j + ∑ α : Fin N, (y α - nlEval relu (a t) (W t) X α) *
          relu (nlPreAct (W t) X j α)) t)
    (hW : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j k,
      HasDerivAt (fun s => W s j k)
        (-lam * W t j k +
          nlHorizWG (a t) X (g t) (fun α => y α - nlEval relu (a t) (W t) X α) j k) t)
    (hσz : ∀ t ∈ Set.Ioo 0 t₁, t ∉ S → ∀ j α,
      HasDerivAt (fun s => relu (nlPreAct (W s) X j α))
        (g t j α * ∑ k : Fin d,
          (-lam * W t j k +
            nlHorizWG (a t) X (g t) (fun β => y β - nlEval relu (a t) (W t) X β) j k) * X k α) t)
    (hact : ∀ j, isActive j = true → ∀ t ∈ Set.Icc t₀ t₁, ∀ α, 0 < nlPreAct (W t) X j α)
    (hdead_init : ∀ j, isActive j = false → ∀ α, nlPreAct (W t₀) X j α < 0) :
    let B2 : ℝ := 2 * regMSE relu lam X y (a 0) (W 0) / lam
    let W_A : ℝ → Matrix (Fin m) (Fin d) ℝ :=
      fun t => Matrix.of fun j k => if isActive j then W t j k else 0
    let W_D0 : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun j k => if isActive j then 0 else W t₀ j k
    let C_A0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun j₁ j₂ =>
        if isActive j₁ && isActive j₂ then nlImbalance (a t₀) (W t₀) j₁ j₂ else 0
    let G_D0 : Matrix (Fin d) (Fin d) ℝ := featGram W_D0
    (∀ t ∈ Set.Icc t₀ t₁,
      featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) X =
        Real.exp (-(2 * lam) * (t - t₀)) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * (t - t₀)) • (G_D0 * G_D0))) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) X) ≤
        Real.exp (-(2 * lam) * (t - t₀)) *
          (B2 * frobNorm C_A0 + 2 * B2 * frobNorm G_D0 + frobNorm G_D0 ^ 2)) := by
  intro B2 W_A W_D0 C_A0 G_D0
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrelu_cont : Continuous relu := continuous_id.max continuous_const
  have hdead_trap : ∀ j, isActive j = false → ∀ t ∈ Set.Icc t₀ t₁,
      (∀ α, nlPreAct (W t) X j α < 0) ∧
      a t j = Real.exp (-lam * (t - t₀)) * a t₀ j ∧
      (∀ k, W t j k = Real.exp (-lam * (t - t₀)) * W t₀ j k) := fun j hj =>
    dead_neuron_trapping_relu lam X ht₁ (hdead_init j hj)
      ((ha_cont j).mono (Set.Icc_subset_Icc ht₀ le_rfl))
      (fun k => (hW_cont j k).mono (Set.Icc_subset_Icc ht₀ le_rfl))
      (fun s hs hsS α hneg => hg_neg s ⟨lt_of_le_of_lt ht₀ hs.1, hs.2⟩ hsS j α hneg)
      (fun s hs hsS => ha s ⟨lt_of_le_of_lt ht₀ hs.1, hs.2⟩ hsS j)
      (fun s hs hsS k => hW s ⟨lt_of_le_of_lt ht₀ hs.1, hs.2⟩ hsS j k)
  have hE_le : ∀ t ∈ Set.Icc t₀ t₁,
      regMSE relu lam X y (a t) (W t) ≤ regMSE relu lam X y (a 0) (W 0) := fun t ht' =>
    regMSE_piecewise_nonincreasing relu lam X y (ht₀.trans ht'.1) hrelu_cont
      (fun j => (ha_cont j).mono (Set.Icc_subset_Icc le_rfl ht'.2))
      (fun j k => (hW_cont j k).mono (Set.Icc_subset_Icc le_rfl ht'.2))
      (fun s hs hsS j => ha s ⟨hs.1, lt_of_lt_of_le hs.2 ht'.2⟩ hsS j)
      (fun s hs hsS j k => hW s ⟨hs.1, lt_of_lt_of_le hs.2 ht'.2⟩ hsS j k)
      (fun s hs hsS j α => hσz s ⟨hs.1, lt_of_lt_of_le hs.2 ht'.2⟩ hsS j α)
  have hM1 : ∀ t ∈ Set.Icc t₀ t₁,
      featGram (W t) = featGram (W_A t) + Real.exp (-(2 * lam) * (t - t₀)) • G_D0 := by
    intro t ht'; ext k₁ k₂
    simp only [featGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, W_A, W_D0, G_D0, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : isActive j
    · have hd := (hdead_trap j h t ht').2.2
      rw [hd k₁, hd k₂]; simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      have he : Real.exp (-lam * (t - t₀)) * Real.exp (-lam * (t - t₀)) =
          Real.exp (-(2 * lam) * (t - t₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← he]; ring
    · simp
  have hexact : ∀ t ∈ Set.Icc t₀ t₁,
      featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) X =
        Real.exp (-(2 * lam) * (t - t₀)) •
          ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t) +
            Real.exp (-(2 * lam) * (t - t₀)) • (G_D0 * G_D0)) := by
    intro t ht'
    have hAGOP : nlAGOP relu (a t) (W t) X =
        featGram (W_A t) * featGram (W_A t) -
          Real.exp (-(2 * lam) * (t - t₀)) • ((W_A t)ᵀ * C_A0 * W_A t) := by
      rw [show nlAGOP relu (a t) (W t) X =
          featGram (W_A t) * featGram (W_A t) -
            (featGram (W_A t) * featGram (W_A t) - nlAGOP relu (a t) (W t) X) by abel]
      congr 1
      ext k₁ k₂
      have hterm_eq : ∀ α k, nlInputGrad relu (a t) (W t) X α k =
          ∑ j : Fin m, a t j * (if isActive j then W t j k else 0) := fun α k => by
        unfold nlInputGrad; refine Finset.sum_congr rfl fun j _ => ?_
        cases h : isActive j
        · simp [deriv_relu_neg ((hdead_trap j h t ht').1 α)]
        · simp [deriv_relu_pos (hact j h t ht' α)]
      have hAG : nlAGOP relu (a t) (W t) X k₁ k₂ =
          ((W_A t)ᵀ * Matrix.of (fun j₁ j₂ => a t j₁ * a t j₂) * W_A t) k₁ k₂ := by
        simp only [nlAGOP, hterm_eq, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, W_A]
        have hsum_const : ∑ _α : Fin N,
            (∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
            (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) =
            (N : ℝ) * ((∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
              (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0))) := by simp
        rw [hsum_const, inv_mul_cancel_left₀ hN0]
        calc (∑ j₁ : Fin m, a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
              (∑ j₂ : Fin m, a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0))
            = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
                (a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
                (a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ j₂ : Fin m, ∑ j₁ : Fin m,
                (a t j₁ * (if isActive j₁ then W t j₁ k₁ else 0)) *
                (a t j₂ * (if isActive j₂ then W t j₂ k₂ else 0)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun j₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ => by ring
      have hGG : (featGram (W_A t) * featGram (W_A t)) k₁ k₂ =
          ((W_A t)ᵀ * (W_A t * (W_A t)ᵀ) * W_A t) k₁ k₂ := by
        simp only [featGram, Matrix.mul_assoc]
      rw [Matrix.sub_apply, hGG, hAG, Matrix.smul_apply, smul_eq_mul]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, W_A, C_A0]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
      cases h₁ : isActive j₁ <;> cases h₂ : isActive j₂
      · simp
      · simp
      · simp
      · have hdec := shared_pattern_imbalance_wd_decay_Icc relu lam X ht'.1
          (fun j => (ha_cont j).mono (Set.Icc_subset_Icc ht₀ ht'.2))
          (fun j k => (hW_cont j k).mono (Set.Icc_subset_Icc ht₀ ht'.2))
          (fun s hs hsS α => by
            have hs' : s ∈ Set.Ioo 0 t₁ := ⟨lt_of_le_of_lt ht₀ hs.1, lt_of_lt_of_le hs.2 ht'.2⟩
            have hp := hact j₁ h₁ s ⟨hs.1.le, hs.2.le.trans ht'.2⟩ α
            rw [hg_pos s hs' hsS j₁ α hp, mul_one, relu, max_eq_left hp.le])
          (fun s hs hsS α => by
            have hs' : s ∈ Set.Ioo 0 t₁ := ⟨lt_of_le_of_lt ht₀ hs.1, lt_of_lt_of_le hs.2 ht'.2⟩
            have hp := hact j₂ h₂ s ⟨hs.1.le, hs.2.le.trans ht'.2⟩ α
            rw [hg_pos s hs' hsS j₂ α hp, mul_one, relu, max_eq_left hp.le])
          (fun s hs hsS α => by
            have hs' : s ∈ Set.Ioo 0 t₁ := ⟨lt_of_le_of_lt ht₀ hs.1, lt_of_lt_of_le hs.2 ht'.2⟩
            rw [hg_pos s hs' hsS j₁ α (hact j₁ h₁ s ⟨hs.1.le, hs.2.le.trans ht'.2⟩ α),
              hg_pos s hs' hsS j₂ α (hact j₂ h₂ s ⟨hs.1.le, hs.2.le.trans ht'.2⟩ α)])
          (fun s hs hsS j => ha s ⟨lt_of_le_of_lt ht₀ hs.1, lt_of_lt_of_le hs.2 ht'.2⟩ hsS j)
          (fun s hs hsS j k => hW s ⟨lt_of_le_of_lt ht₀ hs.1, lt_of_lt_of_le hs.2 ht'.2⟩ hsS j k)
        simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Bool.true_and, ↓reduceIte] at hdec ⊢
        calc (∑ x : Fin d, W t j₁ k₁ * (W t j₁ x * W t j₂ x) * W t j₂ k₂) -
              W t j₁ k₁ * (a t j₁ * a t j₂) * W t j₂ k₂
            = W t j₁ k₁ * (∑ x : Fin d, W t j₁ x * W t j₂ x - a t j₁ * a t j₂) * W t j₂ k₂ := by
              rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
          _ = Real.exp (-(2 * lam) * (t - t₀)) *
              (W t j₁ k₁ * (∑ x : Fin d, W t₀ j₁ x * W t₀ j₂ x - a t₀ j₁ * a t₀ j₂) * W t j₂ k₂) := by
              rw [hdec]; ring
    rw [hM1 t ht', hAGOP]
    ext k₁ k₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
    ring
  refine ⟨hexact, fun t ht' => ?_⟩
  rw [hexact t ht', frobNorm_smul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hco := regMSE_coercive_weight_bounds relu hlam X y (a t) (W t) (hE_le t ht')
  have hWA_sq : frobNorm (W_A t) ^ 2 ≤ B2 := by
    have h := hco.2.2.1 isActive
    have hsq := pow_le_pow_left₀ (M31.frobNorm_nonneg _) h 2
    rwa [Real.sq_sqrt (le_trans (sq_nonneg _) hco.2.1)] at hsq
  have hGA : frobNorm (featGram (W_A t)) ≤ B2 := by
    calc frobNorm ((W_A t)ᵀ * W_A t)
        ≤ frobNorm (W_A t)ᵀ * frobNorm (W_A t) := M31.frobNorm_mul_le _ _
      _ = frobNorm (W_A t) ^ 2 := by rw [M31.frobNorm_transpose, sq]
      _ ≤ B2 := hWA_sq
  have h1 : frobNorm ((W_A t)ᵀ * C_A0 * W_A t) ≤ B2 * frobNorm C_A0 :=
    le_trans (M31.frobNorm_wt_mul_mul_le (W_A t) C_A0)
      (mul_le_mul_of_nonneg_right hWA_sq (M31.frobNorm_nonneg _))
  have h2 : frobNorm (featGram (W_A t) * G_D0) ≤ B2 * frobNorm G_D0 :=
    le_trans (M31.frobNorm_mul_le _ _) (mul_le_mul_of_nonneg_right hGA (M31.frobNorm_nonneg _))
  have h3 : frobNorm (G_D0 * featGram (W_A t)) ≤ B2 * frobNorm G_D0 := by
    calc frobNorm (G_D0 * featGram (W_A t))
        ≤ frobNorm G_D0 * frobNorm (featGram (W_A t)) := M31.frobNorm_mul_le _ _
      _ ≤ frobNorm G_D0 * B2 := mul_le_mul_of_nonneg_left hGA (M31.frobNorm_nonneg _)
      _ = B2 * frobNorm G_D0 := by ring
  have h4 : frobNorm (Real.exp (-(2 * lam) * (t - t₀)) • (G_D0 * G_D0)) ≤ frobNorm G_D0 ^ 2 := by
    rw [frobNorm_smul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-(2 * lam) * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht'.1])
    have hGG : frobNorm (G_D0 * G_D0) ≤ frobNorm G_D0 ^ 2 := by
      rw [sq]; exact M31.frobNorm_mul_le G_D0 G_D0
    calc Real.exp (-(2 * lam) * (t - t₀)) * frobNorm (G_D0 * G_D0)
        ≤ 1 * frobNorm G_D0 ^ 2 := mul_le_mul he1 hGG (M31.frobNorm_nonneg _) (by norm_num)
      _ = frobNorm G_D0 ^ 2 := one_mul _
  have ht1' := M31.frobNorm_add_le
    ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0 + G_D0 * featGram (W_A t))
    (Real.exp (-(2 * lam) * (t - t₀)) • (G_D0 * G_D0))
  have ht2' := M31.frobNorm_add_le
    ((W_A t)ᵀ * C_A0 * W_A t + featGram (W_A t) * G_D0)
    (G_D0 * featGram (W_A t))
  have ht3' := M31.frobNorm_add_le ((W_A t)ᵀ * C_A0 * W_A t) (featGram (W_A t) * G_D0)
  linarith

/-! ### 5. Autonomous Regularized-MSE ReLU Kink-Crossing Trajectory & Defect Witnesses -/

/-- Exact Bernoulli curve `r(t) = 2 / √(1 + 3 e^{-8t})` solving `ṙ = r (4 - r²)`, `r(0) = 1`. -/
noncomputable def kinkR (t : ℝ) : ℝ :=
  2 / Real.sqrt (1 + 3 * Real.exp (-8 * t))

lemma kinkR_pos (t : ℝ) : 0 < kinkR t := by
  unfold kinkR; positivity

lemma kinkR_sq (t : ℝ) : kinkR t ^ 2 = 4 / (1 + 3 * Real.exp (-8 * t)) := by
  unfold kinkR
  rw [div_pow, Real.sq_sqrt (by positivity)]
  norm_num

lemma kinkR_zero : kinkR 0 = 1 := by
  unfold kinkR; norm_num

lemma hasDerivAt_kinkR (t : ℝ) : HasDerivAt kinkR (kinkR t * (4 - kinkR t ^ 2)) t := by
  set D : ℝ := 1 + 3 * Real.exp (-8 * t)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hsq_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hD_deriv : HasDerivAt (fun s => 1 + 3 * Real.exp (-8 * s)) (-24 * Real.exp (-8 * t)) t := by
    have he : HasDerivAt (fun s => Real.exp (-8 * s)) (Real.exp (-8 * t) * (-8)) t :=
      ((hasDerivAt_id t).const_mul (-8)).exp.congr_deriv (by simp only [id_eq, mul_one])
    exact ((he.const_mul 3).const_add 1).congr_deriv (by ring)
  have hsr : HasDerivAt (fun s => Real.sqrt (1 + 3 * Real.exp (-8 * s)))
      ((-24 * Real.exp (-8 * t)) / (2 * Real.sqrt D)) t :=
    hD_deriv.sqrt hD_pos.ne'
  have hq : HasDerivAt kinkR (-(2 * ((-24 * Real.exp (-8 * t)) / (2 * Real.sqrt D))) /
      Real.sqrt D ^ 2) t :=
    (hasDerivAt_const t (2 : ℝ)).div hsr hsq_pos.ne' |>.congr_deriv (by ring)
  refine hq.congr_deriv ?_
  rw [kinkR_sq, Real.sq_sqrt hD_pos.le]
  unfold kinkR
  change -(2 * (-24 * Real.exp (-8 * t) / (2 * Real.sqrt D))) / D =
    2 / Real.sqrt D * (4 - 4 / D)
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hsr_ne : Real.sqrt D ≠ 0 := hsq_pos.ne'
  field_simp [hD_ne, hsr_ne]
  dsimp only [D]; ring

/-- Concrete kink-crossing data matrix `X = [[1, 1], [0, 1]]` (`x₀ = (1, 0), x₁ = (1, 1)`). -/
def kinkX : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]

/-- Concrete target vector `y = (5, 5)`. -/
def kinkY : Fin 2 → ℝ := ![5, 5]

/-- Exact pre-crossing autonomous regularized-MSE ReLU solution (`a₀ = r, w₀ = (r, -(3/2)e^{-t})`). -/
noncomputable def kinkA (t : ℝ) : Fin 1 → ℝ := ![kinkR t]

noncomputable def kinkW (t : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  ![![kinkR t, -(3 / 2 : ℝ) * Real.exp (-t)]]

/-- **M36 Theorem 6 (Exact Autonomous Regularized-MSE ReLU Kink-Crossing Trajectory)**:
For `m = 1, d = 2, N = 2`, `X = [[1, 1], [0, 1]]`, `y = (5, 5)`, `λ = 1`, `a(0) = ![1]`,
`W(0) = ![![1, -3/2]]`:
1. There exists a **unique** crossing time `t_* ∈ (0, log (3/2))` where `z₀₁(t_*) = 0`, with
   `z₀₀(t) > 0` for all `t`, `z₀₁(t) < 0` on `[0, t_*)`, and `z₀₁(t) > 0` on `(t_*, ∞)`.
2. On `[0, t_*)`, `(kinkA, kinkW)` solves the **exact autonomous regularized-MSE ReLU ODE**
   with `u_α(t) = y_α - f_α(t)`.
3. Diagonal balance `‖w₀(t)‖² - a₀(t)² = (9/4) e^{-2t}` holds identically, and energy strictly drops
   `L₁(t_*) < L₁(0) = 181/8`! -/
theorem relu_autonomous_kink_crossing_exact :
    ∃ tstar : ℝ,
      tstar ∈ Set.Ioo 0 (Real.log (3 / 2)) ∧
      nlPreAct (kinkW tstar) kinkX 0 1 = 0 ∧
      (∀ t : ℝ, 0 < nlPreAct (kinkW t) kinkX 0 0) ∧
      (∀ t ∈ Set.Ico 0 tstar, nlPreAct (kinkW t) kinkX 0 1 < 0) ∧
      (∀ t, tstar < t → 0 < nlPreAct (kinkW t) kinkX 0 1) ∧
      (∀ t ∈ Set.Ico 0 tstar,
        HasDerivAt (fun s => kinkA s 0)
          (-1 * kinkA t 0 + ∑ α : Fin 2, (kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) *
            relu (nlPreAct (kinkW t) kinkX 0 α)) t ∧
        ∀ k : Fin 2, HasDerivAt (fun s => kinkW s 0 k)
          (-1 * kinkW t 0 k + nlHorizW relu (kinkA t) (kinkW t) kinkX
            (fun α => kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) 0 k) t) ∧
      (∀ t : ℝ, nlImbalance (kinkA t) (kinkW t) 0 0 = (9 / 4 : ℝ) * Real.exp (-2 * t)) ∧
      regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0) = 181 / 8 ∧
      regMSE relu 1 kinkX kinkY (kinkA tstar) (kinkW tstar) <
        regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0) := by
  let z1 : ℝ → ℝ := fun t => nlPreAct (kinkW t) kinkX 0 1
  have hz0 : ∀ t : ℝ, nlPreAct (kinkW t) kinkX 0 0 = kinkR t := fun t => by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, kinkW, kinkX]
  have hz1_eq : ∀ t : ℝ, z1 t = kinkR t - (3 / 2 : ℝ) * Real.exp (-t) := fun t => by
    simp [z1, nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, kinkW, kinkX]; ring
  have hr_lt2 : ∀ t : ℝ, kinkR t ^ 2 < 4 := fun t => by
    rw [kinkR_sq]; rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_pos (-8 * t)]
  have hz1_deriv : ∀ t : ℝ, HasDerivAt z1
      (kinkR t * (4 - kinkR t ^ 2) + (3 / 2 : ℝ) * Real.exp (-t)) t := fun t => by
    have hfun : z1 = fun s => kinkR s - (3 / 2 : ℝ) * Real.exp (-s) := funext hz1_eq
    rw [hfun]
    have he : HasDerivAt (fun s => (3 / 2 : ℝ) * Real.exp (-s))
        (-(3 / 2 : ℝ) * Real.exp (-t)) t :=
      (((hasDerivAt_neg t).exp).const_mul (3 / 2 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_kinkR t).sub he).congr_deriv (by ring)
  have hz1_strictMono : StrictMono z1 :=
    strictMono_of_deriv_pos fun t => by
      rw [(hz1_deriv t).deriv]
      have h1 : 0 < kinkR t * (4 - kinkR t ^ 2) := mul_pos (kinkR_pos t) (by linarith [hr_lt2 t])
      linarith [Real.exp_pos (-t)]
  have hz1_zero : z1 0 = -1 / 2 := by
    rw [hz1_eq, kinkR_zero, neg_zero, Real.exp_zero]; norm_num
  have hlog_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hz1_log : 0 < z1 (Real.log (3 / 2 : ℝ)) := by
    rw [hz1_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    have hr_gt1 : 1 < kinkR (Real.log (3 / 2 : ℝ)) := by
      have hsq : 1 < kinkR (Real.log (3 / 2 : ℝ)) ^ 2 := by
        rw [kinkR_sq, one_lt_div (by positivity)]
        have he_lt : Real.exp (-8 * Real.log (3 / 2 : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      nlinarith [kinkR_pos (Real.log (3 / 2 : ℝ))]
    linarith
  have hcont_z1 : ContinuousOn z1 (Set.Icc 0 (Real.log (3 / 2 : ℝ))) :=
    fun t _ => (hz1_deriv t).continuousAt.continuousWithinAt
  have hivt := intermediate_value_Icc hlog_pos.le hcont_z1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (z1 0) (z1 (Real.log (3 / 2 : ℝ))) :=
    ⟨by linarith, hz1_log.le⟩
  rcases hivt h0_mem with ⟨tstar, htstar_icc, htstar_z1⟩
  have htstar_gt0 : 0 < tstar := lt_of_le_of_ne htstar_icc.1 fun heq => by
    rw [← heq, hz1_zero] at htstar_z1; norm_num at htstar_z1
  have htstar_lt : tstar < Real.log (3 / 2 : ℝ) := lt_of_le_of_ne htstar_icc.2 fun heq => by
    rw [heq] at htstar_z1; linarith
  have hode : ∀ t ∈ Set.Ico 0 tstar,
      HasDerivAt (fun s => kinkA s 0)
        (-1 * kinkA t 0 + ∑ α : Fin 2, (kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) *
          relu (nlPreAct (kinkW t) kinkX 0 α)) t ∧
      ∀ k : Fin 2, HasDerivAt (fun s => kinkW s 0 k)
        (-1 * kinkW t 0 k + nlHorizW relu (kinkA t) (kinkW t) kinkX
          (fun α => kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) 0 k) t := by
    intro t ht'
    have hneg1 : nlPreAct (kinkW t) kinkX 0 1 < 0 := htstar_z1 ▸ hz1_strictMono ht'.2
    have hpos0 : 0 < nlPreAct (kinkW t) kinkX 0 0 := by rw [hz0]; exact kinkR_pos t
    have hf0 : nlEval relu (kinkA t) (kinkW t) kinkX 0 = kinkR t ^ 2 := by
      simp [nlEval, kinkA, hz0, relu, max_eq_left (kinkR_pos t).le, sq]
    have hka : kinkA t 0 = kinkR t := rfl
    have hkw0 : kinkW t 0 0 = kinkR t := rfl
    have hkw1 : kinkW t 0 1 = -(3 / 2 : ℝ) * Real.exp (-t) := rfl
    have hky0 : kinkY 0 = 5 := rfl
    have hkx00 : kinkX 0 0 = 1 := rfl
    have hkx10 : kinkX 1 0 = 0 := rfl
    have hdr0 : deriv relu (nlPreAct (kinkW t) kinkX 0 0) = 1 := deriv_relu_pos hpos0
    have hdr1 : deriv relu (nlPreAct (kinkW t) kinkX 0 1) = 0 := deriv_relu_neg hneg1
    have hr0 : relu (nlPreAct (kinkW t) kinkX 0 0) = kinkR t := by
      rw [hz0, relu, max_eq_left (kinkR_pos t).le]
    have hr1 : relu (nlPreAct (kinkW t) kinkX 0 1) = 0 := by
      rw [relu, max_eq_right hneg1.le]
    refine ⟨?_, ?_⟩
    · refine (hasDerivAt_kinkR t).congr_deriv ?_
      rw [Fin.sum_univ_two, hka, hky0, hf0, hr0, hr1]
      ring
    · intro k; fin_cases k
      · refine (hasDerivAt_kinkR t).congr_deriv ?_
        change kinkR t * (4 - kinkR t ^ 2) = -1 * kinkW t 0 0 +
          kinkA t 0 * ∑ α : Fin 2, (kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) *
            deriv relu (nlPreAct (kinkW t) kinkX 0 α) * kinkX 0 α
        rw [Fin.sum_univ_two, hkw0, hka, hky0, hf0, hdr0, hdr1, hkx00]
        ring
      · have hw1_d : HasDerivAt (fun s => -(3 / 2 : ℝ) * Real.exp (-s))
            (-1 * (-(3 / 2 : ℝ) * Real.exp (-t))) t :=
          (((hasDerivAt_neg t).exp).const_mul (-(3 / 2 : ℝ))).congr_deriv (by ring)
        refine hw1_d.congr_deriv ?_
        change -1 * kinkW t 0 1 = -1 * kinkW t 0 1 +
          kinkA t 0 * ∑ α : Fin 2, (kinkY α - nlEval relu (kinkA t) (kinkW t) kinkX α) *
            deriv relu (nlPreAct (kinkW t) kinkX 0 α) * kinkX 1 α
        rw [Fin.sum_univ_two, hdr0, hdr1, hkx10]
        ring
  have hbal : ∀ t : ℝ, nlImbalance (kinkA t) (kinkW t) 0 0 = (9 / 4 : ℝ) * Real.exp (-2 * t) := by
    intro t
    simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_two, kinkA, kinkW, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc kinkR t * kinkR t + -(3 / 2 : ℝ) * Real.exp (-t) * (-(3 / 2 : ℝ) * Real.exp (-t)) -
            kinkR t * kinkR t
        = (9 / 4 : ℝ) * (Real.exp (-t) * Real.exp (-t)) := by ring
      _ = (9 / 4 : ℝ) * Real.exp (-2 * t) := by rw [he]
  have hE0 : regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0) = 181 / 8 := by
    have hr0 := kinkR_zero
    have hf0 : nlEval relu (kinkA 0) (kinkW 0) kinkX 0 = 1 := by
      simp [nlEval, kinkA, hz0, hr0, relu]
    have hz1_0' : nlPreAct (kinkW 0) kinkX 0 1 = -1 / 2 := hz1_zero
    have hf1 : nlEval relu (kinkA 0) (kinkW 0) kinkX 1 = 0 := by
      simp only [nlEval, Fin.sum_univ_one, hz1_0', relu]; norm_num
    have hka0 : kinkA 0 0 = 1 := hr0
    have hkw00 : kinkW 0 0 0 = 1 := hr0
    have hkw01 : kinkW 0 0 1 = -3 / 2 := by simp [kinkW]; norm_num
    have hky0 : kinkY 0 = 5 := rfl
    have hky1 : kinkY 1 = 5 := rfl
    rw [regMSE, M31.frobNorm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_two, hf0, hf1, hka0, hkw00, hkw01, hky0, hky1]
    norm_num
  have hE_drop : regMSE relu 1 kinkX kinkY (kinkA tstar) (kinkW tstar) <
      regMSE relu 1 kinkX kinkY (kinkA 0) (kinkW 0) := by
    let E : ℝ → ℝ := fun s => regMSE relu 1 kinkX kinkY (kinkA s) (kinkW s)
    have hEd : ∀ s ∈ Set.Icc 0 tstar,
        E s = (1 / 2 : ℝ) * (kinkR s ^ 2 - 5) ^ 2 + 25 / 2 +
          (1 / 2 : ℝ) * (2 * kinkR s ^ 2 + (9 / 4 : ℝ) * Real.exp (-2 * s)) := fun s hs => by
      have hz1_le : nlPreAct (kinkW s) kinkX 0 1 ≤ 0 :=
        htstar_z1 ▸ hz1_strictMono.monotone hs.2
      have hf0 : nlEval relu (kinkA s) (kinkW s) kinkX 0 = kinkR s ^ 2 := by
        simp [nlEval, kinkA, hz0, relu, max_eq_left (kinkR_pos s).le, sq]
      have hf1 : nlEval relu (kinkA s) (kinkW s) kinkX 1 = 0 := by
        simp only [nlEval, Fin.sum_univ_one, relu, max_eq_right hz1_le, mul_zero]
      have hka_s : kinkA s 0 = kinkR s := rfl
      have hkw0_s : kinkW s 0 0 = kinkR s := rfl
      have hkw1_s : kinkW s 0 1 = -(3 / 2 : ℝ) * Real.exp (-s) := rfl
      have hky0 : kinkY 0 = 5 := rfl
      have hky1 : kinkY 1 = 5 := rfl
      dsimp only [E]
      rw [regMSE, M31.frobNorm_sq_eq_sum, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.sum_univ_two, hf0, hf1, hka_s, hkw0_s, hkw1_s, hky0, hky1]
      have he : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hterm : (-(3 / 2 : ℝ) * Real.exp (-s)) ^ 2 = (9 / 4 : ℝ) * Real.exp (-2 * s) := by
        rw [mul_pow, he]; norm_num
      rw [hterm]; ring
    let Eaux : ℝ → ℝ := fun s =>
      (1 / 2 : ℝ) * (kinkR s ^ 2 - 5) ^ 2 + 25 / 2 +
        (1 / 2 : ℝ) * (2 * kinkR s ^ 2 + (9 / 4 : ℝ) * Real.exp (-2 * s))
    have hEaux_d : ∀ s : ℝ, HasDerivAt Eaux
        (-2 * (kinkR s * (4 - kinkR s ^ 2)) ^ 2 - (9 / 4 : ℝ) * Real.exp (-2 * s)) s := fun s => by
      have hr2 : HasDerivAt (fun τ => kinkR τ ^ 2) (2 * kinkR s * (kinkR s * (4 - kinkR s ^ 2))) s :=
        ((hasDerivAt_kinkR s).pow 2).congr_deriv (by ring)
      have h1a : HasDerivAt (fun τ => (kinkR τ ^ 2 - 5) ^ 2)
          (2 * (kinkR s ^ 2 - 5) * (2 * kinkR s * (kinkR s * (4 - kinkR s ^ 2)))) s :=
        ((hr2.sub_const 5).pow 2).congr_deriv (by ring)
      have h1 : HasDerivAt (fun τ => (1 / 2 : ℝ) * (kinkR τ ^ 2 - 5) ^ 2)
          (2 * (kinkR s ^ 2 - 5) * kinkR s * (kinkR s * (4 - kinkR s ^ 2))) s :=
        (h1a.const_mul (1 / 2)).congr_deriv (by ring)
      have he : HasDerivAt (fun τ => (9 / 4 : ℝ) * Real.exp (-2 * τ))
          (-(9 / 2 : ℝ) * Real.exp (-2 * s)) s :=
        (((hasDerivAt_id s).const_mul (-2)).exp.const_mul (9 / 4)).congr_deriv (by
          simp only [id_eq]; ring)
      have h2 : HasDerivAt (fun τ => (1 / 2 : ℝ) * (2 * kinkR τ ^ 2 + (9 / 4 : ℝ) * Real.exp (-2 * τ)))
          (2 * kinkR s * (kinkR s * (4 - kinkR s ^ 2)) - (9 / 4 : ℝ) * Real.exp (-2 * s)) s :=
        (((hr2.const_mul 2).add he).const_mul (1 / 2)).congr_deriv (by ring)
      exact ((h1.add_const (25 / 2 : ℝ)).add h2).congr_deriv (by ring)
    have hstrict : StrictAnti Eaux :=
      strictAnti_of_deriv_neg fun s => by
        rw [(hEaux_d s).deriv]
        have h1 : 0 ≤ (kinkR s * (4 - kinkR s ^ 2)) ^ 2 := sq_nonneg _
        linarith [Real.exp_pos (-2 * s)]
    have hlt := hstrict htstar_gt0
    change E tstar < E 0
    rw [hEd tstar ⟨htstar_gt0.le, le_rfl⟩, hEd 0 ⟨le_rfl, htstar_gt0.le⟩]
    exact hlt
  exact ⟨tstar, ⟨htstar_gt0, htstar_lt⟩, htstar_z1,
    fun t => by rw [hz0]; exact kinkR_pos t,
    fun t ht' => htstar_z1 ▸ hz1_strictMono ht'.2,
    fun t ht' => htstar_z1 ▸ hz1_strictMono ht',
    hode, hbal, hE0, hE_drop⟩

/-- **M36 Theorem 7 (Automatic Post-Crossing Positive-Cone Trapping & Coercive `O(e^{-2t})` Decay)**:
For ANY continuous continuation `(a, W)` starting from `(kinkA tstar, kinkW tstar)` at `tstar`
that obeys the autonomous regularized-MSE ReLU flow on `(tstar, t₁)` (with right-hand active
subgradient `g(tstar) = 1` launching `z₀₁(t) > 0` right after `tstar`), **no exit from the positive
cone `{a₀ > 0, z₀₀ > 0, z₀₁ > 0}` is possible**: all three boundary faces have strictly inward
limiting velocity (`Fa ≥ 5(z₀₀+z₀₁) > 0`, `F01 ≥ (11/2) a₀ > 0`, `F00 ≥ (1/2) a₀ > 0`)!
Hence `M₁(t)² - AGOP(t) = e^{-2(t - t_*)} W(t)ᵀ C(t_*) W(t)` and
`‖M₁(t)² - AGOP(t)‖_F ≤ (181/4) * (9/4) * e^{-2t}` hold **automatically** for ALL `t ∈ [t_*, t₁]`! -/
theorem relu_post_crossing_positive_cone_invariance {tstar t₁ : ℝ}
    (ht : tstar < t₁)
    (hE_star : regMSE relu 1 kinkX kinkY (kinkA tstar) (kinkW tstar) ≤ 181 / 8)
    {a : ℝ → Fin 1 → ℝ} {W : ℝ → Matrix (Fin 1) (Fin 2) ℝ}
    (ha_init : a tstar = kinkA tstar)
    (hW_init : W tstar = kinkW tstar)
    (ha_cont : ContinuousOn (fun s => a s 0) (Set.Icc tstar t₁))
    (hW_cont : ∀ k : Fin 2, ContinuousOn (fun s => W s 0 k) (Set.Icc tstar t₁))
    (hlaunch : ∃ δ : ℝ, 0 < δ ∧ tstar + δ ≤ t₁ ∧
      ∀ s ∈ Set.Ioo tstar (tstar + δ),
        0 < a s 0 ∧ 0 < nlPreAct (W s) kinkX 0 0 ∧ 0 < nlPreAct (W s) kinkX 0 1)
    (ha_ode : ∀ s ∈ Set.Ioo tstar t₁,
      0 < nlPreAct (W s) kinkX 0 0 → 0 < nlPreAct (W s) kinkX 0 1 →
      HasDerivAt (fun τ => a τ 0)
        (-1 * a s 0 + ∑ α : Fin 2, (kinkY α - nlEval relu (a s) (W s) kinkX α) *
          relu (nlPreAct (W s) kinkX 0 α)) s)
    (hW_ode : ∀ s ∈ Set.Ioo tstar t₁,
      0 < nlPreAct (W s) kinkX 0 0 → 0 < nlPreAct (W s) kinkX 0 1 →
      ∀ k : Fin 2, HasDerivAt (fun τ => W τ 0 k)
        (-1 * W s 0 k + nlHorizW relu (a s) (W s) kinkX
          (fun α => kinkY α - nlEval relu (a s) (W s) kinkX α) 0 k) s) :
    ∀ t ∈ Set.Ioc tstar t₁,
      (0 < a t 0 ∧ 0 < nlPreAct (W t) kinkX 0 0 ∧ 0 < nlPreAct (W t) kinkX 0 1) ∧
      featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) kinkX =
        Real.exp (-2 * (t - tstar)) • ((W t)ᵀ * nlImbalance (a tstar) (W tstar) * W t) ∧
      frobNorm (featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) kinkX) ≤
        (181 / 4) * (9 / 4) * Real.exp (-2 * t) := by
  have hz0_eq : ∀ s, nlPreAct (W s) kinkX 0 0 = W s 0 0 := fun s => by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, kinkX]
  have hz1_eq : ∀ s, nlPreAct (W s) kinkX 0 1 = W s 0 0 + W s 0 1 := fun s => by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, kinkX]
  have hz0_cont : ContinuousOn (fun s => nlPreAct (W s) kinkX 0 0) (Set.Icc tstar t₁) := by
    simpa [hz0_eq] using hW_cont 0
  have hz1_cont : ContinuousOn (fun s => nlPreAct (W s) kinkX 0 1) (Set.Icc tstar t₁) := by
    simpa [hz1_eq] using (hW_cont 0).add (hW_cont 1)
  have hrelu_cont : Continuous relu := continuous_id.max continuous_const
  -- Helper: on any `[tstar, T]` where `z₀, z₁ > 0` on `(tstar, T)`, balance decays & `L₁ ≤ 181/8`
  have hbal_and_E : ∀ T ∈ Set.Icc tstar t₁,
      (∀ s ∈ Set.Ioo tstar T, 0 < nlPreAct (W s) kinkX 0 0 ∧ 0 < nlPreAct (W s) kinkX 0 1) →
      nlImbalance (a T) (W T) 0 0 = (9 / 4 : ℝ) * Real.exp (-2 * T) ∧
      regMSE relu 1 kinkX kinkY (a T) (W T) ≤ 181 / 8 := by
    intro T hT hpos
    have hg_eq_one : ∀ s ∈ Set.Ioo tstar T, ∀ k : Fin 2,
        nlHorizWG (a s) kinkX (fun _ _ => (1 : ℝ)) (fun α => kinkY α - nlEval relu (a s) (W s) kinkX α) 0 k =
          nlHorizW relu (a s) (W s) kinkX (fun α => kinkY α - nlEval relu (a s) (W s) kinkX α) 0 k := by
      intro s hs k; unfold nlHorizWG nlHorizW
      congr 1; refine Finset.sum_congr rfl fun α _ => ?_
      fin_cases α
      · dsimp only [Fin.zero_eta, Fin.isValue]; rw [deriv_relu_pos (hpos s hs).1]
      · dsimp only [Fin.mk_one, Fin.isValue]; rw [deriv_relu_pos (hpos s hs).2]
    have hbal_T := relu_diagonal_balance_decay_across_kinks 1 kinkX
      (g := fun _ _ _ => (1 : ℝ))
      (u := fun s α => kinkY α - nlEval relu (a s) (W s) kinkX α)
      (S := ∅) hT.1
      (ha_cont.mono (Set.Icc_subset_Icc le_rfl hT.2))
      (fun k => (hW_cont k).mono (Set.Icc_subset_Icc le_rfl hT.2))
      (fun s hs _ α => by
        fin_cases α
        · dsimp only [Fin.zero_eta, Fin.isValue]; rw [mul_one, relu, max_eq_left (hpos s hs).1.le]
        · dsimp only [Fin.mk_one, Fin.isValue]; rw [mul_one, relu, max_eq_left (hpos s hs).2.le])
      (fun s hs _ => ha_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hT.2⟩ (hpos s hs).1 (hpos s hs).2)
      (fun s hs _ k => (hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hT.2⟩ (hpos s hs).1 (hpos s hs).2 k).congr_deriv
        (by rw [hg_eq_one s hs k]))
    have hbal_star : nlImbalance (a tstar) (W tstar) 0 0 =
        (9 / 4 : ℝ) * Real.exp (-2 * tstar) := by
      rw [ha_init, hW_init]
      simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_two, kinkA, kinkW, Matrix.cons_val_zero, Matrix.cons_val_one]
      have he : Real.exp (-tstar) * Real.exp (-tstar) = Real.exp (-2 * tstar) := by
        rw [← Real.exp_add]; congr 1; ring
      calc kinkR tstar * kinkR tstar +
              -(3 / 2 : ℝ) * Real.exp (-tstar) * (-(3 / 2 : ℝ) * Real.exp (-tstar)) -
              kinkR tstar * kinkR tstar
          = (9 / 4 : ℝ) * (Real.exp (-tstar) * Real.exp (-tstar)) := by ring
        _ = (9 / 4 : ℝ) * Real.exp (-2 * tstar) := by rw [he]
    have hbal_eq : nlImbalance (a T) (W T) 0 0 = (9 / 4 : ℝ) * Real.exp (-2 * T) := by
      rw [hbal_T, hbal_star]
      calc Real.exp (-(2 * 1) * (T - tstar)) * ((9 / 4 : ℝ) * Real.exp (-2 * tstar))
          = (9 / 4 : ℝ) * (Real.exp (-(2 * 1) * (T - tstar)) * Real.exp (-2 * tstar)) := by ring
        _ = (9 / 4 : ℝ) * Real.exp (-2 * T) := by
            rw [← Real.exp_add]; congr 2; ring
    have hE_T : regMSE relu 1 kinkX kinkY (a T) (W T) ≤
        regMSE relu 1 kinkX kinkY (a tstar) (W tstar) :=
      regMSE_piecewise_nonincreasing relu 1 kinkX kinkY (S := ∅)
        (g := fun _ _ _ => (1 : ℝ))
        hT.1 hrelu_cont
        (fun j => by rw [Fin.eq_zero j]; exact ha_cont.mono (Set.Icc_subset_Icc le_rfl hT.2))
        (fun j k => by rw [Fin.eq_zero j]; exact (hW_cont k).mono (Set.Icc_subset_Icc le_rfl hT.2))
        (fun s hs _ j => by
          rw [Fin.eq_zero j]
          exact ha_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hT.2⟩ (hpos s hs).1 (hpos s hs).2)
        (fun s hs _ j k => by
          rw [Fin.eq_zero j]
          exact (hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hT.2⟩ (hpos s hs).1 (hpos s hs).2 k).congr_deriv
            (by rw [hg_eq_one s hs k]))
        (fun s hs _ j α => by
          rw [Fin.eq_zero j]
          have hpre_d : ∀ β : Fin 2, HasDerivAt (fun τ => nlPreAct (W τ) kinkX 0 β)
              (∑ k : Fin 2, (-1 * W s 0 k + nlHorizWG (a s) kinkX (fun _ _ => (1 : ℝ))
                (fun γ => kinkY γ - nlEval relu (a s) (W s) kinkX γ) 0 k) * kinkX k β) s := fun β => by
            have hfun : (fun τ => nlPreAct (W τ) kinkX 0 β) =
                fun τ => ∑ k : Fin 2, W τ 0 k * kinkX k β := by
              ext τ; simp [nlPreAct, Matrix.mul_apply]
            rw [hfun]
            exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
              ((hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hT.2⟩ (hpos s hs).1 (hpos s hs).2 k).congr_deriv
                (by rw [hg_eq_one s hs k])).mul_const _
          fin_cases α
          · exact (hasDerivAt_relu_pos (hpos s hs).1).comp s (hpre_d 0)
          · exact (hasDerivAt_relu_pos (hpos s hs).2).comp s (hpre_d 1))
    rw [ha_init, hW_init] at hE_T
    exact ⟨hbal_eq, hE_T.trans hE_star⟩
  -- Rule out any exit from the strict positive cone via left-limiting inward velocity
  rcases hlaunch with ⟨δ, hδ_pos, _hδ_le, hlaunch_pos⟩
  have hstay : ∀ t ∈ Set.Ioc tstar t₁,
      0 < a t 0 ∧ 0 < nlPreAct (W t) kinkX 0 0 ∧ 0 < nlPreAct (W t) kinkX 0 1 := by
    let Bad : Set ℝ :=
      {t ∈ Set.Icc (tstar + δ / 2) t₁ |
        a t 0 ≤ 0 ∨ nlPreAct (W t) kinkX 0 0 ≤ 0 ∨ nlPreAct (W t) kinkX 0 1 ≤ 0}
    have hBad_closed : IsClosed Bad := by
      have hsub : Set.Icc (tstar + δ / 2) t₁ ⊆ Set.Icc tstar t₁ :=
        Set.Icc_subset_Icc (by linarith) le_rfl
      have h1 : IsClosed (Set.Icc (tstar + δ / 2) t₁ ∩ (fun t => a t 0) ⁻¹' Set.Iic 0) :=
        (ha_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have h2 : IsClosed (Set.Icc (tstar + δ / 2) t₁ ∩
          (fun t => nlPreAct (W t) kinkX 0 0) ⁻¹' Set.Iic 0) :=
        (hz0_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have h3 : IsClosed (Set.Icc (tstar + δ / 2) t₁ ∩
          (fun t => nlPreAct (W t) kinkX 0 1) ⁻¹' Set.Iic 0) :=
        (hz1_cont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have heq : Bad = (Set.Icc (tstar + δ / 2) t₁ ∩ (fun t => a t 0) ⁻¹' Set.Iic 0) ∪
          (Set.Icc (tstar + δ / 2) t₁ ∩ (fun t => nlPreAct (W t) kinkX 0 0) ⁻¹' Set.Iic 0) ∪
          (Set.Icc (tstar + δ / 2) t₁ ∩ (fun t => nlPreAct (W t) kinkX 0 1) ⁻¹' Set.Iic 0) := by
        ext t; simp [Bad]; tauto
      rw [heq]; exact (h1.union h2).union h3
    have hBad_empty : Bad = ∅ := by
      by_contra hne
      have hne' : Bad.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hbdd : BddBelow Bad := ⟨tstar + δ / 2, fun _ h => h.1.1⟩
      let te : ℝ := sInf Bad
      have hte_mem : te ∈ Bad := hBad_closed.csInf_mem hne' hbdd
      have hte_gt_half : tstar + δ / 2 < te := by
        refine lt_of_le_of_ne hte_mem.1.1 fun heq => ?_
        have hp := hlaunch_pos (tstar + δ / 2) ⟨by linarith, by linarith⟩
        rcases hte_mem.2 with h | h | h <;> linarith [heq ▸ h]
      have hte_gt : tstar < te := by linarith
      have hte_icc : te ∈ Set.Icc tstar t₁ := ⟨hte_gt.le, hte_mem.1.2⟩
      have hpos_open : ∀ s ∈ Set.Ioo tstar te,
          0 < a s 0 ∧ 0 < nlPreAct (W s) kinkX 0 0 ∧ 0 < nlPreAct (W s) kinkX 0 1 := fun s hs => by
        by_cases hltδ : s < tstar + δ
        · exact hlaunch_pos s ⟨hs.1, hltδ⟩
        · push_neg at hltδ
          by_contra hfail
          have hsBad : s ∈ Bad := ⟨⟨by linarith, hs.2.le.trans hte_mem.1.2⟩, by
            push_neg at hfail
            by_cases ha' : a s 0 ≤ 0
            · exact Or.inl ha'
            · by_cases h0' : nlPreAct (W s) kinkX 0 0 ≤ 0
              · exact Or.inr (Or.inl h0')
              · exact Or.inr (Or.inr (hfail (lt_of_not_ge ha') (lt_of_not_ge h0')))⟩
          exact not_le_of_gt hs.2 (csInf_le hbdd hsBad)
      have ha_nn : 0 ≤ a te 0 := by
        have htend := (ha_cont.mono (Set.Icc_subset_Icc le_rfl hte_icc.2)).continuousWithinAt
          (Set.right_mem_Icc.mpr hte_gt.le)
        exact ge_of_tendsto (htend.mono_left (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) fun s hs => ⟨hs.1.le, hs.2.le⟩))
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hte_gt) fun s hs => (hpos_open s hs).1.le)
      have hz0_nn : 0 ≤ nlPreAct (W te) kinkX 0 0 := by
        have htend := (hz0_cont.mono (Set.Icc_subset_Icc le_rfl hte_icc.2)).continuousWithinAt
          (Set.right_mem_Icc.mpr hte_gt.le)
        exact ge_of_tendsto (htend.mono_left (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) fun s hs => ⟨hs.1.le, hs.2.le⟩))
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hte_gt) fun s hs => (hpos_open s hs).2.1.le)
      have hz1_nn : 0 ≤ nlPreAct (W te) kinkX 0 1 := by
        have htend := (hz1_cont.mono (Set.Icc_subset_Icc le_rfl hte_icc.2)).continuousWithinAt
          (Set.right_mem_Icc.mpr hte_gt.le)
        exact ge_of_tendsto (htend.mono_left (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) fun s hs => ⟨hs.1.le, hs.2.le⟩))
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hte_gt) fun s hs => (hpos_open s hs).2.2.le)
      have ⟨hbal_te, hE_te⟩ := hbal_and_E te hte_icc fun s hs =>
        ⟨(hpos_open s hs).2.1, (hpos_open s hs).2.2⟩
      -- Helper to contradict `f(te) = 0` when left-limiting derivative is strictly positive
      have no_left_zero : ∀ {f rhs : ℝ → ℝ},
          f te = 0 → 0 < rhs te →
          ContinuousOn f (Set.Icc tstar te) →
          ContinuousWithinAt rhs (Set.Iio te) te →
          (∀ s ∈ Set.Ioo tstar te, HasDerivAt f (rhs s) s) →
          (∀ s ∈ Set.Ioo tstar te, 0 < f s) → False := by
        intro f rhs hfte hrpos hfcont hrcont hfd hfpos
        have hev : ∀ᶠ s in nhdsWithin te (Set.Iio te), 0 < rhs s :=
          hrcont.eventually (Ioi_mem_nhds hrpos)
        have hmem_nhds : {s | 0 < rhs s} ∈ nhdsWithin te (Set.Iio te) := hev
        rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
        rcases hmem_nhds with ⟨ε, hε_pos, hε⟩
        let c : ℝ := max (tstar + (te - tstar) / 2) (te - ε / 2)
        have hc_gt : tstar < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hc_lt : c < te := max_lt (by linarith) (by linarith)
        have hmono : StrictMonoOn f (Set.Icc c te) :=
          strictMonoOn_of_deriv_pos (convex_Icc c te)
            (hfcont.mono (Set.Icc_subset_Icc hc_gt.le le_rfl))
            fun s hs => by
              rw [interior_Icc] at hs
              have hs_oo : s ∈ Set.Ioo tstar te := ⟨hc_gt.trans hs.1, hs.2⟩
              rw [(hfd s hs_oo).deriv]
              refine hε ⟨?_, hs.2⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hs.2])]
              have hcl : te - ε / 2 ≤ c := le_max_right _ _
              linarith [hs.1]
        have hlt := hmono (Set.left_mem_Icc.mpr hc_lt.le) (Set.right_mem_Icc.mpr hc_lt.le) hc_lt
        linarith [hfpos c ⟨hc_gt, hc_lt⟩]
      let Fa : ℝ → ℝ := fun s =>
        -a s 0 + (5 - a s 0 * nlPreAct (W s) kinkX 0 0) * nlPreAct (W s) kinkX 0 0 +
          (5 - a s 0 * nlPreAct (W s) kinkX 0 1) * nlPreAct (W s) kinkX 0 1
      let F0 : ℝ → ℝ := fun s =>
        -nlPreAct (W s) kinkX 0 0 +
          a s 0 * ((5 - a s 0 * nlPreAct (W s) kinkX 0 0) + (5 - a s 0 * nlPreAct (W s) kinkX 0 1))
      let F1 : ℝ → ℝ := fun s =>
        -nlPreAct (W s) kinkX 0 1 +
          a s 0 * ((5 - a s 0 * nlPreAct (W s) kinkX 0 0) +
            2 * (5 - a s 0 * nlPreAct (W s) kinkX 0 1))
      have hsub : Set.Icc tstar te ⊆ Set.Icc tstar t₁ := Set.Icc_subset_Icc le_rfl hte_icc.2
      have hfa_cont : ContinuousOn Fa (Set.Icc tstar te) := by
        dsimp only [Fa]
        have ha' := ha_cont.mono hsub; have h0' := hz0_cont.mono hsub; have h1' := hz1_cont.mono hsub
        exact (ha'.neg.add ((continuousOn_const.sub (ha'.mul h0')).mul h0')).add
          ((continuousOn_const.sub (ha'.mul h1')).mul h1')
      have hf0_cont : ContinuousOn F0 (Set.Icc tstar te) := by
        dsimp only [F0]
        have ha' := ha_cont.mono hsub; have h0' := hz0_cont.mono hsub; have h1' := hz1_cont.mono hsub
        exact h0'.neg.add (ha'.mul ((continuousOn_const.sub (ha'.mul h0')).add
          (continuousOn_const.sub (ha'.mul h1'))))
      have hf1_cont : ContinuousOn F1 (Set.Icc tstar te) := by
        dsimp only [F1]
        have ha' := ha_cont.mono hsub; have h0' := hz0_cont.mono hsub; have h1' := hz1_cont.mono hsub
        exact h1'.neg.add (ha'.mul ((continuousOn_const.sub (ha'.mul h0')).add
          (continuousOn_const.mul (continuousOn_const.sub (ha'.mul h1')))))
      have hfa_d : ∀ s ∈ Set.Ioo tstar te, HasDerivAt (fun τ => a τ 0) (Fa s) s := fun s hs => by
        have hp := hpos_open s hs
        refine (ha_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hte_icc.2⟩ hp.2.1 hp.2.2).congr_deriv ?_
        simp only [Fin.sum_univ_two, nlEval, Fin.sum_univ_one, kinkY, relu,
          max_eq_left hp.2.1.le, max_eq_left hp.2.2.le, Matrix.cons_val_zero, Matrix.cons_val_one, Fa]
        ring
      have hf0_d : ∀ s ∈ Set.Ioo tstar te,
          HasDerivAt (fun τ => nlPreAct (W τ) kinkX 0 0) (F0 s) s := fun s hs => by
        have hp := hpos_open s hs
        have hfun : (fun τ => nlPreAct (W τ) kinkX 0 0) = fun τ => W τ 0 0 := funext hz0_eq
        rw [hfun]
        refine (hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hte_icc.2⟩ hp.2.1 hp.2.2 0).congr_deriv ?_
        have hky0 : kinkY 0 = 5 := rfl
        have hky1 : kinkY 1 = 5 := rfl
        have hkx00 : kinkX 0 0 = 1 := rfl
        have hkx01 : kinkX 0 1 = 1 := rfl
        dsimp only [F0, nlHorizW]
        rw [Fin.sum_univ_two, deriv_relu_pos hp.2.1, deriv_relu_pos hp.2.2, hky0, hky1, hkx00, hkx01]
        simp only [nlEval, Fin.sum_univ_one, relu]
        rw [max_eq_left hp.2.1.le, max_eq_left hp.2.2.le, hz0_eq]
        ring
      have hf1_d : ∀ s ∈ Set.Ioo tstar te,
          HasDerivAt (fun τ => nlPreAct (W τ) kinkX 0 1) (F1 s) s := fun s hs => by
        have hp := hpos_open s hs
        have hfun : (fun τ => nlPreAct (W τ) kinkX 0 1) = fun τ => W τ 0 0 + W τ 0 1 := funext hz1_eq
        rw [hfun]
        have hd0 := hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hte_icc.2⟩ hp.2.1 hp.2.2 0
        have hd1 := hW_ode s ⟨hs.1, lt_of_lt_of_le hs.2 hte_icc.2⟩ hp.2.1 hp.2.2 1
        refine (hd0.add hd1).congr_deriv ?_
        have hky0 : kinkY 0 = 5 := rfl
        have hky1 : kinkY 1 = 5 := rfl
        have hkx00 : kinkX 0 0 = 1 := rfl
        have hkx01 : kinkX 0 1 = 1 := rfl
        have hkx10 : kinkX 1 0 = 0 := rfl
        have hkx11 : kinkX 1 1 = 1 := rfl
        dsimp only [F1, nlHorizW]
        rw [Fin.sum_univ_two, Fin.sum_univ_two, deriv_relu_pos hp.2.1, deriv_relu_pos hp.2.2,
          hky0, hky1, hkx00, hkx01, hkx10, hkx11]
        simp only [nlEval, Fin.sum_univ_one, relu]
        rw [max_eq_left hp.2.1.le, max_eq_left hp.2.2.le, hz1_eq]
        ring
      -- First prove `a te 0 > 0`
      have ha_pos_te : 0 < a te 0 := by
        refine lt_of_le_of_ne ha_nn fun ha0 => ?_
        have ha0' : a te 0 = 0 := ha0.symm
        have hw_pos : 0 < W te 0 0 ^ 2 + W te 0 1 ^ 2 := by
          simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.of_apply, Fin.sum_univ_two, ha0'] at hbal_te
          nlinarith [Real.exp_pos (-2 * te)]
        have hzsum_pos : 0 < nlPreAct (W te) kinkX 0 0 + nlPreAct (W te) kinkX 0 1 := by
          by_contra hle
          have h00 : nlPreAct (W te) kinkX 0 0 = 0 := by linarith
          have h01 : nlPreAct (W te) kinkX 0 1 = 0 := by linarith
          rw [hz0_eq] at h00; rw [hz1_eq] at h01
          nlinarith
        have hFapos : 0 < Fa te := by dsimp only [Fa]; rw [ha0']; linarith
        exact no_left_zero ha0' hFapos (ha_cont.mono hsub)
          ((hfa_cont.continuousWithinAt (Set.right_mem_Icc.mpr hte_gt.le)).mono_left
            (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) (fun s hs => ⟨hs.1.le, hs.2.le⟩)))
          hfa_d (fun s hs => (hpos_open s hs).1)
      -- Now check `z₀₁(te) > 0` and `z₀₀(te) > 0`
      have hf0_bnd : nlPreAct (W te) kinkX 0 1 = 0 → a te 0 * nlPreAct (W te) kinkX 0 0 ≤ 19 / 2 := by
        intro h10
        have hf1 : nlEval relu (a te) (W te) kinkX 1 = 0 := by simp [nlEval, h10, relu]
        have hf0 : nlEval relu (a te) (W te) kinkX 0 = a te 0 * nlPreAct (W te) kinkX 0 0 := by
          simp [nlEval, relu, max_eq_left hz0_nn]
        rw [regMSE] at hE_te
        simp only [Fin.sum_univ_two, hf0, hf1, kinkY, Matrix.cons_val_zero, Matrix.cons_val_one] at hE_te
        have hwd_nn : 0 ≤ (1 / 2 : ℝ) * ((∑ j : Fin 1, a te j ^ 2) + frobNorm (W te) ^ 2) :=
          mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
        nlinarith
      have hf1_bnd : nlPreAct (W te) kinkX 0 0 = 0 → a te 0 * nlPreAct (W te) kinkX 0 1 ≤ 19 / 2 := by
        intro h00
        have hf0 : nlEval relu (a te) (W te) kinkX 0 = 0 := by simp [nlEval, h00, relu]
        have hf1 : nlEval relu (a te) (W te) kinkX 1 = a te 0 * nlPreAct (W te) kinkX 0 1 := by
          simp [nlEval, relu, max_eq_left hz1_nn]
        rw [regMSE] at hE_te
        simp only [Fin.sum_univ_two, hf0, hf1, kinkY, Matrix.cons_val_zero, Matrix.cons_val_one] at hE_te
        have hwd_nn : 0 ≤ (1 / 2 : ℝ) * ((∑ j : Fin 1, a te j ^ 2) + frobNorm (W te) ^ 2) :=
          mul_nonneg (by norm_num) (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
        nlinarith
      rcases hte_mem.2 with ha0 | h00 | h11
      · linarith
      · have hz00_eq : nlPreAct (W te) kinkX 0 0 = 0 := le_antisymm h00 hz0_nn
        have hF0pos : 0 < F0 te := by
          dsimp only [F0]; rw [hz00_eq]; nlinarith [hf1_bnd hz00_eq]
        exact no_left_zero hz00_eq hF0pos (hz0_cont.mono hsub)
          ((hf0_cont.continuousWithinAt (Set.right_mem_Icc.mpr hte_gt.le)).mono_left
            (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) (fun s hs => ⟨hs.1.le, hs.2.le⟩)))
          hf0_d (fun s hs => (hpos_open s hs).2.1)
      · have hz11_eq : nlPreAct (W te) kinkX 0 1 = 0 := le_antisymm h11 hz1_nn
        have hF1pos : 0 < F1 te := by
          dsimp only [F1]; rw [hz11_eq]; nlinarith [hf0_bnd hz11_eq]
        exact no_left_zero hz11_eq hF1pos (hz1_cont.mono hsub)
          ((hf1_cont.continuousWithinAt (Set.right_mem_Icc.mpr hte_gt.le)).mono_left
            (by rw [nhdsWithin_le_iff]; exact Filter.mem_of_superset (Ioo_mem_nhdsLT hte_gt) (fun s hs => ⟨hs.1.le, hs.2.le⟩)))
          hf1_d (fun s hs => (hpos_open s hs).2.2)
    intro t ht'
    by_cases hltδ : t < tstar + δ
    · exact hlaunch_pos t ⟨ht'.1, hltδ⟩
    · push_neg at hltδ
      by_contra hfail
      have htBad : t ∈ Bad := ⟨⟨by linarith, ht'.2⟩, by
        by_cases ha' : a t 0 ≤ 0
        · exact Or.inl ha'
        · by_cases h0' : nlPreAct (W t) kinkX 0 0 ≤ 0
          · exact Or.inr (Or.inl h0')
          · exact Or.inr (Or.inr (le_of_not_gt fun h1' =>
              hfail ⟨lt_of_not_ge ha', lt_of_not_ge h0', h1'⟩))⟩
      rw [hBad_empty] at htBad; exact htBad
  intro t ht'
  have hp := hstay t ht'
  have ⟨hbal_t, hE_t⟩ := hbal_and_E t ⟨ht'.1.le, ht'.2⟩ fun s hs =>
    ⟨(hstay s ⟨hs.1, hs.2.le.trans ht'.2⟩).2.1, (hstay s ⟨hs.1, hs.2.le.trans ht'.2⟩).2.2⟩
  have hbal_star : nlImbalance (a tstar) (W tstar) 0 0 =
      (9 / 4 : ℝ) * Real.exp (-2 * tstar) := by
    rw [ha_init, hW_init]
    simp only [nlImbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_two, kinkA, kinkW, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he : Real.exp (-tstar) * Real.exp (-tstar) = Real.exp (-2 * tstar) := by
      rw [← Real.exp_add]; congr 1; ring
    calc kinkR tstar * kinkR tstar +
            -(3 / 2 : ℝ) * Real.exp (-tstar) * (-(3 / 2 : ℝ) * Real.exp (-tstar)) -
            kinkR tstar * kinkR tstar
        = (9 / 4 : ℝ) * (Real.exp (-tstar) * Real.exp (-tstar)) := by ring
      _ = (9 / 4 : ℝ) * Real.exp (-2 * tstar) := by rw [he]
  have hbal_ratio : nlImbalance (a t) (W t) 0 0 =
      Real.exp (-2 * (t - tstar)) * nlImbalance (a tstar) (W tstar) 0 0 := by
    rw [hbal_t, hbal_star]
    calc (9 / 4 : ℝ) * Real.exp (-2 * t)
        = (9 / 4 : ℝ) * (Real.exp (-2 * (t - tstar)) * Real.exp (-2 * tstar)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-2 * (t - tstar)) * ((9 / 4 : ℝ) * Real.exp (-2 * tstar)) := by ring
  have hexact : featGram (W t) * featGram (W t) - nlAGOP relu (a t) (W t) kinkX =
      Real.exp (-2 * (t - tstar)) • ((W t)ᵀ * nlImbalance (a tstar) (W tstar) * W t) := by
    ext k₁ k₂
    have hAG : nlAGOP relu (a t) (W t) kinkX =
        (W t)ᵀ * Matrix.of (fun j₁ j₂ => a t j₁ * a t j₂) * W t := by
      ext r₁ r₂
      simp only [nlAGOP, nlInputGrad, Matrix.of_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        deriv_relu_pos hp.2.1, deriv_relu_pos hp.2.2, Matrix.mul_apply, Matrix.transpose_apply,
        Nat.cast_ofNat]
      ring
    have hGG : featGram (W t) * featGram (W t) = (W t)ᵀ * (W t * (W t)ᵀ) * W t := by
      simp only [featGram, Matrix.mul_assoc]
    rw [Matrix.sub_apply, hGG, hAG, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
    have hC_eq : (W t * (W t)ᵀ) 0 0 - (Matrix.of fun j₁ j₂ : Fin 1 => a t j₁ * a t j₂) 0 0 =
        nlImbalance (a t) (W t) 0 0 := rfl
    calc W t 0 k₁ * (W t * (W t)ᵀ) 0 0 * W t 0 k₂ -
            W t 0 k₁ * (Matrix.of fun j₁ j₂ : Fin 1 => a t j₁ * a t j₂) 0 0 * W t 0 k₂
        = W t 0 k₁ * nlImbalance (a t) (W t) 0 0 * W t 0 k₂ := by
          rw [← hC_eq]; ring
      _ = Real.exp (-2 * (t - tstar)) *
            (W t 0 k₁ * nlImbalance (a tstar) (W tstar) 0 0 * W t 0 k₂) := by
          rw [hbal_ratio]; ring
  refine ⟨hp, hexact, ?_⟩
  rw [hexact, frobNorm_smul, abs_of_pos (Real.exp_pos _)]
  have hco := regMSE_coercive_weight_bounds relu (by norm_num : (0 : ℝ) < 1) kinkX kinkY
    (a t) (W t) hE_t
  have hW_sq : frobNorm (W t) ^ 2 ≤ 181 / 4 := by
    have := hco.2.1; norm_num at this; exact this
  have hC_norm : frobNorm (nlImbalance (a tstar) (W tstar)) = (9 / 4 : ℝ) * Real.exp (-2 * tstar) := by
    unfold frobNorm
    rw [frobInner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, hbal_star]
    rw [← sq, Real.sqrt_sq (by positivity)]
  calc Real.exp (-2 * (t - tstar)) *
          frobNorm ((W t)ᵀ * nlImbalance (a tstar) (W tstar) * W t)
      ≤ Real.exp (-2 * (t - tstar)) *
          (frobNorm (W t) ^ 2 * frobNorm (nlImbalance (a tstar) (W tstar))) :=
        mul_le_mul_of_nonneg_left (M31.frobNorm_wt_mul_mul_le _ _) (Real.exp_pos _).le
    _ ≤ Real.exp (-2 * (t - tstar)) *
          ((181 / 4) * ((9 / 4 : ℝ) * Real.exp (-2 * tstar))) := by
        rw [hC_norm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hW_sq (by positivity)) (Real.exp_pos _).le
    _ = (181 / 4) * (9 / 4) * Real.exp (-2 * t) := by
        calc Real.exp (-2 * (t - tstar)) *
                ((181 / 4) * ((9 / 4 : ℝ) * Real.exp (-2 * tstar)))
            = (181 / 4) * (9 / 4) * (Real.exp (-2 * (t - tstar)) * Real.exp (-2 * tstar)) := by ring
          _ = (181 / 4) * (9 / 4) * Real.exp (-2 * t) := by
              rw [← Real.exp_add]; congr 2; ring

/-- **M36 Witness (`m = 2, d = 2, N = 2`): Mismatched ReLU Patterns Generate Off-Diagonal Imbalance**:
Even when `C₀₁(0) = 0`, neuron 0 active on `(1, 0)` and neuron 1 active on `(0, 1)` under
`X = [[1, 1], [0, 1]]` produce `Ċ₀₁(0) = 4 ≠ 0` — explaining why post-crossing `C_A(t_*)`
genuinely replaces `e^{-2λt_*} C_A(0)`! -/
theorem relu_kink_offdiag_imbalance_generation_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let a₀ : Fin 2 → ℝ := ![1, -2]
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -3 / 2], ![-1 / 2, 1]]
    let u₀ : Fin 2 → ℝ := ![2, 2]
    nlImbalance a₀ W₀ 0 1 = 0 ∧
    (0 < nlPreAct W₀ X 0 0 ∧ nlPreAct W₀ X 0 1 < 0) ∧
    (nlPreAct W₀ X 1 0 < 0 ∧ 0 < nlPreAct W₀ X 1 1) ∧
    ∀ (a : ℝ → Fin 2 → ℝ) (W : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      a 0 = a₀ → W 0 = W₀ →
      (∀ j, HasDerivAt (fun s => a s j)
        (-1 * a 0 j + ∑ α : Fin 2, u₀ α * relu (nlPreAct (W 0) X j α)) 0) →
      (∀ j k, HasDerivAt (fun s => W s j k)
        (-1 * W 0 j k + nlHorizW relu (a 0) (W 0) X u₀ j k) 0) →
      HasDerivAt (fun s => nlImbalance (a s) (W s) 0 1) 4 0 := by
  intro X a₀ W₀ u₀
  have hC0 : nlImbalance a₀ W₀ 0 1 = 0 := by
    simp [nlImbalance, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, a₀, W₀]
    norm_num
  have hp00 : 0 < nlPreAct W₀ X 0 0 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]
  have hp01 : nlPreAct W₀ X 0 1 < 0 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]; norm_num
  have hp10 : nlPreAct W₀ X 1 0 < 0 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]; norm_num
  have hp11 : 0 < nlPreAct W₀ X 1 1 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]; norm_num
  refine ⟨hC0, ⟨hp00, hp01⟩, ⟨hp10, hp11⟩, ?_⟩
  intro a W ha0 hW0 ha hW
  have hd := imbalance_cross_pattern_hasDerivAt relu 1 X
    (g := fun j α => deriv relu (nlPreAct (W 0) X j α)) (u := u₀) (j₁ := 0) (j₂ := 1)
    (fun α => by
      rw [hW0]; fin_cases α
      · dsimp only [Fin.zero_eta, Fin.isValue]; rw [deriv_relu_pos hp00, mul_one, relu, max_eq_left hp00.le]
      · dsimp only [Fin.mk_one, Fin.isValue]; rw [deriv_relu_neg hp01, mul_zero, relu, max_eq_right hp01.le])
    (fun α => by
      rw [hW0]; fin_cases α
      · dsimp only [Fin.zero_eta, Fin.isValue]; rw [deriv_relu_neg hp10, mul_zero, relu, max_eq_right hp10.le]
      · dsimp only [Fin.mk_one, Fin.isValue]; rw [deriv_relu_pos hp11, mul_one, relu, max_eq_left hp11.le])
    (ha 0) (ha 1) (hW 0) (hW 1)
  refine hd.congr_deriv ?_
  rw [ha0, hW0, hC0]
  simp only [Fin.sum_univ_two, deriv_relu_pos hp00, deriv_relu_neg hp01,
    deriv_relu_neg hp10, deriv_relu_pos hp11, u₀, a₀, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hv00 : nlPreAct W₀ X 0 0 = 1 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]
  have hv01 : nlPreAct W₀ X 0 1 = -1 / 2 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]; norm_num
  have hv10 : nlPreAct W₀ X 1 0 = -1 / 2 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]
  have hv11 : nlPreAct W₀ X 1 1 = 1 / 2 := by
    simp [nlPreAct, Matrix.mul_apply, Fin.sum_univ_two, W₀, X]; norm_num
  rw [hv00, hv01, hv10, hv11]
  norm_num

/-! ### 6. Post-R2 Honest Scope Boundaries: Convex-Hull Sign Obstruction, Mixed-Gate Stationary NFA Counterexample & Right-Active Launch Velocity -/

/-- **M36 Theorem 6a (`bias_free_relu_no_strict_sign_of_zero_in_conv`)**:
**Convex-Hull Feasibility Obstruction for Bias-Free All-Positive / All-Negative Partitions**:
Whenever `0 ∈ conv{x_1, …, x_N}` (`∃ p ≥ 0, ∑ p_α = 1, ∑ p_α X_{k α} = 0`), NO bias-free
weight vector `w : Fin d → ℝ` can have strictly positive preactivation on every example
(`∀ α, 0 < ∑_k w_k X_{k α}`) OR strictly negative preactivation on every example!
Thus `coercive_post_crossing_mixed_nfa_decay` is strictly an active-cone specialization (impossible
on centered or antipodally symmetric datasets). -/
theorem bias_free_relu_no_strict_sign_of_zero_in_conv {d N : ℕ}
    (X : Matrix (Fin d) (Fin N) ℝ) (p : Fin N → ℝ)
    (hp_nn : ∀ α, 0 ≤ p α) (hp_sum : ∑ α : Fin N, p α = 1)
    (hzero : ∀ k : Fin d, ∑ α : Fin N, p α * X k α = 0)
    (w : Fin d → ℝ) :
    ¬ (∀ α : Fin N, 0 < ∑ k : Fin d, w k * X k α) ∧
    ¬ (∀ α : Fin N, ∑ k : Fin d, w k * X k α < 0) := by
  have havg : ∑ α : Fin N, p α * (∑ k : Fin d, w k * X k α) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 : ∑ α : Fin N, p α * (w k * X k α) = w k * ∑ α : Fin N, p α * X k α := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring
    rw [h1, hzero k, mul_zero]
  have hex_pos : ∃ α₀ : Fin N, 0 < p α₀ := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ α : Fin N, p α ≤ 0 := Finset.sum_nonpos fun α _ => hall α
    linarith
  rcases hex_pos with ⟨α₀, hα₀⟩
  constructor
  · intro hpos
    have hstrict : 0 < ∑ α : Fin N, p α * (∑ k : Fin d, w k * X k α) := by
      refine lt_of_lt_of_le (mul_pos hα₀ (hpos α₀)) ?_
      exact Finset.single_le_sum (f := fun α => p α * ∑ k : Fin d, w k * X k α)
        (fun α _ => mul_nonneg (hp_nn α) (hpos α).le) (Finset.mem_univ α₀)
    linarith
  · intro hneg
    have hstrict : ∑ α : Fin N, p α * (∑ k : Fin d, w k * X k α) < 0 := by
      have hle : ∑ α : Fin N, p α * (∑ k : Fin d, w k * X k α) ≤
          p α₀ * (∑ k : Fin d, w k * X k α₀) := by
        have h := Finset.single_le_sum (f := fun α => -(p α * ∑ k : Fin d, w k * X k α))
          (fun α _ => by have := mul_nonpos_of_nonneg_of_nonpos (hp_nn α) (hneg α).le; linarith)
          (Finset.mem_univ α₀)
        rw [Finset.sum_neg_distrib] at h
        linarith
      exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg hα₀ (hneg α₀))
    linarith

/-- **M36 Theorem 6b (`relu_mixed_gate_stationary_nfa_counterexample`)**:
**Explicit 1-Neuron Balanced Stationary Counterexample to Unrestricted Nonlinear NFA Decay**:
For `m = 1, d = 1, N = 2`, `X = !![1, -1]`, `a = ![1]`, `W = !![1]`, `y = ![1 + lam, 0]` (`lam > 0`):
1. Exact regularized-MSE stationarity: `ȧ = 0` and `Ẇ = 0`;
2. Exact balance: `nlImbalance a W = 0`;
3. Permanent NFA defect: `(featGram W * featGram W - nlAGOP relu a W X) 0 0 = 1 / 2` and
   `frobNorm (featGram W * featGram W - nlAGOP relu a W X) = 1 / 2 ≠ 0` forever!
This proves that in mixed-gate regimes, the unweighted NFA target `M₁² = AGOP` itself fails even
at exact balance with positive weight decay! -/
theorem relu_mixed_gate_stationary_nfa_counterexample {lam : ℝ} (_hlam : 0 < lam) :
    let X : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1]
    let a : Fin 1 → ℝ := ![1]
    let W : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let y : Fin 2 → ℝ := ![1 + lam, 0]
    let u : Fin 2 → ℝ := fun α => y α - nlEval relu a W X α
    (-lam * a 0 + ∑ α : Fin 2, u α * relu (nlPreAct W X 0 α) = 0) ∧
    (-lam * W 0 0 + nlHorizW relu a W X u 0 0 = 0) ∧
    nlImbalance a W = 0 ∧
    (featGram W * featGram W - nlAGOP relu a W X) 0 0 = 1 / 2 ∧
    frobNorm (featGram W * featGram W - nlAGOP relu a W X) = 1 / 2 := by
  intro X a W y u
  have hp0 : nlPreAct W X 0 0 = 1 := by simp [nlPreAct, Matrix.mul_apply, W, X]
  have hp1 : nlPreAct W X 0 1 = -1 := by simp [nlPreAct, Matrix.mul_apply, W, X]
  have hr0 : relu (nlPreAct W X 0 0) = 1 := by rw [hp0]; simp [relu]
  have hr1 : relu (nlPreAct W X 0 1) = 0 := by rw [hp1]; simp [relu]
  have hdr0 : deriv relu (nlPreAct W X 0 0) = 1 := by rw [hp0]; exact deriv_relu_pos one_pos
  have hdr1 : deriv relu (nlPreAct W X 0 1) = 0 := by rw [hp1]; exact deriv_relu_neg (by norm_num)
  have hu0 : u 0 = lam := by
    dsimp only [u, nlEval, y]; simp [hr0, a]
  have hu1 : u 1 = 0 := by
    dsimp only [u, nlEval, y]; simp [hr1, a]
  have hstat_a : -lam * a 0 + ∑ α : Fin 2, u α * relu (nlPreAct W X 0 α) = 0 := by
    simp [Fin.sum_univ_two, hu0, hu1, hr0, hr1, a]
  have hstat_W : -lam * W 0 0 + nlHorizW relu a W X u 0 0 = 0 := by
    simp [nlHorizW, Fin.sum_univ_two, hu0, hu1, hdr0, hdr1, a, W, X]
  have himb : nlImbalance a W = 0 := by
    ext i j; fin_cases i; fin_cases j
    change (W * Wᵀ) 0 0 - a 0 * a 0 = 0
    simp [Matrix.mul_apply, W, a]
  have hdiff00 : (featGram W * featGram W - nlAGOP relu a W X) 0 0 = 1 / 2 := by
    have hfg : (featGram W * featGram W) 0 0 = 1 := by
      have h1 : featGram W = 1 := by
        ext i j; fin_cases i; fin_cases j
        simp [featGram, Matrix.mul_apply, W]
      rw [h1, Matrix.one_mul]; simp
    have hag : nlAGOP relu a W X 0 0 = 1 / 2 := by
      have hg0 : nlInputGrad relu a W X 0 0 = 1 := by
        simp [nlInputGrad, hdr0, a, W]
      have hg1 : nlInputGrad relu a W X 1 0 = 0 := by
        simp [nlInputGrad, hdr1, a, W]
      unfold nlAGOP
      simp only [Matrix.of_apply, Fin.sum_univ_two, hg0, hg1]
      norm_num
    simp only [Matrix.sub_apply, hfg, hag]
    norm_num
  have hfrob : frobNorm (featGram W * featGram W - nlAGOP relu a W X) = 1 / 2 := by
    unfold frobNorm
    rw [frobInner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, hdiff00]
    rw [← sq, Real.sqrt_sq (by norm_num)]
  exact ⟨hstat_a, hstat_W, himb, hdiff00, hfrob⟩

/-- **M36 Lemma 6c (`relu_kink_right_active_velocity_pos`)**:
At the autonomous crossing instant `tstar` (`z₀₁(tstar) = 0`, `r = kinkR tstar ∈ (0, 2)`), the
right-active branch vector field for `z₀₁` evaluates to `r * (15 - r²) > 0`, giving the strict
inward velocity that drives local entry into the positive cone (`hlaunch`). -/
theorem relu_kink_right_active_velocity_pos {tstar : ℝ}
    (hr_pos : 0 < kinkR tstar) (hr_lt2 : kinkR tstar < 2) :
    let r := kinkR tstar
    let z01_dot_right := -(0 : ℝ) + r * ((5 - r * r) + 2 * (5 - r * 0))
    z01_dot_right = r * (15 - r ^ 2) ∧ 0 < z01_dot_right := by
  intro r z01_dot_right
  have heq : z01_dot_right = r * (15 - r ^ 2) := by dsimp only [z01_dot_right]; ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have h15 : 0 < 15 - r ^ 2 := by nlinarith
  exact mul_pos hr_pos h15

end TheoryLab.NNSubRiemannian.M36
