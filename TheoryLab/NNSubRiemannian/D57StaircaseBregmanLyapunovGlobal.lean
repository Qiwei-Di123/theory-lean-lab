import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D56AllKStaircaseGlobalWellPosed

/-!
# D57 (`D-1` | `D38 × D40 × D41 × D50 × D53 × D55 × D56`):
# Exact Hessian/Mirror-Descent Bregman Entropy Lyapunov for Arbitrary-Target `K`-Staircase Networks,
# Unconditional Global Convergence from ALL `w₀ ∈ ℝ_{≥ 0}^K` & ALL `α ∈ ℝ_{> 0}^K`,
# Sharp Quadratic Upper Barrier `w_{i+1} ≤ w_i²`, and Boundary Saddle Counterexample

Establishes an exact, `K`-universal Lyapunov law for deep coupled `K`-staircase gradient flow
(`u = log w` mirror flow under the Hessian potential `ψ(u) = (1/4) ∑_i exp(2 u_i)`):
1. **Exact Bregman Entropy Potential & Mirror-Descent Identity (`∀ K, α > 0, w ∈ ℝ_{≥ 0}^K`)**:
   - `targetW α`: telescoping positive target weights with `prefixProdW (targetW α) i.val = α i`.
   - `stairBregmanPhi u x := (1/2) * x^2 * log (x / u) - (1/4) * x^2 + (1/4) * u^2`
     (satisfies `≥ 0`, `= 0 ↔ x = u`, `HasDerivAt = x * log (x / u)` on ALL of `ℝ`, and
     coercivity `(1/4) * x^2 ≤ stairBregmanPhi u x + (exp 2 / 4) * u^2`).
   - `stairBregman α w = ∑_i stairBregmanPhi (targetW α i) (w i)` equals the exact Bregman
     divergence `D_ψ(log(targetW α) ‖ log w)` for all strictly positive `w`.
   - `hasDerivAt_stairBregman_comp`: Exact Abel-summation dissipation law
     `d/dt stairBregman α (w t) = - ∑_m p_m (p_m - α_m) log (p_m / α_m) ≤ 0`
     (holds even when arbitrary coordinates vanish!).
2. **Sharp Dissipation Lower Bounds**:
   - `p_m ≥ α_m ⇒ (p_m - α_m)^2 ≤ p_m (p_m - α_m) log (p_m / α_m)`.
   - `0 ≤ p_m ≤ α_m ⇒ p_m (α_m - p_m)^2 / α_m ≤ p_m (p_m - α_m) log (p_m / α_m)`.
   - `p_m ≥ α_m / 2 ⇒ (1/2) (p_m - α_m)^2 ≤ p_m (p_m - α_m) log (p_m / α_m)`
     (hence `-V'(t) ≥ L(t)` on `{∀ m, 1/2 ≤ p_m}` when `α = 1`).
3. **Unconditional `FULL_TARGET` Global Well-Posedness & Convergence (`∀ K, α > 0, w₀ ≥ 0`)**:
   - `staircase_arb_alpha_unique_nonneg_crit`: `w ≥ 0 ∧ stairNegGrad α w = 0 → w = targetW α`.
   - `staircase_all_K_arb_alpha_well_posed_and_global_conv`: Generalizes `D56` from `(α = 1, w₀ = 0)`
     to ALL positive targets `α > 0` and ALL nonnegative initializations `w₀ ≥ 0` (ZERO `hode`,
     `hnn`, `hbound`, `htail`, `hL_hit`!): unique forward-time solution on `Ici 0`, nonnegativity,
     instant strict positivity `∀ t > 0, ∀ i, 0 < w t i ∧ 0 < p_i(t)`, monotone Bregman decay,
     exact `O(K)` RMS weight bound `∑_i (w t i)^2 ≤ 4 V(w₀) + exp 2 * ∑_i (targetW α i)^2`
     (giving `(1/K) ∑_i (w t i)^2 ≤ 1 + exp 2` for `α = 1, w₀ = 0`), exact FTC dissipation integral
     `∫ τ in 0..t, stairBregmanDiss α (w τ) = V(w₀) - V(w t)`, `V(w t) → 0`, `L(w t) → 0`,
     and `∀ i, w t i → targetW α i` (plus `D53` `K`-independent `exp(-(t - T₀)/72)` tail when `α = 1`).
4. **Sharp Quadratic Upper Barrier & Doubly-Exponential Profile (`α = 1, w₀ = 0`)**:
   - `staircase_all_K_gf_quad_upper_barrier`: `p_i ≤ 1/2 ∧ (∀ m > i, p_m ≤ 1)` on `[0, T]`
     implies `w_{i+1}(t) ≤ w_i(t)^2` (sharp companion to `D55`'s `w_i^2 / 3 ≤ w_{i+1}`).
   - `staircase_all_K_gf_doubly_exp_w0_upper`: `w_0 ≤ 1/2` on `[0, T]` implies
     `w_i(t) ≤ w_0(t)^(2^i)` for all `i : Fin K`.
5. **Boundary Saddle Counterexample & Concrete Witnesses**:
   - `staircase_neg_boundary_saddle_counterexample`: `K = 2, α = ![1, 1], w₀ = ![0, -1]` is a
     permanent stationary saddle (`L = 1`), showing `∀ i, 0 ≤ w₀ i` cannot be dropped.
   - `d57_bregman_global_witness`: non-monotone arbitrary-target `K = 4` (`α = ![2, 1, 3, 3/2]`,
     `w₀ = ![0, 5, 0, 3]`), unit-target `K = 5` (`w₀ = 0`, RMS bound, dissipation integral,
     `w_i ≤ w_0^(2^i)`, `μ = 1/144` tail), and `K = 2` boundary saddle.
-/

open scoped BigOperators NNReal
open Filter Topology Metric Set
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D53StaircaseUncond
open TheoryLab.NNSubRiemannian.D56AllKStaircaseGlobalWellPosed

namespace TheoryLab.NNSubRiemannian.D57StaircaseBregmanLyapunov

/-! ### 0. Target Weights & Elementary Log/Product Helpers -/

/-- Telescoping target weights `u_0 = α_0`, `u_i = α_i / α_{i-1}` so `p_i(u) = α_i`. -/
noncomputable def targetW {K : ℕ} (α : Fin K → ℝ) (i : Fin K) : ℝ :=
  if h : i.val = 0 then α i else α i / α ⟨i.val - 1, by omega⟩

lemma targetW_pos {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) (i : Fin K) :
    0 < targetW α i := by
  unfold targetW
  split_ifs with h
  · exact hα i
  · exact div_pos (hα i) (hα _)

private lemma prefixProdW_step_mul_d57 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi : i.val ≠ 0) :
    prefixProdW w i.val = w i * prefixProdW w (i.val - 1) := by
  unfold prefixProdW
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ i.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hle⟩ => by
      have : j.val ≠ i.val := fun hv => hne (Fin.ext hv); omega,
      fun hle => ⟨fun heq => by subst heq; omega, by omega⟩⟩
  · intro _ _; rfl

private lemma prefixProdW_eq_mul_prodExcept_d57 {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K)
    (hi : i.val ≤ m) :
    prefixProdW w m = w i * prodExcept w m i := by
  unfold prefixProdW prodExcept
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · intro _ _; rfl

private lemma prefixProdW_eq_zero_of_coord_zero {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K)
    (hi : i.val ≤ m) (hz : w i = 0) :
    prefixProdW w m = 0 := by
  rw [prefixProdW_eq_mul_prodExcept_d57 w m i hi, hz, zero_mul]

private lemma prefixProdW_pos_of_coords_pos {K : ℕ} (w : Fin K → ℝ) (m : ℕ)
    (hpos : ∀ j : Fin K, j.val ≤ m → 0 < w j) :
    0 < prefixProdW w m := by
  unfold prefixProdW
  exact Finset.prod_pos fun j _ => by
    by_cases hj : j.val ≤ m
    · simp [hj, hpos j hj]
    · simp [hj]

private lemma prefixProdW_nonneg_of_nonneg_d57 {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ j : Fin K, 0 ≤ w j) (m : ℕ) :
    0 ≤ prefixProdW w m := by
  unfold prefixProdW
  exact Finset.prod_nonneg fun j _ => by
    by_cases hj : j.val ≤ m
    · simp [hj, hw j]
    · simp [hj]

theorem prefixProdW_targetW {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) (i : Fin K) :
    prefixProdW (targetW α) i.val = α i := by
  suffices h : ∀ (n : ℕ) (hn : n < K), prefixProdW (targetW α) n = α ⟨n, hn⟩ from h i.val i.isLt
  intro n
  induction n with
  | zero =>
    intro h0
    unfold prefixProdW
    rw [Finset.prod_eq_single ⟨0, h0⟩]
    · simp [targetW]
    · intro j _ hj
      have : ¬ j.val ≤ 0 := fun hle => hj (Fin.ext (by dsimp only; omega))
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ n ih =>
    intro hsn
    have hn : n < K := Nat.lt_of_succ_lt hsn
    rw [prefixProdW_step_mul_d57 (targetW α) ⟨n + 1, hsn⟩ (by dsimp only; omega)]
    have hprev : prefixProdW (targetW α) n = α ⟨n, hn⟩ := ih hn
    simpa [targetW, hprev] using div_mul_cancel₀ (α ⟨n + 1, hsn⟩) (hα ⟨n, hn⟩).ne'

private lemma targetW_one {K : ℕ} (i : Fin K) :
    targetW (fun _ : Fin K => (1 : ℝ)) i = 1 := by
  unfold targetW; split_ifs <;> norm_num

/-- Elementary bound `|x * log x| ≤ 2 * √|x|` for `|x| ≤ 1` (zero external lemma fragility). -/
private lemma abs_mul_log_le_two_sqrt {x : ℝ} (hx : |x| ≤ 1) :
    |x * Real.log x| ≤ 2 * Real.sqrt |x| := by
  rcases eq_or_ne x 0 with rfl | hne
  · simp
  · have hpos : 0 < |x| := abs_pos.mpr hne
    have hsqrt_pos : 0 < Real.sqrt |x| := Real.sqrt_pos.mpr hpos
    rw [abs_mul, ← Real.log_abs]
    have hlog_nonpos : Real.log |x| ≤ 0 := Real.log_nonpos hpos.le hx
    rw [abs_of_nonpos hlog_nonpos]
    have hinv : -Real.log |x| = 2 * Real.log (1 / Real.sqrt |x|) := by
      rw [one_div, Real.log_inv, Real.log_sqrt hpos.le]; ring
    have hle : Real.log (1 / Real.sqrt |x|) ≤ 1 / Real.sqrt |x| - 1 :=
      Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)
    have hmul : |x| * (-Real.log |x|) ≤ |x| * (2 * (1 / Real.sqrt |x|)) := by
      apply mul_le_mul_of_nonneg_left _ hpos.le; linarith
    calc |x| * (-Real.log |x|)
        ≤ |x| * (2 * (1 / Real.sqrt |x|)) := hmul
      _ = 2 * Real.sqrt |x| := by
          have hsq : Real.sqrt |x| * Real.sqrt |x| = |x| := Real.mul_self_sqrt hpos.le
          field_simp [hsqrt_pos.ne']; linarith

private lemma continuous_mul_log_div {u : ℝ} (hu : 0 < u) :
    Continuous (fun x : ℝ => x * Real.log (x / u)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hne
  · rw [ContinuousAt, zero_mul, Metric.tendsto_nhds_nhds]
    intro ε hε
    refine ⟨min u (ε ^ 2 / (4 * u + 1)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, sub_zero] at hy ⊢
    have hyu : |y| < u := lt_of_lt_of_le hy (min_le_left _ _)
    have hy_bd : |y / u| ≤ 1 := by
      rw [abs_div, abs_of_pos hu, div_le_one hu]; exact hyu.le
    have h1 := abs_mul_log_le_two_sqrt hy_bd
    have h2 : |y * Real.log (y / u)| ≤ 2 * Real.sqrt (u * |y|) := by
      have heq : y * Real.log (y / u) = u * ((y / u) * Real.log (y / u)) := by field_simp [hu.ne']
      rw [heq, abs_mul, abs_of_pos hu]
      calc u * |(y / u) * Real.log (y / u)|
          ≤ u * (2 * Real.sqrt |y / u|) := mul_le_mul_of_nonneg_left h1 hu.le
        _ = 2 * (u * Real.sqrt (|y| / u)) := by rw [abs_div, abs_of_pos hu]; ring
        _ = 2 * Real.sqrt (u ^ 2 * (|y| / u)) := by
            rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
        _ = 2 * Real.sqrt (u * |y|) := by congr 2; field_simp [hu.ne']
    have hy2 : |y| < ε ^ 2 / (4 * u + 1) := lt_of_lt_of_le hy (min_le_right _ _)
    have hlt_sq : 4 * (u * |y|) < ε ^ 2 := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 4 * u + 1)).mp hy2
      nlinarith [abs_nonneg y]
    have hsq : (2 * Real.sqrt (u * |y|)) ^ 2 < ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have : 2 * Real.sqrt (u * |y|) < ε := by nlinarith [Real.sqrt_nonneg (u * |y|)]
    exact lt_of_le_of_lt h2 this
  · have hdiv : ContinuousAt (fun y : ℝ => y / u) x := continuousAt_id.div_const u
    exact continuousAt_id.mul (ContinuousAt.comp (g := Real.log) (f := fun y : ℝ => y / u) (Real.continuousAt_log (div_ne_zero hne hu.ne')) hdiv)

private lemma log_div_mul_log_eq_sum {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i) (m : Fin K) :
    (α m - prefixProdW w m.val) * prefixProdW w m.val *
      (∑ i : Fin K, if i.val ≤ m.val then Real.log (w i / targetW α i) else 0) =
    (α m - prefixProdW w m.val) * prefixProdW w m.val *
      Real.log (prefixProdW w m.val / α m) := by
  by_cases hzero : ∃ i : Fin K, i.val ≤ m.val ∧ w i = 0
  · obtain ⟨i, hi, hz⟩ := hzero
    rw [prefixProdW_eq_zero_of_coord_zero w m.val i hi hz]
    simp
  · push_neg at hzero
    congr 1
    set S := Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)
    have hsum_eq :
        (∑ i : Fin K, if i.val ≤ m.val then Real.log (w i / targetW α i) else 0) =
          ∑ i ∈ S, Real.log (w i / targetW α i) := by rw [← Finset.sum_filter]
    rw [hsum_eq, ← Real.log_prod (fun i hi => by
      have him : i.val ≤ m.val := (Finset.mem_filter.mp hi).2
      exact div_ne_zero (hzero i him) (targetW_pos hα i).ne')]
    congr 1
    rw [Finset.prod_div_distrib]
    have hnum : ∏ i ∈ S, w i = prefixProdW w m.val := by
      unfold prefixProdW; rw [← Finset.prod_filter]
    have hden : ∏ i ∈ S, targetW α i = α m := by
      calc ∏ i ∈ S, targetW α i = prefixProdW (targetW α) m.val := by
            unfold prefixProdW; rw [← Finset.prod_filter]
        _ = α m := prefixProdW_targetW hα m
    rw [hnum, hden]

/-! ### 1. Exact Hessian/Mirror-Descent Bregman Entropy Potential -/

/-- Scalar Bregman entropy potential `ϕ_u(x) = (1/2) x² log(x/u) - (1/4) x² + (1/4) u²`
(at `x = 0`, Mathlib's `Real.log 0 = 0` yields `ϕ_u(0) = (1/4) u²` smoothly). -/
noncomputable def stairBregmanPhi (u x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 * Real.log (x / u) - (1 / 4 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * u ^ 2

/-- Vector Bregman entropy Lyapunov `V_α(w) = ∑_i ϕ_{u_i}(w_i)` where `u = targetW α`. -/
noncomputable def stairBregman {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, stairBregmanPhi (targetW α i) (w i)

/-- Exact dissipation rate `D_α(w) = ∑_m p_m (p_m - α_m) log (p_m / α_m) ≥ 0`. -/
noncomputable def stairBregmanDiss {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  ∑ m : Fin K,
    prefixProdW w m.val * (prefixProdW w m.val - α m) * Real.log (prefixProdW w m.val / α m)

lemma stairBregmanPhi_nonneg {u x : ℝ} (hu : 0 < u) :
    0 ≤ stairBregmanPhi u x := by
  unfold stairBregmanPhi
  rcases eq_or_ne x 0 with rfl | hne
  · simp; positivity
  · have hz_pos : 0 < (x / u) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hne hu.ne')
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hz_pos)
    rw [Real.log_inv, Real.log_pow] at hlog
    push_cast at hlog
    have hcore : 0 ≤ (x / u) ^ 2 * (2 * Real.log (x / u)) - (x / u) ^ 2 + 1 := by
      have hm := mul_le_mul_of_nonneg_left hlog hz_pos.le
      rw [mul_sub, mul_inv_cancel₀ hz_pos.ne', mul_one] at hm
      linarith
    have hfac : (1 / 2 : ℝ) * x ^ 2 * Real.log (x / u) - (1 / 4 : ℝ) * x ^ 2 + (1 / 4 : ℝ) * u ^ 2 =
        (u ^ 2 / 4) * ((x / u) ^ 2 * (2 * Real.log (x / u)) - (x / u) ^ 2 + 1) := by
      field_simp [hu.ne']; ring
    rw [hfac]
    exact mul_nonneg (by positivity) hcore

lemma stairBregmanPhi_eq_zero_iff {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    stairBregmanPhi u x = 0 ↔ x = u := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · unfold stairBregmanPhi at heq; simp at heq; nlinarith
    · set z : ℝ := (x / u) ^ 2
      have hz_pos : 0 < z := sq_pos_of_pos (div_pos hxpos hu)
      have hfac : stairBregmanPhi u x = (u ^ 2 / 4) * (z * Real.log z - z + 1) := by
        unfold stairBregmanPhi; dsimp only [z]
        rw [Real.log_pow]; push_cast; field_simp [hu.ne']; ring
      rw [hfac] at heq
      have hzero : z * Real.log z - z + 1 = 0 := by
        have hu2 : (0 : ℝ) < u ^ 2 / 4 := by positivity
        nlinarith
      have hinv_eq : Real.log z⁻¹ = z⁻¹ - 1 := by
        rw [Real.log_inv]
        have : z * (Real.log z) = z - 1 := by linarith
        field_simp [hz_pos.ne']; linarith
      have hz1 : z = 1 := by
        by_contra hne
        have hinv_ne : z⁻¹ ≠ 1 := fun h => hne (inv_eq_one.mp h)
        have hlt : Real.log z⁻¹ < z⁻¹ - 1 := Real.log_lt_sub_one_of_pos (inv_pos.mpr hz_pos) hinv_ne
        linarith
      have hdiv1 : x / u = 1 := by
        have : (x / u) ^ 2 = 1 := hz1
        nlinarith [div_pos hxpos hu]
      exact (div_eq_one_iff_eq hu.ne').mp hdiv1
  · rintro rfl
    unfold stairBregmanPhi
    rw [div_self hu.ne', Real.log_one]; ring

/-- Quadratic coercivity: `(1/4) x² ≤ ϕ_u(x) + (exp 2 / 4) u²` for ALL `u > 0, x ∈ ℝ`. -/
lemma stairBregmanPhi_coercive {u x : ℝ} (hu : 0 < u) :
    (1 / 4 : ℝ) * x ^ 2 ≤ stairBregmanPhi u x + (Real.exp 2 / 4) * u ^ 2 := by
  by_cases hbig : Real.exp 1 ≤ |x| / u
  · have hlog1 : 1 ≤ Real.log (x / u) := by
      rw [← Real.log_abs (x / u), abs_div, abs_of_pos hu]
      have h := Real.log_le_log (Real.exp_pos 1) hbig
      rwa [Real.log_exp] at h
    unfold stairBregmanPhi
    have hnn : 0 ≤ (Real.exp 2 / 4) * u ^ 2 := by positivity
    nlinarith [sq_nonneg x, sq_nonneg u]
  · push_neg at hbig
    have hsq : x ^ 2 ≤ Real.exp 2 * u ^ 2 := by
      have habs : |x| ≤ Real.exp 1 * u := (div_lt_iff₀ hu).mp hbig |>.le
      have h1 : |x| ^ 2 ≤ (Real.exp 1 * u) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) habs 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at h1
      simpa using h1
    linarith [stairBregmanPhi_nonneg (u := u) (x := x) hu]

/-- Exact derivative `ϕ_u'(x) = x * log (x / u)` on ALL of `ℝ` (including `x = 0`). -/
theorem hasDerivAt_stairBregmanPhi {u : ℝ} (hu : 0 < u) (x : ℝ) :
    HasDerivAt (stairBregmanPhi u) (x * Real.log (x / u)) x := by
  rcases eq_or_ne x 0 with rfl | hne
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, zero_mul]
    simp only [zero_add, stairBregmanPhi, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, sub_self, zero_add, add_sub_cancel_right]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set δ : ℝ := min u (min c ((c / (2 * (u + 1))) ^ 2))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ by dsimp [δ]; positivity)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hhu : |h| < u := lt_of_lt_of_le hh (min_le_left _ _)
    have hhc : |h| < c := lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_left _ _))
    have hhsq : |h| < (c / (2 * (u + 1))) ^ 2 :=
      lt_of_lt_of_le hh (le_trans (min_le_right _ _) (min_le_right _ _))
    have hbd1 : |h / u| ≤ 1 := by rw [abs_div, abs_of_pos hu, div_le_one hu]; exact hhu.le
    have hml := abs_mul_log_le_two_sqrt hbd1
    have hterm1 : |(1 / 2 : ℝ) * h ^ 2 * Real.log (h / u)| ≤ |h| * (u * Real.sqrt |h / u|) := by
      have heq : (1 / 2 : ℝ) * h ^ 2 * Real.log (h / u) =
          h * ((u / 2) * ((h / u) * Real.log (h / u))) := by field_simp [hu.ne']
      rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < u / 2)]
      have := mul_le_mul_of_nonneg_left hml (by positivity : 0 ≤ u / 2)
      calc |h| * (u / 2 * |(h / u) * Real.log (h / u)|)
          ≤ |h| * (u / 2 * (2 * Real.sqrt |h / u|)) := mul_le_mul_of_nonneg_left this (abs_nonneg h)
        _ = |h| * (u * Real.sqrt |h / u|) := by ring
    have hsqrt_le : u * Real.sqrt |h / u| ≤ c / 2 := by
      have h1 : (u * Real.sqrt |h / u|) ^ 2 = u * |h| := by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_div, abs_of_pos hu]; field_simp [hu.ne']
      have h2 : u * |h| ≤ (c / 2) ^ 2 := by
        rw [div_pow] at hhsq
        have h3 : |h| * (2 * (u + 1)) ^ 2 < c ^ 2 :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 * (u + 1)) ^ 2)).mp hhsq
        have hu4 : 4 * u ≤ (2 * (u + 1)) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hu4 (abs_nonneg h)
        nlinarith [abs_nonneg h, sq_nonneg c]
      nlinarith [Real.sqrt_nonneg |h / u|]
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    calc |(1 / 2 : ℝ) * h ^ 2 * Real.log (h / u) - (1 / 4 : ℝ) * h ^ 2|
        ≤ |(1 / 2 : ℝ) * h ^ 2 * Real.log (h / u)| + |(1 / 4 : ℝ) * h ^ 2| := abs_sub _ _
      _ ≤ |h| * (c / 2) + (1 / 4 : ℝ) * |h| ^ 2 := by
          rw [abs_mul (1 / 4 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_pow]
          exact add_le_add (le_trans hterm1 (mul_le_mul_of_nonneg_left hsqrt_le (abs_nonneg h))) le_rfl
      _ ≤ c * |h| := by nlinarith [abs_nonneg h]
  · unfold stairBregmanPhi
    have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * t ^ 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))
    have h2 : HasDerivAt (fun t => Real.log (t / u)) x⁻¹ x := by
      have hd := (Real.hasDerivAt_log (div_ne_zero hne hu.ne')).comp x ((hasDerivAt_id x).div_const u)
      refine hd.congr_deriv ?_
      field_simp [hne, hu.ne']
    have h3 : HasDerivAt (fun t => (1 / 4 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * x) x := by
      have := (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ)
      exact this.congr_deriv (by ring)
    have h4 : HasDerivAt (fun _ : ℝ => (1 / 4 : ℝ) * u ^ 2) 0 x := hasDerivAt_const x _
    exact ((h1.mul h2).sub h3 |>.add h4).congr_deriv (by field_simp [hne]; ring)

lemma continuous_stairBregmanPhi {u : ℝ} (hu : 0 < u) :
    Continuous (stairBregmanPhi u) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_stairBregmanPhi hu x).continuousAt

lemma continuous_stairBregman {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) :
    Continuous (stairBregman α) :=
  continuous_finset_sum _ fun i _ =>
    (continuous_stairBregmanPhi (targetW_pos hα i)).comp (continuous_apply i)

lemma continuous_stairBregmanDiss {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) :
    Continuous (stairBregmanDiss α) :=
  continuous_finset_sum _ fun m _ => by
    have hp : Continuous (fun w : Fin K → ℝ => prefixProdW w m.val) :=
      continuous_finset_prod _ fun j _ => by
        by_cases hj : j.val ≤ m.val
        · simp [hj]; exact continuous_apply j
        · simp [hj]; exact continuous_const
    have heq : (fun w : Fin K → ℝ =>
        prefixProdW w m.val * (prefixProdW w m.val - α m) * Real.log (prefixProdW w m.val / α m)) =
        fun w => (prefixProdW w m.val - α m) *
          (prefixProdW w m.val * Real.log (prefixProdW w m.val / α m)) := by
      ext w; ring
    rw [heq]
    exact (hp.sub continuous_const).mul ((continuous_mul_log_div (hα m)).comp hp)

lemma stairBregman_nonneg {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i) (w : Fin K → ℝ) :
    0 ≤ stairBregman α w :=
  Finset.sum_nonneg fun i _ => stairBregmanPhi_nonneg (targetW_pos hα i)

lemma stairBregman_eq_zero_iff {K : ℕ} {α w : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    (hw : ∀ i : Fin K, 0 ≤ w i) :
    stairBregman α w = 0 ↔ w = targetW α := by
  unfold stairBregman
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => stairBregmanPhi_nonneg (targetW_pos hα i))]
  constructor
  · intro h; ext i; exact (stairBregmanPhi_eq_zero_iff (targetW_pos hα i) (hw i)).mp (h i (Finset.mem_univ i))
  · rintro rfl i _; exact (stairBregmanPhi_eq_zero_iff (targetW_pos hα i) (targetW_pos hα i).le).mpr rfl

/-- Exact `O(K)` RMS coercivity: `∑_i w_i² ≤ 4 V_α(w) + exp 2 * ∑_i u_i²`. -/
theorem stairBregman_coercive {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    (w : Fin K → ℝ) :
    ∑ i : Fin K, w i ^ 2 ≤
      4 * stairBregman α w + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2 := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun i _ =>
    stairBregmanPhi_coercive (u := targetW α i) (x := w i) (targetW_pos hα i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold stairBregman; linarith

/-- Exact Mirror-Descent identification: for all strictly positive `w`, `stairBregman α w` equals
the Bregman divergence `D_ψ(log(targetW α) ‖ log w)` of `ψ(v) = (1/4) ∑_i exp(2 v_i)`. -/
theorem stairBregman_eq_mirror_bregman_log {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i) (hw : ∀ i : Fin K, 0 < w i) :
    let ψ : (Fin K → ℝ) → ℝ := fun v => (1 / 4 : ℝ) * ∑ i : Fin K, Real.exp (2 * v i)
    let gradψ : (Fin K → ℝ) → Fin K → ℝ := fun v i => (1 / 2 : ℝ) * Real.exp (2 * v i)
    let vStar : Fin K → ℝ := fun i => Real.log (targetW α i)
    let v : Fin K → ℝ := fun i => Real.log (w i)
    stairBregman α w = ψ vStar - ψ v - ∑ i : Fin K, gradψ v i * (vStar i - v i) := by
  intro ψ gradψ vStar v
  dsimp only [ψ, gradψ, vStar, v, stairBregman, stairBregmanPhi]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : 0 < targetW α i := targetW_pos hα i
  have hwi : 0 < w i := hw i
  have hexp_u : Real.exp (2 * Real.log (targetW α i)) = targetW α i ^ 2 := by
    rw [show (2 : ℝ) * Real.log (targetW α i) = (2 : ℕ) * Real.log (targetW α i) by norm_num,
      Real.exp_nat_mul, Real.exp_log hu]
  have hexp_w : Real.exp (2 * Real.log (w i)) = w i ^ 2 := by
    rw [show (2 : ℝ) * Real.log (w i) = (2 : ℕ) * Real.log (w i) by norm_num,
      Real.exp_nat_mul, Real.exp_log hwi]
  rw [hexp_u, hexp_w, Real.log_div hwi.ne' hu.ne']; ring

/-! ### 2. Exact Dissipation Identity & Sharp Lower Bounds -/

lemma stairBregman_diss_term_nonneg {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    0 ≤ p * (p - a) * Real.log (p / a) := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp
  · rcases le_total a p with hge | hle
    · exact mul_nonneg (mul_nonneg hpos.le (by linarith))
        (Real.log_nonneg ((one_le_div ha).mpr hge))
    · have hlog : Real.log (p / a) ≤ 0 := Real.log_nonpos (div_pos hpos ha).le ((div_le_one ha).mpr hle)
      exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)) hlog

lemma stairBregman_diss_term_eq_zero_iff {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    p * (p - a) * Real.log (p / a) = 0 ↔ p = 0 ∨ p = a := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hp with rfl | hpos
    · left; rfl
    · right
      rcases mul_eq_zero.mp h with h1 | hlog
      · rcases mul_eq_zero.mp h1 with h0 | hpa
        · linarith
        · linarith
      · have hdiv1 : p / a = 1 := by
          rcases (Real.log_eq_zero.mp hlog) with h0 | h1 | hm1
          · exact absurd h0 (div_pos hpos ha).ne'
          · exact h1
          · linarith [div_pos hpos ha]
        exact (div_eq_one_iff_eq ha.ne').mp hdiv1
  · rintro (rfl | rfl)
    · simp
    · simp [div_self ha.ne']

lemma stairBregman_diss_term_ge_sq_of_ge {a p : ℝ} (ha : 0 < a) (hge : a ≤ p) :
    (p - a) ^ 2 ≤ p * (p - a) * Real.log (p / a) := by
  have hp : 0 < p := lt_of_lt_of_le ha hge
  have hlog : 1 - a / p ≤ Real.log (p / a) := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hp)
    have hinv : Real.log (a / p) = -Real.log (p / a) := by rw [← Real.log_inv, inv_div]
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg hp.le (sub_nonneg.mpr hge))
  have hlhs : p * (p - a) * (1 - a / p) = (p - a) ^ 2 := by field_simp [hp.ne']
  linarith

lemma stairBregman_diss_term_ge_weighted_sq_of_le {a p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hle : p ≤ a) :
    p * (a - p) ^ 2 / a ≤ p * (p - a) * Real.log (p / a) := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp
  · have hlog : 1 - p / a ≤ -Real.log (p / a) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos ha)
      linarith
    have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg hpos.le (sub_nonneg.mpr hle))
    have hlhs : p * (a - p) * (1 - p / a) = p * (a - p) ^ 2 / a := by field_simp [ha.ne']
    linarith

lemma stairBregman_diss_term_ge_half_sq_of_ge_half {a p : ℝ} (ha : 0 < a) (hhalf : a / 2 ≤ p) :
    (1 / 2 : ℝ) * (p - a) ^ 2 ≤ p * (p - a) * Real.log (p / a) := by
  rcases le_total a p with hge | hle
  · linarith [stairBregman_diss_term_ge_sq_of_ge ha hge, sq_nonneg (p - a)]
  · have h1 := stairBregman_diss_term_ge_weighted_sq_of_le ha (by linarith) hle
    have h2 : (1 / 2 : ℝ) * (p - a) ^ 2 ≤ p * (a - p) ^ 2 / a := by
      rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (a - p)]
    linarith

lemma stairBregmanDiss_nonneg {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ i : Fin K, 0 < α i) (hw : ∀ i : Fin K, 0 ≤ w i) :
    0 ≤ stairBregmanDiss α w :=
  Finset.sum_nonneg fun m _ =>
    stairBregman_diss_term_nonneg (hα m) (prefixProdW_nonneg_of_nonneg_d57 hw m.val)

/-- On `{∀ m, 1/2 ≤ p_m}` (unit target `α = 1`), the Bregman dissipation dominates the MSE loss. -/
theorem stairBregmanDiss_ge_loss_of_ge_half {K : ℕ} {w : Fin K → ℝ}
    (hhalf : ∀ m : Fin K, 1 / 2 ≤ prefixProdW w m.val) :
    staircaseLoss (fun _ => 1) w ≤ stairBregmanDiss (fun _ => 1) w := by
  unfold staircaseLoss stairBregmanDiss
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ =>
    stairBregman_diss_term_ge_half_sq_of_ge_half one_pos (by linarith [hhalf m])

/-- **Exact Bregman Entropy Dissipation Identity (`∀ K, α > 0, w ∈ ℝ^K`)**:
Along ANY differentiable gradient-flow trajectory of the `K`-staircase (even with zeros!),
`d/dt stairBregman α (w t) = - stairBregmanDiss α (w t) = - ∑_m p_m (p_m - α_m) log(p_m / α_m)`. -/
theorem hasDerivAt_stairBregman_comp {K : ℕ} {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w : ℝ → Fin K → ℝ} {t : ℝ}
    (hw : ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad α (w t) i) t) :
    HasDerivAt (fun τ => stairBregman α (w τ)) (-stairBregmanDiss α (w t)) t := by
  have hd : HasDerivAt (fun τ => stairBregman α (w τ))
      (∑ i : Fin K, w t i * Real.log (w t i / targetW α i) * stairNegGrad α (w t) i) t :=
    HasDerivAt.fun_sum fun i _ =>
      by simpa [Function.comp_def] using (hasDerivAt_stairBregmanPhi (targetW_pos hα i) (w t i)).comp t (hw i)
  refine hd.congr_deriv ?_
  calc ∑ i : Fin K, w t i * Real.log (w t i / targetW α i) * stairNegGrad α (w t) i
      = ∑ i : Fin K, Real.log (w t i / targetW α i) * (w t i * stairNegGrad α (w t) i) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i : Fin K, Real.log (w t i / targetW α i) *
          (∑ m : Fin K, if i.val ≤ m.val then
            (α m - prefixProdW (w t) m.val) * prefixProdW (w t) m.val else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [staircase_coord_energy_eq]
    _ = ∑ i : Fin K, ∑ m : Fin K,
          if i.val ≤ m.val then
            (α m - prefixProdW (w t) m.val) * prefixProdW (w t) m.val *
              Real.log (w t i / targetW α i) else 0 :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> ring
    _ = ∑ m : Fin K, ∑ i : Fin K,
          if i.val ≤ m.val then
            (α m - prefixProdW (w t) m.val) * prefixProdW (w t) m.val *
              Real.log (w t i / targetW α i) else 0 := Finset.sum_comm
    _ = ∑ m : Fin K,
          (α m - prefixProdW (w t) m.val) * prefixProdW (w t) m.val *
            (∑ i : Fin K, if i.val ≤ m.val then Real.log (w t i / targetW α i) else 0) :=
        Finset.sum_congr rfl fun m _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> ring
    _ = ∑ m : Fin K,
          (α m - prefixProdW (w t) m.val) * prefixProdW (w t) m.val *
            Real.log (prefixProdW (w t) m.val / α m) :=
        Finset.sum_congr rfl fun m _ => log_div_mul_log_eq_sum hα m
    _ = -stairBregmanDiss α (w t) := by
        unfold stairBregmanDiss; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### 3. Norm/Lipschitz Bounds, Nonnegativity & Unique Critical Point (`∀ α > 0`) -/

private lemma finset_prod_abs_le_pow_d57 {ι : Type*} (S : Finset ι) {u : ι → ℝ} {R : ℝ}
    (_hR : 1 ≤ R) (hu : ∀ j ∈ S, |u j| ≤ R) :
    |∏ j ∈ S, u j| ≤ R ^ S.card := by
  rw [Finset.abs_prod]
  calc ∏ j ∈ S, |u j| ≤ ∏ _j ∈ S, R := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hu
    _ = R ^ S.card := by simp

private lemma finset_prod_sub_abs_le_d57 {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {u v : ι → ℝ} {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hu : ∀ j ∈ S, |u j| ≤ R) (hv : ∀ j ∈ S, |v j| ≤ R)
    (huv : ∀ j ∈ S, |u j - v j| ≤ D) :
    |∏ j ∈ S, u j - ∏ j ∈ S, v j| ≤ (S.card : ℝ) * R ^ S.card * D := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hua := hu a (Finset.mem_insert_self a s)
    have hva := hv a (Finset.mem_insert_self a s)
    have huva := huv a (Finset.mem_insert_self a s)
    have hpu := finset_prod_abs_le_pow_d57 s hR (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    have hsub := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      (fun j hj => huv j (Finset.mem_insert_of_mem hj))
    have hsplit : u a * (∏ j ∈ s, u j) - v a * (∏ j ∈ s, v j) =
        (u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - (∏ j ∈ s, v j)) := by ring
    rw [hsplit]
    have hpow_le : R ^ s.card ≤ R ^ (s.card + 1) := pow_le_pow_right₀ hR (Nat.le_succ _)
    calc |(u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - (∏ j ∈ s, v j))|
        ≤ |u a - v a| * |∏ j ∈ s, u j| + |v a| * |(∏ j ∈ s, u j) - (∏ j ∈ s, v j)| := by
          refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul]
      _ ≤ D * R ^ s.card + R * ((s.card : ℝ) * R ^ s.card * D) := by gcongr
      _ = D * R ^ s.card + (s.card : ℝ) * R ^ (s.card + 1) * D := by rw [pow_succ]; ring
      _ ≤ D * R ^ (s.card + 1) + (s.card : ℝ) * R ^ (s.card + 1) * D := by gcongr
      _ = ((s.card + 1 : ℕ) : ℝ) * R ^ (s.card + 1) * D := by push_cast; ring

/-- Target magnitude envelope `M_α = 1 + ∑_i |α_i|`. -/
def alphaEnv {K : ℕ} (α : Fin K → ℝ) : ℝ := 1 + ∑ i : Fin K, |α i|

lemma alphaEnv_ge_one {K : ℕ} (α : Fin K → ℝ) : 1 ≤ alphaEnv α := by
  unfold alphaEnv; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (α i)]

lemma abs_le_alphaEnv {K : ℕ} (α : Fin K → ℝ) (i : Fin K) : |α i| ≤ alphaEnv α := by
  unfold alphaEnv
  have h := Finset.single_le_sum (f := fun j : Fin K => |α j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  linarith

def stairFieldABound {K : ℕ} (α : Fin K → ℝ) (R : ℝ) : ℝ :=
  (K : ℝ) * (alphaEnv α + R ^ K) * R ^ K

def stairFieldALip {K : ℕ} (α : Fin K → ℝ) (R : ℝ) : ℝ :=
  (K : ℝ) ^ 2 * R ^ K * (alphaEnv α + 2 * R ^ K)

theorem stairFieldA_norm_le_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairNegGrad α w‖ ≤ stairFieldABound α R := by
  have hw_i : ∀ j : Fin K, |w j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm w j) (mem_closedBall_zero_iff.mp hw)
  have hM : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
  have hbd_nn : 0 ≤ stairFieldABound α R := by unfold stairFieldABound; positivity
  refine (pi_norm_le_iff_of_nonneg hbd_nn).mpr fun i => ?_
  rw [Real.norm_eq_abs]; unfold stairNegGrad stairFieldABound
  calc |∑ m : Fin K, if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0|
      ≤ ∑ m : Fin K, |if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin K, (alphaEnv α + R ^ K) * R ^ K := Finset.sum_le_sum fun m _ => by
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte, abs_mul]
          have hp : |prefixProdW w m.val| ≤ R ^ K := by
            unfold prefixProdW; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow_d57 _ hR fun j _ => hw_i j)
              (pow_le_pow_right₀ hR (le_trans (Finset.card_le_univ _) (by simp)))
          have hq : |prodExcept w m.val i| ≤ R ^ K := by
            unfold prodExcept; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow_d57 _ hR fun j _ => hw_i j)
              (pow_le_pow_right₀ hR (le_trans (Finset.card_le_univ _) (by simp)))
          have hαp : |α m - prefixProdW w m.val| ≤ alphaEnv α + R ^ K :=
            le_trans (abs_sub _ _) (add_le_add (abs_le_alphaEnv α m) hp)
          exact mul_le_mul hαp hq (abs_nonneg _) (by positivity)
        · simp only [h, ↓reduceIte, abs_zero]; positivity
    _ = (K : ℝ) * (alphaEnv α + R ^ K) * R ^ K := by simp [mul_assoc]

theorem stairFieldA_lipschitzOnWith_closedBall {K : ℕ} (α : Fin K → ℝ) {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldALip α R, by
      have := alphaEnv_ge_one α; unfold stairFieldALip; positivity⟩
      (stairNegGrad α) (closedBall (0 : Fin K → ℝ) R) := by
  have hM : 0 ≤ alphaEnv α := by linarith [alphaEnv_ge_one α]
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  have hu_i : ∀ j : Fin K, |u j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm u j) (mem_closedBall_zero_iff.mp hu)
  have hv_i : ∀ j : Fin K, |v j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm v j) (mem_closedBall_zero_iff.mp hv)
  set D : ℝ := dist u v
  have hD_nn : 0 ≤ D := dist_nonneg
  have huv_i : ∀ j : Fin K, |u j - v j| ≤ D := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist u v j
  have hlip_nn : 0 ≤ stairFieldALip α R := by unfold stairFieldALip; positivity
  refine (dist_pi_le_iff (mul_nonneg hlip_nn hD_nn)).mpr fun i => ?_
  rw [Real.dist_eq]; unfold stairNegGrad stairFieldALip
  rw [← Finset.sum_sub_distrib]
  calc |∑ m : Fin K,
        ((if i.val ≤ m.val then (α m - prefixProdW u m.val) * prodExcept u m.val i else 0) -
         (if i.val ≤ m.val then (α m - prefixProdW v m.val) * prodExcept v m.val i else 0))|
      ≤ ∑ m : Fin K,
        |(if i.val ≤ m.val then (α m - prefixProdW u m.val) * prodExcept u m.val i else 0) -
         (if i.val ≤ m.val then (α m - prefixProdW v m.val) * prodExcept v m.val i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin K, (K : ℝ) * R ^ K * (alphaEnv α + 2 * R ^ K) * D :=
        Finset.sum_le_sum fun m _ => by
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte]
          have hcp : (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card ≤ K :=
            le_trans (Finset.card_le_univ _) (by simp)
          have hcq : (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card ≤ K :=
            le_trans (Finset.card_le_univ _) (by simp)
          have hpv : |prefixProdW v m.val| ≤ R ^ K := by
            unfold prefixProdW; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow_d57 _ hR fun j _ => hv_i j)
              (pow_le_pow_right₀ hR hcp)
          have hqu : |prodExcept u m.val i| ≤ R ^ K := by
            unfold prodExcept; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow_d57 _ hR fun j _ => hu_i j)
              (pow_le_pow_right₀ hR hcq)
          have hdp : |prefixProdW u m.val - prefixProdW v m.val| ≤ (K : ℝ) * R ^ K * D := by
            unfold prefixProdW; rw [← Finset.prod_filter, ← Finset.prod_filter]
            refine le_trans (finset_prod_sub_abs_le_d57 _ hR hD_nn
              (fun j _ => hu_i j) (fun j _ => hv_i j) (fun j _ => huv_i j)) ?_
            have hc : ((Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast hcp
            have hpw : R ^ (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card ≤ R ^ K :=
              pow_le_pow_right₀ hR hcp
            gcongr
          have hdq : |prodExcept u m.val i - prodExcept v m.val i| ≤ (K : ℝ) * R ^ K * D := by
            unfold prodExcept; rw [← Finset.prod_filter, ← Finset.prod_filter]
            refine le_trans (finset_prod_sub_abs_le_d57 _ hR hD_nn
              (fun j _ => hu_i j) (fun j _ => hv_i j) (fun j _ => huv_i j)) ?_
            have hc : ((Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast hcq
            have hpw : R ^ (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card ≤ R ^ K :=
              pow_le_pow_right₀ hR hcq
            gcongr
          have hsplit : (α m - prefixProdW u m.val) * prodExcept u m.val i -
              (α m - prefixProdW v m.val) * prodExcept v m.val i =
              -(prefixProdW u m.val - prefixProdW v m.val) * prodExcept u m.val i +
              (α m - prefixProdW v m.val) * (prodExcept u m.val i - prodExcept v m.val i) := by ring
          rw [hsplit]
          have hαv : |α m - prefixProdW v m.val| ≤ alphaEnv α + R ^ K :=
            le_trans (abs_sub _ _) (add_le_add (abs_le_alphaEnv α m) hpv)
          calc |-(prefixProdW u m.val - prefixProdW v m.val) * prodExcept u m.val i +
                (α m - prefixProdW v m.val) * (prodExcept u m.val i - prodExcept v m.val i)|
              ≤ |prefixProdW u m.val - prefixProdW v m.val| * |prodExcept u m.val i| +
                |α m - prefixProdW v m.val| * |prodExcept u m.val i - prodExcept v m.val i| := by
                refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_neg, abs_mul]
            _ ≤ ((K : ℝ) * R ^ K * D) * R ^ K + (alphaEnv α + R ^ K) * ((K : ℝ) * R ^ K * D) := by gcongr
            _ = (K : ℝ) * R ^ K * (alphaEnv α + 2 * R ^ K) * D := by ring
        · simp only [h, ↓reduceIte, sub_self, abs_zero]; positivity
    _ = (K : ℝ) ^ 2 * R ^ K * (alphaEnv α + 2 * R ^ K) * D := by simp; ring

private lemma hasDerivAt_posPartSq_d57 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, max_self, mul_zero]
    simp only [zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hnn : 0 ≤ max 0 h := le_max_left 0 h
    have hle : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h))]
    nlinarith [sq_abs h]
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun t => t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).congr_of_eventuallyEq hev

/-- General nonnegativity preservation for ANY `α ≥ 0` and ANY `w(0) ≥ 0` on `[0, T]`. -/
private lemma staircase_arb_alpha_Icc_nonneg {K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ m : Fin K, 0 ≤ α m) {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K,
      HasDerivWithinAt (fun τ => w τ i) (stairNegGrad α (w t) i) (Icc 0 T) t)
    (hw0 : ∀ i : Fin K, 0 ≤ w 0 i) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, 0 ≤ w t i := by
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Icc 0 T) :=
    fun i s hs => (hode s hs i).continuousWithinAt
  have hbd_each : ∀ i : Fin K, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) T, |w s i| ≤ M := fun i => by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hcont_i i).abs
    exact ⟨|w s₀ i|, fun s hs => hs₀ hs⟩
  choose M hM using hbd_each
  set B : ℝ := 1 + ∑ i : Fin K, |M i|
  have hB1 : 1 ≤ B := by
    dsimp only [B]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (M i)]
  have hw_le_B : ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Fin K, |w s i| ≤ B := fun s hs i => by
    have h1 := hM i s hs; have h2 := le_abs_self (M i)
    have h3 := Finset.single_le_sum (f := fun j : Fin K => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [B]; linarith
  set Ma : ℝ := alphaEnv α
  have hMa1 : 1 ≤ Ma := alphaEnv_ge_one α
  set C : ℝ := 2 * (K : ℝ) ^ 2 * Ma * B ^ K
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let E : ℝ → ℝ := fun s => ∑ i : Fin K, (max 0 (-w s i)) ^ 2
  let φ : ℝ → ℝ := fun s => Real.exp (-C * s) * E s
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_finset_sum _ fun i _ => (ContinuousOn.sup continuousOn_const (hcont_i i).neg).pow 2)
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        have hEd : HasDerivAt E (∑ i : Fin K, 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i)) s :=
          HasDerivAt.fun_sum fun i _ =>
            by simpa [Function.comp_def] using (hasDerivAt_posPartSq_d57 (-w s i)).comp s (((hode s hsI i).hasDerivAt hmem).fun_neg)
        have hexpd : HasDerivAt (fun τ => Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s :=
          (((hasDerivAt_id s).const_mul (-C)).exp).congr_deriv (by dsimp only [id]; ring)
        exact (hexpd.fun_mul hEd).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        have hEd : HasDerivAt E (∑ i : Fin K, 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i)) s :=
          HasDerivAt.fun_sum fun i _ =>
            by simpa [Function.comp_def] using (hasDerivAt_posPartSq_d57 (-w s i)).comp s (((hode s hsI i).hasDerivAt hmem).fun_neg)
        have hexpd : HasDerivAt (fun τ => Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s :=
          (((hasDerivAt_id s).const_mul (-C)).exp).congr_deriv (by dsimp only [id]; ring)
        rw [(hexpd.fun_mul hEd).deriv]
        have hE_bd : ∑ i : Fin K, 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i) ≤ C * E s := by
          have hcoord : ∀ i : Fin K,
              2 * max 0 (-w s i) * (-stairNegGrad α (w s) i) ≤
                (K : ℝ) * Ma * B ^ K * ((K : ℝ) * (max 0 (-w s i)) ^ 2 + E s) := fun i => by
            by_cases hneg : w s i < 0
            · have hmax_eq : max 0 (-w s i) = -w s i := max_eq_right (by linarith)
              have hgrad_bd : -stairNegGrad α (w s) i ≤
                  (K : ℝ) * Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r) := by
                unfold stairNegGrad; rw [← Finset.sum_neg_distrib]
                calc ∑ m : Fin K, -(if i.val ≤ m.val then
                        (α m - prefixProdW (w s) m.val) * prodExcept (w s) m.val i else 0)
                    ≤ ∑ _m : Fin K, Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r) :=
                      Finset.sum_le_sum fun m _ => by
                        have hsnn : 0 ≤ Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r) :=
                          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
                        by_cases h : i.val ≤ m.val
                        · simp only [h, ↓reduceIte]
                          have hfac := prefixProdW_eq_mul_prodExcept_d57 (w s) m.val i h
                          have hdrop : -(α m - prefixProdW (w s) m.val) * prodExcept (w s) m.val i ≤
                              -(α m * prodExcept (w s) m.val i) := by
                            rw [hfac]; nlinarith [sq_nonneg (prodExcept (w s) m.val i)]
                          have hq_lb : -prodExcept (w s) m.val i ≤ B ^ K * ∑ r : Fin K, max 0 (-w s r) := by
                            set S := Finset.univ.filter (fun r : Fin K => r.val ≤ m.val ∧ r ≠ i)
                            by_cases hall : ∀ r ∈ S, 0 ≤ w s r
                            · have hqnn : 0 ≤ prodExcept (w s) m.val i := by
                                unfold prodExcept; rw [← Finset.prod_filter]; exact Finset.prod_nonneg hall
                              have : 0 ≤ B ^ K * ∑ r : Fin K, max 0 (-w s r) :=
                                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
                              linarith
                            · push_neg at hall
                              obtain ⟨j, hjS, hjneg⟩ := hall
                              have hqeq : prodExcept (w s) m.val i = w s j * ∏ r ∈ S.erase j, w s r := by
                                unfold prodExcept; rw [← Finset.prod_filter]
                                exact (Finset.mul_prod_erase S (fun r => w s r) hjS).symm
                              have hrest : |∏ r ∈ S.erase j, w s r| ≤ B ^ K :=
                                le_trans (finset_prod_abs_le_pow_d57 _ hB1 fun r _ => hw_le_B s hsI r)
                                  (pow_le_pow_right₀ hB1 (le_trans (Finset.card_le_univ _) (by simp)))
                              have hq1 : -prodExcept (w s) m.val i ≤ B ^ K * max 0 (-w s j) := by
                                rw [hqeq, max_eq_right (by linarith)]
                                have hle := le_abs_self (-(w s j * ∏ r ∈ S.erase j, w s r))
                                rw [abs_neg, abs_mul, abs_of_neg hjneg] at hle
                                exact le_trans hle (by
                                  rw [mul_comm (B ^ K)]
                                  exact mul_le_mul_of_nonneg_left hrest (by linarith))
                              have hsingle : max 0 (-w s j) ≤ ∑ r : Fin K, max 0 (-w s r) :=
                                Finset.single_le_sum (f := fun r : Fin K => max 0 (-w s r))
                                  (fun _ _ => le_max_left 0 _) (Finset.mem_univ j)
                              exact le_trans hq1 (mul_le_mul_of_nonneg_left hsingle (by positivity))
                          have hαm : α m ≤ Ma := le_trans (le_abs_self _) (abs_le_alphaEnv α m)
                          have h1 : -(α m * prodExcept (w s) m.val i) = α m * (-prodExcept (w s) m.val i) := by ring
                          calc -((α m - prefixProdW (w s) m.val) * prodExcept (w s) m.val i)
                              ≤ α m * (-prodExcept (w s) m.val i) := by linarith
                            _ ≤ α m * (B ^ K * ∑ r : Fin K, max 0 (-w s r)) :=
                                mul_le_mul_of_nonneg_left hq_lb (hα m)
                            _ ≤ Ma * (B ^ K * ∑ r : Fin K, max 0 (-w s r)) :=
                                mul_le_mul_of_nonneg_right hαm
                                  (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left 0 _))
                            _ = Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r) := by ring
                        · simp only [h, ↓reduceIte, neg_zero]; exact hsnn
                  _ = (K : ℝ) * Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r) := by simp [mul_assoc]
              have hcs : 2 * max 0 (-w s i) * ∑ r : Fin K, max 0 (-w s r) ≤
                  (K : ℝ) * (max 0 (-w s i)) ^ 2 + E s := by
                have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun r _ =>
                  (show 2 * max 0 (-w s i) * max 0 (-w s r) ≤
                    (max 0 (-w s i)) ^ 2 + (max 0 (-w s r)) ^ 2 by
                    nlinarith [sq_nonneg (max 0 (-w s i) - max 0 (-w s r))])
                rw [← Finset.mul_sum, Finset.sum_add_distrib] at this
                simpa [E] using this
              calc 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i)
                  ≤ 2 * max 0 (-w s i) * ((K : ℝ) * Ma * B ^ K * ∑ r : Fin K, max 0 (-w s r)) :=
                    mul_le_mul_of_nonneg_left hgrad_bd (by linarith [le_max_left 0 (-w s i)])
                _ = (K : ℝ) * Ma * B ^ K * (2 * max 0 (-w s i) * ∑ r : Fin K, max 0 (-w s r)) := by ring
                _ ≤ (K : ℝ) * Ma * B ^ K * ((K : ℝ) * (max 0 (-w s i)) ^ 2 + E s) :=
                    mul_le_mul_of_nonneg_left hcs (by positivity)
            · push_neg at hneg; rw [max_eq_left (by linarith)]; simp only [mul_zero, zero_mul]
              exact mul_nonneg (by positivity) (add_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun i _ => hcoord i
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have : (K : ℝ) * Ma * B ^ K * ((K : ℝ) * E s + (K : ℝ) * E s) = C * E s := by
            dsimp only [C]; ring
          linarith
        have hEnn : 0 ≤ E s := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have : -C * Real.exp (-C * s) * E s + Real.exp (-C * s) *
            (∑ i : Fin K, 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i)) =
            Real.exp (-C * s) * ((∑ i : Fin K, 2 * max 0 (-w s i) * (-stairNegGrad α (w s) i)) - C * E s) := by ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht i
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun j _ => by
    rw [max_eq_left (by linarith [hw0 j])]; norm_num
  have hφt : φ t ≤ 0 := by simpa [φ, hE0] using hφ_anti ⟨le_rfl, hT⟩ ht ht.1
  have hEt : E t ≤ 0 := by
    have hexp : 0 < Real.exp (-C * t) := Real.exp_pos _
    dsimp only [φ] at hφt; nlinarith
  have hsq0 : (max 0 (-w t i)) ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun j : Fin K => (max 0 (-w t j)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hEt
  have hm0 : max 0 (-w t i) = 0 := by nlinarith [le_max_left 0 (-w t i)]
  linarith [le_max_right 0 (-w t i)]

private lemma hasDerivWithinAt_glue_Icc_d57 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g f' g' : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hmatch : f b = g b) (hf'b : f' b = g' b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (g' t) (Icc b c) t) :
    let h : ℝ → E := fun t => if t ≤ b then f t else g t
    ∀ t ∈ Icc a c, HasDerivWithinAt h (if t ≤ b then f' t else g' t) (Icc a c) t := by
  intro h t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hf_ac : HasDerivWithinAt f (f' t) (Icc a c) t :=
      (hf t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hxc.1, hx.le⟩)
    exact hf_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
      simp [h, (mem_Iio.mp hx).le]) (by simp [h, hlt.le])
  · simp only [le_refl, ↓reduceIte]
    have h1 : HasDerivWithinAt h (f' t) (Icc a t) t :=
      (hf t ⟨hab, le_rfl⟩).congr (fun x hx => by simp [h, hx.2]) (by simp [h])
    have h2 : HasDerivWithinAt h (f' t) (Icc t c) t := by
      rw [hf'b]
      refine (hg t ⟨le_rfl, hbc⟩).congr (fun x hx => ?_) (by simp [h, hmatch])
      by_cases hxb : x ≤ t
      · have : x = t := le_antisymm hxb hx.1; subst this; simp [h, hmatch]
      · simp [h, hxb]
    simpa [Icc_union_Icc_eq_Icc hab hbc] using h1.union h2
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hg_ac : HasDerivWithinAt g (g' t) (Icc a c) t :=
      (hg t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hx.le, hxc.2⟩)
    exact hg_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
      simp [h, not_le.mpr (mem_Ioi.mp hx)]) (by simp [h, not_le.mpr hgt])

/-- Positive lower bound on `stairNegGrad α w i` whenever `w i = 0` and all `j < i` are positive. -/
private lemma stairNegGrad_ge_of_first_zero {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ m : Fin K, 0 < α m) (hw_nn : ∀ j : Fin K, 0 ≤ w j)
    (i : Fin K) (hi0 : w i = 0) (hprev : ∀ j : Fin K, j.val < i.val → 0 < w j) :
    (∏ j : Fin K, if j.val < i.val then w j else 1) * α i ≤ stairNegGrad α w i := by
  unfold stairNegGrad
  have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin K)))
    (f := fun m : Fin K => if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0)
    (fun m _ => by
      by_cases hm : i.val ≤ m.val
      · simp only [hm, ↓reduceIte]
        rw [prefixProdW_eq_zero_of_coord_zero w m.val i hm hi0, sub_zero]
        apply mul_nonneg (hα m).le
        unfold prodExcept
        exact Finset.prod_nonneg fun j _ => by
          by_cases hj : j.val ≤ m.val ∧ j ≠ i
          · rw [if_pos hj]; exact hw_nn j
          · rw [if_neg hj]; norm_num
      · simp [hm]) (Finset.mem_univ i)
  have hval : (if i.val ≤ i.val then (α i - prefixProdW w i.val) * prodExcept w i.val i else 0) =
      (∏ j : Fin K, if j.val < i.val then w j else 1) * α i := by
    simp only [le_refl, ↓reduceIte, prefixProdW_eq_zero_of_coord_zero w i.val i le_rfl hi0, sub_zero]
    have hpe : prodExcept w i.val i = ∏ j : Fin K, if j.val < i.val then w j else 1 := by
      unfold prodExcept; refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hlt : j.val < i.val
      · rw [if_pos ⟨hlt.le, fun heq => by subst heq; omega⟩, if_pos hlt]
      · rw [if_neg (fun ⟨hle, hne⟩ => hlt (lt_of_le_of_ne hle fun hv => hne (Fin.ext hv))), if_neg hlt]
    rw [hpe]; ring
  linarith

/-- **Unique Nonnegative Critical Point (`∀ K, α > 0`)**:
If `w ≥ 0` and `stairNegGrad α w = 0`, then `w = targetW α`. -/
theorem staircase_arb_alpha_unique_nonneg_crit {K : ℕ} {α w : Fin K → ℝ}
    (hα : ∀ m : Fin K, 0 < α m) (hw_nn : ∀ j : Fin K, 0 ≤ w j)
    (hcrit : ∀ i : Fin K, stairNegGrad α w i = 0) :
    w = targetW α := by
  have hw_pos : ∀ i : Fin K, 0 < w i := by
    suffices h : ∀ (n : ℕ) (hn : n < K), 0 < w ⟨n, hn⟩ from fun i => h i.val i.isLt
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_contra hnp
      have hz : w ⟨n, hn⟩ = 0 := le_antisymm (not_lt.mp hnp) (hw_nn ⟨n, hn⟩)
      have hprev : ∀ j : Fin K, j.val < n → 0 < w j := fun j hj => ih j.val hj j.isLt
      have hlb := stairNegGrad_ge_of_first_zero hα hw_nn ⟨n, hn⟩ hz hprev
      have hprod_pos : 0 < ∏ j : Fin K, if j.val < n then w j else 1 :=
        Finset.prod_pos fun j _ => by
          by_cases hj : j.val < n
          · simp [hj, hprev j hj]
          · simp [hj]
      linarith [hcrit ⟨n, hn⟩, mul_pos hprod_pos (hα ⟨n, hn⟩)]
  have hp_eq : ∀ i : Fin K, prefixProdW w i.val = α i := fun i => by
    have hdiff : (α i - prefixProdW w i.val) * prefixProdW w i.val = 0 := by
      by_cases hn : i.val + 1 < K
      · have h := staircase_adj_balance_diff α w i hn
        dsimp only at h; rw [hcrit i, hcrit ⟨i.val + 1, hn⟩, mul_zero, mul_zero, sub_self] at h
        exact h.symm
      · have h := staircase_coord_energy_eq α w i
        rw [hcrit i, mul_zero] at h
        rw [Finset.sum_eq_single i] at h
        · simpa using h.symm
        · intro m _ hm
          have : ¬ i.val ≤ m.val := fun hle => hm (Fin.ext (by omega))
          simp [this]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hppos : 0 < prefixProdW w i.val :=
      prefixProdW_pos_of_coords_pos w i.val fun j _ => hw_pos j
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith
    · linarith
  ext i
  by_cases hi : i.val = 0
  · have hpi := hp_eq i
    have hpe : prefixProdW w i.val = w i := by
      unfold prefixProdW
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; have : ¬ j.val ≤ i.val := fun hle => hj (Fin.ext (by omega)); simp [this]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hpe] at hpi; simp [targetW, hi, hpi]
  · have hstep := prefixProdW_step_mul_d57 w i hi
    have hpi := hp_eq i
    have hprev := hp_eq ⟨i.val - 1, by omega⟩
    have hprev_pos : 0 < α ⟨i.val - 1, by omega⟩ := hα _
    rw [hpi, hprev] at hstep
    simp only [targetW, hi, ↓reduceDIte]
    exact eq_div_of_mul_eq hprev_pos.ne' hstep.symm

/-! ### 4. Unconditional `FULL_TARGET` Global Well-Posedness & Convergence (`∀ K, α > 0, w₀ ≥ 0`) -/

private structure StairSolAPrefix {K : ℕ} (α : Fin K → ℝ) (B Δ : ℝ) (w₀ : Fin K → ℝ) (n : ℕ) where
  fn : ℝ → Fin K → ℝ
  h0 : fn 0 = w₀
  hderiv : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ),
    HasDerivWithinAt fn (stairNegGrad α (fn t)) (Icc 0 ((n : ℝ) * Δ)) t
  hbd : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), ∀ i : Fin K, 0 ≤ fn t i ∧ fn t i ≤ B

/-- **Unconditional `FULL_TARGET` All-`K` Arbitrary-Target Global Well-Posedness & Convergence**:
For ALL `K : ℕ`, ALL positive targets `α : Fin K → ℝ` (`∀ i, 0 < α i`), and ALL nonnegative
initializations `w₀ : Fin K → ℝ` (`∀ i, 0 ≤ w₀ i`), with ZERO `hode`, `hnn`, `hbound`, `htail`,
or `hL_hit` assumptions:
1. Existence & uniqueness of the global forward-time trajectory `w` on `Ici 0` (with genuine
   `HasDerivAt` for all `t > 0`).
2. Global nonnegativity AND instant strict positivity `∀ t > 0, ∀ i, 0 < w t i ∧ 0 < p_i(t)`.
3. Monotone Bregman entropy decay `V_α(w t) ≤ V_α(w s)` (`0 ≤ s ≤ t`), exact `O(K)` RMS weight
   bound `∑_i (w t i)^2 ≤ 4 V_α(w₀) + exp 2 * ∑_i (targetW α i)^2`, and exact FTC dissipation
   identity `∫ τ in 0..t, stairBregmanDiss α (w τ) = V_α(w₀) - V_α(w t)`.
4. Global convergence `V_α(w t) → 0`, `staircaseLoss α (w t) → 0`, and `∀ i, w t i → targetW α i`.
5. When `α ≡ 1`, finite-time capture `{L ≤ 1/8}` with `K`-independent `exp(-(t - T₀) / 72)` tail. -/
theorem staircase_all_K_arb_alpha_well_posed_and_global_conv {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ i : Fin K, 0 < α i)
    {w₀ : Fin K → ℝ} (hw₀ : ∀ i : Fin K, 0 ≤ w₀ i) :
    let Bsq : ℝ := 4 * stairBregman α w₀ + Real.exp 2 * ∑ i : Fin K, targetW α i ^ 2
    let B : ℝ := Real.sqrt Bsq
    ∃ w : ℝ → Fin K → ℝ,
      w 0 = w₀ ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairNegGrad α (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, u 0 = w₀ →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairNegGrad α (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B) ∧
      (∀ t > 0, ∀ i : Fin K, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → stairBregman α (w t) ≤ stairBregman α (w s)) ∧
      (∀ t ≥ 0, ∑ i : Fin K, w t i ^ 2 ≤ Bsq) ∧
      (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
        stairBregman α w₀ - stairBregman α (w t)) ∧
      Tendsto (fun t => stairBregman α (w t)) atTop (𝓝 0) ∧
      Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 (targetW α i))) ∧
      ((∀ i : Fin K, α i = 1) → ∃ T₀ ≥ 0, staircaseLoss α (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss α (w t) ≤ staircaseLoss α (w T₀) * Real.exp (-((t - T₀) / 72))) := by
  intro Bsq B
  have hBsq_nn : 0 ≤ Bsq := by
    dsimp only [Bsq]
    exact add_nonneg (mul_nonneg (by norm_num) (stairBregman_nonneg hα w₀))
      (mul_nonneg (Real.exp_pos 2).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hw₀_le_B : ∀ i : Fin K, 0 ≤ w₀ i ∧ w₀ i ≤ B := fun i => by
    refine ⟨hw₀ i, ?_⟩
    have h1 : w₀ i ^ 2 ≤ ∑ j : Fin K, w₀ j ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K => w₀ j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j : Fin K, w₀ j ^ 2 ≤ Bsq := stairBregman_coercive hα w₀
    rw [show B = Real.sqrt Bsq from rfl]
    nlinarith [Real.sq_sqrt hBsq_nn, hw₀ i, Real.sqrt_nonneg Bsq]
  -- Helper: on any [0, T], nonnegativity + Bregman monotonicity + RMS confinement
  have hapriori : ∀ {T : ℝ} (_hT : 0 ≤ T) {f : ℝ → Fin K → ℝ}, f 0 = w₀ →
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K,
        HasDerivWithinAt (fun τ => f τ i) (stairNegGrad α (f t) i) (Icc 0 T) t) →
      ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, 0 ≤ f t i ∧ f t i ≤ B := by
    intro T hT f hf0 hfd
    have hnn := staircase_arb_alpha_Icc_nonneg (fun m => (hα m).le) hT hfd (fun i => by rw [hf0]; exact hw₀ i)
    have hcont : ContinuousOn (fun s => stairBregman α (f s)) (Icc 0 T) :=
      (continuous_stairBregman hα).comp_continuousOn
        (continuousOn_pi.mpr fun i s hs => (hfd s hs i).continuousWithinAt)
    have hanti : AntitoneOn (fun s => stairBregman α (f s)) (Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
        (fun s hs => by
          have hsI : s ∈ Icc 0 T := interior_subset hs
          have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
          exact (hasDerivAt_stairBregman_comp hα (fun i => (hfd s hsI i).hasDerivAt hmem)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hsI : s ∈ Icc 0 T := interior_subset hs
          have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
          rw [(hasDerivAt_stairBregman_comp hα (fun i => (hfd s hsI i).hasDerivAt hmem)).deriv]
          linarith [stairBregmanDiss_nonneg hα (hnn s hsI)]
    intro t ht i
    refine ⟨hnn t ht i, ?_⟩
    have hVt : stairBregman α (f t) ≤ stairBregman α w₀ := by
      simpa [hf0] using hanti ⟨le_rfl, hT⟩ ht ht.1
    have hsum : ∑ j : Fin K, f t j ^ 2 ≤ Bsq := by
      have hc := stairBregman_coercive hα (f t); dsimp only [Bsq]; linarith
    have h1 : f t i ^ 2 ≤ ∑ j : Fin K, f t j ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin K => f t j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [Real.sq_sqrt hBsq_nn, hnn t ht i, Real.sqrt_nonneg Bsq]
  -- Picard-Lindelöf uniform step gluing on [0, ∞)
  set R : ℝ := B + 1
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith
  set L : ℝ := stairFieldABound α R
  have hL_nn : 0 ≤ L := by
    have := alphaEnv_ge_one α; dsimp only [L]; unfold stairFieldABound; positivity
  set Δ : ℝ := 1 / (L + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hLΔ_le1 : L * Δ ≤ 1 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hbd_step : ∀ x : Fin K → ℝ, (∀ i : Fin K, 0 ≤ x i ∧ x i ≤ B) →
      ∀ t₀ : ℝ, ∃ γ : ℝ → Fin K → ℝ, γ t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + Δ), HasDerivWithinAt γ (stairNegGrad α (γ t)) (Icc t₀ (t₀ + Δ)) t := by
    intro x hx t₀
    have hx_norm : ‖x‖ ≤ B := (pi_norm_le_iff_of_nonneg hB_nn).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]; exact (hx i).2
    have hsub : closedBall x (1 : ℝ≥0) ⊆ closedBall (0 : Fin K → ℝ) R := fun y hy => by
      rw [mem_closedBall_zero_iff]
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add (by simpa [dist_eq_norm] using mem_closedBall.mp hy) hx_norm
        _ = R := by dsimp only [R]; ring
    have hpl : IsPicardLindelof (fun _ => stairNegGrad α)
        (tmin := t₀) (tmax := t₀ + Δ) ⟨t₀, le_rfl, by linarith⟩
        x 1 0 ⟨L, hL_nn⟩ ⟨stairFieldALip α R, by
          have := alphaEnv_ge_one α; unfold stairFieldALip; positivity⟩ :=
      IsPicardLindelof.of_time_independent
        (fun y hy => stairFieldA_norm_le_closedBall α hR_ge1 (hsub hy))
        ((stairFieldA_lipschitzOnWith_closedBall α hR_ge1).mono hsub)
        (by
          simp only [NNReal.coe_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            add_sub_cancel_left, sub_self, max_eq_left hΔ_pos.le]
          exact hLΔ_le1)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  let stepFn : ∀ (n : ℕ) (prev : StairSolAPrefix α B Δ w₀ n),
      {s : StairSolAPrefix α B Δ w₀ (n + 1) // ∀ t ≤ (n : ℝ) * Δ, s.fn t = prev.fn t} := fun n prev => by
    let t₀ : ℝ := (n : ℝ) * Δ
    let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
    have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
    have ht₁_eq : t₁ = t₀ + Δ := by dsimp only [t₀, t₁]; push_cast; ring
    have hex := hbd_step (prev.fn t₀) (prev.hbd t₀ (Set.right_mem_Icc.mpr ht₀_nn)) t₀
    let γ : ℝ → Fin K → ℝ := Classical.choose hex
    have hγ := Classical.choose_spec hex
    let h : ℝ → Fin K → ℝ := fun t => if t ≤ t₀ then prev.fn t else γ t
    have hh_d : ∀ t ∈ Icc (0 : ℝ) t₁,
        HasDerivWithinAt h (stairNegGrad α (h t)) (Icc 0 t₁) t := by
      have hg := hasDerivWithinAt_glue_Icc_d57 (a := 0) (b := t₀) (c := t₁)
        (f' := fun t => stairNegGrad α (prev.fn t)) (g' := fun t => stairNegGrad α (γ t))
        ht₀_nn (by linarith) hγ.1.symm (by dsimp only [γ]; rw [hγ.1])
        prev.hderiv (by simpa only [ht₁_eq] using hγ.2)
      intro t ht; refine (hg t ht).congr_deriv ?_; by_cases hle : t ≤ t₀ <;> simp [h, hle]
    have hh0 : h 0 = w₀ := by dsimp only [h]; rw [if_pos ht₀_nn]; exact prev.h0
    have hh_bd := hapriori (by dsimp only [t₁]; positivity) hh0
      (fun t ht i => hasDerivWithinAt_pi.mp (hh_d t ht) i)
    exact ⟨⟨h, hh0, hh_d, hh_bd⟩, fun t ht => by dsimp only [h]; exact if_pos ht⟩
  let base : StairSolAPrefix α B Δ w₀ 0 :=
    ⟨fun _ => w₀, rfl,
      fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; have : Icc (0 : ℝ) ((0 : ℕ) * Δ) = {0} := by simp
        rw [this, hasDerivWithinAt_iff_tendsto_slope]; simp,
      fun _ _ => hw₀_le_B⟩
  let seq : ∀ n : ℕ, StairSolAPrefix α B Δ w₀ n :=
    Nat.rec base (fun n prev => (stepFn n prev).val)
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * Δ, (seq n).fn t = (seq m).fn t := by
    intro m n hmn; induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * Δ := le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hΔ_pos.le)
      rw [(stepFn k (seq k)).property t htk, ih t ht]
  let w : ℝ → Fin K → ℝ := fun t => if t ≤ 0 then w₀ else (seq ⌈t / Δ⌉₊).fn t
  have hw_eq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), w t = (seq n).fn t := by
    intro n t ht
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht.1; subst this; simp [w, (seq n).h0]
    · simp only [w, ht0, ↓reduceIte]
      have hm_le : ⌈t / Δ⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hΔ_pos).mpr ht.2)
      have ht_le : t ≤ (⌈t / Δ⌉₊ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (t / Δ))
      exact (hagree hm_le t ht_le).symm
  have hw0 : w 0 = w₀ := by simp [w]
  have hw_d_pi : ∀ t ≥ 0, HasDerivWithinAt w (stairNegGrad α (w t)) (Ici 0) t := by
    intro t ht
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_lt : t < (n : ℝ) * Δ :=
      (div_lt_iff₀ hΔ_pos).mp (by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)])
    have hmem : t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ) := ⟨ht, ht_lt.le⟩
    have hd_Ici : HasDerivWithinAt (seq n).fn (stairNegGrad α ((seq n).fn t)) (Ici 0) t :=
      ((seq n).hderiv t hmem).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
        exact ⟨hxi, hx.le⟩)
    rw [hw_eq n t hmem]
    refine hd_Ici.congr_of_eventuallyEq ?_ (hw_eq n t hmem)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
    exact hw_eq n x ⟨hxi, hx.le⟩
  have hw_pos_d : ∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t :=
    fun t ht => (hw_d_pi t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hw_d : ∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => w τ i) (stairNegGrad α (w t) i) (Ici 0) t :=
    fun t ht i => hasDerivWithinAt_pi.mp (hw_d_pi t ht) i
  have hw_di : ∀ t > 0, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad α (w t) i) t :=
    fun t ht i => hasDerivAt_pi.mp (hw_pos_d t ht) i
  have hw_bd : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B := fun t ht i => by
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_le : t ≤ (n : ℝ) * Δ :=
      (div_le_iff₀ hΔ_pos).mp (by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)])
    rw [hw_eq n t ⟨ht, ht_le⟩]; exact (seq n).hbd t ⟨ht, ht_le⟩ i
  have hw_nn : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i := fun t ht i => (hw_bd t ht i).1
  have hcont_w : ContinuousOn w (Ici 0) := fun t ht => (hw_d_pi t ht).continuousWithinAt
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun τ => w τ i) (Ici 0) :=
    fun i t ht => (hw_d t ht i).continuousWithinAt
  -- Uniqueness on Ici 0
  have hw_unique : ∀ u : ℝ → Fin K → ℝ, u 0 = w₀ →
      (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairNegGrad α (u t) i) (Ici 0) t) →
      ∀ t ≥ 0, u t = w t := by
    intro u hu0 hu_d t ht
    set T : ℝ := t + 1
    have hu_pi : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (stairNegGrad α (u s)) (Ici 0) s :=
      fun s hs => hasDerivWithinAt_pi.mpr (hu_d s hs.1)
    have hu_cont : ContinuousOn u (Icc 0 T) := fun s hs =>
      ((hu_pi s hs).mono Icc_subset_Ici_self).continuousWithinAt
    have hw_cont : ContinuousOn w (Icc 0 T) := hcont_w.mono Icc_subset_Ici_self
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : 0 ≤ T)) hu_cont.norm
    set Rbig : ℝ := max R ‖u s₀‖
    have hRb1 : 1 ≤ Rbig := le_trans hR_ge1 (le_max_left _ _)
    have heq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := T)
      (v := fun _ => stairNegGrad α) (s := fun _ => closedBall 0 Rbig)
      (K := ⟨stairFieldALip α Rbig, by have := alphaEnv_ge_one α; unfold stairFieldALip; positivity⟩)
      (fun _ _ => stairFieldA_lipschitzOnWith_closedBall α hRb1)
      hu_cont (fun s hs => (hu_pi s ⟨hs.1, hs.2.le⟩).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans (hs₀ ⟨hs.1, hs.2.le⟩) (le_max_right _ _)))
      hw_cont (fun s hs => (hw_d_pi s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s hs => mem_closedBall_zero_iff.mpr (le_trans ((pi_norm_le_iff_of_nonneg hB_nn).mpr fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn s hs.1 i)]; exact (hw_bd s hs.1 i).2)
        (le_trans (by dsimp [R]; linarith) (le_max_left _ _))))
      (by rw [hu0, hw0])
    exact heq ⟨ht, by linarith⟩
  -- Instant strict positivity for ALL t > 0 by strong induction on i
  have hw_strict_pos : ∀ i : Fin K, ∀ t > 0, 0 < w t i := by
    suffices h : ∀ (n : ℕ) (hn : n < K), ∀ t > 0, 0 < w t ⟨n, hn⟩ from fun i => h i.val i.isLt
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn t ht
      have hprev : ∀ j : Fin K, j.val < n → ∀ s > 0, 0 < w s j := fun j hj s hs => ih j.val hj j.isLt s hs
      set i : Fin K := ⟨n, hn⟩
      -- Show w s i > 0 for all s ∈ (0, t]
      by_contra hnp
      have hti0 : w t i = 0 := le_antisymm (not_lt.mp hnp) (hw_nn t ht.le i)
      have hdt_pos : 0 < stairNegGrad α (w t) i := by
        have hlb := stairNegGrad_ge_of_first_zero hα (hw_nn t ht.le) i hti0 (fun j hj => hprev j hj t ht)
        have hpp : 0 < ∏ j : Fin K, if j.val < n then w t j else 1 :=
          Finset.prod_pos fun j _ => by
            by_cases hj : j.val < n
            · simp [hj, hprev j hj t ht]
            · simp [hj]
        linarith [mul_pos hpp (hα i)]
      -- Since w' t i > 0 and w t i = 0, w s i < 0 for s slightly below t, contradicting nonnegativity!
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hw_di t ht i))
      have hev := hslope.eventually (Ioi_mem_nhds hdt_pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hδ_spec⟩ := hev
      set s : ℝ := t - min (δ / 2) (t / 2)
      have hs_lt : s < t := by dsimp [s]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < t / 2)]
      have hs_pos : 0 < s := by dsimp [s]; linarith [min_le_right (δ / 2) (t / 2)]
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [s]; linarith [min_le_left (δ / 2) (t / 2)]
      have hsl : 0 < (w s i - w t i) / (s - t) := by
        simpa [slope_def_field] using hδ_spec hdist hs_lt.ne
      rw [hti0, sub_zero] at hsl
      have hws_neg : w s i < 0 := by
        rcases div_pos_iff.mp hsl with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      linarith [hw_nn s hs_pos.le i]
  have hw_pos_all : ∀ t > 0, ∀ i : Fin K, 0 < w t i ∧ 0 < prefixProdW (w t) i.val := fun t ht i =>
    ⟨hw_strict_pos i t ht, prefixProdW_pos_of_coords_pos (w t) i.val fun j _ => hw_strict_pos j t ht⟩
  -- Monotone Bregman decay & RMS bound & FTC dissipation integral
  have hV_cont : ContinuousOn (fun τ => stairBregman α (w τ)) (Ici 0) :=
    (continuous_stairBregman hα).comp_continuousOn hcont_w
  have hV_anti : AntitoneOn (fun τ => stairBregman α (w τ)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hV_cont
      (fun τ hτ => by
        rw [interior_Ici] at hτ
        exact (hasDerivAt_stairBregman_comp hα (hw_di τ hτ)).differentiableAt.differentiableWithinAt)
      fun τ hτ => by
        rw [interior_Ici] at hτ
        rw [(hasDerivAt_stairBregman_comp hα (hw_di τ hτ)).deriv]
        linarith [stairBregmanDiss_nonneg hα (hw_nn τ hτ.le)]
  have hV_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → stairBregman α (w t) ≤ stairBregman α (w s) :=
    fun s t hs hst => hV_anti hs (le_trans hs hst) hst
  have hrms : ∀ t ≥ 0, ∑ i : Fin K, w t i ^ 2 ≤ Bsq := fun t ht => by
    have hVt : stairBregman α (w t) ≤ stairBregman α w₀ := by simpa [hw0] using hV_mono 0 t le_rfl ht
    have hc := stairBregman_coercive hα (w t); dsimp only [Bsq]; linarith
  have hdiss_cont : ContinuousOn (fun τ => stairBregmanDiss α (w τ)) (Ici 0) :=
    (continuous_stairBregmanDiss hα).comp_continuousOn hcont_w
  have hftc : ∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
      stairBregman α w₀ - stairBregman α (w t) := fun t ht => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hV_cont.mono Icc_subset_Ici_self)
      (fun τ hτ => hasDerivAt_stairBregman_comp hα (hw_di τ hτ.1))
      ((hdiss_cont.neg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_neg] at h
    rw [hw0] at h; linarith
  -- Global convergence via compact ω-limit contradiction on V_α and L_α
  have hL_cont : ContinuousOn (fun τ => staircaseLoss α (w τ)) (Ici 0) := by
    unfold staircaseLoss
    exact continuousOn_const.mul (continuousOn_finset_sum _ fun m _ =>
      ((continuousOn_finset_prod _ fun j _ => by
        by_cases hj : j.val ≤ m.val
        · simp [hj]; exact hcont_i j
        · simp [hj]; exact continuousOn_const).sub continuousOn_const).pow 2)
  have hL_d : ∀ τ > 0, HasDerivAt (fun s => staircaseLoss α (w s))
      (-∑ i : Fin K, stairNegGrad α (w τ) i ^ 2) τ := fun τ hτ =>
    (hasDerivAt_staircaseLoss_comp α (hw_di τ hτ)).congr_deriv (by
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hL_anti : AntitoneOn (fun τ => staircaseLoss α (w τ)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hL_cont
      (fun τ hτ => by rw [interior_Ici] at hτ; exact (hL_d τ hτ).differentiableAt.differentiableWithinAt)
      fun τ hτ => by
        rw [interior_Ici] at hτ; rw [(hL_d τ hτ).deriv]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (stairNegGrad α (w τ) i)]
  have hV_tendsto0 : Tendsto (fun t => stairBregman α (w t)) atTop (𝓝 0) := by
    set Vinf : ℝ := sInf ((fun t => stairBregman α (w t)) '' Ici 0)
    have hV_bdd : BddBelow ((fun t => stairBregman α (w t)) '' Ici 0) :=
      ⟨0, by rintro _ ⟨t, _, rfl⟩; exact stairBregman_nonneg hα (w t)⟩
    have hVinf_nn : 0 ≤ Vinf := le_csInf ⟨stairBregman α (w 0), 0, Set.mem_Ici.mpr le_rfl, rfl⟩
      (by rintro _ ⟨t, _, rfl⟩; exact stairBregman_nonneg hα (w t))
    have hVinf_zero : Vinf = 0 := by
      by_contra hne
      have hpos : 0 < Vinf := lt_of_le_of_ne hVinf_nn (Ne.symm hne)
      set S : Set (Fin K → ℝ) :=
        {x | (∀ i : Fin K, 0 ≤ x i ∧ x i ≤ B) ∧ Vinf ≤ stairBregman α x}
      have hbox_cmp : IsCompact {x : Fin K → ℝ | ∀ i : Fin K, 0 ≤ x i ∧ x i ≤ B} := by
        have heq : {x : Fin K → ℝ | ∀ i : Fin K, 0 ≤ x i ∧ x i ≤ B} = Set.univ.pi (fun _ => Icc (0 : ℝ) B) := by ext x; simp [Pi.le_def, forall_and]
        rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
      have hS_cmp : IsCompact S := hbox_cmp.inter_right (isClosed_le continuous_const (continuous_stairBregman hα))
      have hS_ne : S.Nonempty := ⟨w 0, hw_bd 0 le_rfl, csInf_le hV_bdd ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
      let gsq : (Fin K → ℝ) → ℝ := fun x => ∑ i : Fin K, stairNegGrad α x i ^ 2
      have hgsq_cont : Continuous gsq := by
        dsimp only [gsq]
        refine continuous_finset_sum _ fun i _ => ?_
        have hi_cont : Continuous (fun x : Fin K → ℝ => stairNegGrad α x i) := by
          unfold stairNegGrad
          refine continuous_finset_sum _ fun m _ => ?_
          by_cases hm : i.val ≤ m.val
          · rw [show (fun x : Fin K → ℝ =>
                if i.val ≤ m.val then (α m - prefixProdW x m.val) * prodExcept x m.val i else 0) =
                fun x => (α m - prefixProdW x m.val) * prodExcept x m.val i
              from funext fun _ => if_pos hm]
            have hp : Continuous (fun x : Fin K → ℝ => prefixProdW x m.val) := by
              unfold prefixProdW
              refine continuous_finset_prod _ fun j _ => ?_
              by_cases hj : j.val ≤ m.val
              · rw [show (fun x : Fin K → ℝ => if j.val ≤ m.val then x j else 1) = fun x => x j
                  from funext fun _ => if_pos hj]
                exact continuous_apply j
              · rw [show (fun x : Fin K → ℝ => if j.val ≤ m.val then x j else 1) = fun _ => 1
                  from funext fun _ => if_neg hj]
                exact continuous_const
            have hq : Continuous (fun x : Fin K → ℝ => prodExcept x m.val i) := by
              unfold prodExcept
              refine continuous_finset_prod _ fun j _ => ?_
              by_cases hj : j.val ≤ m.val ∧ j ≠ i
              · rw [show (fun x : Fin K → ℝ => if j.val ≤ m.val ∧ j ≠ i then x j else 1) = fun x => x j
                  from funext fun _ => if_pos hj]
                exact continuous_apply j
              · rw [show (fun x : Fin K → ℝ => if j.val ≤ m.val ∧ j ≠ i then x j else 1) = fun _ => 1
                  from funext fun _ => if_neg hj]
                exact continuous_const
            exact (continuous_const.sub hp).mul hq
          · rw [show (fun x : Fin K → ℝ =>
                if i.val ≤ m.val then (α m - prefixProdW x m.val) * prodExcept x m.val i else 0) =
                fun _ => 0
              from funext fun _ => if_neg hm]
            exact continuous_const
        exact hi_cont.pow 2
      obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_cmp.exists_isMinOn hS_ne hgsq_cont.continuousOn
      have hδ_pos : 0 < gsq x₀ := by
        have hnn : 0 ≤ gsq x₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases eq_or_lt_of_le hnn with hzero | hgt
        · exfalso
          have hcrit : ∀ i : Fin K, stairNegGrad α x₀ i = 0 := fun i => by
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (stairNegGrad α x₀ j))).mp
              hzero.symm i (Finset.mem_univ i)
            exact sq_eq_zero_iff.mp this
          have hx_eq := staircase_arb_alpha_unique_nonneg_crit hα (fun i => (hx₀S.1 i).1) hcrit
          have hVx : stairBregman α x₀ = 0 :=
            (stairBregman_eq_zero_iff hα (fun i => (hx₀S.1 i).1)).mpr hx_eq
          linarith [hx₀S.2]
        · exact hgt
      set δ : ℝ := gsq x₀
      have hlin_anti : AntitoneOn (fun τ => staircaseLoss α (w τ) + δ * τ) (Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (hL_cont.add (continuousOn_const.mul continuousOn_id))
          (fun τ hτ => by
            rw [interior_Ici] at hτ
            exact ((hL_d τ hτ).fun_add ((hasDerivAt_id τ).const_mul δ)).differentiableAt.differentiableWithinAt)
          fun τ hτ => by
            rw [interior_Ici] at hτ
            have hlin_d : HasDerivAt (fun τ' : ℝ => δ * τ') δ τ := by simpa using (hasDerivAt_id τ).const_mul δ
            rw [((hL_d τ hτ).fun_add hlin_d).deriv]
            have hmem : w τ ∈ S := ⟨hw_bd τ hτ.le, csInf_le hV_bdd ⟨τ, Set.mem_Ici.mpr hτ.le, rfl⟩⟩
            have hmin : δ ≤ gsq (w τ) := hx₀_min hmem
            dsimp only [gsq, id] at hmin ⊢; linarith
      set Tbad : ℝ := (staircaseLoss α w₀ + 1) / δ
      have hTbad_nn : 0 ≤ Tbad := by
        dsimp only [Tbad]
        exact div_nonneg (add_nonneg (by unfold staircaseLoss; positivity) (by norm_num)) hδ_pos.le
      have hle := hlin_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hTbad_nn) hTbad_nn
      dsimp only at hle; rw [hw0, mul_zero, add_zero] at hle
      have hmul : δ * Tbad = staircaseLoss α w₀ + 1 := mul_div_cancel₀ _ hδ_pos.ne'
      have hLnn : 0 ≤ staircaseLoss α (w Tbad) := by unfold staircaseLoss; positivity
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ y ∈ (fun t => stairBregman α (w t)) '' Ici 0, y < ε := by
      by_contra hnone; push_neg at hnone
      have : ε ≤ Vinf := le_csInf ⟨stairBregman α (w 0), 0, Set.mem_Ici.mpr le_rfl, rfl⟩ hnone
      linarith
    obtain ⟨_, ⟨T, hT_nn, rfl⟩, hVT⟩ := hex
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (stairBregman_nonneg hα (w t))]
    exact lt_of_le_of_lt (hV_mono T t hT_nn ht) hVT
  have hw_tendsto : ∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 (targetW α i)) := by
    intro i; rw [Metric.tendsto_atTop]; intro ε hε
    set S : Set (Fin K → ℝ) :=
      {x | (∀ j : Fin K, 0 ≤ x j ∧ x j ≤ B) ∧ ε ≤ |x i - targetW α i|}
    have hbox_cmp : IsCompact {x : Fin K → ℝ | ∀ j : Fin K, 0 ≤ x j ∧ x j ≤ B} := by
      have heq : {x : Fin K → ℝ | ∀ j : Fin K, 0 ≤ x j ∧ x j ≤ B} = Set.univ.pi (fun _ => Icc (0 : ℝ) B) := by ext x; simp [Pi.le_def, forall_and]
      rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
    have hS_cmp : IsCompact S := hbox_cmp.inter_right
      (isClosed_le continuous_const ((continuous_apply i).sub continuous_const).abs)
    by_cases hSne : S.Nonempty
    · obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_cmp.exists_isMinOn hSne (continuous_stairBregman hα).continuousOn
      have hη_pos : 0 < stairBregman α x₀ := by
        have hnn := stairBregman_nonneg hα x₀
        rcases eq_or_lt_of_le hnn with hz | hgt
        · exfalso
          have hx_eq := (stairBregman_eq_zero_iff hα (fun j => (hx₀S.1 j).1)).mp hz.symm
          have := hx₀S.2; rw [hx_eq, sub_self, abs_zero] at this; linarith
        · exact hgt
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_tendsto0 (stairBregman α x₀) hη_pos
      refine ⟨max T 0, fun t ht => ?_⟩
      rw [Real.dist_eq]
      by_contra hge; push_neg at hge
      have hmem : w t ∈ S := ⟨hw_bd t (le_trans (le_max_right _ _) ht), hge⟩
      have hlt := hT t (le_trans (le_max_left _ _) ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (stairBregman_nonneg hα (w t))] at hlt
      have hmin : stairBregman α x₀ ≤ stairBregman α (w t) := hx₀_min hmem
      linarith
    · refine ⟨0, fun t ht => ?_⟩
      rw [Real.dist_eq]; by_contra hge; push_neg at hge
      exact hSne ⟨w t, hw_bd t ht, hge⟩
  have hL_tendsto0 : Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) := by
    have hcont_L : Continuous (staircaseLoss α) := by
      unfold staircaseLoss
      exact continuous_const.mul (continuous_finset_sum _ fun m _ =>
        ((continuous_finset_prod _ fun j _ => by
          by_cases hj : j.val ≤ m.val
          · simp [hj]; exact continuous_apply j
          · simp [hj]; exact continuous_const).sub continuous_const).pow 2)
    have hLt : Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 (staircaseLoss α (targetW α))) :=
      (hcont_L.tendsto (targetW α)).comp (tendsto_pi_nhds.mpr hw_tendsto)
    have hL_star : staircaseLoss α (targetW α) = 0 := by
      unfold staircaseLoss
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => by
        rw [prefixProdW_targetW hα m, sub_self]; norm_num)
    rwa [hL_star] at hLt
  -- Tail K-independent exponential decay when α ≡ 1
  have htail_one : (∀ i : Fin K, α i = 1) → ∃ T₀ ≥ 0, staircaseLoss α (w T₀) ≤ 1 / 8 ∧
      ∀ t ≥ T₀, staircaseLoss α (w t) ≤ staircaseLoss α (w T₀) * Real.exp (-((t - T₀) / 72)) := by
    intro hα1
    have hα_eq : α = fun _ => 1 := funext hα1
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hL_tendsto0 (1 / 8) (by norm_num)
    set T₀ : ℝ := max T 0
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hLT₀ : staircaseLoss α (w T₀) ≤ 1 / 8 := by
      have h := hT T₀ (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold staircaseLoss; positivity)] at h
      exact h.le
    refine ⟨T₀, hT₀_nn, hLT₀, fun t ht => ?_⟩
    subst hα_eq
    have hδ_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hL_sub : ∀ s ≥ T₀, staircaseLoss (fun _ => 1) (w s) ≤ (1 / 2 : ℝ) ^ 2 / 2 := fun s hs =>
      le_trans (hL_anti hT₀_nn (le_trans hT₀_nn hs) hs) (by linarith)
    have hpl_step : ∀ s ≥ T₀,
        (1 / 72 : ℝ) * staircaseLoss (fun _ => 1) (w s) ≤
          ∑ i : Fin K, stairNegGrad (fun _ => 1) (w s) i ^ 2 := fun s hs => by
      have hbox := staircase_all_K_sublevel_box hδ_pos.le (w s) (hL_sub s hs)
      have hwp_nn : ∀ i : Fin K, 0 ≤ w s i := hw_nn s (le_trans hT₀_nn hs)
      have hlow_p : ∀ m : Fin K, 1 / 2 ≤ prefixProdW (w s) m.val := fun m => by linarith [(hbox m).1]
      have hhi_w : ∀ i : Fin K, w s i ≤ 3 := fun i => by
        by_cases hi : i.val = 0
        · have hpe : prefixProdW (w s) i.val = w s i := by
            unfold prefixProdW; rw [Finset.prod_eq_single i]
            · simp
            · intro j _ hj; have : ¬ j.val ≤ i.val := fun hle => hj (Fin.ext (by omega)); simp [this]
            · intro h; exact (h (Finset.mem_univ i)).elim
          linarith [(hbox i).2]
        · have hfac := prefixProdW_step_mul_d57 (w s) i hi
          have hprev := hlow_p ⟨i.val - 1, by omega⟩
          have hcur := (hbox i).2
          nlinarith [hwp_nn i]
      have hpl := staircase_K_indep_pl_pos (fun _ => 1) (w s) (by norm_num : (0 : ℝ) < 3)
        (by norm_num : (0 : ℝ) < 1 / 2)
        (fun i => by rw [abs_of_nonneg (hwp_nn i)]; exact hhi_w i)
        (fun m => by rw [abs_of_nonneg (by linarith [hlow_p m])]; exact hlow_p m)
      have hconst : (1 / 2 : ℝ) ^ 2 / (2 * (3 : ℝ) ^ 2) = 1 / 72 := by norm_num
      rwa [hconst] at hpl
    let ψ : ℝ → ℝ := fun s => Real.exp ((s - T₀) / 72) * staircaseLoss (fun _ => 1) (w s)
    have hψ_anti : AntitoneOn ψ (Ici T₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici T₀)
        ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 72)).continuousOn.mul
          (hL_cont.mono (Ici_subset_Ici.mpr hT₀_nn)))
        (fun s hs => by
          rw [interior_Ici] at hs
          have hsp : 0 < s := lt_of_le_of_lt hT₀_nn hs
          have hexp := (((hasDerivAt_id s).sub_const T₀).div_const 72).exp
          exact (hexp.fun_mul (hL_d s hsp)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          rw [interior_Ici] at hs
          have hsp : 0 < s := lt_of_le_of_lt hT₀_nn hs
          have hexp : HasDerivAt (fun y : ℝ => Real.exp ((y - T₀) / 72)) (Real.exp ((s - T₀) / 72) * (1 / 72)) s := by
            simpa using (((hasDerivAt_id s).sub_const T₀).div_const 72).exp
          dsimp only [ψ]; rw [(hexp.fun_mul (hL_d s hsp)).deriv]
          have hpl := hpl_step s hs.le
          have hsimp : Real.exp ((s - T₀) / 72) * (1 / 72) * staircaseLoss (fun _ => 1) (w s) +
              Real.exp ((s - T₀) / 72) * (-∑ i : Fin K, stairNegGrad (fun _ => 1) (w s) i ^ 2) =
              Real.exp ((s - T₀) / 72) *
                ((1 / 72) * staircaseLoss (fun _ => 1) (w s) -
                  ∑ i : Fin K, stairNegGrad (fun _ => 1) (w s) i ^ 2) := by ring
          rw [hsimp]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hψ_le : ψ t ≤ ψ T₀ := hψ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    dsimp only [ψ] at hψ_le
    rw [sub_self, zero_div, Real.exp_zero, one_mul] at hψ_le
    have hmul := mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos (-((t - T₀) / 72))).le
    have hcancel : Real.exp ((t - T₀) / 72) * staircaseLoss (fun _ => 1) (w t) *
        Real.exp (-((t - T₀) / 72)) = staircaseLoss (fun _ => 1) (w t) := by
      rw [mul_right_comm, ← Real.exp_add]; simp
    linarith
  exact ⟨w, hw0, hw_d_pi, hw_pos_d, hw_unique, hw_bd, hw_pos_all, hV_mono, hrms, hftc,
    hV_tendsto0, hL_tendsto0, hw_tendsto, htail_one⟩

/-! ### 5. Sharp `K`-Independent Quadratic Upper Barrier (`w_{i+1} ≤ w_i²`) & `w_i ≤ w₀^{2^i}` -/

private lemma prodExcept_tail_split {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi1 : i.val + 1 < K)
    (m : Fin K) (hm : i.val + 1 ≤ m.val) :
    prodExcept w m.val ⟨i.val + 1, hi1⟩ =
      prefixProdW w i.val *
        ∏ j ∈ Finset.univ.filter (fun j : Fin K => i.val + 1 < j.val ∧ j.val ≤ m.val), w j := by
  unfold prodExcept prefixProdW
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  set S := Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ ⟨i.val + 1, hi1⟩)
  set A := Finset.univ.filter (fun j : Fin K => j.val ≤ i.val)
  set B := Finset.univ.filter (fun j : Fin K => i.val + 1 < j.val ∧ j.val ≤ m.val)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun j hjA hjB => by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB; omega
  have hunion : S = A ∪ B := by
    ext j; simp only [S, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hle, hne⟩
      have hnv : j.val ≠ i.val + 1 := fun hv => hne (Fin.ext hv)
      omega
    · rintro (hA | ⟨hgt, hle⟩)
      · exact ⟨by omega, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
      · exact ⟨hle, fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega⟩
  rw [hunion, Finset.prod_union hdisj]

/-- **Sharp `K`-Independent Quadratic Upper Barrier (`α = 1, w(0) = 0`)**:
On any `[0, T]` where `p_i ≤ 1/2` and `∀ m > i, p_m ≤ 1`, the trajectory obeys
`w_{i+1}(t) ≤ w_i(t)^2` (sharp companion to `D55.staircase_all_K_gf_quad_lower_barrier`!). -/
theorem staircase_all_K_gf_quad_upper_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (i : Fin K) (hnext : i.val + 1 < K)
    (hpi_half : ∀ s ∈ Icc (0 : ℝ) T, prefixProdW (w s) i.val ≤ 1 / 2)
    (hpm_le1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ m : Fin K, i.val < m.val → prefixProdW (w s) m.val ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, w t ⟨i.val + 1, hnext⟩ ≤ w t i ^ 2 := by
  set i1 : Fin K := ⟨i.val + 1, hnext⟩
  have hcont_j : ∀ j : Fin K, ContinuousOn (fun s => w s j) (Icc 0 T) :=
    fun j s hs => (hode s hs j).continuousWithinAt
  -- Step 1: Tail monotonicity w_j ≤ w_{i1} for all j ≥ i1 (from D41 since p_m ≤ 1 for m ≥ i1)
  have htail_adj : ∀ (j : Fin K) (hj : j.val + 1 < K), i1.val ≤ j.val →
      ∀ s ∈ Icc (0 : ℝ) T, w s ⟨j.val + 1, hj⟩ ≤ w s j := fun j hj hji => by
    have hmono : MonotoneOn (fun s => w s j ^ 2 - w s ⟨j.val + 1, hj⟩ ^ 2) (Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (((hcont_j j).pow 2).sub ((hcont_j ⟨j.val + 1, hj⟩).pow 2))
        (fun s hs => by
          have hsI := interior_subset hs
          have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
          exact (((hode s hsI j).hasDerivAt hmem).pow 2 |>.fun_sub
            (((hode s hsI ⟨j.val + 1, hj⟩).hasDerivAt hmem).pow 2)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hsI := interior_subset hs
          have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
          have hd1 : HasDerivAt (fun τ => w τ j ^ 2) (2 * w s j ^ 1 * stairNegGrad (fun _ => 1) (w s) j) s :=
            ((hode s hsI j).hasDerivAt hmem).pow 2
          have hd2 : HasDerivAt (fun τ => w τ ⟨j.val + 1, hj⟩ ^ 2) (2 * w s ⟨j.val + 1, hj⟩ ^ 1 * stairNegGrad (fun _ => 1) (w s) ⟨j.val + 1, hj⟩) s :=
            ((hode s hsI ⟨j.val + 1, hj⟩).hasDerivAt hmem).pow 2
          rw [(hd1.fun_sub hd2).deriv]
          have hbal := staircase_adj_balance_diff (fun _ => 1) (w s) j hj
          have hp_le : prefixProdW (w s) j.val ≤ 1 := hpm_le1 s hsI j (by dsimp [i1] at hji; omega)
          have hp_nn : 0 ≤ prefixProdW (w s) j.val := prefixProdW_nonneg_of_nonneg_d57 (hnn s hsI) j.val
          nlinarith
    intro s hs
    have h0 := hmono ⟨le_rfl, hT⟩ hs hs.1
    dsimp only at h0; rw [hw0 j, hw0 ⟨j.val + 1, hj⟩] at h0
    nlinarith [hnn s hs j, hnn s hs ⟨j.val + 1, hj⟩]
  have htail_mono : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) T → ∀ j : Fin K, i1.val ≤ j.val → w s j ≤ w s i1 := by
    intro s hs j hji
    suffices h : ∀ (d : ℕ) (hd : i1.val + d < K), w s ⟨i1.val + d, hd⟩ ≤ w s i1 by
      have : j = ⟨i1.val + (j.val - i1.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [this]; exact h (j.val - i1.val) (by omega)
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hsd
      have hd : i1.val + d < K := by omega
      exact le_trans (htail_adj ⟨i1.val + d, hd⟩ hsd (by dsimp; omega) s hs) (ih hd)
  -- Step 2: Monotonicity of f(s) = w s i ^ 2 - w s i1 on [0, T]
  have hf_mono : MonotoneOn (fun s => w s i ^ 2 - w s i1) (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (((hcont_j i).pow 2).sub (hcont_j i1))
      (fun s hs => by
        have hsI := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        exact (((hode s hsI i).hasDerivAt hmem).pow 2 |>.fun_sub
          ((hode s hsI i1).hasDerivAt hmem)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsI := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        have hd1 : HasDerivAt (fun τ => w τ i ^ 2) (2 * w s i ^ 1 * stairNegGrad (fun _ => 1) (w s) i) s :=
          ((hode s hsI i).hasDerivAt hmem).pow 2
        rw [(hd1.fun_sub ((hode s hsI i1).hasDerivAt hmem)).deriv]
        set p := prefixProdW (w s) i.val
        set x := w s i1
        have hp_nn : 0 ≤ p := prefixProdW_nonneg_of_nonneg_d57 (hnn s hsI) i.val
        have hp_half : p ≤ 1 / 2 := hpi_half s hsI
        have hx_nn : 0 ≤ x := hnn s hsI i1
        set tailS : ℝ := ∑ m : Fin K,
          if i1.val ≤ m.val then
            (1 - prefixProdW (w s) m.val) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin K => i1.val < j.val ∧ j.val ≤ m.val), w s j
          else 0
        have hg1_eq : stairNegGrad (fun _ => 1) (w s) i1 = p * tailS := by
          unfold stairNegGrad; dsimp only [p, tailS]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases hm : i1.val ≤ m.val
          · simp only [hm, ↓reduceIte]; rw [prodExcept_tail_split (w s) i hnext m hm]; ring
          · simp [hm]
        have htail_nn : 0 ≤ tailS := Finset.sum_nonneg fun m _ => by
          by_cases hm : i1.val ≤ m.val
          · simp only [hm, ↓reduceIte]
            exact mul_nonneg (sub_nonneg.mpr (hpm_le1 s hsI m (by dsimp [i1] at hm; omega)))
              (Finset.prod_nonneg fun j _ => hnn s hsI j)
          · simp [hm]
        have hbal := staircase_adj_balance_diff (fun _ => 1) (w s) i hnext
        have hderiv_eq : 2 * w s i ^ 1 * stairNegGrad (fun _ => 1) (w s) i -
            stairNegGrad (fun _ => 1) (w s) i1 =
            p * (2 * (1 - p) + (2 * x - 1) * tailS) := by
          rw [pow_one]
          have : w s i * stairNegGrad (fun _ => 1) (w s) i =
              (1 - p) * p + x * stairNegGrad (fun _ => 1) (w s) i1 := by
            dsimp only [p, x, i1] at hbal ⊢; linarith
          rw [show 2 * w s i * stairNegGrad (fun _ => 1) (w s) i = 2 * (w s i * stairNegGrad (fun _ => 1) (w s) i) by ring, this, hg1_eq]; ring
        rw [hderiv_eq]
        apply mul_nonneg hp_nn
        by_cases hx_ge : 1 / 2 ≤ x
        · nlinarith
        · push_neg at hx_ge
          have htail_le : tailS ≤ 1 / (1 - x) := by
            have h1 : tailS ≤ ∑ m : Fin K, if i1.val ≤ m.val then x ^ (m.val - i1.val) else 0 :=
              Finset.sum_le_sum fun m _ => by
                by_cases hm : i1.val ≤ m.val
                · simp only [hm, ↓reduceIte]
                  set Bm := Finset.univ.filter (fun j : Fin K => i1.val < j.val ∧ j.val ≤ m.val)
                  have hcard : Bm.card = m.val - i1.val := by
                    have : Bm = (Finset.Ioc i1.val m.val).attach.map
                        ⟨fun a => ⟨a.val, by have := (Finset.mem_Ioc.mp a.property).2; omega⟩,
                         fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
                      ext j; simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and,
                        Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk]
                      constructor
                      · intro ⟨h1, h2⟩; exact ⟨⟨j.val, Finset.mem_Ioc.mpr ⟨h1, h2⟩⟩, rfl⟩
                      · rintro ⟨⟨a, ha⟩, rfl⟩; exact Finset.mem_Ioc.mp ha
                    rw [this, Finset.card_map, Finset.card_attach, Nat.card_Ioc]
                  have hprod_le : ∏ j ∈ Bm, w s j ≤ x ^ (m.val - i1.val) := by
                    calc ∏ j ∈ Bm, w s j ≤ ∏ _j ∈ Bm, x :=
                          Finset.prod_le_prod (fun j _ => hnn s hsI j) fun j hj =>
                            htail_mono s hsI j (by have := (Finset.mem_filter.mp hj).2.1; omega)
                      _ = x ^ Bm.card := by simp
                      _ = x ^ (m.val - i1.val) := by rw [hcard]
                  have hpm_nn := prefixProdW_nonneg_of_nonneg_d57 (hnn s hsI) m.val
                  calc (1 - prefixProdW (w s) m.val) * ∏ j ∈ Bm, w s j
                      ≤ 1 * ∏ j ∈ Bm, w s j := mul_le_mul_of_nonneg_right (by linarith)
                        (Finset.prod_nonneg fun j _ => hnn s hsI j)
                    _ = ∏ j ∈ Bm, w s j := one_mul _
                    _ ≤ x ^ (m.val - i1.val) := hprod_le
                · simp [hm]
            have h2 : ∑ m : Fin K, (if i1.val ≤ m.val then x ^ (m.val - i1.val) else 0) ≤
                ∑ k ∈ Finset.range K, x ^ k := by
              rw [← Finset.sum_filter]
              have hsub : (Finset.univ.filter (fun m : Fin K => i1.val ≤ m.val)).image
                  (fun m : Fin K => m.val - i1.val) ⊆ Finset.range K := by
                intro k hk; rcases Finset.mem_image.mp hk with ⟨m, _, rfl⟩
                rw [Finset.mem_range]; omega
              have hinj : Set.InjOn (fun m : Fin K => m.val - i1.val)
                  (Finset.univ.filter (fun m : Fin K => i1.val ≤ m.val)) := by
                intro a ha b hb heq
                have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                dsimp only at heq; exact Fin.ext (by omega)
              rw [← Finset.sum_image (f := fun k : ℕ => x ^ k) hinj]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hx_nn k)
            have h3 : ∑ k ∈ Finset.range K, x ^ k ≤ 1 / (1 - x) := by
              rw [le_div_iff₀ (by linarith)]
              have hgeom := geom_sum_mul x K
              have : (∑ k ∈ Finset.range K, x ^ k) * (1 - x) = 1 - x ^ K := by linarith
              linarith [pow_nonneg hx_nn K]
            linarith
          have hmul : (1 - 2 * x) * tailS ≤ (1 - 2 * x) * (1 / (1 - x)) :=
            mul_le_mul_of_nonneg_left htail_le (by linarith)
          have hfrac : (1 - 2 * x) * (1 / (1 - x)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by linarith)]; linarith
          linarith
  intro t ht
  have h := hf_mono ⟨le_rfl, hT⟩ ht ht.1
  dsimp only at h; rw [hw0 i, hw0 i1] at h; linarith

/-- **Sharp Doubly-Exponential Profile (`w_i(t) ≤ w₀(t)^(2^i)`)**:
On any `[0, T]` where `w₀(s) ≤ 1/2`, every layer is bounded by `w₀(t)^(2^i)` (sharpening `D55`!). -/
theorem staircase_all_K_gf_doubly_exp_w0_upper {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K,
      HasDerivWithinAt (fun τ => w τ j) (stairNegGrad (fun _ => 1) (w t) j) (Icc 0 T) t)
    (hw0 : ∀ j : Fin K, w 0 j = 0)
    (hnn : ∀ t ∈ Icc (0 : ℝ) T, ∀ j : Fin K, 0 ≤ w t j)
    (hw0_half : ∀ s ∈ Icc (0 : ℝ) T, w s ⟨0, hK⟩ ≤ 1 / 2) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, w t i ≤ w t ⟨0, hK⟩ ^ (2 ^ i.val) := by
  have hcont_j : ∀ j : Fin K, ContinuousOn (fun s => w s j) (Icc 0 T) :=
    fun j s hs => (hode s hs j).continuousWithinAt
  -- First show all w_j ≤ w_0 ≤ 1/2 and all p_m ≤ 1/2 on [0, T] via first-exit of max_m p_m past 1
  have hprod_half : ∀ s ∈ Icc (0 : ℝ) T, ∀ m : Fin K, prefixProdW (w s) m.val ≤ 1 / 2 := by
    have hall_le1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ m : Fin K, prefixProdW (w s) m.val ≤ 1 := by
      by_contra hbad; push_neg at hbad
      let Bad : Set ℝ := {s ∈ Icc (0 : ℝ) T | ∃ m : Fin K, 1 < prefixProdW (w s) m.val}
      obtain ⟨s₁, hs₁I, m₁, hm₁⟩ := hbad
      have hBad_ne : Bad.Nonempty := ⟨s₁, hs₁I, m₁, hm₁⟩
      have hBad_bdd : BddBelow Bad := ⟨0, fun s hs => hs.1.1⟩
      set ts : ℝ := sInf Bad
      have hts_nn : 0 ≤ ts := le_csInf hBad_ne fun s hs => hs.1.1
      have hts_leT : ts ≤ T := le_trans (csInf_le hBad_bdd ⟨hs₁I, m₁, hm₁⟩) hs₁I.2
      have htsI : ts ∈ Icc (0 : ℝ) T := ⟨hts_nn, hts_leT⟩
      have hcont_p : ∀ m : Fin K, ContinuousOn (fun s => prefixProdW (w s) m.val) (Icc 0 T) :=
        fun m => continuousOn_finset_prod _ fun j _ => by
          by_cases hj : j.val ≤ m.val
          · simp [hj]; exact hcont_j j
          · simp [hj]; exact continuousOn_const
      have hle_on : ∀ s ∈ Icc (0 : ℝ) ts, ∀ m : Fin K, prefixProdW (w s) m.val ≤ 1 := by
        intro s hs m
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · by_contra hgt; push_neg at hgt
          rcases eq_or_lt_of_le hts_nn with hts0 | hts_pos
          · rw [← hts0] at hgt
            have : prefixProdW (w 0) m.val = 0 :=
              prefixProdW_eq_zero_of_coord_zero (w 0) m.val ⟨0, hK⟩ (Nat.zero_le _) (hw0 ⟨0, hK⟩)
            linarith
          · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont_p m ts htsI)
              (prefixProdW (w ts) m.val - 1) (by linarith)
            set u : ℝ := ts - min (δ / 2) (ts / 2)
            have hu_lt : u < ts := by dsimp [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < ts / 2)]
            have hu_nn : 0 ≤ u := by dsimp [u]; linarith [min_le_right (δ / 2) (ts / 2)]
            have hdist : dist u ts < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp [u]; linarith [min_le_left (δ / 2) (ts / 2)]
            have hpu := hball ⟨hu_nn, le_trans hu_lt.le hts_leT⟩ hdist
            rw [Real.dist_eq] at hpu
            have hmemB : u ∈ Bad := ⟨⟨hu_nn, le_trans hu_lt.le hts_leT⟩, m, by linarith [(abs_lt.mp hpu).1]⟩
            linarith [csInf_le hBad_bdd hmemB]
        · by_contra hgt; push_neg at hgt
          linarith [csInf_le hBad_bdd ⟨⟨hs.1, le_trans hlt.le hts_leT⟩, m, hgt⟩]
      -- On [0, ts], D41 forces w_j ≤ w_0 ≤ 1/2, hence ALL p_m(ts) ≤ 1/2!
      have hw_dec : ∀ (d : ℕ) (hd : d < K), w ts ⟨d, hd⟩ ≤ w ts ⟨0, hK⟩ := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hsd
          have hmono : MonotoneOn (fun s => w s ⟨d, by omega⟩ ^ 2 - w s ⟨d + 1, hsd⟩ ^ 2) (Icc 0 ts) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 ts)
              (((hcont_j ⟨d, by omega⟩).mono (Icc_subset_Icc_right hts_leT)).pow 2 |>.sub
                (((hcont_j ⟨d + 1, hsd⟩).mono (Icc_subset_Icc_right hts_leT)).pow 2))
              (fun s hs => by
                have hs' : s ∈ Ioo 0 ts := by rwa [interior_Icc] at hs
                have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs'.1 (lt_of_lt_of_le hs'.2 hts_leT)
                exact (((hode s ⟨hs'.1.le, le_trans hs'.2.le hts_leT⟩ ⟨d, by omega⟩).hasDerivAt hmem).pow 2 |>.fun_sub
                  (((hode s ⟨hs'.1.le, le_trans hs'.2.le hts_leT⟩ ⟨d + 1, hsd⟩).hasDerivAt hmem).pow 2)).differentiableAt.differentiableWithinAt)
              fun s hs => by
                have hs' : s ∈ Ioo 0 ts := by rwa [interior_Icc] at hs
                have hsT : s ∈ Icc 0 T := ⟨hs'.1.le, le_trans hs'.2.le hts_leT⟩
                have hmem : Icc 0 T ∈ 𝓝 s := Icc_mem_nhds hs'.1 (lt_of_lt_of_le hs'.2 hts_leT)
                have hd1 : HasDerivAt (fun τ => w τ ⟨d, by omega⟩ ^ 2) (2 * w s ⟨d, by omega⟩ ^ 1 * stairNegGrad (fun _ => 1) (w s) ⟨d, by omega⟩) s :=
                  ((hode s hsT ⟨d, by omega⟩).hasDerivAt hmem).pow 2
                have hd2 : HasDerivAt (fun τ => w τ ⟨d + 1, hsd⟩ ^ 2) (2 * w s ⟨d + 1, hsd⟩ ^ 1 * stairNegGrad (fun _ => 1) (w s) ⟨d + 1, hsd⟩) s :=
                  ((hode s hsT ⟨d + 1, hsd⟩).hasDerivAt hmem).pow 2
                rw [(hd1.fun_sub hd2).deriv]
                have hbal := staircase_adj_balance_diff (fun _ => 1) (w s) ⟨d, by omega⟩ hsd
                have hple := hle_on s ⟨hs'.1.le, hs'.2.le⟩ ⟨d, by omega⟩
                have hpnn := prefixProdW_nonneg_of_nonneg_d57 (hnn s hsT) d
                nlinarith
          have h0 := hmono ⟨le_rfl, hts_nn⟩ ⟨hts_nn, le_rfl⟩ hts_nn
          dsimp only at h0; rw [hw0, hw0] at h0
          have : w ts ⟨d + 1, hsd⟩ ≤ w ts ⟨d, by omega⟩ := by
            nlinarith [hnn ts htsI ⟨d, by omega⟩, hnn ts htsI ⟨d + 1, hsd⟩]
          exact le_trans this (ih (by omega))
      have hp_half_ts : ∀ m : Fin K, prefixProdW (w ts) m.val ≤ 1 / 2 := fun m => by
        unfold prefixProdW
        have h1 : ∏ j : Fin K, (if j.val ≤ m.val then w ts j else 1) ≤
            ∏ j : Fin K, (if j.val = 0 then w ts ⟨0, hK⟩ else 1) :=
          Finset.prod_le_prod (fun j _ => by
            by_cases hj : j.val ≤ m.val
            · simp [hj, hnn ts htsI j]
            · simp [hj]) fun j _ => by
            by_cases h0 : j.val = 0
            · have : j = ⟨0, hK⟩ := Fin.ext h0; subst this; simp
            · by_cases hj : j.val ≤ m.val
              · simp [hj, h0]; linarith [hw_dec j.val j.isLt, hw0_half ts htsI]
              · simp [hj, h0]
        have h2 : (∏ j : Fin K, if j.val = 0 then w ts ⟨0, hK⟩ else 1) = w ts ⟨0, hK⟩ := by
          rw [Finset.prod_eq_single ⟨0, hK⟩]
          · simp
          · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h2] at h1; exact le_trans h1 (hw0_half ts htsI)
      -- By continuity, some ε > 0 keeps all p_m < 1 on [ts, ts + ε], contradicting ts = sInf Bad!
      have hopen : ∀ m : Fin K, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) T, dist u ts < δ → prefixProdW (w u) m.val < 1 :=
        fun m => by
          obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hcont_p m ts htsI) (1 / 2) (by norm_num)
          exact ⟨δ, hδ, fun u hu hd => by
            have := hb hu hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2, hp_half_ts m]⟩
      choose δ hδ hδ_bd using hopen
      have hne_fin : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      set δmin : ℝ := Finset.univ.inf' hne_fin δ
      have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hne_fin).mpr fun m _ => hδ m
      have hlb : ts + δmin ≤ ts := le_csInf hBad_ne fun u hu => by
        by_contra hlt; push_neg at hlt
        obtain ⟨m, hm⟩ := hu.2
        rcases le_or_gt u ts with hle | hgt
        · linarith [hle_on u ⟨hu.1.1, hle⟩ m]
        · have hd : dist u ts < δ m := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            exact lt_of_lt_of_le (by linarith) (Finset.inf'_le δ (Finset.mem_univ m))
          linarith [hδ_bd m u hu.1 hd]
      linarith
    intro s hs m
    -- Now hall_le1 holds on ALL of [0, T], so D41 gives w_j ≤ w_0 ≤ 1/2 everywhere!
    have hw_dec : ∀ (d : ℕ) (hd : d < K), w s ⟨d, hd⟩ ≤ w s ⟨0, hK⟩ := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hsd
        have hmono : MonotoneOn (fun τ => w τ ⟨d, by omega⟩ ^ 2 - w τ ⟨d + 1, hsd⟩ ^ 2) (Icc 0 T) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
            (((hcont_j ⟨d, by omega⟩).pow 2).sub ((hcont_j ⟨d + 1, hsd⟩).pow 2))
            (fun τ hτ => by
              have hτI := interior_subset hτ
              have hmem : Icc 0 T ∈ 𝓝 τ := by rw [interior_Icc] at hτ; exact Icc_mem_nhds hτ.1 hτ.2
              exact (((hode τ hτI ⟨d, by omega⟩).hasDerivAt hmem).pow 2 |>.fun_sub
                (((hode τ hτI ⟨d + 1, hsd⟩).hasDerivAt hmem).pow 2)).differentiableAt.differentiableWithinAt)
            fun τ hτ => by
              have hτI := interior_subset hτ
              have hmem : Icc 0 T ∈ 𝓝 τ := by rw [interior_Icc] at hτ; exact Icc_mem_nhds hτ.1 hτ.2
              have hd1 : HasDerivAt (fun τ' => w τ' ⟨d, by omega⟩ ^ 2) (2 * w τ ⟨d, by omega⟩ ^ 1 * stairNegGrad (fun _ => 1) (w τ) ⟨d, by omega⟩) τ :=
                ((hode τ hτI ⟨d, by omega⟩).hasDerivAt hmem).pow 2
              have hd2 : HasDerivAt (fun τ' => w τ' ⟨d + 1, hsd⟩ ^ 2) (2 * w τ ⟨d + 1, hsd⟩ ^ 1 * stairNegGrad (fun _ => 1) (w τ) ⟨d + 1, hsd⟩) τ :=
                ((hode τ hτI ⟨d + 1, hsd⟩).hasDerivAt hmem).pow 2
              rw [(hd1.fun_sub hd2).deriv]
              have hbal := staircase_adj_balance_diff (fun _ => 1) (w τ) ⟨d, by omega⟩ hsd
              have hple := hall_le1 τ hτI ⟨d, by omega⟩
              have hpnn := prefixProdW_nonneg_of_nonneg_d57 (hnn τ hτI) d
              nlinarith
        have h0 := hmono ⟨le_rfl, hT⟩ hs hs.1
        dsimp only at h0; rw [hw0, hw0] at h0
        have : w s ⟨d + 1, hsd⟩ ≤ w s ⟨d, by omega⟩ := by
          nlinarith [hnn s hs ⟨d, by omega⟩, hnn s hs ⟨d + 1, hsd⟩]
        exact le_trans this (ih (by omega))
    unfold prefixProdW
    have h1 : ∏ j : Fin K, (if j.val ≤ m.val then w s j else 1) ≤
        ∏ j : Fin K, (if j.val = 0 then w s ⟨0, hK⟩ else 1) :=
      Finset.prod_le_prod (fun j _ => by
        by_cases hj : j.val ≤ m.val
        · simp [hj, hnn s hs j]
        · simp [hj]) fun j _ => by
        by_cases h0 : j.val = 0
        · have : j = ⟨0, hK⟩ := Fin.ext h0; subst this; simp
        · by_cases hj : j.val ≤ m.val
          · simp [hj, h0]; linarith [hw_dec j.val j.isLt, hw0_half s hs]
          · simp [hj, h0]
    have h2 : (∏ j : Fin K, if j.val = 0 then w s ⟨0, hK⟩ else 1) = w s ⟨0, hK⟩ := by
      rw [Finset.prod_eq_single ⟨0, hK⟩]
      · simp
      · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h2] at h1; exact le_trans h1 (hw0_half s hs)
  -- Induct on i using `staircase_all_K_gf_quad_upper_barrier`!
  intro t ht i
  suffices h : ∀ (n : ℕ) (hn : n < K), w t ⟨n, hn⟩ ≤ w t ⟨0, hK⟩ ^ (2 ^ n) from h i.val i.isLt
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hsn
    have hn : n < K := Nat.lt_of_succ_lt hsn
    have hstep := staircase_all_K_gf_quad_upper_barrier hT hode hw0 hnn ⟨n, hn⟩ hsn
      (fun s hs => hprod_half s hs ⟨n, hn⟩)
      (fun s hs m _ => le_trans (hprod_half s hs m) (by norm_num)) t ht
    calc w t ⟨n + 1, hsn⟩ ≤ w t ⟨n, hn⟩ ^ 2 := hstep
      _ ≤ (w t ⟨0, hK⟩ ^ (2 ^ n)) ^ 2 := pow_le_pow_left₀ (hnn t ht ⟨n, hn⟩) (ih hn) 2
      _ = w t ⟨0, hK⟩ ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ]

/-! ### 6. Boundary Saddle Counterexample & Concrete Non-Vacuous Witnesses -/

/-- **Counterexample showing `∀ i, 0 ≤ w₀ i` cannot be dropped**:
At `K = 2, α = ![1, 1], w₀ = ![0, -1]`, the constant trajectory stays trapped forever at `L = 1`. -/
theorem staircase_neg_boundary_saddle_counterexample :
    let α : Fin 2 → ℝ := ![1, 1]
    let w₀ : Fin 2 → ℝ := ![0, -1]
    (∀ i : Fin 2, stairNegGrad α w₀ i = 0) ∧
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => w₀) (stairNegGrad α w₀) t) ∧
    staircaseLoss α w₀ = 1 := by
  intro α w₀
  have hp0 : prefixProdW w₀ 0 = 0 := prefixProdW_eq_zero_of_coord_zero w₀ 0 0 le_rfl (by simp [w₀])
  have hp1 : prefixProdW w₀ 1 = 0 := prefixProdW_eq_zero_of_coord_zero w₀ 1 0 (by omega) (by simp [w₀])
  have hcrit : ∀ i : Fin 2, stairNegGrad α w₀ i = 0 := fun i => by
    fin_cases i
    · unfold stairNegGrad; simp [Fin.sum_univ_two, hp0, hp1, prodExcept, α, w₀]
    · unfold stairNegGrad; simp [prodExcept, α, w₀]
  refine ⟨hcrit, fun t => ?_, ?_⟩
  · have : stairNegGrad α w₀ = 0 := funext hcrit
    rw [this]; exact hasDerivAt_const t w₀
  · unfold staircaseLoss; simp [Fin.sum_univ_two, hp0, hp1, α]; norm_num

/-- **Concrete Non-Vacuous Witnesses (`D57`)**:
1. `K = 4`, non-monotone positive targets `α = ![2, 1, 3, 3/2]`, mixed-zero/large init `w₀ = ![0, 5, 0, 3]`:
   unconditional `∃ w` on `Ici 0`, instant positivity `∀ t > 0`, monotone Bregman decay, exact
   dissipation integral, global convergence `w t → ![2, 1/2, 3, 1/2]` and `L(w t) → 0`.
2. `K = 5`, unit target `α = 1`, `w₀ = 0`: unconditional `∃ w`, sharp RMS bound
   `∑_i (w t i)^2 ≤ 5 * (1 + exp 2)`, `∫_0^t diss ≤ 5 / 4`, `w_i(t) ≤ w₀(t)^(2^i)` while `w₀ ≤ 1/2`,
   and `K`-independent `exp(-(t - T₀) / 72)` tail after `{L ≤ 1/8}`.
3. `K = 2`, boundary saddle `w₀ = ![0, -1]` permanently stuck at `L = 1`. -/
theorem d57_bregman_global_witness :
    (let α : Fin 4 → ℝ := ![2, 1, 3, 3 / 2]
     let w₀ : Fin 4 → ℝ := ![0, 5, 0, 3]
     ∃ w : ℝ → Fin 4 → ℝ,
       w 0 = w₀ ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad α (w t)) t) ∧
       (∀ t > 0, ∀ i : Fin 4, 0 < w t i ∧ 0 < prefixProdW (w t) i.val) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss α (w τ) =
         stairBregman α w₀ - stairBregman α (w t)) ∧
       Tendsto (fun t => staircaseLoss α (w t)) atTop (𝓝 0) ∧
       Tendsto (fun t => w t 0) atTop (𝓝 2) ∧
       Tendsto (fun t => w t 1) atTop (𝓝 (1 / 2)) ∧
       Tendsto (fun t => w t 2) atTop (𝓝 3) ∧
       Tendsto (fun t => w t 3) atTop (𝓝 (1 / 2))) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
       w 0 = 0 ∧
       (∀ t > 0, HasDerivAt w (stairNegGrad (fun _ => 1) (w t)) t) ∧
       (∀ t ≥ 0, ∑ i : Fin 5, w t i ^ 2 ≤ 5 * (1 + Real.exp 2)) ∧
       (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, stairBregmanDiss (fun _ => 1) (w τ) ≤ 5 / 4) ∧
       (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1 / 2) →
         ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin 5, w t i ≤ w t 0 ^ (2 ^ i.val)) ∧
       (∃ T₀ ≥ 0, staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
         ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
           staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    (∃ w₀ : Fin 2 → ℝ, (∀ i : Fin 2, stairNegGrad (fun _ => 1) w₀ i = 0) ∧
      staircaseLoss (fun _ => 1) w₀ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · let α : Fin 4 → ℝ := ![2, 1, 3, 3 / 2]
    let w₀ : Fin 4 → ℝ := ![0, 5, 0, 3]
    have hα : ∀ i : Fin 4, 0 < α i := fun i => by fin_cases i <;> norm_num [α]
    have hw₀ : ∀ i : Fin 4, 0 ≤ w₀ i := fun i => by fin_cases i <;> norm_num [w₀]
    obtain ⟨w, hw_0, _, hw_d, _, _, hw_pos, _, _, hftc, _, hL0, hwt, _⟩ :=
      staircase_all_K_arb_alpha_well_posed_and_global_conv hα hw₀
    have ht0 : targetW α 0 = 2 := by simp [targetW, α]
    have ht1 : targetW α 1 = 1 / 2 := by simp [targetW, α]
    have ht2 : targetW α 2 = 3 := by simp [targetW, α]
    have ht3 : targetW α 3 = 1 / 2 := by simp [targetW, α]; norm_num
    exact ⟨w, hw_0, hw_d, hw_pos, hftc, hL0,
      ht0 ▸ hwt 0, ht1 ▸ hwt 1, ht2 ▸ hwt 2, ht3 ▸ hwt 3⟩
  · obtain ⟨w, hw_0, hw_d_pi, hw_d, _, hw_bd, _, _, hrms, hftc, _, _, _, htail⟩ :=
      staircase_all_K_arb_alpha_well_posed_and_global_conv (K := 5)
        (α := fun _ => 1) (w₀ := 0) (fun _ => one_pos) (fun _ => le_rfl)
    have hV0 : stairBregman (fun _ : Fin 5 => (1 : ℝ)) 0 = 5 / 4 := by
      unfold stairBregman stairBregmanPhi
      simp [targetW_one]; norm_num
    have hsum_u : ∑ i : Fin 5, targetW (fun _ : Fin 5 => (1 : ℝ)) i ^ 2 = 5 := by
      simp [targetW_one]
    refine ⟨w, hw_0, hw_d, fun t ht => ?_, fun t ht => ?_, fun T hT hh t ht i => ?_, htail (fun _ => rfl)⟩
    · have h := hrms t ht; rw [hV0, hsum_u] at h; linarith
    · rw [hftc t ht, hV0]
      linarith [stairBregman_nonneg (α := fun _ : Fin 5 => (1 : ℝ)) (fun _ => one_pos) (w t)]
    · exact staircase_all_K_gf_doubly_exp_w0_upper (by omega : 0 < 5) hT
        (fun s hs j => (hasDerivWithinAt_pi.mp (hw_d_pi s hs.1) j).mono Icc_subset_Ici_self)
        (fun j => congrFun hw_0 j)
        (fun s hs j => (hw_bd s hs.1 j).1) hh t ht i
  · obtain ⟨hcrit, _, hL⟩ := staircase_neg_boundary_saddle_counterexample
    exact ⟨![0, -1], by simpa using hcrit, by simpa using hL⟩

end TheoryLab.NNSubRiemannian.D57StaircaseBregmanLyapunov
