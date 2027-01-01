import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O55BilinearCriticalAndUnbalanced

/-!
# O58 (`O-2` | `O52 × O54 × O55 × O57`):
# Bilinear EoS Global Escape Threshold (`η z = 2`), Full 3-Branch Horseshoe,
# Sub-Escape Period-3 Chaos, and 2D Unbalanced Triple-Exponential Blowup Basins

Closes key open gaps left by `O57` (`O-2`: *"arbitrary large `B₀` outside all `p`-boxes,
global unbalanced `η z > 1`"*), directly extending `O54` (`abStep`, `bilinearVec_AB_exact_step`,
`bilinearVecIter_AB_eq`) and `O55` (`balG`, `continuous_balG`):

1. **Universal Balanced Escape Threshold `μ = 2` (`∀ d, η > 0, z > 0`)**:
   - `balG_peak_vs_right_fixed`: exact factorization
     `4 * (1 + μ) ^ 3 - 27 * (2 + μ) = (μ - 2) * (2 * μ + 5) ^ 2` and sharp trichotomy:
     `peak < 2 + μ ↔ μ < 2`, `peak = 2 + μ ↔ μ = 2` (`= 4`), `2 + μ < peak ↔ 2 < μ`.
   - `balG_invariant_Icc_of_le_two`: for `0 < μ ≤ 2`, `[0, 2 + μ]` is globally positively
     invariant under `balG μ`.
   - `balG_above_right_fixed_blowup` & `bilinear_balanced_above_escape_blowup`: for ALL `μ > 0`,
     if `A₀ > 2 + μ`, then `A_{t+1} > A_t` strictly, `A_{t+1} ≥ c A_t ^ 3` tail, and
     `A_t, L_t, S_t → +∞`!
   - `bilinear_balanced_super_two_peak_blowup`: for ALL `μ > 2`, starting at the peak
     `A₀ = (1 + μ) / 3` escapes past `2 + μ` in **1 step** and diverges to `+∞`.

2. **Full 3-Branch Horseshoe & Universal Symbolic Dynamics at `μ = 2` (`balG 2 x = (3 - x)² x`)**:
   - Partition `[0, 4]` into `I₀ = [0, 1]`, `I₁ = [1, 3]`, `I₂ = [3, 4]`, each strictly monotone
     and mapping onto `[0, 4]`.
   - `balG_two_full_horseshoe_tracking`: EVERY infinite sequence `s : ℕ → Fin 3` is tracked by
     some `x ∈ [0, 4]` for all `t : ℕ`.
   - `balG_two_periodic_word`: EVERY periodic word `w : Fin p → Fin 3` (`p ≥ 1`) is realized by
     a `p`-periodic point `x ∈ [0, 4]`.
   - `balG_two_all_minimal_periods`: EVERY `p ≥ 1` has a point in `[0, 4]` with **exact minimal
     period `p`** (using strictly disjoint `I₀ = [0, 1]` and `I₂ = [3, 4]`).
   - `balG_two_branch_divergence`: for every `s : ℕ → Fin 3` and `k : ℕ`, there exist points
     sharing the exact length-`k` symbol prefix that separate by `≥ 2` at step `k`.
   - `bilinear_balanced_mu_two_horseshoe`: lifts ALL of the above to `bilinearVecIter` for
     every `d ≥ 1`, `η > 0`, `z = 2 / η` (`a₀ = b₀`).

3. **Sub-Escape Period-3 Orbit at `μ = 17/10 < 2`**:
   - Proves `[0, (4/27)(27/10)^3] ⊂ [0, 37/10]` is positively invariant under `balG (17/10)`.
   - `balG_subtwo_period3` & `bilinear_balanced_subtwo_period3`: proves `∃ x₀ ∈ (1/5, 1/4)` with
     `(balG (17/10))^[3] x₀ = x₀` and `x₀ < f(x₀) < f²(x₀)` (exact minimal period `3` strictly
     below the escape boundary `μ = 2`!).

4. **Universal 2D Unbalanced Two-Sided Triple-Exponential Blowup Basins (`∀ d, η > 0, z > 0`)**:
   - Uses the exact polynomial identity
     `r * (r - 1) ^ 2 - (r + 1) ^ 2 * (r - 8) - 4 * (r - 1) ^ 2 = 24 * r + 4 > 0`.
   - `abStep_excessB_blowup` / `bilinear_unbalanced_excessB_blowup`: for ALL `A₀ ≥ 0, B₀ > 0` with
     `r₀ := B₀ - A₀ + μ ≥ max 4 (2 * μ)` and `r₀ * (B₀ - A₀) ≥ 8 * B₀`, proves for all `t`:
     `r_{t+1} ≥ r_t ^ 2`, `r_t ≥ 4 ^ (2 ^ t)`, `B_{t+1} = (r_t - 1) ^ 2 * B_t`, and
     `r_t, B_t, L_t, S_t → +∞`!
   - `abStep_excessB_cubic_of_half`: cubic growth `B' ≥ (1/4) * B ^ 3` whenever `2 * A + 2 ≤ B`.
   - `abStep_excessA_blowup` / `bilinear_unbalanced_excessA_blowup`: symmetric excess-`A` basin
     (`R₀ := A₀ - B₀ - μ ≥ max 4 (2 * μ)`, `R₀ * (A₀ - B₀) ≥ 8 * A₀`).
   - `bilinear_unbalanced_wedge_blowup`: symmetric wedge corollary requiring only
     `|R₀| ≥ max 4 (2 * μ)` and `R₀ ^ 2 ≥ 16 * max A₀ B₀` (admits `A₀ / B₀ → 1`!).

5. **Concrete `d = 2` Witnesses (`o58_bilinear_horseshoe_and_blowup_witness`)**.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39
open TheoryLab.NNSubRiemannian.O43EoS
open TheoryLab.NNSubRiemannian.O52GenEoS
open TheoryLab.NNSubRiemannian.O54BilinearBasin
open TheoryLab.NNSubRiemannian.O55BilinearFull

namespace TheoryLab.NNSubRiemannian.O58BilinearHorseshoe

/-! ### 0. Shared Balanced Lifting Helpers -/

/-- Exact projection of balanced `bilinearVecIter η z a₀ a₀` onto `(balG (η * z))^[t]`. -/
lemma bilinearVecIter_balanced_proj {d : ℕ} (η z : ℝ) (a₀ : Fin d → ℝ) (t : ℕ) :
    let traj := bilinearVecIter η z a₀ a₀ t
    bilinA η traj.1 traj.2 = (balG (η * z))^[t] (η * dotProduct a₀ a₀) ∧
    bilinB η traj.1 traj.2 = 0 := by
  induction t with
  | zero =>
    simp only [bilinearVecIter, Function.iterate_zero_apply, bilinA, bilinB,
      bilinearAlpha, bilinearBeta, sub_self, dotProduct_zero, zero_div, mul_zero, and_true]
    have hadd : dotProduct (a₀ + a₀) (a₀ + a₀) = 4 * dotProduct a₀ a₀ := by
      simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hadd]; ring
  | succ t ih =>
    have hst := bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ a₀ t).1
      (bilinearVecIter η z a₀ a₀ t).2
    dsimp only at hst
    have ht1 : bilinearVecIter η z a₀ a₀ (t + 1) =
        bilinearVecStep η z (bilinearVecIter η z a₀ a₀ t) := rfl
    rw [ht1]
    have heq := hst.2.2.2.2.2
    rw [ih.1, ih.2] at heq
    unfold abStep at heq; dsimp only at heq
    constructor
    · have := congr_arg Prod.fst heq
      rw [Function.iterate_succ_apply']
      simpa [balG] using this
    · have := congr_arg Prod.snd heq
      simpa using this

/-- Realize any target scalar `x₀ ≥ 0` via a balanced vector `a₀ ∈ Fin d → ℝ` (`0 < d, 0 < η`). -/
lemma exists_balanced_vec_of_nonneg {d : ℕ} (hd : 0 < d) {η x₀ : ℝ} (hη : 0 < η) (hx₀ : 0 ≤ x₀) :
    ∃ a₀ : Fin d → ℝ, η * dotProduct a₀ a₀ = x₀ := by
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨fun i => if i = i₀ then Real.sqrt (x₀ / η) else 0, ?_⟩
  have hdp : dotProduct (fun i : Fin d => if i = i₀ then Real.sqrt (x₀ / η) else 0)
      (fun i : Fin d => if i = i₀ then Real.sqrt (x₀ / η) else 0) = x₀ / η := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte, Real.mul_self_sqrt (div_nonneg hx₀ hη.le)]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hdp]
  field_simp [hη.ne']

/-- Exact scalar formula for loss and sharpness along a balanced trajectory (`B = 0`). -/
lemma balanced_loss_and_sharp {d : ℕ} {η z : ℝ} (hη : 0 < η) (a₀ : Fin d → ℝ) (t : ℕ) :
    let traj := bilinearVecIter η z a₀ a₀ t
    let At := (balG (η * z))^[t] (η * dotProduct a₀ a₀)
    bilinA η traj.1 traj.2 = At ∧
    bilinearRes z traj.1 traj.2 = (At - η * z) / η ∧
    bilinearVecLoss z traj.1 traj.2 = (At - η * z) ^ 2 / (2 * η ^ 2) ∧
    bilinearSharp traj.1 traj.2 = 2 * At / η := by
  intro traj At
  have hp := bilinearVecIter_balanced_proj η z a₀ t
  have hst := bilinearVec_AB_exact_step η z traj.1 traj.2
  dsimp only at hst hp
  have hA : bilinA η traj.1 traj.2 = At := hp.1
  have hB : bilinB η traj.1 traj.2 = 0 := hp.2
  have hR : bilinearRes z traj.1 traj.2 = (At - η * z) / η := by
    have h := hst.2.2.1; rw [hA, hB] at h; field_simp [hη.ne']; linarith
  have hL : bilinearVecLoss z traj.1 traj.2 = (At - η * z) ^ 2 / (2 * η ^ 2) := by
    unfold bilinearVecLoss
    change (1 / 2 : ℝ) * (bilinearRes z traj.1 traj.2) ^ 2 = _
    rw [hR]; ring
  have hS : bilinearSharp traj.1 traj.2 = 2 * At / η := by
    have h := hst.2.2.2.1; rw [hA, hB] at h; field_simp [hη.ne']; linarith
  exact ⟨hA, hR, hL, hS⟩

/-! ### 1. Universal Balanced Escape Threshold `μ = 2` -/

/-- Exact cubic peak formula `(1 + μ - x)² x ≤ (4/27)(1 + μ)³` on `[0, 1 + μ]`. -/
lemma balG_cubic_peak_le {μ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + μ) :
    balG μ x ≤ (4 / 27) * (1 + μ) ^ 3 := by
  have h : (4 / 27) * (1 + μ) ^ 3 - balG μ x =
      (1 + μ - 3 * x) ^ 2 * (4 * (1 + μ) - 3 * x) / 27 := by unfold balG; ring
  have hnn : 0 ≤ (1 + μ - 3 * x) ^ 2 * (4 * (1 + μ) - 3 * x) / 27 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith

/-- Exact factorization comparing the unimodal peak `(4/27)(1 + μ)³` to the right fixed point
`2 + μ`, isolating **`μ = 2`** as the universal balanced escape boundary. -/
theorem balG_peak_vs_right_fixed (μ : ℝ) :
    4 * (1 + μ) ^ 3 - 27 * (2 + μ) = (μ - 2) * (2 * μ + 5) ^ 2 ∧
    (0 < μ → ((4 / 27) * (1 + μ) ^ 3 < 2 + μ ↔ μ < 2)) ∧
    (0 < μ → ((4 / 27) * (1 + μ) ^ 3 = 2 + μ ↔ μ = 2)) ∧
    (0 < μ → (2 + μ < (4 / 27) * (1 + μ) ^ 3 ↔ 2 < μ)) := by
  have hfac : 4 * (1 + μ) ^ 3 - 27 * (2 + μ) = (μ - 2) * (2 * μ + 5) ^ 2 := by ring
  refine ⟨hfac, ?_, ?_, ?_⟩
  · intro hμ
    have hsq : 0 < (2 * μ + 5) ^ 2 := sq_pos_of_pos (by linarith)
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro hμ
    have hsq : 0 < (2 * μ + 5) ^ 2 := sq_pos_of_pos (by linarith)
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · intro hμ
    have hsq : 0 < (2 * μ + 5) ^ 2 := sq_pos_of_pos (by linarith)
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- For ALL `0 < μ ≤ 2`, `[0, 2 + μ]` is globally positively invariant under `balG μ`. -/
theorem balG_invariant_Icc_of_le_two {μ x : ℝ} (_hμ0 : 0 < μ) (hμ2 : μ ≤ 2)
    (hx0 : 0 ≤ x) (hx2 : x ≤ 2 + μ) :
    0 ≤ balG μ x ∧ balG μ x ≤ 2 + μ := by
  constructor
  · unfold balG; exact mul_nonneg (sq_nonneg _) hx0
  · by_cases hle : x ≤ 1 + μ
    · have hpk := balG_cubic_peak_le hx0 hle
      have hfac := (balG_peak_vs_right_fixed μ).1
      have hpk_le : (4 / 27) * (1 + μ) ^ 3 ≤ 2 + μ := by
        nlinarith [sq_nonneg (2 * μ + 5)]
      exact hpk.trans hpk_le
    · push_neg at hle
      have hdiff : balG μ x ≤ x := by
        have h : x - balG μ x = x * (x - μ) * (2 + μ - x) := by unfold balG; ring
        have hnn : 0 ≤ x * (x - μ) * (2 + μ - x) :=
          mul_nonneg (mul_nonneg hx0 (by linarith)) (by linarith)
        linarith
      exact hdiff.trans hx2

/-- Super-exponential/cubic blowup of `balG μ` for ALL `μ > 0` and ALL `A₀ > 2 + μ`. -/
theorem balG_above_right_fixed_blowup {μ A₀ : ℝ} (hμ0 : 0 < μ) (hA₀ : 2 + μ < A₀) :
    let seq := fun t => (balG μ)^[t] A₀
    (∀ t, 2 + μ < seq t) ∧
    (∀ t, seq t < seq (t + 1)) ∧
    Tendsto seq atTop atTop ∧
    (∀ t, seq t ≥ 2 * (1 + μ) → (1 / 4 : ℝ) * (seq t) ^ 3 ≤ seq (t + 1)) := by
  intro seq
  have hstep_gt : ∀ x, 2 + μ < x → x < balG μ x := fun x hx => by
    have h : balG μ x - x = x * (x - μ) * (x - (2 + μ)) := by unfold balG; ring
    have hp : 0 < x * (x - μ) * (x - (2 + μ)) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith
  have hgt : ∀ t, 2 + μ < seq t := by
    intro t
    induction t with
    | zero => simpa [seq] using hA₀
    | succ m ih =>
        have hst : seq (m + 1) = balG μ (seq m) := Function.iterate_succ_apply' _ _ _
        rw [hst]; exact lt_trans ih (hstep_gt (seq m) ih)
  have hinc : ∀ t, seq t < seq (t + 1) := fun t => by
    have hst : seq (t + 1) = balG μ (seq t) := Function.iterate_succ_apply' _ _ _
    rw [hst]; exact hstep_gt (seq t) (hgt t)
  have hratio : ∃ q > 1, ∀ t, q * seq t ≤ seq (t + 1) := by
    refine ⟨(A₀ - (1 + μ)) ^ 2, by nlinarith, fun t => ?_⟩
    have hge_A0 : A₀ ≤ seq t := by
      induction t with
      | zero => simp [seq]
      | succ m ih => exact ih.trans (hinc m).le
    have hst : seq (t + 1) = (1 + μ - seq t) ^ 2 * seq t := by
      have := Function.iterate_succ_apply' (balG μ) t A₀
      rw [show seq (t + 1) = balG μ (seq t) from this]
      unfold balG; ring
    rw [hst]
    apply mul_le_mul_of_nonneg_right _ (by linarith [hgt t])
    nlinarith
  have hlim : Tendsto seq atTop atTop := by
    rcases hratio with ⟨q, hq, hstep⟩
    have hpow : ∀ t, q ^ t * A₀ ≤ seq t := by
      intro t
      induction t with
      | zero => simp [seq]
      | succ m ih =>
          calc q ^ (m + 1) * A₀ = q * (q ^ m * A₀) := by ring
            _ ≤ q * seq m := mul_le_mul_of_nonneg_left ih (by linarith)
            _ ≤ seq (m + 1) := hstep m
    have hq_lim : Tendsto (fun t => q ^ t * A₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const (by linarith)
    exact tendsto_atTop_mono hpow hq_lim
  have hcubic : ∀ t, seq t ≥ 2 * (1 + μ) → (1 / 4 : ℝ) * (seq t) ^ 3 ≤ seq (t + 1) := by
    intro t ht
    have hst : seq (t + 1) = (seq t - (1 + μ)) ^ 2 * seq t := by
      have := Function.iterate_succ_apply' (balG μ) t A₀
      rw [show seq (t + 1) = balG μ (seq t) from this]
      unfold balG; ring
    rw [hst]
    have hx : 0 < seq t := by linarith [hgt t]
    have hd : seq t / 2 ≤ seq t - (1 + μ) := by linarith
    have hsq : (seq t / 2) ^ 2 ≤ (seq t - (1 + μ)) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hsq hx.le
    linarith
  exact ⟨hgt, hinc, hlim, hcubic⟩

/-- Balanced `bilinearVecIter` blowup for ALL `d, η > 0, z > 0` whenever `η ‖a₀‖² > 2 + η z`. -/
theorem bilinear_balanced_above_escape_blowup {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (a₀ : Fin d → ℝ)
    (hA₀ : 2 + η * z < η * dotProduct a₀ a₀) :
    let traj := bilinearVecIter η z a₀ a₀
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop := by
  intro traj
  have hμ0 : 0 < η * z := mul_pos hη hz
  have hb := balG_above_right_fixed_blowup hμ0 hA₀
  have hA_eq : (fun t => bilinA η (traj t).1 (traj t).2) =
      fun t => (balG (η * z))^[t] (η * dotProduct a₀ a₀) :=
    funext fun t => (balanced_loss_and_sharp hη a₀ t).1
  have hL_eq : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
      fun t => ((balG (η * z))^[t] (η * dotProduct a₀ a₀) - η * z) ^ 2 / (2 * η ^ 2) :=
    funext fun t => (balanced_loss_and_sharp hη a₀ t).2.2.1
  have hS_eq : (fun t => bilinearSharp (traj t).1 (traj t).2) =
      fun t => 2 * (balG (η * z))^[t] (η * dotProduct a₀ a₀) / η :=
    funext fun t => (balanced_loss_and_sharp hη a₀ t).2.2.2
  rw [hA_eq, hL_eq, hS_eq]
  refine ⟨hb.2.2.1, ?_, ?_⟩
  · have hsub : Tendsto (fun t => (balG (η * z))^[t] (η * dotProduct a₀ a₀) - η * z) atTop atTop :=
      by simpa [sub_eq_add_neg] using hb.2.2.1.atTop_add (tendsto_const_nhds (x := -(η * z)))
    have hsq : Tendsto (fun t => ((balG (η * z))^[t] (η * dotProduct a₀ a₀) - η * z) ^ 2) atTop atTop :=
      Filter.tendsto_atTop_mono' atTop
        (Filter.eventually_atTop.mpr (by
          rcases Filter.eventually_atTop.mp (hsub.eventually_ge_atTop 1) with ⟨N, hN⟩
          exact ⟨N, fun t ht => by nlinarith [hN t ht]⟩)) hsub
    exact hsq.atTop_div_const (by positivity)
  · exact (hb.2.2.1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hη

/-- For ALL `d ≥ 1, η > 0, z > 0` with `η z > 2`, starting at the peak `η ‖a₀‖² = (1 + η z)/3`
escapes past `2 + η z` in **1 step** and diverges to `+∞`. -/
theorem bilinear_balanced_super_two_peak_blowup {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hsuper : 2 < η * z) (a₀ : Fin d → ℝ)
    (hpeak : η * dotProduct a₀ a₀ = (1 + η * z) / 3) :
    let traj := bilinearVecIter η z a₀ a₀
    2 + η * z < bilinA η (traj 1).1 (traj 1).2 ∧
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop := by
  intro traj
  have hμ0 : 0 < η * z := by linarith
  have h1_val : (balG (η * z))^[1] (η * dotProduct a₀ a₀) = (4 / 27) * (1 + η * z) ^ 3 := by
    simp only [Function.iterate_one, hpeak, balG]; ring
  have h1_gt : 2 + η * z < (balG (η * z))^[1] (η * dotProduct a₀ a₀) := by
    rw [h1_val]
    exact ((balG_peak_vs_right_fixed (η * z)).2.2.2 hμ0).mpr hsuper
  have hA1 : 2 + η * z < bilinA η (traj 1).1 (traj 1).2 := by
    rw [(balanced_loss_and_sharp hη a₀ 1).1]; exact h1_gt
  have htail := balG_above_right_fixed_blowup hμ0 h1_gt
  have hshift : ∀ t, (balG (η * z))^[t + 1] (η * dotProduct a₀ a₀) =
      (balG (η * z))^[t] ((balG (η * z))^[1] (η * dotProduct a₀ a₀)) := fun t => by
    rw [Function.iterate_add_apply]
  have hA_lim : Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop := by
    refine (tendsto_add_atTop_iff_nat 1).mp ?_
    have heq : (fun t => bilinA η (traj (t + 1)).1 (traj (t + 1)).2) =
        fun t => (balG (η * z))^[t] ((balG (η * z))^[1] (η * dotProduct a₀ a₀)) :=
      funext fun t => by rw [(balanced_loss_and_sharp hη a₀ (t + 1)).1, hshift t]
    rw [heq]; exact htail.2.2.1
  refine ⟨hA1, hA_lim, ?_, ?_⟩
  · have hL_eq : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
        fun t => (bilinA η (traj t).1 (traj t).2 - η * z) ^ 2 / (2 * η ^ 2) :=
      funext fun t => by
        rw [(balanced_loss_and_sharp hη a₀ t).1, (balanced_loss_and_sharp hη a₀ t).2.2.1]
    rw [hL_eq]
    have hsub : Tendsto (fun t => bilinA η (traj t).1 (traj t).2 - η * z) atTop atTop :=
      by simpa [sub_eq_add_neg] using hA_lim.atTop_add (tendsto_const_nhds (x := -(η * z)))
    have hsq : Tendsto (fun t => (bilinA η (traj t).1 (traj t).2 - η * z) ^ 2) atTop atTop :=
      Filter.tendsto_atTop_mono' atTop
        (Filter.eventually_atTop.mpr (by
          rcases Filter.eventually_atTop.mp (hsub.eventually_ge_atTop 1) with ⟨N, hN⟩
          exact ⟨N, fun t ht => by nlinarith [hN t ht]⟩)) hsub
    exact hsq.atTop_div_const (by positivity)
  · have hS_eq : (fun t => bilinearSharp (traj t).1 (traj t).2) =
        fun t => 2 * bilinA η (traj t).1 (traj t).2 / η :=
      funext fun t => by
        rw [(balanced_loss_and_sharp hη a₀ t).1, (balanced_loss_and_sharp hη a₀ t).2.2.2]
    rw [hS_eq]
    exact (hA_lim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hη

/-! ### 2. Full 3-Branch Horseshoe & Universal Symbolic Dynamics at `μ = 2` -/

/-- The 3 full-branch horseshoe intervals `I₀ = [0, 1]`, `I₁ = [1, 3]`, `I₂ = [3, 4]` for `balG 2`. -/
def horseInt : Fin 3 → Set ℝ
  | 0 => Set.Icc 0 1
  | 1 => Set.Icc 1 3
  | 2 => Set.Icc 3 4

lemma horseInt_subset_Icc4 (i : Fin 3) : horseInt i ⊆ Set.Icc (0 : ℝ) 4 := by
  fin_cases i <;> intro x hx <;> dsimp only [horseInt] at hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma isClosed_horseInt (i : Fin 3) : IsClosed (horseInt i) := by
  fin_cases i <;> exact isClosed_Icc

/-- Exact derivative of `balG 2 x = (3 - x)² x`. -/
lemma hasDerivAt_balG_two (x : ℝ) : HasDerivAt (balG 2) (3 * (3 - x) * (1 - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - 2)) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).sub_const 2)
  change HasDerivAt (fun t : ℝ => (1 - (t - 2)) ^ 2 * t) (3 * (3 - x) * (1 - x)) x
  exact ((h1.pow 2).mul (hasDerivAt_id x)).congr_deriv (by simp [Pi.pow_apply, id_eq]; ring)

/-- Exact strict monotonicity on each of the 3 full branches of `balG 2`. -/
lemma balG_two_branch_strictMono :
    StrictMonoOn (balG 2) (Set.Icc 0 1) ∧
    StrictAntiOn (balG 2) (Set.Icc 1 3) ∧
    StrictMonoOn (balG 2) (Set.Icc 3 4) := by
  refine ⟨?_, ?_, ?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_balG 2).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_balG_two x).deriv]
    exact mul_pos (mul_pos (by norm_num) (by linarith [hx.2])) (by linarith [hx.2])
  · apply strictAntiOn_of_deriv_neg (convex_Icc 1 3) (continuous_balG 2).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_balG_two x).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith [hx.2])) (by linarith [hx.1])
  · apply strictMonoOn_of_deriv_pos (convex_Icc 3 4) (continuous_balG 2).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_balG_two x).deriv]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (by linarith [hx.1]))
      (by linarith [hx.1])

/-- Pullback lemma: each branch `horseInt i` pulls back ANY `[u, v] ⊆ [0, 4]` to a closed
subinterval `[a, b] ⊆ horseInt i` mapping endpoints to `{u, v}` and image identically to `[u, v]`. -/
lemma balG_two_branch_pullback (i : Fin 3) {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv4 : v ≤ 4) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ horseInt i ∧
      (∀ x ∈ Set.Icc a b, balG 2 x ∈ Set.Icc u v) ∧
      ((balG 2 a = u ∧ balG 2 b = v) ∨ (balG 2 a = v ∧ balG 2 b = u)) := by
  have hf0 : balG 2 0 = 0 := by unfold balG; norm_num
  have hf1 : balG 2 1 = 4 := by unfold balG; norm_num
  have hf3 : balG 2 3 = 0 := by unfold balG; norm_num
  have hf4 : balG 2 4 = 4 := by unfold balG; norm_num
  have hcont : ContinuousOn (balG 2) (Set.Icc (0 : ℝ) 4) := (continuous_balG 2).continuousOn
  fin_cases i
  · -- Branch 0: [0, 1], increasing 0 → 4
    have hsm := balG_two_branch_strictMono.1
    have hcont0 : ContinuousOn (balG 2) (Set.Icc (0 : ℝ) 1) :=
      hcont.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont0
      (by rw [hf0, hf1]; exact ⟨hu0, huv.trans hv4⟩)
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont0
      (by rw [hf0, hf1]; exact ⟨hu0.trans huv, hv4⟩)
    have hab : a ≤ b := by
      by_contra hlt; push_neg at hlt
      have := hsm hb ha hlt; linarith
    refine ⟨a, b, hab, fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩,
      fun x hx => ⟨by rw [← hfa]; exact hsm.monotoneOn ha ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hx.1,
        by rw [← hfb]; exact hsm.monotoneOn ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hb hx.2⟩,
      Or.inl ⟨hfa, hfb⟩⟩
  · -- Branch 1: [1, 3], decreasing 4 → 0
    have hsa := balG_two_branch_strictMono.2.1
    have hcont1 : ContinuousOn (balG 2) (Set.Icc (1 : ℝ) 3) :=
      hcont.mono (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3) hcont1
      (by rw [hf1, hf3]; exact ⟨hu0.trans huv, hv4⟩)
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 3) hcont1
      (by rw [hf1, hf3]; exact ⟨hu0, huv.trans hv4⟩)
    have hab : a ≤ b := by
      by_contra hlt; push_neg at hlt
      have := hsa hb ha hlt; linarith
    refine ⟨a, b, hab, fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩,
      fun x hx => ⟨by rw [← hfb]; exact hsa.antitoneOn ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hb hx.2,
        by rw [← hfa]; exact hsa.antitoneOn ha ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hx.1⟩,
      Or.inr ⟨hfa, hfb⟩⟩
  · -- Branch 2: [3, 4], increasing 0 → 4
    have hsm := balG_two_branch_strictMono.2.2
    have hcont2 : ContinuousOn (balG 2) (Set.Icc (3 : ℝ) 4) :=
      hcont.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont2
      (by rw [hf3, hf4]; exact ⟨hu0, huv.trans hv4⟩)
    obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont2
      (by rw [hf3, hf4]; exact ⟨hu0.trans huv, hv4⟩)
    have hab : a ≤ b := by
      by_contra hlt; push_neg at hlt
      have := hsm hb ha hlt; linarith
    refine ⟨a, b, hab, fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩,
      fun x hx => ⟨by rw [← hfa]; exact hsm.monotoneOn ha ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hx.1,
        by rw [← hfb]; exact hsm.monotoneOn ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩ hb hx.2⟩,
      Or.inl ⟨hfa, hfb⟩⟩

/-- Finite-word full-branch cylinder lemma: every finite word of length `n` gives a closed
subinterval `[a, b] ⊆ [0, 4]` tracking the word and mapping endpoints onto `{0, 4}`. -/
lemma balG_two_word_interval (n : ℕ) (w : ℕ → Fin 3) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ Set.Icc (0 : ℝ) 4 ∧
      (∀ t < n, ∀ x ∈ Set.Icc a b, (balG 2)^[t] x ∈ horseInt (w t)) ∧
      (((balG 2)^[n] a = 0 ∧ (balG 2)^[n] b = 4) ∨
       ((balG 2)^[n] a = 4 ∧ (balG 2)^[n] b = 0)) := by
  induction n generalizing w with
  | zero =>
    exact ⟨0, 4, by norm_num, Set.Subset.rfl, fun t ht => by omega, Or.inl ⟨rfl, rfl⟩⟩
  | succ m ih =>
    obtain ⟨u, v, huv, huv_sub, huv_track, huv_end⟩ := ih (fun t => w (t + 1))
    have hu0 : 0 ≤ u := (huv_sub ⟨le_rfl, huv⟩).1
    have hv4 : v ≤ 4 := (huv_sub ⟨huv, le_rfl⟩).2
    obtain ⟨a, b, hab, hab_sub, hab_map, hab_end⟩ := balG_two_branch_pullback (w 0) hu0 huv hv4
    refine ⟨a, b, hab, hab_sub.trans (horseInt_subset_Icc4 (w 0)), ?_, ?_⟩
    · intro t ht x hx
      cases t with
      | zero => exact hab_sub hx
      | succ k =>
          rw [Function.iterate_succ_apply]
          exact huv_track k (by omega) (balG 2 x) (hab_map x hx)
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rcases hab_end with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact huv_end
      · rw [ha, hb]; rcases huv_end with ⟨h0, h4⟩ | ⟨h4, h0⟩
        · exact Or.inr ⟨h4, h0⟩
        · exact Or.inl ⟨h0, h4⟩

/-- **Full 3-Branch Horseshoe Theorem**: at critical `μ = 2`, EVERY infinite symbol sequence
`s : ℕ → Fin 3` is realized by an orbit of `balG 2` inside `[0, 4]`. -/
theorem balG_two_full_horseshoe_tracking (s : ℕ → Fin 3) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4, ∀ t : ℕ, (balG 2)^[t] x ∈ horseInt (s t) := by
  have hex : ∀ n : ℕ, ∃ x ∈ Set.Icc (0 : ℝ) 4, ∀ t < n, (balG 2)^[t] x ∈ horseInt (s t) := by
    intro n
    obtain ⟨a, b, hab, hsub, htr, _⟩ := balG_two_word_interval n s
    exact ⟨a, hsub ⟨le_rfl, hab⟩, fun t ht => htr t ht a ⟨le_rfl, hab⟩⟩
  choose xs hxs_mem hxs_tr using hex
  rcases isCompact_Icc.tendsto_subseq hxs_mem with ⟨x, hx_mem, φ, hφ_mono, hφ_lim⟩
  refine ⟨x, hx_mem, fun t => ?_⟩
  have hcont_t : Continuous (balG 2)^[t] := (continuous_balG 2).iterate t
  have hlim_t : Tendsto (fun k => (balG 2)^[t] (xs (φ k))) atTop (nhds ((balG 2)^[t] x)) :=
    (hcont_t.tendsto x).comp hφ_lim
  have hev : ∀ᶠ k in atTop, (balG 2)^[t] (xs (φ k)) ∈ horseInt (s t) :=
    Filter.eventually_atTop.mpr ⟨t + 1, fun k hk =>
      hxs_tr (φ k) t (lt_of_lt_of_le (Nat.lt_of_succ_le hk) (hφ_mono.id_le k))⟩
  exact (isClosed_horseInt (s t)).mem_of_tendsto hlim_t hev

/-- **Universal Periodic Word Realization at `μ = 2`**: every period `p ≥ 1` and every word
`w : Fin p → Fin 3` is realized by an exact `p`-periodic orbit of `balG 2` in `[0, 4]`. -/
theorem balG_two_periodic_word {p : ℕ} (hp : 0 < p) (w : Fin p → Fin 3) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4,
      (balG 2)^[p] x = x ∧
      ∀ t : ℕ, (balG 2)^[t] x ∈ horseInt (w ⟨t % p, Nat.mod_lt t hp⟩) := by
  let wext : ℕ → Fin 3 := fun t => w ⟨t % p, Nat.mod_lt t hp⟩
  obtain ⟨a, b, hab, hsub, htr, hend⟩ := balG_two_word_interval p wext
  let g : ℝ → ℝ := fun x => (balG 2)^[p] x - x
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    (((continuous_balG 2).iterate p).sub continuous_id).continuousOn
  have ha_mem := hsub ⟨le_rfl, hab⟩
  have hb_mem := hsub ⟨hab, le_rfl⟩
  have hroot : ∃ x ∈ Set.Icc a b, g x = 0 := by
    rcases hend with ⟨ha0, hb4⟩ | ⟨ha4, hb0⟩
    · have hga : g a ≤ 0 := by dsimp only [g]; rw [ha0]; linarith [ha_mem.1]
      have hgb : 0 ≤ g b := by dsimp only [g]; rw [hb4]; linarith [hb_mem.2]
      exact intermediate_value_Icc hab hcont_g ⟨hga, hgb⟩
    · have hga : 0 ≤ g a := by dsimp only [g]; rw [ha4]; linarith [ha_mem.2]
      have hgb : g b ≤ 0 := by dsimp only [g]; rw [hb0]; linarith [hb_mem.1]
      exact intermediate_value_Icc' hab hcont_g ⟨hgb, hga⟩
  obtain ⟨x, hx_ab, hgx⟩ := hroot
  have hper : (balG 2)^[p] x = x := sub_eq_zero.mp hgx
  refine ⟨x, hsub hx_ab, hper, fun t => ?_⟩
  have hmod : (balG 2)^[t] x = (balG 2)^[t % p] x := by
    have hdiv : ∀ q r : ℕ, (balG 2)^[p * q + r] x = (balG 2)^[r] x := by
      intro q r
      induction q with
      | zero => simp
      | succ k ih =>
          rw [show p * (k + 1) + r = (p * k + r) + p by ring, Function.iterate_add_apply, hper, ih]
    have := hdiv (t / p) (t % p)
    rwa [Nat.div_add_mod] at this
  rw [hmod]
  have hfin : (⟨(t % p) % p, Nat.mod_lt (t % p) hp⟩ : Fin p) = ⟨t % p, Nat.mod_lt t hp⟩ :=
    Fin.ext (Nat.mod_mod t p)
  have h1 := htr (t % p) (Nat.mod_lt t hp) x hx_ab
  dsimp only [wext] at h1
  rwa [hfin] at h1

/-- **Exact Minimal Periods for ALL `p ≥ 1` at `μ = 2`**: since `I₀ = [0, 1]` and `I₂ = [3, 4]`
are strictly disjoint, the periodic word `(2, 0, 0, ..., 0)` yields a point of exact minimal
period `p`. -/
theorem balG_two_all_minimal_periods {p : ℕ} (hp : 0 < p) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4,
      (balG 2)^[p] x = x ∧ ∀ k : ℕ, 0 < k → k < p → (balG 2)^[k] x ≠ x := by
  let w : Fin p → Fin 3 := fun i => if i.val = 0 then 2 else 0
  obtain ⟨x, hx, hper, htr⟩ := balG_two_periodic_word hp w
  refine ⟨x, hx, hper, fun k hk0 hkp => ?_⟩
  have hx2 : x ∈ Set.Icc (3 : ℝ) 4 := by
    have := htr 0
    simp only [Function.iterate_zero_apply, Nat.zero_mod, w, ↓reduceIte, horseInt] at this
    exact this
  have hxk0 : (balG 2)^[k] x ∈ Set.Icc (0 : ℝ) 1 := by
    have := htr k
    have hfi : (⟨k % p, Nat.mod_lt k hp⟩ : Fin p) = ⟨k, hkp⟩ := Fin.ext (Nat.mod_eq_of_lt hkp)
    rw [hfi] at this
    have hne : k ≠ 0 := by omega
    simp only [w, hne, ↓reduceIte, horseInt] at this
    exact this
  intro heq; linarith [hx2.1, hxk0.2]

/-- **Branch Divergence at `μ = 2`**: for every symbol sequence `s : ℕ → Fin 3` and every prefix
length `k : ℕ`, there exist two orbits in `[0, 4]` sharing the exact first `k` symbols that
separate by distance **`≥ 2`** at step `k`. -/
theorem balG_two_branch_divergence (s : ℕ → Fin 3) (k : ℕ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 4, ∃ y ∈ Set.Icc (0 : ℝ) 4,
      (∀ t < k, (balG 2)^[t] x ∈ horseInt (s t) ∧ (balG 2)^[t] y ∈ horseInt (s t)) ∧
      2 ≤ |(balG 2)^[k] x - (balG 2)^[k] y| := by
  let s1 : ℕ → Fin 3 := fun t => if t < k then s t else 0
  let s2 : ℕ → Fin 3 := fun t => if t < k then s t else 2
  obtain ⟨x, hx, htx⟩ := balG_two_full_horseshoe_tracking s1
  obtain ⟨y, hy, hty⟩ := balG_two_full_horseshoe_tracking s2
  refine ⟨x, hx, y, hy, fun t ht => ?_, ?_⟩
  · exact ⟨by simpa [s1, ht] using htx t, by simpa [s2, ht] using hty t⟩
  · have hxk : (balG 2)^[k] x ∈ Set.Icc (0 : ℝ) 1 := by simpa [s1, horseInt] using htx k
    have hyk : (balG 2)^[k] y ∈ Set.Icc (3 : ℝ) 4 := by simpa [s2, horseInt] using hty k
    rw [abs_of_neg (by linarith [hxk.2, hyk.1])]
    linarith [hxk.2, hyk.1]

/-- **Lifted Full Horseshoe & All Minimal Periods in `bilinearVecIter` (`∀ d ≥ 1, η > 0, η z = 2`)**. -/
theorem bilinear_balanced_mu_two_horseshoe {d : ℕ} (hd : 0 < d) {η z : ℝ}
    (hη : 0 < η) (hμ2 : η * z = 2) :
    (∀ s : ℕ → Fin 3, ∃ a₀ : Fin d → ℝ,
      ∀ t : ℕ, bilinA η (bilinearVecIter η z a₀ a₀ t).1 (bilinearVecIter η z a₀ a₀ t).2 ∈
        horseInt (s t)) ∧
    (∀ p : ℕ, 0 < p → ∃ a₀ : Fin d → ℝ,
      bilinA η (bilinearVecIter η z a₀ a₀ p).1 (bilinearVecIter η z a₀ a₀ p).2 =
        bilinA η a₀ a₀ ∧
      ∀ k : ℕ, 0 < k → k < p →
        bilinA η (bilinearVecIter η z a₀ a₀ k).1 (bilinearVecIter η z a₀ a₀ k).2 ≠
          bilinA η a₀ a₀) := by
  constructor
  · intro s
    obtain ⟨x, hx, htr⟩ := balG_two_full_horseshoe_tracking s
    obtain ⟨a₀, ha₀⟩ := exists_balanced_vec_of_nonneg hd hη hx.1
    refine ⟨a₀, fun t => ?_⟩
    rw [(balanced_loss_and_sharp hη a₀ t).1, hμ2, ha₀]
    exact htr t
  · intro p hp
    obtain ⟨x, hx, hper, hmin⟩ := balG_two_all_minimal_periods hp
    obtain ⟨a₀, ha₀⟩ := exists_balanced_vec_of_nonneg hd hη hx.1
    have h0 : bilinA η a₀ a₀ = η * dotProduct a₀ a₀ := by
      have := (balanced_loss_and_sharp (z := z) hη a₀ 0).1
      simpa [bilinearVecIter, Function.iterate_zero_apply] using this
    refine ⟨a₀, ?_, fun k hk0 hkp => ?_⟩
    · rw [(balanced_loss_and_sharp hη a₀ p).1, h0, hμ2, ha₀]
      exact hper
    · rw [(balanced_loss_and_sharp hη a₀ k).1, h0, hμ2, ha₀]
      exact hmin k hk0 hkp

/-! ### 3. Sub-Escape Period-3 Orbit at `μ = 17/10 < 2` -/

/-- Exact derivative of `balG (17/10)`. -/
private lemma hasDerivAt_balG_17_10 (x : ℝ) :
    HasDerivAt (balG (17 / 10)) (3 * (27 / 10 - x) * (9 / 10 - x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - (t - 17 / 10)) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).sub_const (17 / 10))
  change HasDerivAt (fun t : ℝ => (1 - (t - 17 / 10)) ^ 2 * t)
    (3 * (27 / 10 - x) * (9 / 10 - x)) x
  exact ((h1.pow 2).mul (hasDerivAt_id x)).congr_deriv (by simp [Pi.pow_apply, id_eq]; ring)

/-- **Sub-Escape Period-3 Orbit (`μ = 17/10 < 2`)**:
The peak interval `[0, 2916/1000] ⊂ [0, 37/10]` is strictly invariant under `balG (17/10)`,
and contains a genuine period-3 orbit `x₀ ∈ (1/5, 1/4)` with `x₀ < f(x₀) < f²(x₀)` and
`f³(x₀) = x₀` (exact minimal period `3`, strictly below the escape threshold `μ = 2`!). -/
theorem balG_subtwo_period3 :
    (∀ x ∈ Set.Icc (0 : ℝ) (2916 / 1000), balG (17 / 10) x ∈ Set.Icc (0 : ℝ) (2916 / 1000)) ∧
    ∃ x₀ ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4),
      balG (17 / 10) (balG (17 / 10) (balG (17 / 10) x₀)) = x₀ ∧
      x₀ < balG (17 / 10) x₀ ∧
      balG (17 / 10) x₀ < balG (17 / 10) (balG (17 / 10) x₀) ∧
      (balG (17 / 10))^[3] x₀ = x₀ ∧
      balG (17 / 10) x₀ ≠ x₀ ∧
      (balG (17 / 10))^[2] x₀ ≠ x₀ := by
  let f := balG (17 / 10)
  have hinv : ∀ x ∈ Set.Icc (0 : ℝ) (2916 / 1000), f x ∈ Set.Icc (0 : ℝ) (2916 / 1000) := by
    intro x hx
    constructor
    · unfold f balG; exact mul_nonneg (sq_nonneg _) hx.1
    · by_cases hle : x ≤ 27 / 10
      · have hpk := balG_cubic_peak_le (μ := 17 / 10) hx.1 (by linarith)
        calc f x ≤ (4 / 27) * (1 + 17 / 10 : ℝ) ^ 3 := hpk
          _ = 2916 / 1000 := by norm_num
      · push_neg at hle
        have hdiff : x - f x = x * (x - 17 / 10) * (37 / 10 - x) := by unfold f balG; ring
        have hnn : 0 ≤ x * (x - 17 / 10) * (37 / 10 - x) :=
          mul_nonneg (mul_nonneg hx.1 (by linarith)) (by linarith [hx.2])
        linarith [hx.2]
  have hmono_left : StrictMonoOn f (Set.Icc 0 (9 / 10)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (9 / 10)) (continuous_balG _).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_balG_17_10 x).deriv]
    exact mul_pos (mul_pos (by norm_num) (by linarith [hx.2])) (by linarith [hx.2])
  have hanti_mid : StrictAntiOn f (Set.Icc (9 / 10) (27 / 10)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc (9 / 10) (27 / 10)) (continuous_balG _).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_balG_17_10 x).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith [hx.2])) (by linarith [hx.1])
  let g : ℝ → ℝ := fun x => f (f (f x)) - x
  have hg_cont : ContinuousOn g (Set.Icc (1 / 5) (1 / 4)) := by
    have hf : Continuous f := continuous_balG (17 / 10)
    exact ((hf.comp (hf.comp hf)).sub continuous_id).continuousOn
  have hgl : g (1 / 5) < 0 := by dsimp only [g, f, balG]; norm_num
  have hgr : 0 < g (1 / 4) := by dsimp only [g, f, balG]; norm_num
  obtain ⟨x₀, hx₀, hgx₀⟩ := intermediate_value_Icc (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)
    hg_cont ⟨hgl.le, hgr.le⟩
  have hne_l : x₀ ≠ 1 / 5 := fun h => by rw [h] at hgx₀; linarith
  have hne_r : x₀ ≠ 1 / 4 := fun h => by rw [h] at hgx₀; linarith
  have hx₀_oo : x₀ ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4) :=
    ⟨lt_of_le_of_ne hx₀.1 hne_l.symm, lt_of_le_of_ne hx₀.2 hne_r⟩
  have hf1_lo : (5 / 4 : ℝ) ≤ f x₀ := by
    have h := hmono_left.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩ hx₀.1
    have hv : f (1 / 5) = 5 / 4 := by dsimp only [f, balG]; norm_num
    linarith
  have hf1_hi : f x₀ ≤ 2401 / 1600 := by
    have h := hmono_left.monotoneOn ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩ ⟨by norm_num, by norm_num⟩ hx₀.2
    have hv : f (1 / 4) = 2401 / 1600 := by dsimp only [f, balG]; norm_num
    linarith
  have hf2_lo : f (2401 / 1600) ≤ f (f x₀) :=
    hanti_mid.antitoneOn ⟨by linarith [hf1_lo], by linarith [hf1_hi]⟩ ⟨by norm_num, by norm_num⟩ hf1_hi
  have hf2_gt : 2 < f (f x₀) := by
    have hv : (2 : ℝ) < f (2401 / 1600) := by dsimp only [f, balG]; norm_num
    linarith
  have hx_lt_f1 : x₀ < f x₀ := by linarith [hx₀.2, hf1_lo]
  have hf1_lt_f2 : f x₀ < f (f x₀) := by linarith [hf1_hi, hf2_gt]
  have hf3_eq : f (f (f x₀)) = x₀ := sub_eq_zero.mp hgx₀
  refine ⟨hinv, x₀, hx₀_oo, hf3_eq, hx_lt_f1, hf1_lt_f2, ?_, hx_lt_f1.ne', ?_⟩
  · simpa [Function.iterate_succ_apply', f] using hf3_eq
  · intro h; simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at h
    linarith [hx_lt_f1, hf1_lt_f2]

/-- Lifted sub-escape Period-3 orbit for `bilinearVecIter` (`∀ d ≥ 1, η > 0, η z = 17/10`). -/
theorem bilinear_balanced_subtwo_period3 {d : ℕ} (hd : 0 < d) {η z : ℝ}
    (hη : 0 < η) (hμ : η * z = 17 / 10) :
    ∃ a₀ : Fin d → ℝ,
      let traj := bilinearVecIter η z a₀ a₀
      bilinA η (traj 0).1 (traj 0).2 < bilinA η (traj 1).1 (traj 1).2 ∧
      bilinA η (traj 1).1 (traj 1).2 < bilinA η (traj 2).1 (traj 2).2 ∧
      bilinA η (traj 3).1 (traj 3).2 = bilinA η (traj 0).1 (traj 0).2 := by
  obtain ⟨_, x₀, hx₀, hf3_eq, h01, h12, _, _, _⟩ := balG_subtwo_period3
  obtain ⟨a₀, ha₀⟩ := exists_balanced_vec_of_nonneg hd hη (x₀ := x₀) (by linarith [hx₀.1])
  have hA_at : ∀ t, bilinA η (bilinearVecIter η z a₀ a₀ t).1 (bilinearVecIter η z a₀ a₀ t).2 =
      (balG (17 / 10))^[t] x₀ := fun t => by
    rw [(balanced_loss_and_sharp hη a₀ t).1, hμ, ha₀]
  refine ⟨a₀, ?_, ?_, ?_⟩
  · change bilinA η (bilinearVecIter η z a₀ a₀ 0).1 (bilinearVecIter η z a₀ a₀ 0).2 <
        bilinA η (bilinearVecIter η z a₀ a₀ 1).1 (bilinearVecIter η z a₀ a₀ 1).2
    rw [hA_at 0, hA_at 1]; exact h01
  · change bilinA η (bilinearVecIter η z a₀ a₀ 1).1 (bilinearVecIter η z a₀ a₀ 1).2 <
        bilinA η (bilinearVecIter η z a₀ a₀ 2).1 (bilinearVecIter η z a₀ a₀ 2).2
    rw [hA_at 1, hA_at 2]; exact h12
  · change bilinA η (bilinearVecIter η z a₀ a₀ 3).1 (bilinearVecIter η z a₀ a₀ 3).2 =
        bilinA η (bilinearVecIter η z a₀ a₀ 0).1 (bilinearVecIter η z a₀ a₀ 0).2
    rw [hA_at 3, hA_at 0]; exact hf3_eq

/-! ### 4. Universal 2D Unbalanced Two-Sided Triple-Exponential Blowup Basins -/

/-- Exact rational inequality powering both 2D unbalanced blowup wedges:
`r (r - 1)² - (r + 1)² (r - 8) - 4 (r - 1)² = 24 r + 4 > 0` for all `r ≥ 1`. -/
lemma blowup_ratio_step {r q : ℝ} (hr : 1 < r) (_hq_nn : 0 ≤ q) (hq_le : q ≤ 1 - 8 / r) :
    ((r + 1) / (r - 1)) ^ 2 * q ≤ 1 - 4 / r := by
  have hr_pos : 0 < r := by linarith
  have hrm_pos : 0 < r - 1 := by linarith
  have hsq_pos : 0 < r * (r - 1) ^ 2 := mul_pos hr_pos (sq_pos_of_pos hrm_pos)
  have h1 : ((r + 1) / (r - 1)) ^ 2 * q ≤ ((r + 1) / (r - 1)) ^ 2 * (1 - 8 / r) :=
    mul_le_mul_of_nonneg_left hq_le (sq_nonneg _)
  have h2 : ((r + 1) / (r - 1)) ^ 2 * (1 - 8 / r) ≤ 1 - 4 / r := by
    have hdiff : (1 - 4 / r) - ((r + 1) / (r - 1)) ^ 2 * (1 - 8 / r) =
        (24 * r + 4) / (r * (r - 1) ^ 2) := by
      field_simp [hr_pos.ne', hrm_pos.ne']; ring
    have hpos : 0 ≤ (24 * r + 4) / (r * (r - 1) ^ 2) :=
      div_nonneg (by linarith) hsq_pos.le
    linarith
  exact h1.trans h2

/-- **2D Unbalanced Excess-`B` Super-Exponential Blowup (`abStep` core)**:
For ALL `μ > 0`, `A₀ ≥ 0`, `B₀ > 0` with `r₀ := B₀ - A₀ + μ ≥ max 4 (2 μ)` and
`r₀ * (B₀ - A₀) ≥ 8 * B₀`, we have `r_{t+1} ≥ r_t ^ 2`, `r_t ≥ 4 ^ (2 ^ t)`, and
`B_{t+1} = (r_t - 1) ^ 2 * B_t`. -/
theorem abStep_excessB_blowup {μ A₀ B₀ : ℝ} (hμ : 0 < μ) (hA₀ : 0 ≤ A₀) (hB₀ : 0 < B₀)
    (hr4 : 4 ≤ B₀ - A₀ + μ) (hrμ : 2 * μ ≤ B₀ - A₀ + μ)
    (hrat : 8 * B₀ ≤ (B₀ - A₀ + μ) * (B₀ - A₀)) :
    let seq := fun t => (abStep μ)^[t] (A₀, B₀)
    let r := fun t => (seq t).2 - (seq t).1 + μ
    (∀ t, 0 ≤ (seq t).1 ∧ 0 < (seq t).2 ∧ 4 ≤ r t ∧ 2 * μ ≤ r t ∧
      8 * (seq t).2 ≤ r t * ((seq t).2 - (seq t).1)) ∧
    (∀ t, (r t) ^ 2 ≤ r (t + 1)) ∧
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t) ∧
    (∀ t, (r t - 1) ^ 2 * (seq t).2 = (seq (t + 1)).2) := by
  intro seq r
  have hstep : ∀ A B : ℝ, 0 ≤ A → 0 < B → 4 ≤ B - A + μ → 2 * μ ≤ B - A + μ →
      8 * B ≤ (B - A + μ) * (B - A) →
      let q := abStep μ (A, B)
      let rv := B - A + μ
      let rv' := q.2 - q.1 + μ
      0 ≤ q.1 ∧ 0 < q.2 ∧ rv ^ 2 ≤ rv' ∧ 4 ≤ rv' ∧ 2 * μ ≤ rv' ∧
      8 * q.2 ≤ rv' * (q.2 - q.1) ∧ (rv - 1) ^ 2 * B = q.2 := by
    intro A B hA hB hr4' hrμ' hrat'
    intro q rv rv'
    have hR : A - B - μ = -rv := by dsimp only [rv]; ring
    have hq1 : q.1 = (rv + 1) ^ 2 * A := by unfold q abStep; dsimp only; rw [hR]; ring
    have hq2 : q.2 = (rv - 1) ^ 2 * B := by unfold q abStep; dsimp only; rw [hR]; ring
    have hq1_nn : 0 ≤ q.1 := by rw [hq1]; exact mul_nonneg (sq_nonneg _) hA
    have hq2_pos : 0 < q.2 := by rw [hq2]; exact mul_pos (sq_pos_of_pos (by linarith)) hB
    have hrv_pos : 0 < rv := by linarith
    have hratio_le : A / B ≤ 1 - 8 / rv := by
      have : 8 / rv ≤ (B - A) / B := by
        rw [div_le_div_iff₀ hrv_pos hB]; linarith
      have : (B - A) / B = 1 - A / B := by field_simp [hB.ne']
      linarith
    have hratio' : q.1 / q.2 ≤ 1 - 4 / rv := by
      have heq : q.1 / q.2 = ((rv + 1) / (rv - 1)) ^ 2 * (A / B) := by
        rw [hq1, hq2]; field_simp [hB.ne', (by linarith : rv - 1 ≠ 0)]
      rw [heq]
      exact blowup_ratio_step (by linarith) (div_nonneg hA hB.le) hratio_le
    have hgap : (4 / rv) * q.2 ≤ q.2 - q.1 := by
      have h : 4 / rv ≤ 1 - q.1 / q.2 := by linarith
      have h1 : 1 - q.1 / q.2 = (q.2 - q.1) / q.2 := by field_simp [hq2_pos.ne']
      rw [h1, le_div_iff₀ hq2_pos] at h; exact h
    have hB_ge : rv / 2 ≤ B := by dsimp only [rv] at hrμ' ⊢; linarith
    have hsq_ge : rv ^ 2 ≤ rv' := by
      have h1 : 2 * (rv - 1) ^ 2 ≤ (4 / rv) * q.2 := by
        rw [hq2]
        have : (4 / rv) * ((rv - 1) ^ 2 * B) = 4 * (rv - 1) ^ 2 * (B / rv) := by ring
        rw [this]
        have hBr : (1 / 2 : ℝ) ≤ B / rv := by
          rw [le_div_iff₀ hrv_pos]; linarith
        nlinarith only [sq_nonneg (rv - 1), hBr]
      have h2 : rv ^ 2 ≤ 2 * (rv - 1) ^ 2 := by nlinarith only [hr4']
      dsimp only [rv']; linarith
    have h2r : 2 * rv ≤ rv' := by
      have : 2 * rv ≤ rv ^ 2 := by nlinarith only [hr4']
      linarith
    have hr4_next : 4 ≤ rv' := by linarith
    have hrμ_next : 2 * μ ≤ rv' := by linarith
    have hrat_next : 8 * q.2 ≤ rv' * (q.2 - q.1) := by
      have h1 : 4 * q.2 ≤ rv * (q.2 - q.1) := by
        have := mul_le_mul_of_nonneg_left hgap hrv_pos.le
        field_simp [hrv_pos.ne'] at this; linarith
      have hq2_gt_q1 : 0 ≤ q.2 - q.1 := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / rv) hq2_pos.le; linarith
      calc 8 * q.2 = 2 * (4 * q.2) := by ring
        _ ≤ 2 * (rv * (q.2 - q.1)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 * rv) * (q.2 - q.1) := by ring
        _ ≤ rv' * (q.2 - q.1) := mul_le_mul_of_nonneg_right h2r hq2_gt_q1
    exact ⟨hq1_nn, hq2_pos, hsq_ge, hr4_next, hrμ_next, hrat_next, hq2.symm⟩
  have hinv : ∀ t, 0 ≤ (seq t).1 ∧ 0 < (seq t).2 ∧ 4 ≤ r t ∧ 2 * μ ≤ r t ∧
      8 * (seq t).2 ≤ r t * ((seq t).2 - (seq t).1) := by
    intro t
    induction t with
    | zero => exact ⟨hA₀, hB₀, hr4, hrμ, hrat⟩
    | succ m ih =>
        have hst : seq (m + 1) = abStep μ (seq m) := Function.iterate_succ_apply' _ _ _
        have h := hstep (seq m).1 (seq m).2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
        dsimp only [r] at h ⊢
        rw [hst]; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hsq : ∀ t, (r t) ^ 2 ≤ r (t + 1) := fun t => by
    have hst : seq (t + 1) = abStep μ (seq t) := Function.iterate_succ_apply' _ _ _
    have h := hstep (seq t).1 (seq t).2 (hinv t).1 (hinv t).2.1 (hinv t).2.2.1
      (hinv t).2.2.2.1 (hinv t).2.2.2.2
    dsimp only [r]; rw [hst]; exact h.2.2.1
  have hpow : ∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t := by
    intro t
    induction t with
    | zero => simpa using (hinv 0).2.2.1
    | succ m ih =>
        calc (4 : ℝ) ^ (2 ^ (m + 1)) = ((4 : ℝ) ^ (2 ^ m)) ^ 2 := by
              rw [pow_succ, pow_mul]
          _ ≤ (r m) ^ 2 := by nlinarith only [ih, show (0 : ℝ) ≤ (4 : ℝ) ^ (2 ^ m) by positivity]
          _ ≤ r (m + 1) := hsq m
  have hBstep : ∀ t, (r t - 1) ^ 2 * (seq t).2 = (seq (t + 1)).2 := fun t => by
    have hst : seq (t + 1) = abStep μ (seq t) := Function.iterate_succ_apply' _ _ _
    have h := hstep (seq t).1 (seq t).2 (hinv t).1 (hinv t).2.1 (hinv t).2.2.1
      (hinv t).2.2.2.1 (hinv t).2.2.2.2
    dsimp only [r]; rw [hst]; exact h.2.2.2.2.2.2
  exact ⟨hinv, hsq, hpow, hBstep⟩

/-- Cubic 1-step growth whenever excess `B` dominates (`2 A + 2 ≤ B`, `μ > 0`):
`B' ≥ (1 / 4) * B ^ 3`. -/
lemma abStep_excessB_cubic_of_half {μ A B : ℝ} (hμ : 0 < μ) (hB : 0 < B) (hdom : 2 * A + 2 ≤ B) :
    (1 / 4 : ℝ) * B ^ 3 ≤ (abStep μ (A, B)).2 := by
  unfold abStep; dsimp only
  have hfac : B / 2 ≤ -(1 + (A - B - μ)) := by linarith
  have hsq : (B / 2) ^ 2 ≤ (1 + (A - B - μ)) ^ 2 := by nlinarith only [hfac, hB]
  have := mul_le_mul_of_nonneg_right hsq hB.le
  linarith

/-- **2D Unbalanced Excess-`A` Super-Exponential Blowup (`abStep` core)**:
Symmetric to `abStep_excessB_blowup` for ALL `μ > 0`, `B₀ ≥ 0`, `A₀ > 0` with
`R₀ := A₀ - B₀ - μ ≥ max 4 (2 μ)` and `R₀ * (A₀ - B₀) ≥ 8 * A₀`. -/
theorem abStep_excessA_blowup {μ A₀ B₀ : ℝ} (hμ : 0 < μ) (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀)
    (hR4 : 4 ≤ A₀ - B₀ - μ) (hRμ : 2 * μ ≤ A₀ - B₀ - μ)
    (hrat : 8 * A₀ ≤ (A₀ - B₀ - μ) * (A₀ - B₀)) :
    let seq := fun t => (abStep μ)^[t] (A₀, B₀)
    let R := fun t => (seq t).1 - (seq t).2 - μ
    (∀ t, 0 < (seq t).1 ∧ 0 ≤ (seq t).2 ∧ 4 ≤ R t ∧ 2 * μ ≤ R t ∧
      8 * (seq t).1 ≤ R t * ((seq t).1 - (seq t).2)) ∧
    (∀ t, (R t) ^ 2 ≤ R (t + 1)) ∧
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t) ∧
    (∀ t, (R t - 1) ^ 2 * (seq t).1 = (seq (t + 1)).1) := by
  intro seq R
  have hstep : ∀ A B : ℝ, 0 < A → 0 ≤ B → 4 ≤ A - B - μ → 2 * μ ≤ A - B - μ →
      8 * A ≤ (A - B - μ) * (A - B) →
      let q := abStep μ (A, B)
      let Rv := A - B - μ
      let Rv' := q.1 - q.2 - μ
      0 < q.1 ∧ 0 ≤ q.2 ∧ Rv ^ 2 ≤ Rv' ∧ 4 ≤ Rv' ∧ 2 * μ ≤ Rv' ∧
      8 * q.1 ≤ Rv' * (q.1 - q.2) ∧ (Rv - 1) ^ 2 * A = q.1 := by
    intro A B hA hB hR4' hRμ' hrat'
    intro q Rv Rv'
    have hq1 : q.1 = (Rv - 1) ^ 2 * A := by unfold q abStep; dsimp only [Rv]; ring
    have hq2 : q.2 = (Rv + 1) ^ 2 * B := by unfold q abStep; dsimp only [Rv]; ring
    have hq1_pos : 0 < q.1 := by rw [hq1]; exact mul_pos (sq_pos_of_pos (by linarith)) hA
    have hq2_nn : 0 ≤ q.2 := by rw [hq2]; exact mul_nonneg (sq_nonneg _) hB
    have hRv_pos : 0 < Rv := by linarith
    have hratio_le : B / A ≤ 1 - 8 / Rv := by
      have : 8 / Rv ≤ (A - B) / A := by
        rw [div_le_div_iff₀ hRv_pos hA]; linarith
      have : (A - B) / A = 1 - B / A := by field_simp [hA.ne']
      linarith
    have hratio' : q.2 / q.1 ≤ 1 - 4 / Rv := by
      have heq : q.2 / q.1 = ((Rv + 1) / (Rv - 1)) ^ 2 * (B / A) := by
        rw [hq1, hq2]; field_simp [hA.ne', (by linarith : Rv - 1 ≠ 0)]
      rw [heq]
      exact blowup_ratio_step (by linarith) (div_nonneg hB hA.le) hratio_le
    have hgap : (4 / Rv) * q.1 ≤ q.1 - q.2 := by
      have h : 4 / Rv ≤ 1 - q.2 / q.1 := by linarith
      have h1 : 1 - q.2 / q.1 = (q.1 - q.2) / q.1 := by field_simp [hq1_pos.ne']
      rw [h1, le_div_iff₀ hq1_pos] at h; exact h
    have hA_ge : Rv ≤ A := by dsimp only [Rv]; linarith
    have hsq_ge : Rv ^ 2 ≤ Rv' := by
      have h1 : 4 * (Rv - 1) ^ 2 ≤ (4 / Rv) * q.1 := by
        rw [hq1]
        have : (4 / Rv) * ((Rv - 1) ^ 2 * A) = 4 * (Rv - 1) ^ 2 * (A / Rv) := by ring
        rw [this]
        have hAr : (1 : ℝ) ≤ A / Rv := by
          rw [le_div_iff₀ hRv_pos]; linarith
        nlinarith only [sq_nonneg (Rv - 1), hAr]
      have h2 : Rv ^ 2 + μ ≤ 4 * (Rv - 1) ^ 2 := by nlinarith only [hR4', hRμ']
      dsimp only [Rv']; linarith
    have h2R : 2 * Rv ≤ Rv' := by
      have : 2 * Rv ≤ Rv ^ 2 := by nlinarith only [hR4']
      linarith
    have hR4_next : 4 ≤ Rv' := by linarith
    have hRμ_next : 2 * μ ≤ Rv' := by linarith
    have hrat_next : 8 * q.1 ≤ Rv' * (q.1 - q.2) := by
      have h1 : 4 * q.1 ≤ Rv * (q.1 - q.2) := by
        have := mul_le_mul_of_nonneg_left hgap hRv_pos.le
        field_simp [hRv_pos.ne'] at this; linarith
      have hq1_gt_q2 : 0 ≤ q.1 - q.2 := by
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / Rv) hq1_pos.le; linarith
      calc 8 * q.1 = 2 * (4 * q.1) := by ring
        _ ≤ 2 * (Rv * (q.1 - q.2)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (2 * Rv) * (q.1 - q.2) := by ring
        _ ≤ Rv' * (q.1 - q.2) := mul_le_mul_of_nonneg_right h2R hq1_gt_q2
    exact ⟨hq1_pos, hq2_nn, hsq_ge, hR4_next, hRμ_next, hrat_next, hq1.symm⟩
  have hinv : ∀ t, 0 < (seq t).1 ∧ 0 ≤ (seq t).2 ∧ 4 ≤ R t ∧ 2 * μ ≤ R t ∧
      8 * (seq t).1 ≤ R t * ((seq t).1 - (seq t).2) := by
    intro t
    induction t with
    | zero => exact ⟨hA₀, hB₀, hR4, hRμ, hrat⟩
    | succ m ih =>
        have hst : seq (m + 1) = abStep μ (seq m) := Function.iterate_succ_apply' _ _ _
        have h := hstep (seq m).1 (seq m).2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
        dsimp only [R] at h ⊢
        rw [hst]; exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hsq : ∀ t, (R t) ^ 2 ≤ R (t + 1) := fun t => by
    have hst : seq (t + 1) = abStep μ (seq t) := Function.iterate_succ_apply' _ _ _
    have h := hstep (seq t).1 (seq t).2 (hinv t).1 (hinv t).2.1 (hinv t).2.2.1
      (hinv t).2.2.2.1 (hinv t).2.2.2.2
    dsimp only [R]; rw [hst]; exact h.2.2.1
  have hpow : ∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t := by
    intro t
    induction t with
    | zero => simpa using (hinv 0).2.2.1
    | succ m ih =>
        calc (4 : ℝ) ^ (2 ^ (m + 1)) = ((4 : ℝ) ^ (2 ^ m)) ^ 2 := by
              rw [pow_succ, pow_mul]
          _ ≤ (R m) ^ 2 := by nlinarith only [ih, show (0 : ℝ) ≤ (4 : ℝ) ^ (2 ^ m) by positivity]
          _ ≤ R (m + 1) := hsq m
  have hAstep : ∀ t, (R t - 1) ^ 2 * (seq t).1 = (seq (t + 1)).1 := fun t => by
    have hst : seq (t + 1) = abStep μ (seq t) := Function.iterate_succ_apply' _ _ _
    have h := hstep (seq t).1 (seq t).2 (hinv t).1 (hinv t).2.1 (hinv t).2.2.1
      (hinv t).2.2.2.1 (hinv t).2.2.2.2
    dsimp only [R]; rw [hst]; exact h.2.2.2.2.2.2
  exact ⟨hinv, hsq, hpow, hAstep⟩

/-- Helper: `4 ^ (2 ^ t) → +∞`. -/
private lemma tendsto_four_pow_two_pow_atTop : Tendsto (fun t : ℕ => (4 : ℝ) ^ (2 ^ t)) atTop atTop :=
  tendsto_atTop_mono (fun t => by
    have : t ≤ 2 ^ t := (Nat.lt_two_pow_self).le
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) this)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))

/-- **Universal 2D Unbalanced Excess-`B` Blowup (`∀ d, η > 0, z > 0`)**. -/
theorem bilinear_unbalanced_excessB_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hr4 : 4 ≤ bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z)
    (hrμ : 2 * (η * z) ≤ bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z)
    (hrat : 8 * bilinB η a₀ b₀ ≤
      (bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z) * (bilinB η a₀ b₀ - bilinA η a₀ b₀)) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => -(η * bilinearRes z (traj t).1 (traj t).2)
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t) ∧
    Tendsto r atTop atTop ∧
    Tendsto (fun t => bilinB η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop := by
  intro traj r
  have hμ : 0 < η * z := mul_pos hη hz
  have hA0_nn : 0 ≤ bilinA η a₀ b₀ := by
    have h := (bilinearVec_AB_exact_step η z a₀ b₀).1
    simp [hη.le] at h; exact h
  have hB0_pos : 0 < bilinB η a₀ b₀ := by linarith
  have hb := abStep_excessB_blowup hμ hA0_nn hB0_pos hr4 hrμ hrat
  have hAB_eq : ∀ t, (bilinA η (traj t).1 (traj t).2, bilinB η (traj t).1 (traj t).2) =
      (abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀) :=
    fun t => bilinearVecIter_AB_eq η z a₀ b₀ t
  have hr_eq : ∀ t, r t = ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 -
      ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).1 + η * z := by
    intro t
    have h1 := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.1
    have hA : bilinA η (traj t).1 (traj t).2 =
        ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).1 := congr_arg Prod.fst (hAB_eq t)
    have hB : bilinB η (traj t).1 (traj t).2 =
        ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 := congr_arg Prod.snd (hAB_eq t)
    dsimp only [r]; rw [h1, hA, hB]; ring
  have hpow : ∀ t, (4 : ℝ) ^ (2 ^ t) ≤ r t := fun t => by rw [hr_eq t]; exact hb.2.2.1 t
  have hr_lim : Tendsto r atTop atTop := tendsto_atTop_mono hpow tendsto_four_pow_two_pow_atTop
  have hB_lim : Tendsto (fun t => bilinB η (traj t).1 (traj t).2) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      have hB : bilinB η (traj t).1 (traj t).2 =
          ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 := congr_arg Prod.snd (hAB_eq t)
      have hi := hb.1 t
      rw [hB]
      have : r t / 2 ≤ ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 := by
        rw [hr_eq t]; linarith [hi.1, hi.2.2.2.1]
      exact this) (hr_lim.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hL_lim : Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop := by
    have hEq : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
        fun t => (r t) ^ 2 / (2 * η ^ 2) := funext fun t => by
      unfold bilinearVecLoss
      change (1 / 2 : ℝ) * (bilinearRes z (traj t).1 (traj t).2) ^ 2 = _
      dsimp only [r]; field_simp [hη.ne']
    rw [hEq]
    have hsq : Tendsto (fun t => (r t) ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun t => by
        have : 4 ≤ r t := by rw [hr_eq t]; exact (hb.1 t).2.2.1
        nlinarith only [this]) hr_lim
    exact hsq.atTop_div_const (by positivity)
  have hS_lim : Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      have hS := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.1
      have hA_nn : 0 ≤ bilinA η (traj t).1 (traj t).2 := by
        have := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).1
        simp [hη.le] at this; exact this
      have : 2 * bilinB η (traj t).1 (traj t).2 / η ≤ bilinearSharp (traj t).1 (traj t).2 := by
        rw [div_le_iff₀ hη]; linarith
      exact this) ((hB_lim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hη)
  exact ⟨hpow, hr_lim, hB_lim, hL_lim, hS_lim⟩

/-- **Universal 2D Unbalanced Excess-`A` Blowup (`∀ d, η > 0, z > 0`)**. -/
theorem bilinear_unbalanced_excessA_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hR4 : 4 ≤ bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z)
    (hRμ : 2 * (η * z) ≤ bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z)
    (hrat : 8 * bilinA η a₀ b₀ ≤
      (bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z) * (bilinA η a₀ b₀ - bilinB η a₀ b₀)) :
    let traj := bilinearVecIter η z a₀ b₀
    let R := fun t => η * bilinearRes z (traj t).1 (traj t).2
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t) ∧
    Tendsto R atTop atTop ∧
    Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop := by
  intro traj R
  have hμ : 0 < η * z := mul_pos hη hz
  have hB0_nn : 0 ≤ bilinB η a₀ b₀ := by
    have h := (bilinearVec_AB_exact_step η z a₀ b₀).2.1
    simp [hη.le] at h; exact h
  have hA0_pos : 0 < bilinA η a₀ b₀ := by linarith
  have hb := abStep_excessA_blowup hμ hA0_pos hB0_nn hR4 hRμ hrat
  have hAB_eq : ∀ t, (bilinA η (traj t).1 (traj t).2, bilinB η (traj t).1 (traj t).2) =
      (abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀) :=
    fun t => bilinearVecIter_AB_eq η z a₀ b₀ t
  have hR_eq : ∀ t, R t = ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).1 -
      ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 - η * z := by
    intro t
    have h1 := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.1
    have hA : bilinA η (traj t).1 (traj t).2 =
        ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).1 := congr_arg Prod.fst (hAB_eq t)
    have hB : bilinB η (traj t).1 (traj t).2 =
        ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).2 := congr_arg Prod.snd (hAB_eq t)
    dsimp only [R]; rw [h1, hA, hB]
  have hpow : ∀ t, (4 : ℝ) ^ (2 ^ t) ≤ R t := fun t => by rw [hR_eq t]; exact hb.2.2.1 t
  have hR_lim : Tendsto R atTop atTop := tendsto_atTop_mono hpow tendsto_four_pow_two_pow_atTop
  have hA_lim : Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      have hA : bilinA η (traj t).1 (traj t).2 =
          ((abStep (η * z))^[t] (bilinA η a₀ b₀, bilinB η a₀ b₀)).1 := congr_arg Prod.fst (hAB_eq t)
      have hi := hb.1 t
      rw [hA, hR_eq t]; linarith [hi.2.1, hμ]) hR_lim
  have hL_lim : Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop := by
    have hEq : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
        fun t => (R t) ^ 2 / (2 * η ^ 2) := funext fun t => by
      unfold bilinearVecLoss
      change (1 / 2 : ℝ) * (bilinearRes z (traj t).1 (traj t).2) ^ 2 = _
      dsimp only [R]; field_simp [hη.ne']
    rw [hEq]
    have hsq : Tendsto (fun t => (R t) ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun t => by
        have : 4 ≤ R t := by rw [hR_eq t]; exact (hb.1 t).2.2.1
        nlinarith only [this]) hR_lim
    exact hsq.atTop_div_const (by positivity)
  have hS_lim : Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop :=
    tendsto_atTop_mono (fun t => by
      have hS := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.1
      have hB_nn : 0 ≤ bilinB η (traj t).1 (traj t).2 := by
        have := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.1
        simp [hη.le] at this; exact this
      have : 2 * bilinA η (traj t).1 (traj t).2 / η ≤ bilinearSharp (traj t).1 (traj t).2 := by
        rw [div_le_iff₀ hη]; linarith
      exact this) ((hA_lim.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const hη)
  exact ⟨hpow, hR_lim, hA_lim, hL_lim, hS_lim⟩

/-- **Symmetric 2D Unbalanced Blowup Wedge (`∀ d, η > 0, z > 0`)**:
ANY initialization with `|R₀| ≥ max 4 (2 η z)` and **`R₀² ≥ 16 * max A₀ B₀`** blows up
super-exponentially in `|R_t|`, `L_t`, and `S_t` (even when `A₀ / B₀` is arbitrarily close to `1`!). -/
theorem bilinear_unbalanced_wedge_blowup {d : ℕ} {η z : ℝ} (hη : 0 < η) (hz : 0 < z)
    (a₀ b₀ : Fin d → ℝ)
    (hR4 : 4 ≤ |η * bilinearRes z a₀ b₀|)
    (hRμ : 2 * (η * z) ≤ |η * bilinearRes z a₀ b₀|)
    (hwedge : 16 * max (bilinA η a₀ b₀) (bilinB η a₀ b₀) ≤ (η * bilinearRes z a₀ b₀) ^ 2) :
    let traj := bilinearVecIter η z a₀ b₀
    (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |η * bilinearRes z (traj t).1 (traj t).2|) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop atTop := by
  intro traj
  have hReq := (bilinearVec_AB_exact_step η z a₀ b₀).2.2.1
  have hμ : 0 < η * z := mul_pos hη hz
  rw [← sq_abs] at hwedge
  by_cases hneg : η * bilinearRes z a₀ b₀ < 0
  · have habs : |η * bilinearRes z a₀ b₀| = bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z := by
      rw [abs_of_neg hneg, hReq]; ring
    rw [habs] at hR4 hRμ hwedge
    have hB_le : bilinB η a₀ b₀ ≤ max (bilinA η a₀ b₀) (bilinB η a₀ b₀) := le_max_right _ _
    have hrat : 8 * bilinB η a₀ b₀ ≤
        (bilinB η a₀ b₀ - bilinA η a₀ b₀ + η * z) * (bilinB η a₀ b₀ - bilinA η a₀ b₀) := by nlinarith
    have hb := bilinear_unbalanced_excessB_blowup hη hz a₀ b₀ hR4 hRμ hrat
    refine ⟨fun t => (hb.1 t).trans (neg_le_abs _), hb.2.2.2.1, hb.2.2.2.2⟩
  · push_neg at hneg
    have habs : |η * bilinearRes z a₀ b₀| = bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z := by
      rw [abs_of_nonneg hneg, hReq]
    rw [habs] at hR4 hRμ hwedge
    have hA_le : bilinA η a₀ b₀ ≤ max (bilinA η a₀ b₀) (bilinB η a₀ b₀) := le_max_left _ _
    have hrat : 8 * bilinA η a₀ b₀ ≤
        (bilinA η a₀ b₀ - bilinB η a₀ b₀ - η * z) * (bilinA η a₀ b₀ - bilinB η a₀ b₀) := by nlinarith
    have ha := bilinear_unbalanced_excessA_blowup hη hz a₀ b₀ hR4 hRμ hrat
    refine ⟨fun t => (ha.1 t).trans (le_abs_self _), ha.2.2.2.1, ha.2.2.2.2⟩

/-! ### 5. Concrete `d = 2` Witnesses -/

/-- Comprehensive `d = 2` witness validating all 5 regimes of `O58`:
1. `μ = 2` full 3-branch horseshoe with exact minimal periods `3` and `4` in `bilinearVecIter`;
2. `μ = 17/10 < 2` sub-escape Period-3 orbit inside invariant `[0, 2916/1000] ⊂ [0, 37/10]`;
3. `μ = 5/2 > 2` peak blowup (`A₀ = 7/6`, 1-step escape past `9/2`);
4. 2D unbalanced excess-`B` wedge blowup (`μ = 1/2, B₀ = 1000, A₀ = 900.5, A₀/B₀ = 0.9005`);
5. 2D unbalanced excess-`A` wedge blowup (`μ = 1/2, A₀ = 1000, B₀ = 1799/2, B₀/A₀ = 0.8995`). -/
theorem o58_bilinear_horseshoe_and_blowup_witness :
    -- (1) μ = 2 balanced exact minimal periods 3 and 4
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 3).1 (bilinearVecIter 1 2 a₀ a₀ 3).2 = bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 1).1 (bilinearVecIter 1 2 a₀ a₀ 1).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 2).1 (bilinearVecIter 1 2 a₀ a₀ 2).2 ≠ bilinA 1 a₀ a₀) ∧
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 4).1 (bilinearVecIter 1 2 a₀ a₀ 4).2 = bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 1).1 (bilinearVecIter 1 2 a₀ a₀ 1).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 2).1 (bilinearVecIter 1 2 a₀ a₀ 2).2 ≠ bilinA 1 a₀ a₀ ∧
      bilinA 1 (bilinearVecIter 1 2 a₀ a₀ 3).1 (bilinearVecIter 1 2 a₀ a₀ 3).2 ≠ bilinA 1 a₀ a₀) ∧
    -- (2) μ = 17/10 < 2 sub-escape Period-3 orbit
    (∃ a₀ : Fin 2 → ℝ,
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).2 <
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).2 ∧
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 1).2 <
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 2).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 2).2 ∧
      bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 3).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 3).2 =
        bilinA 1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).1 (bilinearVecIter 1 (17 / 10) a₀ a₀ 0).2) ∧
    -- (3) μ = 5/2 > 2 peak blowup (1-step escape past 9/2)
    (∃ a₀ : Fin 2 → ℝ,
      (9 / 2 : ℝ) < bilinA 1 (bilinearVecIter 1 (5 / 2) a₀ a₀ 1).1 (bilinearVecIter 1 (5 / 2) a₀ a₀ 1).2 ∧
      Tendsto (fun t => bilinearVecLoss (5 / 2) (bilinearVecIter 1 (5 / 2) a₀ a₀ t).1
        (bilinearVecIter 1 (5 / 2) a₀ a₀ t).2) atTop atTop) ∧
    -- (4) Excess-B near-equal 2D non-collinear blowup (μ = 1/2, A₀ = 1801/2, B₀ = 1000, r₀ = 100)
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt (1801 / 2), Real.sqrt 1000]
     let b₀ : Fin 2 → ℝ := ![Real.sqrt (1801 / 2), -Real.sqrt 1000]
     (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |bilinearRes (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2|) ∧
     Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2) atTop atTop) ∧
    -- (5) Excess-A near-equal 2D non-collinear blowup (μ = 1/2, A₀ = 1000, B₀ = 1799/2, R₀ = 100)
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt 1000, Real.sqrt (1799 / 2)]
     let b₀ : Fin 2 → ℝ := ![Real.sqrt 1000, -Real.sqrt (1799 / 2)]
     (∀ t, (4 : ℝ) ^ (2 ^ t) ≤ |bilinearRes (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2|) ∧
     Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ b₀ t).1
       (bilinearVecIter 1 (1 / 2) a₀ b₀ t).2) atTop atTop) := by
  have hhorse := (bilinear_balanced_mu_two_horseshoe (d := 2) (by norm_num) (η := 1) (z := 2)
    (by norm_num) (by norm_num)).2
  have hpair_AB : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      bilinA 1 ![Real.sqrt x, Real.sqrt y] ![Real.sqrt x, -Real.sqrt y] = x ∧
      bilinB 1 ![Real.sqrt x, Real.sqrt y] ![Real.sqrt x, -Real.sqrt y] = y := by
    intro x y hx hy
    constructor
    · unfold bilinA bilinearAlpha
      simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, add_neg_cancel, mul_zero, add_zero]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
      nlinarith
    · unfold bilinB bilinearBeta
      simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_self, mul_zero, zero_add, sub_neg_eq_add]
      have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
      nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a₀, h3, hne⟩ := hhorse 3 (by norm_num)
    exact ⟨a₀, h3, hne 1 (by norm_num) (by norm_num), hne 2 (by norm_num) (by norm_num)⟩
  · obtain ⟨a₀, h4, hne⟩ := hhorse 4 (by norm_num)
    exact ⟨a₀, h4, hne 1 (by norm_num) (by norm_num), hne 2 (by norm_num) (by norm_num),
      hne 3 (by norm_num) (by norm_num)⟩
  · exact bilinear_balanced_subtwo_period3 (d := 2) (by norm_num) (η := 1) (z := 17 / 10)
      (by norm_num) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := exists_balanced_vec_of_nonneg (d := 2) (by norm_num) (η := 1) (x₀ := 7 / 6)
      (by norm_num) (by norm_num)
    have h := bilinear_balanced_super_two_peak_blowup (η := 1) (z := 5 / 2)
      (by norm_num) (by norm_num) a₀ (by linarith)
    exact ⟨a₀, by linarith [h.1], h.2.2.1⟩
  · have hAB := hpair_AB (1801 / 2) 1000 (by norm_num) (by norm_num)
    have hb := bilinear_unbalanced_excessB_blowup (η := 1) (z := 1 / 2) (by norm_num) (by norm_num)
      ![Real.sqrt (1801 / 2), Real.sqrt 1000] ![Real.sqrt (1801 / 2), -Real.sqrt 1000]
      (by rw [hAB.1, hAB.2]; norm_num)
      (by rw [hAB.1, hAB.2]; norm_num)
      (by rw [hAB.1, hAB.2]; norm_num)
    refine ⟨fun t => ?_, hb.2.2.2.1⟩
    have := hb.1 t
    simpa only [one_mul] using this.trans (neg_le_abs _)
  · have hAB := hpair_AB 1000 (1799 / 2) (by norm_num) (by norm_num)
    have ha := bilinear_unbalanced_excessA_blowup (η := 1) (z := 1 / 2) (by norm_num) (by norm_num)
      ![Real.sqrt 1000, Real.sqrt (1799 / 2)] ![Real.sqrt 1000, -Real.sqrt (1799 / 2)]
      (by rw [hAB.1, hAB.2]; norm_num)
      (by rw [hAB.1, hAB.2]; norm_num)
      (by rw [hAB.1, hAB.2]; norm_num)
    refine ⟨fun t => ?_, ha.2.2.2.1⟩
    have := ha.1 t
    simpa only [one_mul] using this.trans (le_abs_self _)

end TheoryLab.NNSubRiemannian.O58BilinearHorseshoe
