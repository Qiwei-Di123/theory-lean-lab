import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O55BilinearCriticalAndUnbalanced

/-!
# O57 (`O-2` | `O52 × O54 × O55`):
# Unbalanced Bilinear EoS Sharp Phase Diagram:
# Universal `S_∞ ≤ 2 / η` Ceiling, Critical `η z = 1` Spontaneous Balancing,
# Self-Stabilizing `p`-Boxes Above `B = (1 - μ) / 2`, Period-Doubling & Anti-Balanced Runaway

Advances `FRAMEWORK.md` **`O-2`** (*"open: large-`B₀` outside box & `η z ≥ 1` unbalanced"*),
directly extending `O52` (`bilinear_super_eos_exact_period2_cycle`), `O54` (`abStep`,
`bilinearVecIter_AB_eq`), and `O55` (`balG`, `balG_at_peak_gt_third`, `balG_antitone_on`,
`balG_two_step_sign`, `bilinearVec_AB_prod_step`):

1. **Exact Residual Step & Zero-Loss Manifold Linear Stability (`∀ d, η, z`)**:
   - `bilinearR_exact_step`: `R' = R * (1 - 2(A + B) + R(A - B))` where `R = η r = A - B - η z`.
   - `zero_loss_manifold_linear_stability_iff`: along `M_μ = {(μ + B, B) : B ≥ 0}`, the exact
     transverse multiplier `1 - 2(μ + 2B) = 1 - η S*` satisfies:
     * `|1 - η S*| < 1 ↔ B < (1 - μ) / 2 ↔ η S* < 2` (for `μ + 2B > 0`),
     * `1 - η S* = -1 ↔ B = (1 - μ) / 2 ↔ η S* = 2`,
     * `1 - η S* < -1 ↔ B > (1 - μ) / 2 ↔ η S* > 2`.

2. **Universal Edge-of-Stability Ceiling & Critical Spontaneous Balancing (`∀ d, η > 0, z > 0`)**:
   - `bilinear_eos_ceiling_necessary`: ANY trajectory with `A_t → A_∞`, `B_t → B_∞`, `r_t → 0`,
     and `∀ T, ∃ t ≥ T, r_t ≠ 0` MUST satisfy **`B_∞ ≤ (1 - η z) / 2`** and **`S_∞ ≤ 2 / η`**.
   - `bilinear_critical_forced_balancing`: at critical `η z = 1`, `B_t → 0`, `A_t → 1`,
     `‖a_t - b_t‖₂² → 0`, `C_t → 0`, and `S_t → 2 / η` (forced spontaneous balancing).
   - `bilinear_supercritical_no_zero_loss_conv`: for `η z > 1`, NO trajectory with `r_t ≠ 0` i.o.
     can converge to any zero-loss equilibrium `(A_∞, B_∞)`.

3. **Unbalanced `p`-Box Global Self-Stabilization Across ALL `0 < μ ≤ 1` (`B₀ > (1 - μ)/2`!)**:
   - `perturbed_balG_tendsto_mu`: for ALL `0 < μ ≤ 1`, if `a_lo ≤ A_t ≤ a_hi < 1 + μ` (`a_lo > 0`),
     `0 ≤ B_t → 0`, and `A_{t+1} = (1 + μ + B_t - A_t)² A_t`, then `A_t → μ` (via `liminf`/`limsup`
     + `IsCompact.tendsto_subseq` + `O55`'s `balG_at_peak_gt_third` & `balG_two_step_sign`).
   - `bilinear_unbalanced_pbox_conv`: explicit 2-piece invariant `p`-box
     `{a_lo ≤ A ≤ a_hi, 0 ≤ B, A B ≤ p}` (permitting **`B₀ > (1 - μ) / 2`** and **`η S₀ > 2`**!)
     proves full invariance, `|R_t| ≤ c < 1`, `r_t → 0`, `L_t → 0`, convergence
     `(A_t, B_t) → (μ + B_∞, B_∞)`, and `B_∞ ≤ (1 - μ) / 2, S_∞ ≤ 2 / η` whenever `r_t ≠ 0` i.o.
   - `bilinear_unbalanced_pbox_below_eos_of_finite_drop`: if `∃ T, A_T * B_T < (1 - μ²) / 4`, then
     `B_∞ < (1 - μ) / 2` and `S_∞ < 2 / η` unconditionally (zero `r_t ≠ 0` hypothesis!).

4. **Period-Doubling Transverse `B`-Multiplier (`μ > 1`) & Anti-Balanced Runaway (`a₀ = -b₀`)**:
   - `bilinear_period2_doubling_and_transverse_B`: exact `(1 + (u₁ - μ))² (1 + (u₂ - μ))² = (3 - 2μ)²`
     (super-attracting `0` at `μ = 3/2`, destabilizing for `μ > 2`), plus `μ > √5 - 1 ⇒ gd₁ gd₂ < -1`.
   - `bilinear_antibalanced_runaway`: for ALL `d, η > 0, z > 0`, `a₀ = -b₀`, and `B₀ > 2 - η z`
     (`R₀ < -2`), `a_t = -b_t` forever and `B_t → +∞`, `L_t → +∞`, `S_t → +∞`.

5. **Concrete `d = 2` Witnesses (`o57_bilinear_unbalanced_phase_witness`)**:
   - Critical `η z = 1`, `A₀ = 53/50, B₀ = 1/20, S₀ = 2.22 > 2, C₀ ≠ 0`: proves `∀ t, R_t ≠ 0` on
     the entire `p`-box, hence `B_t → 0, A_t → 1, C_t → 0, S_t → 2`.
   - Subcritical `η z = 9/10`, `A₀ = 6/5, B₀ = 7/100 > 1/20, S₀ = 2.54 > 2, C₀ ≠ 0`: 4-step drop
     `A₄ B₄ < 19/400` discharges `B_∞ < 1/20, S_∞ < 2` unconditionally.
   - Period-doubling `μ = 5/4` (`-9/8 < -1`, `B`-mult `1/4`), super-attracting `μ = 3/2` (`0`),
     transverse-unstable `μ = 5/2` (`4 > 1`), and anti-balanced runaway `μ = 1/2, B₀ = 2 > 3/2`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39
open TheoryLab.NNSubRiemannian.O43EoS
open TheoryLab.NNSubRiemannian.O52GenEoS
open TheoryLab.NNSubRiemannian.O54BilinearBasin
open TheoryLab.NNSubRiemannian.O55BilinearFull

namespace TheoryLab.NNSubRiemannian.O57BilinearPhase

/-! ### 1. Exact Residual Step & Zero-Loss Manifold Linear Stability -/

/-- Exact 1-step residual factorization `R' = R * (1 - 2(A + B) + R(A - B))` for all `d, η, z`. -/
theorem bilinearR_exact_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let R := η * bilinearRes z a b
    let p' := bilinearVecStep η z (a, b)
    η * bilinearRes z p'.1 p'.2 = R * (1 - 2 * (A + B) + R * (A - B)) := by
  intro A B R p'
  have h1 := bilinearVec_AB_exact_step η z a b
  have h2 := bilinearVec_AB_exact_step η z p'.1 p'.2
  dsimp only at h1 h2
  have hR : R = A - B - η * z := h1.2.2.1
  have hR' : η * bilinearRes z p'.1 p'.2 = bilinA η p'.1 p'.2 - bilinB η p'.1 p'.2 - η * z :=
    h2.2.2.1
  have hA' := congr_arg Prod.fst h1.2.2.2.2.2
  have hB' := congr_arg Prod.snd h1.2.2.2.2.2
  unfold abStep at hA' hB'; dsimp only at hA' hB'
  rw [hR', hA', hB', ← hR]
  have hμ : η * z = A - B - R := by linarith
  rw [hμ]; ring

/-- Scalar version of `bilinearR_exact_step` on `abStep`. -/
lemma abStep_R_eq (μ A B : ℝ) :
    let p' := abStep μ (A, B)
    let R := A - B - μ
    p'.1 - p'.2 - μ = R * (1 - 2 * (A + B) + R * (A - B)) := by
  unfold abStep; dsimp only; ring

/-- Exact transverse linear stability characterization along `M_μ = {(μ + B, B) : B ≥ 0}`. -/
theorem zero_loss_manifold_linear_stability_iff {μ B : ℝ} (hpos : 0 < μ + 2 * B) :
    let mult := 1 - 2 * (μ + 2 * B)
    (|mult| < 1 ↔ B < (1 - μ) / 2) ∧
    (mult = -1 ↔ B = (1 - μ) / 2) ∧
    (mult < -1 ↔ (1 - μ) / 2 < B) := by
  intro mult
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; dsimp only [mult]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
  · dsimp only [mult]; constructor <;> intro h <;> linarith
  · dsimp only [mult]; constructor <;> intro h <;> linarith

/-! ### 2. Universal EoS Ceiling `S_∞ ≤ 2 / η` & Critical Spontaneous Balancing -/

/-- **Universal Sharpness Ceiling (`∀ d, η > 0, z > 0`)**:
No trajectory with `r_t ≠ 0` infinitely often can converge to a zero-loss equilibrium with
`B_∞ > (1 - η z) / 2` (equivalently `S_∞ > 2 / η`). -/
theorem bilinear_eos_ceiling_necessary {d : ℕ} {η z A_inf B_inf : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) :
    A_inf = η * z + B_inf ∧
    B_inf ≤ (1 - η * z) / 2 ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (A_inf + B_inf) / η)) ∧
    2 * (A_inf + B_inf) / η ≤ 2 / η := by
  let At := fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
  let Bt := fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
  let rt := fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
  let Rt := fun t => η * rt t
  have hRt : Tendsto Rt atTop (nhds 0) := by
    simpa [Rt] using hR.const_mul η
  have hR_eq : ∀ t, Rt t = At t - Bt t - η * z := fun t =>
    (bilinearVec_AB_exact_step η z _ _).2.2.1
  have hAinf : A_inf = η * z + B_inf := by
    have hlim : Tendsto Rt atTop (nhds (A_inf - B_inf - η * z)) :=
      ((hA.sub hB).sub tendsto_const_nhds).congr fun t => (hR_eq t).symm
    linarith [tendsto_nhds_unique hRt hlim]
  have hB_le : B_inf ≤ (1 - η * z) / 2 := by
    by_contra hgt
    push_neg at hgt
    have hsum_gt : 1 < A_inf + B_inf := by linarith
    have hmult_lim : Tendsto (fun t => 1 - 2 * (At t + Bt t) + Rt t * (At t - Bt t))
        atTop (nhds (1 - 2 * (A_inf + B_inf))) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub ((hA.add hB).const_mul 2)
      have h2 := hRt.mul (hA.sub hB)
      simpa using h1.add h2
    have hmult_lt : ∀ᶠ t in atTop, 1 - 2 * (At t + Bt t) + Rt t * (At t - Bt t) < -1 := by
      exact hmult_lim.eventually (gt_mem_nhds (by linarith))
    rcases Filter.eventually_atTop.mp hmult_lt with ⟨T, hT⟩
    rcases hRne T with ⟨t₀, ht₀, hne⟩
    have hR0_pos : 0 < |Rt t₀| := abs_pos.mpr (mul_ne_zero hη.ne' hne)
    have hgrow : ∀ k : ℕ, |Rt t₀| ≤ |Rt (t₀ + k)| := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
          have hstep : Rt (t₀ + (m + 1)) =
              Rt (t₀ + m) * (1 - 2 * (At (t₀ + m) + Bt (t₀ + m)) +
                Rt (t₀ + m) * (At (t₀ + m) - Bt (t₀ + m))) := by
            have := bilinearR_exact_step η z (bilinearVecIter η z a₀ b₀ (t₀ + m)).1
              (bilinearVecIter η z a₀ b₀ (t₀ + m)).2
            simpa [Rt, rt, At, Bt, Nat.add_assoc, bilinearVecIter, Function.iterate_succ_apply']
              using this
          have hm_lt : 1 - 2 * (At (t₀ + m) + Bt (t₀ + m)) +
              Rt (t₀ + m) * (At (t₀ + m) - Bt (t₀ + m)) < -1 := hT (t₀ + m) (by omega)
          have h_abs_gt : 1 < |1 - 2 * (At (t₀ + m) + Bt (t₀ + m)) +
              Rt (t₀ + m) * (At (t₀ + m) - Bt (t₀ + m))| := by
            rw [abs_of_neg (by linarith)]; linarith
          calc |Rt t₀| ≤ |Rt (t₀ + m)| := ih
            _ = |Rt (t₀ + m)| * 1 := (mul_one _).symm
            _ ≤ |Rt (t₀ + m)| * |1 - 2 * (At (t₀ + m) + Bt (t₀ + m)) +
                Rt (t₀ + m) * (At (t₀ + m) - Bt (t₀ + m))| :=
              mul_le_mul_of_nonneg_left h_abs_gt.le (abs_nonneg _)
            _ = |Rt (t₀ + m) * (1 - 2 * (At (t₀ + m) + Bt (t₀ + m)) +
                Rt (t₀ + m) * (At (t₀ + m) - Bt (t₀ + m)))| := (abs_mul _ _).symm
            _ = |Rt (t₀ + (m + 1))| := by rw [← hstep]
    have hR_small : ∀ᶠ t in atTop, |Rt t| < |Rt t₀| := by
      have := hRt.abs
      rw [abs_zero] at this
      exact this.eventually (gt_mem_nhds hR0_pos)
    rcases Filter.eventually_atTop.mp hR_small with ⟨T₁, hT₁⟩
    have := hT₁ (t₀ + T₁) (by omega)
    linarith [hgrow T₁]
  have hS_lim : Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (A_inf + B_inf) / η)) := by
    have hEq : ∀ t, bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2 = 2 * (At t + Bt t) / η := by
      intro t
      have h := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2).2.2.2.1
      dsimp only [At, Bt] at h ⊢
      field_simp [hη.ne']; linarith
    exact ((hA.add hB).const_mul 2 |>.div_const η).congr fun t => (hEq t).symm
  have hS_le : 2 * (A_inf + B_inf) / η ≤ 2 / η := by
    apply div_le_div_of_nonneg_right _ hη.le
    linarith
  exact ⟨hAinf, hB_le, hS_lim, hS_le⟩

/-- **Critical `η z = 1` Forced Spontaneous Balancing (`∀ d, η > 0, z > 0`)**:
Any non-trivial converging trajectory at `η z = 1` MUST satisfy `B_t → 0`, `A_t → 1`,
`‖a_t - b_t‖₂² → 0`, `C_t → 0`, and `S_t → 2 / η`! -/
theorem bilinear_critical_forced_balancing {d : ℕ} {η z A_inf B_inf : ℝ}
    (hη : 0 < η) (hcrit : η * z = 1) (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) :
    B_inf = 0 ∧ A_inf = 1 ∧
    Tendsto (fun t => dotProduct ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)
      ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearImb (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 / η)) := by
  have hceil := bilinear_eos_ceiling_necessary hη a₀ b₀ hA hB hR hRne
  have hB_nn : 0 ≤ B_inf := by
    apply ge_of_tendsto hB
    refine Filter.Eventually.of_forall fun t => ?_
    have h := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2).2.1
    simp [hη.le] at h; exact h
  have hB0 : B_inf = 0 := by linarith [hceil.2.1]
  have hA1 : A_inf = 1 := by linarith [hceil.1]
  have hdiff : Tendsto (fun t => dotProduct
      ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)
      ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)) atTop (nhds 0) := by
    have hEq : ∀ t, dotProduct ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2)
        ((bilinearVecIter η z a₀ b₀ t).1 - (bilinearVecIter η z a₀ b₀ t).2) =
        (4 / η) * bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 := by
      intro t; unfold bilinB bilinearBeta; field_simp [hη.ne']; ring
    have h := (hB.const_mul (4 / η)).congr fun t => (hEq t).symm
    simpa [hB0] using h
  have hC0 : Tendsto (fun t => bilinearImb (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) := by
    have hsq : Tendsto (fun t => (bilinearImb (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2) ^ 2) atTop (nhds 0) := by
      apply squeeze_zero (fun t => sq_nonneg _) _ (by
        have := (hA.mul hB).const_mul (16 / η ^ 2)
        simpa [hB0] using this)
      intro t
      have hbd := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2).2.2.2.2.1
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
      calc (bilinearImb _ _) ^ 2 = (η ^ 2 * (bilinearImb _ _) ^ 2) / η ^ 2 := by
            field_simp [hη2.ne']
        _ ≤ (16 * bilinA η _ _ * bilinB η _ _) / η ^ 2 :=
            div_le_div_of_nonneg_right hbd hη2.le
        _ = 16 / η ^ 2 * (bilinA η _ _ * bilinB η _ _) := by ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      have := hsq.sqrt
      simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using this
  have hS : Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 / η)) := by
    simpa [hA1, hB0] using hceil.2.2.1
  exact ⟨hB0, hA1, hdiff, hC0, hS⟩

/-- **Supercritical `η z > 1` Impossibility of Zero-Loss Convergence (Unbalanced Included!)**:
No trajectory with `r_t ≠ 0` i.o. can converge to any zero-loss equilibrium `(A_∞, B_∞)`. -/
theorem bilinear_supercritical_no_zero_loss_conv {d : ℕ} {η z A_inf B_inf : ℝ}
    (hη : 0 < η) (hsuper : 1 < η * z) (a₀ b₀ : Fin d → ℝ)
    (hA : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds A_inf))
    (hB : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (hR : Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0))
    (hRne : ∀ T : ℕ, ∃ t ≥ T, bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2 ≠ 0) : False := by
  have hceil := bilinear_eos_ceiling_necessary hη a₀ b₀ hA hB hR hRne
  have hB_nn : 0 ≤ B_inf := by
    apply ge_of_tendsto hB
    refine Filter.Eventually.of_forall fun t => ?_
    have h := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2).2.1
    simp [hη.le] at h; exact h
  linarith [hceil.2.1]

/-! ### 3. Perturbed `balG` Convergence & Unbalanced Self-Stabilizing `p`-Boxes (`0 < μ ≤ 1`) -/

/-- Exact cubic AM-GM peak bound `(c - x)² x ≤ (4 / 27) c³` for `0 ≤ x ≤ c`. -/
lemma cubic_amgm_le {c x : ℝ} (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    (c - x) ^ 2 * x ≤ (4 / 27) * c ^ 3 := by
  have h : (4 / 27) * c ^ 3 - (c - x) ^ 2 * x = (c - 3 * x) ^ 2 * (4 * c - 3 * x) / 27 := by ring
  have hpos : 0 ≤ (c - 3 * x) ^ 2 * (4 * c - 3 * x) / 27 := by
    apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  linarith

/-- `balG μ` is monotone increasing on `[0, (1 + μ) / 3]`. -/
lemma balG_monotoneOn_left {μ x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (1 + μ) / 3) :
    balG μ x ≤ balG μ y := by
  have hderiv : ∀ z ∈ Set.Icc (0 : ℝ) ((1 + μ) / 3),
      0 ≤ deriv (balG μ) z := by
    intro z hz
    have hd : HasDerivAt (balG μ) ((1 + μ - z) * (1 + μ - 3 * z)) z := by
      have h1 : HasDerivAt (fun t => 1 - (t - μ)) (-1) z := by
        simpa using (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).sub_const μ)
      change HasDerivAt (fun t => (1 - (t - μ)) ^ 2 * t) ((1 + μ - z) * (1 + μ - 3 * z)) z
      exact ((h1.pow 2).mul (hasDerivAt_id z)).congr_deriv (by simp [Pi.pow_apply, id_eq]; ring)
    rw [hd.deriv]
    exact mul_nonneg (by linarith [hz.1, hz.2]) (by linarith [hz.2])
  have hmono : MonotoneOn (balG μ) (Set.Icc 0 ((1 + μ) / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_balG μ).continuousOn
    · intro z _
      have hd : HasDerivAt (balG μ) ((1 + μ - z) * (1 + μ - 3 * z)) z := by
        have h1 : HasDerivAt (fun t => 1 - (t - μ)) (-1) z := by
          simpa using (hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).sub_const μ)
        change HasDerivAt (fun t => (1 - (t - μ)) ^ 2 * t) ((1 + μ - z) * (1 + μ - 3 * z)) z
        exact ((h1.pow 2).mul (hasDerivAt_id z)).congr_deriv (by simp [Pi.pow_apply, id_eq]; ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro z hz
      exact hderiv z (interior_subset hz)
  exact hmono ⟨hx0, hxy.trans hy⟩ ⟨hx0.trans hxy, hy⟩ hxy

/-- Self-contained subsequence extraction from frequent `ε`-closeness. -/
private lemma exists_strictMono_tendsto_of_freq {f : ℕ → ℝ} {y : ℝ}
    (hf : ∀ ε > 0, ∃ᶠ t in atTop, |f t - y| < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => f (φ k)) atTop (nhds y) := by
  have hfreq := fun k : ℕ => (Filter.frequently_atTop.mp (hf (1 / (k + 1 : ℝ)) (by positivity)))
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hfreq 0 0))
    (fun k prev => Classical.choose (hfreq (k + 1) (prev + 1)))
  have hφ_gt : ∀ k, φ k < φ (k + 1) := fun k =>
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_gt
  have hφ_bd : ∀ k, |f (φ k) - y| < 1 / (k + 1 : ℝ) := by
    intro k
    cases k with
    | zero => simpa [φ] using (Classical.choose_spec (hfreq 0 0)).2
    | succ m => simpa [φ] using (Classical.choose_spec (hfreq (m + 1) (φ m + 1))).2
  refine ⟨φ, hφ_mono, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  calc |f (φ k) - y| < 1 / (k + 1 : ℝ) := hφ_bd k
    _ ≤ 1 / (N + 1 : ℝ) := by gcongr
    _ < ε := hN

/-- **Perturbed `balG` Global Convergence (`0 < μ ≤ 1`)**:
Whenever `A_t ∈ [a_lo, a_hi] ⊂ (0, 1 + μ)`, `0 ≤ B_t → 0`, and
`A_{t+1} = (1 + μ + B_t - A_t)² A_t`, we have `A_t → μ`! -/
theorem perturbed_balG_tendsto_mu {μ a_lo a_hi : ℝ} {A B : ℕ → ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (ha_lo_pos : 0 < a_lo) (ha_hi_lt : a_hi < 1 + μ)
    (hA_lo : ∀ t, a_lo ≤ A t) (hA_hi : ∀ t, A t ≤ a_hi)
    (hB_nn : ∀ t, 0 ≤ B t) (hB_lim : Tendsto B atTop (nhds 0))
    (hstep : ∀ t, A (t + 1) = (1 + μ + B t - A t) ^ 2 * A t) :
    Tendsto A atTop (nhds μ) := by
  let c := 1 + μ
  let pk := (4 / 27) * c ^ 3
  have hc_pos : 0 < c := by linarith
  have hpk_lt_c : pk < c := peak_lt_one_add hμ0 hμ1
  have hBdd_above : IsBoundedUnder (· ≤ ·) atTop A :=
    ⟨a_hi, Filter.eventually_map.mpr (Eventually.of_forall hA_hi)⟩
  have hBdd_below : IsBoundedUnder (· ≥ ·) atTop A :=
    ⟨a_lo, Filter.eventually_map.mpr (Eventually.of_forall hA_lo)⟩
  have hCobdd_above : IsCoboundedUnder (· ≤ ·) atTop A := hBdd_below.isCoboundedUnder_le
  have hCobdd_below : IsCoboundedUnder (· ≥ ·) atTop A := hBdd_above.isCoboundedUnder_ge
  let α := liminf A atTop
  let β := limsup A atTop
  have hα_ge_lo : a_lo ≤ α := le_liminf_of_le hCobdd_below (Eventually.of_forall hA_lo)
  have hβ_le_hi : β ≤ a_hi := limsup_le_of_le hCobdd_above (Eventually.of_forall hA_hi)
  have hα_le_β : α ≤ β := liminf_le_limsup hBdd_above hBdd_below
  -- Step 1: β ≤ pk via cubic AM-GM on A (t+1) ≤ (4/27)(c + B t)^3 → pk
  have hβ_le_pk : β ≤ pk := by
    have hpk_lim : Tendsto (fun t => (4 / 27) * (c + B t) ^ 3) atTop (nhds pk) := by
      have := ((tendsto_const_nhds (x := c)).add hB_lim).pow 3 |>.const_mul (4 / 27)
      simpa [pk] using this
    apply le_of_forall_pos_le_add
    intro ε hε
    have hev := hpk_lim.eventually (gt_mem_nhds (by linarith : pk < pk + ε))
    rcases Filter.eventually_atTop.mp hev with ⟨T, hT⟩
    apply limsup_le_of_le hCobdd_above
    refine Filter.eventually_atTop.mpr ⟨T + 1, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [hstep m]
    have hle := cubic_amgm_le (by linarith [hA_lo m] : 0 ≤ A m)
      (by linarith [hA_hi m, hB_nn m] : A m ≤ c + B m)
    have h1 : (c + B m - A m) ^ 2 * A m ≤ (4 / 27) * (c + B m) ^ 3 := hle
    exact le_trans (by convert h1 using 2) (hT m (by omega)).le
  -- Step 2: helper — any cluster point y of A has a preimage x ∈ [α, β] with balG μ x = y
  have h_preimage : ∀ y : ℝ, (∀ ε > 0, ∃ᶠ t in atTop, |A (t + 1) - y| < ε) →
      ∃ x ∈ Set.Icc α β, balG μ x = y := by
    intro y hfreq
    rcases exists_strictMono_tendsto_of_freq hfreq with ⟨φ, hφ_mono, hφ_lim⟩
    have hmem : ∀ k, A (φ k) ∈ Set.Icc a_lo a_hi := fun k => ⟨hA_lo _, hA_hi _⟩
    rcases isCompact_Icc.tendsto_subseq hmem with ⟨x, _, ψ, hψ_mono, hψ_lim⟩
    have hφψ_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hx_ge_α : α ≤ x := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      have h1 : ∀ᶠ t in atTop, α - ε / 2 < A t :=
        eventually_lt_of_lt_liminf (by linarith : α - ε / 2 < α) hBdd_below
      have h1' : ∀ᶠ k in atTop, α - ε / 2 < A (φ (ψ k)) :=
        hφψ_mono.tendsto_atTop.eventually h1
      have h2 := hψ_lim.eventually (gt_mem_nhds (by linarith : x < x + ε / 2))
      rcases (h1'.and h2).exists with ⟨k, hk1, hk2⟩
      dsimp only [Function.comp_apply] at hk2; linarith
    have hx_le_β : x ≤ β := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have h1 : ∀ᶠ t in atTop, A t < β + ε / 2 :=
        eventually_lt_of_limsup_lt (by linarith : β < β + ε / 2) hBdd_above
      have h1' : ∀ᶠ k in atTop, A (φ (ψ k)) < β + ε / 2 :=
        hφψ_mono.tendsto_atTop.eventually h1
      have h2 := hψ_lim.eventually (lt_mem_nhds (by linarith : x - ε / 2 < x))
      rcases (h1'.and h2).exists with ⟨k, hk1, hk2⟩
      dsimp only [Function.comp_apply] at hk2; linarith
    have hBψ : Tendsto (fun k => B (φ (ψ k))) atTop (nhds 0) :=
      hB_lim.comp hφψ_mono.tendsto_atTop
    have hA_succ_lim : Tendsto (fun k => A (φ (ψ k) + 1)) atTop (nhds (balG μ x)) := by
      have h := (((tendsto_const_nhds (x := 1 + μ)).add hBψ).sub hψ_lim).pow 2 |>.mul hψ_lim
      have heq : (1 + μ + 0 - x) ^ 2 * x = balG μ x := by unfold balG; ring
      rw [heq] at h
      exact h.congr fun k => (hstep (φ (ψ k))).symm
    have hy_eq : balG μ x = y :=
      tendsto_nhds_unique hA_succ_lim (hφ_lim.comp hψ_mono.tendsto_atTop)
    exact ⟨x, ⟨hx_ge_α, hx_le_β⟩, hy_eq⟩
  -- Helper: α and β are cluster points of t ↦ A (t + 1)
  have hfreq_α : ∀ ε > 0, ∃ᶠ t in atTop, |A (t + 1) - α| < ε := by
    intro ε hε
    have h1 := frequently_lt_of_liminf_lt hCobdd_below (by linarith : α < α + ε)
    have h2 := eventually_lt_of_lt_liminf (by linarith : α - ε < α) hBdd_below
    have h3 : ∃ᶠ t in atTop, |A t - α| < ε :=
      (h1.and_eventually h2).mono fun t ⟨ht1, ht2⟩ => abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Filter.frequently_atTop] at h3 ⊢
    intro N
    rcases h3 (N + 1) with ⟨t, ht, hlt⟩
    exact ⟨t - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
  have hfreq_β : ∀ ε > 0, ∃ᶠ t in atTop, |A (t + 1) - β| < ε := by
    intro ε hε
    have h1 := frequently_lt_of_lt_limsup hCobdd_above (by linarith : β - ε < β)
    have h2 := eventually_lt_of_limsup_lt (by linarith : β < β + ε) hBdd_above
    have h3 : ∃ᶠ t in atTop, |A t - β| < ε :=
      (h1.and_eventually h2).mono fun t ⟨ht1, ht2⟩ => abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [Filter.frequently_atTop] at h3 ⊢
    intro N
    rcases h3 (N + 1) with ⟨t, ht, hlt⟩
    exact ⟨t - 1, by omega, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
  -- Helper: for any cluster point y of A, balG μ y ∈ [α, β]
  have hbalG_cluster : ∀ (y : ℝ), (∀ ε > 0, ∃ᶠ t in atTop, |A t - y| < ε) →
      balG μ y ∈ Set.Icc α β := by
    intro y hfy
    rcases exists_strictMono_tendsto_of_freq hfy with ⟨φ, hφ_mono, hφ_lim⟩
    have hsucc : Tendsto (fun k => A (φ k + 1)) atTop (nhds (balG μ y)) := by
      have hBφ := hB_lim.comp hφ_mono.tendsto_atTop
      have h := (((tendsto_const_nhds (x := 1 + μ)).add hBφ).sub hφ_lim).pow 2 |>.mul hφ_lim
      have heq : (1 + μ + 0 - y) ^ 2 * y = balG μ y := by unfold balG; ring
      rw [heq] at h
      exact h.congr fun k => (hstep (φ k)).symm
    have hlo : α ≤ balG μ y := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      have h1 : ∀ᶠ t in atTop, α - ε / 2 < A t :=
        eventually_lt_of_lt_liminf (by linarith : α - ε / 2 < α) hBdd_below
      have h2 := hsucc.eventually (gt_mem_nhds (by linarith : balG μ y < balG μ y + ε / 2))
      have h1' : ∀ᶠ k in atTop, α - ε / 2 < A (φ k + 1) :=
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop).eventually h1
      rcases (h1'.and h2).exists with ⟨k, hk1, hk2⟩; linarith
    have hhi : balG μ y ≤ β := by
      apply le_of_forall_pos_le_add
      intro ε hε
      have h1 : ∀ᶠ t in atTop, A t < β + ε / 2 :=
        eventually_lt_of_limsup_lt (by linarith : β < β + ε / 2) hBdd_above
      have h2 := hsucc.eventually (lt_mem_nhds (by linarith : balG μ y - ε / 2 < balG μ y))
      have h1' : ∀ᶠ k in atTop, A (φ k + 1) < β + ε / 2 :=
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop).eventually h1
      rcases (h1'.and h2).exists with ⟨k, hk1, hk2⟩; linarith
    exact ⟨hlo, hhi⟩
  have hbalG_α : balG μ α ∈ Set.Icc α β :=
    hbalG_cluster α fun ε hε => by
      have h1 := frequently_lt_of_liminf_lt hCobdd_below (by linarith : α < α + ε)
      have h2 := eventually_lt_of_lt_liminf (by linarith : α - ε < α) hBdd_below
      exact (h1.and_eventually h2).mono fun t ⟨ht1, ht2⟩ => abs_lt.mpr ⟨by linarith, by linarith⟩
  have hbalG_β : balG μ β ∈ Set.Icc α β :=
    hbalG_cluster β fun ε hε => by
      have h1 := frequently_lt_of_lt_limsup hCobdd_above (by linarith : β - ε < β)
      have h2 := eventually_lt_of_limsup_lt (by linarith : β < β + ε) hBdd_above
      exact (h1.and_eventually h2).mono fun t ⟨ht1, ht2⟩ => abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases h_preimage α hfreq_α with ⟨x_lo, hx_lo, hx_lo_eq⟩
  rcases h_preimage β hfreq_β with ⟨x_hi, hx_hi, hx_hi_eq⟩
  have hα_pos : 0 < α := lt_of_lt_of_le ha_lo_pos hα_ge_lo
  have hα_eq_μ_and_β_eq_μ : α = μ ∧ β = μ := by
    by_cases hμ_half : μ ≤ 1 / 2
    · have hpk_le_third : pk ≤ c / 3 := by
        dsimp only [pk, c]; nlinarith [sq_nonneg (1 + μ), hμ0, hμ_half]
      have hα_ge_μ : μ ≤ α := by
        by_contra hlt; push_neg at hlt
        have hmono : balG μ α ≤ balG μ x_lo :=
          balG_monotoneOn_left hα_pos.le hx_lo.1 (hx_lo.2.trans (hβ_le_pk.trans hpk_le_third))
        have hgt : α < balG μ α := by
          have hf : balG μ α - α = α * (μ - α) * (2 + μ - α) := by unfold balG; ring
          have hp : 0 < α * (μ - α) * (2 + μ - α) :=
            mul_pos (mul_pos hα_pos (by linarith)) (by linarith)
          linarith
        linarith
      have hβ_le_μ : β ≤ μ := by
        by_contra hgt; push_neg at hgt
        have hmono : balG μ x_hi ≤ balG μ β :=
          balG_monotoneOn_left (lt_of_lt_of_le hα_pos hx_hi.1).le hx_hi.2
            (hβ_le_pk.trans hpk_le_third)
        have hlt : balG μ β < β := by
          have hf : β - balG μ β = β * (β - μ) * (2 + μ - β) := by unfold balG; ring
          have hp : 0 < β * (β - μ) * (2 + μ - β) :=
            mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          linarith
        linarith
      exact ⟨by linarith, by linarith⟩
    · push_neg at hμ_half
      have hthird_lt_μ : c / 3 < μ := by dsimp only [c]; linarith
      have hgpk_gt_third : c / 3 < balG μ pk := balG_at_peak_gt_third hμ_half hμ1
      -- First prove c/3 ≤ α: otherwise x_lo ∈ [α, β] ⊆ [α, pk] gives balG μ x_lo > α
      have hα_ge_third : c / 3 ≤ α := by
        by_contra hlt; push_neg at hlt
        by_cases hx_side : x_lo ≤ c / 3
        · have hmono : balG μ α ≤ balG μ x_lo :=
            balG_monotoneOn_left hα_pos.le hx_lo.1 hx_side
          have hgt : α < balG μ α := by
            have hf : balG μ α - α = α * (μ - α) * (2 + μ - α) := by unfold balG; ring
            have hp : 0 < α * (μ - α) * (2 + μ - α) :=
              mul_pos (mul_pos hα_pos (by linarith)) (by linarith)
            linarith
          linarith
        · push_neg at hx_side
          have hanti : balG μ pk ≤ balG μ x_lo :=
            balG_antitone_on hx_side.le (hx_lo.2.trans hβ_le_pk) hpk_lt_c.le
          linarith
      -- On [c/3, pk], balG μ is antitone!
      have h1 : balG μ β ≤ α := by
        calc balG μ β ≤ balG μ x_lo :=
              balG_antitone_on (hα_ge_third.trans hx_lo.1) hx_lo.2 (hβ_le_pk.trans hpk_lt_c.le)
          _ = α := hx_lo_eq
      have h2 : β ≤ balG μ α := by
        calc β = balG μ x_hi := hx_hi_eq.symm
          _ ≤ balG μ α :=
              balG_antitone_on hα_ge_third hx_hi.1 (hx_hi.2.trans (hβ_le_pk.trans hpk_lt_c.le))
      have hα_eq_gβ : balG μ β = α := le_antisymm h1 hbalG_β.1
      have hβ_eq_gα : balG μ α = β := le_antisymm hbalG_α.2 h2
      have hfix : balG μ (balG μ α) = α := by rw [hβ_eq_gα, hα_eq_gβ]
      have hα_lt_c : α < c := lt_of_le_of_lt (hα_le_β.trans hβ_le_pk) hpk_lt_c
      have hα_eq_μ : α = μ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (balG_two_step_sign hμ0 hμ1 hα_pos hα_lt_c).1 hlt; linarith
        · have := (balG_two_step_sign hμ0 hμ1 hα_pos hα_lt_c).2 hgt; linarith
      have hβ_eq_μ : β = μ := by rw [← hβ_eq_gα, hα_eq_μ]; unfold balG; ring
      exact ⟨hα_eq_μ, hβ_eq_μ⟩
  exact tendsto_of_liminf_eq_limsup hα_eq_μ_and_β_eq_μ.1 hα_eq_μ_and_β_eq_μ.2
    hBdd_above hBdd_below

/-- **Unbalanced `p`-Box Global Self-Stabilization (`∀ d, η > 0, z > 0, 0 < μ ≤ 1`)**:
Inside any 2-piece invariant `p`-box `{a_lo ≤ A ≤ a_hi, 0 ≤ B, A * B ≤ p}` (permitting initial
`B₀ > (1 - μ)/2` and `η S₀ > 2`!), every trajectory satisfies `r_t → 0`, `L_t → 0`,
`(A_t, B_t) → (μ + B_∞, B_∞)`, and `B_∞ ≤ (1 - μ)/2, S_∞ ≤ 2/η` whenever `r_t ≠ 0` i.o. -/
theorem bilinear_unbalanced_pbox_conv {d : ℕ} {η z a_lo a_hi a_sp p : ℝ}
    (hη : 0 < η) (hμ0 : 0 < η * z) (hμ1 : η * z ≤ 1)
    (ha_lo_pos : 0 < a_lo) (hsp_lo : a_lo ≤ a_sp) (hsp_hi : a_sp ≤ a_hi)
    (ha_hi_lt : a_hi < 1 + η * z) (hp_nn : 0 ≤ p)
    (hhi1 : (if a_sp ≥ (1 + η * z + p / a_lo) / 3
      then (4 / 27) * (1 + η * z + p / a_lo) ^ 3
      else (1 + η * z + p / a_lo - a_sp) ^ 2 * a_sp) ≤ a_hi)
    (hhi2 : (4 / 27) * (1 + η * z + p / a_sp) ^ 3 ≤ a_hi)
    (hg_lo : a_lo ≤ balG (η * z) a_lo)
    (hg_hi : a_lo ≤ balG (η * z) a_hi)
    (hr_lo1 : -1 < a_lo - p / a_lo - η * z)
    (hr_lo2 : -1 < a_sp - p / a_sp - η * z)
    (hr_hi : a_hi - η * z < 1)
    (a₀ b₀ : Fin d → ℝ)
    (hA0_lo : a_lo ≤ bilinA η a₀ b₀) (hA0_hi : bilinA η a₀ b₀ ≤ a_hi)
    (hB0_nn : 0 ≤ bilinB η a₀ b₀) (hP0 : bilinA η a₀ b₀ * bilinB η a₀ b₀ ≤ p) :
    let At := fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    let Bt := fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    let rt := fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    (∀ t, a_lo ≤ At t ∧ At t ≤ a_hi ∧ 0 ≤ Bt t ∧ At t * Bt t ≤ p ∧ |η * rt t| < 1) ∧
    Tendsto rt atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    ∃ B_inf : ℝ, 0 ≤ B_inf ∧ Tendsto Bt atTop (nhds B_inf) ∧
      Tendsto At atTop (nhds (η * z + B_inf)) ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (η * z + 2 * B_inf) / η)) ∧
      ((∀ T : ℕ, ∃ t ≥ T, rt t ≠ 0) →
        B_inf ≤ (1 - η * z) / 2 ∧ 2 * (η * z + 2 * B_inf) / η ≤ 2 / η) := by
  intro At Bt rt
  set μ := η * z
  have hsp_pos : 0 < a_sp := lt_of_lt_of_le ha_lo_pos hsp_lo
  -- Helper: |R| < 1 and step invariance
  have hR_bound : ∀ A B, a_lo ≤ A → A ≤ a_hi → 0 ≤ B → A * B ≤ p → |A - B - μ| ≤
      max (max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp)) (a_hi - μ) := by
    intro A B hAlo hAhi hBnn hAB
    have hhi : A - B - μ ≤ a_hi - μ := by linarith
    have hlo : -max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp) ≤ A - B - μ := by
      by_cases hA_sp : A ≤ a_sp
      · have hB : B ≤ p / a_lo :=
          (le_div_iff₀ ha_lo_pos).mpr (by linarith [mul_le_mul_of_nonneg_right hAlo hBnn])
        have : μ + p / a_lo - a_lo ≤ max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp) :=
          le_max_left _ _
        linarith
      · push_neg at hA_sp
        have hB : B ≤ p / a_sp :=
          (le_div_iff₀ hsp_pos).mpr (by linarith [mul_le_mul_of_nonneg_right hA_sp.le hBnn])
        have : μ + p / a_sp - a_sp ≤ max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp) :=
          le_max_right _ _
        linarith
    exact abs_le.mpr ⟨by linarith [le_max_left (max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp)) (a_hi - μ)],
      hhi.trans (le_max_right _ _)⟩
  let r_cap := max (max (μ + p / a_lo - a_lo) (μ + p / a_sp - a_sp)) (a_hi - μ)
  have hrcap_lt1 : r_cap < 1 := by
    dsimp only [r_cap]
    exact max_lt (max_lt (by linarith) (by linarith)) (by linarith)
  have hrcap_nn : 0 ≤ r_cap := by
    have := hR_bound (bilinA η a₀ b₀) (bilinB η a₀ b₀) hA0_lo hA0_hi hB0_nn hP0
    exact (abs_nonneg _).trans this
  -- 1-step invariance of the p-box
  have hstep_inv : ∀ A B, a_lo ≤ A → A ≤ a_hi → 0 ≤ B → A * B ≤ p →
      let q := abStep μ (A, B)
      a_lo ≤ q.1 ∧ q.1 ≤ a_hi ∧ 0 ≤ q.2 ∧ q.1 * q.2 ≤ p := by
    intro A B hAlo hAhi hBnn hAB
    have hA_pos : 0 < A := lt_of_lt_of_le ha_lo_pos hAlo
    have hR := hR_bound A B hAlo hAhi hBnn hAB
    have hR_lt1 : |A - B - μ| < 1 := lt_of_le_of_lt hR hrcap_lt1
    have hR_abs := abs_lt.mp hR_lt1
    unfold abStep; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Lower bound: (1 + μ + B - A)² A ≥ balG μ A ≥ min(balG μ a_lo, balG μ a_hi) ≥ a_lo
      have hge_bal : balG μ A ≤ (1 - (A - B - μ)) ^ 2 * A := by
        unfold balG
        have h1 : 0 ≤ 1 - (A - μ) := by linarith
        have h2 : 1 - (A - μ) ≤ 1 - (A - B - μ) := by linarith
        exact mul_le_mul_of_nonneg_right (by nlinarith) hA_pos.le
      have hbal_ge_lo : a_lo ≤ balG μ A := by
        by_cases hA_mid : A ≤ (1 + μ) / 3
        · exact hg_lo.trans (balG_monotoneOn_left ha_lo_pos.le hAlo hA_mid)
        · push_neg at hA_mid
          exact hg_hi.trans (balG_antitone_on hA_mid.le hAhi ha_hi_lt.le)
      exact hbal_ge_lo.trans hge_bal
    · -- Upper bound: 2-piece split at a_sp
      by_cases hA_sp : A ≤ a_sp
      · have hB : B ≤ p / a_lo :=
          (le_div_iff₀ ha_lo_pos).mpr (by linarith [mul_le_mul_of_nonneg_right hAlo hBnn])
        set c1 := 1 + μ + p / a_lo
        have h1 : (1 - (A - B - μ)) ^ 2 * A ≤ (c1 - A) ^ 2 * A := by
          have hnn : 0 ≤ 1 - (A - B - μ) := by linarith
          have hle : 1 - (A - B - μ) ≤ c1 - A := by dsimp only [c1]; linarith
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) hA_pos.le
        have h2 : (c1 - A) ^ 2 * A ≤ a_hi := by
          split_ifs at hhi1 with hc1
          · exact (cubic_amgm_le hA_pos.le (by dsimp only [c1]; linarith)).trans hhi1
          · push_neg at hc1
            have hmono := balG_monotoneOn_left (μ := μ + p / a_lo) hA_pos.le hA_sp
              (by linarith)
            have heq : ∀ x, balG (μ + p / a_lo) x = (c1 - x) ^ 2 * x := by
              intro x; unfold balG; dsimp only [c1]; ring
            rw [heq A, heq a_sp] at hmono
            exact hmono.trans hhi1
        exact h1.trans h2
      · push_neg at hA_sp
        have hB : B ≤ p / a_sp :=
          (le_div_iff₀ hsp_pos).mpr (by linarith [mul_le_mul_of_nonneg_right hA_sp.le hBnn])
        have h1 : (1 - (A - B - μ)) ^ 2 * A ≤ (1 + μ + p / a_sp - A) ^ 2 * A := by
          have hnn : 0 ≤ 1 - (A - B - μ) := by linarith
          have hle : 1 - (A - B - μ) ≤ 1 + μ + p / a_sp - A := by linarith
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) hA_pos.le
        have hcu : (1 + μ + p / a_sp - A) ^ 2 * A ≤ (4 / 27) * (1 + μ + p / a_sp) ^ 3 :=
          cubic_amgm_le hA_pos.le (by linarith)
        exact h1.trans (hcu.trans (by simpa [μ] using hhi2))
    · exact mul_nonneg (sq_nonneg _) hBnn
    · have hprod : (1 - (A - B - μ)) ^ 2 * A * ((1 + (A - B - μ)) ^ 2 * B) =
          (1 - (A - B - μ) ^ 2) ^ 2 * (A * B) := by ring
      rw [hprod]
      have hfac : (1 - (A - B - μ) ^ 2) ^ 2 ≤ 1 := by
        have hs : 0 ≤ (A - B - μ) ^ 2 := sq_nonneg _
        have hs1 : (A - B - μ) ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hR_lt1.le 2
          rwa [sq_abs, one_pow] at this
        nlinarith
      calc (1 - (A - B - μ) ^ 2) ^ 2 * (A * B) ≤ 1 * (A * B) :=
            mul_le_mul_of_nonneg_right hfac (mul_nonneg hA_pos.le hBnn)
        _ = A * B := one_mul _
        _ ≤ p := hAB
  -- Induction along the full trajectory
  have hinv : ∀ t, a_lo ≤ At t ∧ At t ≤ a_hi ∧ 0 ≤ Bt t ∧ At t * Bt t ≤ p := by
    intro t
    induction t with
    | zero => exact ⟨hA0_lo, hA0_hi, hB0_nn, hP0⟩
    | succ m ih =>
        have hAB_step := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ m).1
          (bilinearVecIter η z a₀ b₀ m).2).2.2.2.2.2
        have hA' : At (m + 1) = (abStep μ (At m, Bt m)).1 := congr_arg Prod.fst hAB_step
        have hB' : Bt (m + 1) = (abStep μ (At m, Bt m)).2 := congr_arg Prod.snd hAB_step
        rw [hA', hB']
        exact hstep_inv (At m) (Bt m) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  have hR_all : ∀ t, |η * rt t| ≤ r_cap := by
    intro t
    have hEq := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2).2.2.1
    rw [show η * rt t = At t - Bt t - μ from hEq]
    exact hR_bound (At t) (Bt t) (hinv t).1 (hinv t).2.1 (hinv t).2.2.1 (hinv t).2.2.2
  -- Monotone convergence of P_t = A_t * B_t → p_inf ≥ 0
  let Pt := fun t => At t * Bt t
  have hP_anti : Antitone Pt := antitone_nat_of_succ_le fun t => by
    have hprod := bilinearVec_AB_prod_step η z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2
    have hstep : Pt (t + 1) = (1 - (η * rt t) ^ 2) ^ 2 * Pt t := hprod
    rw [hstep]
    have hRlt := lt_of_le_of_lt (hR_all t) hrcap_lt1
    set xt := η * rt t
    have hfac : (1 - xt ^ 2) ^ 2 ≤ 1 := by
      have hs : 0 ≤ xt ^ 2 := sq_nonneg xt
      have hs1 : xt ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg xt) hRlt.le 2
        rwa [sq_abs, one_pow] at this
      have h0 : 0 ≤ 1 - xt ^ 2 := by linarith
      have h1 : 1 - xt ^ 2 ≤ 1 := by linarith
      simpa using pow_le_pow_left₀ h0 h1 2
    exact mul_le_of_le_one_left (mul_nonneg (lt_of_lt_of_le ha_lo_pos (hinv t).1).le (hinv t).2.2.1) hfac
  have hP_bdd : BddBelow (Set.range Pt) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact mul_nonneg (lt_of_lt_of_le ha_lo_pos (hinv t).1).le (hinv t).2.2.1⟩
  let p_inf := ⨅ t, Pt t
  have hP_lim : Tendsto Pt atTop (nhds p_inf) := tendsto_atTop_ciInf hP_anti hP_bdd
  have hp_inf_nn : 0 ≤ p_inf := ge_of_tendsto hP_lim <| Eventually.of_forall fun t =>
    mul_nonneg (lt_of_lt_of_le ha_lo_pos (hinv t).1).le (hinv t).2.2.1
  -- Case split on p_inf > 0 vs p_inf = 0
  have hconv : ∃ B_inf : ℝ, 0 ≤ B_inf ∧ Tendsto Bt atTop (nhds B_inf) ∧
      Tendsto At atTop (nhds (μ + B_inf)) ∧ Tendsto rt atTop (nhds 0) := by
    by_cases hp_pos : 0 < p_inf
    · have hpos : ∃ δ > 0, ∀ t, δ ≤ Pt t := ⟨p_inf, hp_pos, fun t => ciInf_le hP_bdd t⟩
      have hrcap_sq : r_cap ^ 2 < 2 := by
        have h := pow_lt_pow_left₀ hrcap_lt1 hrcap_nn (by norm_num : 2 ≠ 0)
        rw [one_pow] at h; linarith
      have hr0 := (bilinear_unbalanced_conv_of_pos_lim hη hrcap_nn hrcap_sq a₀ b₀ hR_all hpos).1
      -- Solve A - B → μ and A * B → p_inf ⇒ B → (-μ + √(μ² + 4 p_inf))/2
      let B_inf := (-μ + Real.sqrt (μ ^ 2 + 4 * p_inf)) / 2
      have hdisc_pos : 0 < μ ^ 2 + 4 * p_inf := by positivity
      have hB_inf_nn : 0 ≤ B_inf := by
        have hlt : μ < Real.sqrt (μ ^ 2 + 4 * p_inf) := by
          have : μ ^ 2 < μ ^ 2 + 4 * p_inf := by linarith
          calc μ = Real.sqrt (μ ^ 2) := (Real.sqrt_sq hμ0.le).symm
            _ < Real.sqrt (μ ^ 2 + 4 * p_inf) := Real.sqrt_lt_sqrt (sq_nonneg _) this
        dsimp only [B_inf]; linarith
      have hB_lim : Tendsto Bt atTop (nhds B_inf) := by
        have hsub : Tendsto (fun t => At t - Bt t) atTop (nhds μ) := by
          have hEq : ∀ t, At t - Bt t = η * rt t + μ := fun t => by
            have := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
              (bilinearVecIter η z a₀ b₀ t).2).2.2.1
            linarith
          simpa using ((hr0.const_mul η).add tendsto_const_nhds).congr fun t => (hEq t).symm
        have hsum_sq : Tendsto (fun t => (At t + Bt t) ^ 2) atTop (nhds (μ ^ 2 + 4 * p_inf)) := by
          have hEq : ∀ t, (At t + Bt t) ^ 2 = (At t - Bt t) ^ 2 + 4 * Pt t := fun t => by
            dsimp only [Pt]; ring
          exact ((hsub.pow 2).add (hP_lim.const_mul 4)).congr fun t => (hEq t).symm
        have hsum : Tendsto (fun t => At t + Bt t) atTop (nhds (Real.sqrt (μ ^ 2 + 4 * p_inf))) := by
          refine (hsum_sq.sqrt).congr fun t => ?_
          rw [Real.sqrt_sq (by linarith [(hinv t).1, (hinv t).2.2.1])]
        have hB_eq : ∀ t, Bt t = ((At t + Bt t) - (At t - Bt t)) / 2 := fun t => by ring
        simpa [B_inf, sub_eq_add_neg, add_comm] using
          ((hsum.sub hsub).div_const 2).congr fun t => (hB_eq t).symm
      have hA_lim : Tendsto At atTop (nhds (μ + B_inf)) := by
        have hsub : Tendsto (fun t => At t - Bt t) atTop (nhds μ) := by
          have hEq : ∀ t, At t - Bt t = η * rt t + μ := fun t => by
            have := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
              (bilinearVecIter η z a₀ b₀ t).2).2.2.1
            linarith
          simpa using ((hr0.const_mul η).add tendsto_const_nhds).congr fun t => (hEq t).symm
        exact (hsub.add hB_lim).congr fun t => by ring
      exact ⟨B_inf, hB_inf_nn, hB_lim, hA_lim, hr0⟩
    · have hp0 : p_inf = 0 := le_antisymm (not_lt.mp hp_pos) hp_inf_nn
      rw [hp0] at hP_lim
      have hB_lim : Tendsto Bt atTop (nhds 0) :=
        squeeze_zero (fun t => (hinv t).2.2.1)
          (fun t => by
            calc Bt t = Pt t / At t := by
                  dsimp only [Pt]; field_simp [(lt_of_lt_of_le ha_lo_pos (hinv t).1).ne']
              _ ≤ Pt t / a_lo :=
                  div_le_div_of_nonneg_left
                    (mul_nonneg (lt_of_lt_of_le ha_lo_pos (hinv t).1).le (hinv t).2.2.1)
                    ha_lo_pos (hinv t).1)
          (by simpa using hP_lim.div_const a_lo)
      have hA_step : ∀ t, At (t + 1) = (1 + μ + Bt t - At t) ^ 2 * At t := by
        intro t
        have hAB_step := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
          (bilinearVecIter η z a₀ b₀ t).2).2.2.2.2.2
        have hA' := congr_arg Prod.fst hAB_step
        unfold abStep at hA'; dsimp only at hA'
        change bilinA η (bilinearVecStep η z (bilinearVecIter η z a₀ b₀ t)).1
          (bilinearVecStep η z (bilinearVecIter η z a₀ b₀ t)).2 = _
        rw [hA']; ring
      have hA_lim : Tendsto At atTop (nhds μ) :=
        perturbed_balG_tendsto_mu hμ0 hμ1 ha_lo_pos ha_hi_lt
          (fun t => (hinv t).1) (fun t => (hinv t).2.1) (fun t => (hinv t).2.2.1) hB_lim hA_step
      have hr0 : Tendsto rt atTop (nhds 0) := by
        have hEq : ∀ t, rt t = (At t - Bt t - μ) / η := fun t => by
          have := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
            (bilinearVecIter η z a₀ b₀ t).2).2.2.1
          field_simp [hη.ne']; linarith
        simpa using (((hA_lim.sub hB_lim).sub tendsto_const_nhds).div_const η).congr
          fun t => (hEq t).symm
      exact ⟨0, le_rfl, hB_lim, by simpa using hA_lim, hr0⟩
  rcases hconv with ⟨B_inf, hB_inf_nn, hB_lim, hA_lim, hr0⟩
  have hL0 : Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) := by
    have hEq : ∀ t, bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2 = (rt t) ^ 2 / 2 := fun t => by
      dsimp only [rt]; unfold bilinearVecLoss bilinearRes; ring
    simpa using ((hr0.pow 2).div_const 2).congr fun t => (hEq t).symm
  have hS_lim : Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (2 * (μ + 2 * B_inf) / η)) := by
    have hEq : ∀ t, bilinearSharp (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2 = 2 * (At t + Bt t) / η := fun t => by
      have := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2).2.2.2.1
      field_simp [hη.ne']; linarith
    have h := (((hA_lim.add hB_lim).const_mul 2).div_const η).congr fun t => (hEq t).symm
    rwa [show 2 * (μ + B_inf + B_inf) / η = 2 * (μ + 2 * B_inf) / η by ring] at h
  refine ⟨fun t => ⟨(hinv t).1, (hinv t).2.1, (hinv t).2.2.1, (hinv t).2.2.2,
    lt_of_le_of_lt (hR_all t) hrcap_lt1⟩, hr0, hL0, B_inf, hB_inf_nn, hB_lim, hA_lim, hS_lim, ?_⟩
  intro hRne
  have hceil := bilinear_eos_ceiling_necessary hη a₀ b₀ hA_lim hB_lim hr0 hRne
  exact ⟨hceil.2.1, div_le_div_of_nonneg_right (by linarith [hceil.2.1]) hη.le⟩

/-- **Finite-Step Unconditional Drop Below EoS (`∃ T, A_T B_T < (1 - μ²) / 4`)**:
Because `A_t B_t` is monotone nonincreasing inside the `p`-box, dropping below `(1 - μ²) / 4`
at ANY finite step `T` guarantees `B_∞ < (1 - μ) / 2` and `S_∞ < 2 / η` with **zero**
non-vanishing residual assumption! -/
theorem bilinear_unbalanced_below_eos_of_finite_drop {d : ℕ} {η z B_inf : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ)
    (hR_lt : ∀ t, |η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2| ≤ 1)
    (hA_lim : Tendsto (fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds (η * z + B_inf)))
    (hB_lim : Tendsto (fun t => bilinB η (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds B_inf))
    (_hB_nn : 0 ≤ B_inf)
    (T : ℕ) (hdrop : bilinA η (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2 *
      bilinB η (bilinearVecIter η z a₀ b₀ T).1 (bilinearVecIter η z a₀ b₀ T).2 <
      (1 - (η * z) ^ 2) / 4) :
    B_inf < (1 - η * z) / 2 ∧ 2 * (η * z + 2 * B_inf) / η < 2 / η := by
  let Pt := fun t => bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 *
    bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
  have hP_anti : Antitone Pt := antitone_nat_of_succ_le fun t => by
    have hprod := bilinearVec_AB_prod_step η z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2
    have hstep : Pt (t + 1) = (1 - (η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2) ^ 2) ^ 2 * Pt t := hprod
    rw [hstep]
    set Rt := η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2
    have hfac : (1 - Rt ^ 2) ^ 2 ≤ 1 := by
      have hs := sq_nonneg Rt
      have hRt := abs_le.mp (hR_lt t)
      have hs1 : Rt ^ 2 ≤ 1 := by nlinarith [hRt.1, hRt.2]
      nlinarith
    have hPnn : 0 ≤ Pt t := by
      have h1 := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ b₀ t).1
        (bilinearVecIter η z a₀ b₀ t).2)
      have hA := h1.1; have hB := h1.2.1; simp [hη.le] at hA hB
      exact mul_nonneg hA hB
    exact mul_le_of_le_one_left hPnn hfac
  have hP_inf_le : (η * z + B_inf) * B_inf ≤ Pt T := by
    apply le_of_tendsto (hA_lim.mul hB_lim)
    exact Filter.eventually_atTop.mpr ⟨T, fun t ht => hP_anti ht⟩
  have hB_lt : B_inf < (1 - η * z) / 2 := by
    by_contra hge; push_neg at hge
    have h1 : (1 - η * z) / 2 * (η * z + (1 - η * z) / 2) ≤ B_inf * (η * z + B_inf) := by
      nlinarith
    have h2 : (1 - η * z) / 2 * (η * z + (1 - η * z) / 2) = (1 - (η * z) ^ 2) / 4 := by ring
    linarith
  exact ⟨hB_lt, div_lt_div_of_pos_right (by linarith) hη⟩

/-! ### 4. Period-Doubling Transverse `B`-Multiplier (`μ > 1`) & Anti-Balanced Runaway -/

/-- Exact period-2 transverse `B`-multiplier `(1 + (u₁ - μ))² (1 + (u₂ - μ))² = (3 - 2 μ)²`
and period-doubling instability `μ > √5 - 1 → gd u₁ * gd u₂ < -1`. -/
theorem bilinear_period2_doubling_and_transverse_B {μ : ℝ} (hμ1 : 1 < μ) :
    let Δ := Real.sqrt ((μ - 1) * (μ + 3))
    let u₁ := (μ + 1 + Δ) / 2
    let u₂ := (μ + 1 - Δ) / 2
    let gd := fun u : ℝ => (1 + μ - u) * (1 + μ - 3 * u)
    (1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 = (3 - 2 * μ) ^ 2 ∧
    ((1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 < 1 ↔ μ < 2) ∧
    (μ = 3 / 2 → (1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 = 0) ∧
    (Real.sqrt 5 - 1 < μ → gd u₁ * gd u₂ < -1) ∧
    (μ = Real.sqrt 5 - 1 → gd u₁ * gd u₂ = -1) := by
  intro Δ u₁ u₂ gd
  have hdisc_pos : 0 < (μ - 1) * (μ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_sq : Δ ^ 2 = (μ - 1) * (μ + 3) := Real.sq_sqrt hdisc_pos.le
  have hsum : u₁ + u₂ = μ + 1 := by dsimp only [u₁, u₂]; ring
  have hprod : u₁ * u₂ = 1 := by dsimp only [u₁, u₂]; nlinarith [hΔ_sq]
  have hBmult : (1 + (u₁ - μ)) ^ 2 * (1 + (u₂ - μ)) ^ 2 = (3 - 2 * μ) ^ 2 := by
    have : (1 + (u₁ - μ)) * (1 + (u₂ - μ)) = (1 - μ) ^ 2 + (1 - μ) * (u₁ + u₂) + u₁ * u₂ := by ring
    rw [← mul_pow, this, hsum, hprod]; ring
  have hgd : gd u₁ * gd u₂ = 9 - 2 * (μ + 1) ^ 2 := by
    have hs : u₁ ^ 2 + u₂ ^ 2 = (μ + 1) ^ 2 - 2 := by
      have : (u₁ + u₂) ^ 2 = u₁ ^ 2 + u₂ ^ 2 + 2 * (u₁ * u₂) := by ring
      rw [hsum, hprod] at this; linarith
    have hexp : gd u₁ * gd u₂ =
        (1 + μ) ^ 4 - 4 * (1 + μ) ^ 3 * (u₁ + u₂) + 3 * (1 + μ) ^ 2 * (u₁ ^ 2 + u₂ ^ 2) +
          16 * (1 + μ) ^ 2 * (u₁ * u₂) - 12 * (1 + μ) * (u₁ + u₂) * (u₁ * u₂) +
          9 * (u₁ * u₂) ^ 2 := by dsimp only [gd]; ring
    rw [hexp, hsum, hs, hprod]; ring
  refine ⟨hBmult, ?_, ?_, ?_, ?_⟩
  · rw [hBmult]; constructor <;> intro h <;> nlinarith
  · intro h; rw [hBmult, h]; norm_num
  · intro h; rw [hgd]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1 : Real.sqrt 5 < μ + 1 := by linarith
    nlinarith [Real.sqrt_nonneg 5, hs5]
  · intro h; rw [hgd, h]
    have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- **Anti-Balanced (`a₀ = -b₀`) Global Double-Exponential Runaway (`∀ d, η > 0, z > 0`)**:
For `B₀ = η ‖a₀‖₂² > 2 - η z` (i.e. `R₀ < -2`), `a_t = -b_t` forever and
`B_t → +∞`, `L_t → +∞`, `S_t → +∞`! -/
theorem bilinear_antibalanced_runaway {d : ℕ} {η z : ℝ} (hη : 0 < η) (_hμ_nn : 0 ≤ η * z)
    (a₀ : Fin d → ℝ) (hB0_pos : 0 < bilinB η a₀ (-a₀)) (hB0 : 2 - η * z < bilinB η a₀ (-a₀)) :
    let Bt := fun t => bilinB η (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2
    (∀ t, bilinA η (bilinearVecIter η z a₀ (-a₀) t).1 (bilinearVecIter η z a₀ (-a₀) t).2 = 0) ∧
    (∀ t, Bt (t + 1) = (1 - Bt t - η * z) ^ 2 * Bt t) ∧
    Tendsto Bt atTop atTop ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop ∧
    Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop := by
  intro Bt
  set μ := η * z
  have hA0 : bilinA η a₀ (-a₀) = 0 := by unfold bilinA bilinearAlpha; simp
  have hA_zero : ∀ t, bilinA η (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2 = 0 := by
    intro t
    induction t with
    | zero => exact hA0
    | succ m ih =>
        have hst := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ (-a₀) m).1
          (bilinearVecIter η z a₀ (-a₀) m).2).2.2.2.2.2
        have hA' := congr_arg Prod.fst hst
        unfold abStep at hA'; dsimp only at hA'
        change bilinA η (bilinearVecStep η z (bilinearVecIter η z a₀ (-a₀) m)).1
          (bilinearVecStep η z (bilinearVecIter η z a₀ (-a₀) m)).2 = 0
        rw [hA', ih, mul_zero]
  have hB_step : ∀ t, Bt (t + 1) = (1 - Bt t - μ) ^ 2 * Bt t := by
    intro t
    have hst := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2).2.2.2.2.2
    have hB' := congr_arg Prod.snd hst
    unfold abStep at hB'; dsimp only at hB'
    change bilinB η (bilinearVecStep η z (bilinearVecIter η z a₀ (-a₀) t)).1
      (bilinearVecStep η z (bilinearVecIter η z a₀ (-a₀) t)).2 = _
    rw [hB', hA_zero t]; ring
  set γ := (Bt 0 + μ - 1) ^ 2
  have hB0_gt : 1 < Bt 0 + μ - 1 := by change 2 - μ < Bt 0 at hB0; linarith
  have hγ_gt1 : 1 < γ := by dsimp only [γ]; nlinarith [hB0_gt]
  have hB_mono_geom : ∀ t : ℕ, Bt 0 ≤ Bt t ∧ γ ^ t * Bt 0 ≤ Bt t := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
        have hBm_ge : Bt 0 ≤ Bt m := ih.1
        have hfac : γ ≤ (1 - Bt m - μ) ^ 2 := by
          dsimp only [γ]
          have h1 : 1 - Bt m - μ = -(Bt m + μ - 1) := by ring
          rw [h1, neg_sq]
          exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hsucc : γ * Bt m ≤ Bt (m + 1) := by
          rw [hB_step m]
          exact mul_le_mul_of_nonneg_right hfac (hB0_pos.le.trans hBm_ge)
        have hge : Bt 0 ≤ Bt (m + 1) := by
          calc Bt 0 ≤ Bt m := hBm_ge
            _ = 1 * Bt m := (one_mul _).symm
            _ ≤ γ * Bt m := mul_le_mul_of_nonneg_right hγ_gt1.le (hB0_pos.le.trans hBm_ge)
            _ ≤ Bt (m + 1) := hsucc
        have hgeom : γ ^ (m + 1) * Bt 0 ≤ Bt (m + 1) := by
          rw [pow_succ']
          calc γ * γ ^ m * Bt 0 = γ * (γ ^ m * Bt 0) := by ring
            _ ≤ γ * Bt m := mul_le_mul_of_nonneg_left ih.2 (by linarith)
            _ ≤ Bt (m + 1) := hsucc
        exact ⟨hge, hgeom⟩
  have hB_top : Tendsto Bt atTop atTop :=
    tendsto_atTop_mono (fun t => (hB_mono_geom t).2)
      ((tendsto_pow_atTop_atTop_of_one_lt hγ_gt1).atTop_mul_const hB0_pos)
  have hL_top : Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop := by
    have hEq : ∀ t, bilinearVecLoss z (bilinearVecIter η z a₀ (-a₀) t).1
        (bilinearVecIter η z a₀ (-a₀) t).2 = (Bt t + μ) ^ 2 / (2 * η ^ 2) := by
      intro t
      have hR := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ (-a₀) t).1
        (bilinearVecIter η z a₀ (-a₀) t).2).2.2.1
      rw [hA_zero t] at hR
      unfold bilinearRes at hR; unfold bilinearVecLoss
      have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
      have hr : dotProduct (bilinearVecIter η z a₀ (-a₀) t).1
          (bilinearVecIter η z a₀ (-a₀) t).2 - z = -(Bt t + μ) / η := by
        field_simp [hη.ne']; linarith
      rw [hr]; field_simp [hη.ne']
    refine Tendsto.congr (fun t => (hEq t).symm) ?_
    have h1 : Tendsto (fun t => Bt t + μ) atTop atTop :=
      hB_top.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun t => (Bt t + μ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp h1
    exact h2.atTop_div_const (by positivity)
  have hS_top : Tendsto (fun t => bilinearSharp (bilinearVecIter η z a₀ (-a₀) t).1
      (bilinearVecIter η z a₀ (-a₀) t).2) atTop atTop := by
    have hEq : ∀ t, bilinearSharp (bilinearVecIter η z a₀ (-a₀) t).1
        (bilinearVecIter η z a₀ (-a₀) t).2 = (2 / η) * Bt t := by
      intro t
      have hS := (bilinearVec_AB_exact_step η z (bilinearVecIter η z a₀ (-a₀) t).1
        (bilinearVecIter η z a₀ (-a₀) t).2).2.2.2.1
      rw [hA_zero t] at hS
      field_simp [hη.ne']; linarith
    exact Tendsto.congr (fun t => (hEq t).symm) (hB_top.const_mul_atTop (by positivity))
  exact ⟨hA_zero, hB_step, hB_top, hL_top, hS_top⟩

/-! ### 5. Concrete `d = 2` Witnesses -/

/-- Helper embedding `(A₀, B₀) ↦ (a₀, b₀) ∈ ℝ² × ℝ²` with `η = 1`, `C₀ = 4 √(A₀ B₀ / 2) > 0`. -/
private lemma exists_d2_vec_of_AB {A₀ B₀ : ℝ} (hA₀ : 0 < A₀) (hB₀ : 0 < B₀) :
    let a₀ : Fin 2 → ℝ := ![Real.sqrt A₀ + Real.sqrt (B₀ / 2), Real.sqrt (B₀ / 2)]
    let b₀ : Fin 2 → ℝ := ![Real.sqrt A₀ - Real.sqrt (B₀ / 2), -Real.sqrt (B₀ / 2)]
    bilinA 1 a₀ b₀ = A₀ ∧ bilinB 1 a₀ b₀ = B₀ ∧ 0 < bilinearImb a₀ b₀ := by
  intro a₀ b₀
  have hAsq : Real.sqrt A₀ * Real.sqrt A₀ = A₀ := Real.mul_self_sqrt hA₀.le
  refine ⟨?_, ?_, ?_⟩
  · unfold bilinA bilinearAlpha dotProduct
    simp [Fin.sum_univ_two, a₀, b₀]; nlinarith [hAsq]
  · unfold bilinB bilinearBeta dotProduct
    simp [Fin.sum_univ_two, a₀, b₀]
    ring_nf
    rw [show Real.sqrt B₀ ^ 2 = B₀ from Real.sq_sqrt hB₀.le, inv_pow,
        show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · unfold bilinearImb dotProduct
    simp [Fin.sum_univ_two, a₀, b₀]
    have h1 : 0 < Real.sqrt A₀ := Real.sqrt_pos.mpr hA₀
    have h2 : 0 < Real.sqrt B₀ / Real.sqrt 2 :=
      div_pos (Real.sqrt_pos.mpr hB₀) (Real.sqrt_pos.mpr (by norm_num))
    have hprod : 0 < Real.sqrt A₀ * (Real.sqrt B₀ / Real.sqrt 2) := mul_pos h1 h2
    nlinarith

/-- **Concrete `d = 2` Unbalanced Bilinear EoS Witnesses**:
1. Critical `η z = 1` spontaneous balancing (`A₀ = 53/50, B₀ = 1/20, S₀ = 111/50 > 2, C₀ > 0`):
   proves `∀ t, R_t ≠ 0` automatically on the `p`-box, hence `B_t → 0, A_t → 1, C_t → 0, S_t → 2`.
2. Subcritical `η z = 9/10` self-stabilization from strictly above `B = (1 - μ)/2`
   (`A₀ = 6/5, B₀ = 7/100 > 1/20, S₀ = 127/50 > 2, C₀ > 0`): 4-step drop `A₄ B₄ < 19/400` yields
   `B_∞ < 1/20, S_∞ < 2` unconditionally.
3. Period-doubling `μ = 5/4 > √5 - 1` (`gd₁ gd₂ = -9/8 < -1`, `B`-mult `1/4`), super-attracting
   `μ = 3/2` (`0`), and transverse-unstable `μ = 5/2` (`4 > 1`).
4. Anti-balanced runaway `μ = 1/2, B₀ = 2 > 3/2` (`L_t → +∞, S_t → +∞`). -/
theorem o57_bilinear_unbalanced_phase_witness :
    -- (1) Critical η = 1, z = 1 spontaneous balancing from S₀ = 2.22 > 2, C₀ > 0
    (∃ a₀ b₀ : Fin 2 → ℝ,
      bilinA 1 a₀ b₀ = 53 / 50 ∧ bilinB 1 a₀ b₀ = 1 / 20 ∧
      bilinearSharp a₀ b₀ = 111 / 50 ∧ 0 < bilinearImb a₀ b₀ ∧
      (∀ t, bilinearRes 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2 ≠ 0) ∧
      Tendsto (fun t => bilinB 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinA 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 1) ∧
      Tendsto (fun t => bilinearImb (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 0) ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2) atTop (nhds 2)) ∧
    -- (2) Subcritical η = 1, z = 9/10 self-stabilization from B₀ = 7/100 > 1/20, S₀ = 2.54 > 2
    (∃ a₀ b₀ : Fin 2 → ℝ,
      bilinA 1 a₀ b₀ = 6 / 5 ∧ bilinB 1 a₀ b₀ = 7 / 100 ∧
      bilinearSharp a₀ b₀ = 127 / 50 ∧ 0 < bilinearImb a₀ b₀ ∧
      ∃ B_inf : ℝ, 0 ≤ B_inf ∧ B_inf < 1 / 20 ∧
        Tendsto (fun t => bilinB 1 (bilinearVecIter 1 (9 / 10) a₀ b₀ t).1
          (bilinearVecIter 1 (9 / 10) a₀ b₀ t).2) atTop (nhds B_inf) ∧
        Tendsto (fun t => bilinearSharp (bilinearVecIter 1 (9 / 10) a₀ b₀ t).1
          (bilinearVecIter 1 (9 / 10) a₀ b₀ t).2) atTop (nhds (2 * (9 / 10 + 2 * B_inf))) ∧
        2 * (9 / 10 + 2 * B_inf) < 2) ∧
    -- (3) Period-doubling & transverse B-multiplier snapshots
    ((3 - 2 * ((5 : ℝ) / 4)) ^ 2 = 1 / 4 ∧
     9 - 2 * ((5 : ℝ) / 4 + 1) ^ 2 = -9 / 8 ∧
     (3 - 2 * ((3 : ℝ) / 2)) ^ 2 = 0 ∧
     (3 - 2 * ((5 : ℝ) / 2)) ^ 2 = 4) ∧
    -- (4) Anti-balanced runaway d = 2, η = 1, z = 1/2, B₀ = 2 > 3/2
    (∃ a₀ : Fin 2 → ℝ, bilinB 1 a₀ (-a₀) = 2 ∧
      Tendsto (fun t => bilinearVecLoss (1 / 2) (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).1
        (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).2) atTop atTop ∧
      Tendsto (fun t => bilinearSharp (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).1
        (bilinearVecIter 1 (1 / 2) a₀ (-a₀) t).2) atTop atTop) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Critical μ = 1
    let a₀ : Fin 2 → ℝ := ![Real.sqrt (53 / 50) + Real.sqrt ((1 / 20) / 2), Real.sqrt ((1 / 20) / 2)]
    let b₀ : Fin 2 → ℝ := ![Real.sqrt (53 / 50) - Real.sqrt ((1 / 20) / 2), -Real.sqrt ((1 / 20) / 2)]
    have hAB := exists_d2_vec_of_AB (A₀ := 53 / 50) (B₀ := 1 / 20) (by norm_num) (by norm_num)
    have hA0 : bilinA 1 a₀ b₀ = 53 / 50 := hAB.1
    have hB0 : bilinB 1 a₀ b₀ = 1 / 20 := hAB.2.1
    have hC0 : 0 < bilinearImb a₀ b₀ := hAB.2.2
    have hS0 : bilinearSharp a₀ b₀ = 111 / 50 := by
      have h := (bilinearVec_AB_exact_step 1 1 a₀ b₀).2.2.2.1
      rw [hA0, hB0] at h; linarith
    have hpbox := bilinear_unbalanced_pbox_conv (d := 2) (η := 1) (z := 1)
      (a_lo := 2 / 5) (a_hi := 29 / 20) (a_sp := 11 / 20) (p := 3 / 50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by unfold balG; norm_num) (by unfold balG; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      a₀ b₀ (by linarith) (by linarith) (by linarith) (by rw [hA0, hB0]; norm_num)
    have hinv := hpbox.1
    have hRne_all : ∀ t, bilinearRes 1 (bilinearVecIter 1 1 a₀ b₀ t).1
        (bilinearVecIter 1 1 a₀ b₀ t).2 ≠ 0 := by
      intro t
      induction t with
      | zero =>
          have h := (bilinearVec_AB_exact_step 1 1 a₀ b₀).2.2.1
          rw [hA0, hB0] at h
          change bilinearRes 1 a₀ b₀ ≠ 0
          linarith
      | succ m ih =>
          have hst := bilinearR_exact_step 1 1 (bilinearVecIter 1 1 a₀ b₀ m).1
            (bilinearVecIter 1 1 a₀ b₀ m).2
          set A := bilinA 1 (bilinearVecIter 1 1 a₀ b₀ m).1 (bilinearVecIter 1 1 a₀ b₀ m).2
          set B := bilinB 1 (bilinearVecIter 1 1 a₀ b₀ m).1 (bilinearVecIter 1 1 a₀ b₀ m).2
          set R := 1 * bilinearRes 1 (bilinearVecIter 1 1 a₀ b₀ m).1
            (bilinearVecIter 1 1 a₀ b₀ m).2
          have hR_eq : R = A - B - 1 := by
            have := (bilinearVec_AB_exact_step 1 1 (bilinearVecIter 1 1 a₀ b₀ m).1
              (bilinearVecIter 1 1 a₀ b₀ m).2).2.2.1
            simpa [R, A, B] using this
          have hA_lo : 2 / 5 ≤ A := (hinv m).1
          have hA_hi : A ≤ 29 / 20 := (hinv m).2.1
          have hB_nn : 0 ≤ B := (hinv m).2.2.1
          have hB_le : B ≤ 3 / 20 := by nlinarith [(hinv m).2.2.2]
          have hmult_neg : 1 - 2 * (A + B) + R * (A - B) < 0 := by
            rw [hR_eq]
            have h1 : 1 - 2 * (A + B) + (A - B - 1) * (A - B) =
                (A ^ 2 - 3 * A + 1) - B * (1 + 2 * A - B) := by ring
            rw [h1]
            have h2 : A ^ 2 - 3 * A + 1 ≤ -1 / 25 := by nlinarith
            have h3 : 0 ≤ B * (1 + 2 * A - B) := mul_nonneg hB_nn (by linarith)
            linarith
          have hsucc : bilinearRes 1 (bilinearVecIter 1 1 a₀ b₀ (m + 1)).1
              (bilinearVecIter 1 1 a₀ b₀ (m + 1)).2 = R * (1 - 2 * (A + B) + R * (A - B)) := by
            simpa [bilinearVecIter, Function.iterate_succ_apply', R, A, B] using hst
          rw [hsucc]
          exact mul_ne_zero (by simpa [R] using ih) hmult_neg.ne
    rcases hpbox.2.2.2 with ⟨B_inf, _, hB_lim, hA_lim, hS_lim, _⟩
    have hcrit := bilinear_critical_forced_balancing (η := 1) (z := 1) (by norm_num) (by norm_num)
      a₀ b₀ hA_lim hB_lim hpbox.2.1 (fun T => ⟨T, le_rfl, hRne_all T⟩)
    exact ⟨a₀, b₀, hA0, hB0, hS0, hC0, hRne_all,
      by simpa [hcrit.1] using hB_lim,
      by simpa [hcrit.1, hcrit.2.1] using hA_lim,
      hcrit.2.2.2.1,
      by simpa using hcrit.2.2.2.2⟩
  · -- (2) Subcritical μ = 9/10 from B₀ = 7/100 > 1/20, S₀ = 2.54 > 2
    let a₀ : Fin 2 → ℝ := ![Real.sqrt (6 / 5) + Real.sqrt ((7 / 100) / 2), Real.sqrt ((7 / 100) / 2)]
    let b₀ : Fin 2 → ℝ := ![Real.sqrt (6 / 5) - Real.sqrt ((7 / 100) / 2), -Real.sqrt ((7 / 100) / 2)]
    have hAB := exists_d2_vec_of_AB (A₀ := 6 / 5) (B₀ := 7 / 100) (by norm_num) (by norm_num)
    have hA0 : bilinA 1 a₀ b₀ = 6 / 5 := hAB.1
    have hB0 : bilinB 1 a₀ b₀ = 7 / 100 := hAB.2.1
    have hC0 : 0 < bilinearImb a₀ b₀ := hAB.2.2
    have hS0 : bilinearSharp a₀ b₀ = 127 / 50 := by
      have h := (bilinearVec_AB_exact_step 1 (9 / 10) a₀ b₀).2.2.2.1
      rw [hA0, hB0] at h; linarith
    have hpbox := bilinear_unbalanced_pbox_conv (d := 2) (η := 1) (z := 9 / 10)
      (a_lo := 7 / 25) (a_hi := 29 / 20) (a_sp := 9 / 20) (p := 9 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by unfold balG; norm_num) (by unfold balG; norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      a₀ b₀ (by linarith) (by linarith) (by linarith) (by rw [hA0, hB0]; norm_num)
    -- Explicit 4-step rational drop A₄ B₄ < 19 / 400 = 0.0475
    have hdrop4 : bilinA 1 (bilinearVecIter 1 (9 / 10) a₀ b₀ 4).1
        (bilinearVecIter 1 (9 / 10) a₀ b₀ 4).2 *
        bilinB 1 (bilinearVecIter 1 (9 / 10) a₀ b₀ 4).1
        (bilinearVecIter 1 (9 / 10) a₀ b₀ 4).2 < (1 - ((1 : ℝ) * (9 / 10)) ^ 2) / 4 := by
      have hEq4 := bilinearVecIter_AB_eq 1 (9 / 10) a₀ b₀ 4
      rw [hA0, hB0] at hEq4
      have hA4 := congr_arg Prod.fst hEq4
      have hB4 := congr_arg Prod.snd hEq4
      dsimp only at hA4 hB4
      rw [hA4, hB4]
      set q1 := abStep (1 * (9 / 10)) (6 / 5, 7 / 100)
      set q2 := abStep (1 * (9 / 10)) q1
      set q3 := abStep (1 * (9 / 10)) q2
      set q4 := abStep (1 * (9 / 10)) q3
      have h1a : q1.1 = 71148 / 100000 := by dsimp only [q1, abStep]; norm_num
      have h1b : q1.2 = 105903 / 1000000 := by dsimp only [q1, abStep]; norm_num
      have h2_bounds : 1192 / 1000 ≤ q2.1 ∧ q2.1 ≤ 1193 / 1000 ∧
          527 / 10000 ≤ q2.2 ∧ q2.2 ≤ 528 / 10000 := by
        dsimp only [q2, abStep]; rw [h1a, h1b]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
      have h3_bounds : 687 / 1000 ≤ q3.1 ∧ q3.1 ≤ 691 / 1000 ∧
          809 / 10000 ≤ q3.2 ∧ q3.2 ≤ 813 / 10000 := by
        dsimp only [q3, abStep]
        set r2 := q2.1 - q2.2 - 1 * (9 / 10)
        have r2l : 2392 / 10000 ≤ r2 := by dsimp only [r2]; linarith
        have r2u : r2 ≤ 2403 / 10000 := by dsimp only [r2]; linarith
        have h1ml : (1 - 2403 / 10000 : ℝ) ^ 2 ≤ (1 - r2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have h1mu : (1 - r2) ^ 2 ≤ (1 - 2392 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h1pl : (1 + 2392 / 10000 : ℝ) ^ 2 ≤ (1 + r2) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have h1pu : (1 + r2) ^ 2 ≤ (1 + 2403 / 10000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (by norm_num) (mul_le_mul h1ml h2_bounds.1 (by norm_num) (sq_nonneg _))
        · exact le_trans (mul_le_mul h1mu h2_bounds.2.1 (by linarith) (by norm_num)) (by norm_num)
        · exact le_trans (by norm_num) (mul_le_mul h1pl h2_bounds.2.2.1 (by norm_num) (sq_nonneg _))
        · exact le_trans (mul_le_mul h1pu h2_bounds.2.2.2 (by linarith) (by norm_num)) (by norm_num)
      have h4_prod : q4.1 * q4.2 < (1 - ((1 : ℝ) * (9 / 10)) ^ 2) / 4 := by
        dsimp only [q4, abStep]
        set r3 := q3.1 - q3.2 - 1 * (9 / 10)
        have r3l : -1 ≤ r3 := by dsimp only [r3]; linarith
        have r3u : r3 ≤ -289 / 1000 := by dsimp only [r3]; linarith
        have hP3 : q3.1 * q3.2 ≤ 562 / 10000 :=
          le_trans (mul_le_mul h3_bounds.2.1 h3_bounds.2.2.2 (by linarith) (by norm_num)) (by norm_num)
        have hr3_sq_lo : (289 / 1000 : ℝ) ^ 2 ≤ r3 ^ 2 := by
          have : (289 / 1000 : ℝ) ^ 2 ≤ (-r3) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
          rwa [neg_sq] at this
        have hr3_sq_hi : r3 ^ 2 ≤ 1 := by
          have : (-r3) ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          rwa [neg_sq, one_pow] at this
        have hfac : (1 - r3 ^ 2) ^ 2 ≤ (1 - (289 / 1000) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have hEqP : (1 - r3) ^ 2 * q3.1 * ((1 + r3) ^ 2 * q3.2) = (1 - r3 ^ 2) ^ 2 * (q3.1 * q3.2) := by
          ring
        rw [hEqP]
        have h3nn : 0 ≤ q3.1 * q3.2 := mul_nonneg (by linarith) (by linarith)
        calc (1 - r3 ^ 2) ^ 2 * (q3.1 * q3.2)
            ≤ (1 - (289 / 1000 : ℝ) ^ 2) ^ 2 * (562 / 10000) :=
              mul_le_mul hfac hP3 h3nn (by norm_num)
          _ < (1 - ((1 : ℝ) * (9 / 10)) ^ 2) / 4 := by norm_num
      exact h4_prod
    rcases hpbox.2.2.2 with ⟨B_inf, hB_nn, hB_lim, hA_lim, hS_lim, _⟩
    have hbelow := bilinear_unbalanced_below_eos_of_finite_drop (η := 1) (z := 9 / 10)
      (by norm_num) a₀ b₀ (fun t => (hpbox.1 t).2.2.2.2.le) hA_lim hB_lim hB_nn 4 hdrop4
    exact ⟨a₀, b₀, hA0, hB0, hS0, hC0, B_inf, hB_nn, by linarith [hbelow.1], hB_lim,
      by simpa using hS_lim, by simpa using hbelow.2⟩
  · -- (3) Period-doubling & B-multiplier numerical identities
    norm_num
  · -- (4) Anti-balanced runaway d = 2, η = 1, z = 1/2, B₀ = 2 > 3/2
    let a₀ : Fin 2 → ℝ := ![Real.sqrt 2, 0]
    have hB0 : bilinB 1 a₀ (-a₀) = 2 := by
      unfold bilinB bilinearBeta dotProduct
      simp [Fin.sum_univ_two, a₀]
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hrun := bilinear_antibalanced_runaway (d := 2) (η := 1) (z := 1 / 2)
      (by norm_num) (by norm_num) a₀ (by linarith) (by linarith)
    exact ⟨a₀, hB0, hrun.2.2.2.1, hrun.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.O57BilinearPhase
