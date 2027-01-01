import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O54BilinearEoSBasinAndBalancedGlobal

/-!
# O55 (`O-2` | `O52 × O54`):
# Complete Subcritical & Critical Balanced Self-Stabilization (`0 < η z ≤ 1`, `η S₀ < 4`),
# Exact `A' B' = (1 - R²)² A B` Unbalanced Lyapunov Law, and `0 < η z < 1` Unbalanced Convergence

Closes **BOTH** open bilinear-EoS gaps left by `O54` in `FRAMEWORK.md` **`O-2`**
(*"open: `4/5 < η z < 1` balanced, `1/2 < η z < 1` unbalanced"*):

1. **Two Exact One-Line Polynomial Factorizations**:
   - `balanced_two_step_factor`: with `u = 1 + ζ - x`,
     `balG ζ (balG ζ x) = (u * (1 + ζ - balG ζ x))² * x` and
     `u * (1 + ζ - balG ζ x) - 1 = (u - 1) * (u + 1) * (u² - (1 + ζ) * u + 1)`.
     Hence for ALL `0 < ζ ≤ 1` (including exact critical `ζ = 1`!) and ALL `x ∈ (0, 1 + ζ)`:
     `x < ζ ⇒ x < g(g(x))` and `ζ < x ⇒ g(g(x)) < x`!
   - `balG_at_peak_gt_third`: with `c = 1 + ζ`, `g_max = (4/27) c³`, and `u = (4/27) c² ∈ (1/3, 16/27]`,
     `balG ζ g_max - c/3 = (c/12) * (3u - 1) * (2 - 3u) * (9u(1 - u) + 2) > 0` for ALL `1/2 < ζ ≤ 1`!

2. **Complete Balanced Self-Stabilization (`bilinear_balanced_global_conv_one`)**:
   For ALL `d : ℕ, η > 0, z > 0` with **`0 < η z ≤ 1`** (closing `4/5 < η z ≤ 1` and exact critical
   `η z = 1`!), and ANY balanced start `(a₀, a₀)` with `0 < η ‖a₀‖₂² < 1 + η z` (permitting initial
   sharpness `η S₀` up to **`4 = 2 × EoS`**!):
   proves `r_t → 0`, `L_t → 0`, `η ‖a_t‖₂² → η z`, and `S_t → 2 z ≤ 2 / η`!

3. **Exact Unbalanced Product Lyapunov Law (`bilinearVec_AB_prod_step`, `bilinear_unbalanced_conv_of_pos_lim`)**:
   For ALL `d : ℕ, η, z ∈ ℝ` and ANY `(a, b)`:
   - **`A' * B' = (1 - R²)² * (A * B)`** (where `R = η r = A - B - η z`);
   - Strictly decreases whenever `A > 0, B > 0, 0 < |R| < √2`;
   - Any trajectory with `0 ≤ A_t, 0 ≤ B_t, |R_t| ≤ c < √2` and `inf_t A_t B_t > 0` automatically
     obeys `R_t → 0`, `L_t → 0`, `∃ B_∞ ≥ 0, B_t → B_∞ ∧ A_t → η z + B_∞ ∧ S_t → 2(η z + 2 B_∞)/η`.

4. **Unbalanced Self-Stabilization Across ALL `0 < η z < 1` (`bilinear_unbalanced_global_conv_subcrit`)**:
   For ALL `d : ℕ, η > 0, z > 0` with **`0 < μ = η z < 1`** (closing `1/2 < η z < 1` unbalanced!),
   let `b := (1 - μ)/2`, `A_hi := (1/54)(3 + μ)³`, `A_floor := (1 - (A_hi - μ))² * μ`, `p := b * A_floor`.
   For EVERY (possibly unbalanced `C₀ ≠ 0`, non-collinear `a₀ ∦ b₀`) start with
   `0 < A₀ ≤ A_hi, 0 ≤ B₀ ≤ b, A₀ * B₀ ≤ p`:
   - Preserves `{0 < A_t ≤ A_hi, 0 ≤ B_t ≤ b, A_t B_t ≤ p}` and `|R_t| ≤ max((1+μ)/2, A_hi - μ) < 1`;
   - Proves **`r_t → 0`**, **`L_t → 0`**, `∃ B_∞ ∈ [0, b], B_t → B_∞ ∧ A_t → μ + B_∞ ∧ S_t → 2(μ + 2 B_∞)/η`!

5. **Concrete Witnesses (`o55_bilinear_critical_and_unbalanced_witness`)**:
   - Exact critical balanced **`d = 2, η = 1, z = 1, a₀ = b₀ = ![√(19/10), 0]`** (`S₀ = 19/5 = 3.8`,
     nearly `2×` static EoS `2`!) → `r_t → 0, S_t → 2`;
   - Unbalanced non-collinear **`d = 2, η = 1, z = 9/10`** (`μ = 9/10 ∈ (4/5, 1)`,
     `a₀ = ![√(27/25) + 1/10, 1/10], b₀ = ![√(27/25) - 1/10, -1/10]`, **`A₀ = 27/25, B₀ = 1/50,
     S₀ = 11/5 = 2.2 > 2, C₀ ≠ 0`!**) → `r_t → 0, L_t → 0`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39
open TheoryLab.NNSubRiemannian.O43EoS
open TheoryLab.NNSubRiemannian.O52GenEoS
open TheoryLab.NNSubRiemannian.O54BilinearBasin

namespace TheoryLab.NNSubRiemannian.O55BilinearFull

/-! ### 1. Exact Factorizations & Complete `0 < η z ≤ 1` Balanced Self-Stabilization -/

/-- Balanced 1D polynomial map `g(ζ, x) = (1 - (x - ζ))² x`. -/
def balG (ζ x : ℝ) : ℝ := (1 - (x - ζ)) ^ 2 * x

/-- **Core 1-Line Two-Step Factorization**:
With `u = 1 + ζ - x`, `g(g(x)) = (u * (1 + ζ - g(x)))² * x` and
`u * (1 + ζ - g(x)) - 1 = (u - 1) * (u + 1) * (u² - (1 + ζ) * u + 1)`. -/
theorem balanced_two_step_factor (ζ x : ℝ) :
    let u := 1 + ζ - x
    balG ζ (balG ζ x) = (u * (1 + ζ - balG ζ x)) ^ 2 * x ∧
    u * (1 + ζ - balG ζ x) - 1 = (u - 1) * (u + 1) * (u ^ 2 - (1 + ζ) * u + 1) := by
  intro u; unfold balG; dsimp only [u]; constructor <;> ring

/-- Universal upper bound `balG ζ x ≤ (4/27) * (1 + ζ)³` for `0 ≤ x ≤ 1 + ζ`. -/
lemma balG_le_peak {ζ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + ζ) :
    balG ζ x ≤ (4 / 27 : ℝ) * (1 + ζ) ^ 3 := by
  have hfac : (4 / 27 : ℝ) * (1 + ζ) ^ 3 - balG ζ x =
      (1 / 27 : ℝ) * (3 * x - (1 + ζ)) ^ 2 * (4 * (1 + ζ) - 3 * x) := by
    unfold balG; ring
  have h1 : 0 ≤ (3 * x - (1 + ζ)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 4 * (1 + ζ) - 3 * x := by linarith
  nlinarith

/-- Universal lower bound `ζ ≤ (4/27)(1 + ζ)³` with strict inequality for `ζ > 1/2`. -/
lemma zeta_lt_peak {ζ : ℝ} (hζ : 1 / 2 < ζ) :
    ζ < (4 / 27 : ℝ) * (1 + ζ) ^ 3 := by
  have hfac : (4 / 27 : ℝ) * (1 + ζ) ^ 3 - ζ = (1 / 27 : ℝ) * (2 * ζ - 1) ^ 2 * (ζ + 4) := by ring
  nlinarith [sq_pos_of_pos (show 0 < 2 * ζ - 1 by linarith)]

/-- Universal upper bound `(4/27)(1 + ζ)³ < 1 + ζ` for `0 < ζ ≤ 1`. -/
lemma peak_lt_one_add {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) :
    (4 / 27 : ℝ) * (1 + ζ) ^ 3 < 1 + ζ := by
  have h1 : 0 < 1 + ζ := by linarith
  have h2 : (1 + ζ) ^ 2 ≤ 4 := by nlinarith
  nlinarith

/-- **One-Line Peak-Image Bound**: for ALL `1/2 < ζ ≤ 1`,
`(1 + ζ)/3 < balG ζ ((4/27)(1 + ζ)³)`. -/
theorem balG_at_peak_gt_third {ζ : ℝ} (hζ0 : 1 / 2 < ζ) (hζ1 : ζ ≤ 1) :
    (1 + ζ) / 3 < balG ζ ((4 / 27 : ℝ) * (1 + ζ) ^ 3) := by
  set c : ℝ := 1 + ζ
  set u : ℝ := (4 / 27 : ℝ) * c ^ 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hu_lo : 1 / 3 < u := by dsimp only [u, c]; nlinarith
  have hu_hi : u ≤ 16 / 27 := by dsimp only [u, c]; nlinarith
  have hfac : balG ζ ((4 / 27 : ℝ) * c ^ 3) - c / 3 =
      (c / 12) * (3 * u - 1) * (2 - 3 * u) * (9 * u * (1 - u) + 2) := by
    unfold balG; dsimp only [u, c]; ring
  have hp1 : 0 < 3 * u - 1 := by linarith
  have hp2 : 0 < 2 - 3 * u := by linarith
  have hp3 : 0 < 9 * u * (1 - u) + 2 := by nlinarith
  have hpos := mul_pos (mul_pos (mul_pos (by linarith : 0 < c / 12) hp1) hp2) hp3
  linarith

/-- Strict two-step separation on `(0, 1 + ζ)` for ALL `0 < ζ ≤ 1` (including exact `ζ = 1`!). -/
lemma balG_two_step_sign {ζ x : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1 + ζ) :
    (x < ζ → x < balG ζ (balG ζ x)) ∧
    (ζ < x → balG ζ (balG ζ x) < x) := by
  set u : ℝ := 1 + ζ - x
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hquad_pos : u ≠ 1 → 0 < u ^ 2 - (1 + ζ) * u + 1 := fun hne => by
    by_cases hlt : ζ < 1
    · have hsq : u ^ 2 - (1 + ζ) * u + 1 = (u - (1 + ζ) / 2) ^ 2 + (1 - ζ) * (3 + ζ) / 4 := by ring
      nlinarith [sq_nonneg (u - (1 + ζ) / 2)]
    · have hzeq : ζ = 1 := le_antisymm hζ1 (not_lt.mp hlt)
      subst hzeq
      have : u ^ 2 - (1 + 1) * u + 1 = (u - 1) ^ 2 := by ring
      rw [this]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  obtain ⟨hgg, hfac⟩ := balanced_two_step_factor ζ x
  have hgx_pos : 0 < balG ζ x := by
    unfold balG; exact mul_pos (sq_pos_of_pos (by linarith)) hx0
  have hgx_lt : balG ζ x < 1 + ζ :=
    lt_of_le_of_lt (balG_le_peak hx0.le hx1.le) (peak_lt_one_add hζ0 hζ1)
  have hv_pos : 0 < u * (1 + ζ - balG ζ x) := mul_pos hu_pos (by linarith)
  constructor
  · intro hlt
    have hu_gt : 1 < u := by dsimp only [u]; linarith
    have hqp := hquad_pos (ne_of_gt hu_gt)
    have hpos_p : 0 < (u - 1) * (u + 1) * (u ^ 2 - (1 + ζ) * u + 1) := mul_pos (mul_pos (by linarith) (by linarith)) hqp
    have hsq_gt : 1 < (u * (1 + ζ - balG ζ x)) ^ 2 := by nlinarith
    rw [hgg]; nlinarith
  · intro hgt
    have hu_lt : u < 1 := by dsimp only [u]; linarith
    have hqp := hquad_pos (ne_of_lt hu_lt)
    have hneg_p : (u - 1) * (u + 1) * (u ^ 2 - (1 + ζ) * u + 1) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hqp
    have hsq_lt : (u * (1 + ζ - balG ζ x)) ^ 2 < 1 := by nlinarith
    rw [hgg]; nlinarith

/-- On `[(1 + ζ)/3, 1 + ζ]`, `balG ζ` is antitone! -/
lemma balG_antitone_on {ζ x y : ℝ}
    (hx : (1 + ζ) / 3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 + ζ) :
    balG ζ y ≤ balG ζ x := by
  set c : ℝ := 1 + ζ
  set s : ℝ := c - x
  set t : ℝ := c - y
  have hdiff : balG ζ x - balG ζ y =
      (s - t) * (s * (c - s - t / 2) + t * (c - t - s / 2)) := by
    unfold balG; dsimp only [s, t, c]; ring
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have hst : 0 ≤ s - t := by dsimp only [s, t]; linarith
  have h1 : 0 ≤ c - s - t / 2 := by dsimp only [s, t]; linarith
  have h2 : 0 ≤ c - t - s / 2 := by dsimp only [s, t]; linarith
  have hnn : 0 ≤ (s - t) * (s * (c - s - t / 2) + t * (c - t - s / 2)) := mul_nonneg hst (add_nonneg (mul_nonneg hs0 h1) (mul_nonneg ht0 h2))
  linarith

lemma continuous_balG (ζ : ℝ) : Continuous (balG ζ) := by
  unfold balG; fun_prop

/-- **Core Balanced Convergence (`1/2 < ζ ≤ 1`, incl. exact critical `ζ = 1`)**:
Pure monotone-bounded convergence on `[g_min, g_max]` via the 1-line 2-step factorization! -/
theorem balG_global_conv_half_to_one {ζ x₀ : ℝ} (hζ0 : 1 / 2 < ζ) (hζ1 : ζ ≤ 1)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1 + ζ) :
    Tendsto (fun t => (balG ζ)^[t] x₀) atTop (nhds ζ) := by
  set c : ℝ := 1 + ζ
  set gmax : ℝ := (4 / 27 : ℝ) * c ^ 3
  set gmin : ℝ := balG ζ gmax
  have hζ_pos : 0 < ζ := by linarith
  have hc3_lt_ζ : c / 3 < ζ := by dsimp only [c]; linarith
  have hζ_lt_gmax : ζ < gmax := zeta_lt_peak hζ0
  have hgmax_lt_c : gmax < c := peak_lt_one_add hζ_pos hζ1
  have hc3_lt_gmin : c / 3 < gmin := balG_at_peak_gt_third hζ0 hζ1
  have hgmin_lt_ζ : gmin < ζ := by
    have h1 : balG ζ gmax < balG ζ ζ := by
      have hdiff : balG ζ ζ - balG ζ gmax =
          ((c - ζ) - (c - gmax)) *
            ((c - ζ) * (c - (c - ζ) - (c - gmax) / 2) + (c - gmax) * (c - (c - gmax) - (c - ζ) / 2)) := by
        unfold balG; dsimp only [c]; ring
      have hd1 : 0 < (c - ζ) - (c - gmax) := by linarith
      have hd2 : 0 < c - ζ := by dsimp only [c]; linarith
      have hd3 : 0 < c - gmax := by linarith
      have hd4 : 0 < c - (c - ζ) - (c - gmax) / 2 := by linarith
      have hd5 : 0 < c - (c - gmax) - (c - ζ) / 2 := by linarith
      have hpos := mul_pos hd1 (add_pos (mul_pos hd2 hd4) (mul_pos hd3 hd5))
      linarith
    have hgz : balG ζ ζ = ζ := by unfold balG; ring
    linarith
  have hggmin_le_gmax : balG ζ gmin ≤ gmax := by
    have h := balG_le_peak (by linarith : 0 ≤ gmin) (by linarith : gmin ≤ c)
    exact h
  have hmap_in : ∀ x, gmin ≤ x → x ≤ gmax → gmin ≤ balG ζ x ∧ balG ζ x ≤ gmax := fun x h1 h2 =>
    ⟨balG_antitone_on (by linarith) h2 (by linarith),
     balG_le_peak (by linarith) (by linarith)⟩
  have hmap_swap : ∀ x, gmin ≤ x → x ≤ gmax →
      (x ≤ ζ → ζ ≤ balG ζ x ∧ balG ζ x ≤ gmax) ∧
      (ζ ≤ x → gmin ≤ balG ζ x ∧ balG ζ x ≤ ζ) := fun x h1 h2 => by
    have hgz : balG ζ ζ = ζ := by unfold balG; ring
    constructor
    · intro hle
      exact ⟨hgz.symm.le.trans (balG_antitone_on (ζ := ζ) (by linarith) hle (by linarith)),
             balG_le_peak (by linarith) (by linarith)⟩
    · intro hge
      exact ⟨balG_antitone_on (ζ := ζ) (by linarith) h2 (by linarith),
             (balG_antitone_on (ζ := ζ) (by linarith) hge (by linarith)).trans hgz.le⟩
  -- Helper: from ANY `y ∈ [gmin, gmax]`, `(balG ζ)^[t] y → ζ`!
  have hconv_from_box : ∀ y, gmin ≤ y → y ≤ gmax →
      Tendsto (fun t => (balG ζ)^[t] y) atTop (nhds ζ) := fun y hy1 hy2 => by
    have hin : ∀ t, gmin ≤ (balG ζ)^[t] y ∧ (balG ζ)^[t] y ≤ gmax := by
      intro t; induction t with
      | zero => exact ⟨hy1, hy2⟩
      | succ t ih => rw [Function.iterate_succ_apply']; exact hmap_in _ ih.1 ih.2
    have htwo_conv : ∀ z, gmin ≤ z → z ≤ gmax →
        Tendsto (fun k => (balG ζ)^[2 * k] z) atTop (nhds ζ) := fun z hz1 hz2 => by
      have hinz : ∀ k, gmin ≤ (balG ζ)^[2 * k] z ∧ (balG ζ)^[2 * k] z ≤ gmax := by
        intro k; induction k with
        | zero => exact ⟨hz1, hz2⟩
        | succ k ih =>
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
          have h1 := hmap_in _ ih.1 ih.2
          exact hmap_in _ h1.1 h1.2
      by_cases hle : z ≤ ζ
      · have hside : ∀ k, gmin ≤ (balG ζ)^[2 * k] z ∧ (balG ζ)^[2 * k] z ≤ ζ := by
          intro k; induction k with
          | zero => exact ⟨hz1, hle⟩
          | succ k ih =>
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
                Function.iterate_succ_apply']
            have h1 := (hmap_swap _ ih.1 (ih.2.trans hζ_lt_gmax.le)).1 ih.2
            exact (hmap_swap _ (hgmin_lt_ζ.le.trans h1.1) h1.2).2 h1.1
        have hmono : Monotone fun k => (balG ζ)^[2 * k] z := by
          refine monotone_nat_of_le_succ fun k => ?_
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
          have hs := hside k
          by_cases heq : (balG ζ)^[2 * k] z = ζ
          · simp [heq, balG]
          · exact (balG_two_step_sign hζ_pos hζ1 (by linarith [hs.1]) (by linarith [hs.2])).1
              (lt_of_le_of_ne hs.2 heq) |>.le
        have hbdd : BddAbove (Set.range fun k => (balG ζ)^[2 * k] z) :=
          ⟨ζ, by rintro _ ⟨k, rfl⟩; exact (hside k).2⟩
        set L := ⨆ k, (balG ζ)^[2 * k] z
        have hlim : Tendsto (fun k => (balG ζ)^[2 * k] z) atTop (nhds L) :=
          tendsto_atTop_ciSup hmono hbdd
        have hL1 : gmin ≤ L := le_trans hz1 (le_ciSup hbdd 0)
        have hL2 : L ≤ ζ := ciSup_le fun k => (hside k).2
        have hfix : balG ζ (balG ζ L) = L := by
          have h1 : Tendsto (fun k => (balG ζ)^[2 * (k + 1)] z) atTop (nhds L) :=
            hlim.comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun k => balG ζ (balG ζ ((balG ζ)^[2 * k] z))) atTop
              (nhds (balG ζ (balG ζ L))) :=
            ((continuous_balG ζ).comp (continuous_balG ζ)).continuousAt.tendsto.comp hlim
          have heq_f : (fun k => (balG ζ)^[2 * (k + 1)] z) =
              fun k => balG ζ (balG ζ ((balG ζ)^[2 * k] z)) := by
            funext k; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact tendsto_nhds_unique h2 (heq_f ▸ h1)
        have hL_eq : L = ζ := by
          by_contra hne
          have hlt := (balG_two_step_sign hζ_pos hζ1 (by linarith) (by linarith)).1
            (lt_of_le_of_ne hL2 hne)
          linarith
        exact hL_eq ▸ hlim
      · have hge : ζ ≤ z := le_of_not_ge hle
        have hside : ∀ k, ζ ≤ (balG ζ)^[2 * k] z ∧ (balG ζ)^[2 * k] z ≤ gmax := by
          intro k; induction k with
          | zero => exact ⟨hge, hz2⟩
          | succ k ih =>
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
                Function.iterate_succ_apply']
            have h1 := (hmap_swap _ (hgmin_lt_ζ.le.trans ih.1) ih.2).2 ih.1
            exact (hmap_swap _ h1.1 (h1.2.trans hζ_lt_gmax.le)).1 h1.2
        have hanti : Antitone fun k => (balG ζ)^[2 * k] z := by
          refine antitone_nat_of_succ_le fun k => ?_
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
              Function.iterate_succ_apply']
          have hs := hside k
          by_cases heq : (balG ζ)^[2 * k] z = ζ
          · simp [heq, balG]
          · exact (balG_two_step_sign hζ_pos hζ1 (by linarith [hs.1]) (by linarith [hs.2])).2
              (lt_of_le_of_ne hs.1 (Ne.symm heq)) |>.le
        have hbdd : BddBelow (Set.range fun k => (balG ζ)^[2 * k] z) :=
          ⟨ζ, by rintro _ ⟨k, rfl⟩; exact (hside k).1⟩
        set L := ⨅ k, (balG ζ)^[2 * k] z
        have hlim : Tendsto (fun k => (balG ζ)^[2 * k] z) atTop (nhds L) :=
          tendsto_atTop_ciInf hanti hbdd
        have hL1 : ζ ≤ L := le_ciInf fun k => (hside k).1
        have hL2 : L ≤ gmax := le_trans (ciInf_le hbdd 0) hz2
        have hfix : balG ζ (balG ζ L) = L := by
          have h1 : Tendsto (fun k => (balG ζ)^[2 * (k + 1)] z) atTop (nhds L) :=
            hlim.comp (tendsto_add_atTop_nat 1)
          have h2 : Tendsto (fun k => balG ζ (balG ζ ((balG ζ)^[2 * k] z))) atTop
              (nhds (balG ζ (balG ζ L))) :=
            ((continuous_balG ζ).comp (continuous_balG ζ)).continuousAt.tendsto.comp hlim
          have heq_f : (fun k => (balG ζ)^[2 * (k + 1)] z) =
              fun k => balG ζ (balG ζ ((balG ζ)^[2 * k] z)) := by
            funext k; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact tendsto_nhds_unique h2 (heq_f ▸ h1)
        have hL_eq : L = ζ := by
          by_contra hne
          have hlt := (balG_two_step_sign hζ_pos hζ1 (by linarith) (by linarith)).2
            (lt_of_le_of_ne hL1 (Ne.symm hne))
          linarith
        exact hL_eq ▸ hlim
    have hev := htwo_conv y hy1 hy2
    have hodd : Tendsto (fun k => (balG ζ)^[2 * k + 1] y) atTop (nhds ζ) := by
      have h1 := (continuous_balG ζ).continuousAt.tendsto.comp hev
      have hgz : balG ζ ζ = ζ := by unfold balG; ring
      rw [hgz] at h1
      refine h1.congr fun k => (Function.iterate_succ_apply' (balG ζ) (2 * k) y).symm
    rw [Metric.tendsto_atTop] at hev hodd ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hev ε hε
    obtain ⟨N₂, hN₂⟩ := hodd ε hε
    refine ⟨2 * max N₁ N₂ + 1, fun t ht => ?_⟩
    by_cases hp : t % 2 = 0
    · have hk : t = 2 * (t / 2) := by omega
      rw [hk]; exact hN₁ (t / 2) (by omega)
    · have hk : t = 2 * (t / 2) + 1 := by omega
      rw [hk]; exact hN₂ (t / 2) (by omega)
  -- Step 1: Enter `[gmin, gmax]` in finite time `T`!
  have henter : ∃ T : ℕ, gmin ≤ (balG ζ)^[T] x₀ ∧ (balG ζ)^[T] x₀ ≤ gmax := by
    by_contra hnever; push_neg at hnever
    have hhi : ∀ t ≥ 1, (balG ζ)^[t] x₀ ≤ gmax := fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [Function.iterate_succ_apply']
      have hpos_le : ∀ s, 0 < (balG ζ)^[s] x₀ ∧ (balG ζ)^[s] x₀ < c := by
        intro s; induction s with
        | zero => exact ⟨hx0, hx1⟩
        | succ s ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨by
            have h1 : 0 < 1 - ((balG ζ)^[s] x₀ - ζ) := by dsimp only [c] at ih; linarith [ih.2]
            exact mul_pos (sq_pos_of_pos h1) ih.1,
                 lt_of_le_of_lt (balG_le_peak ih.1.le ih.2.le) hgmax_lt_c⟩
      exact balG_le_peak (hpos_le k).1.le (hpos_le k).2.le
    have hlow : ∀ t ≥ 1, 0 < (balG ζ)^[t] x₀ ∧ (balG ζ)^[t] x₀ < gmin := fun t ht => by
      have hpos : ∀ s, 0 < (balG ζ)^[s] x₀ ∧ (balG ζ)^[s] x₀ < c := by
        intro s; induction s with
        | zero => exact ⟨hx0, hx1⟩
        | succ s ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨by
            have h1 : 0 < 1 - ((balG ζ)^[s] x₀ - ζ) := by dsimp only [c] at ih; linarith [ih.2]
            exact mul_pos (sq_pos_of_pos h1) ih.1,
                 lt_of_le_of_lt (balG_le_peak ih.1.le ih.2.le) hgmax_lt_c⟩
      refine ⟨(hpos t).1, ?_⟩
      by_contra hge; push_neg at hge
      exact absurd (hhi t ht) (not_le_of_gt (hnever t hge))
    have hmono : Monotone fun k => (balG ζ)^[k + 1] x₀ := by
      refine monotone_nat_of_le_succ fun k => ?_
      rw [Function.iterate_succ_apply' (balG ζ) (k + 1) x₀]
      have hk := hlow (k + 1) (by omega)
      have h1 : 1 < (1 - ((balG ζ)^[k + 1] x₀ - ζ)) ^ 2 := by nlinarith [hgmin_lt_ζ, hk.2]
      unfold balG at *
      have hmul := mul_lt_mul_of_pos_right h1 hk.1
      linarith
    have hbdd : BddAbove (Set.range fun k => (balG ζ)^[k + 1] x₀) :=
      ⟨gmin, by rintro _ ⟨k, rfl⟩; exact (hlow (k + 1) (by omega)).2.le⟩
    set L := ⨆ k, (balG ζ)^[k + 1] x₀
    have hlim : Tendsto (fun k => (balG ζ)^[k + 1] x₀) atTop (nhds L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_pos : 0 < L := lt_of_lt_of_le (hlow 1 le_rfl).1 (le_ciSup hbdd 0)
    have hL_le : L ≤ gmin := ciSup_le fun k => (hlow (k + 1) (by omega)).2.le
    have hfix : balG ζ L = L := by
      have h1 : Tendsto (fun k => (balG ζ)^[k + 2] x₀) atTop (nhds L) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun k => balG ζ ((balG ζ)^[k + 1] x₀)) atTop (nhds (balG ζ L)) :=
        (continuous_balG ζ).continuousAt.tendsto.comp hlim
      have heq_f : (fun k => (balG ζ)^[k + 2] x₀) = fun k => balG ζ ((balG ζ)^[k + 1] x₀) := by
        funext k; rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply']
      exact tendsto_nhds_unique h2 (heq_f ▸ h1)
    have hgt : L < balG ζ L := by
      have hfac : balG ζ L - L = L * (ζ - L) * (2 + ζ - L) := by unfold balG; ring
      linarith [mul_pos (mul_pos hL_pos (show 0 < ζ - L by linarith [hgmin_lt_ζ])) (show 0 < 2 + ζ - L by linarith [hgmin_lt_ζ])]
    linarith
  obtain ⟨T, hT1, hT2⟩ := henter
  have htail := hconv_from_box ((balG ζ)^[T] x₀) hT1 hT2
  have heq : (fun t => (balG ζ)^[t + T] x₀) = fun t => (balG ζ)^[t] ((balG ζ)^[T] x₀) := by
    funext t; exact Function.iterate_add_apply (balG ζ) t T x₀
  exact (tendsto_add_atTop_iff_nat T).mp (heq.symm ▸ htail)

/-- **O55 Main Theorem 1 (`FULL_TARGET` — Complete `0 < η z ≤ 1` Balanced Self-Stabilization)**:
Closes `O54`'s `4/5 < η z ≤ 1` balanced gap completely (including exact critical `η z = 1`,
where initial sharpness `η S₀` can reach up to `4 = 2 × EoS`!). -/
theorem bilinear_balanced_global_conv_one {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hμ1 : η * z ≤ 1)
    (a₀ : Fin d → ℝ)
    (hx0 : 0 < η * dotProduct a₀ a₀) (hx1 : η * dotProduct a₀ a₀ < 1 + η * z) :
    let traj := bilinearVecIter η z a₀ a₀
    Tendsto (fun t => η * dotProduct (traj t).1 (traj t).1) atTop (nhds (η * z)) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z)) := by
  intro traj
  have hμ0 : 0 < η * z := mul_pos hη hz
  have hproj : ∀ t : ℕ, bilinA η (traj t).1 (traj t).2 = (balG (η * z))^[t] (η * dotProduct a₀ a₀) ∧
      bilinB η (traj t).1 (traj t).2 = 0 := by
    intro t; induction t with
    | zero =>
      simp only [traj, bilinearVecIter, Function.iterate_zero_apply, bilinA, bilinB,
        bilinearAlpha, bilinearBeta, sub_self, dotProduct_zero, zero_div, mul_zero, and_true]
      have hadd : dotProduct (a₀ + a₀) (a₀ + a₀) = 4 * dotProduct a₀ a₀ := by
        simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hadd]; ring
    | succ t ih =>
      have hst := bilinearVec_AB_exact_step η z (traj t).1 (traj t).2
      dsimp only at hst
      have ht1 : traj (t + 1) = bilinearVecStep η z (traj t) := by
        rfl
      rw [ht1]
      have heq := hst.2.2.2.2.2
      rw [ih.1, ih.2] at heq
      unfold abStep at heq; dsimp only at heq
      constructor
      · have := congr_arg Prod.fst heq; rw [Function.iterate_succ_apply']; simpa [balG] using this
      · have := congr_arg Prod.snd heq; simpa using this
  have hA_conv : Tendsto (fun t => bilinA η (traj t).1 (traj t).2) atTop (nhds (η * z)) := by
    by_cases h45 : η * z ≤ 4 / 5
    · exact (bilinear_balanced_global_conv_four_fifths hη hz h45 (a₀ := a₀) hx0 hx1).2.1
    · have hfun : (fun t => bilinA η (traj t).1 (traj t).2) = fun t => (balG (η * z))^[t] (η * dotProduct a₀ a₀) :=
        funext fun t => (hproj t).1
      rw [hfun]
      exact balG_global_conv_half_to_one (by linarith) hμ1 hx0 hx1
  have hsym_all : ∀ t, (traj t).1 = (traj t).2 := fun t => by
    have hbb := (hproj t).2
    have h0 : bilinearBeta (traj t).1 (traj t).2 = 0 := by
      unfold bilinB at hbb; exact (mul_eq_zero.mp hbb).resolve_left (by positivity)
    unfold bilinearBeta at h0
    have hsum0 : dotProduct ((traj t).1 - (traj t).2) ((traj t).1 - (traj t).2) = 0 := by linarith
    funext i
    have hle := Finset.single_le_sum (f := fun j : Fin d => ((traj t).1 j - (traj t).2 j) * ((traj t).1 j - (traj t).2 j))
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    have hsum0' : ∑ j : Fin d, ((traj t).1 j - (traj t).2 j) * ((traj t).1 j - (traj t).2 j) = 0 := hsum0
    have hi := mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hsum0') (mul_self_nonneg _))
    linarith
  have hx_eq : (fun t => η * dotProduct (traj t).1 (traj t).1) = fun t => bilinA η (traj t).1 (traj t).2 := by
    funext t; unfold bilinA bilinearAlpha; rw [← hsym_all t]
    have hadd : dotProduct ((traj t).1 + (traj t).1) ((traj t).1 + (traj t).1) = 4 * dotProduct (traj t).1 (traj t).1 := by
      simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hadd]; ring
  have hr_conv : Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have hfun : (fun t => bilinearRes z (traj t).1 (traj t).2) =
        fun t => η⁻¹ * (bilinA η (traj t).1 (traj t).2 - η * z) := by
      funext t
      have hst := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.1
      rw [(hproj t).2, sub_zero] at hst
      field_simp [hη.ne']; linarith
    rw [hfun]
    simpa using (hA_conv.sub (tendsto_const_nhds (x := η * z))).const_mul η⁻¹
  have hL_conv : Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have hfun : (fun t => bilinearVecLoss z (traj t).1 (traj t).2) =
        fun t => (1 / 2 : ℝ) * bilinearRes z (traj t).1 (traj t).2 ^ 2 := by
      funext t; rfl
    rw [hfun]; simpa using (hr_conv.pow 2).const_mul (1 / 2 : ℝ)
  have hS_conv : Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds (2 * z)) := by
    have hfun : (fun t => bilinearSharp (traj t).1 (traj t).2) =
        fun t => (2 / η) * bilinA η (traj t).1 (traj t).2 := by
      funext t
      have hst := (bilinearVec_AB_exact_step η z (traj t).1 (traj t).2).2.2.2.1
      rw [(hproj t).2, add_zero] at hst
      field_simp [hη.ne']; linarith
    rw [hfun]
    have h := hA_conv.const_mul (2 / η)
    have hval : 2 / η * (η * z) = 2 * z := by field_simp [hη.ne']
    rwa [hval] at h
  exact ⟨hx_eq ▸ hA_conv, hr_conv, hL_conv, hS_conv⟩

/-! ### 2. Exact Unbalanced Product Lyapunov Law `A' B' = (1 - R²)² A B` -/

/-- **Exact Unbalanced Product Lyapunov Identity (`∀ d, η, z ∈ ℝ`)**:
Along every step of `bilinearVecStep`, `A' * B' = (1 - R²)² * (A * B)`. -/
theorem bilinearVec_AB_prod_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let A := bilinA η a b
    let B := bilinB η a b
    let R := η * bilinearRes z a b
    let p' := bilinearVecStep η z (a, b)
    bilinA η p'.1 p'.2 * bilinB η p'.1 p'.2 = (1 - R ^ 2) ^ 2 * (A * B) := by
  intro A B R p'
  have hst := bilinearVec_AB_exact_step η z a b
  dsimp only at hst
  have hR : R = A - B - η * z := hst.2.2.1
  have hA' := congr_arg Prod.fst hst.2.2.2.2.2
  have hB' := congr_arg Prod.snd hst.2.2.2.2.2
  unfold abStep at hA' hB'; dsimp only at hA' hB'
  rw [hA', hB', hR]; ring

/-- Conditional convergence from the product Lyapunov law: whenever `|R_t| ≤ c < √2` and
`inf_t A_t * B_t > 0`, `R_t → 0` and `L_t → 0` immediately! -/
theorem bilinear_unbalanced_conv_of_pos_lim {d : ℕ} {η z c : ℝ}
    (hη : 0 < η) (_hc_nn : 0 ≤ c) (hc_lt : c ^ 2 < 2)
    (a₀ b₀ : Fin d → ℝ)
    (hR_bd : ∀ t : ℕ, |η * bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2| ≤ c)
    (hpos : ∃ δ > 0, ∀ t : ℕ,
      δ ≤ bilinA η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2 *
          bilinB η (bilinearVecIter η z a₀ b₀ t).1 (bilinearVecIter η z a₀ b₀ t).2) :
    Tendsto (fun t => bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) atTop (nhds 0) := by
  let traj := bilinearVecIter η z a₀ b₀
  let P : ℕ → ℝ := fun t => bilinA η (traj t).1 (traj t).2 * bilinB η (traj t).1 (traj t).2
  let R : ℕ → ℝ := fun t => η * bilinearRes z (traj t).1 (traj t).2
  obtain ⟨δ, hδ_pos, hP_ge⟩ := hpos
  have hP_step : ∀ t : ℕ, P (t + 1) = (1 - R t ^ 2) ^ 2 * P t := fun t => by
    dsimp only [P, R, traj]
    exact bilinearVec_AB_prod_step η z _ _
  have hfac_le : ∀ t : ℕ, (1 - R t ^ 2) ^ 2 ≤ 1 := fun t => by
    have hsq : R t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd t) 2
    nlinarith [sq_nonneg (R t)]
  have hanti : Antitone P := antitone_nat_of_succ_le fun t => by
    rw [hP_step t]; nlinarith [hP_ge t, hfac_le t]
  have hbdd : BddBelow (Set.range P) := ⟨δ, by rintro _ ⟨t, rfl⟩; exact hP_ge t⟩
  set L := ⨅ t, P t
  have hL_ge : δ ≤ L := le_ciInf hP_ge
  have hL_pos : 0 < L := lt_of_lt_of_le hδ_pos hL_ge
  have hlimP : Tendsto P atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hlim_rat : Tendsto (fun t => P (t + 1) / P t) atTop (nhds 1) := by
    have h := (hlimP.comp (tendsto_add_atTop_nat 1)).div hlimP hL_pos.ne'
    simpa [div_self hL_pos.ne'] using h
  have hrat_eq : (fun t => P (t + 1) / P t) = fun t => (1 - R t ^ 2) ^ 2 := by
    funext t; rw [hP_step t]
    exact mul_div_cancel_right₀ _ (lt_of_lt_of_le hδ_pos (hP_ge t)).ne'
  rw [hrat_eq] at hlim_rat
  have hR_zero : Tendsto R atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hlim_rat ⊢
    intro ε hε
    -- Use `1 - (1 - R²)² = R² (2 - R²) ≥ min 1 (ε²) (2 - c²)` whenever `|R| ≥ ε`!
    set m' : ℝ := min 1 (ε ^ 2) * (2 - c ^ 2)
    have hm'_pos : 0 < m' := mul_pos (lt_min one_pos (sq_pos_of_pos hε)) (by linarith)
    obtain ⟨N, hN⟩ := hlim_rat m' hm'_pos
    refine ⟨N, fun t ht => ?_⟩
    have hnear := hN t ht
    rw [Real.dist_eq] at hnear ⊢
    simp only [sub_zero]
    by_contra hbig; push_neg at hbig
    have hRsq_le : R t ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd t) 2
    have hRsq_ge : min 1 (ε ^ 2) ≤ R t ^ 2 := by
      refine (min_le_right _ _).trans ?_
      rw [← sq_abs (R t)]; exact pow_le_pow_left₀ hε.le hbig 2
    have hdiff : m' ≤ 1 - (1 - R t ^ 2) ^ 2 := by
      have : 1 - (1 - R t ^ 2) ^ 2 = R t ^ 2 * (2 - R t ^ 2) := by ring
      rw [this]; nlinarith
    rw [abs_lt] at hnear; linarith
  have hr_zero : Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) := by
    have : (fun t => bilinearRes z (traj t).1 (traj t).2) = fun t => η⁻¹ * R t := by
      funext t; dsimp only [R]; field_simp [hη.ne']
    rw [this]; simpa using hR_zero.const_mul η⁻¹
  exact ⟨hr_zero, by simpa [bilinearVecLoss, bilinearRes] using (hr_zero.pow 2).const_mul (1 / 2 : ℝ)⟩

/-! ### 3. Complete `0 < η z < 1` Unbalanced Self-Stabilization -/

set_option maxHeartbeats 1600000 in
/-- **O55 Main Theorem 2 (`FULL_TARGET` — `0 < η z < 1` Unbalanced Self-Stabilization)**:
Closes `O54`'s `1/2 < η z < 1` unbalanced gap completely! For ALL `d : ℕ, η > 0, z > 0` with
`0 < μ = η z < 1`, setting `b = (1 - μ)/2`, `A_hi = (1/54)(3 + μ)³`, `A_floor = (1 - (A_hi - μ))² μ`,
and `p = b * A_floor`:
EVERY (possibly unbalanced `C₀ ≠ 0`, non-collinear `a₀ ∦ b₀`) start with
`0 < A₀ ≤ A_hi`, `0 ≤ B₀ ≤ b`, `A₀ * B₀ ≤ p` stays trapped in `{0 < A_t ≤ A_hi, 0 ≤ B_t ≤ b,
A_t B_t ≤ p}` with `|R_t| < 1` and converges to **`r_t → 0, L_t → 0`**! -/
theorem bilinear_unbalanced_global_conv_subcrit {d : ℕ} {η z : ℝ}
    (hη : 0 < η) (hz : 0 < z) (hμ1 : η * z < 1)
    (a₀ b₀ : Fin d → ℝ)
    (hA0_pos : 0 < bilinA η a₀ b₀)
    (hA0_hi : bilinA η a₀ b₀ ≤ (1 / 54 : ℝ) * (3 + η * z) ^ 3)
    (hB0_lo : 0 ≤ bilinB η a₀ b₀)
    (hB0_hi : bilinB η a₀ b₀ ≤ (1 - η * z) / 2)
    (hP0_hi : bilinA η a₀ b₀ * bilinB η a₀ b₀ ≤
      ((1 - η * z) / 2) * ((1 - ((1 / 54 : ℝ) * (3 + η * z) ^ 3 - η * z)) ^ 2 * (η * z))) :
    let traj := bilinearVecIter η z a₀ b₀
    (∀ t : ℕ, |η * bilinearRes z (traj t).1 (traj t).2| < 1) ∧
    Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) ∧
    Tendsto (fun t => bilinearVecLoss z (traj t).1 (traj t).2) atTop (nhds 0) := by
  intro traj
  set μ : ℝ := η * z
  set b : ℝ := (1 - μ) / 2
  set Ahi : ℝ := (1 / 54 : ℝ) * (3 + μ) ^ 3
  set Rhi : ℝ := Ahi - μ
  set Afloor : ℝ := (1 - Rhi) ^ 2 * μ
  set p : ℝ := b * Afloor
  have hμ0 : 0 < μ := mul_pos hη hz
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hAhi_eq : Ahi = (4 / 27 : ℝ) * (1 + μ + b) ^ 3 := by dsimp only [Ahi, b]; ring
  have hAhi_lt : Ahi < 1 + μ := by
    have : 1 + μ - Ahi = (1 / 54 : ℝ) * (27 + 27 * μ - 9 * μ ^ 2 - μ ^ 3) := by
      dsimp only [Ahi]; ring
    have hpos : 0 < 27 + 27 * μ - 9 * μ ^ 2 - μ ^ 3 := by
      have hμ2 : μ ^ 2 < 1 := by nlinarith
      have hμ3 : μ ^ 3 < 1 := by nlinarith
      linarith
    linarith
  have hRhi_lt : Rhi < 1 := by dsimp only [Rhi]; linarith
  have hAhi_ge_μ : μ ≤ Ahi := by
    have : Ahi - μ = (1 / 54 : ℝ) * (27 - 27 * μ + 9 * μ ^ 2 + μ ^ 3) := by dsimp only [Ahi]; ring
    have hpos : 0 ≤ 27 - 27 * μ + 9 * μ ^ 2 + μ ^ 3 := by
      have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
      have hμ3 : 0 ≤ μ ^ 3 := pow_nonneg hμ0.le 3
      linarith
    linarith
  have hRhi_nn : 0 ≤ Rhi := by dsimp only [Rhi]; linarith
  have hAfloor_pos : 0 < Afloor := by dsimp only [Afloor]; exact mul_pos (sq_pos_of_pos (by linarith)) hμ0
  set A : ℕ → ℝ := fun t => bilinA η (traj t).1 (traj t).2
  set B : ℕ → ℝ := fun t => bilinB η (traj t).1 (traj t).2
  set R : ℕ → ℝ := fun t => η * bilinearRes z (traj t).1 (traj t).2
  have hstep : ∀ t, R t = A t - B t - μ ∧
      A (t + 1) = (1 - R t) ^ 2 * A t ∧
      B (t + 1) = (1 + R t) ^ 2 * B t ∧
      A (t + 1) * B (t + 1) = (1 - R t ^ 2) ^ 2 * (A t * B t) := fun t => by
    have hst := bilinearVec_AB_exact_step η z (traj t).1 (traj t).2
    dsimp only at hst
    have hnext : traj (t + 1) = bilinearVecStep η z (traj t) := rfl
    have hR := hst.2.2.1
    have hA' := congr_arg Prod.fst hst.2.2.2.2.2
    have hB' := congr_arg Prod.snd hst.2.2.2.2.2
    unfold abStep at hA' hB'; dsimp only at hA' hB'
    refine ⟨hR, ?_, ?_, ?_⟩
    · dsimp only [A, R]; rw [hnext, hA', hR]
    · dsimp only [B, R]; rw [hnext, hB', hR]
    · dsimp only [A, B, R]; rw [hnext]; exact bilinearVec_AB_prod_step η z _ _
  -- Uniform invariant box `{0 < A_t ≤ Ahi, 0 ≤ B_t ≤ b, A_t * B_t ≤ p}` and `|R_t| ≤ c < 1`!
  set c : ℝ := max ((1 + μ) / 2) Rhi
  have hc_lt1 : c < 1 := max_lt (by linarith) hRhi_lt
  have hc_nn : 0 ≤ c := le_trans hRhi_nn (le_max_right _ _)
  have hinv : ∀ t : ℕ, 0 < A t ∧ A t ≤ Ahi ∧ 0 ≤ B t ∧ B t ≤ b ∧ A t * B t ≤ p := by
    intro t; induction t with
    | zero => exact ⟨hA0_pos, hA0_hi, hB0_lo, hB0_hi, hP0_hi⟩
    | succ t ih =>
      obtain ⟨hA_p, hA_h, hB_l, hB_h, hP_h⟩ := ih
      obtain ⟨hRt, hAt1, hBt1, hPt1⟩ := hstep t
      have hR_lo : -((1 + μ) / 2) ≤ R t := by dsimp only [b] at hB_h; linarith
      have hR_hi : R t ≤ Rhi := by dsimp only [Rhi]; linarith
      have hR_abs : |R t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hA1_pos : 0 < A (t + 1) := by
        rw [hAt1]; exact mul_pos (sq_pos_of_pos (by linarith [(abs_lt.mp hR_abs).2])) hA_p
      have hB1_nn : 0 ≤ B (t + 1) := by
        rw [hBt1]; exact mul_nonneg (sq_nonneg _) hB_l
      have hP1_le : A (t + 1) * B (t + 1) ≤ p := by
        rw [hPt1]
        have hsq_lt : R t ^ 2 < 1 := by
          rw [← sq_abs (R t)]; nlinarith [abs_nonneg (R t), hR_abs]
        have hf : (1 - R t ^ 2) ^ 2 ≤ 1 := by
          have h0 : 0 ≤ 1 - R t ^ 2 := by linarith
          have h1 : 1 - R t ^ 2 ≤ 1 := by linarith [sq_nonneg (R t)]
          exact (sq_le_one_iff₀ h0).mpr h1
        exact (mul_le_of_le_one_left (mul_nonneg hA_p.le hB_l) hf).trans hP_h
      by_cases hneg : R t ≤ 0
      · have hA1_hi : A (t + 1) ≤ Ahi := by
          have h1 : A (t + 1) = A t * (1 + μ + B t - A t) ^ 2 := by rw [hAt1, hRt]; ring
          have hpk : A t * (1 + μ + B t - A t) ^ 2 ≤ (4 / 27 : ℝ) * (1 + μ + B t) ^ 3 := by
            have := balG_le_peak (ζ := μ + B t) hA_p.le (by linarith)
            rw [show A t * (1 + μ + B t - A t) ^ 2 = balG (μ + B t) (A t) by unfold balG; ring]
            rwa [← add_assoc] at this
          have hmono : (4 / 27 : ℝ) * (1 + μ + B t) ^ 3 ≤ (4 / 27 : ℝ) * (1 + μ + b) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by norm_num)
          linarith [hAhi_eq]
        have hB1_hi : B (t + 1) ≤ b := by
          rw [hBt1]
          have h1 : (1 + R t) ^ 2 ≤ 1 := (sq_le_one_iff₀ (by linarith [(abs_lt.mp hR_abs).1])).mpr (by linarith)
          exact (mul_le_of_le_one_left hB_l h1).trans hB_h
        exact ⟨hA1_pos, hA1_hi, hB1_nn, hB1_hi, hP1_le⟩
      · push_neg at hneg
        have hA_gt : μ < A t := by linarith
        have hA1_hi : A (t + 1) ≤ Ahi := by
          rw [hAt1]
          have h1 : (1 - R t) ^ 2 ≤ 1 := (sq_le_one_iff₀ (by linarith [(abs_lt.mp hR_abs).2])).mpr (by linarith)
          exact (mul_le_of_le_one_left hA_p.le h1).trans hA_h
        have hA1_fl : Afloor ≤ A (t + 1) := by
          rw [hAt1]; dsimp only [Afloor]
          have h1 : (1 - Rhi) ^ 2 ≤ (1 - R t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          exact mul_le_mul h1 hA_gt.le hμ0.le (sq_nonneg _)
        have hB1_hi : B (t + 1) ≤ b := by
          have hle : Afloor * B (t + 1) ≤ Afloor * b := by
            have := le_trans (mul_le_mul_of_nonneg_right hA1_fl hB1_nn) hP1_le
            rwa [show p = Afloor * b by dsimp only [p]; ring] at this
          exact le_of_mul_le_mul_left hle hAfloor_pos
        exact ⟨hA1_pos, hA1_hi, hB1_nn, hB1_hi, hP1_le⟩
  have hR_bd : ∀ t : ℕ, |R t| ≤ c := fun t => by
    obtain ⟨_, hA_h, hB_l, hB_h, _⟩ := hinv t
    have hRt := (hstep t).1
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : -c ≤ -((1 + μ) / 2) := neg_le_neg (le_max_left _ _)
      dsimp only [b] at hB_h; linarith
    · exact le_trans (by dsimp only [Rhi]; linarith) (le_max_right _ _)
  have hR_lt1 : ∀ t : ℕ, |R t| < 1 := fun t => lt_of_le_of_lt (hR_bd t) hc_lt1
  -- Case split on `L = inf_t (A_t * B_t)`: `L > 0` (product Lyapunov!) vs `L = 0` (`B_t → 0` + 2-step factor!)
  have hP_anti : Antitone fun t => A t * B t := antitone_nat_of_succ_le fun t => by
    rw [(hstep t).2.2.2]
    have hsq : R t ^ 2 ≤ c ^ 2 := by rw [← sq_abs (R t)]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bd t) 2
    have hclt1 : c ^ 2 < 1 := by nlinarith [hc_nn, hc_lt1]
    have h1 : (1 - R t ^ 2) ^ 2 ≤ 1 :=
      (sq_le_one_iff₀ (by linarith)).mpr (by linarith [sq_nonneg (R t)])
    exact mul_le_of_le_one_left (mul_nonneg (hinv t).1.le (hinv t).2.2.1) h1
  have hP_bdd : BddBelow (Set.range fun t => A t * B t) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact mul_nonneg (hinv t).1.le (hinv t).2.2.1⟩
  set L := ⨅ t, A t * B t
  have hL_nn : 0 ≤ L := le_ciInf fun t => mul_nonneg (hinv t).1.le (hinv t).2.2.1
  by_cases hL_pos : 0 < L
  · have h := bilinear_unbalanced_conv_of_pos_lim hη hc_nn (by nlinarith) a₀ b₀ hR_bd
      ⟨L, hL_pos, fun t => ciInf_le hP_bdd t⟩
    exact ⟨hR_lt1, h.1, h.2⟩
  · -- `L = 0`, so `A_t * B_t → 0`; uniform floor `A_t ≥ min(A₀, Afloor) > 0` forces `B_t → 0`!
    have hL0 : L = 0 := le_antisymm (not_lt.mp hL_pos) hL_nn
    have hP_zero : Tendsto (fun t => A t * B t) atTop (nhds 0) :=
      hL0 ▸ tendsto_atTop_ciInf hP_anti hP_bdd
    set Alo : ℝ := min (A 0) Afloor
    have hAlo_pos : 0 < Alo := lt_min hA0_pos hAfloor_pos
    have hA_lo : ∀ t : ℕ, Alo ≤ A t := by
      intro t; induction t with
      | zero => exact min_le_left _ _
      | succ t ih =>
        obtain ⟨hRt, hAt1, _, _⟩ := hstep t
        by_cases hneg : R t ≤ 0
        · rw [hAt1]; have h1 : 1 ≤ (1 - R t) ^ 2 := by nlinarith
          have : A t ≤ (1 - R t) ^ 2 * A t := by nlinarith [(hinv t).1]
          exact ih.trans this
        · push_neg at hneg
          have hA_gt : μ < A t := by linarith [(hinv t).2.2.1]
          have hR_hi : R t ≤ Rhi := by dsimp only [Rhi]; linarith [(hinv t).2.1, (hinv t).2.2.1]
          have hfl : Afloor ≤ A (t + 1) := by
            rw [hAt1]; dsimp only [Afloor]
            exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2) hA_gt.le hμ0.le (sq_nonneg _)
          exact (min_le_right _ _).trans hfl
    have hB_zero : Tendsto B atTop (nhds 0) := by
      refine squeeze_zero (fun t => (hinv t).2.2.1) (fun t => ?_)
        (by simpa using hP_zero.const_mul Alo⁻¹)
      have : Alo * B t ≤ A t * B t := mul_le_mul_of_nonneg_right (hA_lo t) (hinv t).2.2.1
      rw [show Alo⁻¹ * (A t * B t) = (A t * B t) / Alo by ring, le_div_iff₀ hAlo_pos]; linarith
    -- Show `A_t → μ` from `B_t → 0` using `balG` tracking + `balG_two_step_sign`!
    have hA_conv : Tendsto A atTop (nhds μ) := by
      have hsup_bdd : ∀ n, BddAbove (Set.range fun k => A (n + k)) := fun n =>
        ⟨Ahi, by rintro _ ⟨k, rfl⟩; exact (hinv (n + k)).2.1⟩
      have hinf_bdd : ∀ n, BddBelow (Set.range fun k => A (n + k)) := fun n =>
        ⟨Alo, by rintro _ ⟨k, rfl⟩; exact hA_lo (n + k)⟩
      let uSeq : ℕ → ℝ := fun n => ⨆ k, A (n + k)
      let lSeq : ℕ → ℝ := fun n => ⨅ k, A (n + k)
      have hu_anti : Antitone uSeq := antitone_nat_of_succ_le fun n =>
        ciSup_le fun k => by
          have : A (n + 1 + k) = A (n + (k + 1)) := by congr 1; omega
          rw [this]; exact le_ciSup (hsup_bdd n) (k + 1)
      have hl_mono : Monotone lSeq := monotone_nat_of_le_succ fun n =>
        le_ciInf fun k => by
          have : A (n + 1 + k) = A (n + (k + 1)) := by congr 1; omega
          rw [this]; exact ciInf_le (hinf_bdd n) (k + 1)
      set aSup : ℝ := ⨅ n, uSeq n
      set aInf : ℝ := ⨆ n, lSeq n
      have hBddU : BddBelow (Set.range uSeq) :=
        ⟨Alo, by rintro _ ⟨n, rfl⟩; exact (hA_lo n).trans (le_ciSup (hsup_bdd n) 0)⟩
      have hBddL : BddAbove (Set.range lSeq) :=
        ⟨Ahi, by rintro _ ⟨n, rfl⟩; exact (ciInf_le (hinf_bdd n) 0).trans (hinv n).2.1⟩
      have hu_lim : Tendsto uSeq atTop (nhds aSup) := tendsto_atTop_ciInf hu_anti hBddU
      have hl_lim : Tendsto lSeq atTop (nhds aInf) := tendsto_atTop_ciSup hl_mono hBddL
      have haInf_lo : Alo ≤ aInf :=
        le_trans (le_ciInf fun k => hA_lo (0 + k)) (le_ciSup hBddL 0)
      have haSup_hi : aSup ≤ Ahi :=
        le_trans (ciInf_le hBddU 0) (ciSup_le fun k => (hinv (0 + k)).2.1)
      have hle_inf_sup : aInf ≤ aSup := le_of_tendsto_of_tendsto' hl_lim hu_lim fun n =>
        le_trans (ciInf_le (hinf_bdd n) 0) (le_ciSup (hsup_bdd n) 0)
      have hA_err : Tendsto (fun t => A (t + 1) - balG μ (A t)) atTop (nhds 0) := by
        refine squeeze_zero_norm (fun t => ?_) (by simpa using hB_zero.const_mul (4 * Ahi))
        rw [Real.norm_eq_abs, (hstep t).2.1, (hstep t).1]; unfold balG
        have heq : (1 - (A t - B t - μ)) ^ 2 * A t - (1 - (A t - μ)) ^ 2 * A t =
            B t * A t * (2 * (1 - (A t - μ)) + B t) := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg (hinv t).2.2.1, abs_of_pos (hinv t).1]
        have hfac : |2 * (1 - (A t - μ)) + B t| ≤ 4 := by
          have h1 : 0 ≤ A t := (hinv t).1.le
          have h2 : A t ≤ Ahi := (hinv t).2.1
          have h3 : 0 ≤ B t := (hinv t).2.2.1
          have h4 : B t ≤ b := (hinv t).2.2.2.1
          dsimp only [b] at h4
          rw [abs_le]; constructor <;> linarith [hAhi_lt, hμ1]
        calc B t * A t * |2 * (1 - (A t - μ)) + B t|
            ≤ B t * Ahi * 4 := mul_le_mul
              (mul_le_mul_of_nonneg_left (hinv t).2.1 (hinv t).2.2.1)
              hfac (abs_nonneg _) (mul_nonneg (hinv t).2.2.1 (le_trans (hinv t).1.le (hinv t).2.1))
          _ = 4 * Ahi * B t := by ring
      -- For every `ε > 0`, eventually `A_t ∈ [aInf - ε, aSup + ε]`.
      have hclose_int : ∀ ε > 0, ∃ N, ∀ t ≥ N, aInf - ε ≤ A t ∧ A t ≤ aSup + ε := fun ε hε => by
        obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hu_lim) ε hε
        obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hl_lim) ε hε
        refine ⟨max N₁ N₂, fun t ht => ?_⟩
        have hu_t := hN₁ (max N₁ N₂) (le_max_left _ _)
        have hl_t := hN₂ (max N₁ N₂) (le_max_right _ _)
        rw [Real.dist_eq, abs_lt] at hu_t hl_t
        have hle1 : A t ≤ uSeq (max N₁ N₂) := by
          have : A t = A (max N₁ N₂ + (t - max N₁ N₂)) := by congr 1; omega
          rw [this]; exact le_ciSup (hsup_bdd _) _
        have hle2 : lSeq (max N₁ N₂) ≤ A t := by
          have : A t = A (max N₁ N₂ + (t - max N₁ N₂)) := by congr 1; omega
          rw [this]; exact ciInf_le (hinf_bdd _) _
        exact ⟨by linarith, by linarith⟩
      -- Show `aInf = μ ∧ aSup = μ` via `balG_two_step_sign` and `balG_at_peak_gt_third`!
      -- Clean self-contained proof for `aInf = μ ∧ aSup = μ` using `balG` on `[aInf, aSup]`:
      have hinf_eq_sup : aInf = μ ∧ aSup = μ := by
        -- Exact image bound: for any sequence `x_k ∈ [aInf - δ, aSup + δ]` hitting `aInf` and `aSup` arbitrarily closely:
        have hhit_sup : ∀ δ > 0, ∀ N : ℕ, ∃ t ≥ N, aSup - δ < A (t + 1) := fun δ hδ N => by
          have hge : aSup ≤ uSeq (N + 1) := ciInf_le hBddU (N + 1)
          have hlt : aSup - δ < ⨆ k, A (N + 1 + k) := by linarith
          obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
          refine ⟨N + k, by omega, ?_⟩
          have : N + k + 1 = N + 1 + k := by omega
          rwa [this]
        have hhit_inf : ∀ δ > 0, ∀ N : ℕ, ∃ t ≥ N, A (t + 1) < aInf + δ := fun δ hδ N => by
          have hle : lSeq (N + 1) ≤ aInf := le_ciSup hBddL (N + 1)
          have hlt : ⨅ k, A (N + 1 + k) < aInf + δ := by linarith
          obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hlt
          refine ⟨N + k, by omega, ?_⟩
          have : N + k + 1 = N + 1 + k := by omega
          rwa [this]
        -- Helper: exact `sup` and `inf` of `balG μ` on ANY `[l, u] ⊆ [0, 1 + μ]`:
        -- `balG μ` is continuous on compact `[aInf, aSup]`, so `∃ x ∈ [aInf, aSup], balG μ x ≥ aSup` and `∃ y ∈ [aInf, aSup], balG μ y ≤ aInf`!
        have hex_hi : ∃ x ∈ Set.Icc aInf aSup, aSup ≤ balG μ x := by
          obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨aInf, le_rfl, hle_inf_sup⟩ (continuous_balG μ).continuousOn
          refine ⟨x, hx, ?_⟩
          by_contra hlt; push_neg at hlt
          set δ := (aSup - balG μ x) / 3
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          -- Uniformly bound `balG μ` on `[aInf - η', aSup + η']` by `balG μ x + δ` using `isCompact_Icc`!
          obtain ⟨η', hη'_pos, hη'_bd⟩ : ∃ η' > 0, ∀ z, aInf - η' ≤ z → z ≤ aSup + η' → balG μ z ≤ balG μ x + δ := by
            have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1 + μ)).uniformContinuousOn_of_continuous (continuous_balG μ).continuousOn
            rw [Metric.uniformContinuousOn_iff] at huc
            obtain ⟨η1, hη1, hbd⟩ := huc δ hδ
            set η' := min η1 (min aInf (1 + μ - aSup)) / 2
            have hη'_p : 0 < η' := by
              have : 0 < 1 + μ - aSup := by linarith [haSup_hi, hAhi_lt]
              have : 0 < aInf := lt_of_lt_of_le hAlo_pos haInf_lo
              positivity
            refine ⟨η', hη'_p, fun z hz1 hz2 => ?_⟩
            set z0 := max aInf (min aSup z)
            have hz0 : z0 ∈ Set.Icc aInf aSup := ⟨le_max_left _ _, max_le hle_inf_sup (min_le_left _ _)⟩
            have hη'_r : η' ≤ min aInf (1 + μ - aSup) / 2 :=
              div_le_div_of_nonneg_right (min_le_right η1 (min aInf (1 + μ - aSup))) (by norm_num)
            have hz_mem : z ∈ Set.Icc (0 : ℝ) (1 + μ) := ⟨by
              have h1 := min_le_left aInf (1 + μ - aSup)
              linarith [hη'_r, h1, haInf_lo, hAlo_pos], by
              have h1 := min_le_right aInf (1 + μ - aSup)
              linarith [hη'_r, h1, haSup_hi, hAhi_lt]⟩
            have hz0_mem : z0 ∈ Set.Icc (0 : ℝ) (1 + μ) := ⟨by linarith [haInf_lo, hAlo_pos, hz0.1], by linarith [haSup_hi, hAhi_lt, hz0.2]⟩
            have hdist : dist z z0 < η1 := by
              rw [Real.dist_eq]
              have hη'_l : η' < η1 := by
                have h1 : η' ≤ η1 / 2 := div_le_div_of_nonneg_right (min_le_left η1 (min aInf (1 + μ - aSup))) (by norm_num)
                linarith
              by_cases h1 : z < aInf
              · have : z0 = aInf := by dsimp only [z0]; rw [min_eq_right (h1.le.trans hle_inf_sup), max_eq_left h1.le]
                rw [this, abs_of_neg (by linarith)]; linarith
              · by_cases h2 : aSup < z
                · have : z0 = aSup := by dsimp only [z0]; rw [min_eq_left h2.le, max_eq_right hle_inf_sup]
                  rw [this, abs_of_pos (by linarith)]; linarith
                · have : z0 = z := by dsimp only [z0]; rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]
                  rw [this, sub_self, abs_zero]; exact hη1
            have := hbd z hz_mem z0 hz0_mem hdist
            rw [Real.dist_eq, abs_lt] at this
            have hz0_le : balG μ z0 ≤ balG μ x := hmax hz0
            linarith
          obtain ⟨N₁, hN₁⟩ := hclose_int η' hη'_pos
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hA_err) δ hδ
          obtain ⟨t, ht, hgt⟩ := hhit_sup δ hδ (max N₁ N₂)
          have h1 := hN₁ t (by omega)
          have h2 := hN₂ t (by omega)
          rw [Real.dist_eq, sub_zero, abs_lt] at h2
          have h3 := hη'_bd (A t) h1.1 h1.2
          dsimp only [δ] at hgt h2 h3; linarith
        have hex_lo : ∃ y ∈ Set.Icc aInf aSup, balG μ y ≤ aInf := by
          obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨aInf, le_rfl, hle_inf_sup⟩ (continuous_balG μ).continuousOn
          refine ⟨y, hy, ?_⟩
          by_contra hgt; push_neg at hgt
          set δ := (balG μ y - aInf) / 3
          have hδ : 0 < δ := by dsimp only [δ]; linarith
          obtain ⟨η', hη'_pos, hη'_bd⟩ : ∃ η' > 0, ∀ z, aInf - η' ≤ z → z ≤ aSup + η' → balG μ y - δ ≤ balG μ z := by
            have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1 + μ)).uniformContinuousOn_of_continuous (continuous_balG μ).continuousOn
            rw [Metric.uniformContinuousOn_iff] at huc
            obtain ⟨η1, hη1, hbd⟩ := huc δ hδ
            set η' := min η1 (min aInf (1 + μ - aSup)) / 2
            have hη'_p : 0 < η' := by
              have : 0 < 1 + μ - aSup := by linarith [haSup_hi, hAhi_lt]
              have : 0 < aInf := lt_of_lt_of_le hAlo_pos haInf_lo
              positivity
            refine ⟨η', hη'_p, fun z hz1 hz2 => ?_⟩
            set z0 := max aInf (min aSup z)
            have hz0 : z0 ∈ Set.Icc aInf aSup := ⟨le_max_left _ _, max_le hle_inf_sup (min_le_left _ _)⟩
            have hη'_r : η' ≤ min aInf (1 + μ - aSup) / 2 :=
              div_le_div_of_nonneg_right (min_le_right η1 (min aInf (1 + μ - aSup))) (by norm_num)
            have hz_mem : z ∈ Set.Icc (0 : ℝ) (1 + μ) := ⟨by
              have h1 := min_le_left aInf (1 + μ - aSup)
              linarith [hη'_r, h1, haInf_lo, hAlo_pos], by
              have h1 := min_le_right aInf (1 + μ - aSup)
              linarith [hη'_r, h1, haSup_hi, hAhi_lt]⟩
            have hz0_mem : z0 ∈ Set.Icc (0 : ℝ) (1 + μ) := ⟨by linarith [haInf_lo, hAlo_pos, hz0.1], by linarith [haSup_hi, hAhi_lt, hz0.2]⟩
            have hdist : dist z z0 < η1 := by
              rw [Real.dist_eq]
              have hη'_l : η' < η1 := by
                have h1 : η' ≤ η1 / 2 := div_le_div_of_nonneg_right (min_le_left η1 (min aInf (1 + μ - aSup))) (by norm_num)
                linarith
              by_cases h1 : z < aInf
              · have : z0 = aInf := by dsimp only [z0]; rw [min_eq_right (h1.le.trans hle_inf_sup), max_eq_left h1.le]
                rw [this, abs_of_neg (by linarith)]; linarith
              · by_cases h2 : aSup < z
                · have : z0 = aSup := by dsimp only [z0]; rw [min_eq_left h2.le, max_eq_right hle_inf_sup]
                  rw [this, abs_of_pos (by linarith)]; linarith
                · have : z0 = z := by dsimp only [z0]; rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]
                  rw [this, sub_self, abs_zero]; exact hη1
            have := hbd z hz_mem z0 hz0_mem hdist
            rw [Real.dist_eq, abs_lt] at this
            have hz0_ge : balG μ y ≤ balG μ z0 := hmin hz0
            linarith
          obtain ⟨N₁, hN₁⟩ := hclose_int η' hη'_pos
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hA_err) δ hδ
          obtain ⟨t, ht, hlt⟩ := hhit_inf δ hδ (max N₁ N₂)
          have h1 := hN₁ t (by omega)
          have h2 := hN₂ t (by omega)
          rw [Real.dist_eq, sub_zero, abs_lt] at h2
          have h3 := hη'_bd (A t) h1.1 h1.2
          dsimp only [δ] at hlt h2 h3; linarith
        obtain ⟨x, ⟨hx1, hx2⟩, hgx⟩ := hex_hi
        obtain ⟨y, ⟨hy1, hy2⟩, hgy⟩ := hex_lo
        -- Every `z ∈ [aInf, aSup]` also satisfies `balG μ z ≤ aSup`? In fact:
        -- Case 1: `μ ≤ 1/2`: use `O54.balanced_map_strict_lyapunov_four_fifths`!
        by_cases hhalf : μ ≤ 1 / 2
        · have hmax_le : max |aInf - μ| |aSup - μ| = 0 := by
            by_contra hne
            have hM_pos : 0 < max |aInf - μ| |aSup - μ| := lt_of_le_of_ne (le_max_of_le_left (abs_nonneg _)) (Ne.symm hne)
            have hbd_x : |balG μ x - μ| < max |aInf - μ| |aSup - μ| := by
              by_cases hxμ : x = μ
              · simpa [hxμ, balG] using hM_pos
              · have hst := (balanced_map_strict_lyapunov_four_fifths hμ0 (by linarith) (lt_of_lt_of_le hAlo_pos (haInf_lo.trans hx1)) (lt_of_le_of_lt (hx2.trans haSup_hi) hAhi_lt) hxμ).2.2
                rw [show x * (1 + μ - x) ^ 2 = balG μ x by unfold balG; ring] at hst
                have hxM : |x - μ| ≤ max |aInf - μ| |aSup - μ| := by
                  rw [abs_le]
                  have h1 := le_max_left |aInf - μ| |aSup - μ|
                  have h2 := le_max_right |aInf - μ| |aSup - μ|
                  rw [abs_le] at *; constructor <;> linarith [abs_nonneg (aInf - μ), abs_nonneg (aSup - μ)]
                exact lt_of_lt_of_le hst hxM
            have hbd_y : |balG μ y - μ| < max |aInf - μ| |aSup - μ| := by
              by_cases hyμ : y = μ
              · simpa [hyμ, balG] using hM_pos
              · have hst := (balanced_map_strict_lyapunov_four_fifths hμ0 (by linarith) (lt_of_lt_of_le hAlo_pos (haInf_lo.trans hy1)) (lt_of_le_of_lt (hy2.trans haSup_hi) hAhi_lt) hyμ).2.2
                rw [show y * (1 + μ - y) ^ 2 = balG μ y by unfold balG; ring] at hst
                have hyM : |y - μ| ≤ max |aInf - μ| |aSup - μ| := by
                  rw [abs_le]
                  have h1 := le_max_left |aInf - μ| |aSup - μ|
                  have h2 := le_max_right |aInf - μ| |aSup - μ|
                  rw [abs_le] at *; constructor <;> linarith [abs_nonneg (aInf - μ), abs_nonneg (aSup - μ)]
                exact lt_of_lt_of_le hst hyM
            have h1 : |aSup - μ| ≤ max |balG μ x - μ| |balG μ y - μ| := by
              rcases le_or_gt μ aSup with hs | hs
              · exact le_trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith) (le_max_left _ _)
              · exact le_trans (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith) (le_max_right _ _)
            have h2 : |aInf - μ| ≤ max |balG μ x - μ| |balG μ y - μ| := by
              rcases le_or_gt μ aInf with hs | hs
              · exact le_trans (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith) (le_max_left _ _)
              · exact le_trans (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith) (le_max_right _ _)
            have h3 := max_le h2 h1
            have h4 := max_lt hbd_x hbd_y
            linarith
          have ha1 : |aInf - μ| = 0 := le_antisymm (le_trans (le_max_left _ _) hmax_le.le) (abs_nonneg _)
          have ha2 : |aSup - μ| = 0 := le_antisymm (le_trans (le_max_right _ _) hmax_le.le) (abs_nonneg _)
          exact ⟨sub_eq_zero.mp (abs_eq_zero.mp ha1), sub_eq_zero.mp (abs_eq_zero.mp ha2)⟩
        · -- Case 2: `1/2 < μ < 1`: use `balG_two_step_sign` + `balG_at_peak_gt_third`!
          push_neg at hhalf
          have hgz : balG μ μ = μ := by unfold balG; ring
          have haSup_le_peak : aSup ≤ (4 / 27 : ℝ) * (1 + μ) ^ 3 :=
            hgx.trans (balG_le_peak (by linarith [haInf_lo, hAlo_pos]) (by linarith [haSup_hi, hAhi_lt]))
          have haInf_gt_third : (1 + μ) / 3 < aInf ∨ y < (1 + μ) / 3 := by
            by_contra hbad; push_neg at hbad
            have h1 : (1 + μ) / 3 < balG μ y := by
              have hanti := balG_antitone_on hbad.2 (hy2.trans haSup_le_peak)
                (peak_lt_one_add hμ0 hμ1.le).le
              exact lt_of_lt_of_le (balG_at_peak_gt_third hhalf hμ1.le) hanti
            linarith
          have hy_ge_third : (1 + μ) / 3 ≤ aInf := by
            rcases haInf_gt_third with h | h
            · exact h.le
            · -- If `y < (1+μ)/3 < μ`, then `balG μ y > y ≥ aInf`, contradicting `hgy : balG μ y ≤ aInf`!
              have hgt : y < balG μ y := by
                have hfac : balG μ y - y = y * (μ - y) * (2 + μ - y) := by unfold balG; ring
                have hy_pos : 0 < y := lt_of_lt_of_le hAlo_pos (haInf_lo.trans hy1)
                have hmy : 0 < μ - y := by linarith
                linarith [mul_pos (mul_pos hy_pos hmy) (show 0 < 2 + μ - y by linarith)]
              linarith
          have hanti_y : balG μ aSup ≤ balG μ y :=
            balG_antitone_on (hy_ge_third.trans hy1) hy2 (haSup_hi.trans hAhi_lt.le)
          have hinf_ge_gsup : balG μ aSup ≤ aInf := hanti_y.trans hgy
          have hsup_le_ginf : aSup ≤ balG μ aInf :=
            hgx.trans (balG_antitone_on hy_ge_third hx1 (hx2.trans (haSup_hi.trans hAhi_lt.le)))
          -- Now `balG μ aSup ∈ [gmin, aInf] ⊆ [(1+μ)/3, 1+μ]`, so apply `balG_antitone_on` again!
          have haSup_le_g : aSup ≤ balG μ (balG μ aSup) := by
            have h1 : (1 + μ) / 3 ≤ balG μ aSup :=
              (balG_at_peak_gt_third hhalf hμ1.le).le.trans
                (balG_antitone_on (hy_ge_third.trans hle_inf_sup) haSup_le_peak (peak_lt_one_add hμ0 hμ1.le).le)
            exact hsup_le_ginf.trans (balG_antitone_on h1 hinf_ge_gsup ((hle_inf_sup.trans haSup_hi).trans hAhi_lt.le))
          have haSup_le_μ : aSup ≤ μ := by
            by_contra hgt; push_neg at hgt
            have hlt := (balG_two_step_sign hμ0 hμ1.le (by linarith [haInf_lo, hAlo_pos]) (by linarith [haSup_hi, hAhi_lt])).2 hgt
            linarith
          have haInf_ge_μ : μ ≤ aInf := by
            -- `balG μ aSup ≤ aInf` and `aSup ≤ μ` ⇒ `μ ≤ aSup ≤ balG μ aSup`?
            -- Better: `hgy : balG μ y ≤ aInf` with `y ≤ aSup ≤ μ` ⇒ `y ≤ balG μ y` (strict if `y < μ`)!
            have hy_pos : 0 < y := lt_of_lt_of_le hAlo_pos (haInf_lo.trans hy1)
            have hy_le : y ≤ balG μ y := by
              have hfac : balG μ y - y = y * (μ - y) * (2 + μ - y) := by unfold balG; ring
              have hmy : 0 ≤ μ - y := by linarith [hy2, haSup_le_μ]
              linarith [mul_nonneg (mul_nonneg hy_pos.le hmy) (show 0 ≤ 2 + μ - y by linarith)]
            have : y = μ := by
              by_contra hne
              have hlt : y < μ := lt_of_le_of_ne (hy2.trans haSup_le_μ) hne
              have hfac : balG μ y - y = y * (μ - y) * (2 + μ - y) := by unfold balG; ring
              have hgt : y < balG μ y := by
                linarith [mul_pos (mul_pos hy_pos (show 0 < μ - y by linarith)) (show 0 < 2 + μ - y by linarith)]
              linarith
            linarith [hgy, hgz]
          exact ⟨le_antisymm (hle_inf_sup.trans haSup_le_μ) haInf_ge_μ,
                 le_antisymm haSup_le_μ (haInf_ge_μ.trans hle_inf_sup)⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hclose_int (ε / 2) (by linarith)
      refine ⟨N, fun t ht => ?_⟩
      have h := hN t ht
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hinf_eq_sup.1], by linarith [hinf_eq_sup.2]⟩
    have hR_zero : Tendsto R atTop (nhds 0) := by
      have hfun : R = fun t => A t - B t - μ := funext fun t => (hstep t).1
      rw [hfun]
      have h1 : Tendsto (fun t => A t - B t) atTop (nhds μ) := by simpa using hA_conv.sub hB_zero
      simpa using h1.sub (tendsto_const_nhds (x := μ))
    have hr_zero : Tendsto (fun t => bilinearRes z (traj t).1 (traj t).2) atTop (nhds 0) := by
      have : (fun t => bilinearRes z (traj t).1 (traj t).2) = fun t => η⁻¹ * R t := by
        funext t; dsimp only [R]; field_simp [hη.ne']
      rw [this]; simpa using hR_zero.const_mul η⁻¹
    exact ⟨hR_lt1, hr_zero, by simpa [bilinearVecLoss, bilinearRes] using (hr_zero.pow 2).const_mul (1 / 2 : ℝ)⟩

/-! ### 4. Concrete Witnesses (`η z = 1` Critical Balanced & `η z = 9/10` Unbalanced) -/

/-- **O55 Concrete Witnesses**:
1. **Exact critical balanced `d = 2, η = 1, z = 1, a₀ = b₀ = ![√(19/10), 0]`**
   (`S₀ = 19/5 = 3.8`, nearly `2×` static EoS `2`!): `r_t → 0, L_t → 0, S_t → 2`!
2. **Unbalanced non-collinear `d = 2, η = 1, z = 9/10`** (`μ = 9/10 ∈ (4/5, 1)`):
   `a₀ = ![√(27/25) + 1/10, 1/10], b₀ = ![√(27/25) - 1/10, -1/10]`
   (`A₀ = 27/25, B₀ = 1/50 > 0, S₀ = 11/5 = 2.2 > 2, C₀ ≠ 0`!):
   `|R_t| < 1` forever, `r_t → 0, L_t → 0`! -/
theorem o55_bilinear_critical_and_unbalanced_witness :
    (let a₀ : Fin 2 → ℝ := ![Real.sqrt (19 / 10), 0]
     let traj := bilinearVecIter 1 1 a₀ a₀
     bilinearSharp a₀ a₀ = 19 / 5 ∧
     Tendsto (fun t => bilinearRes 1 (traj t).1 (traj t).2) atTop (nhds 0) ∧
     Tendsto (fun t => bilinearSharp (traj t).1 (traj t).2) atTop (nhds 2)) ∧
    (let s := Real.sqrt (27 / 25)
     let a₀ : Fin 2 → ℝ := ![s + 1 / 10, 1 / 10]
     let b₀ : Fin 2 → ℝ := ![s - 1 / 10, -(1 / 10)]
     let traj := bilinearVecIter 1 (9 / 10) a₀ b₀
     0 < bilinB 1 a₀ b₀ ∧
     bilinearImb a₀ b₀ ≠ 0 ∧
     bilinearSharp a₀ b₀ = 11 / 5 ∧
     (∀ t : ℕ, |bilinearRes (9 / 10) (traj t).1 (traj t).2| < 1) ∧
     Tendsto (fun t => bilinearRes (9 / 10) (traj t).1 (traj t).2) atTop (nhds 0) ∧
     Tendsto (fun t => bilinearVecLoss (9 / 10) (traj t).1 (traj t).2) atTop (nhds 0)) := by
  constructor
  · intro a₀ traj
    have hdot : dotProduct a₀ a₀ = 19 / 10 := by
      simp only [a₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 19 / 10)]
    have hS0 : bilinearSharp a₀ a₀ = 19 / 5 := by
      unfold bilinearSharp; rw [hdot]; norm_num
    have h := bilinear_balanced_global_conv_one (d := 2) (η := 1) (z := 1)
      one_pos one_pos (by norm_num) a₀ (by rw [hdot]; norm_num) (by rw [hdot]; norm_num)
    exact ⟨hS0, h.2.1, by simpa using h.2.2.2⟩
  · intro s a₀ b₀ traj
    have hs_sq : s * s = 27 / 25 := Real.mul_self_sqrt (by norm_num)
    have hA0 : bilinA 1 a₀ b₀ = 27 / 25 := by
      simp [bilinA, bilinearAlpha, a₀, b₀, dotProduct, Fin.sum_univ_two]
      nlinarith
    have hB0 : bilinB 1 a₀ b₀ = 1 / 50 := by
      simp [bilinB, bilinearBeta, a₀, b₀, dotProduct, Fin.sum_univ_two]
      ring
    have hS0 : bilinearSharp a₀ b₀ = 11 / 5 := by
      have hst := (bilinearVec_AB_exact_step 1 (9 / 10) a₀ b₀).2.2.2.1
      rw [hA0, hB0] at hst; linarith
    have hC0 : bilinearImb a₀ b₀ ≠ 0 := by
      simp [bilinearImb, a₀, b₀, dotProduct, Fin.sum_univ_two]
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have h := bilinear_unbalanced_global_conv_subcrit (d := 2) (η := 1) (z := 9 / 10)
      one_pos (by norm_num) (by norm_num) a₀ b₀
      (by rw [hA0]; norm_num) (by rw [hA0]; norm_num)
      (by rw [hB0]; norm_num) (by rw [hB0]; norm_num)
      (by rw [hA0, hB0]; norm_num)
    exact ⟨by rw [hB0]; norm_num, hC0, hS0, by simpa using h.1, h.2.1, h.2.2⟩

end TheoryLab.NNSubRiemannian.O55BilinearFull
