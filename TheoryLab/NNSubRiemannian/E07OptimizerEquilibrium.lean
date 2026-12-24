import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps

/-!
# E07: Optimizer-Dependent Rotational Equilibrium, Global Multi-Step Convergence & Radial/Balance Leakage

Formalizes Tier-2 exploration **E07** from `topics/01_nn_subriemannian/CONJECTURES.md`, resolving
E04's multi-step/overshoot gap and contrasting modern optimizers inside the C01/C03/E04 framework:

1. **SGDW Global Multi-Step Convergence & Sharp `ηλ = 1` Period-2 Counterexample**:
   - Normalized Lyapunov function `L(x) = max x x⁻¹` decreases strictly at every step for all
     `0 < a < 1` (`sgwdLyap_strict_decrease`) and satisfies the explicit global geometric
     contraction `L(g(x)) - 1 ≤ max a (1 - a) * (L(x) - 1)` (`sgwdLyap_sub_one_contraction`).
   - `sgwd_global_convergence`: for all `0 < η, 0 < lam, η * lam < 2, η * lam ≠ 1, 0 < c, 0 < u₀`,
     `u_n` converges globally to `u_* = r_*² = √(η c / (λ(2 - ηλ)))` with explicit rate
     `ρ = max((1 - ηλ)², 1 - (1 - ηλ)²) < 1`, and `√u_n → rotEqRadius η lam c`.
   - `sgwd_jacobian_at_fixed`: exact derivative `f'(u_*) = 2(1 - ηλ)² - 1`, monotone/oscillation
     threshold `|1 - ηλ| = 1/√2` (specializing to `ηλ = 1 - 1/√2` when `ηλ ≤ 1`).
   - `sgwd_monotone_above_fixed`: monotone contraction `u_n - u_* ≤ a^n (u₀ - u_*)` above `u_*`
     when `a = (1 - ηλ)² ≥ 1/2`.
   - `sgwd_eta_lam_one_period2_counterexample`: at `η = 1, lam = 1, c = 1, u₀ = 2`, the orbit
     enters the exact period-2 cycle `2, 1/2, 2, 1/2, ...` and does NOT converge!
   - `sgwd_step_connects_zero_homog`, `sgwd_multistep_zero_homog_convergence`, and concrete
     multi-step witness `rmsNormToy_sgwd_multistep_witness` on C03's `rmsNormToy`!
2. **Frobenius-Normalized SGDW / Idealized Unit-RMS Step (`√(η/λ)` Law, Zero Leakage)**:
   - `inner_rad_frobNormStep_eq_zero` & `norm_sq_W_frobNorm_sgd_wd_step`: exact zero radial
     leakage and `‖W'‖² = (1 - ηλ)² ‖W‖² + η² α²` (independent of `K_W^{(2)}`).
   - `normSgdw_exact_formula` & `normSgdw_global_convergence`: exact closed-form geometric
     convergence `u_n - u_* = (1 - ηλ)^{2n}(u₀ - u_*)` for ALL `0 < ηλ < 2` (including `ηλ = 1`,
     where `normSgdw_eta_lam_one_exact_onestep` lands at `u_*` in one step!).
   - `normSgdw_unit_rms_specialization`: `α = √d` gives `r_* = √(η d / (λ(2 - ηλ)))`.
3. **Elementwise SignSGD / AdamW Radial Leakage**:
   - `norm_sq_W_general_step`, `norm_sq_signVec_eq_card`, `norm_sq_signVec_eq_dim`.
   - `rmsNormToy_signsgd_radial_leakage_witness`: concrete `d = 2` witness on `rmsNormToy` at
     `θ = ((2, 1), 1)` with `u = ±(1, -2)`, proving `⟨W, g⟩ = 0` yet `⟨W, sign(g)⟩ = ±1 ≠ 0`!
4. **Matrix Factorization `W₂ W₁`: Entrywise Preconditioning / SignSGD vs. Discrete Muon Polar Step**:
   - `entrywise_precond_breaks_balance_2x2` & `signsgd_breaks_balance_2x2`: concrete `2×2`
     counterexamples breaking initial balance `C = 0` (with `Ċ(0) = diag(8, 0)` for layer-specific
     diagonal preconditioning and `Ċ(0) = [[0, -1], [-1, 0]]` for SignSGD).
   - Self-contained polar decomposition theory for real square matrices (`IsSPD`, `IsPolarDecomp`,
     `isSPD_sq_unique`, `isPolarDecomp_unique`, `exists_isPolarDecomp` via Mathlib's
     `Matrix.IsHermitian.spectral_theorem`).
   - `muon_polar_preserves_balance` & `muon_polar_exists_and_preserves_balance`: for any
     orthogonal-balanced `W₁ = r₀ Q₁, W₂ = r₀ Q₂` (`r₀ > 0, Q₁, Q₂ ∈ O(r)`) and any invertible
     `U`, the discrete Muon polar step preserves `C' = 0` to ALL orders in `η` and `λ`.
   - `muon_polar_2x2_nondiag_witness`: non-diagonal `2×2` witness with `Q₂` a 90° rotation and
     non-orthogonal upper-triangular `U = [[3, 1], [0, 2]]`.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. SGDW Global Multi-Step Convergence & Sharp `ηλ = 1` Counterexample -/

section SGDWGlobalConvergence

/-- One-step SGDW squared-norm recurrence map `f(u) = a u + b / u`. -/
noncomputable def sgwdMap (a b u : ℝ) : ℝ := a * u + b / u

/-- Normalized SGDW recurrence map `g(x) = a x + (1 - a) / x` (with fixed point `x = 1`). -/
noncomputable def sgwdNormMap (a x : ℝ) : ℝ := a * x + (1 - a) / x

/-- Iterates of `sgwdMap a b` starting from `u₀`. -/
noncomputable def sgwdIter (a b u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => sgwdMap a b (sgwdIter a b u₀ n)

/-- Multiplicative Lyapunov function `L(x) = max x x⁻¹ ≥ 1`. -/
noncomputable def sgwdLyap (x : ℝ) : ℝ := max x x⁻¹

/-- Equilibrium squared norm `u_* = r_*² = √(η c / (λ(2 - ηλ)))`. -/
noncomputable def sgwdFixedSq (η lam c : ℝ) : ℝ := (rotEqRadius η lam c) ^ 2

lemma sgwdFixedSq_eq_sqrt (η lam c : ℝ) :
    sgwdFixedSq η lam c = Real.sqrt (η * c / (lam * (2 - η * lam))) := by
  unfold sgwdFixedSq rotEqRadius
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

lemma sgwdFixedSq_pos {η lam c : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c) : 0 < sgwdFixedSq η lam c := by
  rw [sgwdFixedSq_eq_sqrt]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hη hc) (mul_pos hlam (by linarith)))

lemma sgwdFixedSq_sq {η lam c : ℝ} (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c) :
    (sgwdFixedSq η lam c) ^ 2 = (η ^ 2 * c) / (1 - (1 - η * lam) ^ 2) := by
  rw [sgwdFixedSq_eq_sqrt, Real.sq_sqrt (div_pos (mul_pos hη hc) (mul_pos hlam (by linarith))).le]
  have hη_ne : η ≠ 0 := hη.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have h2_ne : 2 - η * lam ≠ 0 := by linarith
  have hden : 1 - (1 - η * lam) ^ 2 = η * (lam * (2 - η * lam)) := by ring
  rw [hden]
  field_simp [hη_ne, hlam_ne, h2_ne]

lemma sgwdMap_scale {a b uStar x : ℝ} (hu : 0 < uStar) (hb : b = (1 - a) * uStar ^ 2) :
    sgwdMap a b (uStar * x) = uStar * sgwdNormMap a x := by
  unfold sgwdMap sgwdNormMap
  rw [hb]
  have hu_ne : uStar ≠ 0 := hu.ne'
  field_simp [hu_ne]

lemma sgwdLyap_ge_one {x : ℝ} (hx : 0 < x) : 1 ≤ sgwdLyap x := by
  unfold sgwdLyap
  by_cases h : 1 ≤ x
  · exact le_trans h (le_max_left _ _)
  · push_neg at h
    have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr h.le
    exact le_trans hi (le_max_right _ _)

lemma sgwdLyap_eq_one_iff {x : ℝ} (hx : 0 < x) : sgwdLyap x = 1 ↔ x = 1 := by
  constructor
  · intro h
    have h1 : x ≤ 1 := le_trans (le_max_left x x⁻¹) h.le
    have h2 : x⁻¹ ≤ 1 := le_trans (le_max_right x x⁻¹) h.le
    have h3 : 1 ≤ x := by
      have := mul_le_mul_of_nonneg_right h2 hx.le
      rw [inv_mul_cancel₀ hx.ne', one_mul] at this
      exact this
    linarith
  · intro h; subst h; simp [sgwdLyap]

lemma abs_sub_one_le_sgwdLyap_sub_one {x : ℝ} (hx : 0 < x) :
    |x - 1| ≤ sgwdLyap x - 1 := by
  unfold sgwdLyap
  by_cases h : 1 ≤ x
  · rw [abs_of_nonneg (by linarith)]
    linarith [le_max_left x x⁻¹]
  · push_neg at h
    rw [abs_of_neg (by linarith)]
    have hmul : 1 - x ≤ x⁻¹ - 1 := by
      have hpos : 0 ≤ (1 - x) ^ 2 / x := div_nonneg (sq_nonneg _) hx.le
      have heq : x⁻¹ - 1 - (1 - x) = (1 - x) ^ 2 / x := by
        field_simp [hx.ne']
      linarith
    linarith [le_max_right x x⁻¹]

lemma sgwdNormMap_pos {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    0 < sgwdNormMap a x := by
  unfold sgwdNormMap
  by_cases ha : a = 0
  · subst ha; simpa using div_pos one_pos hx
  · have hpos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have h1 : 0 < a * x := mul_pos hpos hx
    have h2 : 0 ≤ (1 - a) / x := div_nonneg (by linarith) hx.le
    linarith

/-- Strict one-step decrease of `L(x) = max x x⁻¹` for all `0 < a < 1` and `x ≠ 1`. -/
theorem sgwdLyap_strict_decrease {a x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) (hne : x ≠ 1) :
    sgwdLyap (sgwdNormMap a x) < sgwdLyap x := by
  have hg_pos : 0 < sgwdNormMap a x := sgwdNormMap_pos ha0.le ha1.le hx
  unfold sgwdLyap
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv_gt : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hlt
    have hL : max x x⁻¹ = x⁻¹ := max_eq_right (le_trans hlt.le hinv_gt.le)
    rw [hL]
    have hup : sgwdNormMap a x < x⁻¹ := by
      unfold sgwdNormMap
      rw [div_eq_mul_inv]
      nlinarith
    have hlo : x < sgwdNormMap a x := by
      unfold sgwdNormMap
      rw [div_eq_mul_inv]
      nlinarith
    have hinv_up : (sgwdNormMap a x)⁻¹ < x⁻¹ := (inv_lt_inv₀ hg_pos hx).mpr hlo
    exact max_lt hup hinv_up
  · have hinv_lt : x⁻¹ < 1 := (inv_lt_one₀ hx).mpr hgt
    have hL : max x x⁻¹ = x := max_eq_left (le_trans hinv_lt.le hgt.le)
    rw [hL]
    have hup : sgwdNormMap a x < x := by
      unfold sgwdNormMap
      rw [div_eq_mul_inv]
      nlinarith
    have hlo : x⁻¹ < sgwdNormMap a x := by
      unfold sgwdNormMap
      rw [div_eq_mul_inv]
      nlinarith
    have hinv_up : (sgwdNormMap a x)⁻¹ < x := by
      have : (sgwdNormMap a x)⁻¹ < (x⁻¹)⁻¹ := (inv_lt_inv₀ hg_pos (inv_pos.mpr hx)).mpr hlo
      simpa using this
    exact max_lt hup hinv_up

/-- Explicit global geometric contraction of `L(x) - 1` with rate `ρ = max a (1 - a)`. -/
theorem sgwdLyap_sub_one_contraction {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) :
    sgwdLyap (sgwdNormMap a x) - 1 ≤ max a (1 - a) * (sgwdLyap x - 1) := by
  have hg_pos : 0 < sgwdNormMap a x := sgwdNormMap_pos ha0 ha1 hx
  set ρ := max a (1 - a)
  have ha_le : a ≤ ρ := le_max_left _ _
  have h1a_le : 1 - a ≤ ρ := le_max_right _ _
  have hρ_nn : 0 ≤ ρ := le_trans ha0 ha_le
  unfold sgwdLyap
  by_cases h : 1 ≤ x
  · have hinv_le : x⁻¹ ≤ 1 := (inv_le_one₀ hx).mpr h
    have hL : max x x⁻¹ = x := max_eq_left (le_trans hinv_le h)
    rw [hL]
    have h1 : sgwdNormMap a x - 1 ≤ ρ * (x - 1) := by
      unfold sgwdNormMap
      rw [div_eq_mul_inv]
      nlinarith
    have h2 : (sgwdNormMap a x)⁻¹ - 1 ≤ ρ * (x - 1) := by
      have hxg_ge : 1 ≤ x * sgwdNormMap a x := by
        unfold sgwdNormMap
        have hcalc : x * (a * x + (1 - a) / x) = a * x ^ 2 + (1 - a) := by
          field_simp [hx.ne']
        rw [hcalc]
        nlinarith [sq_nonneg (x - 1)]
      have hnum : 1 - sgwdNormMap a x ≤ (1 - a) * (1 - x⁻¹) := by
        unfold sgwdNormMap
        rw [div_eq_mul_inv]
        nlinarith
      have hprod : (1 - sgwdNormMap a x) * x ≤ (1 - a) * (x - 1) := by
        have hmul := mul_le_mul_of_nonneg_right hnum hx.le
        have hsimp : (1 - a) * (1 - x⁻¹) * x = (1 - a) * (x - 1) := by
          field_simp [hx.ne']
        linarith
      have hbound : (1 - sgwdNormMap a x) / sgwdNormMap a x ≤ (1 - a) * (x - 1) := by
        rw [div_le_iff₀ hg_pos]
        have hnn : 0 ≤ (1 - a) * (x - 1) := mul_nonneg (by linarith) (by linarith)
        have hstep : (1 - sgwdNormMap a x) * x ≤ (1 - a) * (x - 1) * (x * sgwdNormMap a x) := by
          nlinarith
        nlinarith
      have heq : (sgwdNormMap a x)⁻¹ - 1 = (1 - sgwdNormMap a x) / sgwdNormMap a x := by
        field_simp [hg_pos.ne']
      rw [heq]
      exact le_trans hbound (mul_le_mul_of_nonneg_right h1a_le (by linarith))
    have : max (sgwdNormMap a x) (sgwdNormMap a x)⁻¹ ≤ 1 + ρ * (x - 1) :=
      max_le (by linarith) (by linarith)
    linarith
  · push_neg at h
    set y := x⁻¹ with hy_def
    have hy_gt : 1 < y := (one_lt_inv₀ hx).mpr h
    have hL : max x x⁻¹ = y := max_eq_right (le_trans h.le hy_gt.le)
    rw [hL]
    have hx_eq : x = y⁻¹ := by simp [hy_def]
    have hdiv_eq : (1 - a) / x = (1 - a) * y := by rw [div_eq_mul_inv]
    have h1 : sgwdNormMap a x - 1 ≤ ρ * (y - 1) := by
      unfold sgwdNormMap
      rw [hdiv_eq]
      nlinarith
    have h2 : (sgwdNormMap a x)⁻¹ - 1 ≤ ρ * (y - 1) := by
      have hyg_ge : 1 ≤ y * sgwdNormMap a x := by
        unfold sgwdNormMap
        rw [hdiv_eq]
        have hcalc : y * (a * x + (1 - a) * y) = a + (1 - a) * y ^ 2 := by
          rw [hx_eq]; field_simp [(by linarith : y ≠ 0)]
        rw [hcalc]
        nlinarith [sq_nonneg (y - 1)]
      have hnum : 1 - sgwdNormMap a x ≤ a * (1 - x) := by
        unfold sgwdNormMap
        rw [hdiv_eq]
        nlinarith
      have hprod : (1 - sgwdNormMap a x) * y ≤ a * (y - 1) := by
        have hmul := mul_le_mul_of_nonneg_right hnum (by linarith : 0 ≤ y)
        have hsimp : a * (1 - x) * y = a * (y - 1) := by
          rw [hx_eq]; field_simp [(by linarith : y ≠ 0)]
        linarith
      have hbound : (1 - sgwdNormMap a x) / sgwdNormMap a x ≤ a * (y - 1) := by
        rw [div_le_iff₀ hg_pos]
        have hnn : 0 ≤ a * (y - 1) := mul_nonneg ha0 (by linarith)
        have hstep : (1 - sgwdNormMap a x) * y ≤ a * (y - 1) * (y * sgwdNormMap a x) := by
          nlinarith
        nlinarith
      have heq : (sgwdNormMap a x)⁻¹ - 1 = (1 - sgwdNormMap a x) / sgwdNormMap a x := by
        field_simp [hg_pos.ne']
      rw [heq]
      exact le_trans hbound (mul_le_mul_of_nonneg_right ha_le (by linarith))
    have : max (sgwdNormMap a x) (sgwdNormMap a x)⁻¹ ≤ 1 + ρ * (y - 1) :=
      max_le (by linarith) (by linarith)
    linarith

lemma sgwdIter_pos {a b u₀ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u₀) :
    ∀ n : ℕ, 0 < sgwdIter a b u₀ n
  | 0 => hu
  | n + 1 => by
    have ih := sgwdIter_pos ha hb hu n
    change 0 < a * sgwdIter a b u₀ n + b / sgwdIter a b u₀ n
    linarith [mul_nonneg ha ih.le, div_pos hb ih]

/-- **SGDW Global Multi-Step Convergence Theorem**:
For all `η > 0, λ > 0, ηλ < 2, ηλ ≠ 1, c > 0`, and ANY initial squared norm `u₀ > 0`,
the discrete SGDW squared-norm orbit `u_{n+1} = (1-ηλ)² u_n + η² c / u_n` strictly decreases
the Lyapunov function `L(u_n / u_*)`, satisfies the explicit global geometric rate
`|u_n - u_*| ≤ ρ^n u_* (L(u₀/u_*) - 1)` with `ρ = max((1-ηλ)², 1 - (1-ηλ)²) ∈ [1/2, 1)`,
and converges globally: `u_n → u_*` and `√u_n → r_* = rotEqRadius η lam c`. -/
theorem sgwd_global_convergence {η lam c u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1)
    (hc : 0 < c) (hu₀ : 0 < u₀) :
    let a := (1 - η * lam) ^ 2
    let b := η ^ 2 * c
    let uStar := sgwdFixedSq η lam c
    let ρ := max a (1 - a)
    let u := sgwdIter a b u₀
    uStar ^ 2 = b / (1 - a) ∧
    sgwdMap a b uStar = uStar ∧
    (0 < ρ ∧ ρ < 1) ∧
    (∀ n, u n ≠ uStar → sgwdLyap (u (n + 1) / uStar) < sgwdLyap (u n / uStar)) ∧
    (∀ n, |u n - uStar| ≤ ρ ^ n * uStar * (sgwdLyap (u₀ / uStar) - 1)) ∧
    Tendsto u atTop (nhds uStar) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (rotEqRadius η lam c)) := by
  intro a b uStar ρ u
  have h1m_ne : 1 - η * lam ≠ 0 := by intro h; exact hne1 (by linarith)
  have ha0 : 0 < a := sq_pos_of_ne_zero h1m_ne
  have ha1 : a < 1 := by
    have hlo : -1 < 1 - η * lam := by linarith
    have hhi : 1 - η * lam < 1 := by nlinarith
    nlinarith
  have hb_pos : 0 < b := mul_pos (sq_pos_of_pos hη) hc
  have huStar_pos : 0 < uStar := sgwdFixedSq_pos hη hlam hηlam hc
  have huStar_sq : uStar ^ 2 = b / (1 - a) := sgwdFixedSq_sq hη hlam hηlam hc
  have hb_eq : b = (1 - a) * uStar ^ 2 := by
    rw [huStar_sq]; field_simp [(by linarith : 1 - a ≠ 0)]
  have hfix : sgwdMap a b uStar = uStar := by
    have h := sgwdMap_scale (a := a) (b := b) (x := 1) huStar_pos hb_eq
    simpa [sgwdNormMap] using h
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ha0 (le_max_left _ _)
  have hρ_lt : ρ < 1 := max_lt ha1 (by linarith)
  have hu_pos : ∀ n, 0 < u n := sgwdIter_pos ha0.le hb_pos hu₀
  have hstep_norm : ∀ n, u (n + 1) / uStar = sgwdNormMap a (u n / uStar) := by
    intro n
    have hsc := sgwdMap_scale (a := a) (b := b) (x := u n / uStar) huStar_pos hb_eq
    have harg : uStar * (u n / uStar) = u n := by field_simp [huStar_pos.ne']
    rw [harg] at hsc
    change sgwdMap a b (u n) / uStar = sgwdNormMap a (u n / uStar)
    rw [hsc]; field_simp [huStar_pos.ne']
  have hstrict : ∀ n, u n ≠ uStar → sgwdLyap (u (n + 1) / uStar) < sgwdLyap (u n / uStar) := by
    intro n hne
    rw [hstep_norm n]
    have hx_ne : u n / uStar ≠ 1 := by
      intro h; exact hne ((div_eq_one_iff_eq huStar_pos.ne').mp h)
    exact sgwdLyap_strict_decrease ha0 ha1 (div_pos (hu_pos n) huStar_pos) hx_ne
  have hlyap_bound : ∀ n, sgwdLyap (u n / uStar) - 1 ≤ ρ ^ n * (sgwdLyap (u₀ / uStar) - 1) := by
    intro n
    induction n with
    | zero => simp [u, sgwdIter]
    | succ n ih =>
      rw [hstep_norm n]
      have hcon := sgwdLyap_sub_one_contraction ha0.le ha1.le (div_pos (hu_pos n) huStar_pos)
      calc sgwdLyap (sgwdNormMap a (u n / uStar)) - 1
          ≤ ρ * (sgwdLyap (u n / uStar) - 1) := hcon
        _ ≤ ρ * (ρ ^ n * (sgwdLyap (u₀ / uStar) - 1)) :=
            mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ = ρ ^ (n + 1) * (sgwdLyap (u₀ / uStar) - 1) := by ring
  have hdist : ∀ n, |u n - uStar| ≤ ρ ^ n * uStar * (sgwdLyap (u₀ / uStar) - 1) := by
    intro n
    have habs := abs_sub_one_le_sgwdLyap_sub_one (div_pos (hu_pos n) huStar_pos)
    have hmul := mul_le_mul_of_nonneg_left (le_trans habs (hlyap_bound n)) huStar_pos.le
    have hlhs : uStar * |u n / uStar - 1| = |u n - uStar| := by
      calc uStar * |u n / uStar - 1|
          = |uStar| * |u n / uStar - 1| := by rw [abs_of_pos huStar_pos]
        _ = |uStar * (u n / uStar - 1)| := (abs_mul uStar (u n / uStar - 1)).symm
        _ = |u n - uStar| := by
          congr 1
          rw [mul_sub, mul_div_cancel₀ _ huStar_pos.ne', mul_one]
    calc |u n - uStar|
        = uStar * |u n / uStar - 1| := hlhs.symm
      _ ≤ uStar * (ρ ^ n * (sgwdLyap (u₀ / uStar) - 1)) := hmul
      _ = ρ ^ n * uStar * (sgwdLyap (u₀ / uStar) - 1) := by ring
  have htend_rhs : Tendsto (fun n : ℕ => ρ ^ n * (uStar * (sgwdLyap (u₀ / uStar) - 1)))
      atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const
        (uStar * (sgwdLyap (u₀ / uStar) - 1))
  have htend_u : Tendsto u atTop (nhds uStar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) htend_rhs
    simpa only [Real.norm_eq_abs, mul_assoc] using hdist n
  have htend_r : Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (rotEqRadius η lam c)) := by
    have hrt := (Real.continuous_sqrt.tendsto uStar).comp htend_u
    have hsqrt_uStar : Real.sqrt uStar = rotEqRadius η lam c := by
      change Real.sqrt ((rotEqRadius η lam c) ^ 2) = rotEqRadius η lam c
      exact Real.sqrt_sq (Real.sqrt_nonneg _)
    simpa only [Function.comp_def, hsqrt_uStar] using hrt
  exact ⟨huStar_sq, hfix, ⟨hρ_pos, hρ_lt⟩, hstrict, hdist, htend_u, htend_r⟩

/-- Exact Jacobian at the SGDW fixed point `u_*`: `f'(u_*) = 2(1 - ηλ)² - 1`, characterizing
monotone vs. damped-oscillation convergence (with sharp threshold `|1 - ηλ| = 1/√2`, reducing
to `ηλ = 1 - 1/√2` in the standard regime `ηλ ≤ 1`). -/
theorem sgwd_jacobian_at_fixed {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hc : 0 < c) :
    let a := (1 - η * lam) ^ 2
    let b := η ^ 2 * c
    let uStar := sgwdFixedSq η lam c
    HasDerivAt (sgwdMap a b) (2 * a - 1) uStar ∧
    (0 < 2 * a - 1 ↔ 1 / 2 < a) ∧
    (η * lam ≤ 1 → (0 < 2 * a - 1 ↔ η * lam < 1 - 1 / Real.sqrt 2)) ∧
    (2 * a - 1 = 0 ↔ |1 - η * lam| = 1 / Real.sqrt 2) := by
  intro a b uStar
  have huStar_pos : 0 < uStar := sgwdFixedSq_pos hη hlam hηlam hc
  have huStar_sq : uStar ^ 2 = b / (1 - a) := sgwdFixedSq_sq hη hlam hηlam hc
  have h1a_pos : 0 < 1 - a := by
    have : 1 - a = η * lam * (2 - η * lam) := by dsimp [a]; ring
    rw [this]; exact mul_pos (mul_pos hη hlam) (by linarith)
  have hb_eq : b = (1 - a) * uStar ^ 2 := by
    rw [huStar_sq]; field_simp [h1a_pos.ne']
  have hd : HasDerivAt (sgwdMap a b) (2 * a - 1) uStar := by
    have h1 : HasDerivAt (fun u : ℝ => a * u) a uStar := by
      simpa using (hasDerivAt_id uStar).const_mul a
    have h2 : HasDerivAt (fun u : ℝ => b / u) (-(b / uStar ^ 2)) uStar := by
      have hinv := hasDerivAt_inv huStar_pos.ne'
      refine (hinv.const_mul b).congr_deriv ?_
      ring
    refine (h1.add h2).congr_deriv ?_
    rw [hb_eq]; field_simp [huStar_pos.ne']; ring
  have hpos_iff : 0 < 2 * a - 1 ↔ 1 / 2 < a := by constructor <;> intro h <;> linarith
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_half : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsmall : η * lam ≤ 1 → (0 < 2 * a - 1 ↔ η * lam < 1 - 1 / Real.sqrt 2) := by
    intro hle
    rw [hpos_iff]
    have hnn : 0 ≤ 1 - η * lam := by linarith
    have hinv_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    constructor
    · intro h
      have : 1 / Real.sqrt 2 < 1 - η * lam := by nlinarith [hsq_half, h, hnn, hinv_nn]
      linarith
    · intro h
      have : 1 / Real.sqrt 2 < 1 - η * lam := by linarith
      nlinarith [hsq_half, this, hnn, hinv_nn]
  have hzero : 2 * a - 1 = 0 ↔ |1 - η * lam| = 1 / Real.sqrt 2 := by
    have hsq_abs : |1 - η * lam| ^ 2 = a := by rw [sq_abs]
    have hinv_nn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    constructor
    · intro h
      have ha_half : a = 1 / 2 := by linarith
      have : |1 - η * lam| ^ 2 = (1 / Real.sqrt 2) ^ 2 := by rw [hsq_abs, ha_half, hsq_half]
      nlinarith [abs_nonneg (1 - η * lam), hinv_nn, this]
    · intro h
      have : a = 1 / 2 := by rw [← hsq_abs, h, hsq_half]
      linarith
  exact ⟨hd, hpos_iff, hsmall, hzero⟩

/-- In the monotone regime `a ≥ 1/2`, orbits starting at or above `u_*` stay monotone decreasing
above `u_*` and contract with the sharper rate `a` (and lower bound `2a - 1`). -/
theorem sgwd_monotone_above_fixed {a b uStar u₀ : ℝ}
    (ha_half : 1 / 2 ≤ a) (ha1 : a < 1) (hb : 0 < b)
    (huStar : 0 < uStar) (hsq : uStar ^ 2 = b / (1 - a)) (hu₀ : uStar ≤ u₀) :
    let u := sgwdIter a b u₀
    (∀ n, uStar ≤ u n ∧ u (n + 1) ≤ u n) ∧
    (∀ n, u n - uStar ≤ a ^ n * (u₀ - uStar)) ∧
    (∀ n, (2 * a - 1) * (u n - uStar) ≤ u (n + 1) - uStar) := by
  intro u
  have hb_eq : b = (1 - a) * uStar ^ 2 := by
    rw [hsq]; field_simp [(by linarith : 1 - a ≠ 0)]
  have hstep_bounds : ∀ x : ℝ, uStar ≤ x →
      uStar ≤ sgwdMap a b x ∧ sgwdMap a b x ≤ x ∧
      (2 * a - 1) * (x - uStar) ≤ sgwdMap a b x - uStar ∧
      sgwdMap a b x - uStar ≤ a * (x - uStar) := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le huStar hx
    have hdiff : sgwdMap a b x - uStar = (x - uStar) * (a - (1 - a) * (uStar / x)) := by
      unfold sgwdMap
      rw [hb_eq]; field_simp [hx_pos.ne']; ring
    have hrat_pos : 0 < uStar / x := div_pos huStar hx_pos
    have hrat_le : uStar / x ≤ 1 := (div_le_one hx_pos).mpr hx
    have hlo_fac : 2 * a - 1 ≤ a - (1 - a) * (uStar / x) := by nlinarith
    have hhi_fac : a - (1 - a) * (uStar / x) ≤ a := by nlinarith
    have hx_sub_nn : 0 ≤ x - uStar := by linarith
    have hlo : (2 * a - 1) * (x - uStar) ≤ sgwdMap a b x - uStar := by
      rw [hdiff, mul_comm (2 * a - 1)]; exact mul_le_mul_of_nonneg_left hlo_fac hx_sub_nn
    have hhi : sgwdMap a b x - uStar ≤ a * (x - uStar) := by
      rw [hdiff, mul_comm a]; exact mul_le_mul_of_nonneg_left hhi_fac hx_sub_nn
    have hge : uStar ≤ sgwdMap a b x := by nlinarith
    have hle : sgwdMap a b x ≤ x := by nlinarith
    exact ⟨hge, hle, hlo, hhi⟩
  have hge_all : ∀ n, uStar ≤ u n := by
    intro n
    induction n with
    | zero => exact hu₀
    | succ n ih => exact (hstep_bounds (u n) ih).1
  have hmono : ∀ n, uStar ≤ u n ∧ u (n + 1) ≤ u n := fun n =>
    ⟨hge_all n, (hstep_bounds (u n) (hge_all n)).2.1⟩
  have hlow : ∀ n, (2 * a - 1) * (u n - uStar) ≤ u (n + 1) - uStar := fun n =>
    (hstep_bounds (u n) (hge_all n)).2.2.1
  have hup : ∀ n, u n - uStar ≤ a ^ n * (u₀ - uStar) := by
    intro n
    induction n with
    | zero => simp [u, sgwdIter]
    | succ n ih =>
      have h1 := (hstep_bounds (u n) (hge_all n)).2.2.2
      calc u (n + 1) - uStar
          ≤ a * (u n - uStar) := h1
        _ ≤ a * (a ^ n * (u₀ - uStar)) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = a ^ (n + 1) * (u₀ - uStar) := by ring
  exact ⟨hmono, hup, hlow⟩

/-- **Sharp `ηλ = 1` Counterexample**: at `η = 1, λ = 1, c = 1, u₀ = 2`, the SGDW recurrence
`u_{n+1} = 1 / u_n` enters the exact period-2 cycle `2, 1/2, 2, 1/2, ...` and does NOT converge
to `u_* = 1`. -/
theorem sgwd_eta_lam_one_period2_counterexample :
    let u := sgwdIter ((1 - (1 : ℝ) * 1) ^ 2) ((1 : ℝ) ^ 2 * 1) 2
    sgwdFixedSq 1 1 1 = 1 ∧
    (∀ k : ℕ, u (2 * k) = 2 ∧ u (2 * k + 1) = 1 / 2) ∧
    ¬ Tendsto u atTop (nhds (sgwdFixedSq 1 1 1)) := by
  intro u
  have hfix : sgwdFixedSq 1 1 1 = 1 := by
    rw [sgwdFixedSq_eq_sqrt]; norm_num
  have hcyc : ∀ k : ℕ, u (2 * k) = 2 ∧ u (2 * k + 1) = 1 / 2 := by
    intro k
    induction k with
    | zero =>
      constructor
      · rfl
      · change sgwdMap ((1 - 1 * 1) ^ 2) (1 ^ 2 * 1) 2 = 1 / 2
        unfold sgwdMap; norm_num
    | succ k ih =>
      have hev : u (2 * (k + 1)) = 2 := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hidx]
        change sgwdMap ((1 - 1 * 1) ^ 2) (1 ^ 2 * 1) (u (2 * k + 1)) = 2
        rw [ih.2]; unfold sgwdMap; norm_num
      have hod : u (2 * (k + 1) + 1) = 1 / 2 := by
        change sgwdMap ((1 - 1 * 1) ^ 2) (1 ^ 2 * 1) (u (2 * (k + 1))) = 1 / 2
        rw [hev]; unfold sgwdMap; norm_num
      exact ⟨hev, hod⟩
  have hnot : ¬ Tendsto u atTop (nhds (sgwdFixedSq 1 1 1)) := by
    rw [hfix]
    intro ht
    have hev : ∀ᶠ n in atTop, |u n - 1| < 1 / 2 := by
      have hball := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
      exact Filter.eventually_atTop.mpr (by
        rcases hball with ⟨N, hN⟩
        exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩)
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    have hbad := hN (2 * N) (by omega)
    rw [(hcyc N).1] at hbad
    norm_num at hbad
  exact ⟨hfix, hcyc, hnot⟩

/-- Direct 1-step bridge from E04's `norm_sq_W_sgd_wd_step` + `ntk2W_scaleW` to `sgwdMap`. -/
theorem sgwd_step_connects_zero_homog
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) {η lam r : ℝ} (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x) :
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField Φ u θr - (η * lam) • projW θr)
    ‖W'‖ ^ 2 = sgwdMap ((1 - η * lam) ^ 2) (η ^ 2 * ntk2W Φ θ₀ u u) (‖projW θr‖ ^ 2) := by
  intro θr W'
  have hWr : ‖projW θr‖ = r := by
    have hp : projW θr = r • projW θ₀ := by
      ext x; cases x with | inl _ => simp [θr, projW, scaleW]; ring | inr _ => simp [θr, projW, scaleW]
    rw [hp, norm_smul, Real.norm_of_nonneg hr.le, hW₀, mul_one]
  rw [norm_sq_W_sgd_wd_step u η lam hΦ (fun c hc => hhom c hc θr),
    ntk2W_scaleW hr hΦ hhom u u, hWr]
  unfold sgwdMap
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]

/-- Multi-step SGDW convergence directly on a 0-homogeneous network `Φ` along any trajectory
with constant normalized block-NTK `‖projW (θ n)‖² * ntk2W Φ (θ n) (u n) (u n) = c > 0`. -/
theorem sgwd_multistep_zero_homog_convergence
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℕ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℕ → F) {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1) (hc : 0 < c)
    (hW₀_pos : 0 < ‖projW (θ 0)‖)
    (hΦ : ∀ n, DifferentiableAt ℝ Φ (θ n))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hstep : ∀ n, θ (n + 1) = θ n + η • horizField Φ (u n) (θ n) - (η * lam) • projW (θ n))
    (hconst_ntk : ∀ n, ‖projW (θ n)‖ ^ 2 * ntk2W Φ (θ n) (u n) (u n) = c) :
    (∀ n, ‖projW (θ n)‖ ^ 2 = sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n) ∧
    Tendsto (fun n => ‖projW (θ n)‖ ^ 2) atTop (nhds (sgwdFixedSq η lam c)) ∧
    Tendsto (fun n => ‖projW (θ n)‖) atTop (nhds (rotEqRadius η lam c)) := by
  have hu₀_pos : 0 < ‖projW (θ 0)‖ ^ 2 := sq_pos_of_pos hW₀_pos
  have ha_nn : 0 ≤ (1 - η * lam) ^ 2 := sq_nonneg _
  have hb_pos : 0 < η ^ 2 * c := mul_pos (sq_pos_of_pos hη) hc
  have hrec : ∀ n, ‖projW (θ n)‖ ^ 2 =
      sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep n, norm_sq_W_sgd_wd_step (u n) η lam (hΦ n) (fun s hs => hhom s hs (θ n))]
      have hpos_n : 0 < ‖projW (θ n)‖ ^ 2 := by
        rw [ih]; exact sgwdIter_pos ha_nn hb_pos hu₀_pos n
      have hntk : ntk2W Φ (θ n) (u n) (u n) = c / ‖projW (θ n)‖ ^ 2 := by
        rw [← hconst_ntk n, mul_div_cancel_left₀ _ hpos_n.ne']
      rw [hntk, ih]
      change (1 - η * lam) ^ 2 * sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n +
          η ^ 2 * (c / sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n) =
        sgwdMap ((1 - η * lam) ^ 2) (η ^ 2 * c)
          (sgwdIter ((1 - η * lam) ^ 2) (η ^ 2 * c) (‖projW (θ 0)‖ ^ 2) n)
      unfold sgwdMap; ring
  have hconv := sgwd_global_convergence hη hlam hηlam hne1 hc hu₀_pos
  have ht_sq : Tendsto (fun n => ‖projW (θ n)‖ ^ 2) atTop (nhds (sgwdFixedSq η lam c)) :=
    hconv.2.2.2.2.2.1.congr fun n => (hrec n).symm
  have ht_r : Tendsto (fun n => ‖projW (θ n)‖) atTop (nhds (rotEqRadius η lam c)) := by
    have h := hconv.2.2.2.2.2.2
    refine h.congr fun n => ?_
    rw [← hrec n, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hrec, ht_sq, ht_r⟩

/-- Helper: exact `horizField` of C03's `rmsNormToy` at `r = 1` for any costate `u ⊥ w` (`w ≠ 0`). -/
lemma rmsNormToy_horizField_orth
    (w : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2))
    (hw : 0 < w 0 ^ 2 + w 1 ^ 2) (horth : u 0 * w 0 + u 1 * w 1 = 0) :
    let θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => w i | Sum.inr 0 => 1
    let g : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => u i / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) | Sum.inr 0 => 0
    DifferentiableAt ℝ rmsNormToy θ ∧ horizField rmsNormToy u θ = g := by
  intro θ g
  have hcoord_diff : ∀ k : Fin 2 ⊕ Fin 1,
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y k) θ := fun k =>
    (LinearMap.toContinuousLinearMap
      { toFun := fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).differentiableAt
  have hsq : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2) θ :=
    ((hcoord_diff (Sum.inl 0)).pow 2).add ((hcoord_diff (Sum.inl 1)).pow 2)
  have hrt : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
        Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) θ :=
    hsq.sqrt (by simpa [θ] using hw.ne')
  have hcoef : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
        y (Sum.inr 0) / Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) θ := by
    have hinv : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
          (Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2))⁻¹) θ :=
      (hasDerivAt_inv (Real.sqrt_pos.mpr (by simpa [θ] using hw)).ne').differentiableAt.comp θ hrt
    simpa only [div_eq_mul_inv] using (hcoord_diff (Sum.inr 0)).mul hinv
  have hdiff : DifferentiableAt ℝ rmsNormToy θ := by
    have hcoord : ∀ i : Fin 2, DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => rmsNormToy y i) θ := by
      intro i
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => rmsNormToy y i) =
          fun y => (y (Sum.inr 0) / Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) *
            y (Sum.inl i) := by
        funext y
        simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, ← sq]
      rw [hfn]
      exact hcoef.mul (hcoord_diff (Sum.inl i))
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
      θ (differentiableAt_pi.mpr hcoord)
  have hgrad : horizField rmsNormToy u θ = g := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_horizField_eq_inner_fderiv u hdiff v]
    have hcurve : HasDerivAt (fun t : ℝ => inner ℝ u (rmsNormToy (θ + t • v)))
        (inner ℝ u (fderiv ℝ rmsNormToy θ v)) 0 := by
      have hcomp := (innerSL ℝ u).hasFDerivAt.comp θ hdiff.hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
      have hcomp' : HasFDerivAt (fun x => inner ℝ u (rmsNormToy x))
          ((innerSL ℝ u).comp (fderiv ℝ rmsNormToy θ)) (θ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hcomp
      exact hcomp'.comp_hasDerivAt 0 hpath
    have hdirect : HasDerivAt (fun t : ℝ => inner ℝ u (rmsNormToy (θ + t • v)))
        ((u 0 * v (Sum.inl 0) + u 1 * v (Sum.inl 1)) / Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) 0 := by
      have hfn : (fun t : ℝ => inner ℝ u (rmsNormToy (θ + t • v))) =
          fun t : ℝ => ((1 + t * v (Sum.inr 0)) /
            Real.sqrt ((w 0 + t * v (Sum.inl 0)) ^ 2 + (w 1 + t * v (Sum.inl 1)) ^ 2)) *
            (u 0 * (w 0 + t * v (Sum.inl 0)) + u 1 * (w 1 + t * v (Sum.inl 1))) := by
        funext t
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, PiLp.add_apply, θ, ← sq]
        ring
      rw [hfn]
      have hw0 : HasDerivAt (fun t : ℝ => w 0 + t * v (Sum.inl 0)) (v (Sum.inl 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inl 0))).const_add (w 0)
      have hw1 : HasDerivAt (fun t : ℝ => w 1 + t * v (Sum.inl 1)) (v (Sum.inl 1)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inl 1))).const_add (w 1)
      have hsqt := (hw0.pow 2).add (hw1.pow 2)
      have hne0 : (w 0 + (0 : ℝ) * v (Sum.inl 0)) ^ 2 + (w 1 + (0 : ℝ) * v (Sum.inl 1)) ^ 2 ≠ 0 := by
        simpa using hw.ne'
      have hrtt := hsqt.sqrt hne0
      have hnum : HasDerivAt (fun t : ℝ => 1 + t * v (Sum.inr 0)) (v (Sum.inr 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inr 0))).const_add 1
      have hfac := hnum.div hrtt (by simpa using (Real.sqrt_pos.mpr hw).ne')
      have hdot := (hw0.const_mul (u 0)).add (hw1.const_mul (u 1))
      refine (hfac.mul hdot).congr_deriv ?_
      change _ * (u 0 * (w 0 + 0 * v (Sum.inl 0)) + u 1 * (w 1 + 0 * v (Sum.inl 1))) +
        ((1 + 0 * v (Sum.inr 0)) /
          Real.sqrt ((w 0 + 0 * v (Sum.inl 0)) ^ 2 + (w 1 + 0 * v (Sum.inl 1)) ^ 2)) *
          (u 0 * v (Sum.inl 0) + u 1 * v (Sum.inl 1)) = _
      simp only [zero_mul, add_zero, horth]
      ring
    rw [hcurve.unique hdirect]
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [g, RCLike.inner_apply, conj_trivial, mul_zero, add_zero]
    ring
  exact ⟨hdiff, hgrad⟩

/-- Concrete multi-step SGDW trajectory witness on C03's `rmsNormToy` (`ℝ² × ℝ`): with tangential
unit costate `u_n = (-w₁/‖w‖, w₀/‖w‖)` at every step, `‖W_n‖² * K_W^{(2)} = 1` holds unconditionally
for all `n`, proving genuine global multi-step convergence `‖W_n‖ → rotEqRadius η lam 1`! -/
theorem rmsNormToy_sgwd_multistep_witness {η lam r₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hne1 : η * lam ≠ 1) (hr₀ : 0 < r₀) :
    ∃ (θ : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (u : ℕ → EuclideanSpace ℝ (Fin 2)),
      ‖projW (θ 0)‖ = r₀ ∧
      (∀ n, θ (n + 1) = θ n + η • horizField rmsNormToy (u n) (θ n) - (η * lam) • projW (θ n)) ∧
      (∀ n, ‖projW (θ n)‖ ^ 2 = sgwdIter ((1 - η * lam) ^ 2) (η ^ 2) (r₀ ^ 2) n) ∧
      Tendsto (fun n => ‖projW (θ n)‖) atTop (nhds (rotEqRadius η lam 1)) := by
  let rot90 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w =>
    let s := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 fun i => match i with | 0 => -w 1 / s | 1 => w 0 / s
  let wSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec (WithLp.toLp 2 fun i => match i with | 0 => r₀ | 1 => 0)
      (fun _ w => (1 - η * lam) • w + (η / Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) • rot90 w)
  let θ : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := fun n =>
    WithLp.toLp 2 fun x => match x with | Sum.inl i => wSeq n i | Sum.inr 0 => 1
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => rot90 (wSeq n)
  have hw_sq_pos : ∀ n, 0 < wSeq n 0 ^ 2 + wSeq n 1 ^ 2 := by
    intro n
    induction n with
    | zero => simp [wSeq]; positivity
    | succ n ih =>
      set w := wSeq n
      set s := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr ih
      have hcalc : wSeq (n + 1) 0 ^ 2 + wSeq (n + 1) 1 ^ 2 =
          (1 - η * lam) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) + η ^ 2 / (w 0 ^ 2 + w 1 ^ 2) := by
        change ((1 - η * lam) * w 0 + (η / s) * (-w 1 / s)) ^ 2 +
            ((1 - η * lam) * w 1 + (η / s) * (w 0 / s)) ^ 2 = _
        have hs_sq : s ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt ih.le
        have hs4 : s ^ 4 = (w 0 ^ 2 + w 1 ^ 2) ^ 2 := by
          calc s ^ 4 = (s ^ 2) ^ 2 := by ring
            _ = (w 0 ^ 2 + w 1 ^ 2) ^ 2 := by rw [hs_sq]
        field_simp [hs_pos.ne']
        rw [hs_sq, hs4]
        ring
      rw [hcalc]
      linarith [mul_nonneg (sq_nonneg (1 - η * lam)) ih.le, div_pos (sq_pos_of_pos hη) ih]
  have hhom : ∀ c : ℝ, 0 < c → ∀ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      rmsNormToy (scaleW c x) = rmsNormToy x := by
    intro c hc x
    ext i
    have hsi : ∀ j : Fin 2, scaleW c x (Sum.inl j) = c * x (Sum.inl j) := by
      intro j; simp [scaleW, projW]; ring
    have hsr : scaleW c x (Sum.inr 0) = x (Sum.inr 0) := by simp [scaleW, projW]
    simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, hsi, hsr]
    have hsum : (c * x (Sum.inl 0)) * (c * x (Sum.inl 0)) +
        (c * x (Sum.inl 1)) * (c * x (Sum.inl 1)) =
        c ^ 2 * (x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 1) * x (Sum.inl 1)) := by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    by_cases hs : Real.sqrt (x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 1) * x (Sum.inl 1)) = 0
    · simp [hs]
    · field_simp [hc.ne', hs]
  have horth_u : ∀ n, u n 0 * wSeq n 0 + u n 1 * wSeq n 1 = 0 := by
    intro n; simp [u, rot90]; ring
  have hdiff_grad : ∀ n, DifferentiableAt ℝ rmsNormToy (θ n) ∧
      horizField rmsNormToy (u n) (θ n) =
        WithLp.toLp 2 fun x : Fin 2 ⊕ Fin 1 => match x with
          | Sum.inl i => u n i / Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2)
          | Sum.inr 0 => 0 :=
    fun n => rmsNormToy_horizField_orth (wSeq n) (u n) (hw_sq_pos n) (horth_u n)
  have hstep : ∀ n, θ (n + 1) = θ n + η • horizField rmsNormToy (u n) (θ n) -
      (η * lam) • projW (θ n) := by
    intro n
    rw [(hdiff_grad n).2]
    ext x
    cases x with
    | inl i =>
      simp only [θ, wSeq, u, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, projW_apply_inl]
      ring
    | inr j =>
      fin_cases j
      simp [θ, projW]
  have hnorm_sq : ∀ n, ‖projW (θ n)‖ ^ 2 = wSeq n 0 ^ 2 + wSeq n 1 ^ 2 := by
    intro n
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, θ]
  have hW₀ : ‖projW (θ 0)‖ = r₀ := by
    have hsq := hnorm_sq 0
    simp [wSeq] at hsq
    nlinarith [norm_nonneg (projW (θ 0)), hr₀, hsq]
  have hconst_ntk : ∀ n, ‖projW (θ n)‖ ^ 2 * ntk2W rmsNormToy (θ n) (u n) (u n) = 1 := by
    intro n
    rw [hnorm_sq n]
    unfold ntk2W
    rw [(hdiff_grad n).2, PiLp.inner_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [projW_apply_inl, projW_apply_inr, RCLike.inner_apply, conj_trivial,
      mul_zero, add_zero, u, rot90]
    have hp := hw_sq_pos n
    have hs_sq : (Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2)) ^ 2 = wSeq n 0 ^ 2 + wSeq n 1 ^ 2 :=
      Real.sq_sqrt hp.le
    have hs4 : (Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2)) ^ 4 = (wSeq n 0 ^ 2 + wSeq n 1 ^ 2) ^ 2 := by
      calc (Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2)) ^ 4
          = ((Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2)) ^ 2) ^ 2 := by ring
        _ = (wSeq n 0 ^ 2 + wSeq n 1 ^ 2) ^ 2 := by rw [hs_sq]
    have hs_ne : Real.sqrt (wSeq n 0 ^ 2 + wSeq n 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp [hs_ne, hp.ne']
    rw [hs4]
    ring
  have hmulti := sgwd_multistep_zero_homog_convergence θ u hη hlam hηlam hne1 (by norm_num : (0 : ℝ) < 1)
    (by rw [hW₀]; exact hr₀) (fun n => (hdiff_grad n).1) hhom hstep hconst_ntk
  refine ⟨θ, u, hW₀, hstep, ?_, hmulti.2.2⟩
  intro n
  simpa [hW₀] using hmulti.1 n

end SGDWGlobalConvergence

/-! ### 2. Frobenius-Normalized SGDW / Idealized Unit-RMS Step (`√(η/λ)` Law, Zero Leakage) -/

section NormalizedSGDW

/-- Frobenius-normalized (or `α`-scaled unit-RMS) step `α • g / ‖g‖`. -/
noncomputable def frobNormStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (g : E) : E := (α / ‖g‖) • g

/-- Exact affine squared-norm recursion `u_{n+1} = a u_n + stepSq`. -/
noncomputable def normSgdwIter (a stepSq u₀ : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => a * normSgdwIter a stepSq u₀ n + stepSq

/-- Exact normalized-SGDW equilibrium radius `r_* = α √(η / (λ(2 - ηλ)))` (independent of `c`). -/
noncomputable def normEqRadius (η lam α : ℝ) : ℝ :=
  α * Real.sqrt (η / (lam * (2 - η * lam)))

/-- Unconditional zero radial leakage of any Frobenius-normalized gradient step on a 0-homogeneous map. -/
theorem inner_rad_frobNormStep_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (α : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ) :
    inner ℝ (projW θ) (frobNormStep α (projW (horizField Φ u θ))) = 0 := by
  unfold frobNormStep
  rw [inner_smul_right, ← inner_projW_left, projW_idem,
    inner_rad_horizField_eq_zero hΦ hhom u, mul_zero]

/-- Exact one-step squared norm for Frobenius-normalized SGDW (`g ≠ 0`):
`‖W'‖² = (1 - ηλ)² ‖W‖² + η² α²`, completely independent of the NTK curvature `K_W^{(2)}`. -/
theorem norm_sq_W_frobNorm_sgd_wd_step
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (η lam α : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ)
    (hg : projW (horizField Φ u θ) ≠ 0) :
    ‖projW (θ + η • frobNormStep α (projW (horizField Φ u θ)) - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * α ^ 2 := by
  set g := projW (horizField Φ u θ)
  have hpg : projW g = g := projW_idem _
  have hproj : projW (θ + η • frobNormStep α g - (η * lam) • projW θ) =
      (1 - η * lam) • projW θ + η • frobNormStep α g := by
    simp only [map_sub, map_add, map_smul, frobNormStep, projW_idem, hpg, sub_smul, one_smul]
    abel
  rw [hproj, ← real_inner_self_eq_norm_sq]
  have horth : inner ℝ (projW θ) (frobNormStep α g) = 0 :=
    inner_rad_frobNormStep_eq_zero u α hΦ hhom
  have horth' : inner ℝ (frobNormStep α g) (projW θ) = 0 := by
    rw [real_inner_comm]; exact horth
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  have hstep_sq : inner ℝ (frobNormStep α g) (frobNormStep α g) = α ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    unfold frobNormStep
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hgn)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth', hstep_sq, mul_zero, add_zero, zero_add]
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Closed-form geometric formula for affine normalized-SGDW recursion:
`u_n - u_* = a^n (u₀ - u_*)`. -/
theorem normSgdw_exact_formula (a stepSq u₀ uStar : ℝ) (hfix : a * uStar + stepSq = uStar) :
    ∀ n : ℕ, normSgdwIter a stepSq u₀ n - uStar = a ^ n * (u₀ - uStar)
  | 0 => by simp [normSgdwIter]
  | n + 1 => by
    have ih := normSgdw_exact_formula a stepSq u₀ uStar hfix n
    change a * normSgdwIter a stepSq u₀ n + stepSq - uStar = a ^ (n + 1) * (u₀ - uStar)
    calc a * normSgdwIter a stepSq u₀ n + stepSq - uStar
        = a * (normSgdwIter a stepSq u₀ n - uStar) := by linarith
      _ = a * (a ^ n * (u₀ - uStar)) := by rw [ih]
      _ = a ^ (n + 1) * (u₀ - uStar) := by ring

/-- **Global Geometric Convergence of Frobenius-Normalized SGDW**: holds for ALL `0 < ηλ < 2`,
**including `ηλ = 1`** (no period-2 oscillation!), converging to `r_* = α √(η/(λ(2-ηλ)))`. -/
theorem normSgdw_global_convergence {η lam α u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hα : 0 < α) (hu₀ : 0 ≤ u₀) :
    let a := (1 - η * lam) ^ 2
    let stepSq := η ^ 2 * α ^ 2
    let uStar := (normEqRadius η lam α) ^ 2
    let u := normSgdwIter a stepSq u₀
    uStar = η * α ^ 2 / (lam * (2 - η * lam)) ∧
    (∀ n, u n - uStar = (1 - η * lam) ^ (2 * n) * (u₀ - uStar)) ∧
    Tendsto u atTop (nhds uStar) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (normEqRadius η lam α)) := by
  intro a stepSq uStar u
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam (by linarith)
  have huStar_eq : uStar = η * α ^ 2 / (lam * (2 - η * lam)) := by
    dsimp only [uStar, normEqRadius]
    rw [mul_pow, Real.sq_sqrt (div_pos hη hden_pos).le]
    ring
  have hfix : a * uStar + stepSq = uStar := by
    rw [huStar_eq]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h2_ne : 2 - η * lam ≠ 0 := by linarith
    dsimp only [a, stepSq]
    field_simp [hlam_ne, h2_ne]
    ring
  have hexact : ∀ n, u n - uStar = (1 - η * lam) ^ (2 * n) * (u₀ - uStar) := by
    intro n
    rw [normSgdw_exact_formula a stepSq u₀ uStar hfix n]
    dsimp only [a]
    rw [pow_mul]
  have ha_nn : 0 ≤ a := sq_nonneg _
  have ha_lt : a < 1 := by
    have hlo : -1 < 1 - η * lam := by linarith
    have hhi : 1 - η * lam < 1 := by nlinarith
    nlinarith
  have ht_u : Tendsto u atTop (nhds uStar) := by
    have h0 : Tendsto (fun n : ℕ => a ^ n * (u₀ - uStar)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha_nn ha_lt).mul_const (u₀ - uStar)
    have h1 : Tendsto (fun n : ℕ => a ^ n * (u₀ - uStar) + uStar) atTop (nhds uStar) := by
      simpa only [zero_add] using h0.add_const uStar
    exact h1.congr fun n => by
      have hf := normSgdw_exact_formula a stepSq u₀ uStar hfix n
      linarith
  have ht_r : Tendsto (fun n => Real.sqrt (u n)) atTop (nhds (normEqRadius η lam α)) := by
    have hrt := (Real.continuous_sqrt.tendsto uStar).comp ht_u
    have hr_nn : 0 ≤ normEqRadius η lam α := mul_nonneg hα.le (Real.sqrt_nonneg _)
    simpa only [Function.comp_def, uStar, Real.sqrt_sq hr_nn] using hrt
  exact ⟨huStar_eq, hexact, ht_u, ht_r⟩

/-- Sharp contrast with SGDW: at `ηλ = 1`, Frobenius-normalized SGDW converges in **1 exact step**. -/
theorem normSgdw_eta_lam_one_exact_onestep {η lam α u₀ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (h1 : η * lam = 1) :
    normSgdwIter ((1 - η * lam) ^ 2) (η ^ 2 * α ^ 2) u₀ 1 = (normEqRadius η lam α) ^ 2 := by
  change (1 - η * lam) ^ 2 * u₀ + η ^ 2 * α ^ 2 = (α * Real.sqrt (η / (lam * (2 - η * lam)))) ^ 2
  rw [h1, mul_pow, Real.sq_sqrt (div_nonneg hη.le (by linarith))]
  have hη_eq : η = lam⁻¹ := by
    have : η * lam = 1 := h1; field_simp [hlam.ne'] at this ⊢; linarith
  rw [hη_eq]; field_simp [hlam.ne']; ring

/-- Unit-RMS specialization (`α = √d`): `r_* = √(η d / (λ(2 - ηλ)))`. -/
theorem normSgdw_unit_rms_specialization {η lam : ℝ} {d : ℕ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    normEqRadius η lam (Real.sqrt (d : ℝ)) = Real.sqrt (η * (d : ℝ) / (lam * (2 - η * lam))) := by
  unfold normEqRadius
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  congr 1; ring

end NormalizedSGDW

/-! ### 3. Elementwise SignSGD / AdamW Radial Leakage -/

section SignSGDRadialLeakage

/-- Elementwise sign function returning `+1`, `-1`, or `0`. -/
noncomputable def elemSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Elementwise sign applied to a vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => elemSign (v i)

/-- General discrete decoupled-WD squared-norm identity revealing the radial cross term
`2 η (1 - ηλ) ⟨W, s⟩`. -/
theorem norm_sq_W_general_step {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ s : EuclideanSpace ℝ (dW ⊕ dR)) (η lam : ℝ) :
    ‖projW (θ + η • s - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 +
        2 * η * (1 - η * lam) * inner ℝ (projW θ) (projW s) +
        η ^ 2 * ‖projW s‖ ^ 2 := by
  have hproj : projW (θ + η • s - (η * lam) • projW θ) =
      (1 - η * lam) • projW θ + η • projW s := by
    simp only [map_sub, map_add, map_smul, projW_idem, sub_smul, one_smul]
    abel
  rw [hproj, ← real_inner_self_eq_norm_sq]
  have hcomm : inner ℝ (projW s) (projW θ) = inner ℝ (projW θ) (projW s) := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hcomm, real_inner_self_eq_norm_sq]
  ring

/-- Squared norm of `signVec v` equals the number of nonzero entries of `v`. -/
theorem norm_sq_signVec_eq_card {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖signVec v‖ ^ 2 = ((Finset.univ.filter fun i : Fin d => v i ≠ 0).card : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [signVec, RCLike.inner_apply, conj_trivial, elemSign]
  by_cases hp : 0 < v i
  · simp [hp, hp.ne']
  · by_cases hn : v i < 0
    · simp [hp, hn, hn.ne]
    · have hz : v i = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
      simp [hz]

/-- When every entry of `v` is nonzero, `‖signVec v‖² = d`. -/
theorem norm_sq_signVec_eq_dim {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : ∀ i, v i ≠ 0) :
    ‖signVec v‖ ^ 2 = (d : ℝ) := by
  rw [norm_sq_signVec_eq_card]
  simp [hv]

/-- Concrete `d = 2` witness on C03's `rmsNormToy`: at `θ = ((2, 1), 1)` with `u± = ±(1, -2)`,
exact gradient satisfies `⟨W, g±⟩ = 0` (C03), yet `signVec` leaks radially with
`⟨W, sign(g+)⟩ = +1` (outward kick) and `⟨W, sign(g-)⟩ = -1` (inward kick)! -/
theorem rmsNormToy_signsgd_radial_leakage_witness {η lam : ℝ}
    (hη : 0 < η) (hηlam : η * lam < 1) :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 2 | 1 => 1
    let θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => w i | Sum.inr 0 => 1
    let uPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => -2
    let uNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => -1 | 1 => 2
    let gPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => horizField rmsNormToy uPos θ (Sum.inl i)
    let gNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => horizField rmsNormToy uNeg θ (Sum.inl i)
    let sPos : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => signVec gPos i | Sum.inr 0 => 0
    let sNeg : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with | Sum.inl i => signVec gNeg i | Sum.inr 0 => 0
    inner ℝ w gPos = 0 ∧ inner ℝ w gNeg = 0 ∧
    inner ℝ w (signVec gPos) = 1 ∧ inner ℝ w (signVec gNeg) = -1 ∧
    ‖projW (θ + η • sPos - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 + 2 * η * (1 - η * lam) + 2 * η ^ 2 ∧
    ‖projW (θ + η • sNeg - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 - 2 * η * (1 - η * lam) + 2 * η ^ 2 ∧
    (1 - η * lam) ^ 2 * 5 + 2 * η ^ 2 < ‖projW (θ + η • sPos - (η * lam) • projW θ)‖ ^ 2 ∧
    ‖projW (θ + η • sNeg - (η * lam) • projW θ)‖ ^ 2 < (1 - η * lam) ^ 2 * 5 + 2 * η ^ 2 := by
  intro w θ uPos uNeg gPos gNeg sPos sNeg
  have hw_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by simp [w]; norm_num
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgp_eq : horizField rmsNormToy uPos θ =
      WithLp.toLp 2 fun x => match x with | Sum.inl i => uPos i / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) | Sum.inr 0 => 0 :=
    (rmsNormToy_horizField_orth w uPos hw_pos (by simp [w, uPos])).2
  have hgn_eq : horizField rmsNormToy uNeg θ =
      WithLp.toLp 2 fun x => match x with | Sum.inl i => uNeg i / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) | Sum.inr 0 => 0 :=
    (rmsNormToy_horizField_orth w uNeg hw_pos (by simp [w, uNeg])).2
  have hgp0 : gPos 0 = 1 / Real.sqrt 5 := by
    change (horizField rmsNormToy uPos θ) (Sum.inl 0) = 1 / Real.sqrt 5
    rw [hgp_eq]; simp [uPos, w]; norm_num
  have hgp1 : gPos 1 = -2 / Real.sqrt 5 := by
    change (horizField rmsNormToy uPos θ) (Sum.inl 1) = -2 / Real.sqrt 5
    rw [hgp_eq]; simp [uPos, w]; norm_num
  have hgn0 : gNeg 0 = -1 / Real.sqrt 5 := by
    change (horizField rmsNormToy uNeg θ) (Sum.inl 0) = -1 / Real.sqrt 5
    rw [hgn_eq]; simp [uNeg, w]; norm_num
  have hgn1 : gNeg 1 = 2 / Real.sqrt 5 := by
    change (horizField rmsNormToy uNeg θ) (Sum.inl 1) = 2 / Real.sqrt 5
    rw [hgn_eq]; simp [uNeg, w]; norm_num
  have hspos0 : signVec gPos 0 = 1 := by
    simp only [signVec, hgp0, elemSign]
    simp
  have hspos1 : signVec gPos 1 = -1 := by
    simp only [signVec, hgp1, elemSign]
    have h1 : ¬ 0 < -2 / Real.sqrt 5 := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hsqrt5_pos.le)
    have h2 : -2 / Real.sqrt 5 < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt5_pos
    simp [h1, h2]
  have hsneg0 : signVec gNeg 0 = -1 := by
    simp only [signVec, hgn0, elemSign]
    have h1 : ¬ 0 < -1 / Real.sqrt 5 := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) hsqrt5_pos.le)
    have h2 : -1 / Real.sqrt 5 < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt5_pos
    simp [h1, h2]
  have hsneg1 : signVec gNeg 1 = 1 := by
    simp only [signVec, hgn1, elemSign]
    simp
  have horth_p : inner ℝ w gPos = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, hgp0, hgp1]; ring
  have horth_n : inner ℝ w gNeg = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, hgn0, hgn1]; ring
  have hleak_p : inner ℝ w (signVec gPos) = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, hspos0, hspos1]; norm_num
  have hleak_n : inner ℝ w (signVec gNeg) = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w, hsneg0, hsneg1]; norm_num
  have hW_sq : ‖projW θ‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, θ, w]; norm_num
  have hsp_sq : ‖projW sPos‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, sPos, hspos0, hspos1]; norm_num
  have hsn_sq : ‖projW sNeg‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, sNeg, hsneg0, hsneg1]; norm_num
  have hip_p : inner ℝ (projW θ) (projW sPos) = 1 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, θ, w, sPos, hspos0, hspos1]; norm_num
  have hip_n : inner ℝ (projW θ) (projW sNeg) = -1 := by
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW, θ, w, sNeg, hsneg0, hsneg1]; norm_num
  have hstep_p : ‖projW (θ + η • sPos - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 + 2 * η * (1 - η * lam) + 2 * η ^ 2 := by
    rw [norm_sq_W_general_step, hW_sq, hsp_sq, hip_p]; ring
  have hstep_n : ‖projW (θ + η • sNeg - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * 5 - 2 * η * (1 - η * lam) + 2 * η ^ 2 := by
    rw [norm_sq_W_general_step, hW_sq, hsn_sq, hip_n]; ring
  have hcross_pos : 0 < 2 * η * (1 - η * lam) := mul_pos (mul_pos (by norm_num) hη) (by linarith)
  exact ⟨horth_p, horth_n, hleak_p, hleak_n, hstep_p, hstep_n,
    by linarith [hstep_p, hcross_pos], by linarith [hstep_n, hcross_pos]⟩

end SignSGDRadialLeakage

/-! ### 4. Matrix Factorization `W₂ W₁`: Preconditioning / SignSGD vs. Discrete Muon Polar Step -/

section MuonPolarBalance

/-- Entrywise (Hadamard) product of matrices. -/
def hadamard {m n : Type*} (P A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => P i j * A i j

/-- Entrywise sign of a real matrix. -/
noncomputable def signMat {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => elemSign (A i j)

/-- Concrete `2×2` counterexample: layer-specific diagonal entrywise preconditioning
(`P₁(0,0) = 2`, others `1`) immediately breaks an initially balanced `C = 0` state
(`Ċ(0) = diag(8, 0) ≠ 0`). -/
theorem entrywise_precond_breaks_balance_2x2 :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := W₁
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then 0 else 1
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 2 else 1
    let dW₁ : Matrix (Fin 2) (Fin 2) ℝ := hadamard P₁ (horizStep1 W₂ U)
    let dW₂ : Matrix (Fin 2) (Fin 2) ℝ := horizStep2 W₁ U
    let Cdot := (dW₁ * W₁ᵀ + W₁ * dW₁ᵀ) - (dW₂ᵀ * W₂ + W₂ᵀ * dW₂)
    imbalance W₁ W₂ = 0 ∧ Cdot 0 0 = 8 ∧ Cdot ≠ 0 ∧
    (∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 0 = 8 * η + 16 * η ^ 2) := by
  intro W₁ W₂ U P₁ dW₁ dW₂ Cdot
  have h0 : imbalance W₁ W₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [imbalance, W₁, W₂, Matrix.mul_apply]
  have h00 : Cdot 0 0 = 8 := by
    simp [Cdot, dW₁, dW₂, hadamard, P₁, horizStep1, horizStep2, W₁, W₂, U,
      Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hne : Cdot ≠ 0 := by intro h; have := congrArg (fun M => M 0 0) h; simp [h00] at this
  have hstep : ∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 0 = 8 * η + 16 * η ^ 2 := by
    intro η
    simp [imbalance, dW₁, dW₂, hadamard, P₁, horizStep1, horizStep2, W₁, W₂, U,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact ⟨h0, h00, hne, hstep⟩

/-- Concrete `2×2` counterexample: elementwise SignSGD breaks an initially balanced `C = 0` state
even though `sign(G₁) = sign(G₂) = [[1, 1], [0, 1]]`, giving `Ċ(0) = [[0, -1], [-1, 0]] ≠ 0` and
discrete step `C'(0, 1) = -η ≠ 0` for all `η > 0`. -/
theorem signsgd_breaks_balance_2x2 :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := W₁
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 1 ∧ j = 0 then 0 else 1
    let dW₁ : Matrix (Fin 2) (Fin 2) ℝ := signMat (horizStep1 W₂ U)
    let dW₂ : Matrix (Fin 2) (Fin 2) ℝ := signMat (horizStep2 W₁ U)
    let Cdot := (dW₁ * W₁ᵀ + W₁ * dW₁ᵀ) - (dW₂ᵀ * W₂ + W₂ᵀ * dW₂)
    imbalance W₁ W₂ = 0 ∧
    dW₁ = dW₂ ∧
    Cdot 0 0 = 0 ∧ Cdot 0 1 = -1 ∧ Cdot 1 0 = -1 ∧ Cdot 1 1 = 0 ∧ Cdot ≠ 0 ∧
    (∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 1 = -η) := by
  intro W₁ W₂ U dW₁ dW₂ Cdot
  have hS : ∀ i j : Fin 2, dW₁ i j = if i = 1 ∧ j = 0 then 0 else 1 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [dW₁, signMat, elemSign, horizStep1, W₁, W₂, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hS2 : ∀ i j : Fin 2, dW₂ i j = if i = 1 ∧ j = 0 then 0 else 1 := by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [dW₂, signMat, elemSign, horizStep2, W₁, U, Matrix.mul_apply, Fin.sum_univ_two]
  have heq : dW₁ = dW₂ := by ext i j; rw [hS, hS2]
  have h0 : imbalance W₁ W₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [imbalance, W₁, W₂, Matrix.mul_apply]
  have h00 : Cdot 0 0 = 0 := by
    simp [Cdot, hS, hS2, W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : Cdot 0 1 = -1 := by
    simp [Cdot, hS, hS2, W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h10 : Cdot 1 0 = -1 := by
    simp [Cdot, hS, hS2, W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have h11 : Cdot 1 1 = 0 := by
    simp [Cdot, hS, hS2, W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : Cdot ≠ 0 := by intro h; have := congrArg (fun M => M 0 1) h; simp [h01] at this
  have hstep : ∀ η : ℝ, imbalance (W₁ + η • dW₁) (W₂ + η • dW₂) 0 1 = -η := by
    intro η
    simp [imbalance, hS, hS2, W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact ⟨h0, heq, h00, h01, h10, h11, hne, hstep⟩

/-- Symmetric positive definite real square matrix. -/
def IsSPD {r : Type*} [Fintype r] (S : Matrix r r ℝ) : Prop :=
  Sᵀ = S ∧ ∀ v : r → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)

/-- Right polar decomposition `A = P * S` with orthogonal `P` and symmetric positive definite `S`. -/
def IsPolarDecomp {r : Type*} [Fintype r] [DecidableEq r] (A P S : Matrix r r ℝ) : Prop :=
  P * Pᵀ = 1 ∧ Pᵀ * P = 1 ∧ IsSPD S ∧ A = P * S

lemma isSPD_mulVec_injective {r : Type*} [Fintype r] {S : Matrix r r ℝ} (hS : IsSPD S)
    {v : r → ℝ} (hv : S.mulVec v = 0) : v = 0 := by
  by_contra hne
  have hpos := hS.2 v hne
  rw [hv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

lemma isSPD_isUnit {r : Type*} [Fintype r] [DecidableEq r] {S : Matrix r r ℝ} (hS : IsSPD S) :
    IsUnit S := by
  have hinj : Function.Injective S.mulVecLin := by
    intro x y hxy
    have h0 : S.mulVec (x - y) = 0 := by
      change S.mulVecLin (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (isSPD_mulVec_injective hS h0)
  have hsurj : Function.Surjective S.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e : (r → ℝ) ≃ₗ[ℝ] (r → ℝ) := LinearEquiv.ofBijective S.mulVecLin ⟨hinj, hsurj⟩
  let T : Matrix r r ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hST : S * T = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro v
    change (S * T).mulVec v = (1 : Matrix r r ℝ).mulVec v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hTv : T.mulVec v = e.symm v := by
      change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) v = e.symm v
      rw [Matrix.toLin'_toMatrix']
      rfl
    rw [hTv]
    exact e.apply_symm_apply v
  have hTS : T * S = 1 := Matrix.mul_eq_one_comm.mp hST
  exact ⟨⟨S, T, hST, hTS⟩, rfl⟩

lemma isSPD_add_smul_one {r : Type*} [Fintype r] [DecidableEq r] {S : Matrix r r ℝ} (hS : IsSPD S)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsSPD (S + μ • 1) := by
  refine ⟨by simp [hS.1], fun v hv => ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  linarith [hS.2 v hv, mul_nonneg hμ hnn]

lemma isSPD_smul {r : Type*} [Fintype r] {S : Matrix r r ℝ} (hS : IsSPD S) {c : ℝ} (hc : 0 < c) :
    IsSPD (c • S) := by
  refine ⟨by simp [hS.1], fun v hv => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hS.2 v hv)

lemma isSPD_conj_orth {r : Type*} [Fintype r] [DecidableEq r] {S Q : Matrix r r ℝ} (hS : IsSPD S)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) : IsSPD (Q * S * Qᵀ) := by
  refine ⟨by simp [Matrix.transpose_mul, Matrix.mul_assoc, hS.1], fun v hv => ?_⟩
  set w := Qᵀ.mulVec v
  have hw_ne : w ≠ 0 := by
    intro hw
    apply hv
    calc v = (1 : Matrix r r ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (Q * Qᵀ).mulVec v := by rw [hQ1]
      _ = Q.mulVec w := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have heq : dotProduct v ((Q * S * Qᵀ).mulVec v) = dotProduct w (S.mulVec w) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvQ : Matrix.vecMul v Q = w := by
      ext i; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvQ]
  rw [heq]
  exact hS.2 w hw_ne

/-- Helper unpacking Mathlib's real spectral theorem into plain transpose/diagonal form. -/
lemma real_symm_spectral {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℝ} (hA : Aᵀ = A) :
    ∃ (U : Matrix r r ℝ) (d : r → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal d * Uᵀ := by
  have hH : A.IsHermitian := by
    change Aᴴ = A
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  let U : Matrix r r ℝ := hH.eigenvectorUnitary.1
  let d : r → ℝ := hH.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup r ℝ := hH.eigenvectorUnitary.2
  have h1 : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    change U * Uᴴ = 1 at h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h2 : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    change Uᴴ * U = 1 at h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change A = U * Matrix.diagonal (RCLike.ofReal ∘ d) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  exact ⟨U, d, h1, h2, hspec⟩

/-- Uniqueness of the SPD square root: `S₁² = S₂²` implies `S₁ = S₂` for any SPD `S₁, S₂`. -/
theorem isSPD_sq_unique {r : Type*} [Fintype r] [DecidableEq r] {S₁ S₂ : Matrix r r ℝ}
    (hS₁ : IsSPD S₁) (hS₂ : IsSPD S₂) (hsq : S₁ * S₁ = S₂ * S₂) : S₁ = S₂ := by
  rcases real_symm_spectral hS₂.1 with ⟨U, d, hU1, hU2, hspec⟩
  have hcol : ∀ i : r, S₁.mulVec (fun j => U j i) = S₂.mulVec (fun j => U j i) := by
    intro i
    set v : r → ℝ := fun j => U j i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix r r ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := by intro h; rw [h, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have heig : S₂.mulVec v = d i • v := by
      have hmul : S₂ * U = U * Matrix.diagonal d := by
        calc S₂ * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix r r ℝ => M j i) hmul
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
    have hd_pos : 0 < d i := by
      have h := hS₂.2 v hv_ne
      rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h
      exact h
    have hprod_zero : (S₁ + d i • 1).mulVec ((S₁ - d i • 1).mulVec v) = 0 := by
      rw [Matrix.mulVec_mulVec]
      have hfac : (S₁ + d i • 1) * (S₁ - d i • 1) = S₁ * S₁ - (d i ^ 2) • 1 := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
        simp only [one_pow, ← sq]
        abel
      rw [hfac, hsq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig,
        smul_smul, Matrix.smul_mulVec, Matrix.one_mulVec, ← sq, sub_self]
    have hsub_zero : (S₁ - d i • 1).mulVec v = 0 :=
      isSPD_mulVec_injective (isSPD_add_smul_one hS₁ hd_pos.le) hprod_zero
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub_zero
    rw [hsub_zero, heig]
  have hmul_eq : S₁ * U = S₂ * U := by
    ext j i
    have h := congrFun (hcol i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  calc S₁ = S₁ * (U * Uᵀ) := by rw [hU1, Matrix.mul_one]
    _ = (S₁ * U) * Uᵀ := by rw [Matrix.mul_assoc]
    _ = (S₂ * U) * Uᵀ := by rw [hmul_eq]
    _ = S₂ * (U * Uᵀ) := by rw [Matrix.mul_assoc]
    _ = S₂ := by rw [hU1, Matrix.mul_one]

/-- Uniqueness of the polar decomposition for any square real matrix (since `S` is SPD, hence invertible). -/
theorem isPolarDecomp_unique {r : Type*} [Fintype r] [DecidableEq r] {A P₁ S₁ P₂ S₂ : Matrix r r ℝ}
    (h1 : IsPolarDecomp A P₁ S₁) (h2 : IsPolarDecomp A P₂ S₂) : P₁ = P₂ ∧ S₁ = S₂ := by
  have hsq : S₁ * S₁ = S₂ * S₂ := by
    have ha : Aᵀ * A = S₁ * S₁ := by
      rw [h1.2.2.2, Matrix.transpose_mul, h1.2.2.1.1, Matrix.mul_assoc,
        ← Matrix.mul_assoc P₁ᵀ P₁ S₁, h1.2.1, Matrix.one_mul]
    have hb : Aᵀ * A = S₂ * S₂ := by
      rw [h2.2.2.2, Matrix.transpose_mul, h2.2.2.1.1, Matrix.mul_assoc,
        ← Matrix.mul_assoc P₂ᵀ P₂ S₂, h2.2.1, Matrix.one_mul]
    rw [← ha, hb]
  have hS : S₁ = S₂ := isSPD_sq_unique h1.2.2.1 h2.2.2.1 hsq
  subst hS
  have hPS : P₁ * S₁ = P₂ * S₁ := by rw [← h1.2.2.2, h2.2.2.2]
  have hu : IsUnit S₁ := isSPD_isUnit h1.2.2.1
  rcases hu with ⟨uS, huS⟩
  have hP : P₁ = P₂ := by
    have := congrArg (fun M => M * (uS⁻¹ : Matrix r r ℝ)) hPS
    simpa [← huS, Matrix.mul_assoc] using this
  exact ⟨hP, rfl⟩

/-- Existence of the right polar decomposition for every invertible real square matrix `A`. -/
theorem exists_isPolarDecomp {r : Type*} [Fintype r] [DecidableEq r] {A : Matrix r r ℝ}
    (hA : IsUnit A) : ∃ P S : Matrix r r ℝ, IsPolarDecomp A P S := by
  have hG_sym : (Aᵀ * A)ᵀ = Aᵀ * A := by simp [Matrix.transpose_mul]
  rcases real_symm_spectral hG_sym with ⟨U, d, hU1, hU2, hspec⟩
  have hA_inj : ∀ v : r → ℝ, A.mulVec v = 0 → v = 0 := by
    intro v hv
    rcases hA with ⟨uA, huA⟩
    have hinv : (↑(uA⁻¹) : Matrix r r ℝ) * A = 1 := by
      rw [← huA]; exact Units.inv_mul uA
    calc v = (1 : Matrix r r ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((↑(uA⁻¹) : Matrix r r ℝ) * A).mulVec v := by rw [hinv]
      _ = (↑(uA⁻¹) : Matrix r r ℝ).mulVec (A.mulVec v) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  have hd_pos : ∀ i : r, 0 < d i := by
    intro i
    set v : r → ℝ := fun j => U j i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix r r ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := by intro h; rw [h, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have hAv_ne : A.mulVec v ≠ 0 := fun h => hv_ne (hA_inj v h)
    have hquad_pos : 0 < dotProduct v ((Aᵀ * A).mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (by
        intro h0
        apply hAv_ne; ext k
        have hsum := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A.mulVec v j))
          |>.mp h0.symm k (Finset.mem_univ k)
        exact mul_self_eq_zero.mp hsum)
    have heig : (Aᵀ * A).mulVec v = d i • v := by
      have hmul : (Aᵀ * A) * U = U * Matrix.diagonal d := by
        calc (Aᵀ * A) * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix r r ℝ => M j i) hmul
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
    rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hquad_pos
    exact hquad_pos
  let S : Matrix r r ℝ := U * Matrix.diagonal (fun i => Real.sqrt (d i)) * Uᵀ
  let Sinv : Matrix r r ℝ := U * Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * Uᵀ
  have hS_sym : Sᵀ = S := by simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSinv_sym : Sinvᵀ = Sinv := by simp [Sinv, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS_spd : IsSPD S := by
    refine ⟨hS_sym, fun v hv => ?_⟩
    set w := Uᵀ.mulVec v
    have hw_ne : w ≠ 0 := by
      intro hw; apply hv
      calc v = (U * Uᵀ).mulVec v := by rw [hU1, Matrix.one_mulVec]
        _ = U.mulVec w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw, Matrix.mulVec_zero]
    have heq : dotProduct v (S.mulVec v) = ∑ i : r, Real.sqrt (d i) * (w i * w i) := by
      have h1 : dotProduct v (S.mulVec v) = dotProduct w ((Matrix.diagonal (fun i => Real.sqrt (d i))).mulVec w) := by
        rw [show S = U * (Matrix.diagonal (fun i => Real.sqrt (d i)) * Uᵀ) by
          simp only [S, Matrix.mul_assoc],
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hvU : Matrix.vecMul v U = w := by
          ext i; simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hvU]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    have hex : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw_ne
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.sum_pos' (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (Real.sqrt_pos.mpr (hd_pos i₀)) (mul_self_pos.mpr hi₀)⟩
  have hS_sq : S * S = Aᵀ * A := by
    rw [hspec]
    calc S * S
        = U * Matrix.diagonal (fun i => Real.sqrt (d i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (d i)) * Uᵀ := by simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => Real.sqrt (d i))) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [Real.mul_self_sqrt (hd_pos i).le]
          · simp [hij]
  have hS_inv : S * Sinv = 1 := by
    calc S * Sinv
        = U * Matrix.diagonal (fun i => Real.sqrt (d i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * Uᵀ := by
          simp only [S, Sinv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹)) * Uᵀ := by
          rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [(Real.sqrt_pos.mpr (hd_pos i)).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  have hSinv_S : Sinv * S = 1 := Matrix.mul_eq_one_comm.mp hS_inv
  let P : Matrix r r ℝ := A * Sinv
  have hPT_P : Pᵀ * P = 1 := by
    calc Pᵀ * P
        = Sinvᵀ * (Aᵀ * A) * Sinv := by simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Sinv * (S * S) * Sinv := by rw [hSinv_sym, hS_sq]
      _ = (Sinv * S) * (S * Sinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSinv_S, hS_inv, Matrix.mul_one]
  have hP_PT : P * Pᵀ = 1 := Matrix.mul_eq_one_comm.mp hPT_P
  have hA_eq : A = P * S := by
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (Sinv * S) := by rw [hSinv_S]
      _ = P * S := by simp only [P, Matrix.mul_assoc]
  exact ⟨P, S, hP_PT, hPT_P, hS_spd, hA_eq⟩

/-- **Exact All-Orders Balance Preservation of Discrete Muon Polar Step**:
For any orthogonal-balanced square factors `W₁ = r₀ Q₁, W₂ = r₀ Q₂` (`r₀ > 0, Q₁, Q₂ ∈ O(r)`),
any invertible costate `U`, and ANY `η, λ ∈ ℝ`, the discrete Muon polar step
`W₁' = (1 - ηλ) W₁ + η polar(W₂ᵀ U)`, `W₂' = (1 - ηλ) W₂ + η polar(U W₁ᵀ)`
preserves exact balance `C' = 0` **to ALL orders in `η` and `λ`** (both `O(η)` and `O(η²)` terms). -/
theorem muon_polar_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {Q₁ Q₂ U P₁ S₁ P₂ S₂ : Matrix r r ℝ} {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hU : IsUnit U)
    (hpol₁ : IsPolarDecomp (horizStep1 (r₀ • Q₂) U) P₁ S₁)
    (hpol₂ : IsPolarDecomp (horizStep2 (r₀ • Q₁) U) P₂ S₂) :
    let W₁ := r₀ • Q₁
    let W₂ := r₀ • Q₂
    let W₁' := (1 - η * lam) • W₁ + η • P₁
    let W₂' := (1 - η * lam) • W₂ + η • P₂
    imbalance W₁ W₂ = 0 ∧ imbalance W₁' W₂' = 0 := by
  intro W₁ W₂ W₁' W₂'
  rcases exists_isPolarDecomp hU with ⟨QU, SU, hQU1, hQU2, hSU, hU_eq⟩
  have hP₁_cand : IsPolarDecomp (horizStep1 W₂ U) (Q₂ᵀ * QU) (r₀ • SU) := by
    refine ⟨?_, ?_, isSPD_smul hSU hr₀, ?_⟩
    · calc (Q₂ᵀ * QU) * (Q₂ᵀ * QU)ᵀ = Q₂ᵀ * (QU * QUᵀ) * Q₂ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hQU1, Matrix.mul_one, hQ₂']
    · calc (Q₂ᵀ * QU)ᵀ * (Q₂ᵀ * QU) = QUᵀ * (Q₂ * Q₂ᵀ) * QU := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hQ₂, Matrix.mul_one, hQU2]
    · simp only [horizStep1, W₂, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        hU_eq, Matrix.mul_assoc]
  have hP₂_cand : IsPolarDecomp (horizStep2 W₁ U) (QU * Q₁ᵀ) (r₀ • (Q₁ * SU * Q₁ᵀ)) := by
    refine ⟨?_, ?_, isSPD_smul (isSPD_conj_orth hSU hQ₁ hQ₁') hr₀, ?_⟩
    · calc (QU * Q₁ᵀ) * (QU * Q₁ᵀ)ᵀ = QU * (Q₁ᵀ * Q₁) * QUᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hQ₁', Matrix.mul_one, hQU1]
    · calc (QU * Q₁ᵀ)ᵀ * (QU * Q₁ᵀ) = Q₁ * (QUᵀ * QU) * Q₁ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hQU2, Matrix.mul_one, hQ₁]
    · simp only [horizStep2, W₁, Matrix.transpose_smul, Matrix.mul_smul, hU_eq]
      congr 1
      calc QU * SU * Q₁ᵀ
          = QU * (Q₁ᵀ * Q₁) * SU * Q₁ᵀ := by rw [hQ₁', Matrix.mul_one]
        _ = (QU * Q₁ᵀ) * (Q₁ * SU * Q₁ᵀ) := by simp only [Matrix.mul_assoc]
  have hP₁ : P₁ = Q₂ᵀ * QU := (isPolarDecomp_unique hpol₁ hP₁_cand).1
  have hP₂ : P₂ = QU * Q₁ᵀ := (isPolarDecomp_unique hpol₂ hP₂_cand).1
  have hinit : imbalance W₁ W₂ = 0 := by
    simp only [imbalance, W₁, W₂, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      hQ₁, hQ₂', sub_self]
  have hfinal : imbalance W₁' W₂' = 0 := by
    dsimp only [W₁', W₂']
    rw [hP₁, hP₂]
    simp only [imbalance, W₁, W₂, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    have hO1 : Q₁ * Q₁ᵀ = 1 := hQ₁
    have hO2 : Q₂ᵀ * Q₂ = 1 := hQ₂'
    have hP1sq : Q₂ᵀ * (QU * (QUᵀ * Q₂)) = 1 := by
      rw [← Matrix.mul_assoc QU QUᵀ Q₂, hQU1, Matrix.one_mul, hQ₂']
    have hP2sq : Q₁ * (QUᵀ * (QU * Q₁ᵀ)) = 1 := by
      rw [← Matrix.mul_assoc QUᵀ QU Q₁ᵀ, hQU2, Matrix.one_mul, hQ₁]
    simp only [hO1, hO2, hP1sq, hP2sq, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  exact ⟨hinit, hfinal⟩

/-- Existence-bundled version of `muon_polar_preserves_balance`: no polar factor hypothesis required. -/
theorem muon_polar_exists_and_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {Q₁ Q₂ U : Matrix r r ℝ} {r₀ η lam : ℝ} (hr₀ : 0 < r₀)
    (hQ₁ : Q₁ * Q₁ᵀ = 1) (hQ₁' : Q₁ᵀ * Q₁ = 1)
    (hQ₂ : Q₂ * Q₂ᵀ = 1) (hQ₂' : Q₂ᵀ * Q₂ = 1)
    (hU : IsUnit U) :
    let W₁ := r₀ • Q₁
    let W₂ := r₀ • Q₂
    ∃ P₁ S₁ P₂ S₂ : Matrix r r ℝ,
      IsPolarDecomp (horizStep1 W₂ U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 W₁ U) P₂ S₂ ∧
      imbalance W₁ W₂ = 0 ∧
      imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0 := by
  intro W₁ W₂
  have hW₁_u : IsUnit W₁ := by
    have hQ₁_u : IsUnit Q₁ := ⟨⟨Q₁, Q₁ᵀ, hQ₁, hQ₁'⟩, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det W₁).mpr (by
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hr₀.ne')).mul
        ((Matrix.isUnit_iff_isUnit_det Q₁).mp hQ₁_u))
  have hW₂_u : IsUnit W₂ := by
    have hQ₂_u : IsUnit Q₂ := ⟨⟨Q₂, Q₂ᵀ, hQ₂, hQ₂'⟩, rfl⟩
    exact (Matrix.isUnit_iff_isUnit_det W₂).mpr (by
      rw [Matrix.det_smul]
      exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hr₀.ne')).mul
        ((Matrix.isUnit_iff_isUnit_det Q₂).mp hQ₂_u))
  have hG₁_u : IsUnit (horizStep1 W₂ U) := by
    have hT : IsUnit W₂ᵀ := (Matrix.isUnit_iff_isUnit_det W₂ᵀ).mpr (by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det W₂).mp hW₂_u)
    exact hT.mul hU
  have hG₂_u : IsUnit (horizStep2 W₁ U) := by
    have hT : IsUnit W₁ᵀ := (Matrix.isUnit_iff_isUnit_det W₁ᵀ).mpr (by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det W₁).mp hW₁_u)
    exact hU.mul hT
  rcases exists_isPolarDecomp hG₁_u with ⟨P₁, S₁, hpol₁⟩
  rcases exists_isPolarDecomp hG₂_u with ⟨P₂, S₂, hpol₂⟩
  have hbal := muon_polar_preserves_balance (η := η) (lam := lam) hr₀ hQ₁ hQ₁' hQ₂ hQ₂' hU hpol₁ hpol₂
  exact ⟨P₁, S₁, P₂, S₂, hpol₁, hpol₂, hbal.1, hbal.2⟩

/-- Non-diagonal `2×2` witness for exact Muon polar balance preservation:
`Q₁ = I₂`, `Q₂ = [[0, -1], [1, 0]]` (90° rotation), `r₀ = 2`, `U = [[3, 1], [0, 2]]`
(non-orthogonal upper triangular, `det U = 6 ≠ 0`). -/
theorem muon_polar_2x2_nondiag_witness (η lam : ℝ) :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 2 else 0
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₁
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₂
    ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPolarDecomp (horizStep1 W₂ U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 W₁ U) P₂ S₂ ∧
      imbalance W₁ W₂ = 0 ∧
      imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0 := by
  intro Q₁ Q₂ U W₁ W₂
  have hQ₁ : Q₁ * Q₁ᵀ = 1 := by simp [Q₁]
  have hQ₁' : Q₁ᵀ * Q₁ = 1 := by simp [Q₁]
  have hQ₂ : Q₂ * Q₂ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, Matrix.mul_apply]
  have hQ₂' : Q₂ᵀ * Q₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₂, Matrix.mul_apply]
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by
    rw [Matrix.det_fin_two]; simp [U])
  exact muon_polar_exists_and_preserves_balance (by norm_num : (0 : ℝ) < 2) hQ₁ hQ₁' hQ₂ hQ₂' hU

end MuonPolarBalance

end TheoryLab.NNSubRiemannian
