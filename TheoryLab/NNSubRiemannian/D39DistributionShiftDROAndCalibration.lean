import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# D39 (`D-7` | Level-2 Frontier: Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts):
# Spurious-Shortcut ERM vs. Group-DRO Minimax Optimality, Covariate/Label-Shift Invariance & BBSE Recovery,
# and Strictly Proper Scoring Murphy (1973) Calibration Decomposition

First module in the Level-2 Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts
frontier (`D-7`), closing all 16/16 Level-2 frontiers in `FRAMEWORK.md` Section 6.2!
We prove five core theorems with zero `sorry` and zero custom axioms:

1. **`spurious_shortcut_erm_vs_invariant`**:
   - Gaussian core/spurious model (`x_c = y μ_c + σ_c ε_c`, `x_s = s y μ_s + σ_s ε_s`,
     training correlation `ρ ∈ (-1, 1)`, variances `v_c = σ_c² ≥ 0`, `v_s = σ_s² > 0`):
     - Exact closed-form `2×2` ERM solution `(w_c*, w_s*)` with strict global optimality & uniqueness
       (quadratic completion of the square, zero calculus needed).
     - Exact spurious-weight vanishing iff: `w_s* = 0 ↔ ρ = 0 ∨ v_c = 0`, strictly nonzero for
       `ρ ≠ 0 ∧ v_c > 0`, positive for `ρ > 0 ∧ v_c > 0`, and exact weight ratio formula
       `|w_s* / w_c*| = |ρ| (μ_s / μ_c) v_c / (μ_s² (1 - ρ²) + v_s)`.
     - Exact initial gradient-flow simplicity bias via `HasDerivAt` at `(0, 0)`:
       `|ẇ_s(0)| = |ρ| μ_s`, `|ẇ_c(0)| = μ_c`, so spurious grows faster initially iff `|ρ| μ_s > μ_c`.
     - Exact majority-vs-minority risk gap `R(-1) - R(+1) = 2 w_s μ_s (1 - w_c μ_c)`, strictly
       positive for ERM whenever `ρ > 0 ∧ v_c > 0` (`1 - w_c* μ_c = v_c (μ_s² + v_s) / det > 0`).
     - Exact **unique global Group-DRO minimax solution** `(w_c^inv, 0) = (μ_c / (μ_c² + v_c), 0)`:
       `R(+1) = R(-1) = v_c / (2 (μ_c² + v_c)) ≤ max(R(+1), R(-1))` for ALL `(w_c, w_s)` with
       equality iff `(w_c, w_s) = (w_c^inv, 0)`, strictly beating ERM whenever `ρ ≠ 0 ∧ v_c > 0`!

2. **`group_dro_simplex_duality_and_worst_group`**:
   - Self-contained Gibbs inequality (`klFin p q ≥ 0`, `= 0 ↔ p = q`, allowing boundary zeros `p_i = 0`).
   - Hard linear-simplex minimax equality for any `G + 1` groups: `max_{q ∈ Δ} ∑ q_g r_g = max_g r_g`.
   - Soft entropy-regularized Group-DRO (`τ > 0`): exact Fenchel-Legendre identity
     `softObj r τ q = τ log(Z / (G + 1)) - τ KL(q ‖ q_τ)`, unique softmax maximizer `q_τ`,
     and tight sandwich `max_g r_g - τ log(G + 1) ≤ τ log(Z / (G + 1)) ≤ max_g r_g`.

3. **`covariate_vs_label_shift_invariance_and_bbse`**:
   - Covariate shift: exact finite-support importance-weighting unbiasedness and simultaneous
     Bayes-predictor optimality across arbitrary shifted marginals `p, q`.
   - Binary label shift: exact Saerens et al. (2002) log-odds intercept-only shift (canceling
     class-conditional likelihood ratio `lik₁ / lik₀`).
   - BBSE (Lipton et al. 2018): exact confusion-matrix recovery `C⁻¹ (C π_q) = π_q`.

4. **`proper_scoring_calibration_brier_and_logloss`**:
   - Exact Brier regret `(p - η)²` (strictly minimized iff `p = η`).
   - Exact binary Log-Loss / Cross-Entropy regret `KL(Ber(η) ‖ Ber(p))` (strictly minimized iff `p = η`).
   - Exact Murphy (1973) finite-bin Brier decomposition `∑ w (f - y)² = REL - RES + UNC` for
     bin-constant predictors and binary labels `y ∈ {0, 1}`, with `REL = 0` iff calibrated,
     Cauchy-Schwarz `ECE ≤ √REL`, and constant-predictor zero-resolution calibration baseline.

5. **`shift_dro_calibration_d39_witness`**:
   - Spurious shortcut (`μ_c = 1, μ_s = 1, v_c = 1, v_s = 1/4, ρ = 4/5`: `det = 93/50`,
     `w_c* = 61/186, w_s* = 40/93`, `R_maj = 3673/34596, R_min = 7891/11532` vs invariant `1/4`).
   - Group-DRO sandwich on `r = ![1, 3, 2]` with `τ = 1`.
   - `2×2` BBSE inversion (`C = [[4/5, 1/5], [1/5, 4/5]]`, `π_q = (3/4, 1/4)`, `μ_q = (13/20, 7/20)`)
     and 2-point covariate-shift misspecified-constant gap `1/4`.
   - `K = 2` Murphy Brier decomposition (`cal_sharp`: `REL = 0, RES = 1/16, Brier = 3/16` vs
     `overconf`: `REL = 1/16, RES = 1/16, Brier = 1/4` vs `const`: `REL = 0, RES = 0, Brier = 1/4`).
-/

namespace TheoryLab.NNSubRiemannian.D39

/-! ### Part 1: Spurious-Shortcut ERM vs. Unique Invariant Group-DRO Solution -/

noncomputable def grpRisk (mc ms vc vs s wc ws : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((wc * mc + s * ws * ms - 1) ^ 2 + wc ^ 2 * vc + ws ^ 2 * vs)

noncomputable def trainRisk (mc ms vc vs ρ wc ws : ℝ) : ℝ :=
  ((1 + ρ) / 2) * grpRisk mc ms vc vs 1 wc ws +
  ((1 - ρ) / 2) * grpRisk mc ms vc vs (-1) wc ws

noncomputable def spurDet (mc ms vc vs ρ : ℝ) : ℝ :=
  (mc ^ 2 + vc) * (ms ^ 2 + vs) - ρ ^ 2 * mc ^ 2 * ms ^ 2

theorem spurious_shortcut_erm_vs_invariant (mc ms vc vs ρ : ℝ)
    (hmc : 0 < mc) (hms : 0 < ms) (hvc : 0 ≤ vc) (hvs : 0 < vs) (hρ : |ρ| < 1) :
    let det : ℝ := spurDet mc ms vc vs ρ
    let wcERM : ℝ := mc * (ms ^ 2 * (1 - ρ ^ 2) + vs) / det
    let wsERM : ℝ := ρ * ms * vc / det
    let wcInv : ℝ := mc / (mc ^ 2 + vc)
    -- (a) Strictly positive determinant, ERM global optimality & uniqueness
    0 < det ∧
    (∀ wc ws : ℝ, trainRisk mc ms vc vs ρ wcERM wsERM ≤ trainRisk mc ms vc vs ρ wc ws ∧
      (trainRisk mc ms vc vs ρ wcERM wsERM = trainRisk mc ms vc vs ρ wc ws ↔
        wc = wcERM ∧ ws = wsERM)) ∧
    -- (b) Exact spurious-weight vanishing iff, shortcut dominance & ratio formula
    (wsERM = 0 ↔ ρ = 0 ∨ vc = 0) ∧
    (0 < ρ → 0 < vc → 0 < wsERM) ∧
    (0 < wcERM ∧ |wsERM / wcERM| = |ρ| * (ms / mc) * vc / (ms ^ 2 * (1 - ρ ^ 2) + vs)) ∧
    -- (c) Initial gradient-flow simplicity bias at (0, 0)
    (HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ t 0) (-mc) 0 ∧
     HasDerivAt (fun t : ℝ => trainRisk mc ms vc vs ρ 0 t) (-(ρ * ms)) 0 ∧
     (|-(ρ * ms)| > |-mc| ↔ |ρ| * ms > mc)) ∧
    -- (d) Exact group-risk gap & strict ERM disparity
    (∀ wc ws : ℝ, grpRisk mc ms vc vs (-1) wc ws - grpRisk mc ms vc vs 1 wc ws =
      2 * ws * ms * (1 - wc * mc)) ∧
    (1 - wcERM * mc = vc * (ms ^ 2 + vs) / det) ∧
    (0 < ρ → 0 < vc → grpRisk mc ms vc vs 1 wcERM wsERM < grpRisk mc ms vc vs (-1) wcERM wsERM) ∧
    -- (e) Unique global Group-DRO minimax optimality of (wcInv, 0)
    (grpRisk mc ms vc vs 1 wcInv 0 = vc / (2 * (mc ^ 2 + vc)) ∧
     grpRisk mc ms vc vs (-1) wcInv 0 = vc / (2 * (mc ^ 2 + vc))) ∧
    (∀ wc ws : ℝ,
      grpRisk mc ms vc vs 1 wcInv 0 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ∧
      (grpRisk mc ms vc vs 1 wcInv 0 =
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ↔
          wc = wcInv ∧ ws = 0)) ∧
    (ρ ≠ 0 → 0 < vc →
      max (grpRisk mc ms vc vs 1 wcInv 0) (grpRisk mc ms vc vs (-1) wcInv 0) <
        max (grpRisk mc ms vc vs 1 wcERM wsERM) (grpRisk mc ms vc vs (-1) wcERM wsERM)) := by
  dsimp only
  have hρsq : ρ ^ 2 < 1 := by
    have := mul_self_lt_mul_self (abs_nonneg ρ) hρ
    simpa [sq, sq_abs] using this
  have h1ρ : 0 < 1 - ρ ^ 2 := by linarith
  have hA_pos : 0 < mc ^ 2 + vc := by nlinarith [sq_pos_of_pos hmc]
  have hB_pos : 0 < ms ^ 2 + vs := by nlinarith [sq_pos_of_pos hms]
  have hdet_eq : spurDet mc ms vc vs ρ =
      mc ^ 2 * ms ^ 2 * (1 - ρ ^ 2) + mc ^ 2 * vs + ms ^ 2 * vc + vc * vs := by
    unfold spurDet; ring
  have hdet_pos : 0 < spurDet mc ms vc vs ρ := by
    rw [hdet_eq]
    have t1 : 0 < mc ^ 2 * ms ^ 2 * (1 - ρ ^ 2) :=
      mul_pos (mul_pos (sq_pos_of_pos hmc) (sq_pos_of_pos hms)) h1ρ
    have t2 : 0 ≤ mc ^ 2 * vs := mul_nonneg (sq_nonneg _) hvs.le
    have t3 : 0 ≤ ms ^ 2 * vc := mul_nonneg (sq_nonneg _) hvc
    have t4 : 0 ≤ vc * vs := mul_nonneg hvc hvs.le
    linarith
  set det : ℝ := spurDet mc ms vc vs ρ
  set wcERM : ℝ := mc * (ms ^ 2 * (1 - ρ ^ 2) + vs) / det
  set wsERM : ℝ := ρ * ms * vc / det
  set wcInv : ℝ := mc / (mc ^ 2 + vc)
  have hnum_pos : 0 < ms ^ 2 * (1 - ρ ^ 2) + vs :=
    add_pos (mul_pos (sq_pos_of_pos hms) h1ρ) hvs
  have hwc_pos : 0 < wcERM := div_pos (mul_pos hmc hnum_pos) hdet_pos
  have hquad_id : ∀ wc ws : ℝ,
      trainRisk mc ms vc vs ρ wc ws - trainRisk mc ms vc vs ρ wcERM wsERM =
        (((mc ^ 2 + vc) * (wc - wcERM) + ρ * mc * ms * (ws - wsERM)) ^ 2 +
          det * (ws - wsERM) ^ 2) / (2 * (mc ^ 2 + vc)) := by
    intro wc ws
    unfold trainRisk grpRisk
    have hdne : det ≠ 0 := hdet_pos.ne'
    have hdd : det = (mc ^ 2 + vc) * (ms ^ 2 + vs) - ρ ^ 2 * mc ^ 2 * ms ^ 2 := rfl
    dsimp only [wcERM, wsERM]
    field_simp [hdne, hA_pos.ne']
    rw [hdd]
    ring
  have hgap : ∀ wc ws : ℝ, grpRisk mc ms vc vs (-1) wc ws - grpRisk mc ms vc vs 1 wc ws =
      2 * ws * ms * (1 - wc * mc) := by
    intro wc ws; unfold grpRisk; ring
  have h1wc : 1 - wcERM * mc = vc * (ms ^ 2 + vs) / det := by
    have hdne : det ≠ 0 := hdet_pos.ne'
    have hdd : det = (mc ^ 2 + vc) * (ms ^ 2 + vs) - ρ ^ 2 * mc ^ 2 * ms ^ 2 := rfl
    dsimp only [wcERM]; field_simp [hdne]; rw [hdd]; ring
  have hinv_risk : grpRisk mc ms vc vs 1 wcInv 0 = vc / (2 * (mc ^ 2 + vc)) := by
    unfold grpRisk; dsimp only [wcInv]; field_simp [hA_pos.ne']; ring
  have hinv_sym : grpRisk mc ms vc vs (-1) wcInv 0 = grpRisk mc ms vc vs 1 wcInv 0 := by
    unfold grpRisk; ring
  have havg_id : ∀ wc ws : ℝ,
      (grpRisk mc ms vc vs 1 wc ws + grpRisk mc ms vc vs (-1) wc ws) / 2 -
        grpRisk mc ms vc vs 1 wcInv 0 =
        ((mc ^ 2 + vc) * (wc - wcInv) ^ 2 + (ms ^ 2 + vs) * ws ^ 2) / 2 := by
    intro wc ws; unfold grpRisk; dsimp only [wcInv]; field_simp [hA_pos.ne']; ring
  have hminimax : ∀ wc ws : ℝ,
      grpRisk mc ms vc vs 1 wcInv 0 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ∧
      (grpRisk mc ms vc vs 1 wcInv 0 =
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) ↔
          wc = wcInv ∧ ws = 0) := by
    intro wc ws
    have hle_max : (grpRisk mc ms vc vs 1 wc ws + grpRisk mc ms vc vs (-1) wc ws) / 2 ≤
        max (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws) := by
      have h1 := le_max_left (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws)
      have h2 := le_max_right (grpRisk mc ms vc vs 1 wc ws) (grpRisk mc ms vc vs (-1) wc ws)
      linarith
    have hnn : 0 ≤ ((mc ^ 2 + vc) * (wc - wcInv) ^ 2 + (ms ^ 2 + vs) * ws ^ 2) / 2 :=
      div_nonneg (add_nonneg (mul_nonneg hA_pos.le (sq_nonneg _))
        (mul_nonneg hB_pos.le (sq_nonneg _))) (by norm_num)
    have havg := havg_id wc ws
    constructor
    · linarith
    · constructor
      · intro heq
        have hzero : (mc ^ 2 + vc) * (wc - wcInv) ^ 2 + (ms ^ 2 + vs) * ws ^ 2 = 0 := by linarith
        have h1 : 0 ≤ (mc ^ 2 + vc) * (wc - wcInv) ^ 2 := mul_nonneg hA_pos.le (sq_nonneg _)
        have h2 : 0 ≤ (ms ^ 2 + vs) * ws ^ 2 := mul_nonneg hB_pos.le (sq_nonneg _)
        have hw1 : (wc - wcInv) ^ 2 = 0 := by
          have : (mc ^ 2 + vc) * (wc - wcInv) ^ 2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hA_pos.ne'
        have hw2 : ws ^ 2 = 0 := by
          have : (ms ^ 2 + vs) * ws ^ 2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hB_pos.ne'
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hw1), sq_eq_zero_iff.mp hw2⟩
      · intro ⟨hw1, hw2⟩; subst hw1; subst hw2; rw [hinv_sym, max_self]
  refine ⟨hdet_pos, ?_, ?_, ?_, ?_, ?_, hgap, h1wc, ?_, ⟨hinv_risk, hinv_sym.trans hinv_risk⟩,
    hminimax, ?_⟩
  · intro wc ws
    have hid := hquad_id wc ws
    have hnn : 0 ≤ (((mc ^ 2 + vc) * (wc - wcERM) + ρ * mc * ms * (ws - wsERM)) ^ 2 +
        det * (ws - wsERM) ^ 2) / (2 * (mc ^ 2 + vc)) :=
      div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hdet_pos.le (sq_nonneg _))) (by linarith)
    constructor
    · linarith
    · constructor
      · intro heq
        have hzero : ((mc ^ 2 + vc) * (wc - wcERM) + ρ * mc * ms * (ws - wsERM)) ^ 2 +
            det * (ws - wsERM) ^ 2 = 0 := by
          have hdiv0 : (((mc ^ 2 + vc) * (wc - wcERM) + ρ * mc * ms * (ws - wsERM)) ^ 2 +
              det * (ws - wsERM) ^ 2) / (2 * (mc ^ 2 + vc)) = 0 := by linarith
          exact (div_eq_zero_iff.mp hdiv0).resolve_right (by linarith)
        have hdws : ws - wsERM = 0 := by
          have h1 : det * (ws - wsERM) ^ 2 = 0 := by
            linarith [sq_nonneg ((mc ^ 2 + vc) * (wc - wcERM) + ρ * mc * ms * (ws - wsERM)),
              mul_nonneg hdet_pos.le (sq_nonneg (ws - wsERM))]
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hdet_pos.ne')
        have hdwc : wc - wcERM = 0 := by
          have h1 : ((mc ^ 2 + vc) * (wc - wcERM)) ^ 2 = 0 := by
            rw [hdws, mul_zero, add_zero, zero_pow (by norm_num), mul_zero, add_zero] at hzero
            exact hzero
          exact (mul_eq_zero.mp (sq_eq_zero_iff.mp h1)).resolve_left hA_pos.ne'
        exact ⟨sub_eq_zero.mp hdwc, sub_eq_zero.mp hdws⟩
      · intro ⟨hw1, hw2⟩; subst hw1; subst hw2; rfl
  · dsimp only [wsERM]
    rw [div_eq_zero_iff]
    constructor
    · intro h
      have h1 := h.resolve_right hdet_pos.ne'
      rcases mul_eq_zero.mp h1 with hρms | hvc0
      · left; exact (mul_eq_zero.mp hρms).resolve_right hms.ne'
      · right; exact hvc0
    · intro h; left
      rcases h with rfl | rfl <;> simp
  · intro hρp hvcp
    exact div_pos (mul_pos (mul_pos hρp hms) hvcp) hdet_pos
  · refine ⟨hwc_pos, ?_⟩
    have hdiv : wsERM / wcERM = ρ * (ms / mc) * vc / (ms ^ 2 * (1 - ρ ^ 2) + vs) := by
      dsimp only [wsERM, wcERM]
      field_simp [hdet_pos.ne', hmc.ne', hnum_pos.ne']
    rw [hdiv, abs_div, abs_mul, abs_mul, abs_of_pos (div_pos hms hmc),
      abs_of_nonneg hvc, abs_of_pos hnum_pos]
  · refine ⟨?_, ?_, ?_⟩
    · have hfn : (fun t : ℝ => trainRisk mc ms vc vs ρ t 0) =
          fun t => (1 / 2 : ℝ) * ((mc ^ 2 + vc) * t ^ 2 - 2 * mc * t + 1) := by
        ext t; unfold trainRisk grpRisk; ring
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => (mc ^ 2 + vc) * t ^ 2) ((mc ^ 2 + vc) * (2 * 0)) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (mc ^ 2 + vc)
      have hd2 : HasDerivAt (fun t : ℝ => 2 * mc * t) (2 * mc * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (2 * mc)
      have h := ((hd1.sub hd2).add_const 1).const_mul (1 / 2 : ℝ)
      convert h using 1; ring
    · have hfn : (fun t : ℝ => trainRisk mc ms vc vs ρ 0 t) =
          fun t => (1 / 2 : ℝ) * ((ms ^ 2 + vs) * t ^ 2 - 2 * (ρ * ms) * t + 1) := by
        ext t; unfold trainRisk grpRisk; ring
      rw [hfn]
      have hd1 : HasDerivAt (fun t : ℝ => (ms ^ 2 + vs) * t ^ 2) ((ms ^ 2 + vs) * (2 * 0)) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (ms ^ 2 + vs)
      have hd2 : HasDerivAt (fun t : ℝ => 2 * (ρ * ms) * t) (2 * (ρ * ms) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (2 * (ρ * ms))
      have h := ((hd1.sub hd2).add_const 1).const_mul (1 / 2 : ℝ)
      convert h using 1; ring
    · rw [abs_neg, abs_neg, abs_mul, abs_of_pos hms, abs_of_pos hmc]
  · intro hρp hvcp
    have hws_pos : 0 < wsERM := div_pos (mul_pos (mul_pos hρp hms) hvcp) hdet_pos
    have h1_pos : 0 < 1 - wcERM * mc := by rw [h1wc]; exact div_pos (mul_pos hvcp hB_pos) hdet_pos
    have hdiff := hgap wcERM wsERM
    have hprod_pos : 0 < 2 * wsERM * ms * (1 - wcERM * mc) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hws_pos) hms) h1_pos
    linarith
  · intro hρne hvcp
    have hws_ne : wsERM ≠ 0 := by
      dsimp only [wsERM]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hρne hms.ne') hvcp.ne') hdet_pos.ne'
    have hle := (hminimax wcERM wsERM).1
    have hne : grpRisk mc ms vc vs 1 wcInv 0 ≠
        max (grpRisk mc ms vc vs 1 wcERM wsERM) (grpRisk mc ms vc vs (-1) wcERM wsERM) := by
      intro heq
      exact hws_ne ((hminimax wcERM wsERM).2.mp heq).2
    rw [hinv_sym, max_self]
    exact lt_of_le_of_ne hle hne

/-! ### Part 2: Group-DRO Simplex Duality & Soft Entropy-Regularized Sandwich -/

noncomputable def klFin {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * Real.log (p i / q i)

private lemma gibbs_kl_nonneg_and_eq_zero {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i) (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) :
    0 ≤ klFin p q ∧ (klFin p q = 0 ↔ p = q) := by
  have hterm : ∀ i : Fin n, p i - q i ≤ p i * Real.log (p i / q i) ∧
      (p i - q i = p i * Real.log (p i / q i) ↔ p i = q i) := by
    intro i
    by_cases hpi : p i = 0
    · simp only [hpi, zero_sub, zero_mul]
      exact ⟨by linarith [hq i], ⟨fun h => by linarith [hq i], fun h => by linarith [hq i]⟩⟩
    · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
      have hrat_pos : 0 < q i / p i := div_pos (hq i) hpos
      have hlog := Real.log_le_sub_one_of_pos hrat_pos
      have hinv : p i * Real.log (p i / q i) = -(p i * Real.log (q i / p i)) := by
        rw [← mul_neg, ← Real.log_inv, inv_div]
      have hmul : p i * (q i / p i - 1) = q i - p i := by field_simp [hpos.ne']
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hlog hpos.le
        rw [hmul] at h1
        linarith [hinv]
      · constructor
        · intro heq
          by_contra hne
          have hrat_ne : q i / p i ≠ 1 := by
            intro h1; rw [div_eq_one_iff_eq hpos.ne'] at h1; exact hne h1.symm
          have hlt := Real.log_lt_sub_one_of_pos hrat_pos hrat_ne
          have h1 := mul_lt_mul_of_pos_left hlt hpos
          rw [hmul] at h1
          linarith [hinv]
        · intro heq; rw [heq, div_self (hq i).ne', Real.log_one, mul_zero, sub_self]
  have hsum_zero : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsp, hsq, sub_self]
  constructor
  · have hle : ∑ i : Fin n, (p i - q i) ≤ klFin p q :=
      Finset.sum_le_sum (fun i _ => (hterm i).1)
    linarith
  · constructor
    · intro h0
      have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          p i - q i = p i * Real.log (p i / q i) :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hterm i).1)).mp
          (by rw [Finset.sum_sub_distrib]; change klFin p q - ∑ i, (p i - q i) = 0; linarith) |>
          fun h i hi => (sub_eq_zero.mp (h i hi)).symm
      ext i
      exact (hterm i).2.mp (hall i (Finset.mem_univ i))
    · intro heq; subst heq
      unfold klFin
      apply Finset.sum_eq_zero
      intro i _; rw [div_self (hq i).ne', Real.log_one, mul_zero]

noncomputable def softDROObj {G : ℕ} (r : Fin (G + 1) → ℝ) (τ : ℝ) (q : Fin (G + 1) → ℝ) : ℝ :=
  ∑ g : Fin (G + 1), q g * r g -
  τ * ∑ g : Fin (G + 1), q g * Real.log (q g * ((G + 1 : ℕ) : ℝ))

theorem group_dro_simplex_duality_and_worst_group {G : ℕ} (r : Fin (G + 1) → ℝ)
    (τ : ℝ) (hτ : 0 < τ) :
    let rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
    let Z : ℝ := ∑ g : Fin (G + 1), Real.exp (r g / τ)
    let qτ : Fin (G + 1) → ℝ := fun g => Real.exp (r g / τ) / Z
    -- (a) Hard linear-simplex minimax duality
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      ∑ g, q g * r g ≤ rMax) ∧
    (∃ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) ∧ ∑ g, q g = 1 ∧
      ∑ g, q g * r g = rMax) ∧
    -- (b) Soft entropy-regularized Group-DRO exact Fenchel-Legendre identity & unique maximizer
    (∀ g, 0 < qτ g) ∧
    (∑ g, qτ g = 1) ∧
    (∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      softDROObj r τ q = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) - τ * klFin q qτ ∧
      softDROObj r τ q ≤ softDROObj r τ qτ ∧
      (softDROObj r τ q = softDROObj r τ qτ ↔ q = qτ)) ∧
    -- (c) Tight log-sum-exp sandwich
    (rMax - τ * Real.log ((G + 1 : ℕ) : ℝ) ≤ τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ∧
     τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) ≤ rMax) := by
  dsimp only
  set rMax : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  set Z : ℝ := ∑ g : Fin (G + 1), Real.exp (r g / τ)
  set qτ : Fin (G + 1) → ℝ := fun g => Real.exp (r g / τ) / Z
  have hGpos : (0 : ℝ) < ((G + 1 : ℕ) : ℝ) := by positivity
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun g _ => Real.exp_pos _) Finset.univ_nonempty
  have hqτ_pos : ∀ g, 0 < qτ g := fun g => div_pos (Real.exp_pos _) hZpos
  have hqτ_sum : ∑ g, qτ g = 1 := by
    dsimp only [qτ]; rw [← Finset.sum_div]; exact div_self hZpos.ne'
  have hfl : ∀ q : Fin (G + 1) → ℝ, (∀ g, 0 ≤ q g) → ∑ g, q g = 1 →
      softDROObj r τ q = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) - τ * klFin q qτ := by
    intro q hq hsq
    have hterm : ∀ g : Fin (G + 1),
        q g * r g - τ * (q g * Real.log (q g * ((G + 1 : ℕ) : ℝ))) =
          q g * (τ * Real.log (Z / ((G + 1 : ℕ) : ℝ))) -
            τ * (q g * Real.log (q g / qτ g)) := by
      intro g
      by_cases hqg : q g = 0
      · simp [hqg]
      · have hpos : 0 < q g := lt_of_le_of_ne (hq g) (Ne.symm hqg)
        have hlog1 : Real.log (q g * ((G + 1 : ℕ) : ℝ)) =
            Real.log (q g) + Real.log ((G + 1 : ℕ) : ℝ) :=
          Real.log_mul hpos.ne' hGpos.ne'
        have hlog2 : Real.log (Z / ((G + 1 : ℕ) : ℝ)) =
            Real.log Z - Real.log ((G + 1 : ℕ) : ℝ) :=
          Real.log_div hZpos.ne' hGpos.ne'
        have hlog3 : Real.log (q g / qτ g) =
            Real.log (q g) - (r g / τ - Real.log Z) := by
          dsimp only [qτ]
          rw [Real.log_div hpos.ne' (div_pos (Real.exp_pos _) hZpos).ne',
            Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
        rw [hlog1, hlog2, hlog3]
        field_simp [hτ.ne']
        ring
    unfold softDROObj klFin
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum : ∑ g : Fin (G + 1),
        (q g * r g - τ * (q g * Real.log (q g * ((G + 1 : ℕ) : ℝ)))) =
        ∑ g : Fin (G + 1),
          (q g * (τ * Real.log (Z / ((G + 1 : ℕ) : ℝ))) -
            τ * (q g * Real.log (q g / qτ g))) :=
      Finset.sum_congr rfl (fun g _ => hterm g)
    rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, hsq, one_mul, ← Finset.mul_sum]
  have hsoft_qτ : softDROObj r τ qτ = τ * Real.log (Z / ((G + 1 : ℕ) : ℝ)) := by
    have h := hfl qτ (fun g => (hqτ_pos g).le) hqτ_sum
    have hkl0 : klFin qτ qτ = 0 :=
      (gibbs_kl_nonneg_and_eq_zero qτ qτ (fun g => (hqτ_pos g).le) hqτ_pos hqτ_sum hqτ_sum).2.mpr rfl
    rw [hkl0, mul_zero, sub_zero] at h
    exact h
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty r with ⟨gMax, _, hgMax⟩
  refine ⟨?_, ?_, hqτ_pos, hqτ_sum, ?_, ?_⟩
  · intro q hq hsq
    calc ∑ g, q g * r g
        ≤ ∑ g, q g * rMax := Finset.sum_le_sum (fun g _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' r (Finset.mem_univ g)) (hq g))
      _ = (∑ g, q g) * rMax := (Finset.sum_mul _ _ _).symm
      _ = rMax := by rw [hsq, one_mul]
  · refine ⟨fun g => if g = gMax then 1 else 0,
      fun g => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp
    · simp [← hgMax]; rfl
  · intro q hq hsq
    have hgibbs := gibbs_kl_nonneg_and_eq_zero q qτ hq hqτ_pos hsq hqτ_sum
    have hid := hfl q hq hsq
    refine ⟨hid, ?_, ?_⟩
    · rw [hid, hsoft_qτ]
      linarith [mul_nonneg hτ.le hgibbs.1]
    · rw [hid, hsoft_qτ]
      constructor
      · intro heq
        have hmul0 : τ * klFin q qτ = 0 := by linarith
        exact hgibbs.2.mp ((mul_eq_zero.mp hmul0).resolve_left hτ.ne')
      · intro heq; subst heq
        rw [hgibbs.2.mpr rfl, mul_zero, sub_zero]
  · have hZ_ge : Real.exp (rMax / τ) ≤ Z := by
      have h1 := Finset.single_le_sum (f := fun g : Fin (G + 1) => Real.exp (r g / τ))
        (fun g _ => (Real.exp_pos _).le) (Finset.mem_univ gMax)
      dsimp only at h1; rwa [← hgMax] at h1
    have hZ_le : Z ≤ ((G + 1 : ℕ) : ℝ) * Real.exp (rMax / τ) := by
      calc Z ≤ ∑ _g : Fin (G + 1), Real.exp (rMax / τ) :=
            Finset.sum_le_sum (fun g _ =>
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                (Finset.le_sup' r (Finset.mem_univ g)) hτ.le))
        _ = ((G + 1 : ℕ) : ℝ) * Real.exp (rMax / τ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    constructor
    · have h1 := Real.log_le_log (Real.exp_pos _) hZ_ge
      rw [Real.log_exp] at h1
      rw [Real.log_div hZpos.ne' hGpos.ne']
      have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
      rw [mul_div_cancel₀ _ hτ.ne'] at h2
      linarith
    · have hdiv_le : Z / ((G + 1 : ℕ) : ℝ) ≤ Real.exp (rMax / τ) :=
        (div_le_iff₀ hGpos).mpr (by linarith)
      have h1 := Real.log_le_log (div_pos hZpos hGpos) hdiv_le
      rw [Real.log_exp] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
      rwa [mul_div_cancel₀ _ hτ.ne'] at h2

/-! ### Part 3: Covariate Shift vs. Label Shift Invariance & BBSE Recovery -/

theorem covariate_vs_label_shift_invariance_and_bbse
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : X → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 ≤ q x)
    (cond : X → Y → ℝ) (loss : ℝ → Y → ℝ)
    -- (a) Covariate-shift importance weighting & Bayes invariance
    : (∀ f : X → ℝ,
        ∑ x : X, p x * ((q x / p x) * ∑ y : Y, cond x y * loss (f x) y) =
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y) ∧
      (∀ fStar f : X → ℝ,
        (∀ x a, ∑ y : Y, cond x y * loss (fStar x) y ≤ ∑ y : Y, cond x y * loss a y) →
        (∑ x : X, p x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, p x * ∑ y : Y, cond x y * loss (f x) y) ∧
        (∑ x : X, q x * ∑ y : Y, cond x y * loss (fStar x) y ≤
          ∑ x : X, q x * ∑ y : Y, cond x y * loss (f x) y)) ∧
      -- (b) Binary label-shift exact Bayes log-odds intercept-only shift
      (∀ lik1 lik0 πp πq : ℝ, 0 < lik1 → 0 < lik0 → 0 < πp → πp < 1 → 0 < πq → πq < 1 →
        let post := fun π : ℝ => π * lik1 / (π * lik1 + (1 - π) * lik0)
        Real.log (post πq / (1 - post πq)) =
          Real.log (post πp / (1 - post πp)) +
          Real.log ((πq * (1 - πp)) / ((1 - πq) * πp))) ∧
      -- (c) BBSE exact confusion-matrix label-prior recovery
      (∀ {k : ℕ} (C Cinv : Matrix (Fin k) (Fin k) ℝ) (πq : Fin k → ℝ),
        Cinv * C = 1 → Cinv.mulVec (C.mulVec πq) = πq) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    apply Finset.sum_congr rfl
    intro x _
    rw [← mul_assoc, mul_div_cancel₀ _ (hp x).ne']
  · intro fStar f hopt
    constructor
    · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hopt x (f x)) (hp x).le)
    · exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hopt x (f x)) (hq x))
  · intro lik1 lik0 πp πq hl1 hl0 hp0 hp1 hq0 hq1
    dsimp only
    have hdp : 0 < πp * lik1 + (1 - πp) * lik0 := add_pos (mul_pos hp0 hl1) (mul_pos (by linarith) hl0)
    have hdq : 0 < πq * lik1 + (1 - πq) * lik0 := add_pos (mul_pos hq0 hl1) (mul_pos (by linarith) hl0)
    have hodd : ∀ π : ℝ, 0 < π → π < 1 →
        (π * lik1 / (π * lik1 + (1 - π) * lik0)) /
          (1 - π * lik1 / (π * lik1 + (1 - π) * lik0)) =
        (π * lik1) / ((1 - π) * lik0) := by
      intro π hπ0 hπ1
      have hd : π * lik1 + (1 - π) * lik0 ≠ 0 :=
        (add_pos (mul_pos hπ0 hl1) (mul_pos (by linarith) hl0)).ne'
      have h1 : 1 - π * lik1 / (π * lik1 + (1 - π) * lik0) =
          (1 - π) * lik0 / (π * lik1 + (1 - π) * lik0) := by
        field_simp [hd]; ring
      rw [h1, div_div_div_cancel_right₀ hd]
    rw [hodd πq hq0 hq1, hodd πp hp0 hp1]
    have hpr_p : 0 < (πp * lik1) / ((1 - πp) * lik0) :=
      div_pos (mul_pos hp0 hl1) (mul_pos (by linarith) hl0)
    have hshift : 0 < (πq * (1 - πp)) / ((1 - πq) * πp) :=
      div_pos (mul_pos hq0 (by linarith)) (mul_pos (by linarith) hp0)
    rw [← Real.log_mul hpr_p.ne' hshift.ne']
    congr 1
    field_simp [hl0.ne', hp0.ne', (by linarith : 1 - πp ≠ 0), (by linarith : 1 - πq ≠ 0)]
  · intro k C Cinv πq hinv
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-! ### Part 4: Strictly Proper Scoring Rules & Murphy (1973) Brier Calibration Decomposition -/

noncomputable def binMass {Ω : Type*} [Fintype Ω] {K : ℕ}
    (w : Ω → ℝ) (bin : Ω → Fin K) (k : Fin K) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω

noncomputable def binAvg {Ω : Type*} [Fintype Ω] {K : ℕ}
    (w : Ω → ℝ) (bin : Ω → Fin K) (g : Ω → ℝ) (k : Fin K) : ℝ :=
  if binMass w bin k = 0 then 0
  else (∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * g ω) / binMass w bin k

theorem proper_scoring_calibration_brier_and_logloss
    -- (a) Brier & binary Log-Loss strict properness
    : (∀ η p : ℝ,
        (η * (p - 1) ^ 2 + (1 - η) * p ^ 2) - (η * (η - 1) ^ 2 + (1 - η) * η ^ 2) =
          (p - η) ^ 2 ∧
        0 ≤ (p - η) ^ 2 ∧ ((p - η) ^ 2 = 0 ↔ p = η)) ∧
      (∀ η p : ℝ, 0 ≤ η → η ≤ 1 → 0 < p → p < 1 →
        let reg := (-η * Real.log p - (1 - η) * Real.log (1 - p)) -
                   (-η * Real.log η - (1 - η) * Real.log (1 - η))
        reg = klFin ![η, 1 - η] ![p, 1 - p] ∧ 0 ≤ reg ∧ (reg = 0 ↔ p = η)) ∧
      -- (b) Exact Murphy (1973) Brier decomposition, REL = 0 iff calibrated & ECE ≤ √REL
      (∀ {Ω : Type*} [Fintype Ω] {K : ℕ}
        (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsw : ∑ ω, w ω = 1)
        (y f : Ω → ℝ) (hy : ∀ ω, y ω = 0 ∨ y ω = 1)
        (bin : Ω → Fin K) (hconst : ∀ ω, f ω = binAvg w bin f (bin ω)),
        let bk := binMass w bin
        let pk := binAvg w bin f
        let yk := binAvg w bin y
        let ybar := ∑ ω, w ω * y ω
        let REL := ∑ k : Fin K, bk k * (pk k - yk k) ^ 2
        let RES := ∑ k : Fin K, bk k * (yk k - ybar) ^ 2
        let UNC := ybar * (1 - ybar)
        let ECE := ∑ k : Fin K, bk k * |pk k - yk k|
        ∑ ω : Ω, w ω * (f ω - y ω) ^ 2 = REL - RES + UNC ∧
        0 ≤ REL ∧ 0 ≤ RES ∧ 0 ≤ UNC ∧
        (REL = 0 ↔ ∀ k : Fin K, 0 < bk k → pk k = yk k) ∧
        ECE ≤ Real.sqrt REL) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η p
    exact ⟨by ring, sq_nonneg _, by rw [sq_eq_zero_iff, sub_eq_zero]⟩
  · intro η p hη0 hη1 hp0 hp1
    dsimp only
    have hreg : (-η * Real.log p - (1 - η) * Real.log (1 - p)) -
        (-η * Real.log η - (1 - η) * Real.log (1 - η)) =
        klFin ![η, 1 - η] ![p, 1 - p] := by
      unfold klFin
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : η * Real.log (η / p) = η * Real.log η - η * Real.log p := by
        by_cases hη : η = 0
        · simp [hη]
        · rw [Real.log_div hη hp0.ne']; ring
      have h2 : (1 - η) * Real.log ((1 - η) / (1 - p)) =
          (1 - η) * Real.log (1 - η) - (1 - η) * Real.log (1 - p) := by
        by_cases hη : 1 - η = 0
        · simp [hη]
        · rw [Real.log_div hη (by linarith)]; ring
      linarith
    have hgibbs := gibbs_kl_nonneg_and_eq_zero ![η, 1 - η] ![p, 1 - p]
      (fun i => by fin_cases i <;> simp <;> linarith)
      (fun i => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_two])
      (by simp [Fin.sum_univ_two])
    refine ⟨hreg, hreg ▸ hgibbs.1, ?_⟩
    rw [hreg, hgibbs.2]
    constructor
    · intro h; have := congrFun h 0; simpa using this.symm
    · intro heq; subst heq; rfl
  · intro Ω _ K w hw hsw y f hy bin hconst
    dsimp only
    set bk := binMass w bin
    set pk := binAvg w bin f
    set yk := binAvg w bin y
    set ybar := ∑ ω : Ω, w ω * y ω
    set REL := ∑ k : Fin K, bk k * (pk k - yk k) ^ 2
    set RES := ∑ k : Fin K, bk k * (yk k - ybar) ^ 2
    set UNC := ybar * (1 - ybar)
    set ECE := ∑ k : Fin K, bk k * |pk k - yk k|
    have hbk_nn : ∀ k : Fin K, 0 ≤ bk k := fun k =>
      Finset.sum_nonneg (fun ω _ => hw ω)
    have hbk_sum : ∑ k : Fin K, bk k = 1 := by
      unfold bk binMass
      rw [Finset.sum_fiberwise_of_maps_to (g := bin) (fun ω _ => Finset.mem_univ (bin ω))]
      exact hsw
    have hy_sum_bin : ∀ k : Fin K,
        ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * y ω = bk k * yk k := by
      intro k
      unfold yk binAvg
      rw [show binMass w bin k = bk k from rfl]
      by_cases h0 : bk k = 0
      · rw [if_pos h0, h0, zero_mul]
        have hall : ∀ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hw ω)).mp h0
        exact Finset.sum_eq_zero (fun ω hω => by rw [hall ω hω, zero_mul])
      · rw [if_neg h0]
        exact (mul_div_cancel₀ _ h0).symm
    have hby_sum : ∑ k : Fin K, bk k * yk k = ybar := by
      simp_rw [← hy_sum_bin]
      exact Finset.sum_fiberwise_of_maps_to (g := bin) (fun ω _ => Finset.mem_univ (bin ω)) _
    have hbin_brier : ∀ k : Fin K,
        ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (f ω - y ω) ^ 2 =
          bk k * (pk k - yk k) ^ 2 - bk k * (yk k - ybar) ^ 2 +
            ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (y ω - ybar) ^ 2 := by
      intro k
      have hLHS : ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (f ω - y ω) ^ 2 =
          ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (pk k - y ω) ^ 2 := by
        apply Finset.sum_congr rfl
        intro ω hω
        have hk : bin ω = k := (Finset.mem_filter.mp hω).2
        rw [hconst ω, hk]
      rw [hLHS]
      have hsplit : ∀ ω : Ω, w ω * (pk k - y ω) ^ 2 =
          w ω * (pk k - yk k) ^ 2 + 2 * (pk k - yk k) * (w ω * (yk k - y ω)) +
            w ω * (yk k - y ω) ^ 2 := fun ω => by ring
      have hsplit2 : ∀ ω : Ω, w ω * (y ω - ybar) ^ 2 =
          w ω * (yk k - ybar) ^ 2 + 2 * (yk k - ybar) * (w ω * (y ω - yk k)) +
            w ω * (yk k - y ω) ^ 2 := fun ω => by ring
      have hzero1 : ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (yk k - y ω) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy_sum_bin k]
        change bk k * yk k - bk k * yk k = 0; ring
      have hzero2 : ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (y ω - yk k) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy_sum_bin k]
        change bk k * yk k - bk k * yk k = 0; ring
      have h1 : ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (pk k - y ω) ^ 2 =
          bk k * (pk k - yk k) ^ 2 +
            ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (yk k - y ω) ^ 2 := by
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hzero1]
        simp only [mul_zero, add_zero]; rfl
      have h2 : ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (y ω - ybar) ^ 2 =
          bk k * (yk k - ybar) ^ 2 +
            ∑ ω ∈ Finset.univ.filter (fun ω => bin ω = k), w ω * (yk k - y ω) ^ 2 := by
        simp_rw [hsplit2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hzero2]
        simp only [mul_zero, add_zero]; rfl
      linarith
    have hunc_eq : ∑ ω : Ω, w ω * (y ω - ybar) ^ 2 = UNC := by
      have hysq : ∀ ω : Ω, w ω * (y ω) ^ 2 = w ω * y ω := by
        intro ω; rcases hy ω with h | h <;> simp [h]
      have hexp : ∀ ω : Ω, w ω * (y ω - ybar) ^ 2 =
          w ω * (y ω) ^ 2 - 2 * ybar * (w ω * y ω) + ybar ^ 2 * w ω := fun ω => by ring
      simp_rw [hexp, hysq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsw]
      dsimp only [UNC, ybar]; ring
    have hybar_bounds : 0 ≤ ybar ∧ ybar ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hw ω) (by rcases hy ω with h | h <;> linarith))
      · calc ybar = ∑ ω : Ω, w ω * y ω := rfl
          _ ≤ ∑ ω : Ω, w ω * 1 := Finset.sum_le_sum (fun ω _ =>
              mul_le_mul_of_nonneg_left (by rcases hy ω with h | h <;> linarith) (hw ω))
          _ = 1 := by simp [hsw]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_fiberwise_of_maps_to (g := bin)
            (fun ω _ => Finset.mem_univ (bin ω)) (fun ω => w ω * (f ω - y ω) ^ 2)]
      simp_rw [hbin_brier, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_fiberwise_of_maps_to (g := bin)
            (fun ω _ => Finset.mem_univ (bin ω)) (fun ω => w ω * (y ω - ybar) ^ 2), hunc_eq]
    · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hbk_nn k) (sq_nonneg _))
    · exact Finset.sum_nonneg (fun k _ => mul_nonneg (hbk_nn k) (sq_nonneg _))
    · exact mul_nonneg hybar_bounds.1 (by linarith [hybar_bounds.2])
    · constructor
      · intro h0 k hkpos
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hbk_nn j) (sq_nonneg (pk j - yk j)))).mp h0
        have hk0 := hall k (Finset.mem_univ k)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hk0).resolve_left hkpos.ne'))
      · intro hcal
        apply Finset.sum_eq_zero
        intro k _
        by_cases h0 : bk k = 0
        · simp [h0]
        · have hkpos : 0 < bk k := lt_of_le_of_ne (hbk_nn k) (Ne.symm h0)
          simp [hcal k hkpos]
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun k => Real.sqrt (bk k))
        (fun k => Real.sqrt (bk k) * |pk k - yk k|)
      have hlhs : ∑ k : Fin K, Real.sqrt (bk k) * (Real.sqrt (bk k) * |pk k - yk k|) = ECE := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← mul_assoc, Real.mul_self_sqrt (hbk_nn k)]
      have hr1 : ∑ k : Fin K, Real.sqrt (bk k) ^ 2 = 1 := by
        have hEq : ∑ k : Fin K, Real.sqrt (bk k) ^ 2 = ∑ k : Fin K, bk k :=
          Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (hbk_nn k))
        rw [hEq, hbk_sum]
      have hr2 : ∑ k : Fin K, (Real.sqrt (bk k) * |pk k - yk k|) ^ 2 = REL := by
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_pow, Real.sq_sqrt (hbk_nn k), sq_abs]
      rw [hlhs, hr1, one_mul, hr2] at hcs
      have hECE_nn : 0 ≤ ECE := Finset.sum_nonneg (fun k _ => mul_nonneg (hbk_nn k) (abs_nonneg _))
      have hREL_nn : 0 ≤ REL := Finset.sum_nonneg (fun k _ => mul_nonneg (hbk_nn k) (sq_nonneg _))
      rw [← Real.sqrt_sq hECE_nn]
      exact Real.sqrt_le_sqrt hcs

/-! ### Part 5: Concrete Numerical Witnesses -/

theorem shift_dro_calibration_d39_witness :
    -- (a) Spurious shortcut ERM vs Group-DRO invariant (μ_c=1, μ_s=1, v_c=1, v_s=1/4, ρ=4/5)
    (spurDet 1 1 1 (1 / 4) (4 / 5) = 93 / 50 ∧
     grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93) = 3673 / 34596 ∧
     grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93) = 7891 / 11532 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 = 1 / 4 ∧
     grpRisk 1 1 1 (1 / 4) 1 (1 / 2) 0 <
       max (grpRisk 1 1 1 (1 / 4) 1 (61 / 186) (40 / 93))
           (grpRisk 1 1 1 (1 / 4) (-1) (61 / 186) (40 / 93))) ∧
    -- (b) Soft Group-DRO sandwich on r = ![1, 3, 2], τ = 1
    (let r : Fin 3 → ℝ := ![1, 3, 2]
     let Z : ℝ := ∑ g : Fin 3, Real.exp (r g / 1)
     3 - Real.log 3 ≤ Real.log (Z / 3) ∧ Real.log (Z / 3) ≤ 3) ∧
    -- (c) 2×2 BBSE exact inversion & 2-point covariate-shift misspecified-constant gap
    (let C : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 5, 1 / 5], ![1 / 5, 4 / 5]]
     let Cinv : Matrix (Fin 2) (Fin 2) ℝ := ![![4 / 3, -1 / 3], ![-1 / 3, 4 / 3]]
     Cinv * C = 1 ∧ C.mulVec ![3 / 4, 1 / 4] = ![13 / 20, 7 / 20] ∧
     Cinv.mulVec ![13 / 20, 7 / 20] = ![3 / 4, 1 / 4] ∧
     (((1 / 4 : ℝ) * (1 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (1 / 4 - 1) ^ 2) -
      ((1 / 4 : ℝ) * (3 / 4 - 0) ^ 2 + (3 / 4 : ℝ) * (3 / 4 - 1) ^ 2)) = 1 / 4) ∧
    -- (d) K = 2 Murphy Brier: calibrated sharp (3/16) vs overconfident (1/4) vs constant (1/4)
    (let w : Fin 4 → ℝ := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
     let y : Fin 4 → ℝ := ![1, 0, 1, 0]
     ∑ ω : Fin 4, w ω * (![1 / 4, 1 / 4, 3 / 4, 3 / 4] ω - y ω) ^ 2 = 3 / 16 ∧
     ∑ ω : Fin 4, w ω * (![0, 0, 1, 1] ω - y ω) ^ 2 = 1 / 4 ∧
     ∑ ω : Fin 4, w ω * (![1 / 2, 1 / 2, 1 / 2, 1 / 2] ω - y ω) ^ 2 = 1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold spurDet grpRisk; norm_num
  · dsimp only
    have h := (group_dro_simplex_duality_and_worst_group (G := 2) ![1, 3, 2] 1 (by norm_num)).2.2.2.2.2
    have hsup : Finset.univ.sup' Finset.univ_nonempty (![1, 3, 2] : Fin 3 → ℝ) = 3 := by
      apply le_antisymm
      · apply Finset.sup'_le; intro i _; fin_cases i <;> norm_num
      · exact Finset.le_sup' (f := (![1, 3, 2] : Fin 3 → ℝ)) (Finset.mem_univ (1 : Fin 3))
    rw [hsup] at h
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul,
      show (2 : ℝ) + 1 = 3 by norm_num] at h
    exact h
  · dsimp only
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> (simp [Fin.sum_univ_four]; norm_num)

end TheoryLab.NNSubRiemannian.D39
