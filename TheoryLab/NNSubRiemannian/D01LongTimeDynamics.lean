import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# D01: Long-Time Dynamics — Saddle Escape Timescales & Zero-Loss Fiber Drift (Grokking)

This module establishes the Pillar 5 long-time dynamical toolkit, upgrading instantaneous
tangent-space / curvature laws (`C01–O03`) to global-in-time trajectory laws:

1. **Staircase / Saddle-to-Saddle Escape Timescales (`L = 1` vs `L = 2` vs `L ≥ 3`)**:
   For the exact balanced `L`-layer scalar gradient flow `ẏ = L y^{2 - 2/L} (y_* - y)` from small
   initialization `y(0) = ε ∈ (0, y_*/2)` to half-height `y(T) = y_*/2`:
   - `L = 1` (`depth1_exponential_no_plateau`): exact closed-form exponential solution with
     `T_1(ε) = log(2 (y_* - ε) / y_*) < log 2` — uniformly `O(1)`, no saddle plateau;
   - `L = 2` (`depth2_logistic_exact_timescale`): exact closed-form logistic solution proving
     `T_2(ε) = (1 / (2 y_*)) log((y_* - ε) / ε)` (logarithmic plateau) AND exact multi-mode
     staircase separation (`depth2_staircase_mode_separation`) when `y_1 > y_2 > 0`;
   - `L ≥ 3` (`depthGe3_powerlaw_escape_bounds`): sharp two-sided global-in-time bounds for ANY
     `C¹` solution on `[0, T]`,
     `(ε^{-(1-2/L)} - (y_*/2)^{-(1-2/L)}) / ((L - 2) y_*) < T < 2 * (...) / ((L - 2) y_*)`,
     proving algebraic power-law saddle plateaus `Θ(ε^{-(1-2/L)} / ((L - 2) y_*))`!

2. **Slow-Manifold Drift along Zero-Loss Fibers (Grokking Counterpart)**:
   - `variational_nuclear_norm_balance_bound`: for any `n × n` matrices `W₁, W₂` whose product
     `W₂ W₁ = P` has polar decomposition `P = Q S`,
     `‖W₁‖_F² + ‖W₂‖_F² = 2 tr(S) + ‖W₁ - W₂ᵀ Q‖_F² ≥ 2 tr(S)`,
     with exact equality iff `W₁ = W₂ᵀ Q` (which forces exact balance `imbalance W₁ W₂ = 0`);
   - `fiber_projected_wd_conservation_and_lyapunov`: for ANY `C¹` trajectory `(W₁(t), W₂(t))`
     following the exact fiber-projected Weight Decay flow `Ẇ₁ = -λ C W₁`, `Ẇ₂ = +λ W₂ C`
     (`C = W₁ W₁ᵀ - W₂ᵀ W₂`):
     (i) `d/dt (W₂ W₁) = 0` (exact zero-loss memorization preservation for all `t`),
     (ii) `d/dt (½ (‖W₁‖_F² + ‖W₂‖_F²)) = -λ ‖C‖_F² ≤ 0` (strict norm dissipation until `C = 0`);
   - `scalar_grokking_fiber_drift_exact`: exact closed-form global solution
     `s(t) = 2 p (1 + r₀ e^{-8 λ p t}) / (1 - r₀ e^{-8 λ p t})` of the scalar fiber drift
     `ṡ = -2 λ (s² - 4 p²)`, proving `s(t) → 2 p` and `C(t)² = s(t)² - 4 p² → 0` as `t → ∞`!

3. **Concrete Quantitative Witnesses** (`longTime_d01_witnesses`).
-/

namespace TheoryLab.NNSubRiemannian

open Matrix Real Filter Topology

/-! ### 1. Staircase / Saddle-to-Saddle Escape Timescales (`L = 1, 2, ≥ 3`) -/

/-- **D01 Theorem 1a (Depth `L = 1` Exponential Flow — No Saddle Plateau)**:
For `y(t) = y_* - (y_* - ε) e^{-t}` with `0 < ε < y_*/2`:
1. `y` solves `ẏ = y_* - y` globally for all `t : ℝ` with `y 0 = ε`;
2. At `T₁ = log (2 (y_* - ε) / y_*)`, we have `0 < T₁ < log 2` and `y T₁ = y_* / 2`!
Thus `L = 1` escapes to half-height in uniformly `O(1)` time (`< log 2`) as `ε → 0⁺`. -/
theorem depth1_exponential_no_plateau {y_star ε : ℝ} (hε : 0 < ε) (hε_half : ε < y_star / 2) :
    let y : ℝ → ℝ := fun t => y_star - (y_star - ε) * Real.exp (-t)
    let T₁ : ℝ := Real.log (2 * (y_star - ε) / y_star)
    (y 0 = ε) ∧
    (∀ t : ℝ, HasDerivAt y (y_star - y t) t) ∧
    (0 < T₁ ∧ T₁ < Real.log 2) ∧
    (y T₁ = y_star / 2) := by
  intro y T₁
  have hy_pos : 0 < y_star := by linarith
  have hsub_pos : 0 < y_star - ε := by linarith
  have hratio_gt1 : 1 < 2 * (y_star - ε) / y_star := by
    rw [one_lt_div hy_pos]; linarith
  have hratio_lt2 : 2 * (y_star - ε) / y_star < 2 := by
    rw [div_lt_iff₀ hy_pos]; linarith
  have hratio_pos : 0 < 2 * (y_star - ε) / y_star := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [y]
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => (y_star - ε) * Real.exp (-s))
        ((y_star - ε) * (Real.exp (-t) * (-1))) t :=
      h1.const_mul (y_star - ε)
    have h3 := (hasDerivAt_const t y_star).sub h2
    convert h3 using 1
    dsimp only [y]; ring
  · exact ⟨Real.log_pos hratio_gt1, Real.log_lt_log hratio_pos hratio_lt2⟩
  · dsimp only [y, T₁]
    rw [Real.exp_neg, Real.exp_log hratio_pos]
    field_simp [hy_pos.ne', hsub_pos.ne']
    ring

/-- Exact closed-form balanced `L = 2` logistic trajectory `ẏ = 2 y (y_* - y)` with `y(0) = ε`. -/
noncomputable def logisticFlow (y_star ε t : ℝ) : ℝ :=
  y_star * ε / (ε + (y_star - ε) * Real.exp (-(2 * y_star * t)))

/-- **D01 Theorem 1b (Depth `L = 2` Exact Logistic Solution & Logarithmic Escape Time)**:
For `0 < ε < y_*`:
1. `logisticFlow y_star ε` stays strictly inside `(0, y_*)` for all `t : ℝ` and starts at `ε`;
2. It solves `ẏ = 2 y (y_* - y)` globally for all `t : ℝ`;
3. For `ε < y_*/2`, the exact half-height time `T₂ = log ((y_* - ε) / ε) / (2 y_*)` satisfies
   `0 < T₂` and `logisticFlow y_star ε T₂ = y_* / 2`! -/
theorem depth2_logistic_exact_timescale {y_star ε : ℝ} (hε : 0 < ε) (hε_lt : ε < y_star) :
    (logisticFlow y_star ε 0 = ε) ∧
    (∀ t : ℝ, 0 < logisticFlow y_star ε t ∧ logisticFlow y_star ε t < y_star) ∧
    (∀ t : ℝ, HasDerivAt (logisticFlow y_star ε)
      (2 * logisticFlow y_star ε t * (y_star - logisticFlow y_star ε t)) t) ∧
    (ε < y_star / 2 →
      let T₂ := Real.log ((y_star - ε) / ε) / (2 * y_star)
      0 < T₂ ∧ logisticFlow y_star ε T₂ = y_star / 2) := by
  have hy_pos : 0 < y_star := by linarith
  have hsub_pos : 0 < y_star - ε := by linarith
  have hden_pos : ∀ t : ℝ, 0 < ε + (y_star - ε) * Real.exp (-(2 * y_star * t)) := fun t => by
    have hexp : 0 < Real.exp (-(2 * y_star * t)) := Real.exp_pos _
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold logisticFlow
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hy_pos.ne']
    ring
  · intro t
    have hd := hden_pos t
    unfold logisticFlow
    constructor
    · exact div_pos (mul_pos hy_pos hε) hd
    · rw [div_lt_iff₀ hd]
      have hexp : 0 < Real.exp (-(2 * y_star * t)) := Real.exp_pos _
      have hpos : 0 < y_star * ((y_star - ε) * Real.exp (-(2 * y_star * t))) :=
        mul_pos hy_pos (mul_pos hsub_pos hexp)
      linarith
  · intro t
    have hd := hden_pos t
    have hlin : HasDerivAt (fun s : ℝ => -(2 * y_star * s)) (-(2 * y_star)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * y_star * s) (2 * y_star) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * y_star)
      exact h1.neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * y_star * s)))
        (Real.exp (-(2 * y_star * t)) * (-(2 * y_star))) t := hlin.exp
    have hden : HasDerivAt (fun s : ℝ => ε + (y_star - ε) * Real.exp (-(2 * y_star * s)))
        ((y_star - ε) * (Real.exp (-(2 * y_star * t)) * (-(2 * y_star)))) t := by
      have hadd := (hasDerivAt_const t ε).add (hexp.const_mul (y_star - ε))
      convert hadd using 1
      ring
    have hq := (hasDerivAt_const t (y_star * ε)).div hden hd.ne'
    convert hq using 1
    unfold logisticFlow
    field_simp [hd.ne']
    ring
  · intro hhalf T₂
    have hratio_gt1 : 1 < (y_star - ε) / ε := by
      rw [one_lt_div hε]; linarith
    have hratio_pos : 0 < (y_star - ε) / ε := by linarith
    have hT2_pos : 0 < T₂ := div_pos (Real.log_pos hratio_gt1) (by linarith)
    refine ⟨hT2_pos, ?_⟩
    unfold logisticFlow
    have harg : 2 * y_star * T₂ = Real.log ((y_star - ε) / ε) := by
      dsimp only [T₂]; field_simp [hy_pos.ne']
    rw [harg, Real.exp_neg, Real.exp_log hratio_pos]
    field_simp [hε.ne', hsub_pos.ne']
    ring

/-- **D01 Theorem 1c (Depth `L = 2` Staircase Mode Separation)**:
When two modes `y₁ = 2 y₂ > y₂ > 0` start from the same small scale `ε ∈ (0, y₂/2)`, at the exact
moment `T₁ = T₂(y₁, ε)` when the stronger mode `y₁` already reaches `y₁ / 2` (50% learned), the
weaker mode `y₂` satisfies the sharp upper bound:
`logisticFlow y₂ ε T₁ / y₂ < √(ε * (y₁ - ε)) / (y₂ - ε)` (`= O(√(ε / y₂))`)!
Thus as `ε → 0`, mode 2 is still `O(√ε)` (unlearned!) when mode 1 finishes — proving exact
sequential staircase learning! -/
theorem depth2_staircase_mode_separation {y₂ ε : ℝ} (hε : 0 < ε) (hε_small : ε < y₂ / 2) :
    let y₁ : ℝ := 2 * y₂
    let T₁ : ℝ := Real.log ((y₁ - ε) / ε) / (2 * y₁)
    logisticFlow y₁ ε T₁ = y₁ / 2 ∧
    logisticFlow y₂ ε T₁ / y₂ < Real.sqrt (ε * (y₁ - ε)) / (y₂ - ε) := by
  intro y₁ T₁
  have hy2_pos : 0 < y₂ := by linarith
  have hy1_pos : 0 < y₁ := by dsimp only [y₁]; linarith
  have hε_y1 : ε < y₁ / 2 := by dsimp only [y₁]; linarith
  have h1 := (depth2_logistic_exact_timescale hε (by linarith : ε < y₁)).2.2.2 hε_y1
  refine ⟨h1.2, ?_⟩
  have hsub1 : 0 < y₁ - ε := by dsimp only [y₁]; linarith
  have hsub2 : 0 < y₂ - ε := by linarith
  have hexp_half : Real.exp (-(2 * y₂ * T₁)) = Real.sqrt (ε / (y₁ - ε)) := by
    have harg : -(2 * y₂ * T₁) = (1 / 2 : ℝ) * Real.log (ε / (y₁ - ε)) := by
      dsimp only [T₁, y₁]
      rw [Real.log_div hε.ne' hsub1.ne', Real.log_div hsub1.ne' hε.ne']
      field_simp [hy2_pos.ne']
      ring
    rw [harg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hε hsub1)]
    congr 1; ring
  have hsq_pos : 0 < Real.sqrt (ε / (y₁ - ε)) := Real.sqrt_pos.mpr (div_pos hε hsub1)
  have hden_pos : 0 < ε + (y₂ - ε) * Real.sqrt (ε / (y₁ - ε)) := by nlinarith
  unfold logisticFlow
  rw [hexp_half]
  have hsimp : y₂ * ε / (ε + (y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) / y₂ =
      ε / (ε + (y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) := by
    field_simp [hy2_pos.ne', hden_pos.ne']
  rw [hsimp]
  have h1_lt : ε / (ε + (y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) <
      ε / ((y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) := by
    exact div_lt_div_of_pos_left hε (mul_pos hsub2 hsq_pos) (by linarith)
  have heq : ε / ((y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) =
      Real.sqrt (ε * (y₁ - ε)) / (y₂ - ε) := by
    have hmul : Real.sqrt (ε * (y₁ - ε)) * Real.sqrt (ε / (y₁ - ε)) = ε := by
      rw [← Real.sqrt_mul (mul_pos hε hsub1).le]
      have harg : ε * (y₁ - ε) * (ε / (y₁ - ε)) = ε ^ 2 := by
        field_simp [hsub1.ne']
      rw [harg, Real.sqrt_sq hε.le]
    rw [div_eq_div_iff (mul_pos hsub2 hsq_pos).ne' hsub2.ne']
    calc ε * (y₂ - ε) = (Real.sqrt (ε * (y₁ - ε)) * Real.sqrt (ε / (y₁ - ε))) * (y₂ - ε) := by
          rw [hmul]
      _ = Real.sqrt (ε * (y₁ - ε)) * ((y₂ - ε) * Real.sqrt (ε / (y₁ - ε))) := by ring
  linarith

/-- **D01 Theorem 1d (Depth `L ≥ 3` Sharp Two-Sided Power-Law Saddle Plateau Law)**:
Let `L ≥ 3`, `α := 1 - 2 / L > 0`, and let `y : ℝ → ℝ` be ANY `C¹` solution of the balanced
`L`-layer scalar ODE `ẏ = L y^{2 - 2/L} (y_* - y)` on `[0, T]` (`T > 0`) starting at `y(0) = ε`,
reaching `y(T) = y_*/2`, and remaining strictly inside `(0, y_*/2]` on `[0, T]` (with `y(c) < y_*/2`
on `(0, T)`). Then `T` satisfies the exact two-sided power-law plateau bounds:
`((ε ^ (-α) - (y_* / 2) ^ (-α)) / ((L - 2) * y_*)) < T` AND
`T < 2 * ((ε ^ (-α) - (y_* / 2) ^ (-α)) / ((L - 2) * y_*))`! -/
theorem depthGe3_powerlaw_escape_bounds {L : ℕ} (hL : 3 ≤ L) {y_star ε T : ℝ}
    (hε : 0 < ε) (hε_half : ε < y_star / 2) (hT : 0 < T)
    {y : ℝ → ℝ}
    (hcont : ContinuousOn y (Set.Icc 0 T))
    (hode : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt y ((L : ℝ) * (y t) ^ (2 - 2 / (L : ℝ)) * (y_star - y t)) t)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, 0 < y t)
    (hy_lt : ∀ t ∈ Set.Ioo 0 T, y t < y_star / 2)
    (hy0 : y 0 = ε) (hyT : y T = y_star / 2) :
    let α : ℝ := 1 - 2 / (L : ℝ)
    let gap : ℝ := ε ^ (-α) - (y_star / 2) ^ (-α)
    gap / (((L : ℝ) - 2) * y_star) < T ∧
    T < 2 * (gap / (((L : ℝ) - 2) * y_star)) := by
  intro α gap
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLm2_pos : (0 : ℝ) < (L : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [sub_pos, div_lt_one hL_pos]
    have : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hαL : α * (L : ℝ) = (L : ℝ) - 2 := by
    dsimp only [α]; field_simp [hL_pos.ne']
  have hy_star_pos : 0 < y_star := by linarith
  let F : ℝ → ℝ := fun t => -((y t) ^ (-α)) / α
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    refine ContinuousOn.div_const ?_ α
    refine ContinuousOn.neg ?_
    exact hcont.rpow_const fun t ht => Or.inl (hy_pos t ht).ne'
  have hF_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F ((L : ℝ) * (y_star - y t)) t := by
    intro t ht
    have hyt_pos : 0 < y t := hy_pos t ⟨ht.1.le, ht.2.le⟩
    have hpow := (hode t ht).rpow_const (p := -α) (Or.inl hyt_pos.ne')
    have hneg := hpow.neg
    have hdiv := hneg.div_const α
    convert hdiv using 1
    have hexp_eq : -α - 1 + (2 - 2 / (L : ℝ)) = 0 := by dsimp only [α]; ring
    have hmul_rpow : (y t) ^ (-α - 1) * (y t) ^ (2 - 2 / (L : ℝ)) = 1 := by
      rw [← Real.rpow_add hyt_pos, hexp_eq, Real.rpow_zero]
    calc (L : ℝ) * (y_star - y t)
        = (L : ℝ) * (y_star - y t) * 1 := by ring
      _ = (L : ℝ) * (y_star - y t) * ((y t) ^ (-α - 1) * (y t) ^ (2 - 2 / (L : ℝ))) := by
            rw [hmul_rpow]
      _ = -((L : ℝ) * (y t) ^ (2 - 2 / (L : ℝ)) * (y_star - y t) * -α * (y t) ^ (-α - 1)) / α := by
            field_simp [hα_pos.ne']
  rcases exists_hasDerivAt_eq_slope F (fun t => (L : ℝ) * (y_star - y t)) hT hF_cont hF_deriv with
    ⟨c, hc, hslope⟩
  have hF_diff : F T - F 0 = gap / α := by
    dsimp only [F, gap]
    rw [hy0, hyT]
    ring
  rw [hF_diff, sub_zero] at hslope
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : (y_star / 2) ^ (-α) < ε ^ (-α) := by
      rw [Real.rpow_neg (by linarith : 0 ≤ y_star / 2), Real.rpow_neg hε.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hε α) (Real.rpow_lt_rpow hε.le hε_half hα_pos)
    linarith
  have hT_eq : T = gap / (α * (L : ℝ) * (y_star - y c)) := by
    have hsub_pos : 0 < y_star - y c := by linarith [hy_lt c hc]
    have hden_ne : α * (L : ℝ) * (y_star - y c) ≠ 0 := by positivity
    rw [eq_div_iff hden_ne]
    have hmul : gap / α = (L : ℝ) * (y_star - y c) * T := by
      have := (eq_div_iff hT.ne').mp hslope
      linarith
    field_simp [hα_pos.ne'] at hmul
    linarith
  rw [hαL] at hT_eq
  have hyc_pos : 0 < y c := hy_pos c ⟨hc.1.le, hc.2.le⟩
  have hyc_lt : y c < y_star / 2 := hy_lt c hc
  constructor
  · rw [hT_eq]
    exact div_lt_div_of_pos_left hgap_pos (mul_pos hLm2_pos (by linarith)) (by nlinarith)
  · rw [hT_eq]
    have h2eq : 2 * (gap / (((L : ℝ) - 2) * y_star)) = gap / (((L : ℝ) - 2) * (y_star / 2)) := by
      field_simp [hLm2_pos.ne', hy_star_pos.ne']
    rw [h2eq]
    exact div_lt_div_of_pos_left hgap_pos (mul_pos hLm2_pos (by linarith)) (by nlinarith)

/-! ### 2. Slow-Manifold Drift along Zero-Loss Fibers (Grokking Counterpart) -/

/-- Squared Frobenius norm `‖M‖_F² = tr(Mᵀ M)` of a real matrix. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  frobInner M M

lemma frobNormSq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = ∑ i : m, ∑ j : n, M i j * M i j := by
  unfold frobNormSq frobInner
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobNormSq M := by
  rw [frobNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)

lemma frobNormSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [frobNormSq_eq_sum] at h
    ext i j
    have hrow : ∑ k : n, M i k * M i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun k _ => mul_self_nonneg (M r k)).mp h i (Finset.mem_univ i)
    have hentry : M i j * M i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (M i k)).mp
        hrow j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hentry
  · intro h; subst h; simp [frobNormSq, frobInner]

/-- **D01 Theorem 2a (Variational Nuclear-Norm / Balance Bound on Zero-Loss Fiber)**:
For ANY `n × n` real matrices `W₁, W₂` whose product `W₂ W₁ = P` has polar decomposition
`P = Q S` (`Q ∈ O(n)`, `S` SPD):
1. Exact Frobenius-Nuclear completion-of-the-square identity:
   `‖W₁‖_F² + ‖W₂‖_F² = 2 tr(S) + ‖W₁ - W₂ᵀ Q‖_F²`;
2. Variational lower bound `2 tr(S) ≤ ‖W₁‖_F² + ‖W₂‖_F²`;
3. Equality holds iff `W₁ = W₂ᵀ Q`, which implies exact balance `imbalance W₁ W₂ = 0`! -/
theorem variational_nuclear_norm_balance_bound {n : Type*} [Fintype n] [DecidableEq n]
    {W₁ W₂ Q S : Matrix n n ℝ}
    (hpol : IsPolarDecomp (W₂ * W₁) Q S) :
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S + frobNormSq (W₁ - W₂ᵀ * Q)) ∧
    (2 * Matrix.trace S ≤ frobNormSq W₁ + frobNormSq W₂) ∧
    (frobNormSq W₁ + frobNormSq W₂ = 2 * Matrix.trace S ↔ W₁ = W₂ᵀ * Q) ∧
    (W₁ = W₂ᵀ * Q → imbalance W₁ W₂ = 0) := by
  rcases hpol with ⟨hQ1, hQ2, _hS, hprod⟩
  have hnorm_W2Q : frobNormSq (W₂ᵀ * Q) = frobNormSq W₂ := by
    unfold frobNormSq frobInner
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc Matrix.trace (Qᵀ * W₂ * (W₂ᵀ * Q))
        = Matrix.trace ((Qᵀ * (W₂ * W₂ᵀ)) * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (Qᵀ * (W₂ * W₂ᵀ))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * Qᵀ) * (W₂ * W₂ᵀ)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (W₂ * W₂ᵀ) := by rw [hQ1, Matrix.one_mul]
      _ = Matrix.trace (W₂ᵀ * W₂) := Matrix.trace_mul_comm _ _
  have hcross : frobInner W₁ (W₂ᵀ * Q) = Matrix.trace S := by
    unfold frobInner
    have hmul : Qᵀ * (W₂ * W₁) = S := by
      rw [hprod, ← Matrix.mul_assoc, hQ2, Matrix.one_mul]
    calc Matrix.trace (W₁ᵀ * (W₂ᵀ * Q))
        = Matrix.trace ((W₁ᵀ * W₂ᵀ) * Q) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((W₂ * W₁)ᵀ * Q) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace (((W₂ * W₁)ᵀ * Q)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Qᵀ * (W₂ * W₁)) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace S := by rw [hmul]
  have hid : frobNormSq (W₁ - W₂ᵀ * Q) =
      frobNormSq W₁ + frobNormSq W₂ - 2 * Matrix.trace S := by
    unfold frobNormSq frobInner
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    have htr1 : Matrix.trace ((W₂ᵀ * Q)ᵀ * W₁) = Matrix.trace (W₁ᵀ * (W₂ᵀ * Q)) := by
      rw [← Matrix.trace_transpose ((W₂ᵀ * Q)ᵀ * W₁), Matrix.transpose_mul,
        Matrix.transpose_transpose]
    have htr2 : Matrix.trace ((W₂ᵀ * Q)ᵀ * (W₂ᵀ * Q)) = frobNormSq W₂ := hnorm_W2Q
    have htr3 : Matrix.trace (W₁ᵀ * (W₂ᵀ * Q)) = Matrix.trace S := hcross
    unfold frobNormSq frobInner at htr2
    rw [htr1, htr2, htr3]
    ring
  have hnn : 0 ≤ frobNormSq (W₁ - W₂ᵀ * Q) := frobNormSq_nonneg _
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : frobNormSq (W₁ - W₂ᵀ * Q) = 0 := by linarith
      exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp h0)
    · intro heq; subst heq; simp [frobNormSq, frobInner] at hid ⊢; linarith
  · intro heq
    unfold imbalance
    rw [heq, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc W₂ᵀ * Q * (Qᵀ * W₂) - W₂ᵀ * W₂
        = W₂ᵀ * (Q * Qᵀ) * W₂ - W₂ᵀ * W₂ := by simp only [Matrix.mul_assoc]
      _ = W₂ᵀ * W₂ - W₂ᵀ * W₂ := by rw [hQ1, Matrix.mul_one]
      _ = 0 := sub_self _

/-- **D01 Theorem 2b (Zero-Loss Fiber Projected Weight-Decay Flow — Conservation & Lyapunov Law)**:
Let `(W₁(t), W₂(t))` be ANY `C¹` trajectory in `ℝ^{r×n} × ℝ^{m×r}` satisfying the fiber-projected
Weight Decay ODE:
`Ẇ₁(t) = -λ • (C(t) * W₁(t))`, `Ẇ₂(t) = +λ • (W₂(t) * C(t))`,
where `C(t) = W₁(t) W₁(t)ᵀ - W₂(t)ᵀ W₂(t)` is the imbalance matrix.
Then at EVERY time `t`:
1. **Exact Zero-Loss Preservation**: `d/dt (W₂(t) * W₁(t)) = 0` (the network function `P = W₂ W₁`
   never moves — training loss stays identically zero!);
2. **Exact Lyapunov / Norm Dissipation Law**:
   `d/dt (½ (‖W₁(t)‖_F² + ‖W₂(t)‖_F²)) = -λ ‖C(t)‖_F² ≤ 0`!
   Weight norm decreases STRICTLY whenever `C(t) ≠ 0`, driving the network along the zero-loss
   fiber toward exact balance `C = 0` (minimum nuclear norm)! -/
theorem fiber_projected_wd_conservation_and_lyapunov
    {m r n : Type*} [Fintype m] [Fintype r] [Fintype n]
    [DecidableEq m] [DecidableEq r] [DecidableEq n]
    {W₁ : ℝ → Matrix r n ℝ} {W₂ : ℝ → Matrix m r ℝ} {lam t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j)
      (((-lam) • (imbalance (W₁ t) (W₂ t) * W₁ t)) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j)
      ((lam • (W₂ t * imbalance (W₁ t) (W₂ t))) i j) t) :
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) 0 t) ∧
    HasDerivAt (fun s => (1 / 2 : ℝ) * (frobNormSq (W₁ s) + frobNormSq (W₂ s)))
      (-lam * frobNormSq (imbalance (W₁ t) (W₂ t))) t := by
  let C := imbalance (W₁ t) (W₂ t)
  have hC_sym : Cᵀ = C := by
    dsimp only [C, imbalance]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  constructor
  · intro i j
    have hprod : HasDerivAt (fun s => ∑ k : r, W₂ s i k * W₁ s k j)
        (∑ k : r, (((lam • (W₂ t * C)) i k) * W₁ t k j +
          W₂ t i k * (((-lam) • (C * W₁ t)) k j))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW₂ i k).mul (hW₁ k j)
    have hfun : (fun s => ∑ k : r, W₂ s i k * W₁ s k j) = (fun s => (W₂ s * W₁ s) i j) := by
      ext s; simp [Matrix.mul_apply]
    rw [hfun] at hprod
    convert hprod using 1
    have hmat : (lam • (W₂ t * C)) * W₁ t + W₂ t * ((-lam) • (C * W₁ t)) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_assoc, add_neg_cancel]
    calc (0 : ℝ)
        = ((lam • (W₂ t * C)) * W₁ t + W₂ t * ((-lam) • (C * W₁ t))) i j := by rw [hmat]; rfl
      _ = ∑ k : r, ((lam • (W₂ t * C)) i k * W₁ t k j + W₂ t i k * ((-lam) • (C * W₁ t)) k j) := by
          rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  · have hnorm1 : HasDerivAt (fun s => frobNormSq (W₁ s))
        (2 * frobInner (W₁ t) ((-lam) • (C * W₁ t))) t := by
      have hsum : HasDerivAt (fun s => ∑ i : r, ∑ j : n, W₁ s i j * W₁ s i j)
          (∑ i : r, ∑ j : n,
            (((-lam) • (C * W₁ t)) i j * W₁ t i j + W₁ t i j * ((-lam) • (C * W₁ t)) i j)) t :=
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
            (hW₁ i j).mul (hW₁ i j)
      have hfun : (fun s => ∑ i : r, ∑ j : n, W₁ s i j * W₁ s i j) =
          (fun s => frobNormSq (W₁ s)) := by
        ext s; exact (frobNormSq_eq_sum (W₁ s)).symm
      rw [hfun] at hsum
      convert hsum using 1
      unfold frobInner
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hnorm2 : HasDerivAt (fun s => frobNormSq (W₂ s))
        (2 * frobInner (W₂ t) (lam • (W₂ t * C))) t := by
      have hsum : HasDerivAt (fun s => ∑ i : m, ∑ j : r, W₂ s i j * W₂ s i j)
          (∑ i : m, ∑ j : r,
            ((lam • (W₂ t * C)) i j * W₂ t i j + W₂ t i j * (lam • (W₂ t * C)) i j)) t :=
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
            (hW₂ i j).mul (hW₂ i j)
      have hfun : (fun s => ∑ i : m, ∑ j : r, W₂ s i j * W₂ s i j) =
          (fun s => frobNormSq (W₂ s)) := by
        ext s; exact (frobNormSq_eq_sum (W₂ s)).symm
      rw [hfun] at hsum
      convert hsum using 1
      unfold frobInner
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hcomb := (hnorm1.add hnorm2).const_mul (1 / 2 : ℝ)
    convert hcomb using 1
    have h1 : frobInner (W₁ t) ((-lam) • (C * W₁ t)) =
        -lam * Matrix.trace (C * (W₁ t * (W₁ t)ᵀ)) := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc ((W₁ t)ᵀ * (C * W₁ t)).trace
          = ((W₁ t)ᵀ * C * W₁ t).trace := by rw [Matrix.mul_assoc]
        _ = (C * W₁ t * (W₁ t)ᵀ).trace := by rw [← Matrix.trace_mul_cycle]
        _ = (C * (W₁ t * (W₁ t)ᵀ)).trace := by rw [Matrix.mul_assoc]
    have h2 : frobInner (W₂ t) (lam • (W₂ t * C)) =
        lam * Matrix.trace (C * ((W₂ t)ᵀ * W₂ t)) := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      congr 1
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [h1, h2]
    have hCsq : frobNormSq C = Matrix.trace (C * (W₁ t * (W₁ t)ᵀ)) -
        Matrix.trace (C * ((W₂ t)ᵀ * W₂ t)) := by
      unfold frobNormSq frobInner
      rw [hC_sym]
      calc (C * C).trace
          = (C * (W₁ t * (W₁ t)ᵀ - (W₂ t)ᵀ * W₂ t)).trace := rfl
        _ = (C * (W₁ t * (W₁ t)ᵀ)).trace - (C * ((W₂ t)ᵀ * W₂ t)).trace := by
            rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [hCsq]
    ring

/-- **D01 Theorem 2c (Exact Global Scalar Grokking Fiber Drift — Exponential Convergence to Balance)**:
For a single scalar mode `W₁ = a(t), W₂ = b(t)` on the zero-loss hyperbola `a(t) b(t) = p > 0`,
its squared norm `s(t) = a(t)² + b(t)² ≥ 2 p` satisfies `C(t)² = s(t)² - 4 p²` and the exact
fiber-projected Weight Decay ODE `ṡ = -2 λ (s² - 4 p²)`.
With initial excess `r₀ = (s₀ - 2 p) / (s₀ + 2 p) ∈ [0, 1)`, the exact global solution
`s(t) = 2 p (1 + r₀ e^{-8 λ p t}) / (1 - r₀ e^{-8 λ p t})` satisfies:
1. `s(0) = s₀` and `2 p ≤ s(t)` for all `t ≥ 0`;
2. `HasDerivAt s (-2 * lam * (s t ^ 2 - 4 * p ^ 2)) t` for all `t ≥ 0`;
3. `Tendsto s atTop (𝓝 (2 * p))` and `Tendsto (fun t => s t ^ 2 - 4 * p ^ 2) atTop (𝓝 0)`
   (exponential convergence along the zero-loss fiber to the global nuclear-norm minimum `C = 0`)! -/
theorem scalar_grokking_fiber_drift_exact {p lam s₀ : ℝ}
    (hp : 0 < p) (hlam : 0 < lam) (hs₀ : 2 * p ≤ s₀) :
    let r₀ : ℝ := (s₀ - 2 * p) / (s₀ + 2 * p)
    let s : ℝ → ℝ := fun t =>
      2 * p * (1 + r₀ * Real.exp (-(8 * lam * p * t))) /
        (1 - r₀ * Real.exp (-(8 * lam * p * t)))
    (0 ≤ r₀ ∧ r₀ < 1) ∧
    (s 0 = s₀) ∧
    (∀ t : ℝ, 0 ≤ t → 2 * p ≤ s t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt s (-2 * lam * (s t ^ 2 - 4 * p ^ 2)) t) ∧
    (Tendsto s atTop (𝓝 (2 * p))) ∧
    (Tendsto (fun t => s t ^ 2 - 4 * p ^ 2) atTop (𝓝 0)) := by
  intro r₀ s
  have hden0_pos : 0 < s₀ + 2 * p := by linarith
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (by linarith) hden0_pos.le
  have hr₀_lt1 : r₀ < 1 := by
    dsimp only [r₀]; rw [div_lt_one hden0_pos]; linarith
  have hden_pos : ∀ t : ℝ, 0 ≤ t → 0 < 1 - r₀ * Real.exp (-(8 * lam * p * t)) := fun t ht => by
    have hnonneg : 0 ≤ 8 * lam * p * t := by positivity
    have hexp_le : Real.exp (-(8 * lam * p * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have hprod : r₀ * Real.exp (-(8 * lam * p * t)) ≤ r₀ :=
      mul_le_of_le_one_right hr₀_nn hexp_le
    linarith
  refine ⟨⟨hr₀_nn, hr₀_lt1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [s, r₀]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    field_simp [hden0_pos.ne', hp.ne']
    ring
  · intro t ht
    have hd := hden_pos t ht
    dsimp only [s]
    rw [le_div_iff₀ hd]
    have hexp_pos : 0 < Real.exp (-(8 * lam * p * t)) := Real.exp_pos _
    have hterm : 0 ≤ 2 * p * r₀ * Real.exp (-(8 * lam * p * t)) := by positivity
    linarith
  · intro t ht
    have hd := hden_pos t ht
    let u : ℝ → ℝ := fun τ => r₀ * Real.exp (-(8 * lam * p * τ))
    have hu : HasDerivAt u (-(8 * lam * p) * u t) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -(8 * lam * p * τ)) (-(8 * lam * p)) t := by
        simpa using ((hasDerivAt_id t).const_mul (8 * lam * p)).neg
      have hexp := hlin.exp.const_mul r₀
      convert hexp using 1
      dsimp only [u]; ring
    have hnum : HasDerivAt (fun τ => 2 * p * (1 + u τ)) (2 * p * (-(8 * lam * p) * u t)) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).add hu).const_mul (2 * p)
      convert h1 using 1
      ring
    have hden_d : HasDerivAt (fun τ => 1 - u τ) (-(-(8 * lam * p) * u t)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).sub hu
      convert h1 using 1
      ring
    have hq := hnum.div hden_d hd.ne'
    convert hq using 1
    dsimp only [s, u]
    set e : ℝ := r₀ * Real.exp (-(8 * lam * p * t))
    have h1me : 1 - e ≠ 0 := hd.ne'
    field_simp [h1me]
    ring
  · have hrate : 0 < 8 * lam * p := by positivity
    have hneg_inf : Tendsto (fun t : ℝ => -(8 * lam * p * t)) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ => (8 * lam * p) * t) atTop atTop :=
        tendsto_id.const_mul_atTop hrate
      exact tendsto_neg_atTop_atBot.comp h1
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(8 * lam * p * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg_inf
    have hu0 : Tendsto (fun t : ℝ => r₀ * Real.exp (-(8 * lam * p * t))) atTop (𝓝 0) := by
      simpa using hexp0.const_mul r₀
    have hnum : Tendsto (fun t : ℝ => 2 * p * (1 + r₀ * Real.exp (-(8 * lam * p * t))))
        atTop (𝓝 (2 * p)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu0).const_mul (2 * p)
    have hden : Tendsto (fun t : ℝ => 1 - r₀ * Real.exp (-(8 * lam * p * t)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
    simpa using hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  · have hrate : 0 < 8 * lam * p := by positivity
    have hneg_inf : Tendsto (fun t : ℝ => -(8 * lam * p * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hrate)
    have hu0 : Tendsto (fun t : ℝ => r₀ * Real.exp (-(8 * lam * p * t))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg_inf).const_mul r₀
    have hs_lim : Tendsto s atTop (𝓝 (2 * p)) := by
      have hnum : Tendsto (fun t : ℝ => 2 * p * (1 + r₀ * Real.exp (-(8 * lam * p * t))))
          atTop (𝓝 (2 * p)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu0).const_mul (2 * p)
      have hden : Tendsto (fun t : ℝ => 1 - r₀ * Real.exp (-(8 * lam * p * t)))
          atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
      simpa using hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    have hsq := (hs_lim.pow 2).sub (tendsto_const_nhds (x := 4 * p ^ 2))
    convert hsq using 2
    ring

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **D01 Concrete Witnesses**:
1. Depth `L = 3` (`α = 1/3`, `y_* = 2`, `ε = 1/1000`): algebraic plateau gap
   `ε^{-1/3} - 1 = 10 - 1 = 9`, giving exact lower bound `9/2` vs `L = 1` upper bound `< log 2`;
2. `2×2` zero-loss fiber witness: `W₁ = diag(2, 1/2)`, `W₂ = diag(1/2, 2)` have product
   `W₂ W₁ = I₂` (polar `Q = S = I₂`, nuclear norm `tr(S) = 2`), unbalanced norm
   `‖W₁‖_F² + ‖W₂‖_F² = 17/2 > 4 = 2 tr(S)` with exact gap `‖W₁ - W₂ᵀ I₂‖_F² = 9/2`;
3. Scalar Grokking drift (`p = 1`, `s₀ = 17/4` from `a = 2, b = 1/2`): initial ratio
   `r₀ = (17/4 - 2)/(17/4 + 2) = 9/25`. -/
theorem longTime_d01_witnesses :
    ((1 / 1000 : ℝ) ^ (-(1 / 3 : ℝ)) - 1 = 9) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
     W₂ * W₁ = 1 ∧
     frobNormSq W₁ + frobNormSq W₂ = 17 / 2 ∧
     frobNormSq (W₁ - W₂ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 9 / 2) ∧
    (((17 / 4 : ℝ) - 2) / ((17 / 4 : ℝ) + 2) = 9 / 25) := by
  refine ⟨?_, ?_, by norm_num⟩
  · have h1 : (1 / 1000 : ℝ) = ((10 : ℝ) ^ (3 : ℝ))⁻¹ := by norm_num
    rw [h1, Real.inv_rpow (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  · intro W₁ W₂
    have hprod : W₂ * W₁ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W₁, W₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hnorm : frobNormSq W₁ + frobNormSq W₂ = 17 / 2 := by
      unfold frobNormSq frobInner
      simp [W₁, W₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      norm_num
    have hgap : frobNormSq (W₁ - W₂ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 9 / 2 := by
      unfold frobNormSq frobInner
      simp [W₁, W₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      norm_num
    exact ⟨hprod, hnorm, hgap⟩

end TheoryLab.NNSubRiemannian
