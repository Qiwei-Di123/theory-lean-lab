import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E13DeepBuresCodazzi
import TheoryLab.NNSubRiemannian.E14DeepSymRootAndScalar
import TheoryLab.NNSubRiemannian.E17DiagonalQPotential

/-!
# E18: Universal All-Depth `L ≥ 2` Daleckii-Krein Softening Ratio, Conjugate-Depth Duality & Complete `L = 2` Arcsinh Classification

Unifies `E12` (KL / Tsallis / Bures-Wasserstein), `E14` (canonical all-depth `SPD(2)` balanced metric
`deepBalancedG m`), `E16` (matrix arcsinh), and `E17` (`L = 2` arcsinh `tanh δ / δ` gap):

1. **Universal `sinhc`, `rhoDepth`, Conjugate-Depth Duality & Strict Depth Monotonicity**:
   - Define `sinhc x := if x = 0 then 1 else Real.sinh x / x`, prove positivity, evenness,
     continuity on all of `ℝ`, `sinhc x ≥ 1`, and strict monotonicity on `[0, ∞)`.
   - Define `rhoDepth L u := (cosh u)⁻¹ * (sinhc (2 / L * u) / sinhc ((1 - 2 / L) * u))` and
     `rhoInf u := (cosh u * sinhc u)⁻¹` (`= 2 u / sinh (2 u)` for `u ≠ 0`).
   - Exact closed forms:
     - `L = 2`: `rhoDepth 2 u = tanh u / u` (Bures-Wasserstein vs. Von Neumann KL!);
     - `L = 3`: `rhoDepth 3 u = (2 cosh (2 u / 3) - 1)⁻¹`;
     - `L = 4`: `rhoDepth 4 u = (cosh u)⁻¹`;
     - `L → ∞`: `rhoDepth L u → rhoInf u`.
   - **Conjugate-Depth Geometric-Mean Duality**: for every `L > 2`, putting `L' = 2 L / (L - 2)`,
     `rhoDepth L u * rhoDepth L' u = (rhoDepth 4 u) ^ 2` (specializing to `(2, ∞)` and `(3, 6)`!).
   - **Strict Depth Monotonicity**: for every `u ≠ 0` and `2 ≤ L₁ < L₂`,
     `0 < rhoInf u < rhoDepth L₂ u < rhoDepth L₁ u < 1`.
2. **All-Depth `L = m + 1 ≥ 2` `deepBalancedG` vs. Spectral Tsallis Daleckii-Krein Ratio**:
   - Diagonal entries `(0, 0)` and `(1, 1)` of `deepBalancedG m diag(g^L, h^L)` match `∇² Ψ_L`
     (`klScalar''` for `L = 2`, `tsallisScalar'' L` for `L ≥ 3`) **identically** for all `g, h > 0`.
   - Rotational entry `(2, 2)` satisfies the **exact master identity** for all `m ≥ 1`, `g, h > 0`,
     `g ≠ h`, with `u = log(g^L / h^L) / 2`:
     `(deepBalancedG m diag(g^L, h^L)) 2 2 = rhoDepth L u * tsallisDK m (g^L) (h^L)`.
   - Deduces the exact fixed-eigenvalue strict depth hierarchy: deeper networks strictly soften
     their rotational stiffness relative to their spectral Tsallis mirror-descent twin at every
     added layer!
3. **Complete Rich-Limit Classification of E17's `L = 2` Arcsinh Ratio (All `a ≠ b` in `ℝ`)**:
   - Closes E17's remaining same-sign case `a * b > 0`: `tanh(δ(c)) / δ(c) → rhoDepth 2 u ∈ (0, 1)`
     where `u = log(|a| / |b|) / 2` (matching Bures-Wasserstein vs. Von Neumann KL for `a, b > 0`).
   - Packages the complete classification across all `(a, b) ∈ ℝ²` with `a ≠ b` (`c → ∞` gives `1`;
     `c → 0⁺` gives `0` when `a * b ≤ 0` and `rhoDepth 2 (log(|a|/|b|)/2)` when `a * b > 0`).
4. **Exact Rational & Conjugate-Depth Witnesses (`L = 1, 2, 3, 4, 6, ∞`)**:
   - Fixed-root (`g = 2, h = 1`): `L = 1 → 1`, `L = 2 → 3/(5 log 2)`, `L = 3 → 2/3`,
     `L = 4 → 8/17`, `L = 6 → 64/325`.
   - Fixed-eigenvalue (`a = 64, b = 1`, `u = 3 log 2`): exact `(3, 6)` duality
     `(4/13) * (64/325) = (16/65)^2` and strict chain
     `0 < 256 log 2 / 1365 < 64/325 < 16/65 < 4/13 < 21/(65 log 2) < 1`.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Universal `sinhc`, `rhoDepth`, Conjugate-Depth Duality & Strict Depth Monotonicity -/

private lemma e18_hasDerivAt_sinh (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s := by
  have h := ((Real.hasDerivAt_exp s).sub
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    change Real.sinh x = (Real.exp x - Real.exp (-x)) / 2; exact Real.sinh_eq x)).congr_deriv ?_
  rw [Real.cosh_eq]; ring

private lemma e18_hasDerivAt_cosh (s : ℝ) : HasDerivAt Real.cosh (Real.sinh s) s := by
  have h := ((Real.hasDerivAt_exp s).add
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s))).div_const 2
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
    change Real.cosh x = (Real.exp x + Real.exp (-x)) / 2; exact Real.cosh_eq x)).congr_deriv ?_
  rw [Real.sinh_eq]; ring

private lemma e18_cosh_gt_one {s : ℝ} (hs : 0 < s) : 1 < Real.cosh s := by
  rw [Real.cosh_eq]
  have hprod : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
  have hsq : 0 < (Real.exp s - Real.exp (-s)) ^ 2 := sq_pos_of_pos (by linarith)
  have hexp_sq : (Real.exp s + Real.exp (-s)) ^ 2 = (Real.exp s - Real.exp (-s)) ^ 2 + 4 := by
    calc (Real.exp s + Real.exp (-s)) ^ 2
        = (Real.exp s - Real.exp (-s)) ^ 2 + 4 * (Real.exp s * Real.exp (-s)) := by ring
      _ = (Real.exp s - Real.exp (-s)) ^ 2 + 4 := by rw [hprod]; ring
  nlinarith [hexp_sq, hsq, Real.exp_pos s, Real.exp_pos (-s)]

private lemma e18_sinh_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Real.sinh s := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show -s < s by linarith)]

private lemma e18_sinh_ne_zero {s : ℝ} (hs : s ≠ 0) : Real.sinh s ≠ 0 := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · have h : 0 < Real.sinh (-s) := e18_sinh_pos_of_pos (neg_pos.mpr hneg)
    rw [Real.sinh_neg] at h; linarith
  · exact ne_of_gt (e18_sinh_pos_of_pos hpos)

private lemma e18_self_lt_sinh {s : ℝ} (hs : 0 < s) : s < Real.sinh s := by
  set f : ℝ → ℝ := fun t => Real.sinh t - t
  have hd : ∀ t : ℝ, HasDerivAt f (Real.cosh t - 1) t := fun t =>
    (e18_hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        have htp : 0 < t := by simpa [interior_Ici] using ht
        linarith [e18_cosh_gt_one htp])
  have h := hmono Set.left_mem_Ici (le_of_lt hs) hs
  simp only [f, Real.sinh_zero, sub_self] at h
  linarith

private lemma e18_sinh_lt_mul_cosh {s : ℝ} (hs : 0 < s) : Real.sinh s < s * Real.cosh s := by
  set f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hd : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := fun t =>
    (((hasDerivAt_id t).mul (e18_hasDerivAt_cosh t)).sub (e18_hasDerivAt_sinh t)).congr_deriv
      (by simp [id])
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hd t).deriv]
        have htp : 0 < t := by simpa [interior_Ici] using ht
        exact mul_pos htp (e18_sinh_pos_of_pos htp))
  have h := hmono Set.left_mem_Ici (le_of_lt hs) hs
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at h
  linarith

/-- Analytic cardinal hyperbolic sine `sinhc x = sinh x / x` with `sinhc 0 = 1`. -/
noncomputable def sinhc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sinh x / x

lemma sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc]

lemma sinhc_of_ne {x : ℝ} (hx : x ≠ 0) : sinhc x = Real.sinh x / x := by
  simp [sinhc, hx]

lemma sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [sinhc_of_ne hnx, sinhc_of_ne hx, Real.sinh_neg]
    ring

lemma sinhc_abs (x : ℝ) : sinhc |x| = sinhc x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, sinhc_neg]

lemma sinhc_ge_one (x : ℝ) : 1 ≤ sinhc x := by
  rw [← sinhc_abs x]
  by_cases hx : |x| = 0
  · rw [hx, sinhc_zero]
  · have hpos : 0 < |x| := lt_of_le_of_ne (abs_nonneg x) (Ne.symm hx)
    rw [sinhc_of_ne hx, le_div_iff₀ hpos, one_mul]
    exact le_of_lt (e18_self_lt_sinh hpos)

lemma sinhc_pos (x : ℝ) : 0 < sinhc x :=
  lt_of_lt_of_le zero_lt_one (sinhc_ge_one x)

lemma sinhc_gt_one_of_ne {x : ℝ} (hx : x ≠ 0) : 1 < sinhc x := by
  rw [← sinhc_abs x]
  have hpos : 0 < |x| := abs_pos.mpr hx
  rw [sinhc_of_ne (ne_of_gt hpos), lt_div_iff₀ hpos, one_mul]
  exact e18_self_lt_sinh hpos

/-- `sinhc` is strictly increasing on `[0, ∞)`. -/
theorem sinhc_strictMonoOn_Ici : StrictMonoOn sinhc (Set.Ici 0) := by
  have hpos_mono : StrictMonoOn (fun x : ℝ => Real.sinh x / x) (Set.Ioi 0) := by
    have hd : ∀ x ∈ interior (Set.Ioi (0 : ℝ)),
        HasDerivAt (fun t : ℝ => Real.sinh t / t)
          ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := fun x hx => by
      have hxp : 0 < x := by simpa [interior_Ioi] using hx
      exact ((e18_hasDerivAt_sinh x).div (hasDerivAt_id x) (ne_of_gt hxp)).congr_deriv
        (by dsimp only [id]; ring)
    exact strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (Real.continuous_sinh.continuousAt.div continuous_id.continuousAt
        (ne_of_gt hx)).continuousWithinAt)
      (fun x hx => by
        have hxp : 0 < x := by simpa [interior_Ioi] using hx
        rw [(hd x hx).deriv]
        exact div_pos (sub_pos.mpr (e18_sinh_lt_mul_cosh hxp)) (sq_pos_of_pos hxp))
  intro x hx y hy hlt
  by_cases hx0 : x = 0
  · subst hx0
    rw [sinhc_zero]
    exact sinhc_gt_one_of_ne (ne_of_gt hlt)
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hyp : 0 < y := lt_trans hxp hlt
    rw [sinhc_of_ne (ne_of_gt hxp), sinhc_of_ne (ne_of_gt hyp)]
    exact hpos_mono hxp hyp hlt

/-- `sinhc` is continuous on all of `ℝ`. -/
lemma continuous_sinhc : Continuous sinhc := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    rw [continuousAt_iff_punctured_nhds, sinhc_zero]
    have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ * (Real.sinh (0 + t) - Real.sinh 0))
        (nhdsWithin 0 {0}ᶜ) (nhds (Real.cosh 0)) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero).mp (e18_hasDerivAt_sinh 0)
      simpa [smul_eq_mul] using h
    rw [Real.cosh_zero] at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, Real.sinh_zero, sub_zero, sinhc_of_ne ht0, div_eq_inv_mul]
  · have hcont : ContinuousAt (fun t : ℝ => Real.sinh t / t) x :=
      Real.continuous_sinh.continuousAt.div continuous_id.continuousAt hx
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact (sinhc_of_ne ht).symm

/-- Universal depth-`L` rotational softening ratio relative to the spectral Tsallis mirror twin:
`ρ_L(u) = sech(u) · sinhc((2/L) u) / sinhc((1 - 2/L) u)` (for `L ≥ 2`). -/
noncomputable def rhoDepth (L u : ℝ) : ℝ :=
  (Real.cosh u)⁻¹ * (sinhc (2 / L * u) / sinhc ((1 - 2 / L) * u))

/-- Universal infinite-depth softening limit `ρ_∞(u) = 1 / (cosh u · sinhc u) = 2u / sinh(2u)`. -/
noncomputable def rhoInf (u : ℝ) : ℝ :=
  (Real.cosh u * sinhc u)⁻¹

lemma rhoDepth_pos (L u : ℝ) : 0 < rhoDepth L u :=
  mul_pos (inv_pos.mpr (Real.cosh_pos u)) (div_pos (sinhc_pos _) (sinhc_pos _))

lemma rhoInf_pos (u : ℝ) : 0 < rhoInf u :=
  inv_pos.mpr (mul_pos (Real.cosh_pos u) (sinhc_pos u))

lemma rhoDepth_zero (L : ℝ) : rhoDepth L 0 = 1 := by
  simp [rhoDepth, sinhc_zero, Real.cosh_zero]

lemma rhoInf_zero : rhoInf 0 = 1 := by
  simp [rhoInf, sinhc_zero, Real.cosh_zero]

lemma rhoDepth_neg (L u : ℝ) : rhoDepth L (-u) = rhoDepth L u := by
  unfold rhoDepth
  rw [Real.cosh_neg, mul_neg, mul_neg, sinhc_neg, sinhc_neg]

lemma rhoDepth_abs (L u : ℝ) : rhoDepth L |u| = rhoDepth L u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu, rhoDepth_neg]

lemma rhoInf_abs (u : ℝ) : rhoInf |u| = rhoInf u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_neg hu]; unfold rhoInf; rw [Real.cosh_neg, sinhc_neg]

lemma rhoInf_eq {u : ℝ} (hu : u ≠ 0) : rhoInf u = u / (Real.sinh u * Real.cosh u) := by
  unfold rhoInf
  rw [sinhc_of_ne hu]
  field_simp [hu, ne_of_gt (Real.cosh_pos u), e18_sinh_ne_zero hu]

lemma rhoInf_eq_two_u_div_sinh_two_u {u : ℝ} (hu : u ≠ 0) :
    rhoInf u = 2 * u / Real.sinh (2 * u) := by
  rw [rhoInf_eq hu, show 2 * u = u + u by ring, Real.sinh_add]
  have hsh : Real.sinh u ≠ 0 := e18_sinh_ne_zero hu
  have hch : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  field_simp [hsh, hch]

/-- Closed form at `L = 2`: `ρ_2(u) = tanh u / u` (matching Bures-Wasserstein vs. Von Neumann KL). -/
theorem rhoDepth_two {u : ℝ} (hu : u ≠ 0) : rhoDepth 2 u = Real.tanh u / u := by
  unfold rhoDepth
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul, sub_self, zero_mul, sinhc_zero, div_one,
    sinhc_of_ne hu, Real.tanh_eq_sinh_div_cosh]
  field_simp [hu, ne_of_gt (Real.cosh_pos u)]

/-- Closed form at `L = 3`: `ρ_3(u) = 1 / (2 cosh(2u/3) - 1)`. -/
theorem rhoDepth_three (u : ℝ) : rhoDepth 3 u = (2 * Real.cosh (2 * u / 3) - 1)⁻¹ := by
  by_cases hu : u = 0
  · subst hu; rw [rhoDepth_zero]; norm_num [Real.cosh_zero]
  · set t := u / 3
    have ht : t ≠ 0 := div_ne_zero hu (by norm_num)
    have h2t : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
    have hsh_ne : Real.sinh t ≠ 0 := e18_sinh_ne_zero ht
    have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hsh2_eq : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    have hsinh_2t : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
      rw [show 2 * t = t + t by ring, Real.sinh_add]; ring
    have hcosh_2t : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
      rw [show 2 * t = t + t by ring, Real.cosh_add,
        show Real.sinh t * Real.sinh t = Real.sinh t ^ 2 by ring, hsh2_eq]
      ring
    have hcosh_3t : Real.cosh u = Real.cosh t * (2 * Real.cosh (2 * t) - 1) := by
      rw [show u = 2 * t + t by dsimp only [t]; ring, Real.cosh_add, hsinh_2t, hcosh_2t]
      calc (2 * Real.cosh t ^ 2 - 1) * Real.cosh t + 2 * Real.sinh t * Real.cosh t * Real.sinh t
          = (2 * Real.cosh t ^ 2 - 1) * Real.cosh t + 2 * Real.cosh t * Real.sinh t ^ 2 := by ring
        _ = (2 * Real.cosh t ^ 2 - 1) * Real.cosh t + 2 * Real.cosh t * (Real.cosh t ^ 2 - 1) := by
              rw [hsh2_eq]
        _ = Real.cosh t * (2 * (2 * Real.cosh t ^ 2 - 1) - 1) := by ring
    have hden_pos : 0 < 2 * Real.cosh (2 * t) - 1 := by
      have hge : 1 ≤ Real.cosh (2 * t) := by
        rcases le_or_gt 0 (2 * t) with h | h
        · rcases eq_or_lt_of_le h with h0 | hpos
          · rw [← h0, Real.cosh_zero]
          · exact le_of_lt (e18_cosh_gt_one hpos)
        · rw [← Real.cosh_neg]; exact le_of_lt (e18_cosh_gt_one (neg_pos.mpr h))
      linarith
    unfold rhoDepth
    rw [show (2 : ℝ) / 3 * u = 2 * t by dsimp only [t]; ring,
      show (1 - (2 : ℝ) / 3) * u = t by dsimp only [t]; ring,
      show 2 * u / 3 = 2 * t by dsimp only [t]; ring,
      sinhc_of_ne h2t, sinhc_of_ne ht, hsinh_2t, hcosh_3t]
    field_simp [ht, hsh_ne, ne_of_gt hch_pos, ne_of_gt hden_pos]

/-- Closed form at `L = 4` (self-conjugate midpoint!): `ρ_4(u) = sech u`. -/
theorem rhoDepth_four (u : ℝ) : rhoDepth 4 u = (Real.cosh u)⁻¹ := by
  unfold rhoDepth
  rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    div_self (ne_of_gt (sinhc_pos _)), mul_one]

/-- **Exact Conjugate-Depth Geometric-Mean Duality**: for every `L > 2`, with conjugate depth
`L' = 2 L / (L - 2)`, `ρ_L(u) · ρ_{L'}(u) = ρ_4(u)² = sech²(u)`. -/
theorem rhoDepth_conjugate_duality {L : ℝ} (hL : 2 < L) (u : ℝ) :
    rhoDepth L u * rhoDepth (2 * L / (L - 2)) u = (rhoDepth 4 u) ^ 2 := by
  have hL0 : L ≠ 0 := by linarith
  have hLm2 : L - 2 ≠ 0 := by linarith
  rw [rhoDepth_four]
  unfold rhoDepth
  have hx : 2 / (2 * L / (L - 2)) = 1 - 2 / L := by field_simp [hL0, hLm2]
  rw [hx, show (1 : ℝ) - (1 - 2 / L) = 2 / L by ring]
  have hs1 : sinhc (2 / L * u) ≠ 0 := ne_of_gt (sinhc_pos _)
  have hs2 : sinhc ((1 - 2 / L) * u) ≠ 0 := ne_of_gt (sinhc_pos _)
  field_simp [hs1, hs2]
  exact div_self (mul_ne_zero (ne_of_gt (sinhc_pos _)) (ne_of_gt (sinhc_pos _)))

/-- `(2, ∞)` duality: `ρ_2(u) · ρ_∞(u) = ρ_4(u)² = sech²(u)`. -/
theorem rhoDepth_two_mul_rhoInf (u : ℝ) :
    rhoDepth 2 u * rhoInf u = (rhoDepth 4 u) ^ 2 := by
  rw [rhoDepth_four]
  unfold rhoDepth rhoInf
  rw [show (2 : ℝ) / 2 = 1 by norm_num, one_mul, sub_self, zero_mul, sinhc_zero, div_one]
  have hs : sinhc u ≠ 0 := ne_of_gt (sinhc_pos u)
  have hc : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
  field_simp [hs, hc]

/-- `(3, 6)` duality: `ρ_3(u) · ρ_6(u) = ρ_4(u)² = sech²(u)`. -/
theorem rhoDepth_three_mul_rhoDepth_six (u : ℝ) :
    rhoDepth 3 u * rhoDepth 6 u = (rhoDepth 4 u) ^ 2 := by
  have h := rhoDepth_conjugate_duality (L := 3) (by norm_num) u
  have h6 : (2 : ℝ) * 3 / (3 - 2) = 6 := by norm_num
  rwa [h6] at h

/-- **Exact Strict Monotonicity in Depth**: for every `u ≠ 0` and `2 ≤ L₁ < L₂`,
`ρ_{L₂}(u) < ρ_{L₁}(u)`. -/
theorem rhoDepth_strictAntiOn_depth {u : ℝ} (hu : u ≠ 0) {L₁ L₂ : ℝ}
    (hL₁ : 2 ≤ L₁) (hlt : L₁ < L₂) :
    rhoDepth L₂ u < rhoDepth L₁ u := by
  rw [← rhoDepth_abs L₁ u, ← rhoDepth_abs L₂ u]
  set v := |u|
  have hv : 0 < v := abs_pos.mpr hu
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  have hx_lt : 2 / L₂ < 2 / L₁ := div_lt_div_of_pos_left (by norm_num) hL₁_pos hlt
  have hx₁_le1 : 2 / L₁ ≤ 1 := (div_le_one hL₁_pos).mpr hL₁
  have hx₂_pos : 0 < 2 / L₂ := by positivity
  have hnum_lt : sinhc (2 / L₂ * v) < sinhc (2 / L₁ * v) :=
    sinhc_strictMonoOn_Ici
      (mul_nonneg (le_of_lt hx₂_pos) (le_of_lt hv))
      (mul_nonneg (le_of_lt (div_pos (by norm_num) hL₁_pos)) (le_of_lt hv))
      (mul_lt_mul_of_pos_right hx_lt hv)
  have hden_lt : sinhc ((1 - 2 / L₁) * v) < sinhc ((1 - 2 / L₂) * v) :=
    sinhc_strictMonoOn_Ici
      (mul_nonneg (by linarith) (le_of_lt hv))
      (mul_nonneg (by linarith) (le_of_lt hv))
      (mul_lt_mul_of_pos_right (by linarith) hv)
  have hratio_lt : sinhc (2 / L₂ * v) / sinhc ((1 - 2 / L₂) * v) <
      sinhc (2 / L₁ * v) / sinhc ((1 - 2 / L₁) * v) :=
    calc sinhc (2 / L₂ * v) / sinhc ((1 - 2 / L₂) * v)
        < sinhc (2 / L₁ * v) / sinhc ((1 - 2 / L₂) * v) :=
            div_lt_div_of_pos_right hnum_lt (sinhc_pos _)
      _ < sinhc (2 / L₁ * v) / sinhc ((1 - 2 / L₁) * v) :=
            div_lt_div_of_pos_left (sinhc_pos _) (sinhc_pos _) hden_lt
  unfold rhoDepth
  exact mul_lt_mul_of_pos_left hratio_lt (inv_pos.mpr (Real.cosh_pos v))

/-- **Universal Strict Sandwich**: for every `u ≠ 0` and every `L > 2`,
`0 < ρ_∞(u) < ρ_L(u) < ρ_2(u) < 1`. -/
theorem rhoDepth_bounds_and_hierarchy {u : ℝ} (hu : u ≠ 0) {L : ℝ} (hL : 2 < L) :
    0 < rhoInf u ∧ rhoInf u < rhoDepth L u ∧ rhoDepth L u < rhoDepth 2 u ∧ rhoDepth 2 u < 1 := by
  have hlt2 : rhoDepth L u < rhoDepth 2 u := rhoDepth_strictAntiOn_depth hu (le_refl 2) hL
  have hgt_inf : rhoInf u < rhoDepth L u := by
    rw [← rhoInf_abs u, ← rhoDepth_abs L u]
    set v := |u|
    have hv : 0 < v := abs_pos.mpr hu
    have hL_pos : 0 < L := by linarith
    have h2L_pos : 0 < 2 / L := by positivity
    have h2L_lt1 : 2 / L < 1 := (div_lt_one hL_pos).mpr hL
    have hnum : 1 < sinhc (2 / L * v) := sinhc_gt_one_of_ne (ne_of_gt (mul_pos h2L_pos hv))
    have hden : sinhc ((1 - 2 / L) * v) < sinhc v :=
      sinhc_strictMonoOn_Ici
        (mul_nonneg (by linarith) (le_of_lt hv))
        (le_of_lt hv)
        (by nlinarith)
    have hrat : (sinhc v)⁻¹ < sinhc (2 / L * v) / sinhc ((1 - 2 / L) * v) := by
      rw [inv_eq_one_div]
      calc 1 / sinhc v < sinhc (2 / L * v) / sinhc v :=
              div_lt_div_of_pos_right hnum (sinhc_pos _)
        _ < sinhc (2 / L * v) / sinhc ((1 - 2 / L) * v) :=
              div_lt_div_of_pos_left (sinhc_pos _) (sinhc_pos _) hden
    unfold rhoInf rhoDepth
    rw [mul_inv_rev, mul_comm (sinhc v)⁻¹]
    exact mul_lt_mul_of_pos_left hrat (inv_pos.mpr (Real.cosh_pos v))
  have hlt1 : rhoDepth 2 u < 1 := by
    rw [← rhoDepth_abs 2 u, rhoDepth_two (ne_of_gt (abs_pos.mpr hu)), Real.tanh_eq_sinh_div_cosh,
      div_div, div_lt_one (mul_pos (Real.cosh_pos _) (abs_pos.mpr hu)), mul_comm]
    exact e18_sinh_lt_mul_cosh (abs_pos.mpr hu)
  exact ⟨rhoInf_pos u, hgt_inf, hlt2, hlt1⟩

/-- **Infinite-Depth Convergence**: `ρ_L(u) → ρ_∞(u)` as `L → ∞` (`L : ℕ`). -/
theorem rhoDepth_tendsto_rhoInf (u : ℝ) :
    Filter.Tendsto (fun L : ℕ => rhoDepth (L : ℝ) u) Filter.atTop (nhds (rhoInf u)) := by
  have hdiv : Filter.Tendsto (fun L : ℕ => (2 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum_arg : Filter.Tendsto (fun L : ℕ => (2 : ℝ) / (L : ℝ) * u) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = 0 * u by ring]
    exact hdiv.mul_const u
  have hden_arg : Filter.Tendsto (fun L : ℕ => (1 - (2 : ℝ) / (L : ℝ)) * u) Filter.atTop (nhds u) := by
    have h1 : Filter.Tendsto (fun L : ℕ => (1 : ℝ) - (2 : ℝ) / (L : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    rw [sub_zero] at h1
    have h2 : Filter.Tendsto (fun L : ℕ => ((1 : ℝ) - (2 : ℝ) / (L : ℝ)) * u) Filter.atTop (nhds (1 * u)) :=
      h1.mul_const u
    rwa [one_mul] at h2
  have hnum : Filter.Tendsto (fun L : ℕ => sinhc ((2 : ℝ) / (L : ℝ) * u)) Filter.atTop (nhds 1) := by
    rw [← sinhc_zero]
    exact (continuous_sinhc.continuousAt (x := (0 : ℝ))).tendsto.comp hnum_arg
  have hden : Filter.Tendsto (fun L : ℕ => sinhc ((1 - (2 : ℝ) / (L : ℝ)) * u))
      Filter.atTop (nhds (sinhc u)) :=
    (continuous_sinhc.continuousAt (x := u)).tendsto.comp hden_arg
  have hlim : Filter.Tendsto (fun L : ℕ => rhoDepth (L : ℝ) u)
      Filter.atTop (nhds ((Real.cosh u)⁻¹ * (1 / sinhc u))) :=
    (hnum.div hden (ne_of_gt (sinhc_pos u))).const_mul (Real.cosh u)⁻¹
  have heq : (Real.cosh u)⁻¹ * (1 / sinhc u) = rhoInf u := by
    unfold rhoInf
    rw [one_div, mul_inv_rev, mul_comm]
  rwa [heq] at hlim

/-! ### 2. All-Depth `L = m + 1 ≥ 2` `deepBalancedG` vs. Spectral Tsallis Daleckii-Krein Ratio -/

/-- Unified derivative of the diagonal/spectral balanced mirror potential at depth `L = m + 1`
(`m = 1` gives `klScalar'`; `m ≥ 2` gives `tsallisScalar' (m + 1)`). -/
noncomputable def tsallisPsi' (m : ℕ) (x : ℝ) : ℝ :=
  if m = 1 then klScalar' x else tsallisScalar' (m + 1) x

/-- Unified second derivative of the balanced mirror potential at depth `L = m + 1`. -/
noncomputable def tsallisPsi'' (m : ℕ) (x : ℝ) : ℝ :=
  if m = 1 then klScalar'' x else tsallisScalar'' (m + 1) x

/-- Exact Daleckii-Krein rotational stiffness `(Ψ_L'(a) - Ψ_L'(b)) / (a - b)` at depth `L = m + 1`. -/
noncomputable def tsallisDK (m : ℕ) (a b : ℝ) : ℝ :=
  (tsallisPsi' m a - tsallisPsi' m b) / (a - b)

private lemma e18_diag_pow (a b : ℝ) (n : ℕ) :
    (Matrix.of ![![a, (0 : ℝ)], ![0, b]]) ^ n = Matrix.of ![![a ^ n, 0], ![0, b ^ n]] := by
  induction n with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- Explicit diagonal form of `E14.deepBalancedG m` at `diag(g^{m+1}, h^{m+1})` (`g, h > 0`). -/
lemma deepBalancedG_diag_eq (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    ∀ r s : Fin 3,
      deepBalancedG m y r s = match r, s with
        | 0, 0 => (((m + 1 : ℕ) : ℝ) * g ^ (2 * m))⁻¹
        | 1, 1 => (((m + 1 : ℕ) : ℝ) * h ^ (2 * m))⁻¹
        | 2, 2 => (deepK22 m g h)⁻¹
        | _, _ => 0 := by
  intro y r s
  have hKy : ∀ i j : Fin 3,
      deepBalancedK m y i j = match i, j with
        | 0, 0 => ((m + 1 : ℕ) : ℝ) * g ^ (2 * m)
        | 1, 1 => ((m + 1 : ℕ) : ℝ) * h ^ (2 * m)
        | 2, 2 => deepK22 m g h
        | _, _ => 0 := by
    intro i j
    set S0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, h]]
    have hS0_sym : S0ᵀ = S0 := by ext a b; fin_cases a <;> fin_cases b <;> rfl
    have hS0_pow : S0 ^ (m + 1) = sym2Mat y := by
      rw [e18_diag_pow]; ext a b; fin_cases a <;> fin_cases b <;> simp [sym2Mat, y]
    have hev := deepBalancedK_eq_deepSymNTK m S0 y hS0_sym hS0_pow (stdE i) (stdE j)
    have hdot : dotProduct (stdE i) ((deepBalancedK m y).mulVec (stdE j)) =
        deepBalancedK m y i j := by simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot, deepSymNTK_diag_eq m g h (stdE i) (stdE j)] at hev
    fin_cases i <;> fin_cases j <;> simpa [stdE] using hev
  have hd0 : ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) ≠ 0 := ne_of_gt (mul_pos (by positivity) (pow_pos hg _))
  have hd1 : ((m + 1 : ℕ) : ℝ) * h ^ (2 * m) ≠ 0 := ne_of_gt (mul_pos (by positivity) (pow_pos hh _))
  have hd2 : deepK22 m g h ≠ 0 := ne_of_gt (deepK22_pos m hg hh)
  unfold deepBalancedG inv3
  simp only [Matrix.smul_apply, smul_eq_mul, det3, adj3, hKy]
  fin_cases r <;> fin_cases s <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_mul, sub_zero, add_zero, neg_zero]
  · rw [show ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * deepK22 m g h) =
        (((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * deepK22 m g h) * (((m + 1 : ℕ) : ℝ) * g ^ (2 * m)) by ring,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd1 hd2), mul_one]
  · rw [show ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * deepK22 m g h) =
        (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * deepK22 m g h) * (((m + 1 : ℕ) : ℝ) * h ^ (2 * m)) by ring,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd0 hd2), mul_one]
  · rw [show ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * deepK22 m g h) =
        (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (((m + 1 : ℕ) : ℝ) * h ^ (2 * m))) * deepK22 m g h by ring,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hd0 hd1), mul_one]

/-- **Exact All-Depth Diagonal Agreement**: for every `L = m + 1 ≥ 2` and all `g, h > 0`, the
diagonal entries `(0, 0)` and `(1, 1)` of `deepBalancedG m diag(g^L, h^L)` agree identically with
the Hessian of the spectral KL (`L = 2`) / Tsallis (`L ≥ 3`) potential! -/
theorem deepBalancedG_diag_matches_tsallis_hessian (m : ℕ) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    deepBalancedG m y 0 0 = tsallisPsi'' m (g ^ (m + 1)) ∧
    deepBalancedG m y 1 1 = tsallisPsi'' m (h ^ (m + 1)) := by
  intro y
  have h1d : ∀ x : ℝ, 0 < x → (((m + 1 : ℕ) : ℝ) * x ^ (2 * m))⁻¹ = tsallisPsi'' m (x ^ (m + 1)) := by
    intro x hx
    unfold tsallisPsi''
    by_cases hm1 : m = 1
    · subst hm1; simp [klScalar'']
    · simp only [if_neg hm1, tsallisScalar'']
      have hL_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_natCast x (m + 1), ← Real.rpow_mul (le_of_lt hx)]
      have hexp : ((m + 1 : ℕ) : ℝ) * (2 - 2 / ((m + 1 : ℕ) : ℝ)) = ((2 * m : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hL_pos]; ring
      rw [hexp, Real.rpow_natCast]
  exact ⟨by rw [deepBalancedG_diag_eq m hg hh 0 0]; exact h1d g hg,
    by rw [deepBalancedG_diag_eq m hg hh 1 1]; exact h1d h hh⟩

private lemma e18_tsallisPsi'_pow {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : 0 < x) :
    tsallisPsi' m (x ^ (m + 1)) = -((m - 1 : ℝ))⁻¹ * (x ^ (m - 1))⁻¹ := by
  have hm1 : m ≠ 1 := by omega
  unfold tsallisPsi'
  simp only [if_neg hm1, tsallisScalar']
  have hL_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hLm2 : ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 := by push_cast; ring
  rw [hLm2, ← Real.rpow_natCast x (m + 1), ← Real.rpow_mul (le_of_lt hx)]
  have hexp : ((m + 1 : ℕ) : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) - 1) = -((m - 1 : ℕ) : ℝ) := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have h1 : 1 ≤ m := by omega
      rw [Nat.cast_sub h1]; simp
    rw [hcast]; push_cast; field_simp [ne_of_gt hL_pos]; ring
  rw [hexp, Real.rpow_neg (le_of_lt hx), Real.rpow_natCast]

private lemma e18_two_sinh_mul_exp_pow (t : ℝ) (k : ℕ) :
    2 * Real.sinh ((k : ℝ) * t) * (Real.exp t) ^ k = ((Real.exp t) ^ 2) ^ k - 1 := by
  rw [Real.sinh_eq, ← Real.exp_nat_mul t k]
  have hpos : Real.exp ((k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : ((Real.exp t) ^ 2) ^ k = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) := by
    rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hsq]
  calc 2 * ((Real.exp ((k : ℝ) * t) - Real.exp (-((k : ℝ) * t))) / 2) * Real.exp ((k : ℝ) * t)
      = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) -
          Real.exp ((k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) := by ring
    _ = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) - 1 := by rw [hpos]

private lemma e18_two_cosh_mul_exp_pow (t : ℝ) (k : ℕ) :
    2 * Real.cosh ((k : ℝ) * t) * (Real.exp t) ^ k = ((Real.exp t) ^ 2) ^ k + 1 := by
  rw [Real.cosh_eq, ← Real.exp_nat_mul t k]
  have hpos : Real.exp ((k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : ((Real.exp t) ^ 2) ^ k = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) := by
    rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hsq]
  calc 2 * ((Real.exp ((k : ℝ) * t) + Real.exp (-((k : ℝ) * t))) / 2) * Real.exp ((k : ℝ) * t)
      = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) +
          Real.exp ((k : ℝ) * t) * Real.exp (-((k : ℝ) * t)) := by ring
    _ = Real.exp ((k : ℝ) * t) * Real.exp ((k : ℝ) * t) + 1 := by rw [hpos]

/-- **Universal All-Depth `L ≥ 2` Matrix-vs-Spectral Daleckii-Krein Ratio Identity**:
For every depth `L = m + 1 ≥ 2` and all `g, h > 0` with `g ≠ h`, putting `a = g^L`, `b = h^L`,
and `u = log(a / b) / 2 ≠ 0`:
`(deepBalancedG m diag(a, b))₂₂ = ρ_L(u) · tsallisDK m a b`! -/
theorem deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let L := m + 1
    let a := g ^ L
    let b := h ^ L
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    let u : ℝ := Real.log (a / b) / 2
    u ≠ 0 ∧ deepBalancedG m y 2 2 = rhoDepth (L : ℝ) u * tsallisDK m a b := by
  intro L a b y u
  have ha_pos : 0 < a := pow_pos hg L
  have hb_pos : 0 < b := pow_pos hh L
  have hab_ne : a ≠ b := by
    intro heq
    have hpow : g ^ L = h ^ L := heq
    have hinj := pow_left_inj₀ (le_of_lt hg) (le_of_lt hh) (by omega : L ≠ 0)
    exact hne (hinj.mp hpow)
  have hr_pos : 0 < g / h := div_pos hg hh
  have hr_ne1 : g / h ≠ 1 := fun h1 => hne (by
    have := congrArg (fun x => x * h) h1; field_simp [ne_of_gt hh] at this; linarith)
  have hlog_r_ne : Real.log (g / h) ≠ 0 := by
    intro h0
    have h1 := congrArg Real.exp h0
    rw [Real.exp_log hr_pos, Real.exp_zero] at h1
    exact hr_ne1 h1
  have hu_eq : u = (L : ℝ) * (Real.log (g / h) / 2) := by
    dsimp only [u, a, b]
    rw [← div_pow, Real.log_pow]; ring
  have hu_ne : u ≠ 0 := by
    rw [hu_eq]
    exact mul_ne_zero (by positivity) (div_ne_zero hlog_r_ne (by norm_num))
  refine ⟨hu_ne, ?_⟩
  rw [deepBalancedG_diag_eq m hg hh 2 2]
  by_cases hm1 : m = 1
  · subst hm1
    have hL2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [hL2, rhoDepth_two hu_ne]
    unfold tsallisDK tsallisPsi' klScalar'
    simp only [if_true]
    have hK : deepK22 1 g h = a + b := by
      unfold deepK22; simp [Fin.sum_univ_two, a, b, L]; ring
    have hlog_ab : Real.log a - Real.log b = 2 * u := by
      dsimp only [u]; rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb_pos)]; ring
    have hexp_2u : Real.exp (2 * u) = a / b := by
      rw [show 2 * u = Real.log (a / b) by dsimp only [u]; ring,
        Real.exp_log (div_pos ha_pos hb_pos)]
    have htanh : Real.tanh u = (a - b) / (a + b) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have he_pos : 0 < Real.exp u := Real.exp_pos u
      have hsq : Real.exp u * Real.exp u = a / b := by
        rw [← Real.exp_add, ← two_mul, hexp_2u]
      have hinv : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hnum : (Real.exp u - Real.exp (-u)) * Real.exp u = (a - b) / b := by
        calc (Real.exp u - Real.exp (-u)) * Real.exp u
            = Real.exp u * Real.exp u - Real.exp u * Real.exp (-u) := by ring
          _ = a / b - 1 := by rw [hsq, hinv]
          _ = (a - b) / b := by field_simp [ne_of_gt hb_pos]
      have hden : (Real.exp u + Real.exp (-u)) * Real.exp u = (a + b) / b := by
        calc (Real.exp u + Real.exp (-u)) * Real.exp u
            = Real.exp u * Real.exp u + Real.exp u * Real.exp (-u) := by ring
          _ = a / b + 1 := by rw [hsq, hinv]
          _ = (a + b) / b := by field_simp [ne_of_gt hb_pos]
      have hsum_pos : 0 < Real.exp u + Real.exp (-u) := by positivity
      calc (Real.exp u - Real.exp (-u)) / 2 / ((Real.exp u + Real.exp (-u)) / 2)
          = ((Real.exp u - Real.exp (-u)) * Real.exp u) /
              ((Real.exp u + Real.exp (-u)) * Real.exp u) := by
              field_simp [ne_of_gt he_pos, ne_of_gt hsum_pos]
        _ = ((a - b) / b) / ((a + b) / b) := by rw [hnum, hden]
        _ = (a - b) / (a + b) := by field_simp [ne_of_gt hb_pos]
    rw [hK, htanh, show (1 / 2 : ℝ) * Real.log a - (1 / 2 : ℝ) * Real.log b = u by linarith]
    field_simp [hu_ne, sub_ne_zero.mpr hab_ne, ne_of_gt (add_pos ha_pos hb_pos)]
  · have hm2 : 2 ≤ m := by omega
    set t := Real.log (g / h) / 2
    set r := g / h
    have ht_ne : t ≠ 0 := div_ne_zero hlog_r_ne (by norm_num)
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hLm2_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have h2L : (2 : ℝ) / (L : ℝ) * u = ((2 : ℕ) : ℝ) * t := by
      rw [hu_eq]; push_cast; field_simp [ne_of_gt hL_pos]
    have h1m2L : (1 - (2 : ℝ) / (L : ℝ)) * u = ((m - 1 : ℕ) : ℝ) * t := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      rw [hu_eq, hcast]; dsimp only [L]; push_cast; field_simp [ne_of_gt hL_pos]; ring
    have hu_cast : u = (L : ℝ) * t := hu_eq
    have hexp2 : (Real.exp t) ^ 2 = r := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * t = Real.log r by dsimp only [t, r]; push_cast; ring,
        Real.exp_log hr_pos]
    have hrho_alg : rhoDepth (L : ℝ) u =
        ((m : ℝ) - 1) * (r ^ 2 - 1) * r ^ (m - 1) / ((r ^ L + 1) * (r ^ (m - 1) - 1)) := by
      unfold rhoDepth
      rw [h2L, h1m2L, hu_cast, sinhc_of_ne (mul_ne_zero (by norm_num) ht_ne),
        sinhc_of_ne (mul_ne_zero (by
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
          rw [hcast]; exact ne_of_gt hLm2_pos) ht_ne)]
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      have hsh2 : 2 * Real.sinh (((2 : ℕ) : ℝ) * t) * (Real.exp t) ^ 2 = r ^ 2 - 1 := by
        have h := e18_two_sinh_mul_exp_pow t 2
        calc 2 * Real.sinh (((2 : ℕ) : ℝ) * t) * (Real.exp t) ^ 2
            = ((Real.exp t) ^ 2) ^ 2 - 1 := h
          _ = r ^ 2 - 1 := by rw [hexp2]
      have hshL : 2 * Real.cosh ((L : ℝ) * t) * (Real.exp t) ^ L = r ^ L + 1 := by
        have h := e18_two_cosh_mul_exp_pow t L
        calc 2 * Real.cosh ((L : ℝ) * t) * (Real.exp t) ^ L
            = ((Real.exp t) ^ 2) ^ L + 1 := h
          _ = r ^ L + 1 := by rw [hexp2]
      have hshm : 2 * Real.sinh (((m - 1 : ℕ) : ℝ) * t) * (Real.exp t) ^ (m - 1) = r ^ (m - 1) - 1 := by
        have h := e18_two_sinh_mul_exp_pow t (m - 1)
        calc 2 * Real.sinh (((m - 1 : ℕ) : ℝ) * t) * (Real.exp t) ^ (m - 1)
            = ((Real.exp t) ^ 2) ^ (m - 1) - 1 := h
          _ = r ^ (m - 1) - 1 := by rw [hexp2]
      have hpow_split : (Real.exp t) ^ L * (Real.exp t) ^ (m - 1) =
          (Real.exp t) ^ 2 * r ^ (m - 1) := by
        rw [← pow_add, ← hexp2, ← pow_mul, ← pow_add]
        congr 1; omega
      have hsh_m_ne : Real.sinh (((m - 1 : ℕ) : ℝ) * t) ≠ 0 :=
        e18_sinh_ne_zero (mul_ne_zero (by rw [hcast]; exact ne_of_gt hLm2_pos) ht_ne)
      have he_pos : 0 < Real.exp t := Real.exp_pos t
      have hch_ne : Real.cosh ((L : ℝ) * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hlhs : (Real.cosh ((L : ℝ) * t))⁻¹ *
            (Real.sinh (((2 : ℕ) : ℝ) * t) / (((2 : ℕ) : ℝ) * t) /
              (Real.sinh (((m - 1 : ℕ) : ℝ) * t) / (((m - 1 : ℕ) : ℝ) * t))) =
          ((m : ℝ) - 1) * (2 * Real.sinh (((2 : ℕ) : ℝ) * t) * (Real.exp t) ^ 2 * r ^ (m - 1)) /
            ((2 * Real.cosh ((L : ℝ) * t) * (Real.exp t) ^ L) *
              (2 * Real.sinh (((m - 1 : ℕ) : ℝ) * t) * (Real.exp t) ^ (m - 1))) := by
        rw [hcast]
        have hstep1 : 2 * Real.sinh (((2 : ℕ) : ℝ) * t) * (Real.exp t) ^ 2 * r ^ (m - 1) =
            2 * Real.sinh (((2 : ℕ) : ℝ) * t) * ((Real.exp t) ^ L * (Real.exp t) ^ (m - 1)) := by
          rw [hpow_split]; ring
        rw [hstep1, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
        field_simp [ht_ne, hsh_m_ne, hch_ne, ne_of_gt he_pos]
      rw [hlhs, hsh2, hshL, hshm]; ring
    have hdk_eq : tsallisDK m a b =
        (g ^ (m - 1) - h ^ (m - 1)) / (((m : ℝ) - 1) * (g ^ (m - 1) * h ^ (m - 1)) * (a - b)) := by
      unfold tsallisDK
      rw [e18_tsallisPsi'_pow hm2 hg, e18_tsallisPsi'_pow hm2 hh]
      field_simp [ne_of_gt hLm2_pos, ne_of_gt (pow_pos hg (m - 1)),
        ne_of_gt (pow_pos hh (m - 1)), sub_ne_zero.mpr hab_ne]
      ring
    have hsq_ne : g ^ 2 - h ^ 2 ≠ 0 := sub_ne_zero.mpr fun heq =>
      hne ((pow_left_inj₀ (le_of_lt hg) (le_of_lt hh) (by decide : 2 ≠ 0)).mp heq)
    have hgeom : deepK22 m g h = (a ^ 2 - b ^ 2) / (g ^ 2 - h ^ 2) := by
      have hmul := deep_k22_geom_mul m g h
      have ha2 : a ^ 2 = g ^ (2 * L) := by dsimp only [a]; rw [← pow_mul, mul_comm]
      have hb2 : b ^ 2 = h ^ (2 * L) := by dsimp only [b]; rw [← pow_mul, mul_comm]
      rw [eq_div_iff hsq_ne, ha2, hb2]; linarith
    have hgm_ne : g ^ (m - 1) - h ^ (m - 1) ≠ 0 := sub_ne_zero.mpr fun heq =>
      hne ((pow_left_inj₀ (le_of_lt hg) (le_of_lt hh) (by omega : m - 1 ≠ 0)).mp heq)
    have hrho_gh : rhoDepth (L : ℝ) u =
        ((m : ℝ) - 1) * (g ^ 2 - h ^ 2) * (g ^ (m - 1) * h ^ (m - 1)) /
          ((a + b) * (g ^ (m - 1) - h ^ (m - 1))) := by
      rw [hrho_alg]
      have hr2 : r ^ 2 - 1 = (g ^ 2 - h ^ 2) / h ^ 2 := by
        dsimp only [r]; rw [div_pow]; field_simp [ne_of_gt hh]
      have hrL : r ^ L + 1 = (a + b) / b := by
        dsimp only [r, a, b]; rw [div_pow]; field_simp [ne_of_gt hb_pos]
      have hrm : r ^ (m - 1) - 1 = (g ^ (m - 1) - h ^ (m - 1)) / h ^ (m - 1) := by
        dsimp only [r]; rw [div_pow]; field_simp [ne_of_gt (pow_pos hh (m - 1))]
      have hrm_val : r ^ (m - 1) = g ^ (m - 1) / h ^ (m - 1) := by dsimp only [r]; rw [div_pow]
      have hpow_b : b = h ^ 2 * h ^ (m - 1) := by
        dsimp only [b, L]; rw [← pow_add]; congr 1; omega
      rw [hr2, hrL, hrm, hrm_val, hpow_b]
      field_simp [ne_of_gt hh, ne_of_gt (pow_pos hh (m - 1)), ne_of_gt (add_pos ha_pos hb_pos),
        hgm_ne]
    rw [hgeom, hrho_gh, hdk_eq]
    have ha2b2 : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
    rw [ha2b2]
    field_simp [ne_of_gt hLm2_pos, ne_of_gt (pow_pos hg (m - 1)), ne_of_gt (pow_pos hh (m - 1)),
      ne_of_gt (add_pos ha_pos hb_pos), sub_ne_zero.mpr hab_ne, hgm_ne, hsq_ne]

/-- **Universal Fixed-Eigenvalue Strict Depth Hierarchy**:
For ANY distinct positive eigenvalues `a, b > 0` (`a ≠ b`) and ANY depths `2 ≤ L₁ < L₂`
(`Lᵢ = mᵢ + 1`), the matrix-to-spectral rotational softening ratio strictly decreases with depth
and stays strictly trapped above `ρ_∞(u) > 0` (while `L = 1` sits at exactly `1`). -/
theorem deepBalancedG_rot_strict_depth_hierarchy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) :
    let u : ℝ := Real.log (a / b) / 2
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    0 < rhoInf u ∧
    rhoInf u < deepBalancedG m₂ y 2 2 / tsallisDK m₂ a b ∧
    deepBalancedG m₂ y 2 2 / tsallisDK m₂ a b < deepBalancedG m₁ y 2 2 / tsallisDK m₁ a b ∧
    deepBalancedG m₁ y 2 2 / tsallisDK m₁ a b < 1 := by
  intro u y
  have hrat : ∀ m : ℕ, 1 ≤ m →
      u ≠ 0 ∧ deepBalancedG m y 2 2 / tsallisDK m a b = rhoDepth ((m + 1 : ℕ) : ℝ) u := by
    intro m hm
    set L := m + 1
    set g := a ^ ((1 : ℝ) / (L : ℝ))
    set h := b ^ ((1 : ℝ) / (L : ℝ))
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    have hg_pos : 0 < g := Real.rpow_pos_of_pos ha _
    have hh_pos : 0 < h := Real.rpow_pos_of_pos hb _
    have hgL : g ^ L = a := by
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha),
        one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
    have hhL : h ^ L = b := by
      dsimp only [h]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb),
        one_div_mul_cancel (ne_of_gt hL_pos), Real.rpow_one]
    have hgh_ne : g ≠ h := fun heq => hab (by rw [← hgL, ← hhL, heq])
    rcases deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK hm hg_pos hh_pos hgh_ne with ⟨hu_ne, heq⟩
    rw [hgL, hhL] at hu_ne heq
    have hdk_pos : 0 < tsallisDK m a b := by
      unfold tsallisDK
      have hmono : ∀ x y' : ℝ, 0 < x → x < y' → tsallisPsi' m x < tsallisPsi' m y' := by
        intro x y' hx hxy
        unfold tsallisPsi'
        by_cases hm1 : m = 1
        · simp only [if_pos hm1, klScalar']
          linarith [Real.log_lt_log hx hxy]
        · have hL3 : 3 ≤ m + 1 := by omega
          simp only [if_neg hm1]
          have hst : StrictMonoOn (tsallisScalar' (m + 1)) (Set.Ioi 0) :=
            strictMonoOn_of_deriv_pos (convex_Ioi 0)
              (fun t ht => (hasDerivAt_tsallisScalar' hL3 ht).continuousAt.continuousWithinAt)
              (fun t ht => by
                have htp : 0 < t := by simpa [interior_Ioi] using ht
                rw [(hasDerivAt_tsallisScalar' hL3 htp).deriv]
                unfold tsallisScalar''; positivity)
          exact hst hx (lt_trans hx hxy) hxy
      rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (hmono a b ha hlt_ab)) (sub_neg.mpr hlt_ab)
      · exact div_pos (sub_pos.mpr (hmono b a hb hgt_ab)) (sub_pos.mpr hgt_ab)
    refine ⟨hu_ne, ?_⟩
    rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hdk_pos)]
  rcases hrat m₁ hm₁ with ⟨hu_ne, hr₁⟩
  rcases hrat m₂ (by omega) with ⟨_, hr₂⟩
  have hL₁_ge2 : (2 : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m₁ + 1)
  have hL₂_gt2 : (2 : ℝ) < ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < m₂ + 1)
  have hL_lt : ((m₁ + 1 : ℕ) : ℝ) < ((m₂ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m₁ + 1 < m₂ + 1)
  rw [hr₁, hr₂]
  have hbd2 := rhoDepth_bounds_and_hierarchy hu_ne hL₂_gt2
  have hle2 : rhoDepth ((m₁ + 1 : ℕ) : ℝ) u < 1 := by
    by_cases hm1 : m₁ = 1
    · subst hm1
      rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num]
      exact hbd2.2.2.2
    · have hL₁_gt2 : (2 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < m₁ + 1)
      have hb1 := rhoDepth_bounds_and_hierarchy hu_ne hL₁_gt2
      exact lt_trans hb1.2.2.1 hb1.2.2.2
  exact ⟨hbd2.1, hbd2.2.1, rhoDepth_strictAntiOn_depth hu_ne hL₁_ge2 hL_lt, hle2⟩

/-! ### 3. Closing E17's Complete Rich-Limit Classification (All `a ≠ b` in `ℝ`) -/

/-- **Same-Sign Rich Limit (`c → 0⁺`, `a * b > 0`)**:
For every `a ≠ b` with `a * b > 0`, putting `u = log(|a| / |b|) / 2`, the `L = 2` arcsinh
matrix-vs-spectral ratio converges to `ρ_2(u) = tanh u / u ∈ (0, 1)` — matching the
Bures-Wasserstein vs. Von Neumann KL ratio! -/
theorem arcsinhG_rot_ratio_rich_same_sign {a b : ℝ} (hab : a ≠ b) (hpos : 0 < a * b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    let u : ℝ := Real.log (|a| / |b|) / 2
    u ≠ 0 ∧ 0 < rhoDepth 2 u ∧ rhoDepth 2 u < 1 ∧
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 u)) := by
  intro δ u
  have habs_pos_a : 0 < |a| := abs_pos.mpr fun h => by rw [h, zero_mul] at hpos; linarith
  have habs_pos_b : 0 < |b| := abs_pos.mpr fun h => by rw [h, mul_zero] at hpos; linarith
  have habs_ne : |a| ≠ |b| := by
    intro heq
    rcases abs_eq_abs.mp heq with h1 | h2
    · exact hab h1
    · rw [h2] at hpos; nlinarith [sq_nonneg b]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hlog0 : Real.log (|a| / |b|) = 0 := by dsimp only [u] at h0; linarith
    have h1 := congrArg Real.exp hlog0
    rw [Real.exp_log (div_pos habs_pos_a habs_pos_b), Real.exp_zero] at h1
    have := congrArg (fun t => t * |b|) h1
    field_simp [ne_of_gt habs_pos_b] at this
    exact habs_ne (by linarith)
  have hrho_lt1 : rhoDepth 2 u < 1 := by
    rw [← rhoDepth_abs 2 u, rhoDepth_two (ne_of_gt (abs_pos.mpr hu_ne)),
      Real.tanh_eq_sinh_div_cosh, div_div,
      div_lt_one (mul_pos (Real.cosh_pos _) (abs_pos.mpr hu_ne)), mul_comm]
    exact e18_sinh_lt_mul_cosh (abs_pos.mpr hu_ne)
  have hδ_pos_tendsto : ∀ {x y : ℝ}, 0 < x → 0 < y →
      Filter.Tendsto (fun c : ℝ => (arsinhFun (2 * x / c) - arsinhFun (2 * y / c)) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (x / y) / 2)) := by
    intro x y hx hy
    have hev : (fun c : ℝ => (arsinhFun (2 * x / c) - arsinhFun (2 * y / c)) / 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun c => Real.log ((2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) /
          (2 * y + Real.sqrt (4 * y ^ 2 + c ^ 2))) / 2 := by
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hcp : 0 < c := hc
      have hc0 : c ≠ 0 := ne_of_gt hcp
      have hrewrite : ∀ z : ℝ, 0 < z →
          arsinhFun (2 * z / c) =
            Real.log (2 * z + Real.sqrt (4 * z ^ 2 + c ^ 2)) - Real.log c := fun z hz => by
        unfold arsinhFun
        have hsq : Real.sqrt ((2 * z / c) ^ 2 + 1) = Real.sqrt (4 * z ^ 2 + c ^ 2) / c := by
          have heq : (2 * z / c) ^ 2 + 1 = (4 * z ^ 2 + c ^ 2) / c ^ 2 := by
            field_simp [hc0]; ring
          rw [heq, Real.sqrt_div (by nlinarith [sq_nonneg z, sq_pos_of_pos hcp]),
            Real.sqrt_sq (le_of_lt hcp)]
        have harg_pos : 0 < 2 * z + Real.sqrt (4 * z ^ 2 + c ^ 2) := by positivity
        rw [hsq, show 2 * z / c + Real.sqrt (4 * z ^ 2 + c ^ 2) / c =
            (2 * z + Real.sqrt (4 * z ^ 2 + c ^ 2)) / c by ring,
          Real.log_div (ne_of_gt harg_pos) hc0]
      rw [hrewrite x hx, hrewrite y hy, sub_sub_sub_cancel_right,
        ← Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
    have hcont_num : ContinuousAt (fun c : ℝ => 2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) 0 :=
      continuous_const.continuousAt.add
        (Real.continuous_sqrt.continuousAt.comp (continuous_const.add (continuous_id.pow 2)).continuousAt)
    have hcont_den : ContinuousAt (fun c : ℝ => 2 * y + Real.sqrt (4 * y ^ 2 + c ^ 2)) 0 :=
      continuous_const.continuousAt.add
        (Real.continuous_sqrt.continuousAt.comp (continuous_const.add (continuous_id.pow 2)).continuousAt)
    have hval_x : 2 * x + Real.sqrt (4 * x ^ 2 + (0 : ℝ) ^ 2) = 4 * x := by
      have hsq : 4 * x ^ 2 + (0 : ℝ) ^ 2 = (2 * x) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]; ring
    have hval_y : 2 * y + Real.sqrt (4 * y ^ 2 + (0 : ℝ) ^ 2) = 4 * y := by
      have hsq : 4 * y ^ 2 + (0 : ℝ) ^ 2 = (2 * y) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]; ring
    have hrat_lim : Filter.Tendsto
        (fun c : ℝ => (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) /
          (2 * y + Real.sqrt (4 * y ^ 2 + c ^ 2)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (x / y)) := by
      have h := (hcont_num.div hcont_den (by rw [hval_y]; positivity)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have heq_xy : ((fun c : ℝ => 2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) /
          fun c : ℝ => 2 * y + Real.sqrt (4 * y ^ 2 + c ^ 2)) 0 = x / y := by
        dsimp only [Pi.div_apply]; rw [hval_x, hval_y]; field_simp [ne_of_gt hy]
      rwa [heq_xy] at h
    have hlog_lim : Filter.Tendsto
        (fun c : ℝ => Real.log ((2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) /
          (2 * y + Real.sqrt (4 * y ^ 2 + c ^ 2))) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (x / y) / 2)) :=
      ((Real.continuousAt_log (ne_of_gt (div_pos hx hy))).tendsto.comp hrat_lim).div_const 2
    exact hlog_lim.congr' hev.symm
  have hratio_cont : ContinuousAt (fun t : ℝ => Real.tanh t / t) u := by
    have hth : ContinuousAt Real.tanh u := by
      have h := Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt
        (ne_of_gt (Real.cosh_pos u))
      exact h.congr (Filter.Eventually.of_forall fun t => (Real.tanh_eq_sinh_div_cosh t).symm)
    exact hth.div continuous_id.continuousAt hu_ne
  have htend : Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 u)) := by
    rw [rhoDepth_two hu_ne]
    rcases lt_or_gt_of_ne (show a ≠ 0 from fun h => by rw [h, zero_mul] at hpos; linarith) with ha_neg | ha_pos
    · have hb_neg : b < 0 := by nlinarith
      have hδ_lim := hδ_pos_tendsto (x := -a) (y := -b) (neg_pos.mpr ha_neg) (neg_pos.mpr hb_neg)
      have hneg_eq : (fun c : ℝ => Real.tanh (δ c) / δ c) =
          fun c => Real.tanh ((arsinhFun (2 * (-a) / c) - arsinhFun (2 * (-b) / c)) / 2) /
            ((arsinhFun (2 * (-a) / c) - arsinhFun (2 * (-b) / c)) / 2) := by
        ext c
        have hfl : (arsinhFun (2 * (-a) / c) - arsinhFun (2 * (-b) / c)) / 2 = -δ c := by
          dsimp only [δ]
          rw [show 2 * (-a) / c = -(2 * a / c) by ring, show 2 * (-b) / c = -(2 * b / c) by ring,
            arsinhFun_neg, arsinhFun_neg]
          ring
        rw [hfl, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          Real.sinh_neg, Real.cosh_neg]
        simp only [neg_div, div_neg, neg_neg]
      have hu_eq : Real.log ((-a) / (-b)) / 2 = u := by
        dsimp only [u]; rw [abs_of_neg ha_neg, abs_of_neg hb_neg]
      rw [hneg_eq, ← hu_eq]
      have hrc : ContinuousAt (fun t : ℝ => Real.tanh t / t) (Real.log ((-a) / (-b)) / 2) := by
        rwa [hu_eq]
      exact hrc.tendsto.comp hδ_lim
    · have hb_pos : 0 < b := by nlinarith
      have hδ_lim := hδ_pos_tendsto ha_pos hb_pos
      have hu_eq : Real.log (a / b) / 2 = u := by
        dsimp only [u]; rw [abs_of_pos ha_pos, abs_of_pos hb_pos]
      rw [hu_eq] at hδ_lim
      exact hratio_cont.tendsto.comp hδ_lim
  exact ⟨hu_ne, rhoDepth_pos 2 u, hrho_lt1, htend⟩

/-- **Complete Classification of the `L = 2` Arcsinh Rotational Ratio** (for ALL `a ≠ b` in `ℝ`):
1. Lazy limit (`c → ∞`): always `1`;
2. Rich limit (`c → 0⁺`), opposite-sign or singular (`a * b ≤ 0`): `0`;
3. Rich limit (`c → 0⁺`), same-sign (`a * b > 0`): `ρ_2(log(|a|/|b|)/2) ∈ (0, 1)` (BW vs. KL). -/
theorem arcsinhG_rot_ratio_complete_classification {a b : ℝ} (hab : a ≠ b) :
    let δ : ℝ → ℝ := fun c => (arsinhFun (2 * a / c) - arsinhFun (2 * b / c)) / 2
    Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c) Filter.atTop (nhds 1) ∧
    (a * b ≤ 0 → Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    (0 < a * b → Filter.Tendsto (fun c : ℝ => Real.tanh (δ c) / δ c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (rhoDepth 2 (Real.log (|a| / |b|) / 2)))) :=
  ⟨arcsinhG_rot_ratio_lazy_tendsto_one hab,
    fun h => arcsinhG_rot_ratio_rich_tendsto_zero hab h,
    fun h => (arcsinhG_rot_ratio_rich_same_sign hab h).2.2.2⟩

/-! ### 4. Exact Rational & Conjugate-Depth Witnesses (`L = 1, 2, 3, 4, 6, ∞`) -/

/-- **Fixed-Root (`g = 2, h = 1`) Depth Table**:
- `L = 1` at `diag(2, 1)`: `g₂₂ = 1` (exact Euclidean!);
- `L = 2` at `diag(4, 1)`: `g₂₂ = 1/5`, `DK = (log 2)/3`, ratio `= 3 / (5 log 2)`;
- `L = 3` at `diag(8, 1)`: `g₂₂ = 1/21`, `DK = 1/14`, ratio `= 2/3`;
- `L = 4` at `diag(16, 1)`: `g₂₂ = 1/85`, `DK = 1/40`, ratio `= 8/17`;
- `L = 6` at `diag(64, 1)`: `g₂₂ = 1/1365`, `DK = 5/1344`, ratio `= 64/325`. -/
theorem daleckii_krein_fixed_root_table :
    deepBalancedG 0 (WithLp.toLp 2 ![2, 1, 0]) 2 2 = 1 ∧
    deepBalancedG 1 (WithLp.toLp 2 ![4, 1, 0]) 2 2 = 1 / 5 ∧
    tsallisDK 1 4 1 = Real.log 2 / 3 ∧
    deepBalancedG 1 (WithLp.toLp 2 ![4, 1, 0]) 2 2 / tsallisDK 1 4 1 = 3 / (5 * Real.log 2) ∧
    deepBalancedG 2 (WithLp.toLp 2 ![8, 1, 0]) 2 2 = 1 / 21 ∧
    tsallisDK 2 8 1 = 1 / 14 ∧
    deepBalancedG 2 (WithLp.toLp 2 ![8, 1, 0]) 2 2 / tsallisDK 2 8 1 = 2 / 3 ∧
    deepBalancedG 3 (WithLp.toLp 2 ![16, 1, 0]) 2 2 = 1 / 85 ∧
    tsallisDK 3 16 1 = 1 / 40 ∧
    deepBalancedG 3 (WithLp.toLp 2 ![16, 1, 0]) 2 2 / tsallisDK 3 16 1 = 8 / 17 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 = 1 / 1365 ∧
    tsallisDK 5 64 1 = 5 / 1344 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 5 64 1 = 64 / 325 := by
  have hg : (0 : ℝ) < 2 := by norm_num
  have hh : (0 : ℝ) < 1 := by norm_num
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hg0 : deepBalancedG 0 (WithLp.toLp 2 ![2, 1, 0]) 2 2 = 1 := by
    have h := deepBalancedG_diag_eq 0 hg hh 2 2
    norm_num [deepK22] at h; exact h
  have hg1 : deepBalancedG 1 (WithLp.toLp 2 ![4, 1, 0]) 2 2 = 1 / 5 := by
    have h := deepBalancedG_diag_eq 1 hg hh 2 2
    simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at h
    norm_num at h; exact h
  have hg2 : deepBalancedG 2 (WithLp.toLp 2 ![8, 1, 0]) 2 2 = 1 / 21 := by
    have h := deepBalancedG_diag_eq 2 hg hh 2 2
    simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at h
    norm_num at h; exact h
  have hg3 : deepBalancedG 3 (WithLp.toLp 2 ![16, 1, 0]) 2 2 = 1 / 85 := by
    have h := deepBalancedG_diag_eq 3 hg hh 2 2
    simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at h
    norm_num at h; exact h
  have hg5 : deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 = 1 / 1365 := by
    have h := deepBalancedG_diag_eq 5 hg hh 2 2
    simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at h
    norm_num at h; exact h
  have hdk1 : tsallisDK 1 4 1 = Real.log 2 / 3 := by
    unfold tsallisDK tsallisPsi' klScalar'
    simp only [if_true, Real.log_one, mul_zero, sub_zero]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num; ring
  have hdk2 : tsallisDK 2 8 1 = 1 / 14 := by
    have h8 := e18_tsallisPsi'_pow (m := 2) (by omega) hg
    have h1 := e18_tsallisPsi'_pow (m := 2) (by omega) hh
    unfold tsallisDK; norm_num at h8 h1; rw [h8, h1]; norm_num
  have hdk3 : tsallisDK 3 16 1 = 1 / 40 := by
    have h16 := e18_tsallisPsi'_pow (m := 3) (by omega) hg
    have h1 := e18_tsallisPsi'_pow (m := 3) (by omega) hh
    unfold tsallisDK; norm_num at h16 h1; rw [h16, h1]; norm_num
  have hdk5 : tsallisDK 5 64 1 = 5 / 1344 := by
    have h64 := e18_tsallisPsi'_pow (m := 5) (by omega) hg
    have h1 := e18_tsallisPsi'_pow (m := 5) (by omega) hh
    unfold tsallisDK; norm_num at h64 h1; rw [h64, h1]; norm_num
  refine ⟨hg0, hg1, hdk1, ?_, hg2, hdk2, ?_, hg3, hdk3, ?_, hg5, hdk5, ?_⟩
  · rw [hg1, hdk1]; field_simp [hlog2_ne]
  · rw [hg2, hdk2]; norm_num
  · rw [hg3, hdk3]; norm_num
  · rw [hg5, hdk5]; norm_num

/-- **Fixed-Eigenvalue (`a = 64, b = 1`, `u = 3 log 2`) Conjugate-Depth `(3, 6)` Duality & Strict Chain**:
- `ρ_2(u) = 21 / (65 log 2)`,
- `ρ_3(u) = 4 / 13` (exact `deepBalancedG 2 / tsallisDK 2` at `g = 4, h = 1`),
- `ρ_4(u) = 16 / 65`,
- `ρ_6(u) = 64 / 325` (exact `deepBalancedG 5 / tsallisDK 5` at `g = 2, h = 1`),
- `ρ_∞(u) = 256 log 2 / 1365`,
- exact duality `ρ_3(u) · ρ_6(u) = ρ_4(u)² = 256 / 4225`,
- strict depth chain `0 < ρ_∞(u) < ρ_6(u) < ρ_4(u) < ρ_3(u) < ρ_2(u) < 1`! -/
theorem conjugate_depth_3_6_witness_64_1 :
    let u := 3 * Real.log 2
    rhoDepth 2 u = 21 / (65 * Real.log 2) ∧
    deepBalancedG 2 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 2 64 1 = 4 / 13 ∧
    rhoDepth 3 u = 4 / 13 ∧
    rhoDepth 4 u = 16 / 65 ∧
    deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 5 64 1 = 64 / 325 ∧
    rhoDepth 6 u = 64 / 325 ∧
    rhoInf u = 256 * Real.log 2 / 1365 ∧
    rhoDepth 3 u * rhoDepth 6 u = (rhoDepth 4 u) ^ 2 ∧
    0 < rhoInf u ∧ rhoInf u < rhoDepth 6 u ∧ rhoDepth 6 u < rhoDepth 4 u ∧
    rhoDepth 4 u < rhoDepth 3 u ∧ rhoDepth 3 u < rhoDepth 2 u ∧ rhoDepth 2 u < 1 := by
  intro u
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := (1 / 2 : ℝ)) (by norm_num)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hexp_u : Real.exp u = 8 := by
    rw [show u = ((3 : ℕ) : ℝ) * Real.log 2 by dsimp only [u]; push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hexp_neg_u : Real.exp (-u) = 1 / 8 := by rw [Real.exp_neg, hexp_u]; norm_num
  have hch_u : Real.cosh u = 65 / 16 := by rw [Real.cosh_eq, hexp_u, hexp_neg_u]; norm_num
  have hsh_u : Real.sinh u = 63 / 16 := by rw [Real.sinh_eq, hexp_u, hexp_neg_u]; norm_num
  have hrho2 : rhoDepth 2 u = 21 / (65 * Real.log 2) := by
    rw [rhoDepth_two (ne_of_gt hu_pos), Real.tanh_eq_sinh_div_cosh, hsh_u, hch_u]
    dsimp only [u]; field_simp [hlog2_ne]; ring
  have hrho4 : rhoDepth 4 u = 16 / 65 := by
    rw [rhoDepth_four, hch_u]; norm_num
  have hrhoInf : rhoInf u = 256 * Real.log 2 / 1365 := by
    rw [rhoInf_eq (ne_of_gt hu_pos), hsh_u, hch_u]
    dsimp only [u]; ring
  have hg3 : deepBalancedG 2 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 2 64 1 = 4 / 13 := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    have h1 : (0 : ℝ) < 1 := by norm_num
    have hg := deepBalancedG_diag_eq 2 h4 h1 2 2
    simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at hg
    norm_num at hg
    have hp64 := e18_tsallisPsi'_pow (m := 2) (by omega) h4
    have hp1 := e18_tsallisPsi'_pow (m := 2) (by omega) h1
    unfold tsallisDK; norm_num at hp64 hp1; rw [hg, hp64, hp1]; norm_num
  have hu_64 : Real.log (64 : ℝ) / 2 = u := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow]
    dsimp only [u]; push_cast; ring
  have hrho3 : rhoDepth 3 u = 4 / 13 := by
    have h := (deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK (m := 2) (by omega)
      (g := 4) (h := 1) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num at h
    rw [hu_64] at h
    have hp64 := e18_tsallisPsi'_pow (m := 2) (by omega) (x := (4 : ℝ)) (by norm_num)
    have hp1 := e18_tsallisPsi'_pow (m := 2) (by omega) (x := (1 : ℝ)) (by norm_num)
    have hdk : tsallisDK 2 64 1 = 1 / 84 := by
      unfold tsallisDK; norm_num at hp64 hp1; rw [hp64, hp1]; norm_num
    have hg : deepBalancedG 2 (WithLp.toLp 2 ![64, 1, 0]) 2 2 = 1 / 273 := by
      have hg' := deepBalancedG_diag_eq 2 (g := 4) (h := 1) (by norm_num) (by norm_num) 2 2
      simp only [deepK22, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_succ, Fin.val_zero] at hg'
      norm_num at hg'; exact hg'
    rw [hg, hdk] at h; linarith
  have hg6 : deepBalancedG 5 (WithLp.toLp 2 ![64, 1, 0]) 2 2 / tsallisDK 5 64 1 = 64 / 325 :=
    daleckii_krein_fixed_root_table.2.2.2.2.2.2.2.2.2.2.2.2
  have hrho6 : rhoDepth 6 u = 64 / 325 := by
    have h := (deepBalancedG_rot_eq_rhoDepth_mul_tsallisDK (m := 5) (by omega)
      (g := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num)).2
    norm_num at h
    rw [hu_64, daleckii_krein_fixed_root_table.2.2.2.2.2.2.2.2.2.2.1,
      daleckii_krein_fixed_root_table.2.2.2.2.2.2.2.2.2.2.2.1] at h
    linarith
  refine ⟨hrho2, hg3, hrho3, hrho4, hg6, hrho6, hrhoInf,
    rhoDepth_three_mul_rhoDepth_six u,
    by rw [hrhoInf]; positivity,
    by rw [hrhoInf, hrho6]; linarith,
    by rw [hrho6, hrho4]; norm_num,
    by rw [hrho4, hrho3]; norm_num,
    by rw [hrho3, hrho2, lt_div_iff₀ (by positivity)]; linarith,
    by rw [hrho2, div_lt_one (by positivity)]; linarith⟩

end TheoryLab.NNSubRiemannian
