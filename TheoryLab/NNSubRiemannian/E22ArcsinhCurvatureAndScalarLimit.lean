import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TheoryLab.NNSubRiemannian.E16MatrixArcsinh
import TheoryLab.NNSubRiemannian.E20ArcsinhAlignCurvature
import TheoryLab.NNSubRiemannian.E21ConeCurvatureAndArcsinh

/-!
# E22: Negative Sectional Curvature & Scalar Sign-Flip Phase Transition on Unbalanced `L = 2` `Sym(2)` Arcsinh & Direct `K_link(L, π/4⁻) = L²` Closure

1. **Direct Scalar-Boundary Curvature Limit (Closing E21 Minor Diff (a))**:
   - Proves directly (without E20's scalar quotient) that for every depth `L = m + 1 ≥ 1`,
     `linkCurv (coneWarp m) φ → L²` as `φ → (π/4)⁻` (`cone_linkCurv_scalar_limit`), and hence
     for every `L ≥ 3`, `(linkCurv (coneWarp m) φ - 1) / (2 - 1) → L² - 1`.
2. **Exact `Sym(2)` Scalar-Line & Diagonal-Plane Curvature (`E16.arcsinhG c`)**:
   - Defines the symmetric orthogonal trace/gap/rotation basis transformation `orthoMatQ`
     (`Qᵀ = Q`, `Q² = I₃`) and proves orthogonal covariance `riemannDown_comp_orth` and
     `secCurvCoord_arcsinhOrthoG_eq_arcsinhG` so every curvature theorem holds verbatim on
     `E16.arcsinhG c` / `E16.arcsinhK c`.
   - Proves `arcsinhG_diag_plane_flat`: `K(E₀, E₁) = 0` and `K(u_+, u_-) = 0` identically on the
     ENTIRE diagonal plane `P = diag(a, b)` for all `a, b ∈ ℝ` and `c > 0`.
   - Proves `arcsinhG_scalar_line_curvature`: on the ENTIRE scalar line `P = a I₂` (`s = √(4a²+c²)`),
     `K(u_+, u_-) = 0`, `K(u_+, E₂) = 0`, `K(u_-, E₂) = (6a² + 2c²)/s³ = 3/(2s) + c²/(2s³) > 0`,
     `R_scal = (12a² + 4c²)/s³ > 0`, unifying `a = 0 → 2/c` (E21), `c → 0⁺` (`a > 0`) `→ 3/(4a)`
     (Takatsu/Bures-Wasserstein, E20), and `c → ∞ → 0` (lazy flat).
3. **Exact Indefinite Anti-Scalar Curvature & Scalar Sign-Flip Phase Transition**:
   - Proves `arcsinhG_antiscalar_line_curvature`: on the isotropic-NTK indefinite line
     `P = diag(a, -a)` (`K_c = s I₃`, all `a ∈ ℝ, c > 0`):
     - `K(u_+, u_-) = 0`,
     - `K(u_+, E₂) = -2a² / s³` (strictly `< 0` for all `a ≠ 0`!),
     - `K(u_-, E₂) = 2c² / s³ > 0`,
     - `R_scal = 4(c² - a²) / s³` with exact iff sign-flip at `|a| = c`,
     - Rich limit `c → 0⁺` (`a ≠ 0`): `K(u_+, E₂) → -1/(4|a|)`, `K(u_-, E₂) → 0`, `R_scal → -1/(2|a|)`,
     - Exact witnesses at `(c=3, a=2)` and `(c=1, a=3)`.
4. **Global 2D Traceless Slice Gaussian Curvature & Deficit-Angle `π` Gauss-Bonnet Integral**:
   - On `t = 0` (`P = [[u, v], [v, -u]]/√2`), proves `arcsinhOrthoG c ![0, u, v] = (2(u²+v²)+c²)^{-1/2} I₃`,
     computes first-principles 2D `secCurvCoord = 2c² / (2(u²+v²)+c²)^{3/2} > 0`, matches `K(u_-, E₂)`
     at `P = diag(a, -a)`, and evaluates the radial Gauss-Bonnet integral
     `∫_0^R K_slice(r) · (2r²+c²)^{-1/2} · 2π r dr = π (1 - c²/(2R²+c²)) → π` independent of `c`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Direct Scalar-Boundary Curvature Limit `K_link(L, π/4⁻) = L²` -/

private lemma e22_abs_le_of_deriv_bound {f f' : ℝ → ℝ} {δ C : ℝ} {k : ℕ}
    (hf0 : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) δ, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Set.Ioo (0 : ℝ) δ, |f' x| ≤ C * x ^ k)
    {ε : ℝ} (hε0 : 0 < ε) (hεδ : ε < δ) :
    |f ε| ≤ C * ε ^ (k + 1) := by
  have hcont : ContinuousOn f (Set.Icc 0 ε) := fun x hx =>
    (hd x ⟨hx.1, le_trans hx.2 (le_of_lt hεδ)⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 ε) := fun x hx =>
    (hd x ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) (le_of_lt hεδ)⟩).differentiableAt.differentiableWithinAt
  rcases exists_deriv_eq_slope f hε0 hcont hdiff with ⟨c, hc, hslope⟩
  have hderiv_c : deriv f c = f' c :=
    (hd c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) (le_of_lt hεδ)⟩).deriv
  have hfε : f ε = ε * f' c := by
    rw [hderiv_c, hf0, sub_zero, sub_zero] at hslope
    have hεne : ε ≠ 0 := ne_of_gt hε0
    field_simp [hεne] at hslope
    linarith
  have hc_bound := hbound c ⟨hc.1, lt_trans hc.2 hεδ⟩
  have hC_nn : 0 ≤ C := by
    have h1 := le_trans (abs_nonneg (f' c)) hc_bound
    exact nonneg_of_mul_nonneg_left h1 (pow_pos hc.1 k)
  calc |f ε| = ε * |f' c| := by rw [hfε, abs_mul, abs_of_pos hε0]
    _ ≤ ε * (C * c ^ k) := mul_le_mul_of_nonneg_left hc_bound (le_of_lt hε0)
    _ ≤ ε * (C * ε ^ k) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hε0)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hc.1) (le_of_lt hc.2) k) hC_nn
    _ = C * ε ^ (k + 1) := by rw [pow_succ]; ring

private lemma e22_tendsto_div_sq {f f' : ℝ → ℝ} {d2 : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hd : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f (f' x) x)
    (hd2 : HasDerivAt f' d2 0) :
    Filter.Tendsto (fun ε : ℝ => f ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d2 / 2)) := by
  set g : ℝ → ℝ := fun x => f x - (d2 / 2) * x ^ 2
  set g' : ℝ → ℝ := fun x => f' x - d2 * x
  have hdg : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g (g' x) x :=
    hd.mono fun x hx => (hx.sub (((hasDerivAt_pow 2 x).const_mul (d2 / 2)))).congr_deriv (by ring)
  have hdg2 : HasDerivAt g' 0 0 := by
    have := hd2.sub ((hasDerivAt_id (0 : ℝ)).const_mul d2)
    exact this.congr_deriv (by ring)
  have hslope : Filter.Tendsto (fun x : ℝ => g' x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hdg2.tendsto_slope_zero_right.congr fun x => ?_
    simp [g', hf'0, smul_eq_mul, div_eq_inv_mul]
  have hg_zero : Filter.Tendsto (fun ε : ℝ => g ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    rcases Metric.mem_nhds_iff.mp hdg with ⟨δ₁, hδ₁, hsub₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hslope η hη with ⟨δ₂, hδ₂, hsub₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε_pos hε_lt => ?_⟩
    have hε0 : 0 < ε := hε_pos
    have hε1 : ε < δ₁ := by
      have : |ε| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hε_lt
      rw [abs_of_pos hε0] at this; exact lt_of_lt_of_le this (min_le_left _ _)
    have hε2 : ε < δ₂ := by
      have : |ε| < min δ₁ δ₂ := by simpa [Real.dist_eq] using hε_lt
      rw [abs_of_pos hε0] at this; exact lt_of_lt_of_le this (min_le_right _ _)
    have hgd : ∀ x ∈ Set.Icc (0 : ℝ) ε, HasDerivAt g (g' x) x := fun x hx =>
      hsub₁ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact lt_of_le_of_lt hx.2 hε1)
    have hgb : ∀ x ∈ Set.Ioo (0 : ℝ) ε, |g' x| ≤ η * x ^ 1 := fun x hx => by
      have hd_lt : dist x 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_trans hx.2 hε2
      have hres := hsub₂ hx.1 hd_lt
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx.1, div_lt_iff₀ hx.1] at hres
      simpa [pow_one] using le_of_lt hres
    have hcont : ContinuousOn g (Set.Icc 0 ε) := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 ε) := fun x hx =>
      (hgd x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    rcases exists_deriv_eq_slope g hε0 hcont hdiff with ⟨c, hc, hcs⟩
    have hgε : g ε = ε * g' c := by
      rw [(hgd c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).deriv] at hcs
      have hg0 : g 0 = 0 := by simp [g, hf0]
      rw [hg0, sub_zero, sub_zero] at hcs
      field_simp [ne_of_gt hε0] at hcs; linarith
    have hres : |g ε| < η * ε ^ 2 := by
      have hd_lt : dist c 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 hε2
      have hc_lt := hsub₂ hc.1 hd_lt
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hc.1, div_lt_iff₀ hc.1] at hc_lt
      calc |g ε| = ε * |g' c| := by rw [hgε, abs_mul, abs_of_pos hε0]
        _ < ε * (η * c) := mul_lt_mul_of_pos_left hc_lt hε0
        _ ≤ ε * (η * ε) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (le_of_lt hc.2) (le_of_lt hη)) (le_of_lt hε0)
        _ = η * ε ^ 2 := by ring
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hε0 2), div_lt_iff₀ (pow_pos hε0 2)]
    exact hres
  have hfinal := hg_zero.add (tendsto_const_nhds (x := d2 / 2))
  simp only [zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεne : ε ≠ 0 := ne_of_gt hε
  simp only [g]; field_simp [hεne]; ring

private lemma e22_tendsto_div_cube {f f' f'' : ℝ → ℝ} {d3 : ℝ}
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : f'' 0 = 0)
    (hd1 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f (f' x) x)
    (hd2 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt f' (f'' x) x)
    (hd3 : HasDerivAt f'' d3 0) :
    Filter.Tendsto (fun ε : ℝ => f ε / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds (d3 / 6)) := by
  set g : ℝ → ℝ := fun x => f x - (d3 / 6) * x ^ 3
  set g' : ℝ → ℝ := fun x => f' x - (d3 / 2) * x ^ 2
  set g'' : ℝ → ℝ := fun x => f'' x - d3 * x
  have hdg1 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g (g' x) x :=
    hd1.mono fun x hx => (hx.sub ((hasDerivAt_pow 3 x).const_mul (d3 / 6))).congr_deriv (by ring)
  have hdg2 : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g' (g'' x) x :=
    hd2.mono fun x hx => (hx.sub ((hasDerivAt_pow 2 x).const_mul (d3 / 2))).congr_deriv (by ring)
  have hdg3 : HasDerivAt g'' 0 0 :=
    (hd3.sub ((hasDerivAt_id (0 : ℝ)).const_mul d3)).congr_deriv (by ring)
  have hslope : Filter.Tendsto (fun x : ℝ => g'' x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine hdg3.tendsto_slope_zero_right.congr fun x => ?_
    simp [g'', hf''0, smul_eq_mul, div_eq_inv_mul]
  have hg_zero : Filter.Tendsto (fun ε : ℝ => g ε / ε ^ 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    rcases Metric.mem_nhds_iff.mp (hdg1.and hdg2) with ⟨δ₁, hδ₁, hsub₁⟩
    rcases Metric.tendsto_nhdsWithin_nhds.mp hslope (η / 2) (by linarith) with ⟨δ₂, hδ₂, hsub₂⟩
    set δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
    have hεδ : ε < δ := by
      have : |ε| < δ := by simpa [Real.dist_eq] using hε_lt
      rwa [abs_of_pos hε_pos] at this
    have hgd1 : ∀ x ∈ Set.Icc (0 : ℝ) δ, x < δ → HasDerivAt g (g' x) x := fun x hx hxd =>
      (hsub₁ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact lt_of_lt_of_le hxd (min_le_left _ _))).1
    have hgd2 : ∀ x ∈ Set.Icc (0 : ℝ) δ, x < δ → HasDerivAt g' (g'' x) x := fun x hx hxd =>
      (hsub₁ (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        exact lt_of_lt_of_le hxd (min_le_left _ _))).2
    have hgb2 : ∀ x ∈ Set.Ioo (0 : ℝ) δ, |g'' x| ≤ (η / 2) * x ^ 1 := fun x hx => by
      have hd_lt : dist x 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact lt_of_lt_of_le hx.2 (min_le_right _ _)
      have hres := hsub₂ hx.1 hd_lt
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx.1, div_lt_iff₀ hx.1] at hres
      simpa [pow_one] using le_of_lt hres
    set ε' := (ε + δ) / 2 with hε'_def
    have hε_lt_ε' : ε < ε' := by linarith [hε'_def, hεδ]
    have hε'_lt_δ : ε' < δ := by linarith [hε'_def, hεδ]
    have hgb1 : ∀ x ∈ Set.Ioo (0 : ℝ) ε', |g' x| ≤ (η / 2) * x ^ 2 := fun x hx =>
      e22_abs_le_of_deriv_bound (f := g') (f' := g'') (δ := ε') (C := η / 2) (k := 1)
        (by simp [g', hf'0])
        (fun y hy => hgd2 y ⟨hy.1, le_of_lt (lt_of_le_of_lt hy.2 hε'_lt_δ)⟩ (lt_of_le_of_lt hy.2 hε'_lt_δ))
        (fun y hy => hgb2 y ⟨hy.1, lt_trans hy.2 hε'_lt_δ⟩)
        hx.1 hx.2
    have hgb0 : |g ε| ≤ (η / 2) * ε ^ 3 :=
      e22_abs_le_of_deriv_bound (f := g) (f' := g') (δ := ε') (C := η / 2) (k := 2)
        (by simp [g, hf0])
        (fun y hy => hgd1 y ⟨hy.1, le_of_lt (lt_of_le_of_lt hy.2 hε'_lt_δ)⟩ (lt_of_le_of_lt hy.2 hε'_lt_δ))
        hgb1 hε_pos hε_lt_ε'
    have hpos3 : 0 < ε ^ 3 := pow_pos hε_pos 3
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos3, div_lt_iff₀ hpos3]
    nlinarith
  have hfinal := hg_zero.add (tendsto_const_nhds (x := d3 / 6))
  simp only [zero_add] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεne : ε ≠ 0 := ne_of_gt hε
  simp only [g]; field_simp [hεne]; ring

private lemma e22_sin_cos_pi_div_four_sub (ε : ℝ) :
    Real.cos (Real.pi / 4 - ε) = (Real.cos ε + Real.sin ε) / Real.sqrt 2 ∧
    Real.sin (Real.pi / 4 - ε) = (Real.cos ε - Real.sin ε) / Real.sqrt 2 ∧
    Real.cos (2 * (Real.pi / 4 - ε)) = Real.sin (2 * ε) := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhalf : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by field_simp [hs2]; linarith [hs2_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, hhalf]; field_simp [hs2]
  · rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hhalf]; field_simp [hs2]
  · rw [show 2 * (Real.pi / 4 - ε) = Real.pi / 2 - 2 * ε by ring, Real.cos_pi_div_two_sub]

set_option maxHeartbeats 400000 in
/-- **Direct Scalar-Boundary Curvature Limit (Closing E21 Minor Diff (a))**:
For EVERY depth `L = m + 1 ≥ 1`, `linkCurv (coneWarp m) φ → L²` directly as `φ → (π/4)⁻`
(without E20's scalar quotient). For every `L ≥ 3`, the exact curvature-concentration ratio
`(linkCurv (coneWarp m) φ - 1) / (2 - 1) → L² - 1` directly! -/
theorem cone_linkCurv_scalar_limit (m : ℕ) :
    let L : ℝ := ((m + 1 : ℕ) : ℝ)
    Filter.Tendsto (linkCurv (coneWarp m)) (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4)))
      (nhds (L ^ 2)) ∧
    (2 ≤ m →
      Filter.Tendsto (fun φ : ℝ => (linkCurv (coneWarp m) φ - 1) / (2 - 1))
        (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds (L ^ 2 - 1))) := by
  intro L
  set n : ℕ := m + 1
  have hL_eq : L = (n : ℝ) := rfl
  have hL_pos : 0 < L := by positivity
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  set a : ℝ → ℝ := fun ε => Real.cos ε + Real.sin ε
  set b : ℝ → ℝ := fun ε => Real.cos ε - Real.sin ε
  set N : ℝ → ℝ := fun ε => a ε ^ n - b ε ^ n
  set D : ℝ → ℝ := fun ε => a ε ^ n + b ε ^ n
  set q : ℝ → ℝ := fun ε => N ε / D ε
  set s2 : ℝ → ℝ := fun ε => Real.sin (2 * ε)
  set c2 : ℝ → ℝ := fun ε => Real.cos (2 * ε)
  set h : ℝ → ℝ := fun ε => (2 / L) * (s2 ε * q ε)
  -- Basic positivity of `D` on `(-π/4, π/4)`
  have ha_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < a ε := fun ε hε => by
    have hcos := (e22_sin_cos_pi_div_four_sub ε).1
    have hcp : 0 < Real.cos (Real.pi / 4 - ε) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hε.2, Real.pi_pos], by linarith [hε.1, Real.pi_pos]⟩
    have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hcos, div_pos_iff_of_pos_right hs2p] at hcp; exact hcp
  have hb_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < b ε := fun ε hε => by
    have hsin := (e22_sin_cos_pi_div_four_sub ε).2.1
    have hsp : 0 < Real.sin (Real.pi / 4 - ε) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hε.2]) (by linarith [hε.1, Real.pi_pos])
    have hs2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hsin, div_pos_iff_of_pos_right hs2p] at hsp; exact hsp
  have hD_pos : ∀ ε ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), 0 < D ε := fun ε hε =>
    add_pos (pow_pos (ha_pos ε hε) n) (pow_pos (hb_pos ε hε) n)
  have hD_ne0 : D 0 ≠ 0 := by simp [D, a, b]
  have hD_ev : ∀ᶠ ε in nhds (0 : ℝ), D ε ≠ 0 :=
    Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
        Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) ∈ nhds (0 : ℝ))
      fun ε hε => ne_of_gt (hD_pos ε hε)
  -- Derivatives of `a`, `b`, `p = a^n`, `r = b^n`, `N`, `D`, `q`
  have ha_d : ∀ ε, HasDerivAt a (b ε) ε := fun ε =>
    ((Real.hasDerivAt_cos ε).add (Real.hasDerivAt_sin ε)).congr_deriv (by ring)
  have hb_d : ∀ ε, HasDerivAt b (-a ε) ε := fun ε =>
    ((Real.hasDerivAt_cos ε).sub (Real.hasDerivAt_sin ε)).congr_deriv (by ring)
  have hs2_d : ∀ ε, HasDerivAt s2 (2 * c2 ε) ε := fun ε => by
    have hl : HasDerivAt (fun x : ℝ => 2 * x) 2 ε := by
      simpa [id, mul_one] using (hasDerivAt_id ε).const_mul 2
    exact ((Real.hasDerivAt_sin (2 * ε)).comp ε hl).congr_deriv (by ring)
  have hc2_d : ∀ ε, HasDerivAt c2 (-2 * s2 ε) ε := fun ε => by
    have hl : HasDerivAt (fun x : ℝ => 2 * x) 2 ε := by
      simpa [id, mul_one] using (hasDerivAt_id ε).const_mul 2
    exact ((Real.hasDerivAt_cos (2 * ε)).comp ε hl).congr_deriv (by ring)
  -- Exact identity for `q'`: `q'(ε) = 4 L (a b)^m / D^2` (since `a^2 + b^2 = 2`)
  set q' : ℝ → ℝ := fun ε => 4 * L * (a ε * b ε) ^ m / D ε ^ 2
  set D' : ℝ → ℝ := fun ε => L * (a ε ^ m * b ε - b ε ^ m * a ε)
  have hD_d : ∀ ε, HasDerivAt D (D' ε) ε := fun ε => by
    have hp : HasDerivAt (fun x => a x ^ n) ((n : ℝ) * a ε ^ m * b ε) ε := by
      simpa [n] using (ha_d ε).pow n
    have hr : HasDerivAt (fun x => b x ^ n) ((n : ℝ) * b ε ^ m * (-a ε)) ε := by
      simpa [n] using (hb_d ε).pow n
    exact (hp.add hr).congr_deriv (by dsimp only [D', hL_eq]; ring)
  have hq_d : ∀ ε, D ε ≠ 0 → HasDerivAt q (q' ε) ε := fun ε hDe => by
    have hp : HasDerivAt (fun x => a x ^ n) ((n : ℝ) * a ε ^ m * b ε) ε := by
      simpa [n] using (ha_d ε).pow n
    have hr : HasDerivAt (fun x => b x ^ n) ((n : ℝ) * b ε ^ m * (-a ε)) ε := by
      simpa [n] using (hb_d ε).pow n
    have hN : HasDerivAt N ((n : ℝ) * (a ε ^ m * b ε + b ε ^ m * a ε)) ε :=
      (hp.sub hr).congr_deriv (by ring)
    have hq_raw := hN.div (hD_d ε) hDe
    refine hq_raw.congr_deriv ?_
    have hsq : a ε ^ 2 + b ε ^ 2 = 2 := by
      dsimp only [a, b]; nlinarith [Real.cos_sq_add_sin_sq ε]
    have hpow_a : a ε ^ n = a ε ^ m * a ε := by simp [n, pow_succ]
    have hpow_b : b ε ^ n = b ε ^ m * b ε := by simp [n, pow_succ]
    have hmul : (a ε * b ε) ^ m = a ε ^ m * b ε ^ m := mul_pow _ _ _
    change ((n : ℝ) * (a ε ^ m * b ε + b ε ^ m * a ε) * D ε - N ε * D' ε) / D ε ^ 2 =
      (4 * L * (a ε * b ε) ^ m) / D ε ^ 2
    rw [div_left_inj' (pow_ne_zero 2 hDe)]
    dsimp only [N, D, D']
    rw [hL_eq, hpow_a, hpow_b, hmul]
    calc (n : ℝ) * (a ε ^ m * b ε + b ε ^ m * a ε) * (a ε ^ m * a ε + b ε ^ m * b ε) -
            (a ε ^ m * a ε - b ε ^ m * b ε) * ((n : ℝ) * (a ε ^ m * b ε - b ε ^ m * a ε))
        = 2 * (n : ℝ) * (a ε ^ m * b ε ^ m) * (a ε ^ 2 + b ε ^ 2) := by ring
      _ = 2 * (n : ℝ) * (a ε ^ m * b ε ^ m) * 2 := by rw [hsq]
      _ = 4 * (n : ℝ) * (a ε ^ m * b ε ^ m) := by ring
  -- Exact `q''` (note `(a b)' = b^2 - a^2 = -2 sin(2ε) = -2 s2(ε)`)
  set q'' : ℝ → ℝ := fun ε =>
    4 * L * (((m : ℝ) * (a ε * b ε) ^ (m - 1) * (-2 * s2 ε)) * D ε -
      2 * (a ε * b ε) ^ m * D' ε) / D ε ^ 3
  have hab_d : ∀ ε, HasDerivAt (fun x => a x * b x) (-2 * s2 ε) ε := fun ε =>
    ((ha_d ε).mul (hb_d ε)).congr_deriv (by
      dsimp only [a, b, s2]; rw [Real.sin_two_mul]; ring)
  have hq'_d : ∀ ε, D ε ≠ 0 → HasDerivAt q' (q'' ε) ε := fun ε hDe => by
    have hpow : HasDerivAt (fun x => (a x * b x) ^ m)
        ((m : ℝ) * (a ε * b ε) ^ (m - 1) * (-2 * s2 ε)) ε := (hab_d ε).pow m
    have hnum := hpow.const_mul (4 * L)
    have hden : HasDerivAt (fun x => D x ^ 2) (2 * D ε * D' ε) ε := by
      simpa [mul_comm, mul_assoc] using (hD_d ε).pow 2
    refine (hnum.div hden (pow_ne_zero 2 hDe)).congr_deriv ?_
    dsimp only [q'']; field_simp [hDe]; try ring
  -- Now prove `q'''(0) = 2 L (2 - L²)` via `HasDerivAt q''` at `0`!
  have hq''_d0 : HasDerivAt q'' (2 * L * (2 - L ^ 2)) 0 := by
    set u : ℝ → ℝ := fun x => (m : ℝ) * (a x * b x) ^ (m - 1) * (-2 * s2 x)
    set v : ℝ → ℝ := fun x => (a x * b x) ^ m
    have ha0 : a 0 = 1 := by simp [a]
    have hb0 : b 0 = 1 := by simp [b]
    have hD0 : D 0 = 2 := by simp [D, ha0, hb0]; norm_num
    have hD'0 : D' 0 = 0 := by simp [D', ha0, hb0]
    have hs20 : s2 0 = 0 := by simp [s2]
    have hD'_d0 : HasDerivAt D' (2 * L * ((m : ℝ) - 1)) 0 := by
      have h1 := ((ha_d 0).pow m).mul (hb_d 0)
      have h2 := ((hb_d 0).pow m).mul (ha_d 0)
      exact ((h1.sub h2).const_mul L).congr_deriv (by
        simp [ha0, hb0]; ring)
    have hu_d0 : HasDerivAt u (-4 * (m : ℝ)) 0 := by
      have hpow : HasDerivAt (fun x => (a x * b x) ^ (m - 1))
          (((m - 1 : ℕ) : ℝ) * (a 0 * b 0) ^ (m - 1 - 1) * (-2 * s2 0)) 0 := (hab_d 0).pow (m - 1)
      have hfac : HasDerivAt (fun x => -2 * s2 x) (-4 * c2 0) 0 :=
        ((hs2_d 0).const_mul (-2)).congr_deriv (by ring)
      exact ((hpow.const_mul (m : ℝ)).mul hfac).congr_deriv (by simp [ha0, hb0, hs20, c2]; ring)
    have hv_d0 : HasDerivAt v 0 0 :=
      ((hab_d 0).pow m).congr_deriv (by simp [hs20])
    have hu0 : u 0 = 0 := by simp [u, hs20]
    have hv0 : v 0 = 1 := by simp [v, ha0, hb0]
    have hnum_d0 : HasDerivAt (fun x => 4 * L * (u x * D x - 2 * v x * D' x))
        (4 * L * (-4 * (m : ℝ) * 2 - 2 * 1 * (2 * L * ((m : ℝ) - 1)))) 0 := by
      have t1 : HasDerivAt (fun x => u x * D x) (-4 * (m : ℝ) * 2) 0 :=
        (hu_d0.mul (hD_d 0)).congr_deriv (by rw [hu0, hD0, hD'0]; ring)
      have t2 : HasDerivAt (fun x => 2 * v x * D' x) (2 * 1 * (2 * L * ((m : ℝ) - 1))) 0 :=
        ((hv_d0.const_mul 2).mul hD'_d0).congr_deriv (by rw [hv0, hD'0]; ring)
      exact (t1.sub t2).const_mul (4 * L)
    have hden_d0 : HasDerivAt (fun x => D x ^ 3) 0 0 := by
      simpa [hD'0] using (hD_d 0).pow 3
    have hq''_raw := hnum_d0.div hden_d0 (by rw [hD0]; norm_num)
    refine hq''_raw.congr_deriv ?_
    have hm_eq : (m : ℝ) = L - 1 := by simp [hL_eq, n]
    rw [hD0, hu0, hv0, hD'0, hm_eq]; ring
  -- Define `h'`, `h''` and establish exact limits at `0⁺`
  set h' : ℝ → ℝ := fun ε => (2 / L) * (2 * c2 ε * q ε + s2 ε * q' ε)
  set h'' : ℝ → ℝ := fun ε => (2 / L) * (-4 * s2 ε * q ε + 4 * c2 ε * q' ε + s2 ε * q'' ε)
  have hh_d : ∀ ε, D ε ≠ 0 → HasDerivAt h (h' ε) ε := fun ε hDe =>
    (((hs2_d ε).mul (hq_d ε hDe)).const_mul (2 / L)).congr_deriv (by dsimp only [h'])
  have hh'_d : ∀ ε, D ε ≠ 0 → HasDerivAt h' (h'' ε) ε := fun ε hDe => by
    have t1 := ((hc2_d ε).const_mul 2).mul (hq_d ε hDe)
    have t2 := (hs2_d ε).mul (hq'_d ε hDe)
    exact ((t1.add t2).const_mul (2 / L)).congr_deriv (by dsimp only [h'']; ring)
  have hq0 : q 0 = 0 := by simp [q, N, a, b]
  have hq'0 : q' 0 = L := by simp [q', D, a, b]; norm_num
  have hq''0 : q'' 0 = 0 := by simp [q'', D', a, b, s2]
  have hlim_s2_1 : Filter.Tendsto (fun ε : ℝ => s2 ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h' : Filter.Tendsto (fun t : ℝ => t⁻¹ • (s2 (0 + t) - s2 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      simpa [c2] using (hs2_d 0).tendsto_slope_zero_right
    refine h'.congr fun x => by simp [s2, smul_eq_mul, div_eq_inv_mul]
  have hlim_q_1 : Filter.Tendsto (fun ε : ℝ => q ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have h' : Filter.Tendsto (fun t : ℝ => t⁻¹ • (q (0 + t) - q 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      simpa [hq'0] using (hq_d 0 hD_ne0).tendsto_slope_zero_right
    refine h'.congr fun x => by simp [hq0, smul_eq_mul, div_eq_inv_mul]
  have hlim_s2_3 : Filter.Tendsto (fun ε : ℝ => (s2 ε - 2 * ε) / ε ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-4 / 3 : ℝ)) := by
    have h := e22_tendsto_div_cube (f := fun x => s2 x - 2 * x)
      (f' := fun x => 2 * c2 x - 2) (f'' := fun x => -4 * s2 x) (d3 := -8)
      (by simp [s2]) (by simp [c2]) (by simp [s2])
      (Filter.Eventually.of_forall fun x => (hs2_d x).sub ((hasDerivAt_id x).const_mul 2)
        |>.congr_deriv (by ring))
      (Filter.Eventually.of_forall fun x => ((hc2_d x).const_mul 2).sub_const 2
        |>.congr_deriv (by ring))
      (((hs2_d 0).const_mul (-4)).congr_deriv (by simp [c2]; ring))
    simpa [show (-8 : ℝ) / 6 = -4 / 3 by norm_num] using h
  have hlim_q_3 : Filter.Tendsto (fun ε : ℝ => (q ε - L * ε) / ε ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L * (2 - L ^ 2) / 3)) := by
    have h := e22_tendsto_div_cube (f := fun x => q x - L * x)
      (f' := fun x => q' x - L) (f'' := q'') (d3 := 2 * L * (2 - L ^ 2))
      (by simp [hq0]) (by simp [hq'0]) hq''0
      (hD_ev.mono fun x hx => (hq_d x hx).sub ((hasDerivAt_id x).const_mul L)
        |>.congr_deriv (by ring))
      (hD_ev.mono fun x hx => (hq'_d x hx).sub_const L)
      hq''_d0
    simpa [show 2 * L * (2 - L ^ 2) / 6 = L * (2 - L ^ 2) / 3 by ring] using h
  have hlim_q'_2 : Filter.Tendsto (fun ε : ℝ => (q' ε - L) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L * (2 - L ^ 2))) := by
    have h := e22_tendsto_div_sq (f := fun x => q' x - L) (f' := q'') (d2 := 2 * L * (2 - L ^ 2))
      (by simp [hq'0]) hq''0
      (hD_ev.mono fun x hx => (hq'_d x hx).sub_const L)
      hq''_d0
    simpa [show 2 * L * (2 - L ^ 2) / 2 = L * (2 - L ^ 2) by ring] using h
  have hlim_q''_1 : Filter.Tendsto (fun ε : ℝ => q'' ε / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * L * (2 - L ^ 2))) := by
    refine hq''_d0.tendsto_slope_zero_right.congr fun x => ?_
    simp [hq''0, smul_eq_mul, div_eq_inv_mul]
  have hlim_c2_2 : Filter.Tendsto (fun ε : ℝ => (c2 ε - 1) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 : ℝ)) := by
    have h := e22_tendsto_div_sq (f := fun x => c2 x - 1) (f' := fun x => -2 * s2 x) (d2 := -4)
      (by simp [c2]) (by simp [s2])
      (Filter.Eventually.of_forall fun x => (hc2_d x).sub_const 1)
      (((hs2_d 0).const_mul (-2)).congr_deriv (by simp [c2]; ring))
    simpa [show (-4 : ℝ) / 2 = -2 by norm_num] using h
  have hlim_q'_0 : Filter.Tendsto q' (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    by simpa [hq'0] using (hq'_d 0 hD_ne0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  -- Combine into limits of `h/ε²`, `(h/ε² - 4)/ε²`, `h'/ε`, `(h'/ε - 8)/ε²`, `h''`, `(h'' - 8)/ε²`
  have hh_sq : Filter.Tendsto (fun ε : ℝ => h ε / ε ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
    have ht := (hlim_s2_1.mul hlim_q_1).const_mul (2 / L)
    have hval : (2 / L) * (2 * L) = 4 := by field_simp [hL_ne]; ring
    rw [hval] at ht
    refine ht.congr fun ε => ?_
    simp only [h]; ring
  have hh'_lin : Filter.Tendsto (fun ε : ℝ => h' ε / ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 8) := by
    have hc0 : Filter.Tendsto c2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [c2] using (hc2_d 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht := (((hc0.const_mul 2).mul hlim_q_1).add (hlim_s2_1.mul hlim_q'_0)).const_mul (2 / L)
    have hval : (2 / L) * (2 * 1 * L + 2 * L) = 8 := by field_simp [hL_ne]; ring
    rw [hval] at ht
    refine ht.congr fun ε => ?_
    simp only [h']; ring
  have hh''_0 : Filter.Tendsto h'' (nhdsWithin 0 (Set.Ioi 0)) (nhds 8) := by
    have hs0 : Filter.Tendsto s2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [s2] using (hs2_d 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hc0 : Filter.Tendsto c2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [c2] using (hc2_d 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hq0t : Filter.Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [hq0] using (hq_d 0 hD_ne0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hq''0t : Filter.Tendsto q'' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [hq''0] using hq''_d0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht' := ((((hs0.const_mul (-4)).mul hq0t).add ((hc0.const_mul 4).mul hlim_q'_0)).add
      (hs0.mul hq''0t)).const_mul (2 / L)
    have hval : (2 / L) * (-4 * 0 * 0 + 4 * 1 * L + 0 * 0) = 8 := by field_simp [hL_ne]; ring
    rwa [hval] at ht'
  have hh_sq_dev : Filter.Tendsto (fun ε : ℝ => (h ε / ε ^ 2 - 4) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(4 / 3 : ℝ) * L ^ 2)) := by
    have ht := ((hlim_s2_3.mul hlim_q_1).add (hlim_q_3.const_mul 2)).const_mul (2 / L)
    have hval : (2 / L) * ((-4 / 3 : ℝ) * L + 2 * (L * (2 - L ^ 2) / 3)) = -(4 / 3 : ℝ) * L ^ 2 := by
      field_simp [hL_ne]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    simp only [h]; field_simp [hL_ne, hεne]; ring
  have hh'_dev : Filter.Tendsto (fun ε : ℝ => (h' ε / ε - 8) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(16 / 3 : ℝ) * L ^ 2)) := by
    have ht := (((((hlim_c2_2.const_mul 2).mul hlim_q_1).add (hlim_q_3.const_mul 2)).add
      (hlim_s2_3.mul hlim_q'_0)).add (hlim_q'_2.const_mul 2)).const_mul (2 / L)
    have hval : (2 / L) * (2 * (-2) * L + 2 * (L * (2 - L ^ 2) / 3) +
        (-4 / 3 : ℝ) * L + 2 * (L * (2 - L ^ 2))) = -(16 / 3 : ℝ) * L ^ 2 := by
      field_simp [hL_ne]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    simp only [h']; field_simp [hL_ne, hεne]; ring
  have hh''_dev : Filter.Tendsto (fun ε : ℝ => (h'' ε - 8) / ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-16 * L ^ 2)) := by
    have ht := (((((hlim_s2_1.const_mul (-4)).mul hlim_q_1).add
      ((hlim_c2_2.const_mul 4).mul hlim_q'_0)).add (hlim_q'_2.const_mul 4)).add
      (hlim_s2_1.mul hlim_q''_1)).const_mul (2 / L)
    have hval : (2 / L) * (-4 * 2 * L + 4 * (-2) * L + 4 * (L * (2 - L ^ 2)) +
        2 * (2 * L * (2 - L ^ 2))) = -16 * L ^ 2 := by
      field_simp [hL_ne]; ring
    rw [hval] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    simp only [h'']; field_simp [hL_ne, hεne]; ring
  -- Combine into `Kexpr(ε) → L²` as `ε → 0⁺`
  set Kexpr : ℝ → ℝ := fun ε => (h' ε ^ 2 - 2 * h ε * h'' ε) / (4 * h ε ^ 2)
  have hK_lim : Filter.Tendsto Kexpr (nhdsWithin 0 (Set.Ioi 0)) (nhds (L ^ 2)) := by
    have hnum := ((hh'_lin.add (tendsto_const_nhds (x := (8 : ℝ)))).mul hh'_dev).sub
      ((hh_sq_dev.const_mul 2).mul hh''_0) |>.sub (hh''_dev.const_mul 8)
    have hden := (hh_sq.pow 2).const_mul 4
    have hdiv := hnum.div hden (by norm_num)
    have hval : ((8 + 8) * (-(16 / 3 : ℝ) * L ^ 2) - 2 * (-(4 / 3 : ℝ) * L ^ 2) * 8 -
        8 * (-16 * L ^ 2)) / (4 * 4 ^ 2) = L ^ 2 := by ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    have hIoo0 : Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) ∈ nhds (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) hIoo0] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεpi : ε < Real.pi / 4 := hε.2.2
    have hεne : ε ≠ 0 := ne_of_gt hε0
    have hs2p : 0 < s2 ε := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hqp : 0 < q ε := by
      apply div_pos _ (hD_pos ε hε.2)
      have hba : b ε < a ε := by
        dsimp only [a, b]
        linarith [Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])]
      exact sub_pos.mpr (pow_lt_pow_left₀ hba (le_of_lt (hb_pos ε hε.2)) (by omega))
    have hhne : h ε ≠ 0 := ne_of_gt (by positivity : 0 < (2 / L) * (s2 ε * q ε))
    simp only [Kexpr, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp [hεne, hhne]; ring
  -- Link `coneWarp m (π/4 - ε) = √(h ε)` and `linkCurv (coneWarp m) (π/4 - ε) = Kexpr ε`
  have hwarp_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), coneWarp m (Real.pi / 4 - ε) = Real.sqrt (h ε) := by
    intro ε hε
    unfold coneWarp
    rw [coneWarpSq_eq_cos_two_mul m (by linarith [hε.2]) (by linarith [hε.1])]
    rcases e22_sin_cos_pi_div_four_sub ε with ⟨hcp, hsp, hc2p⟩
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsn_ne : Real.sqrt 2 ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hs2_pos)
    congr 1; rw [hc2p, hcp, hsp, div_pow, div_pow]
    dsimp only [h, s2, q, N, D, hL_eq]
    have hDe : D ε ≠ 0 := ne_of_gt (hD_pos ε ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩)
    field_simp [hsn_ne, hDe]; rw [hL_eq]; ring
  have hK_eq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      linkCurv (coneWarp m) (Real.pi / 4 - ε) = Kexpr ε := by
    intro ε hε
    have hIoo : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds ε := isOpen_Ioo.mem_nhds hε
    have hh_pos_on : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 0 < h x := fun x hx => by
      have hs2p : 0 < s2 x := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
      have hqp : 0 < q x := by
        apply div_pos _ (hD_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
        have hba : b x < a x := by
          dsimp only [a, b]
          linarith [Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])]
        exact sub_pos.mpr (pow_lt_pow_left₀ hba (le_of_lt (hb_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)) (by omega))
      exact mul_pos (div_pos (by norm_num) hL_pos) (mul_pos hs2p hqp)
    have hd1 : ∀ᶠ x in nhds ε, HasDerivAt h (deriv h x) x ∧ 0 < h x :=
      Filter.Eventually.mono hIoo fun x hx => by
        have hDx : D x ≠ 0 := ne_of_gt (hD_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
        exact ⟨by simpa [(hh_d x hDx).deriv] using hh_d x hDx, hh_pos_on x hx⟩
    have hDε : D ε ≠ 0 := ne_of_gt (hD_pos ε ⟨by linarith [hε.1, Real.pi_pos], hε.2⟩)
    have hd2 : HasDerivAt (deriv h) (h'' ε) ε :=
      (hh'_d ε hDε).congr_of_eventuallyEq (Filter.Eventually.mono hIoo fun x hx =>
        (hh_d x (ne_of_gt (hD_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩))).deriv)
    have hlink_sqrt := linkCurv_sqrt_eq (hh_pos_on ε hε) hd1 (hh_d ε hDε).deriv hd2
    have hchain : linkCurv (coneWarp m) (Real.pi / 4 - ε) =
        linkCurv (fun x => Real.sqrt (h x)) ε := by
      have hg_ev : (fun x => coneWarp m (Real.pi / 4 - x)) =ᶠ[nhds ε]
          (fun x => Real.sqrt (h x)) := Filter.Eventually.mono hIoo hwarp_eq
      have hd1_eq : ∀ᶠ x in nhds ε,
          deriv (fun y => Real.sqrt (h y)) x = -deriv (coneWarp m) (Real.pi / 4 - x) := by
        filter_upwards [hIoo] with x hx
        have hDx : D x ≠ 0 := ne_of_gt (hD_pos x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
        have hsqrt_d : DifferentiableAt ℝ (fun y => Real.sqrt (h y)) x :=
          ((hh_d x hDx).sqrt (ne_of_gt (hh_pos_on x hx))).differentiableAt
        have hsub_ev : (fun y => coneWarp m (Real.pi / 4 - y)) =ᶠ[nhds x]
            (fun y => Real.sqrt (h y)) := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) hwarp_eq
        have hdiff_c : DifferentiableAt ℝ (coneWarp m) (Real.pi / 4 - x) := by
          have hev2 : coneWarp m =ᶠ[nhds (Real.pi / 4 - x)]
              (fun z => Real.sqrt (h (Real.pi / 4 - z))) := by
            have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds (Real.pi / 4 - x) :=
              isOpen_Ioo.mem_nhds ⟨by linarith [hx.2], by linarith [hx.1]⟩
            exact Filter.Eventually.mono hmem fun z hz => by
              have h1 := hwarp_eq (Real.pi / 4 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
              rwa [show Real.pi / 4 - (Real.pi / 4 - z) = z by ring] at h1
          have hcomp_d : DifferentiableAt ℝ (fun z => Real.sqrt (h (Real.pi / 4 - z))) (Real.pi / 4 - x) := by
            have hs_at : DifferentiableAt ℝ (fun y => Real.sqrt (h y)) (Real.pi / 4 - (Real.pi / 4 - x)) := by
              rwa [show Real.pi / 4 - (Real.pi / 4 - x) = x by ring]
            exact hs_at.comp (Real.pi / 4 - x)
              ((hasDerivAt_const (Real.pi / 4 - x) (Real.pi / 4)).sub (hasDerivAt_id _)).differentiableAt
          exact hcomp_d.congr_of_eventuallyEq hev2
        have hsub_d : HasDerivAt (fun y : ℝ => Real.pi / 4 - y) (-1) x := by
          simpa using (hasDerivAt_const x (Real.pi / 4)).sub (hasDerivAt_id x)
        have hcd : HasDerivAt (fun y => coneWarp m (Real.pi / 4 - y))
            (-deriv (coneWarp m) (Real.pi / 4 - x)) x :=
          (hdiff_c.hasDerivAt.comp x hsub_d).congr_deriv (mul_neg_one _)
        exact (hsub_ev.symm.deriv_eq).trans hcd.deriv
      have hderiv2_eq : deriv (deriv (fun y => Real.sqrt (h y))) ε =
          deriv (deriv (coneWarp m)) (Real.pi / 4 - ε) := by
        rw [Filter.EventuallyEq.deriv_eq hd1_eq]
        have hdiff_d1 : DifferentiableAt ℝ (deriv (coneWarp m)) (Real.pi / 4 - ε) := by
          have h1 : ∀ᶠ z in nhds (Real.pi / 4 - ε),
              deriv (coneWarp m) z = -deriv (fun y => Real.sqrt (h y)) (Real.pi / 4 - z) := by
            have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhds (Real.pi / 4 - ε) :=
              isOpen_Ioo.mem_nhds ⟨by linarith [hε.2], by linarith [hε.1]⟩
            exact Filter.Eventually.mono hmem fun z hz => by
              have hz' : Real.pi / 4 - z ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) :=
                ⟨by linarith [hz.2], by linarith [hz.1]⟩
              have hd_at : deriv (fun y => Real.sqrt (h y)) (Real.pi / 4 - z) =
                  -deriv (coneWarp m) z := by
                have hDx : D (Real.pi / 4 - z) ≠ 0 :=
                  ne_of_gt (hD_pos _ ⟨by linarith [hz'.1, Real.pi_pos], hz'.2⟩)
                have hsub_ev : (fun y => coneWarp m (Real.pi / 4 - y)) =ᶠ[nhds (Real.pi / 4 - z)]
                    (fun y => Real.sqrt (h y)) := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz') hwarp_eq
                have hcomp_d : DifferentiableAt ℝ (fun w => Real.sqrt (h (Real.pi / 4 - w))) z := by
                  have hs_d : DifferentiableAt ℝ (fun y => Real.sqrt (h y)) (Real.pi / 4 - z) :=
                    ((hh_d _ hDx).sqrt (ne_of_gt (hh_pos_on _ hz'))).differentiableAt
                  exact hs_d.comp z ((hasDerivAt_const z (Real.pi / 4)).sub (hasDerivAt_id z)).differentiableAt
                have hc_d : DifferentiableAt ℝ (coneWarp m) z :=
                  hcomp_d.congr_of_eventuallyEq (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz) fun w hw => by
                    have := hwarp_eq (Real.pi / 4 - w) ⟨by linarith [hw.2], by linarith [hw.1]⟩
                    rwa [show Real.pi / 4 - (Real.pi / 4 - w) = w by ring] at this)
                have hc_at : DifferentiableAt ℝ (coneWarp m) (Real.pi / 4 - (Real.pi / 4 - z)) := by
                  rwa [show Real.pi / 4 - (Real.pi / 4 - z) = z by ring]
                have hsub_d : HasDerivAt (fun y : ℝ => Real.pi / 4 - y) (-1) (Real.pi / 4 - z) := by
                  simpa using (hasDerivAt_const (Real.pi / 4 - z) (Real.pi / 4)).sub (hasDerivAt_id _)
                have hcd : HasDerivAt (fun y => coneWarp m (Real.pi / 4 - y))
                    (-deriv (coneWarp m) (Real.pi / 4 - (Real.pi / 4 - z))) (Real.pi / 4 - z) :=
                  (hc_at.hasDerivAt.comp (Real.pi / 4 - z) hsub_d).congr_deriv (mul_neg_one _)
                have hcd' : HasDerivAt (fun y => coneWarp m (Real.pi / 4 - y))
                    (-deriv (coneWarp m) z) (Real.pi / 4 - z) := by
                  rwa [show Real.pi / 4 - (Real.pi / 4 - z) = z by ring] at hcd
                exact (hsub_ev.symm.deriv_eq).trans hcd'.deriv
              linarith
          have hs_d2 : DifferentiableAt ℝ (deriv (fun y => Real.sqrt (h y))) ε := by
            have hs_ev : (fun y => deriv (fun w => Real.sqrt (h w)) y) =ᶠ[nhds ε]
                (fun y => deriv h y / (2 * Real.sqrt (h y))) :=
              Filter.Eventually.mono hIoo fun y hy => by
                have hDy : D y ≠ 0 := ne_of_gt (hD_pos y ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
                dsimp only
                rw [((hh_d y hDy).sqrt (ne_of_gt (hh_pos_on y hy))).deriv, (hh_d y hDy).deriv]
            exact (((hd2.differentiableAt).div
              (((hh_d ε hDε).sqrt (ne_of_gt (hh_pos_on ε hε))).differentiableAt.const_mul 2)
              (mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (hh_pos_on ε hε)))))).congr_of_eventuallyEq hs_ev
          have hsub_d : DifferentiableAt ℝ (fun z => -deriv (fun y => Real.sqrt (h y)) (Real.pi / 4 - z))
              (Real.pi / 4 - ε) := by
            have hs_at : DifferentiableAt ℝ (deriv (fun y => Real.sqrt (h y))) (Real.pi / 4 - (Real.pi / 4 - ε)) := by
              rwa [show Real.pi / 4 - (Real.pi / 4 - ε) = ε by ring]
            exact (hs_at.comp (Real.pi / 4 - ε)
              ((hasDerivAt_const (Real.pi / 4 - ε) (Real.pi / 4)).sub (hasDerivAt_id _)).differentiableAt).neg
          exact hsub_d.congr_of_eventuallyEq h1
        have hsub_d : HasDerivAt (fun y : ℝ => Real.pi / 4 - y) (-1) ε := by
          simpa using (hasDerivAt_const ε (Real.pi / 4)).sub (hasDerivAt_id ε)
        have hcomp := ((hdiff_d1.hasDerivAt.comp ε hsub_d).neg).congr_deriv (by ring)
        exact hcomp.deriv
      unfold linkCurv; rw [hwarp_eq ε hε, hderiv2_eq]
    rw [hchain, hlink_sqrt]
  have hmap : Filter.Tendsto (fun φ : ℝ => Real.pi / 4 - φ)
      (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun φ : ℝ => Real.pi / 4 - φ) := continuous_const.sub continuous_id
      simpa using (hc.continuousAt (x := Real.pi / 4)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with φ hφ; exact sub_pos.mpr (Set.mem_Iio.mp hφ)
  have hmain : Filter.Tendsto (linkCurv (coneWarp m))
      (nhdsWithin (Real.pi / 4) (Set.Iio (Real.pi / 4))) (nhds (L ^ 2)) := by
    refine (hK_lim.comp hmap).congr' ?_
    have hpos_mem : Set.Ioi (0 : ℝ) ∈ nhds (Real.pi / 4) :=
      Ioi_mem_nhds (by linarith [Real.pi_pos])
    filter_upwards [inter_mem_nhdsWithin (Set.Iio (Real.pi / 4)) hpos_mem] with φ hφ
    have hφ_lt : φ < Real.pi / 4 := Set.mem_Iio.mp hφ.1
    have hφ_pos : 0 < φ := Set.mem_Ioi.mp hφ.2
    have h1 := hK_eq_eps (Real.pi / 4 - φ) ⟨sub_pos.mpr hφ_lt, by linarith⟩
    simpa [Function.comp_def, show Real.pi / 4 - (Real.pi / 4 - φ) = φ by ring] using h1.symm
  refine ⟨hmain, fun _ => ?_⟩
  have hrat := (hmain.sub (tendsto_const_nhds (x := (1 : ℝ)))).div_const ((2 : ℝ) - 1)
  rw [show (L ^ 2 - 1) / ((2 : ℝ) - 1) = L ^ 2 - 1 by ring] at hrat
  exact hrat

/-! ### 2. Scalar-Inverse Riemann Formula & Orthogonal Coordinate Covariance -/

private def e22BasisVec {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

private lemma e22_update_eq_add_smul {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    Function.update x i t = x + (t - x i) • e22BasisVec i := by
  ext j; by_cases h : j = i
  · subst h; simp [e22BasisVec]
  · simp [e22BasisVec, Function.update_of_ne h, Pi.single_eq_of_ne h]

private lemma e22_line_cont {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t : ℝ => Function.update x i t) := by
  rw [show (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e22BasisVec i from
    funext (e22_update_eq_add_smul x i)]
  exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

private lemma e22_line_eventually {n : ℕ} {P : (Fin n → ℝ) → Prop} {x : Fin n → ℝ} (i : Fin n)
    (hP : ∀ᶠ y in nhds x, P y) :
    ∀ᶠ t in nhds (x i), P (Function.update x i t) :=
  ((e22_line_cont x i).continuousAt (x := x i)).tendsto.eventually
    (by rwa [Function.update_eq_self])

private lemma e22_line_hasDerivAt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (e22BasisVec i) (x i) := by
  rw [show (fun t : ℝ => Function.update x i t) = fun t => x + (t - x i) • e22BasisVec i from
    funext (e22_update_eq_add_smul x i)]
  have h1 : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) := by
    simpa using (hasDerivAt_id (x i)).sub_const (x i)
  simpa using (h1.smul_const (e22BasisVec i)).const_add x

private lemma e22_partDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    partDeriv i f x = fderiv ℝ f x (e22BasisVec i) := by
  unfold partDeriv
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) (e22_line_hasDerivAt x i)).deriv

private lemma e22_line_hasDerivAt_f {n : ℕ} {f : (Fin n → ℝ) → ℝ} (i : Fin n) {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (partDeriv i f x) (x i) := by
  rw [e22_partDeriv_eq_fderiv i hf]
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact hfd.comp_hasDerivAt (x i) (e22_line_hasDerivAt x i)

private lemma e22_partDeriv_diff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (i : Fin n) (hf : ContDiffAt ℝ 2 f x₀) :
    DifferentiableAt ℝ (partDeriv i f) x₀ := by
  have hdiff_ev : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : partDeriv i f =ᶠ[nhds x₀]
      (fun y => (ContinuousLinearMap.apply ℝ ℝ (e22BasisVec i)) (fderiv ℝ f y)) :=
    hdiff_ev.mono fun y hy => e22_partDeriv_eq_fderiv i hy
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (e22BasisVec i)).hasFDerivAt.comp x₀
    hfd_diff.hasFDerivAt).differentiableAt
  exact hcomp.congr_of_eventuallyEq hev

/-- **Scalar-Inverse Normal-Frame Riemann Formula**:
Whenever `g` and `gInv` are `C²` at `x₀`, mutually inverse near `x₀`, and `g x₀ = s⁻¹ • 1`,
`gInv x₀ = s • 1` (`s ≠ 0`), computes exact `∂_i g(x₀)`, `∂_i ∂_j g(x₀)`, `Γ^k_{ij}(x₀)`,
and `R_{ijkl}(x₀)` purely from `s`, `∂_i gInv(x₀)`, and `∂_i ∂_j gInv(x₀)`. -/
theorem riemannDown_of_scalar_inv {n : ℕ}
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x₀ : Fin n → ℝ} {s : ℝ}
    (hs : s ≠ 0)
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x₀)
    (hK_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => gInv y a b) x₀)
    (hinv_ev : ∀ᶠ y in nhds x₀, g y * gInv y = 1 ∧ gInv y * g y = 1)
    (hg0 : g x₀ = s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hK0 : gInv x₀ = s • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let d1g : Fin n → Fin n → Fin n → ℝ := fun i r q =>
      -(s⁻¹ ^ 2) * partDeriv i (fun y => gInv y r q) x₀
    let d2g : Fin n → Fin n → Fin n → Fin n → ℝ := fun i j r q =>
      -(s⁻¹ ^ 2) * partDeriv i (partDeriv j (fun y => gInv y r q)) x₀ +
      s⁻¹ ^ 3 * ∑ p : Fin n,
        (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
         partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)
    let Gam : Fin n → Fin n → Fin n → ℝ := fun k i j =>
      (1 / 2 : ℝ) * s * (d1g i j k + d1g j i k - d1g k i j)
    (∀ i r q, partDeriv i (fun y => g y r q) x₀ = d1g i r q) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q) ∧
    (∀ k i j, christoffel g gInv k i j x₀ = Gam k i j) ∧
    (∀ i j k l,
      riemannDown g gInv i j k l x₀ =
        (1 / 2 : ℝ) * (d2g i j k l + d2g i k j l - d2g i l j k -
          d2g j i k l - d2g j k i l + d2g j l i k) +
        (1 / 2 : ℝ) * s⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) +
        s⁻¹ * ∑ p : Fin n, (Gam p j k * Gam l i p - Gam p i k * Gam l j p)) := by
  intro d1g d2g Gam
  have hg0_ent : ∀ r q, g x₀ r q = if r = q then s⁻¹ else 0 := by
    intro r q; rw [hg0]; simp [Matrix.one_apply]
  have hK0_ent : ∀ r q, gInv x₀ r q = if r = q then s else 0 := by
    intro r q; rw [hK0]; simp [Matrix.one_apply]
  have hg_ev : ∀ r q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => g z r q) y := fun r q =>
    ((hg_c2 r q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hK_ev : ∀ r q, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => gInv z r q) y := fun r q =>
    ((hK_c2 r q).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_prod_ev' : ∀ (j r q : Fin n), ∀ᶠ y in nhds x₀,
      ∑ p : Fin n, (partDeriv j (fun z => g z r p) y * gInv y p q +
        g y r p * partDeriv j (fun z => gInv z p q) y) = 0 := by
    intro j r q
    have hall : ∀ᶠ y in nhds x₀, ∀ a b : Fin n,
        DifferentiableAt ℝ (fun z => g z a b) y ∧ DifferentiableAt ℝ (fun z => gInv z a b) y :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        (hg_ev a b).and (hK_ev a b)
    have hinv_nhds : ∀ᶠ y in nhds x₀, ∀ᶠ z in nhds y, g z * gInv z = 1 ∧ gInv z * g z = 1 :=
      eventually_eventually_nhds.mpr hinv_ev
    filter_upwards [hall, hinv_nhds] with y hy hiy
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (e22_line_hasDerivAt_f j (hy r p).1).mul (e22_line_hasDerivAt_f j (hy p q).2)
    have hconst : (fun t => ∑ p : Fin n, g (Function.update y j t) r p *
        gInv (Function.update y j t) p q) =ᶠ[nhds (y j)] fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) r q :=
      Filter.Eventually.mono (e22_line_eventually j hiy) fun t ht => by
        simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r q) ht.1
    simpa [Function.update_eq_self] using
      (hsum.congr_of_eventuallyEq (hconst.mono fun t ht => ht.symm)).unique
        (hasDerivAt_const (y j) ((1 : Matrix (Fin n) (Fin n) ℝ) r q))
  have hd1 : ∀ j r q, partDeriv j (fun y => g y r q) x₀ = d1g j r q := by
    intro j r q
    have h0 := (hd1_prod_ev' j r q).self_of_nhds
    simp only [hK0_ent, hg0_ent, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    dsimp only [d1g]; field_simp [hs] at h0 ⊢; linarith
  have hd2 : ∀ i j r q, partDeriv i (partDeriv j (fun y => g y r q)) x₀ = d2g i j r q := by
    intro i j r q
    have hterm : ∀ p : Fin n,
        HasDerivAt (fun t =>
            partDeriv j (fun z => g z r p) (Function.update x₀ i t) * gInv (Function.update x₀ i t) p q +
            g (Function.update x₀ i t) r p * partDeriv j (fun z => gInv z p q) (Function.update x₀ i t))
          (partDeriv i (partDeriv j (fun z => g z r p)) x₀ * gInv x₀ p q +
           partDeriv j (fun z => g z r p) x₀ * partDeriv i (fun z => gInv z p q) x₀ +
           (partDeriv i (fun z => g z r p) x₀ * partDeriv j (fun z => gInv z p q) x₀ +
            g x₀ r p * partDeriv i (partDeriv j (fun z => gInv z p q)) x₀)) (x₀ i) := fun p => by
      have ha := ((e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hg_c2 r p))).mul
        (e22_line_hasDerivAt_f i ((hK_c2 p q).differentiableAt (by norm_num))))
      have hb := ((e22_line_hasDerivAt_f i ((hg_c2 r p).differentiableAt (by norm_num))).mul
        (e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hK_c2 p q))))
      simpa [Function.update_eq_self] using ha.add hb
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hterm p
    have hline0 : (fun t => ∑ p : Fin n,
        (partDeriv j (fun z => g z r p) (Function.update x₀ i t) * gInv (Function.update x₀ i t) p q +
         g (Function.update x₀ i t) r p * partDeriv j (fun z => gInv z p q) (Function.update x₀ i t)))
        =ᶠ[nhds (x₀ i)] fun _ => (0 : ℝ) := e22_line_eventually i (hd1_prod_ev' j r q)
    have h0 := (hsum.congr_of_eventuallyEq (hline0.mono fun t ht => by
      simpa [Finset.sum_apply] using ht.symm)).unique (hasDerivAt_const (x₀ i) 0)
    simp only [hK0_ent, hg0_ent, hd1, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    have hsum_eq : ∑ p : Fin n,
          d1g j r p * partDeriv i (fun z => gInv z p q) x₀ +
        ∑ p : Fin n,
          d1g i r p * partDeriv j (fun z => gInv z p q) x₀ =
        -(s⁻¹ ^ 2) * ∑ p : Fin n,
          (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
           partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [d1g]; ring
    have h0' : partDeriv i (partDeriv j (fun z => g z r q)) x₀ * s +
        (-(s⁻¹ ^ 2) * ∑ p : Fin n,
          (partDeriv i (fun y => gInv y r p) x₀ * partDeriv j (fun y => gInv y p q) x₀ +
           partDeriv j (fun y => gInv y r p) x₀ * partDeriv i (fun y => gInv y p q) x₀)) +
        s⁻¹ * partDeriv i (partDeriv j (fun z => gInv z r q)) x₀ = 0 := by
      linarith [h0, hsum_eq]
    dsimp only [d2g]; field_simp [hs] at h0' ⊢; linarith
  have hGam0 : ∀ k i j, christoffel g gInv k i j x₀ = Gam k i j := fun k i j => by
    unfold christoffel; simp only [hK0_ent, hd1, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Gam]; ring
  have hpd_Gam : ∀ i p j k,
      partDeriv i (christoffel g gInv p j k) x₀ =
        (1 / 2 : ℝ) * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y p q) x₀ * (d1g j k q + d1g k j q - d1g q j k)) +
        (1 / 2 : ℝ) * s * (d2g i j k p + d2g i k j p - d2g i p j k) := by
    intro i p j k
    have hterm : ∀ q : Fin n,
        HasDerivAt (fun t => gInv (Function.update x₀ i t) p q *
            (partDeriv j (fun y => g y k q) (Function.update x₀ i t) +
             partDeriv k (fun y => g y j q) (Function.update x₀ i t) -
             partDeriv q (fun y => g y j k) (Function.update x₀ i t)))
          (partDeriv i (fun y => gInv y p q) x₀ * (d1g j k q + d1g k j q - d1g q j k) +
           gInv x₀ p q * (d2g i j k q + d2g i k j q - d2g i q j k)) (x₀ i) := fun q => by
      have h1 := e22_line_hasDerivAt_f i ((hK_c2 p q).differentiableAt (by norm_num))
      have h2 := ((e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hg_c2 k q))).add
        (e22_line_hasDerivAt_f i (e22_partDeriv_diff k (hg_c2 j q)))).sub
        (e22_line_hasDerivAt_f i (e22_partDeriv_diff q (hg_c2 j k)))
      simpa [Function.update_eq_self, hd1, hd2] using h1.mul h2
    have hsum := ((HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hterm q).const_mul (1 / 2 : ℝ)).deriv
    change deriv (fun t => (1 / 2 : ℝ) * ∑ q : Fin n,
      gInv (Function.update x₀ i t) p q * _) (x₀ i) = _
    rw [hsum]
    simp only [Finset.sum_add_distrib, hK0_ent, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨hd1, hd2, hGam0, fun i j k l => ?_⟩
  unfold riemannDown riemannUp
  simp only [hg0_ent, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    hpd_Gam, hGam0]
  have hc : ∀ x : ℝ, s⁻¹ * ((1 / 2 : ℝ) * s * x) = (1 / 2 : ℝ) * x := fun x => by
    field_simp [hs]
  have hsum_q :
      s⁻¹ * ((1 / 2 : ℝ) * ∑ q : Fin n,
          partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k)) -
      s⁻¹ * ((1 / 2 : ℝ) * ∑ q : Fin n,
          partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) =
      (1 / 2 : ℝ) * s⁻¹ * ∑ q : Fin n,
          (partDeriv i (fun y => gInv y l q) x₀ * (d1g j k q + d1g k j q - d1g q j k) -
           partDeriv j (fun y => gInv y l q) x₀ * (d1g i k q + d1g k i q - d1g q i k)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [mul_add, mul_sub, mul_add, mul_add, hc, hc, ← hsum_q]
  ring

private lemma e22_partDeriv_comp_mat {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (Q.mulVec x)) (i : Fin n) :
    partDeriv i (fun y => f (Q.mulVec y)) x =
      ∑ a : Fin n, Q a i * partDeriv a f (Q.mulVec x) := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecLin Q).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y => f (L y)) ((fderiv ℝ f (L x)).comp L) x :=
    hf.hasFDerivAt.comp x L.hasFDerivAt
  change partDeriv i (fun y => f (L y)) x = _
  rw [e22_partDeriv_eq_fderiv i hcomp.differentiableAt, hcomp.fderiv]
  have hLe : L (e22BasisVec i) = ∑ a : Fin n, Q a i • e22BasisVec a := by
    ext a
    simp [L, e22BasisVec, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  change (fderiv ℝ f (L x)) (L (e22BasisVec i)) = _
  rw [hLe, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  change Q a i * fderiv ℝ f (Q.mulVec x) (e22BasisVec a) = _
  rw [← e22_partDeriv_eq_fderiv a hf]

private lemma e22_riemannDown_comp_orth {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQsym : Qᵀ = Q) (hQsq : Q * Q = 1)
    {g gInv : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (Q.mulVec x))
    (hK_diff : ∀ a b, DifferentiableAt ℝ (fun y => gInv y a b) (Q.mulVec x))
    (i j k l : Fin n) :
    let gT : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => Q * g (Q.mulVec y) * Q
    let KT : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => Q * gInv (Q.mulVec y) * Q
    riemannDown gT KT i j k l x =
      riemannDownForm g gInv (Q.mulVec (Pi.single i 1)) (Q.mulVec (Pi.single j 1))
        (Q.mulVec (Pi.single k 1)) (Q.mulVec (Pi.single l 1)) (Q.mulVec x) := by
  intro gT KT
  have hQ_orth : ∀ u v : Fin n, ∑ a : Fin n, Q u a * Q a v = if u = v then 1 else 0 := fun u v => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M u v) hQsq
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hQ_entry : ∀ u v : Fin n, Q u v = Q v u := fun u v => by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M v u) hQsym
    simpa [Matrix.transpose_apply] using this
  have hQ_vec : ∀ (u a : Fin n), Q.mulVec (Pi.single u 1) a = Q a u := fun u a => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hgT_ent : ∀ y a b, gT y a b = ∑ p : Fin n, ∑ q : Fin n, Q a p * g (Q.mulVec y) p q * Q q b :=
    fun y a b => by simp only [gT, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hKT_ent : ∀ y a b, KT y a b = ∑ p : Fin n, ∑ q : Fin n, Q a p * gInv (Q.mulVec y) p q * Q q b :=
    fun y a b => by simp only [KT, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hL_cont : Continuous (fun y : Fin n → ℝ => Q.mulVec y) :=
    (Matrix.mulVecLin Q).toContinuousLinearMap.continuous
  have hg_ev : ∀ᶠ y in nhds x, ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (Q.mulVec y) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hL_cont.continuousAt.tendsto.eventually ((hg_c2 a b).eventually (by norm_num))).mono
        fun y hy => hy.differentiableAt (by norm_num)
  have hGam_ev : ∀ᶠ y in nhds x, ∀ r u v : Fin n,
      christoffel gT KT r u v y =
        ∑ p : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          Q r p * Q a u * Q b v * christoffel g gInv p a b (Q.mulVec y) := by
    filter_upwards [hg_ev] with y hy r u v
    have hpd_gT : ∀ c d e : Fin n,
        partDeriv c (fun z => gT z d e) y =
          ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n,
            Q α c * Q d β * Q γ e * partDeriv α (fun z => g z β γ) (Q.mulVec y) := fun c d e => by
      rw [show (fun z => gT z d e) = fun z => ∑ p, ∑ q, Q d p * g (Q.mulVec z) p q * Q q e from
        funext fun z => hgT_ent z d e]
      have hlin : partDeriv c (fun z => ∑ p, ∑ q, Q d p * g (Q.mulVec z) p q * Q q e) y =
          ∑ p, ∑ q, Q d p * Q q e * partDeriv c (fun z => g (Q.mulVec z) p q) y := by
        let L := (Matrix.mulVecLin Q).toContinuousLinearMap
        have ht : ∀ p q, HasDerivAt (fun t => Q d p * g (Q.mulVec (Function.update y c t)) p q * Q q e)
            (Q d p * Q q e * partDeriv c (fun z => g (Q.mulVec z) p q) y) (y c) := fun p q => by
          have hd := e22_line_hasDerivAt_f c (f := fun z => g (Q.mulVec z) p q)
            ((hy p q).comp y L.differentiableAt)
          exact ((hd.const_mul (Q d p)).mul_const (Q q e)).congr_deriv (by ring)
        exact (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ht p q).deriv
      rw [hlin]
      simp_rw [e22_partDeriv_comp_mat (hy _ _), Finset.mul_sum]
      calc ∑ p, ∑ q, ∑ α, Q d p * Q q e * (Q α c * partDeriv α (fun z => g z p q) (Q.mulVec y))
          = ∑ p, ∑ α, ∑ q, Q d p * Q q e * (Q α c * partDeriv α (fun z => g z p q) (Q.mulVec y)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ α, ∑ p, ∑ q, Q d p * Q q e * (Q α c * partDeriv α (fun z => g z p q) (Q.mulVec y)) :=
              Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ γ, Q α c * Q d β * Q γ e * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
    unfold christoffel
    simp_rw [hpd_gT, hKT_ent]
    have hcontract : ∀ F : Fin n → ℝ,
        ∑ w : Fin n, (∑ p, ∑ q, Q r p * gInv (Q.mulVec y) p q * Q q w) *
          (∑ γ, Q γ w * F γ) = ∑ p, ∑ q, Q r p * gInv (Q.mulVec y) p q * F q := fun F => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ w, ∑ p, ∑ q, ∑ γ, Q r p * gInv (Q.mulVec y) p q * Q q w * (Q γ w * F γ)
          = ∑ p, ∑ w, ∑ q, ∑ γ, Q r p * gInv (Q.mulVec y) p q * Q q w * (Q γ w * F γ) :=
              Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ w, ∑ γ, Q r p * gInv (Q.mulVec y) p q * Q q w * (Q γ w * F γ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ γ, ∑ w, Q r p * gInv (Q.mulVec y) p q * Q q w * (Q γ w * F γ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ γ, Q r p * gInv (Q.mulVec y) p q * F γ * (∑ w, Q q w * Q w γ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun γ _ => by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun w _ => by rw [hQ_entry γ w]; ring
        _ = ∑ p, ∑ q, Q r p * gInv (Q.mulVec y) p q * F q := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              simp [hQ_orth]
    have hinner : ∀ w,
        (∑ α, ∑ β, ∑ γ, Q α u * Q v β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y)) +
        (∑ α, ∑ β, ∑ γ, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y)) -
        (∑ α, ∑ β, ∑ γ, Q α w * Q u β * Q γ v * partDeriv α (fun z => g z β γ) (Q.mulVec y)) =
        ∑ γ, Q γ w * (∑ α, ∑ β, Q α u * Q β v *
          (partDeriv α (fun z => g z β γ) (Q.mulVec y) +
           partDeriv β (fun z => g z α γ) (Q.mulVec y) -
           partDeriv γ (fun z => g z α β) (Q.mulVec y))) := fun w => by
      simp_rw [Finset.mul_sum, mul_sub, mul_add]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ α, ∑ β, ∑ γ, Q α u * Q v β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) =
          ∑ γ, ∑ α, ∑ β, Q γ w * (Q α u * Q β v * partDeriv α (fun z => g z β γ) (Q.mulVec y)) := by
        calc ∑ α, ∑ β, ∑ γ, Q α u * Q v β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y)
            = ∑ α, ∑ γ, ∑ β, Q α u * Q v β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ γ, ∑ α, ∑ β, Q α u * Q v β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun β _ => by rw [hQ_entry v β]; ring
      have hs2 : ∑ α, ∑ β, ∑ γ, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) =
          ∑ γ, ∑ α, ∑ β, Q γ w * (Q α u * Q β v * partDeriv β (fun z => g z α γ) (Q.mulVec y)) := by
        calc ∑ α, ∑ β, ∑ γ, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y)
            = ∑ β, ∑ α, ∑ γ, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
                Finset.sum_comm
          _ = ∑ β, ∑ γ, ∑ α, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ γ, ∑ β, ∑ α, Q α v * Q u β * Q γ w * partDeriv α (fun z => g z β γ) (Q.mulVec y) :=
                Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun α _ =>
                Finset.sum_congr rfl fun β _ => by rw [hQ_entry u α]; ring
      have hs3 : ∑ α, ∑ β, ∑ γ, Q α w * Q u β * Q γ v * partDeriv α (fun z => g z β γ) (Q.mulVec y) =
          ∑ γ, ∑ α, ∑ β, Q γ w * (Q α u * Q β v * partDeriv γ (fun z => g z α β) (Q.mulVec y)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun _ _ => by rw [hQ_entry u α]; ring
      rw [hs1, hs2, hs3]
    simp_rw [hinner]
    rw [hcontract]
    have hswap4 : ∀ F : Fin n → Fin n → Fin n → Fin n → ℝ,
        ∑ p, ∑ q, ∑ α, ∑ β, F p q α β = ∑ p, ∑ α, ∑ β, ∑ q, F p q α β := fun F =>
      Finset.sum_congr rfl fun p _ => by
        calc ∑ q, ∑ α, ∑ β, F p q α β
            = ∑ α, ∑ q, ∑ β, F p q α β := Finset.sum_comm
          _ = ∑ α, ∑ β, ∑ q, F p q α β := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [Finset.mul_sum]
    rw [hswap4]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun q _ => by ring
  have hGam_diff : ∀ p a b, DifferentiableAt ℝ (christoffel g gInv p a b) (Q.mulVec x) := by
    intro p a b
    unfold christoffel
    exact (DifferentiableAt.fun_sum fun q _ =>
      (hK_diff p q).mul (((e22_partDeriv_diff a (hg_c2 b q)).add
        (e22_partDeriv_diff b (hg_c2 a q))).sub (e22_partDeriv_diff q (hg_c2 a b)))).const_mul _
  have hpd_GamT : ∀ c r u v,
      partDeriv c (christoffel gT KT r u v) x =
        ∑ δ, ∑ p, ∑ a, ∑ b,
          Q δ c * Q r p * Q a u * Q b v * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x) := by
    intro c r u v
    let L := (Matrix.mulVecLin Q).toContinuousLinearMap
    have hline_ev : (fun t => christoffel gT KT r u v (Function.update x c t)) =ᶠ[nhds (x c)]
        (fun t => ∑ p, ∑ a, ∑ b, Q r p * Q a u * Q b v *
          christoffel g gInv p a b (Q.mulVec (Function.update x c t))) :=
      e22_line_eventually c (hGam_ev.mono fun y hy => hy r u v)
    unfold partDeriv; rw [hline_ev.deriv_eq]
    have ht : ∀ p a b, HasDerivAt
        (fun t => Q r p * Q a u * Q b v * christoffel g gInv p a b (Q.mulVec (Function.update x c t)))
        (Q r p * Q a u * Q b v * partDeriv c (fun z => christoffel g gInv p a b (Q.mulVec z)) x) (x c) :=
      fun p a b => (e22_line_hasDerivAt_f c ((hGam_diff p a b).comp x L.differentiableAt)).const_mul _
    rw [(HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun a _ =>
      HasDerivAt.fun_sum fun b _ => ht p a b).deriv]
    simp_rw [e22_partDeriv_comp_mat (hGam_diff _ _ _), Finset.mul_sum]
    calc ∑ p, ∑ a, ∑ b, ∑ δ, Q r p * Q a u * Q b v * (Q δ c * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x))
        = ∑ p, ∑ a, ∑ δ, ∑ b, Q r p * Q a u * Q b v * (Q δ c * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p, ∑ δ, ∑ a, ∑ b, Q r p * Q a u * Q b v * (Q δ c * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ δ, ∑ p, ∑ a, ∑ b, Q r p * Q a u * Q b v * (Q δ c * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x)) :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              ((fun _ _ _ _ _ => by ring) : ∀ a₁ b₁ c₁ d₁ e₁ : ℝ, b₁ * c₁ * d₁ * (a₁ * e₁) = a₁ * b₁ * c₁ * d₁ * e₁) _ _ _ _ _
  have hGam0 : ∀ r u v, christoffel gT KT r u v x =
      ∑ p, ∑ a, ∑ b, Q r p * Q a u * Q b v * christoffel g gInv p a b (Q.mulVec x) :=
    hGam_ev.self_of_nhds
  -- Combine into `riemannDown`
  have hRup : ∀ r, riemannUp gT KT r i j k x =
      ∑ p, ∑ α, ∑ β, ∑ γ,
        Q r p * Q α i * Q β j * Q γ k * riemannUp g gInv p α β γ (Q.mulVec x) := by
    intro r; unfold riemannUp
    rw [hpd_GamT i r j k, hpd_GamT j r i k]
    simp_rw [hGam0]
    have hq_term : ∀ (u v : Fin n),
        ∑ s, (∑ p1, ∑ a1, ∑ b1, Q s p1 * Q a1 v * Q b1 k * christoffel g gInv p1 a1 b1 (Q.mulVec x)) *
             (∑ p2, ∑ a2, ∑ b2, Q r p2 * Q a2 u * Q b2 s * christoffel g gInv p2 a2 b2 (Q.mulVec x)) =
        ∑ p, ∑ α, ∑ β, ∑ γ, Q r p * Q α u * Q β v * Q γ k *
          ∑ s, christoffel g gInv s β γ (Q.mulVec x) * christoffel g gInv p α s (Q.mulVec x) := by
      intro u v
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      -- contract `∑ s, Q s p1 * Q b2 s = δ_{p1, b2}`
      have hre : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
          ∑ s, ∑ p1, ∑ a1, ∑ b1, ∑ p2, ∑ a2, ∑ b2, f s p1 a1 b1 p2 a2 b2 =
          ∑ p2, ∑ a2, ∑ a1, ∑ b1, ∑ p1, ∑ b2, ∑ s, f s p1 a1 b1 p2 a2 b2 := by
        intro f; simp only [Finset.sum_sigma']
        refine Finset.sum_equiv (Equiv.mk
          (fun x => ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.1, x.2.2.2.1, x.2.1, x.2.2.2.2.2.2, x.1⟩)
          (fun x => ⟨x.2.2.2.2.2.2, x.2.2.2.2.1, x.2.2.1, x.2.2.2.1, x.1, x.2.1, x.2.2.2.2.2.1⟩)
          (fun _ => rfl) (fun _ => rfl)) (fun _ => by simp) (fun _ _ => rfl)
      rw [hre]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
      refine Finset.sum_congr rfl fun p1 _ => ?_
      have hs_eq : ∑ b2, ∑ s,
          (Q s p1 * Q β v * Q γ k * christoffel g gInv p1 β γ (Q.mulVec x)) *
          (Q r p * Q α u * Q b2 s * christoffel g gInv p α b2 (Q.mulVec x)) =
          Q r p * Q α u * Q β v * Q γ k *
          (christoffel g gInv p1 β γ (Q.mulVec x) * christoffel g gInv p α p1 (Q.mulVec x)) := by
        have h1 : ∀ b2, ∑ s,
            (Q s p1 * Q β v * Q γ k * christoffel g gInv p1 β γ (Q.mulVec x)) *
            (Q r p * Q α u * Q b2 s * christoffel g gInv p α b2 (Q.mulVec x)) =
            (Q r p * Q α u * Q β v * Q γ k *
              (christoffel g gInv p1 β γ (Q.mulVec x) * christoffel g gInv p α b2 (Q.mulVec x))) *
            (∑ s, Q b2 s * Q s p1) := fun b2 => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp only [h1, hQ_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      exact hs_eq
    simp_rw [Finset.sum_sub_distrib, hq_term i j, hq_term j i]
    have hsw2 : ∑ δ, ∑ p, ∑ a, ∑ b,
        Q δ j * Q r p * Q a i * Q b k * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x) =
        ∑ p, ∑ α, ∑ β, ∑ γ,
        Q r p * Q α i * Q β j * Q γ k * partDeriv β (christoffel g gInv p α γ) (Q.mulVec x) := by
      simp only [Finset.sum_sigma']
      refine Finset.sum_equiv (Equiv.mk
        (fun x => ⟨x.2.1, x.2.2.1, x.1, x.2.2.2⟩) (fun x => ⟨x.2.2.1, x.1, x.2.1, x.2.2.2⟩)
        (fun _ => rfl) (fun _ => rfl)) (fun _ => by simp) (fun _ _ => by
          exact ((fun _ _ _ _ _ => by ring) : ∀ a₁ b₁ c₁ d₁ e₁ : ℝ, c₁ * a₁ * b₁ * d₁ * e₁ = a₁ * b₁ * c₁ * d₁ * e₁) _ _ _ _ _)
    have hsw1 : ∑ δ, ∑ p, ∑ a, ∑ b,
        Q δ i * Q r p * Q a j * Q b k * partDeriv δ (christoffel g gInv p a b) (Q.mulVec x) =
        ∑ p, ∑ α, ∑ β, ∑ γ,
        Q r p * Q α i * Q β j * Q γ k * partDeriv α (christoffel g gInv p β γ) (Q.mulVec x) := by
      simp only [Finset.sum_sigma']
      refine Finset.sum_equiv (Equiv.mk
        (fun x => ⟨x.2.1, x.1, x.2.2.1, x.2.2.2⟩) (fun x => ⟨x.2.1, x.1, x.2.2.1, x.2.2.2⟩)
        (fun _ => rfl) (fun _ => rfl)) (fun _ => by simp) (fun _ _ => by
          exact ((fun _ _ _ _ _ => by ring) : ∀ a₁ b₁ c₁ d₁ e₁ : ℝ, b₁ * a₁ * c₁ * d₁ * e₁ = a₁ * b₁ * c₁ * d₁ * e₁) _ _ _ _ _)
    have hsw3 : ∑ p, ∑ α, ∑ β, ∑ γ,
        Q r p * Q α j * Q β i * Q γ k *
          ∑ s, christoffel g gInv s β γ (Q.mulVec x) * christoffel g gInv p α s (Q.mulVec x) =
        ∑ p, ∑ α, ∑ β, ∑ γ,
        Q r p * Q α i * Q β j * Q γ k *
          ∑ s, christoffel g gInv s α γ (Q.mulVec x) * christoffel g gInv p β s (Q.mulVec x) := by
      simp only [Finset.sum_sigma']
      refine Finset.sum_equiv (Equiv.mk
        (fun x => ⟨x.1, x.2.2.1, x.2.1, x.2.2.2⟩) (fun x => ⟨x.1, x.2.2.1, x.2.1, x.2.2.2⟩)
        (fun _ => rfl) (fun _ => rfl)) (fun _ => by simp) (fun _ _ => by
          exact ((fun _ _ _ _ _ => by ring) : ∀ a₁ b₁ c₁ d₁ e₁ : ℝ, a₁ * c₁ * b₁ * d₁ * e₁ = a₁ * b₁ * c₁ * d₁ * e₁) _ _ _ _ _)
    rw [hsw1, hsw2, hsw3]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => by
        rw [Finset.sum_sub_distrib]
        exact ((fun _ _ _ _ _ => by ring) : ∀ q₁ a₁ b₁ c₁ d₁ : ℝ, q₁ * a₁ - q₁ * b₁ + (q₁ * c₁ - q₁ * d₁) = q₁ * (a₁ - b₁ + (c₁ - d₁))) _ _ _ _ _
  unfold riemannDown riemannDownForm
  simp_rw [hgT_ent, hRup, hQ_vec, Finset.sum_mul, Finset.mul_sum]
  have hre2 : ∀ (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      ∑ r, ∑ p1, ∑ q1, ∑ p2, ∑ α, ∑ β, ∑ γ, f r p1 q1 p2 α β γ =
      ∑ α, ∑ β, ∑ γ, ∑ p1, ∑ q1, ∑ p2, ∑ r, f r p1 q1 p2 α β γ := by
    intro f; simp only [Finset.sum_sigma']
    refine Finset.sum_equiv (Equiv.mk
      (fun x => ⟨x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.1⟩)
      (fun x => ⟨x.2.2.2.2.2.2, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.1, x.2.1, x.2.2.1⟩)
      (fun _ => rfl) (fun _ => rfl)) (fun _ => by simp) (fun _ _ => rfl)
  rw [hre2]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun p1 _ => ?_
  have hsum_r : ∀ q1 p2, ∑ r,
      Q l p1 * g (Q.mulVec x) p1 q1 * Q q1 r *
        (Q r p2 * Q α i * Q β j * Q γ k * riemannUp g gInv p2 α β γ (Q.mulVec x)) =
      (Q α i * Q β j * Q γ k * Q l p1 *
        (g (Q.mulVec x) p1 q1 * riemannUp g gInv p2 α β γ (Q.mulVec x))) *
      (∑ r, Q q1 r * Q r p2) := fun q1 p2 => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
  simp only [hsum_r, hQ_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [hQ_entry l p1, riemannDown, Finset.mul_sum]

/-! ### 3. Orthonormal Trace/Gap/Rotation Basis & Global Diagonal Flatness -/

/-- Symmetric orthogonal reflection mapping `(t, u, v) ↦ ((t+u)/√2, (t-u)/√2, v)`. -/
noncomputable def orthoMatQ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0],
              ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0],
              ![0, 0, 1]]

lemma orthoMatQ_symm_and_sq : orthoMatQᵀ = orthoMatQ ∧ orthoMatQ * orthoMatQ = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [orthoMatQ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  all_goals field_simp [hs2]; nlinarith [hs2_sq]

/-- Unbalanced `L = 2` `Sym(2)` arcsinh NTK in orthonormal `(t, u, v)` coordinates. -/
noncomputable def arcsinhOrthoK (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthoMatQ * arcsinhK c (WithLp.toLp 2 (orthoMatQ.mulVec x)) * orthoMatQ

/-- Unbalanced `L = 2` `Sym(2)` arcsinh metric in orthonormal `(t, u, v)` coordinates. -/
noncomputable def arcsinhOrthoG (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthoMatQ * arcsinhG c (WithLp.toLp 2 (orthoMatQ.mulVec x)) * orthoMatQ

/-- Explicit `√2`-free Cayley-Hamilton formula for `A = 4 P² + c² I₂` in `(t, u, v)` coordinates. -/
noncomputable def orthoA (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * (x 0 + x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2, 4 * x 0 * x 2],
              ![4 * x 0 * x 2, 2 * (x 0 - x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2]]

/-- Exact `√2`-free PSD square root `M = √(orthoA c x)`. -/
noncomputable def orthoM (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  arcsinhM c (WithLp.toLp 2 (orthoMatQ.mulVec x))

private lemma e22_arcsinhK_entry {c : ℝ} (hc : 0 < c) (z : EuclideanSpace ℝ (Fin 3)) (r s : Fin 3) :
    let M := arcsinhM c z
    arcsinhK c z r s =
      match r.val, s.val with
      | 0, 0 => M 0 0 | 1, 1 => M 1 1
      | 0, 2 => M 0 1 / Real.sqrt 2 | 2, 0 => M 0 1 / Real.sqrt 2
      | 1, 2 => M 0 1 / Real.sqrt 2 | 2, 1 => M 0 1 / Real.sqrt 2
      | 2, 2 => (M 0 0 + M 1 1) / 2 | _, _ => 0 := by
  intro M
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hMsym : M 1 0 = M 0 1 := by
    have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 1 0) (arcsinhM_spec hc z).1.1
    simpa [Matrix.transpose_apply] using this
  change arcsinhFormN M (sym2Mat (stdE r)) (sym2Mat (stdE s)) = _
  have hE0 : sym2Mat (stdE (0 : Fin 3)) = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE1 : sym2Mat (stdE (1 : Fin 3)) = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
  have hE2 : sym2Mat (stdE (2 : Fin 3)) =
      Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE, one_div]
  have htrace : ∀ U V : Matrix (Fin 2) (Fin 2) ℝ,
      arcsinhFormN M U V = (2⁻¹ : ℝ) *
        (U 0 0 * (M 0 0 * V 0 0 + M 0 1 * V 1 0 + (V 0 0 * M 0 0 + V 0 1 * M 1 0)) +
         U 1 0 * (M 1 0 * V 0 0 + M 1 1 * V 1 0 + (V 1 0 * M 0 0 + V 1 1 * M 1 0)) +
         U 0 1 * (M 0 0 * V 0 1 + M 0 1 * V 1 1 + (V 0 0 * M 0 1 + V 0 1 * M 1 1)) +
         U 1 1 * (M 1 0 * V 0 1 + M 1 1 * V 1 1 + (V 1 0 * M 0 1 + V 1 1 * M 1 1))) := by
    intro U V
    unfold arcsinhFormN frobInnerN
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Fin.sum_univ_two]
    ring
  rw [htrace]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · change _ = M 0 0; rw [hE0]; simp [hMsym]; ring
  · change _ = 0; rw [hE0, hE1]; simp
  · change _ = M 0 1 / Real.sqrt 2; rw [hE0, hE2]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = 0; rw [hE1, hE0]; simp
  · change _ = M 1 1; rw [hE1]; simp [hMsym]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE1, hE2]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE2, hE0]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = M 0 1 / Real.sqrt 2; rw [hE2, hE1]; simp [hMsym]; field_simp [hs2]; ring
  · change _ = (M 0 0 + M 1 1) / 2; rw [hE2]; simp [hMsym]; field_simp [hs2]; rw [hs2_sq]; ring

private lemma e22_ortho_conj_sym2 (a00 a11 a01 : ℝ) :
    orthoMatQ * Matrix.of ![![a00, 0, a01 / Real.sqrt 2],
                            ![0, a11, a01 / Real.sqrt 2],
                            ![a01 / Real.sqrt 2, a01 / Real.sqrt 2, (a00 + a11) / 2]] * orthoMatQ =
    Matrix.of ![![(a00 + a11) / 2, (a00 - a11) / 2, a01],
                ![(a00 - a11) / 2, (a00 + a11) / 2, 0],
                ![a01, 0, (a00 + a11) / 2]] := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [orthoMatQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (field_simp [hs2]; try rw [hs2_sq]; ring)

lemma arcsinhOrthoK_eq_explicit {c : ℝ} (hc : 0 < c) (x : Fin 3 → ℝ) :
    let M := orthoM c x
    let k00 := (M 0 0 + M 1 1) / 2
    let k01 := (M 0 0 - M 1 1) / 2
    let k02 := M 0 1
    arcsinhOrthoK c x = Matrix.of ![![k00, k01, k02], ![k01, k00, 0], ![k02, 0, k00]] := by
  intro M k00 k01 k02
  have hK_mat : arcsinhK c (WithLp.toLp 2 (orthoMatQ.mulVec x)) =
      Matrix.of ![![M 0 0, 0, M 0 1 / Real.sqrt 2],
                  ![0, M 1 1, M 0 1 / Real.sqrt 2],
                  ![M 0 1 / Real.sqrt 2, M 0 1 / Real.sqrt 2, (M 0 0 + M 1 1) / 2]] := by
    ext r s; rw [e22_arcsinhK_entry hc]
    fin_cases r <;> fin_cases s <;> rfl
  unfold arcsinhOrthoK
  rw [hK_mat]
  exact e22_ortho_conj_sym2 (M 0 0) (M 1 1) (M 0 1)

private lemma e22_sym2Mat_sqShift2_ortho (c : ℝ) (x : Fin 3 → ℝ) :
    sym2Mat (sqShift2 c (WithLp.toLp 2 (orthoMatQ.mulVec x))) = orthoA c x := by
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [sym2Mat_sqShift2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orthoA, orthoMatQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sym2Mat] <;>
    (field_simp [hs2]; rw [hs2_sq]; ring)

private lemma e22_orthoM_c2_and_d1_d2 {c : ℝ} (hc : 0 < c) {x₀ : Fin 3 → ℝ}
    (h01 : x₀ 0 * x₀ 1 = 0) (h2 : x₀ 2 = 0) :
    let s := Real.sqrt (2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) + c ^ 2)
    (∀ a b, ContDiffAt ℝ 2 (fun y => orthoM c y a b) x₀) ∧
    orthoM c x₀ = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ i a b, partDeriv i (fun y => orthoM c y a b) x₀ =
      (2 * s)⁻¹ * partDeriv i (fun y => orthoA c y a b) x₀) ∧
    (∀ i j a b, partDeriv i (partDeriv j (fun y => orthoM c y a b)) x₀ =
      (2 * s)⁻¹ * (partDeriv i (partDeriv j (fun y => orthoA c y a b)) x₀ -
        ∑ p : Fin 2,
          (partDeriv i (fun y => orthoM c y a p) x₀ * partDeriv j (fun y => orthoM c y p b) x₀ +
           partDeriv j (fun y => orthoM c y a p) x₀ * partDeriv i (fun y => orthoM c y p b) x₀))) := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1), sq_pos_of_pos hc])
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) + c ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1), sq_pos_of_pos hc])
  set A00 : (Fin 3 → ℝ) → ℝ := fun y => 2 * (y 0 + y 1) ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A11 : (Fin 3 → ℝ) → ℝ := fun y => 2 * (y 0 - y 1) ^ 2 + 2 * y 2 ^ 2 + c ^ 2
  set A01 : (Fin 3 → ℝ) → ℝ := fun y => 4 * y 0 * y 2
  set detF : (Fin 3 → ℝ) → ℝ := fun y => A00 y * A11 y - A01 y ^ 2
  set trF : (Fin 3 → ℝ) → ℝ := fun y => A00 y + A11 y + 2 * Real.sqrt (detF y)
  have hA00_x0 : A00 x₀ = s ^ 2 := by dsimp only [A00]; rw [hs_sq, h2]; nlinarith [h01]
  have hA11_x0 : A11 x₀ = s ^ 2 := by dsimp only [A11]; rw [hs_sq, h2]; nlinarith [h01]
  have hA01_x0 : A01 x₀ = 0 := by dsimp only [A01]; rw [h2]; ring
  have hdet_pos : 0 < detF x₀ := by simp only [detF, hA00_x0, hA11_x0, hA01_x0]; nlinarith [sq_pos_of_pos hs_pos]
  have htr_pos : 0 < trF x₀ := by
    have hD0 : 0 ≤ Real.sqrt (s ^ 2 * s ^ 2 - 0 ^ 2) := Real.sqrt_nonneg _
    simp only [trF, hA00_x0, hA11_x0, detF, hA01_x0]; nlinarith [sq_pos_of_pos hs_pos]
  have hM_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => orthoM c y a b) x₀ := by
    have hp : ∀ i : Fin 3, ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => y i) x₀ := fun i =>
      (contDiff_apply ℝ ℝ i).contDiffAt
    have h00 : ContDiffAt ℝ 2 A00 x₀ :=
      ((contDiffAt_const.mul (((hp 0).add (hp 1)).pow 2)).add
        (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
    have h11 : ContDiffAt ℝ 2 A11 x₀ :=
      ((contDiffAt_const.mul (((hp 0).sub (hp 1)).pow 2)).add
        (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
    have h01c : ContDiffAt ℝ 2 A01 x₀ := (contDiffAt_const.mul (hp 0)).mul (hp 2)
    have hdet : ContDiffAt ℝ 2 detF x₀ := (h00.mul h11).sub (h01c.pow 2)
    have hD : ContDiffAt ℝ 2 (fun y => Real.sqrt (detF y)) x₀ :=
      (Real.contDiffAt_sqrt (ne_of_gt hdet_pos)).comp x₀ hdet
    have htr : ContDiffAt ℝ 2 trF x₀ := (h00.add h11).add (contDiffAt_const.mul hD)
    have hSinv : ContDiffAt ℝ 2 (fun y => (Real.sqrt (trF y))⁻¹) x₀ :=
      ((Real.contDiffAt_sqrt (ne_of_gt htr_pos)).comp x₀ htr).inv
        (ne_of_gt (Real.sqrt_pos.mpr htr_pos))
    have hCH : ∀ y, orthoM c y = (Real.sqrt (trF y))⁻¹ •
        (orthoA c y + Real.sqrt (detF y) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun y => by
      have h := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 (orthoMatQ.mulVec y))).2.2
      rw [e22_sym2Mat_sqShift2_ortho] at h; exact h
    intro a b; fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have : (fun y => orthoM c y 0 0) = fun y => (Real.sqrt (trF y))⁻¹ * (A00 y + Real.sqrt (detF y)) :=
        funext fun y => by rw [hCH y]; simp [orthoA, A00, Matrix.smul_apply]
      rw [this]; exact hSinv.mul (h00.add hD)
    · have : (fun y => orthoM c y 0 1) = fun y => (Real.sqrt (trF y))⁻¹ * A01 y :=
        funext fun y => by rw [hCH y]; simp [orthoA, A01, Matrix.smul_apply]
      rw [this]; exact hSinv.mul h01c
    · have : (fun y => orthoM c y 1 0) = fun y => (Real.sqrt (trF y))⁻¹ * A01 y :=
        funext fun y => by rw [hCH y]; simp [orthoA, A01, Matrix.smul_apply]
      rw [this]; exact hSinv.mul h01c
    · have : (fun y => orthoM c y 1 1) = fun y => (Real.sqrt (trF y))⁻¹ * (A11 y + Real.sqrt (detF y)) :=
        funext fun y => by rw [hCH y]; simp [orthoA, A11, Matrix.smul_apply]
      rw [this]; exact hSinv.mul (h11.add hD)
  have hM0 : orthoM c x₀ = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 (orthoMatQ.mulVec x₀))).2.2
    rw [e22_sym2Mat_sqShift2_ortho] at h
    have hA0 : orthoA c x₀ = Matrix.of ![![s ^ 2, 0], ![0, s ^ 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [orthoA, h2]
      · simpa [A00, h2] using hA00_x0
      · simpa [A11, h2] using hA11_x0
    change orthoM c x₀ = _ at h
    rw [h, hA0]
    have hD0 : Real.sqrt (s ^ 2 * s ^ 2 - 0 ^ 2) = s ^ 2 := by
      rw [show s ^ 2 * s ^ 2 - 0 ^ 2 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hS0 : Real.sqrt (s ^ 2 + s ^ 2 + 2 * s ^ 2) = 2 * s := by
      rw [show s ^ 2 + s ^ 2 + 2 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hD0, hS0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply] <;> field_simp [hs_ne] <;> ring
  have hM0_ent : ∀ a b : Fin 2, orthoM c x₀ a b = if a = b then s else 0 := by
    intro a b; rw [hM0]; simp [Matrix.one_apply]
  have hMsq : ∀ y, orthoM c y * orthoM c y = orthoA c y := fun y => by
    have h := (arcsinhM_spec hc (WithLp.toLp 2 (orthoMatQ.mulVec y))).2
    rw [← sym2Mat_sqShift2, e22_sym2Mat_sqShift2_ortho] at h
    exact h
  have hA_diff : ∀ y a b, DifferentiableAt ℝ (fun z => orthoA c z a b) y := by
    have hp : ∀ y (i : Fin 3), DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z i) y := fun y i =>
      differentiableAt_apply i y
    intro y a b; fin_cases a <;> fin_cases b <;> dsimp only [orthoA, Matrix.of_apply]
    · exact (((((hp y 0).add (hp y 1)).pow 2).const_mul 2).add (((hp y 2).pow 2).const_mul 2)).add_const _
    · exact ((hp y 0).const_mul 4).mul (hp y 2)
    · exact ((hp y 0).const_mul 4).mul (hp y 2)
    · exact (((((hp y 0).sub (hp y 1)).pow 2).const_mul 2).add (((hp y 2).pow 2).const_mul 2)).add_const _
  have hM_ev : ∀ a b, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => orthoM c z a b) y := fun a b =>
    ((hM_c2 a b).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1_sq_ev : ∀ (j : Fin 3) (a b : Fin 2), ∀ᶠ y in nhds x₀,
      ∑ p : Fin 2, (partDeriv j (fun z => orthoM c z a p) y * orthoM c y p b +
        orthoM c y a p * partDeriv j (fun z => orthoM c z p b) y) =
      partDeriv j (fun z => orthoA c z a b) y := by
    intro j a b
    have hall : ∀ᶠ y in nhds x₀, ∀ p q : Fin 2,
        DifferentiableAt ℝ (fun z => orthoM c z p q) y :=
      Filter.eventually_all.mpr fun p => Filter.eventually_all.mpr fun q => hM_ev p q
    filter_upwards [hall] with y hy
    have hl := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) =>
      (e22_line_hasDerivAt_f j (hy a p)).mul (e22_line_hasDerivAt_f j (hy p b))
    have hr := e22_line_hasDerivAt_f j (hA_diff y a b)
    have heq : (fun t => ∑ p : Fin 2,
        orthoM c (Function.update y j t) a p * orthoM c (Function.update y j t) p b) =
        (fun t => orthoA c (Function.update y j t) a b) := funext fun t => by
      simpa [Matrix.mul_apply] using
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X a b) (hMsq (Function.update y j t))
    simpa [Function.update_eq_self] using
      (hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t =>
        congrFun heq.symm t)).unique hr
  have hd1 : ∀ i a b, partDeriv i (fun y => orthoM c y a b) x₀ =
      (2 * s)⁻¹ * partDeriv i (fun y => orthoA c y a b) x₀ := by
    intro i a b
    have h0 := (hd1_sq_ev i a b).self_of_nhds
    simp only [hM0_ent, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    have h0' : _ := h0; field_simp [hs_ne] at h0' ⊢; linarith
  have hd2 : ∀ i j a b, partDeriv i (partDeriv j (fun y => orthoM c y a b)) x₀ =
      (2 * s)⁻¹ * (partDeriv i (partDeriv j (fun y => orthoA c y a b)) x₀ -
        ∑ p : Fin 2,
          (partDeriv i (fun y => orthoM c y a p) x₀ * partDeriv j (fun y => orthoM c y p b) x₀ +
           partDeriv j (fun y => orthoM c y a p) x₀ * partDeriv i (fun y => orthoM c y p b) x₀)) := by
    intro i j a b
    have ht : ∀ p : Fin 2, HasDerivAt
        (fun t => partDeriv j (fun z => orthoM c z a p) (Function.update x₀ i t) *
            orthoM c (Function.update x₀ i t) p b +
          orthoM c (Function.update x₀ i t) a p *
            partDeriv j (fun z => orthoM c z p b) (Function.update x₀ i t))
        (partDeriv i (partDeriv j (fun z => orthoM c z a p)) x₀ * orthoM c x₀ p b +
         partDeriv j (fun z => orthoM c z a p) x₀ * partDeriv i (fun z => orthoM c z p b) x₀ +
         (partDeriv i (fun z => orthoM c z a p) x₀ * partDeriv j (fun z => orthoM c z p b) x₀ +
          orthoM c x₀ a p * partDeriv i (partDeriv j (fun z => orthoM c z p b)) x₀)) (x₀ i) :=
      fun p => by
        have ha := (e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hM_c2 a p))).mul
          (e22_line_hasDerivAt_f i ((hM_c2 p b).differentiableAt (by norm_num)))
        have hb := (e22_line_hasDerivAt_f i ((hM_c2 a p).differentiableAt (by norm_num))).mul
          (e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hM_c2 p b)))
        simpa [Function.update_eq_self] using ha.add hb
    have hl := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => ht p
    have hAc2 : ContDiffAt ℝ 2 (fun z => orthoA c z a b) x₀ := by
      have hp : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun z : Fin 3 → ℝ => z k) x₀ := fun k =>
        (contDiff_apply ℝ ℝ k).contDiffAt
      fin_cases a <;> fin_cases b <;> dsimp only [orthoA, Matrix.of_apply]
      · exact ((contDiffAt_const.mul (((hp 0).add (hp 1)).pow 2)).add
          (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
      · exact (contDiffAt_const.mul (hp 0)).mul (hp 2)
      · exact (contDiffAt_const.mul (hp 0)).mul (hp 2)
      · exact ((contDiffAt_const.mul (((hp 0).sub (hp 1)).pow 2)).add
          (contDiffAt_const.mul ((hp 2).pow 2))).add contDiffAt_const
    have hr := e22_line_hasDerivAt_f i (e22_partDeriv_diff j hAc2)
    have hline_ev := e22_line_eventually i (hd1_sq_ev j a b)
    have h0 := (hl.congr_of_eventuallyEq (hline_ev.mono fun t ht => by
      simpa [Finset.sum_apply] using ht.symm)).unique hr
    simp only [hM0_ent, hd1, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two] at h0 ⊢
    field_simp [hs_ne] at h0 ⊢; linarith
  exact ⟨hM_c2, hM0, hd1, hd2⟩

private lemma e22_orthoA_d1_d2 (c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) (a b : Fin 2) :
    partDeriv i (fun y => orthoA c y a b) x =
      match i.val, a.val, b.val with
      | 0, 0, 0 => 4 * (x 0 + x 1) | 0, 1, 1 => 4 * (x 0 - x 1)
      | 0, 0, 1 => 4 * x 2 | 0, 1, 0 => 4 * x 2
      | 1, 0, 0 => 4 * (x 0 + x 1) | 1, 1, 1 => -4 * (x 0 - x 1)
      | 2, 0, 0 => 4 * x 2 | 2, 1, 1 => 4 * x 2
      | 2, 0, 1 => 4 * x 0 | 2, 1, 0 => 4 * x 0
      | _, _, _ => 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hd_p0 : deriv (fun t : ℝ => 2 * (t + x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (x 0) = 4 * (x 0 + x 1) := by
    have h : HasDerivAt (fun t : ℝ => 2 * (t + x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (4 * (x 0 + x 1)) (x 0) :=
      (((((hasDerivAt_id (x 0)).add_const (x 1)).pow 2).const_mul 2).add_const (2 * x 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_m0 : deriv (fun t : ℝ => 2 * (t - x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (x 0) = 4 * (x 0 - x 1) := by
    have h : HasDerivAt (fun t : ℝ => 2 * (t - x 1) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (4 * (x 0 - x 1)) (x 0) :=
      (((((hasDerivAt_id (x 0)).sub_const (x 1)).pow 2).const_mul 2).add_const (2 * x 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_p1 : deriv (fun t : ℝ => 2 * (x 0 + t) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (x 1) = 4 * (x 0 + x 1) := by
    have h : HasDerivAt (fun t : ℝ => 2 * (x 0 + t) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (4 * (x 0 + x 1)) (x 1) :=
      (((((hasDerivAt_id (x 1)).const_add (x 0)).pow 2).const_mul 2).add_const (2 * x 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_m1 : deriv (fun t : ℝ => 2 * (x 0 - t) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (x 1) = -4 * (x 0 - x 1) := by
    have h : HasDerivAt (fun t : ℝ => 2 * (x 0 - t) ^ 2 + 2 * x 2 ^ 2 + c ^ 2) (-4 * (x 0 - x 1)) (x 1) :=
      (((((hasDerivAt_const (x 1) (x 0)).sub (hasDerivAt_id (x 1))).pow 2).const_mul 2).add_const (2 * x 2 ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_2sq : deriv (fun t : ℝ => 2 * (x 0 + x 1) ^ 2 + 2 * t ^ 2 + c ^ 2) (x 2) = 4 * x 2 := by
    have h : HasDerivAt (fun t : ℝ => 2 * (x 0 + x 1) ^ 2 + 2 * t ^ 2 + c ^ 2) (4 * x 2) (x 2) :=
      (((hasDerivAt_pow 2 (x 2)).const_mul 2).const_add (2 * (x 0 + x 1) ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_2sqm : deriv (fun t : ℝ => 2 * (x 0 - x 1) ^ 2 + 2 * t ^ 2 + c ^ 2) (x 2) = 4 * x 2 := by
    have h : HasDerivAt (fun t : ℝ => 2 * (x 0 - x 1) ^ 2 + 2 * t ^ 2 + c ^ 2) (4 * x 2) (x 2) :=
      (((hasDerivAt_pow 2 (x 2)).const_mul 2).const_add (2 * (x 0 - x 1) ^ 2)).add_const (c ^ 2)
        |>.congr_deriv (by simp; ring)
    exact h.deriv
  have hd_01_0 : deriv (fun t : ℝ => 4 * t * x 2) (x 0) = 4 * x 2 := by
    have h : HasDerivAt (fun t : ℝ => 4 * t * x 2) (4 * x 2) (x 0) :=
      (((hasDerivAt_id (x 0)).const_mul 4).mul_const (x 2)).congr_deriv (by simp)
    exact h.deriv
  have hd_01_2 : deriv (fun t : ℝ => 4 * x 0 * t) (x 2) = 4 * x 0 := by
    have h : HasDerivAt (fun t : ℝ => 4 * x 0 * t) (4 * x 0) (x 2) :=
      ((hasDerivAt_id (x 2)).const_mul (4 * x 0)).congr_deriv (by simp)
    exact h.deriv
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [partDeriv, orthoA,
      Function.update_of_ne h01, Function.update_of_ne h02,
      Function.update_of_ne h10, Function.update_of_ne h12,
      Function.update_of_ne h20, Function.update_of_ne h21,
      hd_p0, hd_m0, hd_p1, hd_m1, hd_2sq, hd_2sqm, hd_01_0, hd_01_2]

private lemma e22_orthoA_d2 (c : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) (a b : Fin 2) :
    partDeriv i (partDeriv j (fun y => orthoA c y a b)) x =
      match i.val, j.val, a.val, b.val with
      | 0, 0, 0, 0 => 4 | 0, 0, 1, 1 => 4
      | 1, 1, 0, 0 => 4 | 1, 1, 1, 1 => 4
      | 2, 2, 0, 0 => 4 | 2, 2, 1, 1 => 4
      | 0, 1, 0, 0 => 4 | 1, 0, 0, 0 => 4
      | 0, 1, 1, 1 => -4 | 1, 0, 1, 1 => -4
      | 0, 2, 0, 1 => 4 | 2, 0, 0, 1 => 4
      | 0, 2, 1, 0 => 4 | 2, 0, 1, 0 => 4
      | _, _, _, _ => 0 := by
  have hd_add : ∀ k : ℝ, deriv (fun t : ℝ => 4 * (t + k)) (x 0) = 4 := fun k =>
    ((((hasDerivAt_id (x 0)).add_const k).const_mul 4).congr_deriv (by simp)).deriv
  have hd_sub : ∀ k : ℝ, deriv (fun t : ℝ => 4 * (t - k)) (x 0) = 4 := fun k =>
    ((((hasDerivAt_id (x 0)).sub_const k).const_mul 4).congr_deriv (by simp)).deriv
  have hd_cadd : ∀ k : ℝ, deriv (fun t : ℝ => 4 * (k + t)) (x 1) = 4 := fun k =>
    ((((hasDerivAt_id (x 1)).const_add k).const_mul 4).congr_deriv (by simp)).deriv
  have hd_csub : ∀ k : ℝ, deriv (fun t : ℝ => -4 * (k - t)) (x 1) = 4 := fun k =>
    ((((hasDerivAt_const (x 1) k).sub (hasDerivAt_id (x 1))).const_mul (-4)).congr_deriv (by simp)).deriv
  have hd_msub : ∀ k : ℝ, deriv (fun t : ℝ => -4 * (t - k)) (x 0) = -4 := fun k =>
    ((((hasDerivAt_id (x 0)).sub_const k).const_mul (-4)).congr_deriv (by simp)).deriv
  have hd_4sub : ∀ k : ℝ, deriv (fun t : ℝ => 4 * (k - t)) (x 1) = -4 := fun k =>
    ((((hasDerivAt_const (x 1) k).sub (hasDerivAt_id (x 1))).const_mul 4).congr_deriv (by simp)).deriv
  have hd_lin : ∀ k : Fin 3, deriv (fun t : ℝ => 4 * t) (x k) = 4 := fun k =>
    (((hasDerivAt_id (x k)).const_mul 4).congr_deriv (by simp)).deriv
  have heq : (fun t => partDeriv j (fun y => orthoA c y a b) (Function.update x i t)) =
      fun t =>
        match j.val, a.val, b.val with
        | 0, 0, 0 => 4 * (Function.update x i t 0 + Function.update x i t 1)
        | 0, 1, 1 => 4 * (Function.update x i t 0 - Function.update x i t 1)
        | 0, 0, 1 => 4 * Function.update x i t 2 | 0, 1, 0 => 4 * Function.update x i t 2
        | 1, 0, 0 => 4 * (Function.update x i t 0 + Function.update x i t 1)
        | 1, 1, 1 => -4 * (Function.update x i t 0 - Function.update x i t 1)
        | 2, 0, 0 => 4 * Function.update x i t 2 | 2, 1, 1 => 4 * Function.update x i t 2
        | 2, 0, 1 => 4 * Function.update x i t 0 | 2, 1, 0 => 4 * Function.update x i t 0
        | _, _, _ => 0 := funext fun t => e22_orthoA_d1_d2 c (Function.update x i t) j i a b
  change deriv (fun t => partDeriv j (fun y => orthoA c y a b) (Function.update x i t)) (x i) = _
  rw [heq]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases i <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      deriv_const', hd_add, hd_sub, hd_cadd, hd_csub, hd_msub, hd_4sub, hd_lin]

private lemma e22_orthoK_and_G_c2_at {c : ℝ} (hc : 0 < c) {x₀ : Fin 3 → ℝ}
    (h01 : x₀ 0 * x₀ 1 = 0) (h2 : x₀ 2 = 0) :
    let s := Real.sqrt (2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) + c ^ 2)
    (∀ r q, ContDiffAt ℝ 2 (fun y => arcsinhOrthoK c y r q) x₀) ∧
    (∀ r q, ContDiffAt ℝ 2 (fun y => arcsinhOrthoG c y r q) x₀) ∧
    (∀ᶠ y in nhds x₀, arcsinhOrthoG c y * arcsinhOrthoK c y = 1 ∧
      arcsinhOrthoK c y * arcsinhOrthoG c y = 1) ∧
    arcsinhOrthoK c x₀ = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    arcsinhOrthoG c x₀ = s⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1), sq_pos_of_pos hc])
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  rcases e22_orthoM_c2_and_d1_d2 hc h01 h2 with ⟨hM_c2, hM0, _, _⟩
  have hK_c2 : ∀ r q, ContDiffAt ℝ 2 (fun y => arcsinhOrthoK c y r q) x₀ := by
    intro r q
    have heq : (fun y => arcsinhOrthoK c y r q) = fun y =>
        match r.val, q.val with
        | 0, 0 => (orthoM c y 0 0 + orthoM c y 1 1) / 2
        | 1, 1 => (orthoM c y 0 0 + orthoM c y 1 1) / 2
        | 2, 2 => (orthoM c y 0 0 + orthoM c y 1 1) / 2
        | 0, 1 => (orthoM c y 0 0 - orthoM c y 1 1) / 2
        | 1, 0 => (orthoM c y 0 0 - orthoM c y 1 1) / 2
        | 0, 2 => orthoM c y 0 1 | 2, 0 => orthoM c y 0 1 | _, _ => 0 :=
      funext fun y => by rw [arcsinhOrthoK_eq_explicit hc y]; fin_cases r <;> fin_cases q <;> rfl
    rw [heq]; fin_cases r <;> fin_cases q <;> dsimp only
    · exact ((hM_c2 0 0).add (hM_c2 1 1)).div_const 2
    · exact ((hM_c2 0 0).sub (hM_c2 1 1)).div_const 2
    · exact hM_c2 0 1
    · exact ((hM_c2 0 0).sub (hM_c2 1 1)).div_const 2
    · exact ((hM_c2 0 0).add (hM_c2 1 1)).div_const 2
    · exact contDiffAt_const
    · exact hM_c2 0 1
    · exact contDiffAt_const
    · exact ((hM_c2 0 0).add (hM_c2 1 1)).div_const 2
  have hK0 : arcsinhOrthoK c x₀ = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [arcsinhOrthoK_eq_explicit hc x₀, hM0]
    ext r q; fin_cases r <;> fin_cases q <;> simp [Matrix.smul_apply] <;> ring
  have hinv_all : ∀ y, arcsinhOrthoG c y * arcsinhOrthoK c y = 1 ∧
      arcsinhOrthoK c y * arcsinhOrthoG c y = 1 := fun y => by
    have hQ2 := orthoMatQ_symm_and_sq.2
    set z := WithLp.toLp 2 (orthoMatQ.mulVec y)
    constructor
    · calc (orthoMatQ * arcsinhG c z * orthoMatQ) * (orthoMatQ * arcsinhK c z * orthoMatQ)
          = orthoMatQ * (arcsinhG c z * ((orthoMatQ * orthoMatQ) * arcsinhK c z)) * orthoMatQ := by
              simp only [Matrix.mul_assoc]
        _ = orthoMatQ * (arcsinhG c z * arcsinhK c z) * orthoMatQ := by rw [hQ2, Matrix.one_mul]
        _ = 1 := by rw [arcsinhG_mul_arcsinhK hc, Matrix.mul_one, hQ2]
    · calc (orthoMatQ * arcsinhK c z * orthoMatQ) * (orthoMatQ * arcsinhG c z * orthoMatQ)
          = orthoMatQ * (arcsinhK c z * ((orthoMatQ * orthoMatQ) * arcsinhG c z)) * orthoMatQ := by
              simp only [Matrix.mul_assoc]
        _ = orthoMatQ * (arcsinhK c z * arcsinhG c z) * orthoMatQ := by rw [hQ2, Matrix.one_mul]
        _ = 1 := by rw [arcsinhK_mul_arcsinhG hc, Matrix.mul_one, hQ2]
  have hG_inv3 : ∀ y, arcsinhOrthoG c y = inv3 (arcsinhOrthoK c y) := fun y => by
    have hdet_ne : det3 (arcsinhOrthoK c y) ≠ 0 := by
      intro hz
      have h := congrArg Matrix.det (hinv_all y).1
      rw [Matrix.det_mul, Matrix.det_one] at h
      have hdet_eq : (arcsinhOrthoK c y).det = det3 (arcsinhOrthoK c y) := by
        simp [Matrix.det_fin_three, det3]; ring
      rw [hdet_eq, hz, mul_zero] at h; norm_num at h
    have hmul : inv3 (arcsinhOrthoK c y) * arcsinhOrthoK c y = 1 := by
      have hadj : adj3 (arcsinhOrthoK c y) * arcsinhOrthoK c y =
          det3 (arcsinhOrthoK c y) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext r q; fin_cases r <;> fin_cases q <;>
          simp [adj3, det3, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_three] <;> ring
      unfold inv3; rw [Matrix.smul_mul, hadj, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    calc arcsinhOrthoG c y
        = (inv3 (arcsinhOrthoK c y) * arcsinhOrthoK c y) * arcsinhOrthoG c y := by rw [hmul, Matrix.one_mul]
      _ = inv3 (arcsinhOrthoK c y) * (arcsinhOrthoK c y * arcsinhOrthoG c y) := Matrix.mul_assoc _ _ _
      _ = inv3 (arcsinhOrthoK c y) := by rw [(hinv_all y).2, Matrix.mul_one]
  have hdetK0 : det3 (arcsinhOrthoK c x₀) = s ^ 3 := by
    rw [hK0]; simp [det3, Matrix.smul_apply]; ring
  have hG_c2 : ∀ r q, ContDiffAt ℝ 2 (fun y => arcsinhOrthoG c y r q) x₀ := by
    have hdet_c2 : ContDiffAt ℝ 2 (fun y => det3 (arcsinhOrthoK c y)) x₀ := by
      unfold det3
      exact ((((hK_c2 0 0).mul (((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1)))).sub
        ((hK_c2 0 1).mul (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))))).add
        ((hK_c2 0 2).mul (((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0)))))
    intro r q
    have hadj_c2 : ContDiffAt ℝ 2 (fun y => adj3 (arcsinhOrthoK c y) r q) x₀ := by
      fin_cases r <;> fin_cases q <;> dsimp only [adj3, Matrix.of_apply]
      · exact ((hK_c2 1 1).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 1))
      · exact (((hK_c2 0 1).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 1))).neg
      · exact ((hK_c2 0 1).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 1))
      · exact (((hK_c2 1 0).mul (hK_c2 2 2)).sub ((hK_c2 1 2).mul (hK_c2 2 0))).neg
      · exact ((hK_c2 0 0).mul (hK_c2 2 2)).sub ((hK_c2 0 2).mul (hK_c2 2 0))
      · exact (((hK_c2 0 0).mul (hK_c2 1 2)).sub ((hK_c2 0 2).mul (hK_c2 1 0))).neg
      · exact ((hK_c2 1 0).mul (hK_c2 2 1)).sub ((hK_c2 1 1).mul (hK_c2 2 0))
      · exact (((hK_c2 0 0).mul (hK_c2 2 1)).sub ((hK_c2 0 1).mul (hK_c2 2 0))).neg
      · exact ((hK_c2 0 0).mul (hK_c2 1 1)).sub ((hK_c2 0 1).mul (hK_c2 1 0))
    simpa [hG_inv3, inv3, Matrix.smul_apply] using
      (hdet_c2.inv (by rw [hdetK0]; positivity)).mul hadj_c2
  have hG0 : arcsinhOrthoG c x₀ = s⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := (hinv_all x₀).1
    rw [hK0, Matrix.mul_smul, Matrix.mul_one] at h
    calc arcsinhOrthoG c x₀ = s⁻¹ • (s • arcsinhOrthoG c x₀) := by
          rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      _ = s⁻¹ • 1 := by rw [h]
  exact ⟨hK_c2, hG_c2, Filter.Eventually.of_forall hinv_all, hK0, hG0⟩

private lemma e22_ortho_transfer_secCurv {c : ℝ} (hc : 0 < c) {x₀ : Fin 3 → ℝ}
    (h01 : x₀ 0 * x₀ 1 = 0) (h2 : x₀ 2 = 0) (i j : Fin 3) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    secCurvPlane g K (orthoMatQ.mulVec (Pi.single i 1)) (orthoMatQ.mulVec (Pi.single j 1))
      (orthoMatQ.mulVec x₀) =
    secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) i j x₀ := by
  intro g K
  have hQ := orthoMatQ_symm_and_sq
  have hQ_vec : ∀ u a, orthoMatQ.mulVec (Pi.single u 1) a = orthoMatQ a u := fun u a => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Transfer `C²` of `arcsinhOrthoG/K` back to `g/K` at `Q x₀` (since `Q (Q x₀) = x₀`)
  have hQinv : ∀ y, orthoMatQ.mulVec (orthoMatQ.mulVec y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, hQ.2, Matrix.one_mulVec]
  rcases e22_orthoK_and_G_c2_at hc h01 h2 with ⟨hKT_c2, hGT_c2, _, _, _⟩
  let L := (Matrix.mulVecLin orthoMatQ).toContinuousLinearMap
  have hL_c2 : ∀ y, ContDiffAt ℝ 2 (fun z => orthoMatQ.mulVec z) y := fun y =>
    L.contDiff.contDiffAt
  have hg_c2 : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (orthoMatQ.mulVec x₀) := by
    intro a b
    have heq : (fun y => g y a b) = fun y =>
        (orthoMatQ * arcsinhOrthoG c (orthoMatQ.mulVec y) * orthoMatQ) a b := funext fun y => by
      simp only [arcsinhOrthoG, hQinv]
      calc g y a b = ((orthoMatQ * orthoMatQ) * g y * (orthoMatQ * orthoMatQ)) a b := by
            rw [hQ.2, Matrix.one_mul, Matrix.mul_one]
        _ = (orthoMatQ * (orthoMatQ * g y * orthoMatQ) * orthoMatQ) a b := by
            simp only [Matrix.mul_assoc]
    rw [heq]; simp only [Matrix.mul_apply, Finset.sum_mul]
    refine ContDiffAt.sum fun p _ => ContDiffAt.sum fun q _ =>
      ((contDiffAt_const.mul ((by simpa [hQinv] using hGT_c2 q p :
        ContDiffAt ℝ 2 (fun z => arcsinhOrthoG c z q p) (orthoMatQ.mulVec (orthoMatQ.mulVec x₀))).comp
        (orthoMatQ.mulVec x₀) (hL_c2 (orthoMatQ.mulVec x₀)))).mul contDiffAt_const)
  have hK_diff : ∀ a b, DifferentiableAt ℝ (fun y => K y a b) (orthoMatQ.mulVec x₀) := by
    intro a b
    have heq : (fun y => K y a b) = fun y =>
        (orthoMatQ * arcsinhOrthoK c (orthoMatQ.mulVec y) * orthoMatQ) a b := funext fun y => by
      simp only [arcsinhOrthoK, hQinv]
      calc K y a b = ((orthoMatQ * orthoMatQ) * K y * (orthoMatQ * orthoMatQ)) a b := by
            rw [hQ.2, Matrix.one_mul, Matrix.mul_one]
        _ = (orthoMatQ * (orthoMatQ * K y * orthoMatQ) * orthoMatQ) a b := by
            simp only [Matrix.mul_assoc]
    rw [heq]; simp only [Matrix.mul_apply, Finset.sum_mul]
    refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((((by simpa [hQinv] using (hKT_c2 q p).differentiableAt (by norm_num) :
        DifferentiableAt ℝ (fun z => arcsinhOrthoK c z q p) (orthoMatQ.mulVec (orthoMatQ.mulVec x₀))).comp
        (orthoMatQ.mulVec x₀) L.differentiableAt).const_mul _).mul_const _)
  have hR : riemannDown (arcsinhOrthoG c) (arcsinhOrthoK c) i j j i x₀ =
      riemannDownForm g K (orthoMatQ.mulVec (Pi.single i 1)) (orthoMatQ.mulVec (Pi.single j 1))
        (orthoMatQ.mulVec (Pi.single j 1)) (orthoMatQ.mulVec (Pi.single i 1)) (orthoMatQ.mulVec x₀) :=
    e22_riemannDown_comp_orth hQ.1 hQ.2 hg_c2 hK_diff i j j i
  have hbil : ∀ u v : Fin 3,
      arcsinhOrthoG c x₀ u v =
        ∑ a, ∑ b, orthoMatQ.mulVec (Pi.single u 1) a *
          orthoMatQ.mulVec (Pi.single v 1) b * g (orthoMatQ.mulVec x₀) a b := fun u v => by
    simp only [arcsinhOrthoG, Matrix.mul_apply, Finset.sum_mul, hQ_vec]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M b v) hQ.1
    rw [show orthoMatQ b v = orthoMatQ v b by simpa [Matrix.transpose_apply] using this.symm]
    have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a u) hQ.1
    rw [show orthoMatQ a u = orthoMatQ u a by simpa [Matrix.transpose_apply] using this.symm]
    ring
  unfold secCurvPlane secCurvCoord
  rw [hR, hbil i i, hbil j j, hbil i j]

private lemma e22_ortho_d1_d2_K {c : ℝ} (hc : 0 < c) {x₀ : Fin 3 → ℝ}
    (h01 : x₀ 0 * x₀ 1 = 0) (h2 : x₀ 2 = 0) :
    let s := Real.sqrt (2 * (x₀ 0 ^ 2 + x₀ 1 ^ 2) + c ^ 2)
    let M1 : Fin 3 → Fin 2 → Fin 2 → ℝ := fun i a b =>
      (2 * s)⁻¹ * partDeriv i (fun y => orthoA c y a b) x₀
    let M2 : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ := fun i j a b =>
      (2 * s)⁻¹ * (partDeriv i (partDeriv j (fun y => orthoA c y a b)) x₀ -
        ∑ p : Fin 2, (M1 i a p * M1 j p b + M1 j a p * M1 i p b))
    (∀ i r q, partDeriv i (fun y => arcsinhOrthoK c y r q) x₀ =
      match r.val, q.val with
      | 0, 0 => (M1 i 0 0 + M1 i 1 1) / 2
      | 1, 1 => (M1 i 0 0 + M1 i 1 1) / 2
      | 2, 2 => (M1 i 0 0 + M1 i 1 1) / 2
      | 0, 1 => (M1 i 0 0 - M1 i 1 1) / 2
      | 1, 0 => (M1 i 0 0 - M1 i 1 1) / 2
      | 0, 2 => M1 i 0 1 | 2, 0 => M1 i 0 1 | _, _ => 0) ∧
    (∀ i j r q, partDeriv i (partDeriv j (fun y => arcsinhOrthoK c y r q)) x₀ =
      match r.val, q.val with
      | 0, 0 => (M2 i j 0 0 + M2 i j 1 1) / 2
      | 1, 1 => (M2 i j 0 0 + M2 i j 1 1) / 2
      | 2, 2 => (M2 i j 0 0 + M2 i j 1 1) / 2
      | 0, 1 => (M2 i j 0 0 - M2 i j 1 1) / 2
      | 1, 0 => (M2 i j 0 0 - M2 i j 1 1) / 2
      | 0, 2 => M2 i j 0 1 | 2, 0 => M2 i j 0 1 | _, _ => 0) := by
  intro s M1 M2
  rcases e22_orthoM_c2_and_d1_d2 hc h01 h2 with ⟨hM_c2, _, hd1M, hd2M⟩
  have hM_ev : ∀ a b, ∀ᶠ y in nhds x₀, DifferentiableAt ℝ (fun z => orthoM c z a b) y := fun a b =>
    ((hM_c2 a b).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hpd_K : ∀ i r q, ∀ᶠ y in nhds x₀,
      partDeriv i (fun z => arcsinhOrthoK c z r q) y =
        match r.val, q.val with
        | 0, 0 => (partDeriv i (fun z => orthoM c z 0 0) y + partDeriv i (fun z => orthoM c z 1 1) y) / 2
        | 1, 1 => (partDeriv i (fun z => orthoM c z 0 0) y + partDeriv i (fun z => orthoM c z 1 1) y) / 2
        | 2, 2 => (partDeriv i (fun z => orthoM c z 0 0) y + partDeriv i (fun z => orthoM c z 1 1) y) / 2
        | 0, 1 => (partDeriv i (fun z => orthoM c z 0 0) y - partDeriv i (fun z => orthoM c z 1 1) y) / 2
        | 1, 0 => (partDeriv i (fun z => orthoM c z 0 0) y - partDeriv i (fun z => orthoM c z 1 1) y) / 2
        | 0, 2 => partDeriv i (fun z => orthoM c z 0 1) y
        | 2, 0 => partDeriv i (fun z => orthoM c z 0 1) y
        | _, _ => 0 := by
    intro i r q
    have hall : ∀ᶠ y in nhds x₀, ∀ a b : Fin 2, DifferentiableAt ℝ (fun z => orthoM c z a b) y :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => hM_ev a b
    filter_upwards [hall] with y hy
    have heq : (fun z => arcsinhOrthoK c z r q) = fun z =>
        match r.val, q.val with
        | 0, 0 => (orthoM c z 0 0 + orthoM c z 1 1) / 2
        | 1, 1 => (orthoM c z 0 0 + orthoM c z 1 1) / 2
        | 2, 2 => (orthoM c z 0 0 + orthoM c z 1 1) / 2
        | 0, 1 => (orthoM c z 0 0 - orthoM c z 1 1) / 2
        | 1, 0 => (orthoM c z 0 0 - orthoM c z 1 1) / 2
        | 0, 2 => orthoM c z 0 1 | 2, 0 => orthoM c z 0 1 | _, _ => 0 :=
      funext fun z => by rw [arcsinhOrthoK_eq_explicit hc z]; fin_cases r <;> fin_cases q <;> rfl
    rw [heq]; unfold partDeriv
    fin_cases r <;> fin_cases q <;> dsimp only <;>
      first
      | exact (((e22_line_hasDerivAt_f i (hy 0 0)).add (e22_line_hasDerivAt_f i (hy 1 1))).div_const 2).deriv
      | exact (((e22_line_hasDerivAt_f i (hy 0 0)).sub (e22_line_hasDerivAt_f i (hy 1 1))).div_const 2).deriv
      | rfl
      | simp
  refine ⟨fun i r q => ?_, fun i j r q => ?_⟩
  · have h := (hpd_K i r q).self_of_nhds
    fin_cases r <;> fin_cases q <;> dsimp only at h ⊢ <;>
      first | simpa only [hd1M] using h | exact h
  · have hline := e22_line_eventually i (hpd_K j r q)
    change deriv (fun t => partDeriv j (fun z => arcsinhOrthoK c z r q) (Function.update x₀ i t)) (x₀ i) = _
    rw [Filter.EventuallyEq.deriv_eq hline]
    have h00 := e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hM_c2 0 0))
    have h11 := e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hM_c2 1 1))
    have h01' := e22_line_hasDerivAt_f i (e22_partDeriv_diff j (hM_c2 0 1))
    have hM2_eq : ∀ a b, partDeriv i (partDeriv j (fun z => orthoM c z a b)) x₀ = M2 i j a b :=
      fun a b => by simpa only [hd1M] using hd2M i j a b
    fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two]
    · rw [((h00.fun_add h11).div_const 2).deriv, hM2_eq 0 0, hM2_eq 1 1]
    · rw [((h00.fun_sub h11).div_const 2).deriv, hM2_eq 0 0, hM2_eq 1 1]
    · rw [h01'.deriv, hM2_eq 0 1]
    · rw [((h00.fun_sub h11).div_const 2).deriv, hM2_eq 0 0, hM2_eq 1 1]
    · rw [((h00.fun_add h11).div_const 2).deriv, hM2_eq 0 0, hM2_eq 1 1]
    · first | exact deriv_const (x₀ i) 0 | rfl
    · rw [h01'.deriv, hM2_eq 0 1]
    · first | exact deriv_const (x₀ i) 0 | rfl
    · rw [((h00.fun_add h11).div_const 2).deriv, hM2_eq 0 0, hM2_eq 1 1]

set_option maxHeartbeats 800000 in
/-- **Global Diagonal-Plane Flatness of Unbalanced `L = 2` `Sym(2)` Arcsinh**:
For ALL `c > 0` and ALL `a, b ∈ ℝ` (positive, zero, negative, or opposite-sign),
`K(E₀, E₁) = 0` and `K(u_+, u_-) = 0` identically at `P = diag(a, b)`! -/
theorem arcsinhG_diag_plane_flat {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, b, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    secCurvCoord g K 0 1 x = 0 ∧ secCurvPlane g K uPlus uMinus x = 0 := by
  intro g K x uPlus uMinus
  -- Parity helper: even function in `y 2` has zero `∂_2` at `y 2 = 0`
  have hderiv_even : ∀ f : ℝ → ℝ, (∀ t, f (-t) = f t) → deriv f 0 = 0 := fun f hfe => by
    by_cases hd : DifferentiableAt ℝ f 0
    · have h0 : HasDerivAt f (deriv f 0) (-0) := by simpa using hd.hasDerivAt
      have h1 : HasDerivAt (fun t => f (-t)) (-deriv f 0) 0 :=
        (h0.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (mul_neg_one _)
      have h2 : (fun t => f (-t)) = f := funext hfe
      rw [h2] at h1
      linarith [h1.unique hd.hasDerivAt]
    · exact deriv_zero_of_not_differentiableAt hd
  -- `K` parity under `y 2 ↦ -y 2`
  have hM_parity : ∀ y : Fin 3 → ℝ,
      let y' : Fin 3 → ℝ := ![y 0, y 1, -y 2]
      arcsinhM c (WithLp.toLp 2 y') 0 0 = arcsinhM c (WithLp.toLp 2 y) 0 0 ∧
      arcsinhM c (WithLp.toLp 2 y') 1 1 = arcsinhM c (WithLp.toLp 2 y) 1 1 ∧
      arcsinhM c (WithLp.toLp 2 y') 0 1 = -arcsinhM c (WithLp.toLp 2 y) 0 1 := by
    intro y y'
    have hA_p : ∀ z : Fin 3 → ℝ, sym2Mat (sqShift2 c (WithLp.toLp 2 z)) =
        Matrix.of ![![4 * z 0 ^ 2 + 2 * z 2 ^ 2 + c ^ 2, 2 * Real.sqrt 2 * z 2 * (z 0 + z 1)],
                    ![2 * Real.sqrt 2 * z 2 * (z 0 + z 1), 4 * z 1 ^ 2 + 2 * z 2 ^ 2 + c ^ 2]] := by
      intro z; rw [sym2Mat_sqShift2]
      have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat] <;>
        (field_simp [hs2ne]; rw [hs2]; ring)
    have h1 := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y)).2.2
    have h2 := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 y')).2.2
    rw [hA_p y] at h1; rw [hA_p y'] at h2
    have hdet_eq : (4 * y' 0 ^ 2 + 2 * y' 2 ^ 2 + c ^ 2) * (4 * y' 1 ^ 2 + 2 * y' 2 ^ 2 + c ^ 2) -
        (2 * Real.sqrt 2 * y' 2 * (y' 0 + y' 1)) ^ 2 =
        (4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2) * (4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2) -
        (2 * Real.sqrt 2 * y 2 * (y 0 + y 1)) ^ 2 := by simp [y']
    have h00_eq : 4 * y' 0 ^ 2 + 2 * y' 2 ^ 2 + c ^ 2 = 4 * y 0 ^ 2 + 2 * y 2 ^ 2 + c ^ 2 := by
      simp [y']
    have h11_eq : 4 * y' 1 ^ 2 + 2 * y' 2 ^ 2 + c ^ 2 = 4 * y 1 ^ 2 + 2 * y 2 ^ 2 + c ^ 2 := by
      simp [y']
    have h01_eq : 2 * Real.sqrt 2 * y' 2 * (y' 0 + y' 1) = -(2 * Real.sqrt 2 * y 2 * (y 0 + y 1)) := by
      simp [y']
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2]; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, h00_eq, h11_eq, h01_eq]
    · rw [h1, h2]; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, h00_eq, h11_eq, h01_eq]
    · rw [h1, h2]; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, h00_eq, h11_eq, h01_eq]
  have hK_ent : ∀ y r q, K y r q = match r.val, q.val with
      | 0, 0 => arcsinhM c (WithLp.toLp 2 y) 0 0 | 1, 1 => arcsinhM c (WithLp.toLp 2 y) 1 1
      | 0, 2 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 0 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 1, 2 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 1 => arcsinhM c (WithLp.toLp 2 y) 0 1 / Real.sqrt 2
      | 2, 2 => (arcsinhM c (WithLp.toLp 2 y) 0 0 + arcsinhM c (WithLp.toLp 2 y) 1 1) / 2
      | _, _ => 0 := fun y r q => e22_arcsinhK_entry hc (WithLp.toLp 2 y) r q
  -- `g` parity: `g_{00}, g_{11}, g_{22}, g_{01}` are even in `y 2`!
  have hg_even : ∀ (p q : ℝ) (r s : Fin 3),
      (r.val < 2 ∧ s.val < 2) ∨ (r.val = 2 ∧ s.val = 2) →
      ∀ t : ℝ, g ![p, q, -t] r s = g ![p, q, t] r s := by
    intro p q r s hrs t
    set S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
    have hS2 : S * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
    have hS_conj_entry : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
        (S * M * S) i j =
          match i.val, j.val with
          | 0, 2 => -M 0 2 | 1, 2 => -M 1 2 | 2, 0 => -M 2 0 | 2, 1 => -M 2 1
          | _, _ => M i j := by
      intro M i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    have hK_conj : K ![p, q, -t] = S * K ![p, q, t] * S := by
      rcases hM_parity ![p, q, t] with ⟨h00, h11, h01⟩
      have h00' : arcsinhM c (WithLp.toLp 2 ![p, q, -t]) 0 0 =
          arcsinhM c (WithLp.toLp 2 ![p, q, t]) 0 0 := by simpa using h00
      have h11' : arcsinhM c (WithLp.toLp 2 ![p, q, -t]) 1 1 =
          arcsinhM c (WithLp.toLp 2 ![p, q, t]) 1 1 := by simpa using h11
      have h01' : arcsinhM c (WithLp.toLp 2 ![p, q, -t]) 0 1 =
          -arcsinhM c (WithLp.toLp 2 ![p, q, t]) 0 1 := by simpa using h01
      ext i j; fin_cases i <;> fin_cases j <;>
        rw [hS_conj_entry] <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
        rw [hK_ent, hK_ent] <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
        (try simp only [h00', h11', h01']) <;>
        ring
    have hg_conj : g ![p, q, -t] = S * g ![p, q, t] * S := by
      have hmul : (S * g ![p, q, t] * S) * K ![p, q, -t] = 1 := by
        rw [hK_conj]
        calc (S * g ![p, q, t] * S) * (S * K ![p, q, t] * S)
            = S * (g ![p, q, t] * ((S * S) * K ![p, q, t])) * S := by simp only [Matrix.mul_assoc]
          _ = S * (g ![p, q, t] * K ![p, q, t]) * S := by rw [hS2, Matrix.one_mul]
          _ = 1 := by rw [arcsinhG_mul_arcsinhK hc, Matrix.mul_one, hS2]
      calc g ![p, q, -t] = ((S * g ![p, q, t] * S) * K ![p, q, -t]) * g ![p, q, -t] := by
            rw [hmul, Matrix.one_mul]
        _ = (S * g ![p, q, t] * S) * (K ![p, q, -t] * g ![p, q, -t]) := Matrix.mul_assoc _ _ _
        _ = S * g ![p, q, t] * S := by rw [arcsinhK_mul_arcsinhG hc, Matrix.mul_one]
    rw [congrFun (congrFun hg_conj r) s, hS_conj_entry]
    rcases hrs with ⟨hr, hs⟩ | ⟨hr, hs⟩ <;> fin_cases r <;> fin_cases s <;>
      first | (dsimp only at hr hs; omega) | rfl
  -- Closed-form `christoffel` on the entire diagonal plane `![p, q, 0]`
  have hdg_diag : ∀ (p q : ℝ) (i r s : Fin 3),
      (r.val < 2 ∧ s.val < 2) →
      partDeriv i (fun y => g y r s) ![p, q, 0] =
        match i.val, r.val, s.val with
        | 0, 0, 0 => -4 * p / arcsinhScale c p ^ 3
        | 1, 1, 1 => -4 * q / arcsinhScale c q ^ 3
        | _, _, _ => 0 := by
    intro p q i r s hrs
    have hsp_pos : 0 < arcsinhScale c p := arcsinhScale_pos hc p
    have hsq_pos : 0 < arcsinhScale c q := arcsinhScale_pos hc q
    have hds : ∀ u : ℝ, HasDerivAt (fun t => (arcsinhScale c t)⁻¹)
        (-4 * u / arcsinhScale c u ^ 3) u := fun u => by
      have hpos : 0 < 4 * u ^ 2 + c ^ 2 := by positivity
      have hsq : HasDerivAt (arcsinhScale c) (4 * u / arcsinhScale c u) u := by
        unfold arcsinhScale
        exact (((hasDerivAt_pow 2 u).const_mul 4).add_const (c ^ 2)
          |>.sqrt (ne_of_gt hpos)).congr_deriv (by simp; ring)
      exact (hsq.inv (ne_of_gt (arcsinhScale_pos hc u))).congr_deriv (by
        field_simp [ne_of_gt (arcsinhScale_pos hc u)]; try ring)
    have hupd : ∀ (j : Fin 3) (t : ℝ), Function.update ![p, q, 0] j t =
        match j.val with | 0 => ![t, q, 0] | 1 => ![p, t, 0] | _ => ![p, q, t] := by
      intro j t; ext k; fin_cases j <;> fin_cases k <;> simp
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · unfold partDeriv
      rw [show (fun t => g (Function.update ![p, q, 0] 0 t) r s) = fun t => g ![t, q, 0] r s from
        funext fun t => by rw [hupd 0 t]]
      fin_cases r <;> fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hrs ⊢
      · have heq : (fun t => g ![t, q, 0] 0 0) = fun t => (arcsinhScale c t)⁻¹ :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; exact (hds p).deriv
      · have heq : (fun t => g ![t, q, 0] 0 1) = fun _ => 0 :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · omega
      · have heq : (fun t => g ![t, q, 0] 1 0) = fun _ => 0 :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · have heq : (fun t => g ![t, q, 0] 1 1) = fun _ => (arcsinhScale c q)⁻¹ :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · omega
      · omega
      · omega
      · omega
    · unfold partDeriv
      rw [show (fun t => g (Function.update ![p, q, 0] 1 t) r s) = fun t => g ![p, t, 0] r s from
        funext fun t => by rw [hupd 1 t]]
      fin_cases r <;> fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hrs ⊢
      · have heq : (fun t => g ![p, t, 0] 0 0) = fun _ => (arcsinhScale c p)⁻¹ :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · have heq : (fun t => g ![p, t, 0] 0 1) = fun _ => 0 :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · omega
      · have heq : (fun t => g ![p, t, 0] 1 0) = fun _ => 0 :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; simp
      · have heq : (fun t => g ![p, t, 0] 1 1) = fun t => (arcsinhScale c t)⁻¹ :=
          funext fun t => by simp [g, arcsinhG_diag_eq hc]
        rw [heq]; exact (hds q).deriv
      · omega
      · omega
      · omega
      · omega
    · unfold partDeriv
      rw [show (fun t => g (Function.update ![p, q, 0] 2 t) r s) = fun t => g ![p, q, t] r s from
        funext fun t => by rw [hupd 2 t]]
      exact hderiv_even (fun t => g ![p, q, t] r s) (hg_even p q r s (Or.inl hrs))
  have hdg_2 : ∀ (p q : ℝ) (i r : Fin 3), i.val < 2 → r.val < 2 →
      partDeriv i (fun y => g y r 2) ![p, q, 0] = 0 := by
    intro p q i r hi hr
    have hupd : Function.update ![p, q, 0] i = fun t =>
        match i.val with | 0 => ![t, q, 0] | _ => ![p, t, 0] := by
      ext t k; fin_cases i <;> fin_cases k <;> simp_all
    unfold partDeriv; rw [hupd]
    fin_cases i <;> fin_cases r <;> simp_all [g, arcsinhG_diag_eq hc]
  have hGam_diag : ∀ (p q : ℝ) (k i j : Fin 3), i.val < 2 → j.val < 2 →
      christoffel g K k i j ![p, q, 0] =
        match k.val, i.val, j.val with
        | 0, 0, 0 => -2 * p / arcsinhScale c p ^ 2
        | 1, 1, 1 => -2 * q / arcsinhScale c q ^ 2
        | _, _, _ => 0 := by
    intro p q k i j hi hj
    unfold christoffel
    have hK0 : K ![p, q, 0] = Matrix.of ![![arcsinhScale c p, 0, 0],
        ![0, arcsinhScale c q, 0],
        ![0, 0, (arcsinhScale c p + arcsinhScale c q) / 2]] := arcsinhK_diag_eq c p q
    have hsp : arcsinhScale c p ≠ 0 := ne_of_gt (arcsinhScale_pos hc p)
    have hsq : arcsinhScale c q ≠ 0 := ne_of_gt (arcsinhScale_pos hc q)
    rw [hK0]
    simp only [Fin.sum_univ_three]
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hi hj ⊢
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero,
        hdg_diag p q 0 0 0 ⟨by decide, by decide⟩]; field_simp [hsp]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero,
        hdg_diag p q 0 1 0 ⟨by decide, by decide⟩,
        hdg_diag p q 1 0 0 ⟨by decide, by decide⟩,
        hdg_diag p q 0 0 1 ⟨by decide, by decide⟩]; ring
    · omega
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero,
        hdg_diag p q 1 0 0 ⟨by decide, by decide⟩,
        hdg_diag p q 0 1 0 ⟨by decide, by decide⟩,
        hdg_diag p q 0 1 0 ⟨by decide, by decide⟩]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero,
        hdg_diag p q 0 1 1 ⟨by decide, by decide⟩,
        hdg_diag p q 1 1 0 ⟨by decide, by decide⟩]; ring
    · omega
    · omega
    · omega
    · omega
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero,
        hdg_diag p q 0 0 1 ⟨by decide, by decide⟩,
        hdg_diag p q 1 0 0 ⟨by decide, by decide⟩]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero,
        hdg_diag p q 0 1 1 ⟨by decide, by decide⟩,
        hdg_diag p q 1 0 1 ⟨by decide, by decide⟩,
        hdg_diag p q 1 0 1 ⟨by decide, by decide⟩]; ring
    · omega
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero,
        hdg_diag p q 1 0 1 ⟨by decide, by decide⟩,
        hdg_diag p q 1 1 0 ⟨by decide, by decide⟩,
        hdg_diag p q 0 1 1 ⟨by decide, by decide⟩]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, add_zero,
        hdg_diag p q 1 1 1 ⟨by decide, by decide⟩]; field_simp [hsq]; ring
    · omega
    · omega
    · omega
    · omega
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add,
        hdg_2 p q 0 0 (by decide) (by decide),
        hdg_diag p q 2 0 0 ⟨by decide, by decide⟩]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add,
        hdg_2 p q 0 1 (by decide) (by decide),
        hdg_2 p q 1 0 (by decide) (by decide),
        hdg_diag p q 2 0 1 ⟨by decide, by decide⟩]; ring
    · omega
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add,
        hdg_2 p q 1 0 (by decide) (by decide),
        hdg_2 p q 0 1 (by decide) (by decide),
        hdg_diag p q 2 1 0 ⟨by decide, by decide⟩]; ring
    · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add,
        hdg_2 p q 1 1 (by decide) (by decide),
        hdg_diag p q 2 1 1 ⟨by decide, by decide⟩]; ring
    · omega
    · omega
    · omega
    · omega
  have hG00 : ∀ p q (r : Fin 3), christoffel g K r 0 0 ![p, q, 0] =
      if r = 0 then -2 * p / arcsinhScale c p ^ 2 else 0 := fun p q r => by
    have := hGam_diag p q r 0 0 (by decide) (by decide); fin_cases r <;> simpa using this
  have hG01 : ∀ p q (r : Fin 3), christoffel g K r 0 1 ![p, q, 0] = 0 := fun p q r => by
    have := hGam_diag p q r 0 1 (by decide) (by decide); fin_cases r <;> simpa using this
  have hG10 : ∀ p q (r : Fin 3), christoffel g K r 1 0 ![p, q, 0] = 0 := fun p q r => by
    have := hGam_diag p q r 1 0 (by decide) (by decide); fin_cases r <;> simpa using this
  have hG11 : ∀ p q (r : Fin 3), christoffel g K r 1 1 ![p, q, 0] =
      if r = 1 then -2 * q / arcsinhScale c q ^ 2 else 0 := fun p q r => by
    have := hGam_diag p q r 1 1 (by decide) (by decide); fin_cases r <;> simpa using this
  have hR01_zero : ∀ i j k l : Fin 3, i.val < 2 → j.val < 2 → k.val < 2 → l.val < 2 →
      riemannDown g K i j k l ![a, b, 0] = 0 := by
    intro i j k l hi hj hk hl
    have hupd0 : ∀ t, Function.update ![a, b, 0] 0 t = ![t, b, 0] := fun t => by ext m; fin_cases m <;> simp
    have hupd1 : ∀ t, Function.update ![a, b, 0] 1 t = ![a, t, 0] := fun t => by ext m; fin_cases m <;> simp
    have hg0_eq := arcsinhG_diag_eq hc a b
    have hRup_ij : ∀ r : Fin 3, r.val < 2 → riemannUp g K r i j k ![a, b, 0] = 0 := by
      intro r hr; unfold riemannUp partDeriv
      simp only [Fin.sum_univ_three]
      fin_cases r <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hr hi hj hk ⊢ <;>
        (first
          | omega
          | (simp only [hupd0, hupd1, hG00, hG01, hG10, hG11,
               ↓reduceIte, Fin.reduceEq, deriv_const',
               mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self]))
    unfold riemannDown; simp only [Fin.sum_univ_three]
    rw [hRup_ij 0 (by decide), hRup_ij 1 (by decide)]
    change arcsinhG c (WithLp.toLp 2 ![a, b, 0]) l 0 * 0 +
      arcsinhG c (WithLp.toLp 2 ![a, b, 0]) l 1 * 0 +
      arcsinhG c (WithLp.toLp 2 ![a, b, 0]) l 2 * _ = 0
    rw [hg0_eq]
    fin_cases l <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] at hl ⊢
    · simp
    · simp
    · omega
  have hK01 : secCurvCoord g K 0 1 x = 0 := by
    unfold secCurvCoord; rw [hR01_zero 0 1 1 0 (by decide) (by decide) (by decide) (by decide), zero_div]
  have hKup_um : secCurvPlane g K uPlus uMinus x = 0 := by
    have hflat_plane : riemannDownForm g K uPlus uMinus uMinus uPlus x = 0 := by
      unfold riemannDownForm
      simp_rw [Fin.sum_univ_three]
      simp [x, uPlus, uMinus, hR01_zero 0 0 0 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 0 0 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 0 1 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 0 1 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 1 0 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 1 1 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 0 1 1 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 0 0 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 0 0 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 0 1 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 0 1 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 1 0 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 1 0 1 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 1 1 0 (by decide) (by decide) (by decide) (by decide),
        hR01_zero 1 1 1 1 (by decide) (by decide) (by decide) (by decide)]
    unfold secCurvPlane; rw [hflat_plane, zero_div]
  exact ⟨hK01, hKup_um⟩

/-! ### 4. Scalar Line `P = a I₂` & Indefinite Anti-Scalar Line `P = diag(a, -a)` Sign-Flip Phase Transition -/

set_option maxHeartbeats 800000 in
/-- **Exact Scalar-Line Curvature of Unbalanced `L = 2` `Sym(2)` Arcsinh (`P = a I₂`, ALL `a ∈ ℝ, c > 0`)**:
Letting `s = √(4a² + c²)`, `(u_+, u_-, E₂)` be the orthonormal trace/gap/rotation frame:
- `K(u_+, u_-) = 0`, `K(u_+, E₂) = 0`,
- **`K(u_-, E₂) = (6 a² + 2 c²) / s³ = 3/(2s) + c²/(2s³) > 0`**,
- **`R_scal = 2(K(u_+, u_-) + K(u_+, E₂) + K(u_-, E₂)) = (12 a² + 4 c²) / s³ > 0`**,
- Unifies `a = 0 → 2/c` (E21), `c → 0⁺` (`a > 0`) `→ 3/(4a) = 3/(2 Tr P)` (Takatsu/BW, E20),
  and `c → ∞ → 0` (lazy flat). -/
theorem arcsinhG_scalar_line_curvature {c : ℝ} (hc : 0 < c) (a : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, a, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let s := arcsinhScale c a
    let K01 := secCurvPlane g K uPlus uMinus x
    let K02 := secCurvPlane g K uPlus e2 x
    let K12 := secCurvPlane g K uMinus e2 x
    K01 = 0 ∧ K02 = 0 ∧
    K12 = (6 * a ^ 2 + 2 * c ^ 2) / s ^ 3 ∧
    K12 = 3 / (2 * s) + c ^ 2 / (2 * s ^ 3) ∧
    0 < K12 ∧
    2 * (K01 + K02 + K12) = (12 * a ^ 2 + 4 * c ^ 2) / s ^ 3 ∧
    (0 < a → Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (4 * a)))) ∧
    Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      Filter.atTop (nhds 0) := by
  intro g K x uPlus uMinus e2 s K01 K02 K12
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x0 : Fin 3 → ℝ := ![Real.sqrt 2 * a, 0, 0]
  have h01 : x0 0 * x0 1 = 0 := by simp [x0]
  have h2 : x0 2 = 0 := by simp [x0]
  have hQx0 : orthoMatQ.mulVec x0 = x := by
    ext k; fin_cases k <;> simp [orthoMatQ, x0, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp [hs2]
  have hs_eq : Real.sqrt (2 * (x0 0 ^ 2 + x0 1 ^ 2) + c ^ 2) = s := by
    simp only [x0, s, arcsinhScale, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; nlinarith [hs2_sq]
  have hs_pos : 0 < s := arcsinhScale_pos hc a
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hQu : orthoMatQ.mulVec (Pi.single 0 1) = uPlus := by
    ext k; fin_cases k <;> simp [orthoMatQ, uPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQv : orthoMatQ.mulVec (Pi.single 1 1) = uMinus := by
    ext k; fin_cases k <;> simp [orthoMatQ, uMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQe : orthoMatQ.mulVec (Pi.single 2 1) = e2 := by
    ext k; fin_cases k <;> simp [orthoMatQ, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hK01_eq : K01 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 0 1 x0 := by
    simpa [K01, hQu, hQv, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 0 1
  have hK02_eq : K02 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 0 2 x0 := by
    simpa [K02, hQu, hQe, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 0 2
  have hK12_eq : K12 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 1 2 x0 := by
    simpa [K12, hQv, hQe, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 1 2
  rcases e22_orthoK_and_G_c2_at hc h01 h2 with ⟨hKT_c2, hGT_c2, hinv_ev, hKT0, hGT0⟩
  rw [hs_eq] at hKT0 hGT0
  rcases riemannDown_of_scalar_inv hs_ne hGT_c2 hKT_c2 hinv_ev hGT0 hKT0 with ⟨_, _, _, hRiem⟩
  rcases e22_ortho_d1_d2_K hc h01 h2 with ⟨hd1K, hd2K⟩
  rw [hs_eq] at hd1K hd2K
  let M1 : Fin 3 → Fin 2 → Fin 2 → ℝ := fun i a' b' =>
    (2 * s)⁻¹ * partDeriv i (fun y => orthoA c y a' b') x0
  let M2 : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ := fun i j a' b' =>
    (2 * s)⁻¹ * (partDeriv i (partDeriv j (fun y => orthoA c y a' b')) x0 -
      ∑ p : Fin 2, (M1 i a' p * M1 j p b' + M1 j a' p * M1 i p b'))
  have hM1_val : ∀ i a' b', M1 i a' b' =
      match i.val, a'.val, b'.val with
      | 0, 0, 0 => 2 * Real.sqrt 2 * a / s | 0, 1, 1 => 2 * Real.sqrt 2 * a / s
      | 1, 0, 0 => 2 * Real.sqrt 2 * a / s | 1, 1, 1 => -2 * Real.sqrt 2 * a / s
      | 2, 0, 1 => 2 * Real.sqrt 2 * a / s | 2, 1, 0 => 2 * Real.sqrt 2 * a / s
      | _, _, _ => 0 := by
    intro i a' b'; dsimp only [M1]; rw [e22_orthoA_d1_d2 c x0 i i a' b']
    fin_cases i <;> fin_cases a' <;> fin_cases b' <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero, sub_zero, mul_zero] <;>
      (first | ring1 | (field_simp [hs_ne]; ring1))
  have hM2_val : ∀ i j a' b', M2 i j a' b' =
      match i.val, j.val, a'.val, b'.val with
      | 0, 0, 0, 0 => 2 * c ^ 2 / s ^ 3 | 0, 0, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 1, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 2, 2, 0, 0 => 2 * c ^ 2 / s ^ 3 | 2, 2, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 0, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 0, 0, 0 => 2 * c ^ 2 / s ^ 3
      | 0, 1, 1, 1 => -2 * c ^ 2 / s ^ 3 | 1, 0, 1, 1 => -2 * c ^ 2 / s ^ 3
      | 0, 2, 0, 1 => 2 * c ^ 2 / s ^ 3 | 2, 0, 0, 1 => 2 * c ^ 2 / s ^ 3
      | 0, 2, 1, 0 => 2 * c ^ 2 / s ^ 3 | 2, 0, 1, 0 => 2 * c ^ 2 / s ^ 3
      | _, _, _, _ => 0 := by
    intro i j a' b'; dsimp only [M2]
    rw [e22_orthoA_d2 c x0 i j a' b', Fin.sum_univ_two]; simp only [hM1_val]
    have ht_sq : (2 * Real.sqrt 2 * a / s) ^ 2 = 8 * a ^ 2 / s ^ 2 := by
      rw [div_pow, show (2 * Real.sqrt 2 * a) ^ 2 = 4 * Real.sqrt 2 ^ 2 * a ^ 2 by ring, hs2_sq]; ring
    have h4_sub : 4 - 2 * (8 * a ^ 2 / s ^ 2) = 4 * c ^ 2 / s ^ 2 := by
      have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
      rw [eq_div_iff hs2_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hs2_ne, hs_sq]; ring
    have h_pos : (2 * s)⁻¹ * (4 - 2 * (2 * Real.sqrt 2 * a / s) ^ 2) = 2 * c ^ 2 / s ^ 3 := by
      rw [ht_sq, h4_sub, inv_mul_eq_div, div_div]; field_simp [hs_ne]; ring
    have h_neg : (2 * s)⁻¹ * (-4 + 2 * (2 * Real.sqrt 2 * a / s) ^ 2) = -2 * c ^ 2 / s ^ 3 := by
      calc (2 * s)⁻¹ * (-4 + 2 * (2 * Real.sqrt 2 * a / s) ^ 2)
          = -((2 * s)⁻¹ * (4 - 2 * (2 * Real.sqrt 2 * a / s) ^ 2)) := by ring
        _ = -(2 * c ^ 2 / s ^ 3) := by rw [h_pos]
        _ = -2 * c ^ 2 / s ^ 3 := by ring
    fin_cases i <;> fin_cases j <;> fin_cases a' <;> fin_cases b' <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      (first
        | ring1
        | (rw [← h_pos]; ring1)
        | (rw [← h_neg]; ring1))
  have hK_d1 : ∀ i r q, partDeriv i (fun y => arcsinhOrthoK c y r q) x0 =
      match i.val, r.val, q.val with
      | 0, 0, 0 => 2 * Real.sqrt 2 * a / s | 0, 1, 1 => 2 * Real.sqrt 2 * a / s
      | 0, 2, 2 => 2 * Real.sqrt 2 * a / s
      | 1, 0, 1 => 2 * Real.sqrt 2 * a / s | 1, 1, 0 => 2 * Real.sqrt 2 * a / s
      | 2, 0, 2 => 2 * Real.sqrt 2 * a / s | 2, 2, 0 => 2 * Real.sqrt 2 * a / s
      | _, _, _ => 0 := by
    intro i r q; rw [hd1K]
    change (match r.val, q.val with
      | 0, 0 => (M1 i 0 0 + M1 i 1 1) / 2 | 1, 1 => (M1 i 0 0 + M1 i 1 1) / 2
      | 2, 2 => (M1 i 0 0 + M1 i 1 1) / 2 | 0, 1 => (M1 i 0 0 - M1 i 1 1) / 2
      | 1, 0 => (M1 i 0 0 - M1 i 1 1) / 2 | 0, 2 => M1 i 0 1 | 2, 0 => M1 i 0 1 | _, _ => 0) = _
    fin_cases i <;> fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp only [hM1_val] <;> ring
  have hK_d2 : ∀ i j r q, partDeriv i (partDeriv j (fun y => arcsinhOrthoK c y r q)) x0 =
      match i.val, j.val, r.val, q.val with
      | 0, 0, 0, 0 => 2 * c ^ 2 / s ^ 3 | 0, 0, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 0, 0, 2, 2 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 1, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 2, 2 => 2 * c ^ 2 / s ^ 3
      | 2, 2, 0, 0 => 2 * c ^ 2 / s ^ 3 | 2, 2, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 2, 2, 2, 2 => 2 * c ^ 2 / s ^ 3
      | 0, 1, 0, 1 => 2 * c ^ 2 / s ^ 3 | 0, 1, 1, 0 => 2 * c ^ 2 / s ^ 3
      | 1, 0, 0, 1 => 2 * c ^ 2 / s ^ 3 | 1, 0, 1, 0 => 2 * c ^ 2 / s ^ 3
      | 0, 2, 0, 2 => 2 * c ^ 2 / s ^ 3 | 0, 2, 2, 0 => 2 * c ^ 2 / s ^ 3
      | 2, 0, 0, 2 => 2 * c ^ 2 / s ^ 3 | 2, 0, 2, 0 => 2 * c ^ 2 / s ^ 3
      | _, _, _, _ => 0 := by
    intro i j r q; rw [hd2K]
    change (match r.val, q.val with
      | 0, 0 => (M2 i j 0 0 + M2 i j 1 1) / 2 | 1, 1 => (M2 i j 0 0 + M2 i j 1 1) / 2
      | 2, 2 => (M2 i j 0 0 + M2 i j 1 1) / 2 | 0, 1 => (M2 i j 0 0 - M2 i j 1 1) / 2
      | 1, 0 => (M2 i j 0 0 - M2 i j 1 1) / 2 | 0, 2 => M2 i j 0 1 | 2, 0 => M2 i j 0 1 | _, _ => 0) = _
    fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      (first
        | (fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
            simp only [hM2_val] <;> ring))
  have hK01_val : K01 = 0 := by
    rw [hK01_eq]; unfold secCurvCoord; rw [hRiem 0 1 1 0, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply, Matrix.one_apply, hs_ne]; try (field_simp [hs_ne]; ring)
  have hK02_val : K02 = 0 := by
    rw [hK02_eq]; unfold secCurvCoord; rw [hRiem 0 2 2 0, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply, Matrix.one_apply, hs_ne]; try (field_simp [hs_ne]; ring)
  have hK12_val : K12 = (6 * a ^ 2 + 2 * c ^ 2) / s ^ 3 := by
    rw [hK12_eq]; unfold secCurvCoord; rw [hRiem 1 2 2 1, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply, Matrix.one_apply, hs_ne]; field_simp [hs_ne]; ring_nf; simp only [hs2_sq, hs_sq]; ring
  have hK12_alt : K12 = 3 / (2 * s) + c ^ 2 / (2 * s ^ 3) := by
    rw [hK12_val]; field_simp [hs_ne]; ring_nf; simp only [hs_sq]; ring
  have hK12_pos : 0 < K12 := by rw [hK12_val]; positivity
  have hRscal : 2 * (K01 + K02 + K12) = (12 * a ^ 2 + 4 * c ^ 2) / s ^ 3 := by
    rw [hK01_val, hK02_val, hK12_val]; ring
  have hrich : 0 < a → Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / (4 * a))) := fun ha => by
    have hsc : Filter.Tendsto (fun t : ℝ => arcsinhScale t a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * a)) := by
      have hc0 : Continuous (fun t : ℝ => Real.sqrt (4 * a ^ 2 + t ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
      have h := (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hv : Real.sqrt (4 * a ^ 2 + (0 : ℝ) ^ 2) = 2 * a := by
        rw [show 4 * a ^ 2 + (0 : ℝ) ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      rwa [hv] at h
    have hnum : Filter.Tendsto (fun t : ℝ => 6 * a ^ 2 + 2 * t ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (6 * a ^ 2)) := by
      have hc0 : Continuous (fun t : ℝ => 6 * a ^ 2 + 2 * t ^ 2) :=
        continuous_const.add (continuous_const.mul (continuous_pow 2))
      simpa using (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h := hnum.div (hsc.pow 3) (by positivity)
    have hval : 6 * a ^ 2 / (2 * a) ^ 3 = 3 / (4 * a) := by field_simp [ne_of_gt ha]; ring
    rwa [hval] at h
  have hlazy : Filter.Tendsto (fun t : ℝ => (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using tendsto_inv_atTop_zero.const_mul (6 * a ^ 2 / 1 + 2 : ℝ))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact div_nonneg (by positivity) (pow_nonneg (le_of_lt (arcsinhScale_pos ht a)) 3)
    · filter_upwards [Filter.eventually_ge_atTop (max |a| 1)] with t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) ht)
      have ha_le : a ^ 2 ≤ t ^ 2 := by
        have h1 : |a| ≤ t := le_trans (le_max_left _ _) ht
        nlinarith [sq_abs a, abs_nonneg a]
      have hs_ge : t ≤ arcsinhScale t a := arcsinhScale_ge ht_pos a
      have hnum_le : 6 * a ^ 2 + 2 * t ^ 2 ≤ (6 * a ^ 2 + 2) * t ^ 2 := by
        have ht1 : 1 ≤ t ^ 2 := by
          have : 1 ≤ t := le_trans (le_max_right _ _) ht; nlinarith
        nlinarith [sq_nonneg a]
      have hden_ge : t ^ 3 ≤ arcsinhScale t a ^ 3 :=
        pow_le_pow_left₀ (le_of_lt ht_pos) hs_ge 3
      calc (6 * a ^ 2 + 2 * t ^ 2) / arcsinhScale t a ^ 3
          ≤ ((6 * a ^ 2 + 2) * t ^ 2) / t ^ 3 := by
              calc _ ≤ ((6 * a ^ 2 + 2) * t ^ 2) / arcsinhScale t a ^ 3 :=
                    div_le_div_of_nonneg_right hnum_le (pow_nonneg (le_of_lt (arcsinhScale_pos ht_pos a)) 3)
                _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos ht_pos 3) hden_ge
        _ = (6 * a ^ 2 / 1 + 2) * t⁻¹ := by field_simp [ne_of_gt ht_pos]; try ring
  exact ⟨hK01_val, hK02_val, hK12_val, hK12_alt, hK12_pos, hRscal, hrich, hlazy⟩

set_option maxHeartbeats 800000 in
/-- **Exact Indefinite Anti-Scalar Curvature & Scalar Sign-Flip Phase Transition**:
On the isotropic-NTK indefinite line `P = diag(a, -a)` (`K_c = s I₃`, all `a ∈ ℝ, c > 0`):
1. `K(u_+, u_-) = 0`,
2. **`K(u_+, E₂) = -2 a² / s³`** — STRICTLY NEGATIVE for ALL `a ≠ 0`!
3. **`K(u_-, E₂) = 2 c² / s³ > 0`**,
4. **`R_scal = 4(c² - a²) / s³`** — exact sign-flip phase transition at `|a| = c`,
5. Rich limit `c → 0⁺` (`a ≠ 0`): `K(u_+, E₂) → -1/(4|a|) < 0`, `K(u_-, E₂) → 0`,
   `R_scal → -1/(2|a|) < 0`,
6. Exact witnesses: `(c=3, a=2) → (-8/125, 18/125, 4/25)` and `(c=1, a=3) → (-18/(37√37), 2/(37√37), -32/(37√37))`. -/
theorem arcsinhG_antiscalar_line_curvature {c : ℝ} (hc : 0 < c) (a : ℝ) :
    let g := fun y : Fin 3 → ℝ => arcsinhG c (WithLp.toLp 2 y)
    let K := fun y : Fin 3 → ℝ => arcsinhK c (WithLp.toLp 2 y)
    let x : Fin 3 → ℝ := ![a, -a, 0]
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    let s := arcsinhScale c a
    let K01 := secCurvPlane g K uPlus uMinus x
    let K02 := secCurvPlane g K uPlus e2 x
    let K12 := secCurvPlane g K uMinus e2 x
    let Rscal := 2 * (K01 + K02 + K12)
    K01 = 0 ∧
    K02 = -(2 * a ^ 2) / s ^ 3 ∧
    (a ≠ 0 → K02 < 0) ∧
    K12 = 2 * c ^ 2 / s ^ 3 ∧
    0 < K12 ∧
    Rscal = 4 * (c ^ 2 - a ^ 2) / s ^ 3 ∧
    (0 < Rscal ↔ |a| < c) ∧
    (Rscal = 0 ↔ |a| = c) ∧
    (Rscal < 0 ↔ c < |a|) ∧
    (a ≠ 0 →
      Filter.Tendsto (fun t : ℝ => -(2 * a ^ 2) / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (4 * |a|)))) ∧
      Filter.Tendsto (fun t : ℝ => 2 * t ^ 2 / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ => 4 * (t ^ 2 - a ^ 2) / arcsinhScale t a ^ 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / (2 * |a|))))) := by
  intro g K x uPlus uMinus e2 s K01 K02 K12 Rscal
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x0 : Fin 3 → ℝ := ![0, Real.sqrt 2 * a, 0]
  have h01 : x0 0 * x0 1 = 0 := by simp [x0]
  have h2 : x0 2 = 0 := by simp [x0]
  have hQx0 : orthoMatQ.mulVec x0 = x := by
    ext k; fin_cases k <;> simp [orthoMatQ, x0, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp [hs2]
  have hs_eq : Real.sqrt (2 * (x0 0 ^ 2 + x0 1 ^ 2) + c ^ 2) = s := by
    simp only [x0, s, arcsinhScale, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; nlinarith [hs2_sq]
  have hs_pos : 0 < s := arcsinhScale_pos hc a
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = 4 * a ^ 2 + c ^ 2 := arcsinhScale_sq c a
  have hQu : orthoMatQ.mulVec (Pi.single 0 1) = uPlus := by
    ext k; fin_cases k <;> simp [orthoMatQ, uPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQv : orthoMatQ.mulVec (Pi.single 1 1) = uMinus := by
    ext k; fin_cases k <;> simp [orthoMatQ, uMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hQe : orthoMatQ.mulVec (Pi.single 2 1) = e2 := by
    ext k; fin_cases k <;> simp [orthoMatQ, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hK01_eq : K01 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 0 1 x0 := by
    simpa [K01, hQu, hQv, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 0 1
  have hK02_eq : K02 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 0 2 x0 := by
    simpa [K02, hQu, hQe, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 0 2
  have hK12_eq : K12 = secCurvCoord (arcsinhOrthoG c) (arcsinhOrthoK c) 1 2 x0 := by
    simpa [K12, hQv, hQe, hQx0] using e22_ortho_transfer_secCurv hc h01 h2 1 2
  rcases e22_orthoK_and_G_c2_at hc h01 h2 with ⟨hKT_c2, hGT_c2, hinv_ev, hKT0, hGT0⟩
  rw [hs_eq] at hKT0 hGT0
  rcases riemannDown_of_scalar_inv hs_ne hGT_c2 hKT_c2 hinv_ev hGT0 hKT0 with ⟨_, _, _, hRiem⟩
  rcases e22_ortho_d1_d2_K hc h01 h2 with ⟨hd1K, hd2K⟩
  rw [hs_eq] at hd1K hd2K
  let M1 : Fin 3 → Fin 2 → Fin 2 → ℝ := fun i a' b' =>
    (2 * s)⁻¹ * partDeriv i (fun y => orthoA c y a' b') x0
  let M2 : Fin 3 → Fin 3 → Fin 2 → Fin 2 → ℝ := fun i j a' b' =>
    (2 * s)⁻¹ * (partDeriv i (partDeriv j (fun y => orthoA c y a' b')) x0 -
      ∑ p : Fin 2, (M1 i a' p * M1 j p b' + M1 j a' p * M1 i p b'))
  have hM1_val : ∀ i a' b', M1 i a' b' =
      match i.val, a'.val, b'.val with
      | 0, 0, 0 => 2 * Real.sqrt 2 * a / s | 0, 1, 1 => -2 * Real.sqrt 2 * a / s
      | 1, 0, 0 => 2 * Real.sqrt 2 * a / s | 1, 1, 1 => 2 * Real.sqrt 2 * a / s
      | _, _, _ => 0 := by
    intro i a' b'; dsimp only [M1]; rw [e22_orthoA_d1_d2 c x0 i i a' b']
    fin_cases i <;> fin_cases a' <;> fin_cases b' <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, zero_add, zero_sub, mul_zero] <;>
      (first | ring1 | (field_simp [hs_ne]; ring1))
  have hM2_val : ∀ i j a' b', M2 i j a' b' =
      match i.val, j.val, a'.val, b'.val with
      | 0, 0, 0, 0 => 2 * c ^ 2 / s ^ 3 | 0, 0, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 1, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 2, 2, 0, 0 => 2 / s | 2, 2, 1, 1 => 2 / s
      | 0, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 0, 0, 0 => 2 * c ^ 2 / s ^ 3
      | 0, 1, 1, 1 => -2 * c ^ 2 / s ^ 3 | 1, 0, 1, 1 => -2 * c ^ 2 / s ^ 3
      | 0, 2, 0, 1 => 2 / s | 2, 0, 0, 1 => 2 / s
      | 0, 2, 1, 0 => 2 / s | 2, 0, 1, 0 => 2 / s
      | _, _, _, _ => 0 := by
    intro i j a' b'; dsimp only [M2]
    rw [e22_orthoA_d2 c x0 i j a' b', Fin.sum_univ_two]; simp only [hM1_val]
    have ht_sq : (2 * Real.sqrt 2 * a / s) ^ 2 = 8 * a ^ 2 / s ^ 2 := by
      rw [div_pow, show (2 * Real.sqrt 2 * a) ^ 2 = 4 * Real.sqrt 2 ^ 2 * a ^ 2 by ring, hs2_sq]; ring
    have h4_sub : 4 - 2 * (8 * a ^ 2 / s ^ 2) = 4 * c ^ 2 / s ^ 2 := by
      have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
      rw [eq_div_iff hs2_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hs2_ne, hs_sq]; ring
    have h_pos : (2 * s)⁻¹ * (4 - 2 * (2 * Real.sqrt 2 * a / s) ^ 2) = 2 * c ^ 2 / s ^ 3 := by
      rw [ht_sq, h4_sub, inv_mul_eq_div, div_div]; field_simp [hs_ne]; ring
    have h_neg : (2 * s)⁻¹ * (-4 + 2 * (2 * Real.sqrt 2 * a / s) ^ 2) = -2 * c ^ 2 / s ^ 3 := by
      calc (2 * s)⁻¹ * (-4 + 2 * (2 * Real.sqrt 2 * a / s) ^ 2)
          = -((2 * s)⁻¹ * (4 - 2 * (2 * Real.sqrt 2 * a / s) ^ 2)) := by ring
        _ = -(2 * c ^ 2 / s ^ 3) := by rw [h_pos]
        _ = -2 * c ^ 2 / s ^ 3 := by ring
    fin_cases i <;> fin_cases j <;> fin_cases a' <;> fin_cases b' <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      (first
        | ring1
        | (rw [← h_pos]; ring1)
        | (rw [← h_neg]; ring1)
        | (rw [inv_mul_eq_div]; field_simp [hs_ne]; ring1))
  have hK_d1 : ∀ i r q, partDeriv i (fun y => arcsinhOrthoK c y r q) x0 =
      match i.val, r.val, q.val with
      | 0, 0, 1 => 2 * Real.sqrt 2 * a / s | 0, 1, 0 => 2 * Real.sqrt 2 * a / s
      | 1, 0, 0 => 2 * Real.sqrt 2 * a / s | 1, 1, 1 => 2 * Real.sqrt 2 * a / s
      | 1, 2, 2 => 2 * Real.sqrt 2 * a / s
      | _, _, _ => 0 := by
    intro i r q; rw [hd1K]
    change (match r.val, q.val with
      | 0, 0 => (M1 i 0 0 + M1 i 1 1) / 2 | 1, 1 => (M1 i 0 0 + M1 i 1 1) / 2
      | 2, 2 => (M1 i 0 0 + M1 i 1 1) / 2 | 0, 1 => (M1 i 0 0 - M1 i 1 1) / 2
      | 1, 0 => (M1 i 0 0 - M1 i 1 1) / 2 | 0, 2 => M1 i 0 1 | 2, 0 => M1 i 0 1 | _, _ => 0) = _
    fin_cases i <;> fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp only [hM1_val] <;> ring
  have hK_d2 : ∀ i j r q, partDeriv i (partDeriv j (fun y => arcsinhOrthoK c y r q)) x0 =
      match i.val, j.val, r.val, q.val with
      | 0, 0, 0, 0 => 2 * c ^ 2 / s ^ 3 | 0, 0, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 0, 0, 2, 2 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 0, 0 => 2 * c ^ 2 / s ^ 3 | 1, 1, 1, 1 => 2 * c ^ 2 / s ^ 3
      | 1, 1, 2, 2 => 2 * c ^ 2 / s ^ 3
      | 2, 2, 0, 0 => 2 / s | 2, 2, 1, 1 => 2 / s | 2, 2, 2, 2 => 2 / s
      | 0, 1, 0, 1 => 2 * c ^ 2 / s ^ 3 | 0, 1, 1, 0 => 2 * c ^ 2 / s ^ 3
      | 1, 0, 0, 1 => 2 * c ^ 2 / s ^ 3 | 1, 0, 1, 0 => 2 * c ^ 2 / s ^ 3
      | 0, 2, 0, 2 => 2 / s | 0, 2, 2, 0 => 2 / s
      | 2, 0, 0, 2 => 2 / s | 2, 0, 2, 0 => 2 / s
      | _, _, _, _ => 0 := by
    intro i j r q; rw [hd2K]
    change (match r.val, q.val with
      | 0, 0 => (M2 i j 0 0 + M2 i j 1 1) / 2 | 1, 1 => (M2 i j 0 0 + M2 i j 1 1) / 2
      | 2, 2 => (M2 i j 0 0 + M2 i j 1 1) / 2 | 0, 1 => (M2 i j 0 0 - M2 i j 1 1) / 2
      | 1, 0 => (M2 i j 0 0 - M2 i j 1 1) / 2 | 0, 2 => M2 i j 0 1 | 2, 0 => M2 i j 0 1 | _, _ => 0) = _
    fin_cases r <;> fin_cases q <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      (first
        | (fin_cases i <;> fin_cases j <;>
            dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
            simp only [hM2_val] <;> ring))
  have hK01_val : K01 = 0 := by
    rw [hK01_eq]; unfold secCurvCoord; rw [hRiem 0 1 1 0, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply, hs_ne]; try (field_simp [hs_ne]; ring)
  have hK02_val : K02 = -(2 * a ^ 2) / s ^ 3 := by
    rw [hK02_eq]; unfold secCurvCoord; rw [hRiem 0 2 2 0, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply]; field_simp [hs_ne]; ring_nf; simp only [hs2_sq, hs_sq]; ring
  have hK12_val : K12 = 2 * c ^ 2 / s ^ 3 := by
    rw [hK12_eq]; unfold secCurvCoord; rw [hRiem 1 2 2 1, hGT0]
    simp_rw [hK_d1, hK_d2, Fin.sum_univ_three]
    simp [Matrix.smul_apply]; field_simp [hs_ne]; ring_nf; simp only [hs2_sq, hs_sq]; ring
  have hRscal_val : Rscal = 4 * (c ^ 2 - a ^ 2) / s ^ 3 := by
    dsimp only [Rscal]; rw [hK01_val, hK02_val, hK12_val]; ring
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have hsq_iff : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u < v ↔ u ^ 2 < v ^ 2) := fun u v hu hv =>
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hpos_iff : 0 < Rscal ↔ |a| < c := by
    rw [hRscal_val, div_pos_iff_of_pos_right hs3_pos, hsq_iff |a| c (abs_nonneg a) (le_of_lt hc), sq_abs]
    constructor <;> intro h <;> linarith
  have hzero_iff : Rscal = 0 ↔ |a| = c := by
    rw [hRscal_val, div_eq_zero_iff, or_iff_left (ne_of_gt hs3_pos)]
    constructor
    · intro h; nlinarith [sq_abs a, abs_nonneg a, hc]
    · intro h; nlinarith [sq_abs a]
  have hneg_iff : Rscal < 0 ↔ c < |a| := by
    rw [hRscal_val, div_neg_iff, or_iff_right (by intro h; linarith [h.2]),
      hsq_iff c |a| (le_of_lt hc) (abs_nonneg a), sq_abs]
    constructor
    · intro h; linarith
    · intro h; exact ⟨by linarith, hs3_pos⟩
  refine ⟨hK01_val, hK02_val, fun ha => by
    rw [hK02_val]; exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero ha]) hs3_pos,
    hK12_val, by rw [hK12_val]; positivity, hRscal_val, hpos_iff, hzero_iff, hneg_iff, fun ha => ?_⟩
  have hsc : Filter.Tendsto (fun t : ℝ => arcsinhScale t a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * |a|)) := by
    have hc0 : Continuous (fun t : ℝ => Real.sqrt (4 * a ^ 2 + t ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))
    have h := (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hv : Real.sqrt (4 * a ^ 2 + (0 : ℝ) ^ 2) = 2 * |a| := by
      rw [show 4 * a ^ 2 + (0 : ℝ) ^ 2 = (2 * |a|) ^ 2 by nlinarith [sq_abs a],
        Real.sqrt_sq (by positivity)]
    rwa [hv] at h
  have ha_abs_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨?_, ?_, ?_⟩
  · have h := (tendsto_const_nhds (x := -(2 * a ^ 2))).div (hsc.pow 3) (by positivity)
    have hv : -(2 * a ^ 2) / (2 * |a|) ^ 3 = -(1 / (4 * |a|)) := by
      have habs : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      rw [habs]; field_simp [ne_of_gt ha_abs_pos]; ring
    rwa [hv] at h
  · have hn : Filter.Tendsto (fun t : ℝ => 2 * t ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc0 : Continuous (fun t : ℝ => 2 * t ^ 2) := continuous_const.mul (continuous_pow 2)
      simpa using (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hn.div (hsc.pow 3) (by positivity)
  · have hn : Filter.Tendsto (fun t : ℝ => 4 * (t ^ 2 - a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(4 * a ^ 2))) := by
      have hc0 : Continuous (fun t : ℝ => 4 * (t ^ 2 - a ^ 2)) :=
        continuous_const.mul ((continuous_pow 2).sub continuous_const)
      simpa using (hc0.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have h := hn.div (hsc.pow 3) (by positivity)
    have hv : -(4 * a ^ 2) / (2 * |a|) ^ 3 = -(1 / (2 * |a|)) := by
      have habs : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      rw [habs]; field_simp [ne_of_gt ha_abs_pos]; ring
    rwa [hv] at h

/-- Exact rational witnesses for the indefinite sign-flip phase transition:
- `(c = 3, a = 2)`: `K(u_+, E₂) = -8/125 < 0`, `K(u_-, E₂) = 18/125 > 0`, `R_scal = 4/25 > 0`;
- `(c = 1, a = 3)`: `K(u_+, E₂) = -18/(37√37) < 0`, `K(u_-, E₂) = 2/(37√37) > 0`, `R_scal = -32/(37√37) < 0`. -/
theorem arcsinhG_antiscalar_witnesses :
    let uPlus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0]
    let uMinus : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹, 0]
    let e2 : Fin 3 → ℝ := ![0, 0, 1]
    (let g := fun y : Fin 3 → ℝ => arcsinhG 3 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 3 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![2, -2, 0]
     secCurvPlane g K uPlus e2 x = -(8 / 125 : ℝ) ∧
     secCurvPlane g K uMinus e2 x = (18 / 125 : ℝ) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) = (4 / 25 : ℝ)) ∧
    (let g := fun y : Fin 3 → ℝ => arcsinhG 1 (WithLp.toLp 2 y)
     let K := fun y : Fin 3 → ℝ => arcsinhK 1 (WithLp.toLp 2 y)
     let x : Fin 3 → ℝ := ![3, -3, 0]
     secCurvPlane g K uPlus e2 x = -(18 / (37 * Real.sqrt 37)) ∧
     secCurvPlane g K uMinus e2 x = 2 / (37 * Real.sqrt 37) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) = -(32 / (37 * Real.sqrt 37)) ∧
     2 * (secCurvPlane g K uPlus uMinus x + secCurvPlane g K uPlus e2 x +
       secCurvPlane g K uMinus e2 x) < 0) := by
  intro uPlus uMinus e2
  constructor
  · rcases arcsinhG_antiscalar_line_curvature (c := 3) (by norm_num) 2 with
      ⟨_, h02, _, h12, _, hR, _, _, _, _⟩
    have hs : arcsinhScale 3 2 = 5 := by
      unfold arcsinhScale; rw [show (4 : ℝ) * 2 ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨?_, ?_, ?_⟩
    · rw [h02, hs]; norm_num
    · rw [h12, hs]; norm_num
    · rw [hR, hs]; norm_num
  · rcases arcsinhG_antiscalar_line_curvature (c := 1) (by norm_num) 3 with
      ⟨_, h02, _, h12, _, hR, _, _, hneg, _⟩
    have hs : arcsinhScale 1 3 = Real.sqrt 37 := by unfold arcsinhScale; norm_num
    have hs3 : Real.sqrt 37 ^ 3 = 37 * Real.sqrt 37 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Real.sq_sqrt (by norm_num)]
    refine ⟨?_, ?_, ?_, hneg.mpr (by norm_num)⟩
    · rw [h02, hs, hs3]; ring
    · rw [h12, hs, hs3]; ring
    · rw [hR, hs, hs3]; ring

/-! ### 5. Global 2D Traceless Slice Gaussian Curvature & Deficit-Angle `π` Gauss-Bonnet Integral -/

/-- Induced 2D conformal metric on the traceless slice `t = 0` (`P = [[u, v], [v, -u]] / √2`). -/
noncomputable def tracelessSliceG (c : ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Inverse of `tracelessSliceG`. -/
noncomputable def tracelessSliceK (c : ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt (2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- **Global 2D Traceless Slice Gaussian Curvature & Exact Deficit-Angle `π` Gauss-Bonnet Integral**:
1. For ALL `c > 0` and `(u, v) ∈ ℝ²`, `arcsinhOrthoG c ![0, u, v] = (2(u²+v²)+c²)^{-1/2} I₃`.
2. Directly from E21's 2D Levi-Civita / Riemann `secCurvCoord`, proves:
   `K_slice(u, v) = 2 c² / (2(u² + v²) + c²)^{3/2} > 0` everywhere (matching `K(u_-, E₂)` at `P = diag(a, -a)`!).
3. Exact radial Gauss-Bonnet integral: for all `c > 0, R ≥ 0`,
   `∫ r in 0..R, K_slice(r) · (2r²+c²)^{-1/2} · 2π r = π (1 - c²/(2R²+c²)) → π` as `R → ∞`
   (independent of `c` — smooth cone of deficit angle `π`!). -/
theorem arcsinh_traceless_slice_curvature_and_gauss_bonnet {c : ℝ} (hc : 0 < c) :
    (∀ u v : ℝ, arcsinhOrthoG c ![0, u, v] =
      (Real.sqrt (2 * (u ^ 2 + v ^ 2) + c ^ 2))⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ y : Fin 2 → ℝ,
      let u := 2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2
      secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y =
        2 * c ^ 2 / Real.sqrt u ^ 3 ∧
      0 < secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y) ∧
    (∀ R : ℝ,
      ∫ r in (0 : ℝ)..R,
        (2 * c ^ 2 / Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 3) *
        (Real.sqrt (2 * r ^ 2 + c ^ 2))⁻¹ * (2 * Real.pi * r) =
      Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2))) ∧
    Filter.Tendsto (fun R : ℝ => Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2)))
      Filter.atTop (nhds Real.pi) := by
  have hslice_3d : ∀ u v : ℝ, arcsinhOrthoG c ![0, u, v] =
      (Real.sqrt (2 * (u ^ 2 + v ^ 2) + c ^ 2))⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun u v => by
    have h01 : (![0, u, v] : Fin 3 → ℝ) 0 * (![0, u, v] : Fin 3 → ℝ) 1 = 0 := by simp
    have hQ := orthoMatQ_symm_and_sq.2
    have hA : orthoA c ![0, u, v] = (2 * (u ^ 2 + v ^ 2) + c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [orthoA, Matrix.smul_apply] <;> ring
    set s := Real.sqrt (2 * (u ^ 2 + v ^ 2) + c ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg u, sq_nonneg v, sq_pos_of_pos hc])
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hCH := (arcsinhM_cayley_hamilton hc (WithLp.toLp 2 (orthoMatQ.mulVec ![0, u, v]))).2.2
    rw [e22_sym2Mat_sqShift2_ortho, hA] at hCH
    have hM0 : orthoM c ![0, u, v] = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      change orthoM c ![0, u, v] = _ at hCH
      rw [hCH]
      set q := 2 * (u ^ 2 + v ^ 2) + c ^ 2
      have hq_nn : 0 ≤ q := by dsimp only [q]; nlinarith [sq_nonneg u, sq_nonneg v, sq_pos_of_pos hc]
      have hD : Real.sqrt (q * q - 0 ^ 2) = q := by
        rw [show q * q - 0 ^ 2 = q ^ 2 by ring, Real.sqrt_sq hq_nn]
      have hS : Real.sqrt (q + q + 2 * q) = 2 * s := by
        rw [show q + q + 2 * q = (2 * s) ^ 2 by dsimp only [s]; nlinarith [Real.sq_sqrt hq_nn],
          Real.sqrt_sq (by positivity)]
      have hsq : q = s ^ 2 := (Real.sq_sqrt hq_nn).symm
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.smul_apply] <;>
        (rw [hsq, show s ^ 2 * s ^ 2 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
          show s ^ 2 + s ^ 2 + 2 * s ^ 2 = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)];
          field_simp [hs_ne]; ring)
    have hK0 : arcsinhOrthoK c ![0, u, v] = s • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [arcsinhOrthoK_eq_explicit hc ![0, u, v], hM0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]
    have hmul : arcsinhOrthoG c ![0, u, v] * arcsinhOrthoK c ![0, u, v] = 1 := by
      set z := WithLp.toLp 2 (orthoMatQ.mulVec ![0, u, v])
      calc (orthoMatQ * arcsinhG c z * orthoMatQ) * (orthoMatQ * arcsinhK c z * orthoMatQ)
          = orthoMatQ * (arcsinhG c z * ((orthoMatQ * orthoMatQ) * arcsinhK c z)) * orthoMatQ := by
              simp only [Matrix.mul_assoc]
        _ = orthoMatQ * (arcsinhG c z * arcsinhK c z) * orthoMatQ := by rw [hQ, Matrix.one_mul]
        _ = 1 := by rw [arcsinhG_mul_arcsinhK hc, Matrix.mul_one, hQ]
    rw [hK0, Matrix.mul_smul, Matrix.mul_one] at hmul
    calc arcsinhOrthoG c ![0, u, v] = s⁻¹ • (s • arcsinhOrthoG c ![0, u, v]) := by
          rw [smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
      _ = s⁻¹ • 1 := by rw [hmul]
  have hcurv : ∀ y : Fin 2 → ℝ,
      let u := 2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2
      secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y = 2 * c ^ 2 / Real.sqrt u ^ 3 ∧
      0 < secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y := by
    intro y u
    set uf : (Fin 2 → ℝ) → ℝ := fun z => 2 * (z 0 ^ 2 + z 1 ^ 2) + c ^ 2
    set sf : (Fin 2 → ℝ) → ℝ := fun z => Real.sqrt (uf z)
    have huf_pos : ∀ z : Fin 2 → ℝ, 0 < uf z := fun z => by
      dsimp only [uf]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_pos_of_pos hc]
    have hsf_pos : ∀ z : Fin 2 → ℝ, 0 < sf z := fun z => Real.sqrt_pos.mpr (huf_pos z)
    have hsf_sq : ∀ z : Fin 2 → ℝ, sf z ^ 2 = uf z := fun z => Real.sq_sqrt (le_of_lt (huf_pos z))
    have hpd_g : ∀ (z : Fin 2 → ℝ) (i a b : Fin 2),
        partDeriv i (fun w => tracelessSliceG c w a b) z =
          if a = b then -(2 * z i) / sf z ^ 3 else 0 := by
      intro z i a b
      have hds : ∀ (j : Fin 2), HasDerivAt (fun t => (sf (Function.update z j t))⁻¹)
          (-(2 * z j) / sf z ^ 3) (z j) := fun j => by
        have hu_d : HasDerivAt (fun t => uf (Function.update z j t)) (4 * z j) (z j) := by
          fin_cases j <;> simp only [uf, Fin.zero_eta, Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          · have h : HasDerivAt (fun t : ℝ => 2 * (t ^ 2 + z 1 ^ 2) + c ^ 2) (4 * z 0) (z 0) :=
              ((((hasDerivAt_pow 2 (z 0)).add_const (z 1 ^ 2)).const_mul 2).add_const (c ^ 2)).congr_deriv (by simp; ring)
            exact h
          · have h : HasDerivAt (fun t : ℝ => 2 * (z 0 ^ 2 + t ^ 2) + c ^ 2) (4 * z 1) (z 1) :=
              ((((hasDerivAt_pow 2 (z 1)).const_add (z 0 ^ 2)).const_mul 2).add_const (c ^ 2)).congr_deriv (by simp; ring)
            exact h
        have hsqrt_d : HasDerivAt (fun t => sf (Function.update z j t)) (2 * z j / sf z) (z j) := by
          have huf_ne : uf (Function.update z j (z j)) ≠ 0 := by
            rw [Function.update_eq_self]; exact ne_of_gt (huf_pos z)
          have h := hu_d.sqrt huf_ne
          exact h.congr_deriv (by rw [Function.update_eq_self]; change _ / (2 * sf z) = _; ring)
        have hsf_ne' : sf (Function.update z j (z j)) ≠ 0 := by
          rw [Function.update_eq_self]; exact ne_of_gt (hsf_pos z)
        exact (hsqrt_d.inv hsf_ne').congr_deriv (by rw [Function.update_eq_self]; field_simp [ne_of_gt (hsf_pos z)])
      fin_cases a <;> fin_cases b <;> fin_cases i <;>
        simp [tracelessSliceG, partDeriv, sf, Matrix.smul_apply]
      · exact (hds 0).deriv
      · exact (hds 1).deriv
      · exact (hds 0).deriv
      · exact (hds 1).deriv
    -- Simpler explicit formula for `christoffel` on ALL `z : Fin 2 → ℝ`
    have hGam : ∀ (z : Fin 2 → ℝ) (k i j : Fin 2),
        christoffel (tracelessSliceG c) (tracelessSliceK c) k i j z =
          match k.val, i.val, j.val with
          | 0, 0, 0 => -z 0 / uf z | 0, 1, 1 => z 0 / uf z
          | 0, 0, 1 => -z 1 / uf z | 0, 1, 0 => -z 1 / uf z
          | 1, 0, 0 => z 1 / uf z | 1, 1, 1 => -z 1 / uf z
          | 1, 0, 1 => -z 0 / uf z | 1, 1, 0 => -z 0 / uf z
          | _, _, _ => 0 := by
      intro z k i j; unfold christoffel
      simp_rw [hpd_g z]
      have hsf_ne : sf z ≠ 0 := ne_of_gt (hsf_pos z)
      have huf_ne : uf z ≠ 0 := ne_of_gt (huf_pos z)
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [tracelessSliceK, Matrix.smul_apply, Matrix.one_apply] <;>
        (field_simp [hsf_ne, huf_ne]; rw [show Real.sqrt (2 * (z 0 ^ 2 + z 1 ^ 2) + c ^ 2) = sf z from rfl, ← hsf_sq z]; ring)
    have hd_q : ∀ (a b : Fin 2),
        (partDeriv a (fun z => -z b / uf z) y = (if a = b then -1 / uf y else 0) + 4 * y a * y b / uf y ^ 2) ∧
        (partDeriv a (fun z => z b / uf z) y = (if a = b then 1 / uf y else 0) - 4 * y a * y b / uf y ^ 2) := by
      intro a b
      have huf_ne : uf y ≠ 0 := ne_of_gt (huf_pos y)
      have hdu : HasDerivAt (fun t => uf (Function.update y a t)) (4 * y a) (y a) := by
        fin_cases a <;> simp only [uf, Fin.zero_eta, Fin.mk_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        · have h : HasDerivAt (fun t : ℝ => 2 * (t ^ 2 + y 1 ^ 2) + c ^ 2) (4 * y 0) (y 0) :=
            ((((hasDerivAt_pow 2 (y 0)).add_const (y 1 ^ 2)).const_mul 2).add_const (c ^ 2)).congr_deriv (by simp; ring)
          exact h
        · have h : HasDerivAt (fun t : ℝ => 2 * (y 0 ^ 2 + t ^ 2) + c ^ 2) (4 * y 1) (y 1) :=
            ((((hasDerivAt_pow 2 (y 1)).const_add (y 0 ^ 2)).const_mul 2).add_const (c ^ 2)).congr_deriv (by simp; ring)
          exact h
      have hdu' : HasDerivAt (fun t => uf (Function.update y a t)) (4 * y a) (y a) := hdu
      have hzb : HasDerivAt (fun t => Function.update y a t b) (if a = b then 1 else 0) (y a) := by
        by_cases hab : a = b
        · subst hab; simpa using hasDerivAt_id (y a)
        · simpa [Function.update_of_ne (Ne.symm hab), hab] using hasDerivAt_const (y a) (y b)
      constructor
      · have hd := (hzb.neg.div hdu' (by rw [Function.update_eq_self]; exact huf_ne)).deriv
        simp only [Pi.neg_apply, Function.update_eq_self] at hd
        exact hd.trans (by split_ifs with hab <;> (try subst hab) <;> field_simp [huf_ne] <;> ring)
      · have hd := (hzb.div hdu' (by rw [Function.update_eq_self]; exact huf_ne)).deriv
        simp only [Function.update_eq_self] at hd
        exact hd.trans (by split_ifs with hab <;> (try subst hab) <;> field_simp [huf_ne]; (try ring))
    have hKval : secCurvCoord (tracelessSliceG c) (tracelessSliceK c) 0 1 y = 2 * c ^ 2 / Real.sqrt u ^ 3 := by
      unfold secCurvCoord riemannDown riemannUp
      simp only [Fin.sum_univ_two, tracelessSliceG, Matrix.smul_apply, Matrix.one_apply,
        ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
        smul_eq_mul, mul_one, mul_zero, zero_mul, add_zero]
      rw [show christoffel (tracelessSliceG c) (tracelessSliceK c) 0 1 1 = fun z => z 0 / uf z from
            funext fun z => hGam z 0 1 1,
          show christoffel (tracelessSliceG c) (tracelessSliceK c) 0 0 1 = fun z => -z 1 / uf z from
            funext fun z => hGam z 0 0 1]
      simp only [hGam y]
      have h00 := hd_q 0 0; have h11 := hd_q 1 1
      simp only [↓reduceIte] at h00 h11
      rw [h00.2, h11.1]
      have hs_ne : sf y ≠ 0 := ne_of_gt (hsf_pos y)
      have hu_ne : uf y ≠ 0 := ne_of_gt (huf_pos y)
      change _ = 2 * c ^ 2 / sf y ^ 3
      field_simp [hs_ne, hu_ne]
      have huf_def : uf y = 2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2 := rfl
      rw [show Real.sqrt (2 * (y 0 ^ 2 + y 1 ^ 2) + c ^ 2) = sf y from rfl]
      ring_nf; rw [show sf y ^ 4 = (sf y ^ 2) ^ 2 by ring, hsf_sq y, huf_def]; ring
    exact ⟨hKval, by rw [hKval]; positivity⟩
  have hint : ∀ R : ℝ,
      ∫ r in (0 : ℝ)..R,
        (2 * c ^ 2 / Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 3) *
        (Real.sqrt (2 * r ^ 2 + c ^ 2))⁻¹ * (2 * Real.pi * r) =
      Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2)) := fun R => by
    set F : ℝ → ℝ := fun r => -(Real.pi * c ^ 2 / (2 * r ^ 2 + c ^ 2))
    have hF_d : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F
        ((2 * c ^ 2 / Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 3) *
         (Real.sqrt (2 * r ^ 2 + c ^ 2))⁻¹ * (2 * Real.pi * r)) r := fun r _ => by
      have hpos : 0 < 2 * r ^ 2 + c ^ 2 := by nlinarith [sq_nonneg r, sq_pos_of_pos hc]
      have hden : HasDerivAt (fun x : ℝ => 2 * x ^ 2 + c ^ 2) (4 * r) r :=
        (((hasDerivAt_pow 2 r).const_mul 2).add_const (c ^ 2)).congr_deriv (by ring)
      have hd := ((hasDerivAt_const r (Real.pi * c ^ 2)).div hden (ne_of_gt hpos)).neg
      refine hd.congr_deriv ?_
      have hsq : Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 2 = 2 * r ^ 2 + c ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      have hsr_ne : Real.sqrt (2 * r ^ 2 + c ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [ne_of_gt hpos, hsr_ne]
      rw [show Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 4 = (Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 2) ^ 2 by ring, hsq]
      ring
    have hcont : Continuous (fun r : ℝ =>
        (2 * c ^ 2 / Real.sqrt (2 * r ^ 2 + c ^ 2) ^ 3) *
        (Real.sqrt (2 * r ^ 2 + c ^ 2))⁻¹ * (2 * Real.pi * r)) := by
      have hsr_c : Continuous (fun r : ℝ => Real.sqrt (2 * r ^ 2 + c ^ 2)) :=
        Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).add continuous_const)
      have hsr_ne : ∀ r : ℝ, Real.sqrt (2 * r ^ 2 + c ^ 2) ≠ 0 :=
        fun r => ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg r, sq_pos_of_pos hc]))
      exact ((continuous_const.div (hsr_c.pow 3) fun r => pow_ne_zero 3 (hsr_ne r)).mul
        (hsr_c.inv₀ hsr_ne)).mul (continuous_const.mul continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hcont.intervalIntegrable 0 R)]
    simp only [F]; field_simp [ne_of_gt hc]; ring
  have hlim : Filter.Tendsto (fun R : ℝ => Real.pi * (1 - c ^ 2 / (2 * R ^ 2 + c ^ 2)))
      Filter.atTop (nhds Real.pi) := by
    have hdiv : Filter.Tendsto (fun R : ℝ => c ^ 2 / (2 * R ^ 2 + c ^ 2)) Filter.atTop (nhds 0) := by
      have hden : Filter.Tendsto (fun R : ℝ => 2 * R ^ 2 + c ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ (c ^ 2)
          ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      exact tendsto_const_nhds.div_atTop hden
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul Real.pi
  exact ⟨hslice_3d, hcurv, hint, hlim⟩

end TheoryLab.NNSubRiemannian
