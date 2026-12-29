import Mathlib
import TheoryLab.NNSubRiemannian.D45MarkovMixingCheegerAndCutoff
import TheoryLab.NNSubRiemannian.D54FluctuationRGCoalescentAndBKT

/-!
# D56 (`D-20`): Hyperbolic Conservation Laws & Harten TVD, Bendixson–Dulac / Van der Pol &
  Hyperbolic Shadowing, Measure-Theoretic Poincaré Recurrence / Hopf Maximal Ergodic / Circle
  Rotation Number (`D56 × D54`), and Fisher's Fundamental Theorem / ESS / Wright–Fisher / Kimura /
  Peskun MCMC Optimality (`D56 × D45`)

## Main Theorems
1. `burgers_shock_rh_lax_and_harten_tvd`:
   - Inviscid Burgers characteristic gradient blowup at `t* = -1 / u₀'(x₀)` vs global smoothness for `u₀' ≥ 0`.
   - Exact Rankine–Hugoniot conservation integral & shock speed `s = (f(u_L) - f(u_R)) / (u_L - u_R)`.
   - Lax entropy condition `f'(u_R) < s < f'(u_L) ↔ u_R < u_L` for ANY strictly convex `C¹` flux `f`.
   - Exact Kružkov/Lax entropy dissipation FTC identity & strict sign separation (`u_R < u_L` vs `u_L < u_R`).
   - Burgers Riemann non-uniqueness (`u_L = 0 < 1 = u_R`): entropy-violating shock vs continuous rarefaction fan.
   - Harten's (1983) TVD lemma & discrete maximum principle on periodic `Fin (N + 1)`.
2. `bendixson_dulac_lienard_and_shadowing`:
   - Exact 2D Green–Divergence identity on rectangles `[a, b] × [c, d]` & Bendixson–Dulac exclusion.
   - General strict-Lyapunov periodic-orbit exclusion.
   - Van der Pol energy balance `E' = μ(1 - x²) y²`, region exclusions, and exact harmonic-balance
     integral `∫₀^{2π} (1 - r² cos² θ) sin² θ dθ = π(1 - r²/4)` pinpointing `r* = 2`.
   - One-sided expanding & two-sided `ℤ` hyperbolic product Shadowing Lemmas on complete metric
     spaces with exact uniqueness and `ℝ` sharpness attaining `ε / (λ - 1)`.
3. `poincare_recurrence_hopf_ergodic_and_rotation` (cross-pillar **`D56 × D54`**):
   - Measure-theoretic Poincaré recurrence (first-return & infinitely-often) on ANY finite measure space.
   - Hopf's maximal ergodic inequality `0 ≤ ∫_{E_N} f dμ` (with exact equivalence to `max_{1≤k≤N} S_k f > 0`).
   - Poincaré–Arnold circle rotation number via **`D54.fekete_renewal_and_kingman_coalescent`**:
     existence, uniform `1/n` convergence rate, `ρ(f^[k]) = k ρ(f)`, periodic points `p/q`,
     irrational-rotation non-existence of periodic points, and monotone degree-1 semi-conjugacy invariance.
4. `fisher_ess_wright_fisher_and_peskun` (cross-pillar **`D56 × D45`**):
   - Fisher's Fundamental Theorem of Natural Selection (general symmetric `W` & frequency-independent `f`).
   - Maynard Smith–Price ESS punctured-neighborhood strict stability & KL Lyapunov decay (ALL `n`,
     interior or boundary `p*`) + exact `2×2` Hawk–Dove bifurcation at `V = C`.
   - Wright–Fisher exact neutral martingale, heterozygosity decay `(1 - 1/M)^t H_0`, fixation variance
     convergence `→ p₀(1 - p₀)`, and Kimura (1962) exact fixation formula (`½ u'' + s u' = 0`).
   - Peskun (1973) MCMC Optimality Theorem reusing **`D45.dirichlet`** & **`D45.reversible_dirichlet_and_l2_mixing`**:
     Dirichlet-form dominance, spectral-gap monotonicity, Poisson-equation solvability on `π^⊥` for
     irreducible chains, asymptotic variance dominance `v(f, P₁) ≤ v(f, P₂)`, and Metropolis–Hastings
     detailed balance & strict optimality over Barker's rule.
5. `burgers_shadowing_ergodic_peskun_d56_witness`: concrete numerical witnesses for all 4 parts.
-/

open Filter Topology MeasureTheory BigOperators
open scoped Matrix

namespace TheoryLab.NNSubRiemannian.D56

noncomputable section

/-! ### Part 1: Hyperbolic Conservation Laws, Rankine–Hugoniot, Lax Entropy & Harten TVD -/

/-- Rankine–Hugoniot shock speed for flux `f` between states `uL` and `uR`. -/
def rhSpeed (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  (f uL - f uR) / (uL - uR)

/-- Burgers continuous rarefaction fan for `uL = 0, uR = 1`. -/
def burgersRaref (x t : ℝ) : ℝ :=
  max 0 (min 1 (x / t))

/-- Periodic total variation on `Fin (N + 1)`. -/
def periodicTV {N : ℕ} (u : Fin (N + 1) → ℝ) : ℝ :=
  ∑ i : Fin (N + 1), |u (i + 1) - u i|

/-- One-step conservative incremental finite-volume update on periodic `Fin (N + 1)`. -/
def hartenStep {N : ℕ} (C D u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  u i + C i * (u (i + 1) - u i) - D (i - 1) * (u i - u (i - 1))

private lemma strictConvex_hasDerivAt_bounds {f f' : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ Set.univ f) (hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u)
    {x y : ℝ} (hxy : x < y) :
    f' x < (f y - f x) / (y - x) ∧ (f y - f x) / (y - x) < f' y := by
  have hyx : 0 < y - x := by linarith
  have hslope_mono : ∀ a b : ℝ, a < b → f' a ≤ (f b - f a) / (b - a) ∧
      (f b - f a) / (b - a) ≤ f' b := by
    intro a b hab
    have hba : 0 < b - a := by linarith
    have hleft : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f (a + t * (b - a)) - f a) / (t * (b - a)) ≤
        (f b - f a) / (b - a) := by
      intro t ht
      have hc := hconv.convexOn.2 (Set.mem_univ a) (Set.mem_univ b)
        (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
      simp only [smul_eq_mul] at hc
      have heq : (1 - t) * a + t * b = a + t * (b - a) := by ring
      rw [heq] at hc
      rw [div_le_div_iff₀ (mul_pos ht.1 hba) hba]
      nlinarith
    have htendL : Tendsto (fun t : ℝ => (f (a + t * (b - a)) - f a) / (t * (b - a)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' a)) := by
      have hsub := ((by rw [zero_mul, add_zero]; exact hderiv a : HasDerivAt f (f' a) (a + 0 * (b - a))).comp 0 (((hasDerivAt_id' 0).mul_const (b - a)).const_add a)).tendsto_slope_zero_right
      have hsimp : (fun t : ℝ => t⁻¹ • (f (a + t * (b - a)) - f a)) =
          (fun t : ℝ => (b - a) * ((f (a + t * (b - a)) - f a) / (t * (b - a)))) := by
        ext t; simp only [smul_eq_mul]; field_simp [hba.ne']
      have hdiv := hsub.const_mul (b - a)⁻¹
      have hl : (b - a)⁻¹ * (f' a * (1 * (b - a))) = f' a := by field_simp [hba.ne']
      rw [hl] at hdiv
      refine hdiv.congr fun t => ?_
      simp only [smul_eq_mul, zero_add, zero_mul, add_zero]; field_simp [hba.ne']
    have h1 : f' a ≤ (f b - f a) / (b - a) :=
      le_of_tendsto htendL (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
        exact hleft t ⟨ht0, ht1⟩)
    have hright : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (f b - f a) / (b - a) ≤
        (f b - f (b - t * (b - a))) / (t * (b - a)) := by
      intro t ht
      have hc := hconv.convexOn.2 (Set.mem_univ a) (Set.mem_univ b)
        ht.1.le (by linarith [ht.2] : 0 ≤ 1 - t) (by ring)
      simp only [smul_eq_mul] at hc
      have heq : t * a + (1 - t) * b = b - t * (b - a) := by ring
      rw [heq] at hc
      rw [div_le_div_iff₀ hba (mul_pos ht.1 hba)]
      nlinarith
    have htendR : Tendsto (fun t : ℝ => (f b - f (b - t * (b - a))) / (t * (b - a)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' b)) := by
      have hcomp := (by rw [zero_mul, sub_zero]; exact hderiv b : HasDerivAt f (f' b) (b - 0 * (b - a))).comp 0 ((hasDerivAt_const 0 b).sub ((hasDerivAt_id' 0).mul_const (b - a)))
      have hsub := hcomp.tendsto_slope_zero_right
      have hdiv := hsub.const_mul (-(b - a)⁻¹)
      have hl : -(b - a)⁻¹ * (f' b * (0 - 1 * (b - a))) = f' b := by field_simp [hba.ne']
      rw [hl] at hdiv
      refine hdiv.congr fun t => ?_
      simp only [smul_eq_mul, zero_add, zero_mul, sub_zero]; field_simp [hba.ne']; ring
    have h2 : (f b - f a) / (b - a) ≤ f' b :=
      ge_of_tendsto htendR (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht0 ht1
        exact hright t ⟨ht0, ht1⟩)
    exact ⟨h1, h2⟩
  set m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  have hmid : f m < (f x + f y) / 2 := by
    have hc := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (ne_of_lt hxy)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = m := by dsimp [m]; ring
    rw [this] at hc; linarith
  have hs1 : (f m - f x) / (m - x) < (f y - f x) / (y - x) := by
    rw [div_lt_div_iff₀ (by linarith) hyx]; dsimp [m]; nlinarith
  have hs2 : (f y - f x) / (y - x) < (f y - f m) / (y - m) := by
    rw [div_lt_div_iff₀ hyx (by linarith)]; dsimp [m]; nlinarith
  exact ⟨lt_of_le_of_lt (hslope_mono x m hxm).1 hs1,
    lt_of_lt_of_le hs2 (hslope_mono m y hmy).2⟩

private lemma piecewise_step_integral {uL uR a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∫ x in a..b, (if x < c then uL else uR) = (c - a) * uL + (b - c) * uR := by
  have hi1 : IntervalIntegrable (fun x : ℝ => if x < c then uL else uR) volume a c := by
    refine (intervalIntegrable_const (μ := volume) (c := uL)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
      rw [ae_iff]; simp [Real.volume_singleton]
    filter_upwards [hne] with x hx hmem
    rw [Set.uIoc_of_le hac] at hmem
    exact (if_pos (lt_of_le_of_ne hmem.2 hx)).symm
  have hi2 : IntervalIntegrable (fun x : ℝ => if x < c then uL else uR) volume c b := by
    refine (intervalIntegrable_const (μ := volume) (c := uR)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hmem
    rw [Set.uIoc_of_le hcb] at hmem
    exact (if_neg (not_lt.mpr hmem.1.le)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hL : ∫ x in a..c, (if x < c then uL else uR) = (c - a) * uL := by
    have : ∫ x in a..c, (if x < c then uL else uR) = ∫ _ in a..c, uL := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ c := by rw [ae_iff]; simp [Real.volume_singleton]
      filter_upwards [hne] with x hx hmem
      rw [Set.uIoc_of_le hac] at hmem
      exact if_pos (lt_of_le_of_ne hmem.2 hx)
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
  have hR : ∫ x in c..b, (if x < c then uL else uR) = (b - c) * uR := by
    have : ∫ x in c..b, (if x < c then uL else uR) = ∫ _ in c..b, uR := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with x hmem
      rw [Set.uIoc_of_le hcb] at hmem
      exact if_neg (not_lt.mpr hmem.1.le)
    rw [this, intervalIntegral.integral_const, smul_eq_mul]
  rw [hL, hR]

/-- **Theorem 1 (`D56` / `D-20`): Inviscid Burgers Blowup, Rankine–Hugoniot Shock Speed,
Lax & Kružkov Entropy Conditions, Riemann Non-Uniqueness, and Harten's (1983) TVD Lemma**. -/
theorem burgers_shock_rh_lax_and_harten_tvd :
    -- (1) Burgers characteristic gradient blowup vs. global smoothness
    (∀ m : ℝ, m < 0 →
      let tStar := -1 / m
      0 < tStar ∧
      (∀ t ∈ Set.Ico (0 : ℝ) tStar,
        0 < 1 + t * m ∧
        HasDerivAt (fun s : ℝ => m / (1 + s * m)) (-(m ^ 2) / (1 + t * m) ^ 2) t ∧
        -(m ^ 2) / (1 + t * m) ^ 2 < 0) ∧
      Tendsto (fun t : ℝ => m / (1 + t * m)) (nhdsWithin tStar (Set.Iio tStar)) atBot) ∧
    (∀ m t : ℝ, 0 ≤ m → 0 ≤ t →
      1 ≤ 1 + t * m ∧ 0 ≤ m / (1 + t * m) ∧ m / (1 + t * m) ≤ m) ∧
    -- (2) Rankine–Hugoniot conservation integral & shock speed iff
    (∀ (f : ℝ → ℝ) (uL uR s a b t : ℝ), uL ≠ uR → a < s * t → s * t < b →
      (HasDerivAt (fun τ : ℝ => ∫ x in a..b, if x < s * τ then uL else uR) (f uL - f uR) t ↔
        s = rhSpeed f uL uR)) ∧
    -- (3) Lax entropy condition iff uR < uL for ANY strictly convex C¹ flux f
    (∀ (f f' : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → uL ≠ uR →
      (f' uR < rhSpeed f uL uR ∧ rhSpeed f uL uR < f' uL ↔ uR < uL)) ∧
    -- (4) Exact Kružkov/Lax entropy dissipation identity & strict sign separation
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) → Continuous η'' →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      s * (η uL - η uR) + (q uR - q uL) =
        ∫ u in uR..uL, η'' u * (f u - f uR - s * (u - uR))) ∧
    (∀ (f f' η η' η'' q : ℝ → ℝ) (uL uR : ℝ),
      StrictConvexOn ℝ Set.univ f → (∀ u : ℝ, HasDerivAt f (f' u) u) → Continuous f' →
      (∀ u : ℝ, HasDerivAt η (η' u) u) → (∀ u : ℝ, HasDerivAt η' (η'' u) u) →
      Continuous η'' → (∀ u : ℝ, 0 < η'' u) →
      (∀ u : ℝ, HasDerivAt q (η' u * f' u) u) →
      let s := rhSpeed f uL uR
      (uR < uL → s * (η uL - η uR) + (q uR - q uL) < 0) ∧
      (uL < uR → 0 < s * (η uL - η uR) + (q uR - q uL))) ∧
    -- (5) Burgers Riemann non-uniqueness (uL = 0 < 1 = uR): rarefaction fan PDE & exact energy balance
    (∀ x t : ℝ, 0 < t →
      (x < 0 → burgersRaref x t = 0) ∧
      (0 < x → x < t → burgersRaref x t = x / t ∧
        HasDerivAt (fun τ : ℝ => burgersRaref x τ) (-(x / t ^ 2)) t ∧
        HasDerivAt (fun ξ : ℝ => burgersRaref ξ t) (1 / t) x ∧
        (-(x / t ^ 2)) + burgersRaref x t * (1 / t) = 0) ∧
      (t < x → burgersRaref x t = 1)) ∧
    (∀ a b t : ℝ, a < 0 → 0 < t → t < b →
      HasDerivAt (fun τ : ℝ => ∫ x in a..b, (burgersRaref x τ) ^ 2 / 2) (-1 / 3) t) ∧
    -- (6) Harten's (1983) TVD Lemma & discrete maximum principle on periodic Fin (N + 1)
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D i ≤ 1) →
      periodicTV (hartenStep C D u) ≤ periodicTV u) ∧
    (∀ {N : ℕ} (C D u : Fin (N + 1) → ℝ) (m M : ℝ),
      (∀ i, 0 ≤ C i) → (∀ i, 0 ≤ D i) → (∀ i, C i + D (i - 1) ≤ 1) →
      (∀ i, m ≤ u i ∧ u i ≤ M) →
      ∀ i, m ≤ hartenStep C D u i ∧ hartenStep C D u i ≤ M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Blowup
    intro m hm
    have htstar : 0 < -1 / m := div_pos_of_neg_of_neg (by norm_num) hm
    refine ⟨htstar, ?_, ?_⟩
    · intro t ht
      have hpos : 0 < 1 + t * m := by
        have : t < -1 / m := ht.2
        have htm : t * m > -1 := by
          have := mul_lt_mul_of_neg_right this hm
          rwa [show -1 / m * m = -1 by rw [div_mul_cancel₀ _ hm.ne]] at this
        linarith
      have hd : HasDerivAt (fun s : ℝ => m / (1 + s * m)) (-(m ^ 2) / (1 + t * m) ^ 2) t := by
        have hd_den : HasDerivAt (fun s : ℝ => 1 + s * m) m t := by
          simpa using ((hasDerivAt_id t).mul_const m).const_add 1
        exact ((hasDerivAt_const t m).div hd_den hpos.ne').congr_deriv (by ring)
      exact ⟨hpos, hd, div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hpos)⟩
    · have hlin : Tendsto (fun t : ℝ => 1 + t * m)
          (nhdsWithin (-1 / m) (Set.Iio (-1 / m))) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun t : ℝ => 1 + t * m) := by fun_prop
          have h0 : 1 + (-1 / m) * m = 0 := by rw [div_mul_cancel₀ _ hm.ne]; ring
          simpa [h0] using (hc.continuousAt (x := -1 / m)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have htm : t * m > -1 := by
            have := mul_lt_mul_of_neg_right ht hm
            rwa [show -1 / m * m = -1 by rw [div_mul_cancel₀ _ hm.ne]] at this
          show 0 < 1 + t * m; linarith
      have hinv : Tendsto (fun t : ℝ => (1 + t * m)⁻¹)
          (nhdsWithin (-1 / m) (Set.Iio (-1 / m))) atTop :=
        tendsto_inv_nhdsGT_zero.comp hlin
      exact (hinv.const_mul_atTop_of_neg hm).congr fun t => by rw [div_eq_mul_inv]
  · -- (1b) Global smoothness
    intro m t hm ht
    have h1 : 1 ≤ 1 + t * m := by nlinarith
    exact ⟨h1, div_nonneg hm (by linarith), div_le_self hm h1⟩
  · -- (2) Rankine–Hugoniot
    intro f uL uR s a b t hne ha hb
    have hev : (fun τ : ℝ => ∫ x in a..b, if x < s * τ then uL else uR) =ᶠ[nhds t]
        (fun τ : ℝ => (s * τ - a) * uL + (b - s * τ) * uR) := by
      have hcont : Continuous (fun τ : ℝ => s * τ) := by fun_prop
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha hb)] with τ hτ
      exact piecewise_step_integral hτ.1.le hτ.2.le
    have hd_aff : HasDerivAt (fun τ : ℝ => (s * τ - a) * uL + (b - s * τ) * uR)
        (s * (uL - uR)) t := by
      have h1 : HasDerivAt (fun τ : ℝ => (s * τ - a) * uL) (s * uL) t := by
        simpa using (((hasDerivAt_id t).const_mul s).sub_const a).mul_const uL
      have h2 : HasDerivAt (fun τ : ℝ => (b - s * τ) * uR) (-s * uR) t := by
        simpa using ((hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul s)).mul_const uR
      exact (h1.add h2).congr_deriv (by ring)
    have hd := hd_aff.congr_of_eventuallyEq hev
    have hsub : uL - uR ≠ 0 := sub_ne_zero.mpr hne
    constructor
    · intro h
      have heq := hd.unique h
      unfold rhSpeed; rw [eq_div_iff hsub]; linarith
    · intro hs
      refine hd.congr_deriv ?_
      rw [hs, rhSpeed, div_mul_cancel₀ _ hsub]
  · -- (3) Lax entropy condition
    intro f f' uL uR hconv hderiv hne
    have hmono : StrictMono f' := fun x y hxy =>
      (strictConvex_hasDerivAt_bounds hconv hderiv hxy).1.trans
        (strictConvex_hasDerivAt_bounds hconv hderiv hxy).2
    constructor
    · intro ⟨h1, h2⟩
      by_contra hnot
      have hlt : uL < uR := lt_of_le_of_ne (not_lt.mp hnot) hne
      have := hmono hlt; linarith
    · intro hlt
      have hb := strictConvex_hasDerivAt_bounds hconv hderiv hlt
      have hrh : rhSpeed f uL uR = (f uL - f uR) / (uL - uR) := rfl
      rw [hrh]; exact hb
  · -- (4a) Exact Kružkov/Lax FTC identity
    intro f f' η η' η'' q uL uR hf hf'c hη hη' hη''c hq s
    let G : ℝ → ℝ := fun u => q u - s * η u - η' u * (f u - f uR - s * (u - uR))
    have hGd : ∀ u : ℝ, HasDerivAt G (-(η'' u * (f u - f uR - s * (u - uR)))) u := by
      intro u
      have hlin : HasDerivAt (fun v : ℝ => f v - f uR - s * (v - uR)) (f' u - s) u :=
        (((hf u).sub_const _).sub (((hasDerivAt_id' u).sub_const uR).const_mul s)).congr_deriv (by ring)
      exact (((hq u).sub ((hη u).const_mul s)).sub ((hη' u).mul hlin)).congr_deriv (by ring)
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
    have hη'c : Continuous η' := continuous_iff_continuousAt.mpr fun u => (hη' u).continuousAt
    have hint : IntervalIntegrable (fun u : ℝ => -(η'' u * (f u - f uR - s * (u - uR))))
        volume uR uL := by
      refine Continuous.intervalIntegrable ?_ uR uL
      exact (hη''c.mul ((hfc.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const)))).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hGd u) hint
    have hGuR : G uR = q uR - s * η uR := by simp [G]
    have hGuL : G uL = q uL - s * η uL := by
      dsimp only [G, s, rhSpeed]
      by_cases hne : uL = uR
      · subst hne; simp
      · have hsub : uL - uR ≠ 0 := sub_ne_zero.mpr hne
        rw [div_mul_cancel₀ _ hsub]; ring
    rw [intervalIntegral.integral_neg] at hftc
    linarith [hftc, hGuR, hGuL]
  · -- (4b) Strict sign separation
    intro f f' η η' η'' q uL uR hconv hf hf'c hη hη' hη''c hη''pos hq s
    have hG_id : ∀ a b : ℝ, rhSpeed f a b * (η a - η b) + (q b - q a) =
        ∫ u in b..a, η'' u * (f u - f b - rhSpeed f a b * (u - b)) := by
      intro a b
      let G : ℝ → ℝ := fun u => q u - rhSpeed f a b * η u - η' u * (f u - f b - rhSpeed f a b * (u - b))
      have hGd : ∀ u : ℝ, HasDerivAt G (-(η'' u * (f u - f b - rhSpeed f a b * (u - b)))) u := by
        intro u
        have hlin : HasDerivAt (fun v : ℝ => f v - f b - rhSpeed f a b * (v - b))
            (f' u - rhSpeed f a b) u :=
          (((hf u).sub_const _).sub (((hasDerivAt_id' u).sub_const b).const_mul _)).congr_deriv (by ring)
        exact (((hq u).sub ((hη u).const_mul _)).sub ((hη' u).mul hlin)).congr_deriv (by ring)
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
      have hint : IntervalIntegrable (fun u : ℝ => -(η'' u * (f u - f b - rhSpeed f a b * (u - b))))
          volume b a :=
        (hη''c.mul ((hfc.sub continuous_const).sub
          (continuous_const.mul (continuous_id.sub continuous_const)))).neg.intervalIntegrable b a
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hGd u) hint
      have hGb : G b = q b - rhSpeed f a b * η b := by simp [G]
      have hGa : G a = q a - rhSpeed f a b * η a := by
        dsimp only [G, rhSpeed]
        by_cases hne : a = b
        · subst hne; simp
        · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]; ring
      rw [intervalIntegral.integral_neg] at hftc; linarith
    have hneg_int : ∀ a b : ℝ, a < b →
        ∫ u in a..b, η'' u * (f u - f a - rhSpeed f b a * (u - a)) < 0 := by
      intro a b hab
      have hfc : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
      set g : ℝ → ℝ := fun u => -(η'' u * (f u - f a - rhSpeed f b a * (u - a)))
      have hgc : Continuous g :=
        (hη''c.mul ((hfc.sub continuous_const).sub
          (continuous_const.mul (continuous_id.sub continuous_const)))).neg
      have hgnn : ∀ u ∈ Set.Icc a b, 0 ≤ g u := by
        intro u hu
        have ht0 : 0 ≤ (u - a) / (b - a) := div_nonneg (by linarith [hu.1]) (by linarith)
        have ht1 : 0 ≤ 1 - (u - a) / (b - a) := by
          rw [sub_nonneg, div_le_one (by linarith)]; linarith [hu.2]
        have hcv := hconv.convexOn.2 (Set.mem_univ a) (Set.mem_univ b) ht1 ht0 (by ring)
        simp only [smul_eq_mul] at hcv
        have heq : (1 - (u - a) / (b - a)) * a + (u - a) / (b - a) * b = u := by
          field_simp [(by linarith : b - a ≠ 0)]; ring
        rw [heq] at hcv
        have hchord : f u - f a - rhSpeed f b a * (u - a) ≤ 0 := by
          dsimp [rhSpeed]
          have : (u - a) / (b - a) * (f b - f a) = (f b - f a) / (b - a) * (u - a) := by ring
          linarith
        dsimp [g]; exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hη''pos u).le hchord)
      have hm_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hgm_pos : 0 < g ((a + b) / 2) := by
        have hcv := hconv.2 (Set.mem_univ a) (Set.mem_univ b) (ne_of_lt hab)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hcv
        have heq : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
        rw [heq] at hcv
        have hchord : f ((a + b) / 2) - f a - rhSpeed f b a * ((a + b) / 2 - a) < 0 := by
          dsimp [rhSpeed]
          have : (f b - f a) / (b - a) * ((a + b) / 2 - a) = (f b - f a) / 2 := by
            field_simp [(by linarith : b - a ≠ 0)]; ring
          linarith
        dsimp [g]; exact neg_pos.mpr (mul_neg_of_pos_of_neg (hη''pos _) hchord)
      have hpos_int : 0 < ∫ u in a..b, g u :=
        intervalIntegral.integral_pos hab hgc.continuousOn (fun u hu => hgnn u ⟨hu.1.le, hu.2⟩)
          ⟨(a + b) / 2, ⟨hm_mem.1.le, hm_mem.2.le⟩, hgm_pos⟩
      have : ∫ u in a..b, g u = -(∫ u in a..b, η'' u * (f u - f a - rhSpeed f b a * (u - a))) :=
        intervalIntegral.integral_neg
      linarith
    constructor
    · intro hlt; rw [hG_id uL uR]; exact hneg_int uR uL hlt
    · intro hlt
      rw [hG_id uL uR, intervalIntegral.integral_symm]
      have hsym : rhSpeed f uL uR = rhSpeed f uR uL := by
        dsimp [rhSpeed]; rw [show uL - uR = -(uR - uL) by ring,
          show f uL - f uR = -(f uR - f uL) by ring, neg_div_neg_eq]
      have : ∫ u in uL..uR, η'' u * (f u - f uR - rhSpeed f uL uR * (u - uR)) =
          ∫ u in uL..uR, η'' u * (f u - f uL - rhSpeed f uR uL * (u - uL)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        congr 1; rw [hsym]; dsimp [rhSpeed]
        field_simp [(sub_ne_zero.mpr (ne_of_gt hlt))]; ring
      rw [this]; linarith [hneg_int uL uR hlt]
  · -- (5a) Rarefaction fan PDE
    intro x t ht
    refine ⟨?_, ?_, ?_⟩
    · intro hx; unfold burgersRaref
      have : x / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le ht.le
      simp [min_eq_right (by linarith : x / t ≤ 1), max_eq_left this]
    · intro hx0 hxt
      have h01 : 0 ≤ x / t ∧ x / t ≤ 1 := ⟨div_nonneg hx0.le ht.le, (div_le_one ht).mpr hxt.le⟩
      have hval : burgersRaref x t = x / t := by
        unfold burgersRaref; rw [min_eq_right h01.2, max_eq_right h01.1]
      have hev_t : (fun τ : ℝ => burgersRaref x τ) =ᶠ[nhds t] (fun τ : ℝ => x / τ) := by
        filter_upwards [Ioi_mem_nhds hxt] with τ hτ
        have hτpos : 0 < τ := lt_trans hx0 hτ
        unfold burgersRaref
        rw [min_eq_right ((div_le_one hτpos).mpr hτ.le), max_eq_right (div_nonneg hx0.le hτpos.le)]
      have hev_x : (fun ξ : ℝ => burgersRaref ξ t) =ᶠ[nhds x] (fun ξ : ℝ => ξ / t) := by
        filter_upwards [Ioo_mem_nhds hx0 hxt] with ξ hξ
        unfold burgersRaref
        rw [min_eq_right ((div_le_one ht).mpr hξ.2.le), max_eq_right (div_nonneg hξ.1.le ht.le)]
      have hdt : HasDerivAt (fun τ : ℝ => burgersRaref x τ) (-(x / t ^ 2)) t :=
        (((hasDerivAt_const t x).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)).congr_of_eventuallyEq hev_t
      have hdx : HasDerivAt (fun ξ : ℝ => burgersRaref ξ t) (1 / t) x :=
        (((hasDerivAt_id x).div_const t).congr_deriv (by ring)).congr_of_eventuallyEq hev_x
      refine ⟨hval, hdt, hdx, ?_⟩
      rw [hval]; field_simp [ht.ne']; ring
    · intro hx; unfold burgersRaref
      rw [min_eq_left ((one_le_div ht).mpr hx.le), max_eq_right (by norm_num)]
  · -- (5b) Rarefaction fan exact energy balance
    intro a b t ha ht hb
    have hcalc : ∀ τ : ℝ, 0 < τ → τ < b →
        ∫ x in a..b, (burgersRaref x τ) ^ 2 / 2 = b / 2 - τ / 3 := by
      intro τ hτpos hτb
      have hcont : Continuous (fun x : ℝ => (burgersRaref x τ) ^ 2 / 2) := by
        unfold burgersRaref; fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable a 0)
            (hcont.intervalIntegrable 0 b),
          ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 τ)
            (hcont.intervalIntegrable τ b)]
      have h1 : ∫ x in a..0, (burgersRaref x τ) ^ 2 / 2 = 0 := by
        have : ∫ x in a..0, (burgersRaref x τ) ^ 2 / 2 = ∫ _ in a..0, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le ha.le] at hx
          have : x / τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.2 hτpos.le
          simp [burgersRaref, min_eq_right (by linarith : x / τ ≤ 1), max_eq_left this]
        rw [this, intervalIntegral.integral_zero]
      have h2 : ∫ x in 0..τ, (burgersRaref x τ) ^ 2 / 2 = τ / 6 := by
        have : ∫ x in 0..τ, (burgersRaref x τ) ^ 2 / 2 = ∫ x in 0..τ, x ^ 2 / (2 * τ ^ 2) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hτpos.le] at hx
          have h01 : 0 ≤ x / τ ∧ x / τ ≤ 1 := ⟨div_nonneg hx.1 hτpos.le, (div_le_one hτpos).mpr hx.2⟩
          simp [burgersRaref, min_eq_right h01.2, max_eq_right h01.1]; ring
        rw [this]
        have hd : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ => ξ ^ 3 / (6 * τ ^ 2)) (x ^ 2 / (2 * τ ^ 2)) x :=
          fun x => (((hasDerivAt_pow 3 x).div_const (6 * τ ^ 2)).congr_deriv (by ring))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((by fun_prop : Continuous fun x : ℝ => x ^ 2 / (2 * τ ^ 2)).intervalIntegrable 0 τ)]
        field_simp [hτpos.ne']; ring
      have h3 : ∫ x in τ..b, (burgersRaref x τ) ^ 2 / 2 = (b - τ) / 2 := by
        have : ∫ x in τ..b, (burgersRaref x τ) ^ 2 / 2 = ∫ _ in τ..b, (1 / 2 : ℝ) := by
          refine intervalIntegral.integral_congr fun x hx => ?_
          rw [Set.uIcc_of_le hτb.le] at hx
          simp [burgersRaref, min_eq_left ((one_le_div hτpos).mpr hx.1)]
        rw [this, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1, h2, h3]; ring
    have hev : (fun τ : ℝ => ∫ x in a..b, (burgersRaref x τ) ^ 2 / 2) =ᶠ[nhds t]
        (fun τ : ℝ => b / 2 - τ / 3) := by
      filter_upwards [Ioo_mem_nhds ht hb] with τ hτ
      exact hcalc τ hτ.1 hτ.2
    exact (((hasDerivAt_const t (b / 2)).sub ((hasDerivAt_id t).div_const 3)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  · -- (6a) Harten TVD
    intro N C D u hC hD hCD
    let Δ : Fin (N + 1) → ℝ := fun i => u (i + 1) - u i
    have hdiff : ∀ i : Fin (N + 1),
        hartenStep C D u (i + 1) - hartenStep C D u i =
          C (i + 1) * Δ (i + 1) + (1 - C i - D i) * Δ i + D (i - 1) * Δ (i - 1) := by
      intro i; unfold hartenStep; dsimp only [Δ]; simp only [add_sub_cancel_right, sub_add_cancel]; ring
    have hpt : ∀ i : Fin (N + 1),
        |hartenStep C D u (i + 1) - hartenStep C D u i| ≤
          C (i + 1) * |Δ (i + 1)| + (1 - C i - D i) * |Δ i| + D (i - 1) * |Δ (i - 1)| := by
      intro i; rw [hdiff i]
      have h1 := abs_add_le (C (i + 1) * Δ (i + 1) + (1 - C i - D i) * Δ i) (D (i - 1) * Δ (i - 1))
      have h2 := abs_add_le (C (i + 1) * Δ (i + 1)) ((1 - C i - D i) * Δ i)
      rw [abs_mul, abs_of_nonneg (hD (i - 1))] at h1
      rw [abs_mul, abs_of_nonneg (hC (i + 1)), abs_mul, abs_of_nonneg (by linarith [hCD i] : 0 ≤ 1 - C i - D i)] at h2
      linarith
    have hsum_add : ∑ i : Fin (N + 1), C (i + 1) * |Δ (i + 1)| = ∑ i : Fin (N + 1), C i * |Δ i| :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) (fun i => C i * |Δ i|)
    have hsum_sub : ∑ i : Fin (N + 1), D (i - 1) * |Δ (i - 1)| = ∑ i : Fin (N + 1), D i * |Δ i| :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin (N + 1))) (fun i => D i * |Δ i|)
    unfold periodicTV
    calc ∑ i : Fin (N + 1), |hartenStep C D u (i + 1) - hartenStep C D u i|
        ≤ ∑ i : Fin (N + 1), (C (i + 1) * |Δ (i + 1)| + (1 - C i - D i) * |Δ i| +
            D (i - 1) * |Δ (i - 1)|) := Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i, C (i + 1) * |Δ (i + 1)|) + (∑ i, (1 - C i - D i) * |Δ i|) +
            (∑ i, D (i - 1) * |Δ (i - 1)|) := by simp only [Finset.sum_add_distrib]
      _ = (∑ i, C i * |Δ i|) + (∑ i, (1 - C i - D i) * |Δ i|) + (∑ i, D i * |Δ i|) := by
          rw [hsum_add, hsum_sub]
      _ = ∑ i, |Δ i| := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  · -- (6b) Discrete maximum principle
    intro N C D u m M hC hD hCD hu i
    have hconv : hartenStep C D u i =
        (1 - C i - D (i - 1)) * u i + C i * u (i + 1) + D (i - 1) * u (i - 1) := by
      unfold hartenStep; ring
    have hw : 0 ≤ 1 - C i - D (i - 1) := by linarith [hCD i]
    rw [hconv]
    exact ⟨by nlinarith [(hu i).1, (hu (i + 1)).1, (hu (i - 1)).1, hC i, hD (i - 1), hw],
      by nlinarith [(hu i).2, (hu (i + 1)).2, (hu (i - 1)).2, hC i, hD (i - 1), hw]⟩

/-! ### Part 2: Bendixson–Dulac, Van der Pol Limit Cycle & Hyperbolic Shadowing Lemma -/

/-- Exact Van der Pol energy-balance harmonic integral. -/
def vdpHarmonicIntegral (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2 * Real.cos θ ^ 2) * Real.sin θ ^ 2

/-- **Theorem 2 (`D56` / `D-20`): Bendixson–Dulac Rectangle Criterion, Strict-Lyapunov
Exclusion, Van der Pol Limit-Cycle Radius `r* = 2`, and Hyperbolic Orbit Shadowing (1-Sided,
2-Sided `ℤ`, Uniqueness & `ℝ` Sharpness)**. -/
theorem bendixson_dulac_lienard_and_shadowing :
    -- (1) Exact 2D Green–Divergence identity on rectangles & Bendixson–Dulac exclusion
    (∀ (ρF1 ρF2 Px Qy : ℝ × ℝ → ℝ) (a b c d : ℝ), a < b → c < d →
      (∀ x y : ℝ, HasDerivAt (fun x' => ρF1 (x', y)) (Px (x, y)) x) →
      (∀ x y : ℝ, HasDerivAt (fun y' => ρF2 (x, y')) (Qy (x, y)) y) →
      Continuous Px → Continuous Qy →
      (∫ x in a..b, ∫ y in c..d, (Px (x, y) + Qy (x, y))) =
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, 0 < Px (x, y) + Qy (x, y)) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0) ∧
      ((∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, Px (x, y) + Qy (x, y) < 0) →
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) ≠ 0)) ∧
    -- (2) Strict-Lyapunov exclusion of non-constant T-periodic orbits
    (∀ (V V' : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t : ℝ, HasDerivAt V (V' t) t) → Continuous V' →
      (∀ t ∈ Set.Icc (0 : ℝ) T, V' t ≤ 0) →
      (∃ t ∈ Set.Ioo (0 : ℝ) T, V' t < 0) →
      V T ≠ V 0) ∧
    -- (3) Van der Pol energy derivative, region exclusions & exact harmonic-balance radius r* = 2
    (∀ (x y x' y' : ℝ → ℝ) (μ : ℝ),
      (∀ t : ℝ, HasDerivAt x (x' t) t ∧ HasDerivAt y (y' t) t ∧
        x' t = y t ∧ y' t = -x t + μ * (1 - x t ^ 2) * y t) →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x s ^ 2 + y s ^ 2) / 2)
        (μ * (1 - x t ^ 2) * y t ^ 2) t) ∧
    (∀ (x y : ℝ → ℝ) (μ T : ℝ), 0 < T → μ ≠ 0 →
      (∀ t : ℝ, HasDerivAt x (y t) t ∧ HasDerivAt y (-x t + μ * (1 - x t ^ 2) * y t) t) →
      Continuous (fun t : ℝ => (1 - x t ^ 2) * y t ^ 2) →
      x T = x 0 → y T = y 0 →
      (∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2) = 0 ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, |x t| < 1) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0) ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, 1 < |x t|) → ∀ t ∈ Set.Icc (0 : ℝ) T, y t = 0)) ∧
    (∀ r : ℝ, vdpHarmonicIntegral r = Real.pi * (1 - r ^ 2 / 4) ∧
      (0 < r → r < 2 → 0 < vdpHarmonicIntegral r) ∧
      (r = 2 → vdpHarmonicIntegral r = 0) ∧
      (2 < r → vdpHarmonicIntegral r < 0)) ∧
    -- (4) One-sided expanding Hyperbolic Shadowing Lemma on ANY complete metric space X
    (∀ {X : Type*} [MetricSpace X] [CompleteSpace X]
      (f : X → X) (lam ε : ℝ), 1 < lam → 0 ≤ ε →
      Function.Surjective f →
      (∀ x y : X, lam * dist x y ≤ dist (f x) (f y)) →
      ∀ x : ℕ → X, (∀ n : ℕ, dist (f (x n)) (x (n + 1)) ≤ ε) →
      ∃! y0 : X, ∀ n : ℕ, dist (f^[n] y0) (x n) ≤ ε / (lam - 1)) ∧
    -- (5) Two-sided ℤ hyperbolic product Shadowing on ANY X_s × X_u
    (∀ {Xs Xu : Type*} [MetricSpace Xs] [CompleteSpace Xs]
      [MetricSpace Xu] [CompleteSpace Xu]
      (fs : Xs → Xs) (fu : Xu → Xu) (μ ε : ℝ), 0 ≤ μ → μ < 1 → 0 ≤ ε →
      (∀ a b : Xs, dist (fs a) (fs b) ≤ μ * dist a b) →
      Function.Surjective fu →
      (∀ a b : Xu, dist a b ≤ μ * dist (fu a) (fu b)) →
      ∀ (xs : ℤ → Xs) (xu : ℤ → Xu),
      (∀ n : ℤ, dist (fs (xs n)) (xs (n + 1)) ≤ ε) →
      (∀ n : ℤ, dist (fu (xu n)) (xu (n + 1)) ≤ ε) →
      ∃! y : ℤ → Xs × Xu,
        (∀ n : ℤ, y (n + 1) = (fs (y n).1, fu (y n).2)) ∧
        (∀ n : ℤ, dist (y n).1 (xs n) ≤ ε / (1 - μ) ∧
          dist (y n).2 (xu n) ≤ μ * ε / (1 - μ))) ∧
    -- (6) Exact sharpness of ε / (λ - 1) on ℝ
    (∀ lam ε : ℝ, 1 < lam → 0 ≤ ε →
      let f : ℝ → ℝ := fun x => lam * x
      let x : ℕ → ℝ := fun n => ε * (lam ^ n - 1) / (lam - 1)
      let y0 : ℝ := ε / (lam - 1)
      (∀ n : ℕ, dist (f (x n)) (x (n + 1)) = ε) ∧
      (∀ n : ℕ, dist (f^[n] y0) (x n) = ε / (lam - 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) 2D Green–Divergence & Bendixson–Dulac on rectangles
    intro ρF1 ρF2 Px Qy a b c d hab hcd hPx hQy hPxc hQyc
    have hK : IsCompact (Set.uIcc a b ×ˢ Set.uIcc c d) := isCompact_uIcc.prod isCompact_uIcc
    have hintPx : Integrable Px ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
      rw [Measure.prod_restrict]
      exact (hPxc.continuousOn.integrableOn_compact hK).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    have hgreen : (∫ x in a..b, ∫ y in c..d, (Px (x, y) + Qy (x, y))) =
        (∫ y in c..d, (ρF1 (b, y) - ρF1 (a, y))) +
        (∫ x in a..b, (ρF2 (x, d) - ρF2 (x, c))) := by
      have hsplit : ∀ x : ℝ, (∫ y in c..d, (Px (x, y) + Qy (x, y))) =
          (∫ y in c..d, Px (x, y)) + (∫ y in c..d, Qy (x, y)) := fun x =>
        intervalIntegral.integral_add
          ((hPxc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
          ((hQyc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
      simp_rw [hsplit]
      have hi1 : IntervalIntegrable (fun x => ∫ y in c..d, Px (x, y)) volume a b :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => Px (x, y)) hPxc c d).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun x => ∫ y in c..d, Qy (x, y)) volume a b :=
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x y => Qy (x, y)) hQyc c d).intervalIntegrable a b
      rw [intervalIntegral.integral_add hi1 hi2]
      have hswap : (∫ x in a..b, ∫ y in c..d, Px (x, y)) = ∫ y in c..d, ∫ x in a..b, Px (x, y) := by
        simp_rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hcd.le]
        have hintPx' : Integrable (Function.uncurry fun x y => Px (x, y))
            ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
          simpa [Set.uIoc_of_le hab.le, Set.uIoc_of_le hcd.le] using hintPx
        exact MeasureTheory.integral_integral_swap hintPx'
      rw [hswap]
      congr 1
      · refine intervalIntegral.integral_congr fun y _ => ?_
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hPx x y)
          ((hPxc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)
      · refine intervalIntegral.integral_congr fun x _ => ?_
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hQy x y)
          ((hQyc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d)
    refine ⟨hgreen, ?_, ?_⟩
    · intro hpos
      rw [← hgreen]
      have hinner_c : Continuous (fun x => ∫ y in c..d, (Px (x, y) + Qy (x, y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hPxc.add hQyc) c d
      have hinner_pos : ∀ x ∈ Set.Icc a b, 0 < ∫ y in c..d, (Px (x, y) + Qy (x, y)) := by
        intro x hx
        exact intervalIntegral.integral_pos hcd
          ((hPxc.add hQyc).comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun y hy => (hpos x hx y ⟨hy.1.le, hy.2⟩).le)
          ⟨(c + d) / 2, ⟨by linarith, by linarith⟩, hpos x hx _ ⟨by linarith, by linarith⟩⟩
      exact (intervalIntegral.integral_pos hab hinner_c.continuousOn
        (fun x hx => (hinner_pos x ⟨hx.1.le, hx.2⟩).le)
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hinner_pos _ ⟨by linarith, by linarith⟩⟩).ne'
    · intro hneg
      rw [← hgreen]
      have hinner_c : Continuous (fun x => ∫ y in c..d, (Px (x, y) + Qy (x, y))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hPxc.add hQyc) c d
      have hinner_neg : ∀ x ∈ Set.Icc a b, ∫ y in c..d, (Px (x, y) + Qy (x, y)) < 0 := by
        intro x hx
        have hpos : 0 < ∫ y in c..d, -(Px (x, y) + Qy (x, y)) :=
          intervalIntegral.integral_pos hcd
            ((hPxc.add hQyc).neg.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun y hy => neg_nonneg.mpr (hneg x hx y ⟨hy.1.le, hy.2⟩).le)
            ⟨(c + d) / 2, ⟨by linarith, by linarith⟩,
              neg_pos.mpr (hneg x hx _ ⟨by linarith, by linarith⟩)⟩
        rw [intervalIntegral.integral_neg] at hpos; linarith
      have hpos : 0 < ∫ x in a..b, -(∫ y in c..d, (Px (x, y) + Qy (x, y))) :=
        intervalIntegral.integral_pos hab hinner_c.neg.continuousOn
          (fun x hx => neg_nonneg.mpr (hinner_neg x ⟨hx.1.le, hx.2⟩).le)
          ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, neg_pos.mpr (hinner_neg _ ⟨by linarith, by linarith⟩)⟩
      rw [intervalIntegral.integral_neg] at hpos; linarith
  · -- (2) Strict-Lyapunov exclusion
    intro V V' T hT hV hV'c hle ⟨t0, ht0, hlt⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hV t) (hV'c.intervalIntegrable 0 T)
    have hpos : 0 < ∫ t in (0 : ℝ)..T, -V' t :=
      intervalIntegral.integral_pos hT hV'c.neg.continuousOn
        (fun t ht => neg_nonneg.mpr (hle t ⟨ht.1.le, ht.2⟩))
        ⟨t0, ⟨ht0.1.le, ht0.2.le⟩, neg_pos.mpr hlt⟩
    rw [intervalIntegral.integral_neg] at hpos; linarith
  · -- (3a) Van der Pol energy derivative
    intro x y x' y' μ hode t
    obtain ⟨hx, hy, hx', hy'⟩ := hode t
    have h := (((hx.pow 2).add (hy.pow 2)).div_const 2)
    refine h.congr_deriv ?_; rw [hx', hy']; ring
  · -- (3b) Van der Pol region exclusions
    intro x y μ T hT hμ hode hcont hxT hyT
    have hEd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (x s ^ 2 + y s ^ 2) / 2)
        (μ * (1 - x t ^ 2) * y t ^ 2) t := fun t => by
      obtain ⟨hx, hy⟩ := hode t
      exact (((hx.pow 2).add (hy.pow 2)).div_const 2).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hEd t)
      ((by simpa [mul_assoc] using (continuous_const.mul hcont) : Continuous fun t : ℝ => μ * (1 - x t ^ 2) * y t ^ 2).intervalIntegrable 0 T)
    have hEeq : (x T ^ 2 + y T ^ 2) / 2 = (x 0 ^ 2 + y 0 ^ 2) / 2 := by rw [hxT, hyT]
    have hmul0 : μ * ∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2 = 0 := by
      have : ∫ t in (0 : ℝ)..T, μ * (1 - x t ^ 2) * y t ^ 2 =
          μ * ∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2 := by
        simpa [mul_assoc] using intervalIntegral.integral_const_mul μ
          (fun t : ℝ => (1 - x t ^ 2) * y t ^ 2)
      linarith
    have hint0 : (∫ t in (0 : ℝ)..T, (1 - x t ^ 2) * y t ^ 2) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hμ
    refine ⟨hint0, ?_, ?_⟩
    · intro hin t ht
      by_contra hynz
      have hpos_pt : 0 < (1 - x t ^ 2) * y t ^ 2 := by
        have hx2 : x t ^ 2 < 1 := by
          have := hin t ht; rw [abs_lt] at this; nlinarith
        exact mul_pos (by linarith) (sq_pos_of_ne_zero hynz)
      have hpos := intervalIntegral.integral_pos hT hcont.continuousOn
        (fun s hs => mul_nonneg (by
          have := hin s ⟨hs.1.le, hs.2⟩; rw [abs_lt] at this; nlinarith) (sq_nonneg _))
        ⟨t, ht, hpos_pt⟩
      linarith
    · intro hout t ht
      by_contra hynz
      have hneg_pt : (1 - x t ^ 2) * y t ^ 2 < 0 := by
        have hx2 : 1 < x t ^ 2 := by
          have := hout t ht; rcases lt_abs.mp this with h | h <;> nlinarith
        exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hynz)
      have hpos := intervalIntegral.integral_pos hT hcont.neg.continuousOn
        (fun s hs => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by
          have := hout s ⟨hs.1.le, hs.2⟩; rcases lt_abs.mp this with h | h <;> nlinarith) (sq_nonneg _)))
        ⟨t, ht, neg_pos.mpr hneg_pt⟩
      rw [intervalIntegral.integral_neg] at hpos; linarith
  · -- (3c) Exact Van der Pol harmonic integral
    intro r
    have hval : vdpHarmonicIntegral r = Real.pi * (1 - r ^ 2 / 4) := by
      unfold vdpHarmonicIntegral
      let F : ℝ → ℝ := fun θ => (1 / 2 - r ^ 2 / 8) * θ - Real.sin (2 * θ) / 4 +
        r ^ 2 * Real.sin (4 * θ) / 32
      have hFd : ∀ θ : ℝ, HasDerivAt F ((1 - r ^ 2 * Real.cos θ ^ 2) * Real.sin θ ^ 2) θ := by
        intro θ
        have h1 : HasDerivAt (fun t : ℝ => (1 / 2 - r ^ 2 / 8) * t) (1 / 2 - r ^ 2 / 8) θ := by
          simpa using (hasDerivAt_id θ).const_mul (1 / 2 - r ^ 2 / 8)
        have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ :=
          (((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).div_const 4).congr_deriv
            (by ring)
        have h3 : HasDerivAt (fun t : ℝ => r ^ 2 * Real.sin (4 * t) / 32)
            (r ^ 2 * Real.cos (4 * θ) / 8) θ :=
          ((((Real.hasDerivAt_sin (4 * θ)).comp θ ((hasDerivAt_id θ).const_mul 4)).const_mul
            (r ^ 2)).div_const 32).congr_deriv (by ring)
        refine ((h1.sub h2).add h3).congr_deriv ?_
        have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
        have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
          rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
        have hpy : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
        rw [hc4, hc2, hpy]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFd θ)
        ((by fun_prop : Continuous fun θ : ℝ => (1 - r ^ 2 * Real.cos θ ^ 2) * Real.sin θ ^ 2).intervalIntegrable _ _)]
      simp only [F, mul_zero, Real.sin_zero, zero_div, sub_zero, add_zero]
      have hs4 : Real.sin (4 * (2 * Real.pi)) = 0 := by
        rw [show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
      have hs2 : Real.sin (2 * (2 * Real.pi)) = 0 := by
        rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
      rw [hs2, hs4]; ring
    exact ⟨hval,
      fun hr0 hr2 => by rw [hval]; exact mul_pos Real.pi_pos (by nlinarith),
      fun hr => by rw [hval, hr]; ring,
      fun hr => by rw [hval]; exact mul_neg_of_pos_of_neg Real.pi_pos (by nlinarith)⟩
  · -- (4) One-sided expanding shadowing on ANY complete metric space
    intro X _ _ f lam ε hlam hε hsurj hexp x hps
    have hlam_pos : 0 < lam := by linarith
    let g : X → X := Function.surjInv hsurj
    have hfg : ∀ z : X, f (g z) = z := Function.surjInv_eq hsurj
    have hg_lip : ∀ a b : X, dist (g a) (g b) ≤ lam⁻¹ * dist a b := fun a b => by
      have h := hexp (g a) (g b); rw [hfg, hfg] at h
      rw [inv_mul_eq_div, le_div_iff₀ hlam_pos, mul_comm]; exact h
    have hg_iter_lip : ∀ (k : ℕ) (a b : X), dist (g^[k] a) (g^[k] b) ≤ (lam⁻¹) ^ k * dist a b := by
      intro k; induction k with
      | zero => intro a b; simp
      | succ k ih =>
        intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
        calc dist (g (g^[k] a)) (g (g^[k] b)) ≤ lam⁻¹ * dist (g^[k] a) (g^[k] b) := hg_lip _ _
          _ ≤ lam⁻¹ * ((lam⁻¹) ^ k * dist a b) :=
              mul_le_mul_of_nonneg_left (ih a b) (inv_nonneg.mpr hlam_pos.le)
          _ = lam⁻¹ * (lam⁻¹) ^ k * dist a b := by ring
    have hgf_eq : ∀ z : X, g (f z) = z := fun z => by
      have h := hexp (g (f z)) z; rw [hfg] at h
      have hm : (lam - 1) * dist (g (f z)) z ≤ 0 := by rw [sub_mul, one_mul]; linarith
      exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hm (by linarith)) dist_nonneg)
    have hr_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
    have hr_nn : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
    let zseq : ℕ → ℕ → X := fun n k => g^[k] (x (n + k))
    have hstep : ∀ n k : ℕ, dist (zseq n k) (zseq n (k + 1)) ≤ (lam⁻¹ * ε) * (lam⁻¹) ^ k := by
      intro n k
      dsimp only [zseq]
      rw [Function.iterate_succ_apply, show n + (k + 1) = n + k + 1 by omega]
      calc dist (g^[k] (x (n + k))) (g^[k] (g (x (n + k + 1))))
          ≤ (lam⁻¹) ^ k * dist (x (n + k)) (g (x (n + k + 1))) := hg_iter_lip k _ _
        _ ≤ (lam⁻¹) ^ k * (lam⁻¹ * dist (f (x (n + k))) (x (n + k + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_nn k)
            simpa [hgf_eq] using hg_lip (f (x (n + k))) (x (n + k + 1))
        _ ≤ (lam⁻¹) ^ k * (lam⁻¹ * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hps (n + k)) hr_nn) (pow_nonneg hr_nn k)
        _ = (lam⁻¹ * ε) * (lam⁻¹) ^ k := by ring
    have hcauchy : ∀ n : ℕ, CauchySeq (zseq n) := fun n =>
      cauchySeq_of_le_geometric lam⁻¹ (lam⁻¹ * ε) hr_lt (hstep n)
    haveI : Nonempty X := ⟨x 0⟩
    let y : ℕ → X := fun n => limUnder atTop (zseq n)
    have hy_tend : ∀ n : ℕ, Tendsto (zseq n) atTop (nhds (y n)) := fun n =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy n))
    -- Clean proof WITHOUT assuming f continuous: show g (y (n + 1)) = y n, then apply f!
    have hg_cont : Continuous g :=
      (LipschitzWith.of_dist_le_mul (K := ⟨lam⁻¹, hr_nn⟩) hg_lip).continuous
    have hg_eq : ∀ n : ℕ, g (y (n + 1)) = y n := by
      intro n
      have h1 : Tendsto (fun k : ℕ => g (zseq (n + 1) k)) atTop (nhds (g (y (n + 1)))) :=
        hg_cont.continuousAt.tendsto.comp (hy_tend (n + 1))
      have h2 : (fun k : ℕ => g (zseq (n + 1) k)) = (fun k : ℕ => zseq n (k + 1)) := by
        ext k; dsimp only [zseq]; rw [Function.iterate_succ_apply', show n + 1 + k = n + (k + 1) by omega]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 ((hy_tend n).comp (tendsto_add_atTop_nat 1))
    have hfy : ∀ n : ℕ, f (y n) = y (n + 1) := fun n => by rw [← hg_eq n, hfg]
    have hy_iter : ∀ n : ℕ, f^[n] (y 0) = y n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hfy n]
    have hbound : ∀ n : ℕ, dist (y n) (x n) ≤ ε / (lam - 1) := fun n => by
      have h := dist_le_of_le_geometric_of_tendsto lam⁻¹ (lam⁻¹ * ε) hr_lt (hstep n) (hy_tend n) 0
      simp only [zseq, Nat.add_zero, Function.iterate_zero_apply, pow_zero, mul_one] at h
      rw [dist_comm] at h
      refine h.trans_eq ?_
      field_simp [(by linarith : lam - 1 ≠ 0), hlam_pos.ne']
    refine ⟨y 0, fun n => by rw [hy_iter n]; exact hbound n, ?_⟩
    intro z hz
    have hgrow : ∀ n : ℕ, lam ^ n * dist z (y 0) ≤ 2 * (ε / (lam - 1)) := by
      intro n
      have hiter : lam ^ n * dist z (y 0) ≤ dist (f^[n] z) (f^[n] (y 0)) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
          calc lam * lam ^ n * dist z (y 0) = lam * (lam ^ n * dist z (y 0)) := by ring
            _ ≤ lam * dist (f^[n] z) (f^[n] (y 0)) := mul_le_mul_of_nonneg_left ih hlam_pos.le
            _ ≤ dist (f (f^[n] z)) (f (f^[n] (y 0))) := hexp _ _
      have ht := dist_triangle (f^[n] z) (x n) (f^[n] (y 0))
      rw [hy_iter n] at ht hiter
      rw [dist_comm (x n) (y n)] at ht
      linarith [hz n, hbound n]
    by_contra hne
    have hdpos : 0 < dist z (y 0) := dist_pos.mpr hne
    have htend : Tendsto (fun n : ℕ => lam ^ n * dist z (y 0)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hlam).atTop_mul_const hdpos
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (2 * (ε / (lam - 1)))).exists
    linarith [hgrow n]
  · -- (5) Two-sided ℤ hyperbolic product shadowing
    intro Xs Xu _ _ _ _ fs fu μ ε hμ0 hμ1 hε hfs hfu_surj hfu_exp xs xu hps hpu
    -- Stable coordinate: forward limit of fs^[k] (xs (n - k))
    have hfs_iter : ∀ (k : ℕ) (a b : Xs), dist (fs^[k] a) (fs^[k] b) ≤ μ ^ k * dist a b := by
      intro k; induction k with
      | zero => intro a b; simp
      | succ k ih =>
        intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
        exact (hfs _ _).trans ((mul_le_mul_of_nonneg_left (ih a b) hμ0).trans_eq (by ring))
    let sseq : ℤ → ℕ → Xs := fun n k => fs^[k] (xs (n - k))
    have hs_step : ∀ (n : ℤ) (k : ℕ), dist (sseq n k) (sseq n (k + 1)) ≤ ε * μ ^ k := by
      intro n k; dsimp only [sseq]
      rw [Function.iterate_succ_apply, show n - ((k + 1 : ℕ) : ℤ) = n - k - 1 by push_cast; ring]
      calc dist (fs^[k] (xs (n - k))) (fs^[k] (fs (xs (n - k - 1))))
          ≤ μ ^ k * dist (xs (n - k)) (fs (xs (n - k - 1))) := hfs_iter k _ _
        _ = μ ^ k * dist (fs (xs (n - k - 1))) (xs (n - k - 1 + 1)) := by
            rw [dist_comm, sub_add_cancel]
        _ ≤ μ ^ k * ε := mul_le_mul_of_nonneg_left (hps (n - k - 1)) (pow_nonneg hμ0 k)
        _ = ε * μ ^ k := by ring
    haveI : Nonempty Xs := ⟨xs 0⟩
    let ys : ℤ → Xs := fun n => limUnder atTop (sseq n)
    have hys_t : ∀ n : ℤ, Tendsto (sseq n) atTop (nhds (ys n)) := fun n =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric μ ε hμ1 (hs_step n)))
    have hfs_cont : Continuous fs := (LipschitzWith.of_dist_le_mul (K := ⟨μ, hμ0⟩) hfs).continuous
    have hys_dyn : ∀ n : ℤ, ys (n + 1) = fs (ys n) := fun n => by
      have h1 := hfs_cont.continuousAt.tendsto.comp (hys_t n)
      have h2 : (fun k : ℕ => fs (sseq n k)) = (fun k : ℕ => sseq (n + 1) (k + 1)) := by
        ext k; dsimp only [sseq]; rw [Function.iterate_succ_apply']
        congr 2; push_cast; ring
      rw [Function.comp_def, h2] at h1
      exact tendsto_nhds_unique ((hys_t (n + 1)).comp (tendsto_add_atTop_nat 1)) h1
    have hys_bd : ∀ n : ℤ, dist (ys n) (xs n) ≤ ε / (1 - μ) := fun n => by
      have h := dist_le_of_le_geometric_of_tendsto μ ε hμ1 (hs_step n) (hys_t n) 0
      simp only [sseq, Nat.cast_zero, sub_zero, Function.iterate_zero_apply, pow_zero, mul_one] at h
      rwa [dist_comm] at h
    -- Unstable coordinate: backward limit of gu^[k] (xu (n + k))
    let gu : Xu → Xu := Function.surjInv hfu_surj
    have hfu_gu : ∀ z : Xu, fu (gu z) = z := Function.surjInv_eq hfu_surj
    have hgu_lip : ∀ a b : Xu, dist (gu a) (gu b) ≤ μ * dist a b := fun a b => by
      have h := hfu_exp (gu a) (gu b); rwa [hfu_gu, hfu_gu] at h
    have hgu_fu : ∀ z : Xu, gu (fu z) = z := fun z => by
      have h := hfu_exp (gu (fu z)) z; rw [hfu_gu] at h
      have hm : (1 - μ) * dist (gu (fu z)) z ≤ 0 := by rw [sub_mul, one_mul]; linarith
      exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hm (by linarith)) dist_nonneg)
    have hgu_iter : ∀ (k : ℕ) (a b : Xu), dist (gu^[k] a) (gu^[k] b) ≤ μ ^ k * dist a b := by
      intro k; induction k with
      | zero => intro a b; simp
      | succ k ih =>
        intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
        exact (hgu_lip _ _).trans ((mul_le_mul_of_nonneg_left (ih a b) hμ0).trans_eq (by ring))
    let useq : ℤ → ℕ → Xu := fun n k => gu^[k] (xu (n + k))
    have hu_step : ∀ (n : ℤ) (k : ℕ), dist (useq n k) (useq n (k + 1)) ≤ (μ * ε) * μ ^ k := by
      intro n k; dsimp only [useq]
      rw [Function.iterate_succ_apply, show n + ((k + 1 : ℕ) : ℤ) = n + k + 1 by push_cast; ring]
      calc dist (gu^[k] (xu (n + k))) (gu^[k] (gu (xu (n + k + 1))))
          ≤ μ ^ k * dist (xu (n + k)) (gu (xu (n + k + 1))) := hgu_iter k _ _
        _ ≤ μ ^ k * (μ * dist (fu (xu (n + k))) (xu (n + k + 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hμ0 k)
            simpa [hgu_fu] using hgu_lip (fu (xu (n + k))) (xu (n + k + 1))
        _ ≤ μ ^ k * (μ * ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpu (n + k)) hμ0) (pow_nonneg hμ0 k)
        _ = (μ * ε) * μ ^ k := by ring
    haveI : Nonempty Xu := ⟨xu 0⟩
    let yu : ℤ → Xu := fun n => limUnder atTop (useq n)
    have hyu_t : ∀ n : ℤ, Tendsto (useq n) atTop (nhds (yu n)) := fun n =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric μ (μ * ε) hμ1 (hu_step n)))
    have hgu_cont : Continuous gu := (LipschitzWith.of_dist_le_mul (K := ⟨μ, hμ0⟩) hgu_lip).continuous
    have hyu_dyn : ∀ n : ℤ, yu (n + 1) = fu (yu n) := fun n => by
      have h1 := hgu_cont.continuousAt.tendsto.comp (hyu_t (n + 1))
      have h2 : (fun k : ℕ => gu (useq (n + 1) k)) = (fun k : ℕ => useq n (k + 1)) := by
        ext k; dsimp only [useq]; rw [Function.iterate_succ_apply']
        congr 2; push_cast; ring
      rw [Function.comp_def, h2] at h1
      have hgeq : gu (yu (n + 1)) = yu n :=
        tendsto_nhds_unique h1 ((hyu_t n).comp (tendsto_add_atTop_nat 1))
      rw [← hgeq, hfu_gu]
    have hyu_bd : ∀ n : ℤ, dist (yu n) (xu n) ≤ μ * ε / (1 - μ) := fun n => by
      have h := dist_le_of_le_geometric_of_tendsto μ (μ * ε) hμ1 (hu_step n) (hyu_t n) 0
      simp only [useq, Nat.cast_zero, add_zero, Function.iterate_zero_apply, pow_zero, mul_one] at h
      rwa [dist_comm] at h
    refine ⟨fun n => (ys n, yu n),
      ⟨fun n => Prod.ext (hys_dyn n) (hyu_dyn n), fun n => ⟨hys_bd n, hyu_bd n⟩⟩, ?_⟩
    intro w ⟨hwd, hwb⟩
    funext n; apply Prod.ext
    · -- Stable uniqueness: dist (w n).1 (ys n) ≤ μ^k * (2 ε / (1-μ)) → 0
      have hle : ∀ k : ℕ, dist (w n).1 (ys n) ≤ μ ^ k * (2 * (ε / (1 - μ))) := fun k => by
        have hstep_b : ∀ (j : ℕ) (m : ℤ),
            dist (w (m + j)).1 (ys (m + j)) ≤ μ ^ j * dist (w m).1 (ys m) := by
          intro j; induction j with
          | zero => intro m; simp
          | succ j ih =>
            intro m
            have hd1 : (w (m + (j : ℤ) + 1)).1 = fs (w (m + j)).1 := congrArg Prod.fst (hwd (m + j))
            rw [show m + ((j + 1 : ℕ) : ℤ) = m + (j : ℤ) + 1 by push_cast; ring, hd1, hys_dyn (m + (j : ℤ)), pow_succ']
            exact (hfs _ _).trans ((mul_le_mul_of_nonneg_left (ih m) hμ0).trans_eq (by ring))
        have h1 := hstep_b k (n - k)
        rw [show n - (k : ℤ) + k = n by ring] at h1
        have ht := dist_triangle (w (n - k)).1 (xs (n - k)) (ys (n - k))
        rw [dist_comm (xs (n - k)) (ys (n - k))] at ht
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hwb (n - k)).1, hys_bd (n - k)]) (pow_nonneg hμ0 k))
      have htend : Tendsto (fun k : ℕ => μ ^ k * (2 * (ε / (1 - μ)))) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const (2 * (ε / (1 - μ)))
      exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) dist_nonneg)
    · -- Unstable uniqueness: dist (w n).2 (yu n) ≤ μ^k * (2 μ ε / (1-μ)) → 0
      have hle : ∀ k : ℕ, dist (w n).2 (yu n) ≤ μ ^ k * (2 * (μ * ε / (1 - μ))) := fun k => by
        have hstep_f : ∀ (j : ℕ) (m : ℤ),
            dist (w m).2 (yu m) ≤ μ ^ j * dist (w (m + j)).2 (yu (m + j)) := by
          intro j; induction j with
          | zero => intro m; simp
          | succ j ih =>
            intro m
            have hd1 : (w (m + 1)).2 = fu (w m).2 := congrArg Prod.snd (hwd m)
            have h0 := hfu_exp (w m).2 (yu m)
            rw [← hd1, ← hyu_dyn m] at h0
            rw [pow_succ']
            calc dist (w m).2 (yu m) ≤ μ * dist (w (m + 1)).2 (yu (m + 1)) := h0
              _ ≤ μ * (μ ^ j * dist (w (m + 1 + j)).2 (yu (m + 1 + j))) :=
                  mul_le_mul_of_nonneg_left (ih (m + 1)) hμ0
              _ = μ * μ ^ j * dist (w (m + (j + 1 : ℕ))).2 (yu (m + (j + 1 : ℕ))) := by
                  rw [show m + 1 + (j : ℤ) = m + ((j + 1 : ℕ) : ℤ) by push_cast; ring]; ring
        have h1 := hstep_f k n
        have ht := dist_triangle (w (n + k)).2 (xu (n + k)) (yu (n + k))
        rw [dist_comm (xu (n + k)) (yu (n + k))] at ht
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by linarith [(hwb (n + k)).2, hyu_bd (n + k)]) (pow_nonneg hμ0 k))
      have htend : Tendsto (fun k : ℕ => μ ^ k * (2 * (μ * ε / (1 - μ)))) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const (2 * (μ * ε / (1 - μ)))
      exact dist_eq_zero.mp (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) dist_nonneg)
  · -- (6) Sharpness on ℝ
    intro lam ε hlam hε
    have hne : lam - 1 ≠ 0 := by linarith
    have hiter : ∀ n : ℕ, (fun x : ℝ => lam * x)^[n] (ε / (lam - 1)) = lam ^ n * (ε / (lam - 1)) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ring
    refine ⟨fun n => ?_, fun n => ?_⟩
    · rw [Real.dist_eq, show lam * (ε * (lam ^ n - 1) / (lam - 1)) -
        ε * (lam ^ (n + 1) - 1) / (lam - 1) = -ε by rw [pow_succ']; field_simp [hne]; ring,
        abs_neg, abs_of_nonneg hε]
    · rw [hiter n, Real.dist_eq, show lam ^ n * (ε / (lam - 1)) -
        ε * (lam ^ n - 1) / (lam - 1) = ε / (lam - 1) by field_simp [hne]; ring,
        abs_of_nonneg (div_nonneg hε (by linarith))]

/-! ### Part 3: Measure-Theoretic Poincaré Recurrence, Hopf Ergodic Lemma & Rotation Number -/

/-- Recursive positive maximal partial sum `M_N⁺(x) = max(0, max_{1 ≤ k ≤ N} S_k f(x))`. -/
def ergMaxPos {α : Type*} (T : α → α) (f : α → ℝ) : ℕ → α → ℝ
  | 0, _ => 0
  | N + 1, x => max 0 (f x + ergMaxPos T f N (T x))

/-- Birkhoff partial sum `S_k f(x) = ∑_{j=0}^{k-1} f(T^j x)`. -/
def ergSum {α : Type*} (T : α → α) (f : α → ℝ) (k : ℕ) (x : α) : ℝ :=
  ∑ j ∈ Finset.range k, f (T^[j] x)

/-- Upper displacement sequence `a_n(f) = sup_{x ∈ ℝ} (f^[n](x) - x)` for circle lifts. -/
noncomputable def circleSupDisp (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ x : ℝ, y = f^[n] x - x}

/-- Poincaré–Arnold rotation number `ρ(f) = inf_{m ≥ 1} a_m(f) / m`. -/
noncomputable def rotationNumber (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = circleSupDisp f m / (m : ℝ)}

private lemma deg1_iter {f : ℝ → ℝ} (hdeg : ∀ x : ℝ, f (x + 1) = f x + 1) :
    ∀ (n : ℕ) (x : ℝ), f^[n] (x + 1) = f^[n] x + 1 := by
  intro n; induction n with
  | zero => intro x; simp
  | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hdeg]

private lemma deg1_iter_int {f : ℝ → ℝ} (hdeg : ∀ x : ℝ, f (x + 1) = f x + 1) :
    ∀ (n : ℕ) (k : ℤ) (x : ℝ), f^[n] (x + k) = f^[n] x + k := by
  intro n k x
  have h1 := deg1_iter hdeg n
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [show x + ((i : ℝ) + 1) = (x + i) + 1 by ring, h1, ih]; ring
  | pred i ih =>
    push_cast at ih ⊢
    have hstep := h1 (x - i - 1)
    rw [show x - i - 1 + 1 = x - i by ring] at hstep
    have ih' : f^[n] (x - (i : ℝ)) = f^[n] x - (i : ℝ) := by simpa [sub_eq_add_neg] using ih
    rw [show x + (-(i : ℝ) - 1) = x - (i : ℝ) - 1 by ring]; linarith

private lemma deg1_disp_bound {f : ℝ → ℝ} (hmono : Monotone f)
    (hdeg : ∀ x : ℝ, f (x + 1) = f x + 1) (n : ℕ) (x y : ℝ) :
    |(f^[n] x - x) - (f^[n] y - y)| ≤ 1 := by
  have hm : Monotone (f^[n]) := hmono.iterate n
  have hstep : ∀ u v : ℝ, u ≤ v → v ≤ u + 1 → |(f^[n] u - u) - (f^[n] v - v)| ≤ 1 := by
    intro u v huv hvu
    have h1 : f^[n] u ≤ f^[n] v := hm huv
    have h2 : f^[n] v ≤ f^[n] u + 1 := by
      rw [← deg1_iter hdeg n u]; exact hm hvu
    rw [abs_le]; constructor <;> linarith
  set k : ℤ := ⌊y - x⌋
  have hkx : x + k ≤ y := by linarith [Int.floor_le (y - x)]
  have hkx1 : y ≤ (x + k) + 1 := by linarith [Int.lt_floor_add_one (y - x)]
  have hper : f^[n] (x + k) - (x + k) = f^[n] x - x := by rw [deg1_iter_int hdeg n k x]; ring
  rw [← hper]; exact hstep (x + k) y hkx hkx1

private lemma circle_rot_spec {f : ℝ → ℝ} (hmono : Monotone f)
    (hdeg : ∀ x : ℝ, f (x + 1) = f x + 1) :
    Tendsto (fun n : ℕ => circleSupDisp f n / (n : ℝ)) atTop (nhds (rotationNumber f)) ∧
    (∀ (n : ℕ) (x : ℝ), 1 ≤ n → |(f^[n] x - x) / (n : ℝ) - rotationNumber f| ≤ 1 / (n : ℝ)) ∧
    (∀ x : ℝ, Tendsto (fun n : ℕ => (f^[n] x - x) / (n : ℝ)) atTop (nhds (rotationNumber f))) := by
  have hbdd_hi : ∀ n : ℕ, BddAbove {y : ℝ | ∃ x : ℝ, y = f^[n] x - x} := fun n =>
    ⟨f^[n] 0 + 1, by rintro _ ⟨x, rfl⟩; have := deg1_disp_bound hmono hdeg n x 0; rw [abs_le] at this; linarith⟩
  have hne : ∀ n : ℕ, ({y : ℝ | ∃ x : ℝ, y = f^[n] x - x}).Nonempty := fun n => ⟨f^[n] 0 - 0, 0, rfl⟩
  have hsub : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      circleSupDisp f (m + n) ≤ circleSupDisp f m + circleSupDisp f n := by
    intro m n _ _
    refine csSup_le (hne (m + n)) ?_
    rintro _ ⟨x, rfl⟩
    rw [Function.iterate_add_apply]
    have h1 : f^[m] (f^[n] x) - f^[n] x ≤ circleSupDisp f m := le_csSup (hbdd_hi m) ⟨f^[n] x, rfl⟩
    have h2 : f^[n] x - x ≤ circleSupDisp f n := le_csSup (hbdd_hi n) ⟨x, rfl⟩
    linarith
  have hlow : ∀ n : ℕ, 1 ≤ n → f 0 - 1 ≤ circleSupDisp f n / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    have hind : ∀ k : ℕ, (k : ℝ) * (f 0 - 1) ≤ f^[k] 0 - 0 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have h1 := deg1_disp_bound hmono hdeg 1 (f^[k] 0) 0
        simp only [Function.iterate_one, sub_zero] at h1
        rw [abs_le] at h1; push_cast; linarith
    dsimp only [circleSupDisp]; exact (by linarith [hind n] : (f 0 - 1) * (n : ℝ) ≤ f^[n] 0 - 0).trans (le_csSup (hbdd_hi n) ⟨0, rfl⟩)
  have hfek : Tendsto (fun n : ℕ => circleSupDisp f n / (n : ℝ)) atTop (nhds (rotationNumber f)) :=
    (TheoryLab.NNSubRiemannian.D54.fekete_renewal_and_kingman_coalescent (S := Unit)).1
      (circleSupDisp f) (f 0 - 1) hsub hlow
  have hrate : ∀ (n : ℕ) (x : ℝ), 1 ≤ n →
      |(f^[n] x - x) / (n : ℝ) - rotationNumber f| ≤ 1 / (n : ℝ) := by
    intro n x hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrho_le : rotationNumber f ≤ circleSupDisp f n / (n : ℝ) :=
      csInf_le ⟨f 0 - 1, by rintro _ ⟨m, hm, rfl⟩; exact hlow m hm⟩ ⟨n, hn, rfl⟩
    have hx_le : f^[n] x - x ≤ circleSupDisp f n := le_csSup (hbdd_hi n) ⟨x, rfl⟩
    have hdiff_le : circleSupDisp f n - (f^[n] x - x) ≤ 1 := by
      have h : circleSupDisp f n ≤ (f^[n] x - x) + 1 :=
        csSup_le (hne n) fun _ ⟨y, hy⟩ => by
          subst hy; have := deg1_disp_bound hmono hdeg n y x; rw [abs_le] at this; linarith
      linarith
    have hmul_lo : ∀ k : ℕ, 1 ≤ k → (f^[n] x - x) / (n : ℝ) - 1 / (n : ℝ) ≤
        circleSupDisp f (k * n) / ((k * n : ℕ) : ℝ) := by
      intro k hk
      have hind : ∀ j : ℕ, (j : ℝ) * (f^[n] x - x - 1) ≤ f^[j * n] x - x := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
          have hb := (abs_le.mp (deg1_disp_bound hmono hdeg n (f^[j * n] x) x)).1
          have hcast : ((j + 1 : ℕ) : ℝ) * (f^[n] x - x - 1) = (j : ℝ) * (f^[n] x - x - 1) + (f^[n] x - x - 1) := by push_cast; ring
          linarith
      have h1 : (k : ℝ) * (f^[n] x - x - 1) ≤ circleSupDisp f (k * n) :=
        (hind k).trans (le_csSup (hbdd_hi (k * n)) ⟨x, rfl⟩)
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      calc (f^[n] x - x) / (n : ℝ) - 1 / (n : ℝ)
          = (k : ℝ) * (f^[n] x - x - 1) / ((k : ℝ) * (n : ℝ)) := by field_simp [hk_pos.ne', hn_pos.ne']
        _ ≤ circleSupDisp f (k * n) / ((k * n : ℕ) : ℝ) := by
            push_cast; exact div_le_div_of_nonneg_right h1 (by positivity)
    have htend_sub : Tendsto (fun k : ℕ => circleSupDisp f (k * n) / ((k * n : ℕ) : ℝ))
        atTop (nhds (rotationNumber f)) :=
      hfek.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k hn)⟩)
    have hlo_rho : (f^[n] x - x) / (n : ℝ) - 1 / (n : ℝ) ≤ rotationNumber f :=
      ge_of_tendsto htend_sub (by
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk; exact hmul_lo k hk)
    rw [abs_le]
    constructor
    · have : circleSupDisp f n / (n : ℝ) - 1 / (n : ℝ) ≤ (f^[n] x - x) / (n : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      linarith
    · linarith
  refine ⟨hfek, hrate, fun x => ?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun n => norm_nonneg _)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn; simpa [Real.norm_eq_abs] using hrate n x hn)
    tendsto_one_div_atTop_nhds_zero_nat)

/-- **Theorem 3 (`D56` / `D-20` — Cross-Pillar `D56 × D54`): Measure-Theoretic Poincaré Recurrence,
Hopf's Maximal Ergodic Inequality, and Poincaré–Arnold Circle Rotation Number** (reusing
`D54.fekete_renewal_and_kingman_coalescent`). -/
theorem poincare_recurrence_hopf_ergodic_and_rotation :
    -- (1) Measure-theoretic Poincaré recurrence (first-return & infinitely-often)
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (A : Set α), MeasurePreserving T μ μ → MeasurableSet A →
      μ (A ∩ {x : α | ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ A}) = 0 ∧
      μ (A ∩ {x : α | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T^[n] x ∉ A}) = 0) ∧
    -- (2) Hopf's Maximal Ergodic Inequality + exact equivalence to max_{1 ≤ k ≤ N} S_k f > 0
    (∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (T : α → α) (f : α → ℝ) (N : ℕ), MeasurePreserving T μ μ → Measurable f → Integrable f μ →
      (∀ x : α, 0 < ergMaxPos T f N x ↔ ∃ k ∈ Finset.Icc 1 N, 0 < ergSum T f k x) ∧
      0 ≤ ∫ x in {x : α | 0 < ergMaxPos T f N x}, f x ∂μ) ∧
    -- (3) Poincaré–Arnold Circle Rotation Number (reusing D54 Fekete)
    (∀ (f : ℝ → ℝ), Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Tendsto (fun n : ℕ => circleSupDisp f n / (n : ℝ)) atTop (nhds (rotationNumber f)) ∧
      (∀ (n : ℕ) (x : ℝ), 1 ≤ n → |(f^[n] x - x) / (n : ℝ) - rotationNumber f| ≤ 1 / (n : ℝ)) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ => (f^[n] x - x) / (n : ℝ)) atTop (nhds (rotationNumber f))) ∧
      (∀ k : ℕ, 1 ≤ k → rotationNumber (f^[k]) = (k : ℝ) * rotationNumber f) ∧
      (∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x = x + p →
        rotationNumber f = (p : ℝ) / (q : ℝ)) ∧
      (Irrational (rotationNumber f) →
        ∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x ≠ x + p)) ∧
    -- (4) Monotone degree-1 semi-conjugacy invariance of rotation number
    (∀ (f g h : ℝ → ℝ),
      Monotone f → (∀ x : ℝ, f (x + 1) = f x + 1) →
      Monotone g → (∀ x : ℝ, g (x + 1) = g x + 1) →
      Monotone h → (∀ x : ℝ, h (x + 1) = h x + 1) →
      (∀ x : ℝ, h (f x) = g (h x)) →
      rotationNumber f = rotationNumber g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Poincaré recurrence
    intro α _ μ _ T A hT hA
    let B : Set α := A ∩ {x : α | ∀ n : ℕ, 1 ≤ n → T^[n] x ∉ A}
    have hB_eq : B = A ∩ ⋂ n : ℕ, (T^[n + 1]) ⁻¹' Aᶜ := by
      ext x; simp only [B, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter,
        Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · intro ⟨hxA, hx⟩; exact ⟨hxA, fun n => hx (n + 1) (by omega)⟩
      · intro ⟨hxA, hx⟩; exact ⟨hxA, fun n hn => by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); exact hx m⟩
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      exact hA.inter (MeasurableSet.iInter fun n => (hT.measurable.iterate (n + 1)) hA.compl)
    have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => T^[k] ⁻¹' B) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_iff]
      intro x ⟨hxi, hxj⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : T^[j - i] (T^[i] x) ∉ A := hxi.2 (j - i) (by omega)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le] at h1
        exact h1 hxj.1
      · have h1 : T^[i - j] (T^[j] x) ∉ A := hxj.2 (i - j) (by omega)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le] at h1
        exact h1 hxi.1
    have hmeas_eq : ∀ k : ℕ, μ (T^[k] ⁻¹' B) = μ B := fun k =>
      (hT.iterate k).measure_preimage hB_meas.nullMeasurableSet
    have hμB : μ B = 0 := by
      by_contra hne
      have htsum : (∑' k : ℕ, μ (T^[k] ⁻¹' B)) = μ (⋃ k : ℕ, T^[k] ⁻¹' B) :=
        (measure_iUnion hdisj fun k => (hT.measurable.iterate k) hB_meas).symm
      simp_rw [hmeas_eq] at htsum
      have htop : (∑' _ : ℕ, μ B) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
      have hlt : μ (⋃ k : ℕ, T^[k] ⁻¹' B) < ⊤ :=
        lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top μ Set.univ)
      rw [htop] at htsum; rw [← htsum] at hlt; exact lt_irrefl ⊤ hlt
    refine ⟨hμB, ?_⟩
    have hsub : A ∩ {x : α | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T^[n] x ∉ A} ⊆ ⋃ m : ℕ, T^[m] ⁻¹' B := by
      intro x ⟨hxA, N, hN⟩
      classical
      let S : Finset ℕ := (Finset.range (N + 1)).filter fun m => T^[m] x ∈ A
      have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), by simpa⟩⟩
      let m := S.max' hSne
      have hm_mem : T^[m] x ∈ A := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      refine Set.mem_iUnion.mpr ⟨m, hm_mem, fun k hk hhit => ?_⟩
      rw [← Function.iterate_add_apply] at hhit
      by_cases hlt : k + m < N + 1
      · have hle : k + m ≤ m := S.le_max' (k + m) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hhit⟩)
        omega
      · exact hN (k + m) (by omega) hhit
    exact measure_mono_null hsub (measure_iUnion_null fun m => by rw [hmeas_eq m, hμB])
  · -- (2) Hopf's Maximal Ergodic Inequality
    intro α _ μ _ T f N hT hfm hf
    have hiff_mpr : ∀ (M : ℕ) (x : α),
        (∃ k ∈ Finset.Icc 1 M, 0 < ergSum T f k x) → 0 < ergMaxPos T f M x := by
      intro M x ⟨k, hk, hsk⟩
      cases M with
      | zero => have := Finset.mem_Icc.mp hk; omega
      | succ M =>
        simp only [ergMaxPos, lt_max_iff, lt_self_iff_false, false_or]
        have hk' := Finset.mem_Icc.mp hk
        by_cases hk1 : k = 1
        · subst hk1; have : f x = ergSum T f 1 x := by simp [ergSum]
          have hnn : 0 ≤ ergMaxPos T f M (T x) := by cases M <;> simp [ergMaxPos]
          linarith
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have heq_s : ergSum T f (j + 1) x = f x + ergSum T f j (T x) := by
            unfold ergSum; rw [Finset.sum_range_succ']
            simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
          have hle_M : ∀ (m : ℕ) (y : α) (j' : ℕ), 1 ≤ j' → j' ≤ m →
              ergSum T f j' y ≤ ergMaxPos T f m y := by
            intro m; induction m with
            | zero => intro _ _ h1 h2; omega
            | succ m ihm =>
              intro y j' h1 h2; simp only [ergMaxPos]
              by_cases hj1 : j' = 1
              · subst hj1
                have hnn : 0 ≤ ergMaxPos T f m (T y) := by cases m <;> simp [ergMaxPos]
                exact le_trans (by simp [ergSum]; linarith) (le_max_right 0 _)
              · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j' ≠ 0)
                have hs : ergSum T f (r + 1) y = f y + ergSum T f r (T y) := by
                  unfold ergSum; rw [Finset.sum_range_succ']
                  simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
                exact le_trans (by linarith [ihm (T y) r (by omega) (by omega)]) (le_max_right 0 _)
          linarith [hle_M M (T x) j (by omega) (by omega)]
    have hsup_eq : ∀ (M : ℕ) (x : α), 0 < ergMaxPos T f M x →
        ∃ k ∈ Finset.Icc 1 M, ergMaxPos T f M x = ergSum T f k x := by
      intro M; induction M with
      | zero => intro x h; simp [ergMaxPos] at h
      | succ M ih =>
        intro x h; simp only [ergMaxPos, lt_max_iff, lt_self_iff_false, false_or] at h
        have heqm : ergMaxPos T f (M + 1) x = f x + ergMaxPos T f M (T x) :=
          max_eq_right h.le
        by_cases h1 : 0 < ergMaxPos T f M (T x)
        · obtain ⟨k, hk, hkeq⟩ := ih (T x) h1
          have hk' := Finset.mem_Icc.mp hk
          refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rw [heqm, hkeq]; unfold ergSum; rw [Finset.sum_range_succ']
          simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
        · have h0 : ergMaxPos T f M (T x) = 0 :=
            le_antisymm (not_lt.mp h1) (by cases M <;> simp [ergMaxPos])
          exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [heqm, h0, add_zero]; simp [ergSum]⟩
    have hnn : ∀ (M : ℕ) (x : α), 0 ≤ ergMaxPos T f M x := fun M x => by cases M <;> simp [ergMaxPos]
    have hmono : ∀ (M : ℕ) (x : α), ergMaxPos T f M x ≤ ergMaxPos T f (M + 1) x := by
      intro M; induction M with
      | zero => intro x; simp [ergMaxPos]
      | succ M ih =>
        intro x; change max 0 (f x + ergMaxPos T f M (T x)) ≤ max 0 (f x + ergMaxPos T f (M + 1) (T x))
        exact max_le_max_left 0 (by linarith [ih (T x)])
    have hmeas_M : ∀ M : ℕ, Measurable (ergMaxPos T f M) := by
      intro M; induction M with
      | zero => simp [ergMaxPos]
      | succ M ih => simp only [ergMaxPos]; exact measurable_const.max (hfm.add (ih.comp hT.measurable))
    have hint : ∀ M : ℕ, Integrable (ergMaxPos T f M) μ := by
      intro M; induction M with
      | zero => simp [ergMaxPos]
      | succ M ih =>
        have hcomp : Integrable (fun x => ergMaxPos T f M (T x)) μ :=
          (integrable_map_measure (hmeas_M M).aestronglyMeasurable hT.measurable.aemeasurable).mp
            (by rwa [hT.map_eq])
        exact (integrable_zero α ℝ μ).sup (hf.add hcomp)
    have hmeas_E : MeasurableSet {x : α | 0 < ergMaxPos T f N x} :=
      measurableSet_lt measurable_const (hmeas_M N)
    refine ⟨?_, ?_⟩
    · intro x
      constructor
      · intro hpos; obtain ⟨k, hk, hkeq⟩ := hsup_eq N x hpos
        exact ⟨k, hk, by linarith⟩
      · exact hiff_mpr N x
    · cases N with
      | zero => simp [ergMaxPos]
      | succ M =>
        set E : Set α := {x : α | 0 < ergMaxPos T f (M + 1) x}
        have hpt : ∀ x ∈ E, ergMaxPos T f (M + 1) x - ergMaxPos T f (M + 1) (T x) ≤ f x := by
          intro x hx
          have heq : ergMaxPos T f (M + 1) x = f x + ergMaxPos T f M (T x) := by
            have hx' : 0 < max 0 (f x + ergMaxPos T f M (T x)) := hx
            exact max_eq_right (le_of_not_gt fun hlt => by rw [max_eq_left hlt.le] at hx'; exact lt_irrefl 0 hx')
          linarith [hmono M (T x)]
        have hint_MT : Integrable (fun x => ergMaxPos T f (M + 1) (T x)) μ :=
          (integrable_map_measure (hmeas_M (M + 1)).aestronglyMeasurable hT.measurable.aemeasurable).mp
            (by rw [hT.map_eq]; exact hint (M + 1))
        have h1 : ∫ x in E, (ergMaxPos T f (M + 1) x - ergMaxPos T f (M + 1) (T x)) ∂μ ≤
            ∫ x in E, f x ∂μ :=
          setIntegral_mono_on (((hint (M + 1)).sub hint_MT).integrableOn) hf.integrableOn hmeas_E hpt
        have h2 : ∫ x in E, (ergMaxPos T f (M + 1) x - ergMaxPos T f (M + 1) (T x)) ∂μ =
            (∫ x in E, ergMaxPos T f (M + 1) x ∂μ) - ∫ x in E, ergMaxPos T f (M + 1) (T x) ∂μ :=
          integral_sub (hint (M + 1)).integrableOn hint_MT.integrableOn
        have h3 : ∫ x in E, ergMaxPos T f (M + 1) x ∂μ = ∫ x, ergMaxPos T f (M + 1) x ∂μ := by
          rw [← integral_add_compl hmeas_E (hint (M + 1))]
          have hzero : ∫ x in Eᶜ, ergMaxPos T f (M + 1) x ∂μ = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
              le_antisymm (not_lt.mp hx) (hnn (M + 1) x)
          rw [hzero, add_zero]
        have h4 : ∫ x in E, ergMaxPos T f (M + 1) (T x) ∂μ ≤ ∫ x, ergMaxPos T f (M + 1) (T x) ∂μ :=
          setIntegral_le_integral hint_MT (Eventually.of_forall fun x => hnn (M + 1) (T x))
        have h5 : ∫ x, ergMaxPos T f (M + 1) (T x) ∂μ = ∫ x, ergMaxPos T f (M + 1) x ∂μ := by
          have := MeasureTheory.integral_map (μ := μ) hT.measurable.aemeasurable (hmeas_M (M + 1)).aestronglyMeasurable
          rw [hT.map_eq] at this; exact this.symm
        linarith
  · -- (3) Poincaré–Arnold Circle Rotation Number (reusing D54 Fekete)
    intro f hmono hdeg
    obtain ⟨hsup_eq_rho, hrate, htend_x⟩ := circle_rot_spec hmono hdeg
    have hpow : ∀ k : ℕ, 1 ≤ k → rotationNumber (f^[k]) = (k : ℝ) * rotationNumber f := by
      intro k hk
      have h1 := (htend_x 0).comp (tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun n hn => le_trans hn (Nat.le_mul_of_pos_left n hk)⟩ :
        Tendsto (fun n : ℕ => k * n) atTop atTop)
      have h2 : Tendsto (fun n : ℕ => ((f^[k])^[n] 0 - 0) / (n : ℝ)) atTop
          (nhds ((k : ℝ) * rotationNumber f)) := by
        refine (h1.const_mul (k : ℝ)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        dsimp only [Function.comp_apply]; rw [← Function.iterate_mul]; push_cast; field_simp [hn_ne, hk_ne]
      exact tendsto_nhds_unique ((circle_rot_spec (hmono.iterate k) (deg1_iter hdeg k)).2.2 0) h2
    have hper : ∀ (x : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → f^[q] x = x + p →
        rotationNumber f = (p : ℝ) / (q : ℝ) := by
      intro x p q hq hx
      have hind : ∀ k : ℕ, f^[k * q] x = x + (k : ℤ) * p := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih,
              show x + (k : ℤ) * (p : ℝ) = x + (((k : ℤ) * p : ℤ) : ℝ) by push_cast; ring,
              deg1_iter_int hdeg q ((k : ℤ) * p) x, hx]; push_cast; ring
      have hsub_t := (htend_x x).comp (tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k hq)⟩ :
        Tendsto (fun k : ℕ => k * q) atTop atTop)
      have hconst : Tendsto (fun k : ℕ => (f^[k * q] x - x) / ((k * q : ℕ) : ℝ)) atTop
          (nhds ((p : ℝ) / (q : ℝ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        rw [hind k]; push_cast; field_simp [hk_ne, hq_ne]; ring
      exact tendsto_nhds_unique hsub_t hconst
    exact ⟨hsup_eq_rho, hrate, htend_x, hpow, hper, fun hirr x p q hq hx =>
      hirr ⟨(p : ℚ) / (q : ℚ), by push_cast; exact (hper x p q hq hx).symm⟩⟩
  · -- (4) Semi-conjugacy invariance
    intro f g h hfm hfd hgm hgd hhm hhd hconj
    have hiter : ∀ (n : ℕ) (x : ℝ), h (f^[n] x) = g^[n] (h x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, hconj]
    have hh_bd : ∀ x : ℝ, |h x - x| ≤ |h 0| + 1 := by
      intro x
      have h0 := deg1_disp_bound hhm hhd 1 x 0
      simp only [Function.iterate_one, sub_zero] at h0
      rw [abs_le] at h0 ⊢; constructor <;> linarith [abs_le.mp (le_refl |h 0|)]
    have hft := (circle_rot_spec hfm hfd).2.2 0
    have hgt := (circle_rot_spec hgm hgd).2.2 (h 0)
    have hdiff0 : Tendsto (fun n : ℕ => (g^[n] (h 0) - h 0) / (n : ℝ) - (f^[n] 0 - 0) / (n : ℝ))
        atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * (|h 0| + 1)))
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn_pos, ← hiter n 0]
      have htri : |(h (f^[n] 0) - h 0) - (f^[n] 0 - 0)| ≤ 2 * (|h 0| + 1) := by
        have h1 := hh_bd (f^[n] 0)
        rw [abs_le] at h1 ⊢; constructor <;> linarith [abs_le.mp (le_refl |h 0|)]
      calc |(h (f^[n] 0) - h 0) - (f^[n] 0 - 0)| / (n : ℝ)
          ≤ 2 * (|h 0| + 1) / (n : ℝ) := div_le_div_of_nonneg_right htri hn_pos.le
        _ = 2 * (|h 0| + 1) * ((n : ℝ)⁻¹) := by ring
    have heq := tendsto_nhds_unique (hgt.sub hft) (by simpa using hdiff0)
    linarith

/-! ### Part 4: Fisher's Fundamental Theorem, ESS, Wright–Fisher, Kimura & Peskun MCMC -/

/-- Binomial PMF `C(M, k) p^k (1 - p)^(M - k)`. -/
def binomPMF (M : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose M k : ℝ) * p ^ k * (1 - p) ^ (M - k)

/-- Kimura (1962) exact diffusion fixation probability for selection `s` and initial frequency `p`. -/
def kimuraFix (s p : ℝ) : ℝ :=
  if s = 0 then p else (1 - Real.exp (-2 * s * p)) / (1 - Real.exp (-2 * s))

/-- Metropolis–Hastings acceptance probability for target `π > 0` and proposal `Q`. -/
def mhAccept {S : Type*} (π : S → ℝ) (Q : S → S → ℝ) (x y : S) : ℝ :=
  if Q x y = 0 then 0 else min 1 (π y * Q y x / (π x * Q x y))

/-- Metropolis–Hastings transition kernel. -/
def mhKernel {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (Q : S → S → ℝ) (x y : S) : ℝ :=
  if x = y then 1 - ∑ z ∈ Finset.univ.erase x, Q x z * mhAccept π Q x z
  else Q x y * mhAccept π Q x y

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (`D56` / `D-20` — Cross-Pillar `D56 × D45`): Fisher's Fundamental Theorem of Natural
Selection, Maynard Smith–Price ESS Stability & Hawk–Dove Bifurcation, Wright–Fisher / Kimura
Fixation, and Peskun (1973) MCMC Optimality** (reusing `D45.dirichlet` and
`D45.reversible_dirichlet_and_l2_mixing`). -/
theorem fisher_ess_wright_fisher_and_peskun :
    -- (1) Fisher's Fundamental Theorem of Natural Selection (symmetric payoff W & frequency-independent f)
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      Wᵀ = W → ∑ i : Fin n, p t i = 1 →
      (∀ i : Fin n, HasDerivAt (fun s => p s i)
        (p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))) t) →
      let wbar := fun s => p s ⬝ᵥ W.mulVec (p s)
      let varW := ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - wbar t) ^ 2
      HasDerivAt wbar (2 * varW) t ∧
      ((∀ i, 0 ≤ p t i) → 0 ≤ 2 * varW)) ∧
    -- (2) Maynard Smith–Price ESS: exact KL Lyapunov derivative & punctured-neighborhood strict stability
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ) (p : ℝ → Fin n → ℝ) (t : ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ i, 0 < pStar i → 0 < p t i) →
      (∀ i, HasDerivAt (fun s => p s i)
        (p t i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t))) t) →
      HasDerivAt (fun s => ∑ i : Fin n, if 0 < pStar i then -pStar i * Real.log (p s i) else 0)
        (p t ⬝ᵥ A.mulVec (p t) - pStar ⬝ᵥ A.mulVec (p t)) t) ∧
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pStar : Fin n → ℝ),
      (∀ i, 0 ≤ pStar i) → ∑ i, pStar i = 1 →
      (∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ pStar →
        q ⬝ᵥ A.mulVec pStar ≤ pStar ⬝ᵥ A.mulVec pStar ∧
        (q ⬝ᵥ A.mulVec pStar = pStar ⬝ᵥ A.mulVec pStar →
          q ⬝ᵥ A.mulVec q < pStar ⬝ᵥ A.mulVec q)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → p ≠ pStar →
        (∑ i : Fin n, |p i - pStar i|) < δ → p ⬝ᵥ A.mulVec p < pStar ⬝ᵥ A.mulVec p) ∧
    -- (3) Hawk–Dove 2×2 exact ESS bifurcation at V = C
    (∀ V C : ℝ, 0 < V → 0 < C →
      let A : Matrix (Fin 2) (Fin 2) ℝ := ![![(V - C) / 2, V], ![0, V / 2]]
      (V < C → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![V / C, 1 - V / C] →
        q ⬝ᵥ A.mulVec ![V / C, 1 - V / C] = (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![V / C, 1 - V / C] ∧
        q ⬝ᵥ A.mulVec q < (![V / C, 1 - V / C] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q) ∧
      (C ≤ V → ∀ q : Fin 2 → ℝ, (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → q ≠ ![1, 0] →
        q ⬝ᵥ A.mulVec ![1, 0] ≤ (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] ∧
        (q ⬝ᵥ A.mulVec ![1, 0] = (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec ![1, 0] →
          q ⬝ᵥ A.mulVec q < (![1, 0] : Fin 2 → ℝ) ⬝ᵥ A.mulVec q))) ∧
    -- (4) Wright–Fisher exact moments & Kimura (1962) fixation formula
    (∀ (M : ℕ) (p : ℝ), 1 ≤ M →
      ∑ k ∈ Finset.range (M + 1), binomPMF M p k = 1 ∧
      ∑ k ∈ Finset.range (M + 1), ((k : ℝ) / M) * binomPMF M p k = p ∧
      ∑ k ∈ Finset.range (M + 1),
        (2 * ((k : ℝ) / M) * (1 - (k : ℝ) / M)) * binomPMF M p k =
        (1 - 1 / (M : ℝ)) * (2 * p * (1 - p))) ∧
    (∀ s p : ℝ,
      kimuraFix s 0 = 0 ∧ kimuraFix s 1 = 1 ∧
      HasDerivAt (fun q => kimuraFix s q)
        (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      HasDerivAt (fun q => if s = 0 then 1 else 2 * s * Real.exp (-2 * s * q) / (1 - Real.exp (-2 * s)))
        (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) p ∧
      (1 / 2 : ℝ) * (if s = 0 then 0 else -4 * s ^ 2 * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) +
        s * (if s = 0 then 1 else 2 * s * Real.exp (-2 * s * p) / (1 - Real.exp (-2 * s))) = 0 ∧
      Tendsto (fun σ : ℝ => kimuraFix σ p) (nhds 0) (nhds p) ∧
      (0 < s → 0 < p → p < 1 → p < kimuraFix s p)) ∧
    -- (5) Peskun (1973) MCMC Optimality (reusing D45.dirichlet & D45.reversible_dirichlet_and_l2_mixing)
    (∀ {S : Type*} [Fintype S] (π : S → ℝ) (P1 P2 : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ P1 x y) → (∀ x, ∑ y : S, P1 x y = 1) → (∀ x y, π x * P1 x y = π y * P1 y x) →
      (∀ x y, 0 ≤ P2 x y) → (∀ x, ∑ y : S, P2 x y = 1) → (∀ x y, π x * P2 x y = π y * P2 y x) →
      (∀ x y, x ≠ y → P2 x y ≤ P1 x y) →
      (∀ f : S → ℝ, TheoryLab.NNSubRiemannian.D45.dirichlet P2 π f ≤
        TheoryLab.NNSubRiemannian.D45.dirichlet P1 π f) ∧
      (∀ (f g1 g2 : S → ℝ),
        (∀ x, g1 x - TheoryLab.NNSubRiemannian.D45.markovApply P1 g1 x = f x) →
        (∀ x, g2 x - TheoryLab.NNSubRiemannian.D45.markovApply P2 g2 x = f x) →
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g1 - TheoryLab.NNSubRiemannian.D45.piInner π f f ≤
        2 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 - TheoryLab.NNSubRiemannian.D45.piInner π f f)) ∧
    -- (6) Metropolis–Hastings detailed balance & strict Peskun optimality (incl. over Barker)
    (∀ {S : Type*} [Fintype S] [DecidableEq S] (π : S → ℝ) (Q α : S → S → ℝ),
      (∀ x, 0 < π x) →
      (∀ x y, 0 ≤ Q x y) → (∀ x, ∑ y : S, Q x y = 1) →
      (∀ x y, 0 ≤ α x y ∧ α x y ≤ 1) →
      (∀ x y, π x * Q x y * α x y = π y * Q y x * α y x) →
      (∀ x, ∑ y : S, mhKernel π Q x y = 1) ∧
      (∀ x y, π x * mhKernel π Q x y = π y * mhKernel π Q y x) ∧
      (∀ x y, x ≠ y → Q x y * α x y ≤ mhKernel π Q x y) ∧
      (∀ r : ℝ, 0 < r → r / (1 + r) < min 1 r)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Fisher's Fundamental Theorem
    intro n W p t hsym hpsum hd
    have hdot_sym : ∀ u v : Fin n → ℝ, u ⬝ᵥ W.mulVec v = v ⬝ᵥ W.mulVec u := fun u v => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : W i j = W j i := by
        have := congrArg (fun M => M j i) hsym; simpa [Matrix.transpose_apply] using this
      rw [hij]; ring
    have hw_d : HasDerivAt (fun s => p s ⬝ᵥ W.mulVec (p s))
        (2 * ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) ^ 2) t := by
      have hsum_d : HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, p s i * W i j * p s j)
          (∑ i : Fin n, ∑ j : Fin n,
            ((p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))) * W i j * p t j +
              p t i * W i j * (p t j * ((W.mulVec (p t)) j - p t ⬝ᵥ W.mulVec (p t))))) t :=
        HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
          (((hd i).mul_const (W i j)).mul (hd j))
      have heq_f : (fun s => p s ⬝ᵥ W.mulVec (p s)) =
          (fun s => ∑ i : Fin n, ∑ j : Fin n, p s i * W i j * p s j) := by
        ext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq_f]
      refine hsum_d.congr_deriv ?_
      let dvec : Fin n → ℝ := fun i => p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))
      have h1 : (∑ i : Fin n, ∑ j : Fin n, dvec i * W i j * p t j) = dvec ⬝ᵥ W.mulVec (p t) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i : Fin n, ∑ j : Fin n, p t i * W i j * dvec j) = p t ⬝ᵥ W.mulVec dvec := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp_rw [Finset.sum_add_distrib]
      rw [h1, h2, hdot_sym (p t) dvec]
      have hsum_d0 : ∑ i : Fin n, dvec i = 0 := by
        dsimp [dvec]
        calc ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))
            = (p t ⬝ᵥ W.mulVec (p t)) - (∑ i, p t i) * (p t ⬝ᵥ W.mulVec (p t)) := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, dotProduct]
          _ = 0 := by rw [hpsum]; ring
      have hdv : dvec ⬝ᵥ W.mulVec (p t) =
          ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) ^ 2 := by
        dsimp [dvec]; simp only [dotProduct]
        calc ∑ i : Fin n, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) * (W.mulVec (p t)) i
            = (∑ i, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) ^ 2) +
              (p t ⬝ᵥ W.mulVec (p t)) * (∑ i, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t))) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) ^ 2 := by
              have : ∑ i, p t i * ((W.mulVec (p t)) i - p t ⬝ᵥ W.mulVec (p t)) = 0 := hsum_d0
              rw [this, mul_zero, add_zero]
      linarith
    exact ⟨hw_d, fun hp => mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))⟩
  · -- (2a) KL Lyapunov derivative
    intro n A pStar p t hps_nn hps_sum hpt_pos hd
    have hsum_d : HasDerivAt
        (fun s => ∑ i : Fin n, if 0 < pStar i then -pStar i * Real.log (p s i) else 0)
        (∑ i : Fin n, if 0 < pStar i then
          -pStar i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t)) else 0) t := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      by_cases hpos : 0 < pStar i
      · simp only [hpos, ↓reduceIte]
        exact (((Real.hasDerivAt_log (hpt_pos i hpos).ne').comp t (hd i)).const_mul (-pStar i)).congr_deriv
          (by field_simp [(hpt_pos i hpos).ne'])
      · simp only [hpos, ↓reduceIte]; exact hasDerivAt_const t 0
    refine hsum_d.congr_deriv ?_
    calc ∑ i : Fin n, (if 0 < pStar i then -pStar i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t)) else 0)
        = ∑ i : Fin n, -pStar i * ((A.mulVec (p t)) i - p t ⬝ᵥ A.mulVec (p t)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hpos : 0 < pStar i
          · simp [hpos]
          · have h0 : pStar i = 0 := le_antisymm (not_lt.mp hpos) (hps_nn i)
            simp [hpos, h0]
      _ = -(∑ i, pStar i * (A.mulVec (p t)) i) + (∑ i, pStar i) * (p t ⬝ᵥ A.mulVec (p t)) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]; ring
      _ = p t ⬝ᵥ A.mulVec (p t) - pStar ⬝ᵥ A.mulVec (p t) := by rw [hps_sum, one_mul]; simp [dotProduct]; ring
  · -- (2b) Punctured-neighborhood strict ESS stability (ALL n, interior or boundary p*!)
    intro n A pStar hps_nn hps_sum hess
    by_contra hnot
    push_neg at hnot
    have hex : ∀ m : ℕ, ∃ p : Fin n → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ≠ pStar ∧
        (∑ i : Fin n, |p i - pStar i|) < 1 / ((m : ℝ) + 1) ∧
        pStar ⬝ᵥ A.mulVec p ≤ p ⬝ᵥ A.mulVec p := fun m => hnot (1 / ((m : ℝ) + 1)) (by positivity)
    choose pseq hp_nn hp_sum hp_ne hp_dist hp_ge using hex
    let eps : ℕ → ℝ := fun m => ∑ i : Fin n, |pseq m i - pStar i|
    have heps_pos : ∀ m : ℕ, 0 < eps m := fun m => by
      by_contra hle
      have h0 : eps m = 0 := le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      apply hp_ne m; funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (pseq m j - pStar j))).mp
        h0 i (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi)
    let vseq : ℕ → Fin n → ℝ := fun m i => (pseq m i - pStar i) / eps m
    let V : Set (Fin n → ℝ) :=
      {v | (∑ i : Fin n, v i = 0) ∧ (∑ i : Fin n, |v i| = 1) ∧ (∀ i : Fin n, pStar i = 0 → 0 ≤ v i)}
    have hv_mem : ∀ m : ℕ, vseq m ∈ V := fun m => by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [vseq]; rw [← Finset.sum_div, Finset.sum_sub_distrib, hp_sum m, hps_sum, sub_self, zero_div]
      · dsimp [vseq]
        calc ∑ i : Fin n, |(pseq m i - pStar i) / eps m|
            = ∑ i : Fin n, |pseq m i - pStar i| / eps m :=
              Finset.sum_congr rfl fun i _ => by rw [abs_div, abs_of_pos (heps_pos m)]
          _ = eps m / eps m := by rw [← Finset.sum_div]
          _ = 1 := div_self (heps_pos m).ne'
      · intro i hi; dsimp [vseq]; rw [hi, sub_zero]; exact div_nonneg (hp_nn m i) (heps_pos m).le
    have hV_compact : IsCompact V := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin n → ℝ) 1) ?_ ?_
      · refine ((isClosed_eq (by fun_prop) continuous_const).inter
          ((isClosed_eq (by fun_prop) continuous_const).inter ?_))
        change IsClosed {v : Fin n → ℝ | ∀ i : Fin n, pStar i = 0 → 0 ≤ v i}
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i)
      · intro v hv
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; rw [Real.norm_eq_abs]
        calc |v i| ≤ ∑ j : Fin n, |v j| := Finset.single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          _ = 1 := hv.2.1
    obtain ⟨vStar, hvStar, φ, hφ_mono, hφ_t⟩ := hV_compact.tendsto_subseq hv_mem
    have heps_t : Tendsto (fun k : ℕ => eps (φ k)) atTop (nhds 0) :=
      squeeze_zero (fun k => (heps_pos _).le) (fun k => (hp_dist (φ k)).le)
        (by
          exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
    -- Construct q = pStar + η • vStar ∈ Δ_{n-1} with q ≠ pStar
    have hsupp_pos : (Finset.univ.filter fun i : Fin n => 0 < pStar i).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h0 : ∑ i : Fin n, pStar i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (not_lt.mp fun hp => by
          have : i ∈ Finset.univ.filter (fun j => 0 < pStar j) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩
          rw [hem] at this; exact absurd this (Finset.notMem_empty i)) (hps_nn i)
      linarith
    let η : ℝ := (Finset.univ.filter fun i : Fin n => 0 < pStar i).inf' hsupp_pos pStar
    have hη_pos : 0 < η := by
      obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hsupp_pos pStar
      exact (show η = pStar i from heq) ▸ (Finset.mem_filter.mp hi).2
    let q : Fin n → ℝ := fun i => pStar i + η * vStar i
    have hq_nn : ∀ i : Fin n, 0 ≤ q i := fun i => by
      by_cases hp : 0 < pStar i
      · have hle : η ≤ pStar i := Finset.inf'_le pStar (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
        have hvge : -1 ≤ vStar i := by
          have : |vStar i| ≤ 1 := by
            calc |vStar i| ≤ ∑ j : Fin n, |vStar j| := Finset.single_le_sum (f := fun j => |vStar j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              _ = 1 := hvStar.2.1
          linarith [(abs_le.mp this).1]
        dsimp [q]; nlinarith
      · have h0 : pStar i = 0 := le_antisymm (not_lt.mp hp) (hps_nn i)
        dsimp [q]; rw [h0, zero_add]; exact mul_nonneg hη_pos.le (hvStar.2.2 i h0)
    have hq_sum : ∑ i : Fin n, q i = 1 := by
      dsimp [q]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hps_sum, hvStar.1]; ring
    have hq_ne : q ≠ pStar := fun heq => by
      have hv0 : ∀ i : Fin n, vStar i = 0 := fun i => by
        have := congrFun heq i; dsimp [q] at this; nlinarith
      have : ∑ i : Fin n, |vStar i| = 0 := by simp [hv0]
      linarith [hvStar.2.1]
    have hq_ess := hess q hq_nn hq_sum hq_ne
    -- Extract vStar ⬝ᵥ A.mulVec pStar = 0 and vStar ⬝ᵥ A.mulVec vStar ≥ 0
    have hexp_dot : ∀ m : ℕ,
        pseq m ⬝ᵥ A.mulVec (pseq m) - pStar ⬝ᵥ A.mulVec (pseq m) =
          eps m * (vseq m ⬝ᵥ A.mulVec pStar) + eps m ^ 2 * (vseq m ⬝ᵥ A.mulVec (vseq m)) := by
      intro m
      have hpeq : pseq m = fun i => pStar i + eps m * vseq m i := by
        ext i; dsimp [vseq]; field_simp [(heps_pos m).ne']; ring
      conv_lhs => rw [hpeq]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hv_nash : ∀ m : ℕ, vseq m ⬝ᵥ A.mulVec pStar ≤ 0 := fun m => by
      have h := (hess (pseq m) (hp_nn m) (hp_sum m) (hp_ne m)).1
      have hdif : pseq m ⬝ᵥ A.mulVec pStar - pStar ⬝ᵥ A.mulVec pStar =
          eps m * (vseq m ⬝ᵥ A.mulVec pStar) := by
        have hpeq : pseq m = fun i => pStar i + eps m * vseq m i := by
          ext i; dsimp [vseq]; field_simp [(heps_pos m).ne']; ring
        rw [hpeq]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      nlinarith [heps_pos m]
    have hv_quad_nn : ∀ m : ℕ, 0 ≤ vseq m ⬝ᵥ A.mulVec (vseq m) := fun m => by
      have h0 : 0 ≤ pseq m ⬝ᵥ A.mulVec (pseq m) - pStar ⬝ᵥ A.mulVec (pseq m) := by linarith [hp_ge m]
      rw [hexp_dot m] at h0
      have h1 : 0 ≤ eps m ^ 2 * (vseq m ⬝ᵥ A.mulVec (vseq m)) := by nlinarith [heps_pos m, hv_nash m]
      exact nonneg_of_mul_nonneg_right h1 (sq_pos_of_pos (heps_pos m))
    have hv_lin_zero : vStar ⬝ᵥ A.mulVec pStar = 0 := by
      have ht1 : Tendsto (fun k : ℕ => vseq (φ k) ⬝ᵥ A.mulVec pStar +
          eps (φ k) * (vseq (φ k) ⬝ᵥ A.mulVec (vseq (φ k)))) atTop
          (nhds (vStar ⬝ᵥ A.mulVec pStar + 0 * (vStar ⬝ᵥ A.mulVec vStar))) := by
        refine Tendsto.add ?_ (heps_t.mul ?_)
        · exact (by fun_prop : Continuous fun v : Fin n → ℝ => v ⬝ᵥ A.mulVec pStar).continuousAt.tendsto.comp hφ_t
        · exact (by fun_prop : Continuous fun v : Fin n → ℝ => v ⬝ᵥ A.mulVec v).continuousAt.tendsto.comp hφ_t
      simp only [zero_mul, add_zero] at ht1
      have hge0 : 0 ≤ vStar ⬝ᵥ A.mulVec pStar := ge_of_tendsto ht1 (Eventually.of_forall fun k => by
        have h0 : 0 ≤ pseq (φ k) ⬝ᵥ A.mulVec (pseq (φ k)) - pStar ⬝ᵥ A.mulVec (pseq (φ k)) := by
          linarith [hp_ge (φ k)]
        rw [hexp_dot (φ k)] at h0
        nlinarith [heps_pos (φ k)])
      have hle0 : vStar ⬝ᵥ A.mulVec pStar ≤ 0 := le_of_tendsto
        ((by fun_prop : Continuous fun v : Fin n → ℝ => v ⬝ᵥ A.mulVec pStar).continuousAt.tendsto.comp hφ_t)
        (Eventually.of_forall fun k => hv_nash (φ k))
      linarith
    have hq_eq_nash : q ⬝ᵥ A.mulVec pStar = pStar ⬝ᵥ A.mulVec pStar := by
      dsimp [q]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
      calc ∑ i : Fin n, ∑ j : Fin n, (pStar i + η * vStar i) * (A i j * pStar j)
          = (pStar ⬝ᵥ A.mulVec pStar) + η * (vStar ⬝ᵥ A.mulVec pStar) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = pStar ⬝ᵥ A.mulVec pStar := by rw [hv_lin_zero, mul_zero, add_zero]
    have hq_strict := hq_ess.2 hq_eq_nash
    have hv_star_nn : 0 ≤ vStar ⬝ᵥ A.mulVec vStar := ge_of_tendsto
      ((by fun_prop : Continuous fun v : Fin n → ℝ => v ⬝ᵥ A.mulVec v).continuousAt.tendsto.comp hφ_t)
      (Eventually.of_forall fun k => hv_quad_nn (φ k))
    have hq_quad : q ⬝ᵥ A.mulVec q - pStar ⬝ᵥ A.mulVec q =
        η * (vStar ⬝ᵥ A.mulVec pStar) + η ^ 2 * (vStar ⬝ᵥ A.mulVec vStar) := by
      dsimp [q]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hv_lin_zero, mul_zero, zero_add] at hq_quad
    nlinarith [sq_pos_of_pos hη_pos]
  · -- (3) Hawk–Dove 2×2 bifurcation
    intro V C hV hC A
    constructor
    · intro hVC q hq_nn hq_sum hq_ne
      have hq1 : q 1 = 1 - q 0 := by rw [Fin.sum_univ_two] at hq_sum; linarith
      have hq0_ne : q 0 ≠ V / C := fun h => hq_ne (by
        funext i; fin_cases i <;> simp [h, hq1])
      constructor
      · simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hq1]; field_simp [hC.ne']; ring
      · simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hq1]
        have : (q 0 - V / C) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hq0_ne)
        field_simp [hC.ne'] at this ⊢; nlinarith
    · intro hCV q hq_nn hq_sum hq_ne
      have hq1 : q 1 = 1 - q 0 := by rw [Fin.sum_univ_two] at hq_sum; linarith
      have hq1_pos : 0 < q 1 := by
        have hnn := hq_nn 1
        refine lt_of_le_of_ne hnn fun h0 => hq_ne ?_
        have hq0_1 : q 0 = 1 := by linarith
        funext i; fin_cases i <;> simp [hq0_1, ← h0]
      constructor
      · simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hq1]; nlinarith
      · intro heq
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hq1] at heq ⊢
        have hVC : V = C := by nlinarith
        rw [hVC]; nlinarith [mul_pos hC (sq_pos_of_pos hq1_pos)]
  · -- (4) Wright–Fisher Binomial moments via HasDerivAt at t = 1
    intro M p hM
    have hbin : ∀ t : ℝ, ∑ k ∈ Finset.range (M + 1), binomPMF M p k * t ^ k =
        (t * p + (1 - p)) ^ M := fun t => by
      rw [add_pow]
      exact Finset.sum_congr rfl fun k _ => by unfold binomPMF; ring
    have hsum1 : ∑ k ∈ Finset.range (M + 1), binomPMF M p k = 1 := by
      simpa using hbin 1
    have hder1 : ∀ t : ℝ, ∑ k ∈ Finset.range (M + 1), binomPMF M p k * ((k : ℝ) * t ^ (k - 1)) =
        (M : ℝ) * p * (t * p + (1 - p)) ^ (M - 1) := fun t => by
      have hL : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (M + 1), binomPMF M p k * s ^ k)
          (∑ k ∈ Finset.range (M + 1), binomPMF M p k * ((k : ℝ) * t ^ (k - 1))) t :=
        HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k t).const_mul (binomPMF M p k)
      have hR : HasDerivAt (fun s : ℝ => (s * p + (1 - p)) ^ M)
          ((M : ℝ) * p * (t * p + (1 - p)) ^ (M - 1)) t :=
        (((hasDerivAt_id' t).mul_const p |>.add_const (1 - p)).pow M).congr_deriv (by ring)
      exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hbin))
    have hmean : ∑ k ∈ Finset.range (M + 1), (k : ℝ) * binomPMF M p k = (M : ℝ) * p := by
      have h := hder1 1; simp only [one_pow, mul_one, add_sub_cancel] at h
      rw [show ∑ k ∈ Finset.range (M + 1), (k : ℝ) * binomPMF M p k =
        ∑ k ∈ Finset.range (M + 1), binomPMF M p k * (k : ℝ) from Finset.sum_congr rfl fun k _ => mul_comm _ _]
      exact h
    have hder2 : ∑ k ∈ Finset.range (M + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF M p k =
        (M : ℝ) * ((M : ℝ) - 1) * p ^ 2 := by
      have hL : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (M + 1),
          binomPMF M p k * ((k : ℝ) * s ^ (k - 1)))
          (∑ k ∈ Finset.range (M + 1),
            binomPMF M p k * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (k - 1 - 1)))) 1 :=
        HasDerivAt.fun_sum fun k _ => ((hasDerivAt_pow (k - 1) 1).const_mul (k : ℝ)).const_mul (binomPMF M p k)
      have hR : HasDerivAt (fun s : ℝ => (M : ℝ) * p * (s * p + (1 - p)) ^ (M - 1))
          ((M : ℝ) * p * (((M - 1 : ℕ) : ℝ) * p * (1 * p + (1 - p)) ^ (M - 1 - 1))) 1 :=
        ((((hasDerivAt_id' 1).mul_const p |>.add_const (1 - p)).pow (M - 1)).const_mul ((M : ℝ) * p)).congr_deriv
          (by simp)
      have heq := hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hder1))
      simp only [one_pow, mul_one, add_sub_cancel, one_mul] at heq
      have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM, Nat.cast_one]
      rw [hMsub] at heq
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (by rw [heq]; ring)
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring
    have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    refine ⟨hsum1, ?_, ?_⟩
    · calc ∑ k ∈ Finset.range (M + 1), ((k : ℝ) / (M : ℝ)) * binomPMF M p k
          = (∑ k ∈ Finset.range (M + 1), (k : ℝ) * binomPMF M p k) / (M : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = p := by rw [hmean]; field_simp [hM_ne]
    · have hexp : ∑ k ∈ Finset.range (M + 1), (2 * ((k : ℝ) / M) * (1 - (k : ℝ) / M)) * binomPMF M p k =
          2 / (M : ℝ) ^ 2 * ((M : ℝ) - 1) * (∑ k ∈ Finset.range (M + 1), (k : ℝ) * binomPMF M p k) -
          2 / (M : ℝ) ^ 2 * (∑ k ∈ Finset.range (M + 1), (k : ℝ) * ((k : ℝ) - 1) * binomPMF M p k) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by field_simp [hM_ne]; ring
      rw [hexp, hmean, hder2]; field_simp [hM_ne]
  · -- (5) Kimura (1962) exact fixation probability
    intro s p
    refine ⟨by unfold kimuraFix; split_ifs <;> simp,
      by unfold kimuraFix; split_ifs with h; rfl; rw [mul_one]; exact div_self (sub_ne_zero.mpr fun heq => by
        have := congrArg Real.log heq.symm; simp at this; exact h (by linarith)),
      ?_, ?_, ?_, ?_, ?_⟩
    · unfold kimuraFix; split_ifs with h
      · exact hasDerivAt_id p
      · exact (((hasDerivAt_const p 1).sub
          ((Real.hasDerivAt_exp (-2 * s * p)).comp p ((hasDerivAt_id p).const_mul (-2 * s)))).div_const
          (1 - Real.exp (-2 * s))).congr_deriv (by ring)
    · split_ifs with h
      · exact hasDerivAt_const p (1 : ℝ)
      · exact ((((Real.hasDerivAt_exp (-2 * s * p)).comp p
          ((hasDerivAt_id p).const_mul (-2 * s))).const_mul (2 * s)).div_const
          (1 - Real.exp (-2 * s))).congr_deriv (by ring)
    · split_ifs with h
      · simp [h]
      · have hne : 1 - Real.exp (-2 * s) ≠ 0 := fun heq => by
          have h1 : Real.exp (-2 * s) = 1 := (sub_eq_zero.mp heq).symm
          have := congrArg Real.log h1; rw [Real.log_exp, Real.log_one] at this; exact h (by linarith)
        field_simp [hne]; ring
    · -- s → 0 limit via HasDerivAt at 0 of t ↦ 1 - exp(-2 p t) and t ↦ 1 - exp(-2 t)
      have hnum : Tendsto (fun σ : ℝ => (1 - Real.exp (-2 * σ * p)) / σ) (nhdsWithin 0 {0}ᶜ) (nhds (2 * p)) := by
        have hd : HasDerivAt (fun σ : ℝ => 1 - Real.exp (-2 * σ * p)) (2 * p) 0 := by
          have := (hasDerivAt_const (0 : ℝ) 1).sub
            ((by simpa using Real.hasDerivAt_exp 0 : HasDerivAt Real.exp (Real.exp 0) (-2 * 0 * p)).comp 0 (((hasDerivAt_id' 0).const_mul (-2)).mul_const p))
          exact this.congr_deriv (by simp [Real.exp_zero]; ring)
        simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
      have hden : Tendsto (fun σ : ℝ => (1 - Real.exp (-2 * σ)) / σ) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
        have hd : HasDerivAt (fun σ : ℝ => 1 - Real.exp (-2 * σ)) 2 0 := by
          have := (hasDerivAt_const (0 : ℝ) 1).sub
            ((by simpa using Real.hasDerivAt_exp 0 : HasDerivAt Real.exp (Real.exp 0) (-2 * 0)).comp 0 ((hasDerivAt_id' 0).const_mul (-2)))
          exact this.congr_deriv (by simp [Real.exp_zero])
        simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
      have hdiv : Tendsto (fun σ : ℝ => kimuraFix σ p) (nhdsWithin 0 {0}ᶜ) (nhds p) := by
        have hq := hnum.div hden (by norm_num : (2 : ℝ) ≠ 0)
        rw [show 2 * p / 2 = p by ring] at hq
        refine hq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        dsimp only [Pi.div_apply, kimuraFix]; rw [if_neg hσ]; field_simp [hσ]
      rw [tendsto_iff_eventually]
      intro P hP
      have h1 := hdiv.eventually hP
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with σ hσ
      by_cases h0 : σ = 0
      · subst h0; simpa [kimuraFix] using mem_of_mem_nhds hP
      · exact hσ h0
    · intro hs hp0 hp1
      unfold kimuraFix; rw [if_neg hs.ne']
      have hden : 0 < 1 - Real.exp (-2 * s) := by
        linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)]
      rw [lt_div_iff₀ hden]
      have hsc : StrictConvexOn ℝ Set.univ Real.exp := strictConvexOn_exp
      have hc := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-2 * s))
        (by linarith : (0 : ℝ) ≠ -2 * s) (by linarith : 0 < 1 - p) hp0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hc
      rw [show p * (-2 * s) = -2 * s * p by ring] at hc
      have hc' : Real.exp (-2 * s * p) < (1 - p) + p * Real.exp (-2 * s) := by simpa [mul_one] using hc
      linarith
  · -- (6) Peskun (1973) MCMC Optimality (reusing D45.dirichlet & D45.reversible_dirichlet_and_l2_mixing)
    intro S _ π P1 P2 hπpos hP1nn hP1r hP1rev hP2nn hP2r hP2rev hdom
    have hdir_dom : ∀ f : S → ℝ, TheoryLab.NNSubRiemannian.D45.dirichlet P2 π f ≤
        TheoryLab.NNSubRiemannian.D45.dirichlet P1 π f := fun f => by
      unfold TheoryLab.NNSubRiemannian.D45.dirichlet
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
      by_cases hxy : x = y
      · subst hxy; simp
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdom x y hxy) (hπpos x).le) (sq_nonneg _)
    refine ⟨hdir_dom, ?_⟩
    intro f g1 g2 h1 h2
    have hrev1 := (TheoryLab.NNSubRiemannian.D45.reversible_dirichlet_and_l2_mixing).1
      π P1 (fun x => (hπpos x).le) hP1nn hP1r hP1rev
    have hrev2 := (TheoryLab.NNSubRiemannian.D45.reversible_dirichlet_and_l2_mixing).1
      π P2 (fun x => (hπpos x).le) hP2nn hP2r hP2rev
    let D2 : (S → ℝ) → (S → ℝ) → ℝ := fun a b =>
      TheoryLab.NNSubRiemannian.D45.piInner π a (fun x => b x - TheoryLab.NNSubRiemannian.D45.markovApply P2 b x)
    have hD2_diag : ∀ a : S → ℝ, D2 a a = TheoryLab.NNSubRiemannian.D45.dirichlet P2 π a := fun a => by
      dsimp only [D2]
      have hsub : TheoryLab.NNSubRiemannian.D45.piInner π a
          (fun x => a x - TheoryLab.NNSubRiemannian.D45.markovApply P2 a x) =
          TheoryLab.NNSubRiemannian.D45.piInner π a a -
          TheoryLab.NNSubRiemannian.D45.piInner π a (TheoryLab.NNSubRiemannian.D45.markovApply P2 a) := by
        unfold TheoryLab.NNSubRiemannian.D45.piInner
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsub, (hrev2 a a).2.1]
    have hD2_symm : ∀ a b : S → ℝ, D2 a b = D2 b a := fun a b => by
      dsimp only [D2]; unfold TheoryLab.NNSubRiemannian.D45.piInner
      simp only [mul_sub, Finset.sum_sub_distrib]
      have hpa := (hrev2 a b).1
      unfold TheoryLab.NNSubRiemannian.D45.piInner at hpa
      have hba : ∑ x : S, π x * a x * b x = ∑ x : S, π x * b x * a x :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hba]; congr 1
      have h1' : ∑ x : S, π x * a x * TheoryLab.NNSubRiemannian.D45.markovApply P2 b x =
          ∑ x : S, π x * b x * TheoryLab.NNSubRiemannian.D45.markovApply P2 a x := by
        have h := (hrev2 a b).1
        unfold TheoryLab.NNSubRiemannian.D45.piInner at h
        rw [h]
        exact Finset.sum_congr rfl fun _ _ => by ring
      exact h1'
    have hD2_nn : ∀ a : S → ℝ, 0 ≤ D2 a a := fun a => by rw [hD2_diag]; exact (hrev2 a a).2.2.1
    -- Cauchy–Schwarz for PSD symmetric bilinear form D2
    have hD2_cs : (D2 g1 g2) ^ 2 ≤ D2 g1 g1 * D2 g2 g2 := by
      have hquad : ∀ t : ℝ, 0 ≤ D2 g1 g1 + 2 * t * D2 g1 g2 + t ^ 2 * D2 g2 g2 := fun t => by
        have := hD2_nn (fun x => g1 x + t * g2 x)
        have hexp : D2 (fun x => g1 x + t * g2 x) (fun x => g1 x + t * g2 x) =
            D2 g1 g1 + 2 * t * D2 g1 g2 + t ^ 2 * D2 g2 g2 := by
          let L : (S → ℝ) → S → ℝ := fun u x => u x - TheoryLab.NNSubRiemannian.D45.markovApply P2 u x
          have hLlin : ∀ x : S, L (fun y => g1 y + t * g2 y) x = L g1 x + t * L g2 x := fun x => by
            dsimp only [L]; unfold TheoryLab.NNSubRiemannian.D45.markovApply
            have hs : ∑ y : S, P2 x y * (g1 y + t * g2 y) =
                (∑ y : S, P2 x y * g1 y) + t * (∑ y : S, P2 x y * g2 y) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hs]; ring
          have hcross : D2 g2 g1 = D2 g1 g2 := hD2_symm g2 g1
          change ∑ x : S, π x * (g1 x + t * g2 x) * L (fun y => g1 y + t * g2 y) x = _
          calc ∑ x : S, π x * (g1 x + t * g2 x) * L (fun y => g1 y + t * g2 y) x
              = ∑ x : S, (π x * g1 x * L g1 x + t * (π x * g1 x * L g2 x) +
                  t * (π x * g2 x * L g1 x) + t ^ 2 * (π x * g2 x * L g2 x)) :=
                Finset.sum_congr rfl fun x _ => by rw [hLlin x]; ring
            _ = D2 g1 g1 + t * D2 g1 g2 + t * D2 g2 g1 + t ^ 2 * D2 g2 g2 := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
            _ = D2 g1 g1 + 2 * t * D2 g1 g2 + t ^ 2 * D2 g2 g2 := by rw [hcross]; ring
        linarith
      by_cases h0 : D2 g2 g2 = 0
      · rw [h0, mul_zero]
        have hlin : ∀ t : ℝ, 0 ≤ D2 g1 g1 + 2 * t * D2 g1 g2 := fun t => by
          have := hquad t; rw [h0] at this; linarith
        by_contra hpos
        have hne : D2 g1 g2 ≠ 0 := fun hz => by rw [hz] at hpos; norm_num at hpos
        have := hlin (-(D2 g1 g1 + 1) / (2 * D2 g1 g2))
        have hcalc : 2 * (-(D2 g1 g1 + 1) / (2 * D2 g1 g2)) * D2 g1 g2 = -(D2 g1 g1 + 1) := by
          field_simp [hne]
        linarith
      · have hpos : 0 < D2 g2 g2 := lt_of_le_of_ne (hD2_nn g2) (Ne.symm h0)
        have := hquad (-D2 g1 g2 / D2 g2 g2)
        have hmul := mul_le_mul_of_nonneg_right this hpos.le
        have hcalc : (D2 g1 g1 + 2 * (-D2 g1 g2 / D2 g2 g2) * D2 g1 g2 +
            (-D2 g1 g2 / D2 g2 g2) ^ 2 * D2 g2 g2) * D2 g2 g2 =
            D2 g1 g1 * D2 g2 g2 - (D2 g1 g2) ^ 2 := by field_simp [hpos.ne']; ring
        linarith
    have hL1 : TheoryLab.NNSubRiemannian.D45.piInner π f g1 =
        TheoryLab.NNSubRiemannian.D45.dirichlet P1 π g1 := by
      have hcomm : TheoryLab.NNSubRiemannian.D45.piInner π f g1 =
          TheoryLab.NNSubRiemannian.D45.piInner π g1 f := by
        unfold TheoryLab.NNSubRiemannian.D45.piInner; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm, show f = fun x => g1 x - TheoryLab.NNSubRiemannian.D45.markovApply P1 g1 x from funext fun x => (h1 x).symm]
      unfold TheoryLab.NNSubRiemannian.D45.piInner; simp only [mul_sub, Finset.sum_sub_distrib]
      exact (hrev1 g1 g1).2.1.symm
    have hL2 : D2 g1 g2 = TheoryLab.NNSubRiemannian.D45.piInner π f g1 := by
      dsimp only [D2]
      rw [show (fun x => g2 x - TheoryLab.NNSubRiemannian.D45.markovApply P2 g2 x) = f from funext h2]
      unfold TheoryLab.NNSubRiemannian.D45.piInner; exact Finset.sum_congr rfl fun _ _ => by ring
    have hL3 : D2 g2 g2 = TheoryLab.NNSubRiemannian.D45.piInner π f g2 := by
      dsimp only [D2]
      rw [show (fun x => g2 x - TheoryLab.NNSubRiemannian.D45.markovApply P2 g2 x) = f from funext h2]
      unfold TheoryLab.NNSubRiemannian.D45.piInner; exact Finset.sum_congr rfl fun _ _ => by ring
    have hle12 : TheoryLab.NNSubRiemannian.D45.piInner π f g1 ≤
        TheoryLab.NNSubRiemannian.D45.piInner π f g2 := by
      rw [hL2, hL3, hD2_diag] at hD2_cs
      have hD1_nn : 0 ≤ TheoryLab.NNSubRiemannian.D45.dirichlet P1 π g1 := (hrev1 g1 g1).2.2.1
      have hdom1 := hdir_dom g1
      have hsq : (TheoryLab.NNSubRiemannian.D45.piInner π f g1) ^ 2 ≤
          TheoryLab.NNSubRiemannian.D45.piInner π f g1 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 := by
        calc (TheoryLab.NNSubRiemannian.D45.piInner π f g1) ^ 2
            ≤ TheoryLab.NNSubRiemannian.D45.dirichlet P2 π g1 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 := hD2_cs
          _ ≤ TheoryLab.NNSubRiemannian.D45.dirichlet P1 π g1 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 := by
              refine mul_le_mul_of_nonneg_right hdom1 ?_
              rw [← hL3]; exact hD2_nn g2
          _ = TheoryLab.NNSubRiemannian.D45.piInner π f g1 * TheoryLab.NNSubRiemannian.D45.piInner π f g2 := by
              rw [hL1]
      rw [hL1] at hsq ⊢
      by_cases hz : TheoryLab.NNSubRiemannian.D45.dirichlet P1 π g1 = 0
      · rw [hz, ← hL3]; exact hD2_nn g2
      · have hpos : 0 < TheoryLab.NNSubRiemannian.D45.dirichlet P1 π g1 := lt_of_le_of_ne hD1_nn (Ne.symm hz)
        nlinarith
    linarith
  · -- (7) Metropolis–Hastings detailed balance & strict optimality
    intro S _ _ π Q α hπpos hQnn hQr hαbd hαrev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      unfold mhKernel
      rw [← Finset.add_sum_erase Finset.univ (fun y => if x = y then
        1 - ∑ z ∈ Finset.univ.erase x, Q x z * mhAccept π Q x z else Q x y * mhAccept π Q x y)
        (Finset.mem_univ x), if_pos rfl]
      have : ∑ y ∈ Finset.univ.erase x,
          (if x = y then 1 - ∑ z ∈ Finset.univ.erase x, Q x z * mhAccept π Q x z else Q x y * mhAccept π Q x y) =
          ∑ y ∈ Finset.univ.erase x, Q x y * mhAccept π Q x y :=
        Finset.sum_congr rfl fun y hy => if_neg (Ne.symm (Finset.ne_of_mem_erase hy))
      rw [this]; ring
    · intro x y
      unfold mhKernel
      by_cases hxy : x = y
      · subst hxy; rfl
      · rw [if_neg hxy, if_neg (Ne.symm hxy)]
        unfold mhAccept
        by_cases hQxy : Q x y = 0
        · by_cases hQyx : Q y x = 0
          · simp [hQxy, hQyx]
          · simp [hQxy, hQyx]
        · by_cases hQyx : Q y x = 0
          · simp [hQxy, hQyx]
          · rw [if_neg hQxy, if_neg hQyx]
            have hpxy : 0 < π x * Q x y := mul_pos (hπpos x) (lt_of_le_of_ne (hQnn x y) (Ne.symm hQxy))
            have hpyx : 0 < π y * Q y x := mul_pos (hπpos y) (lt_of_le_of_ne (hQnn y x) (Ne.symm hQyx))
            rcases le_total (π y * Q y x) (π x * Q x y) with hle | hle
            · rw [min_eq_right ((div_le_one hpxy).mpr hle), min_eq_left ((one_le_div hpyx).mpr hle)]
              field_simp [(hπpos x).ne', hQxy]
            · rw [min_eq_left ((one_le_div hpxy).mpr hle), min_eq_right ((div_le_one hpyx).mpr hle)]
              field_simp [(hπpos y).ne', hQyx]
    · intro x y hxy
      unfold mhKernel; rw [if_neg hxy]; unfold mhAccept
      by_cases hQxy : Q x y = 0
      · simp [hQxy]
      · rw [if_neg hQxy]
        have hpxy : 0 < π x * Q x y := mul_pos (hπpos x) (lt_of_le_of_ne (hQnn x y) (Ne.symm hQxy))
        have h1 : α x y ≤ 1 := (hαbd x y).2
        have h2 : α x y ≤ π y * Q y x / (π x * Q x y) := by
          rw [le_div_iff₀ hpxy]
          have := hαrev x y
          calc α x y * (π x * Q x y) = π y * Q y x * α y x := by linarith
            _ ≤ π y * Q y x * 1 := mul_le_mul_of_nonneg_left (hαbd y x).2 (mul_nonneg (hπpos y).le (hQnn y x))
            _ = π y * Q y x := by ring
        exact mul_le_mul_of_nonneg_left (le_min h1 h2) (hQnn x y)
    · intro r hr
      rcases le_total r 1 with hle | hge
      · rw [min_eq_right hle, div_lt_iff₀ (by linarith)]; nlinarith
      · rw [min_eq_left hge, div_lt_one (by linarith)]; linarith

/-! ### Part 5: Concrete Numerical Witnesses -/

/-- **Theorem 5 (`D56` / `D-20`): Concrete Numerical Witnesses**. -/
theorem burgers_shadowing_ergodic_peskun_d56_witness :
    -- (1) Burgers shock uL=1, uR=0 (s=1/2, η'=id, η''=1, q=u³/3): entropy rate = -1/12 < 0 vs +1/12 > 0
    ((let f : ℝ → ℝ := fun u => u ^ 2 / 2
      let η : ℝ → ℝ := fun u => u ^ 2 / 2
      let q : ℝ → ℝ := fun u => u ^ 3 / 3
      rhSpeed f 1 0 = 1 / 2 ∧
      rhSpeed f 1 0 * (η 1 - η 0) + (q 0 - q 1) = -1 / 12 ∧
      rhSpeed f 0 1 * (η 0 - η 1) + (q 1 - q 0) = 1 / 12) ∧
    -- (2) Van der Pol harmonic integral: r=1 (+3π/4) vs r=2 (0) vs r=3 (-5π/4)
    (vdpHarmonicIntegral 1 = 3 * Real.pi / 4 ∧
     vdpHarmonicIntegral 2 = 0 ∧
     vdpHarmonicIntegral 3 = -5 * Real.pi / 4) ∧
    -- (3) Kimura fixation at s=1, p=1/2 exceeds neutral 1/2
    (1 / 2 < kimuraFix 1 (1 / 2)) ∧
    -- (4) 2-state MH vs Barker on π = (1/3, 2/3) with symmetric swap Q = ![![0,1],[1,0]]:
    --     MH jump 1→0 is 1/2 > Barker jump 1→0 = 1/3, giving strictly larger Dirichlet form!
    (let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
     let Q : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1
     let barker : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else π j / (π i + π j)
     let f : Fin 2 → ℝ := ![2, -1]
     mhKernel π Q 1 0 = 1 / 2 ∧ barker 1 0 = 1 / 3 ∧
     TheoryLab.NNSubRiemannian.D45.dirichlet barker π f <
       TheoryLab.NNSubRiemannian.D45.dirichlet (mhKernel π Q) π f)) := by
  have hvdp := (bendixson_dulac_lienard_and_shadowing).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rhSpeed; norm_num
  · exact ⟨by rw [(hvdp 1).1]; ring, (hvdp 2).2.2.1 rfl, by rw [(hvdp 3).1]; ring⟩
  · exact (fisher_ess_wright_fisher_and_peskun.{0, 0}).2.2.2.2.2.1 1 (1 / 2) |>.2.2.2.2.2.2
      (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    have hmh : mhKernel ![1 / 3, 2 / 3] (fun i j => if i = j then 0 else 1) 1 0 = 1 / 2 := by
      simp [mhKernel, mhAccept]; norm_num
    have hmh01 : mhKernel ![1 / 3, 2 / 3] (fun i j => if i = j then 0 else 1) 0 1 = 1 := by
      simp [mhKernel, mhAccept]
    refine ⟨hmh, by norm_num, ?_⟩
    unfold TheoryLab.NNSubRiemannian.D45.dirichlet
    simp only [Fin.sum_univ_two, sub_self, sq, mul_zero, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, hmh, hmh01]
    norm_num

end

end TheoryLab.NNSubRiemannian.D56
