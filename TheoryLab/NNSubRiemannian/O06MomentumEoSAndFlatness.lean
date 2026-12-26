import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import TheoryLab.NNSubRiemannian.D04LearningRateSchedulesAndStability

/-!
# O06 (Cross-Pillar `O01 × O03 × D04 × M03` | Upgrades `O-2` & `D-5`):
# Heavy-Ball Momentum Edge of Stability (`2(1 + β)/η`) & Noise-Driven Flatness Drift

1. **Exact Heavy-Ball Momentum Stability Boundary (`O-2`, Polyak 1964)**:
   - Discrete Heavy-Ball momentum `v_{t+1} = β v_t - η λ x_t`, `x_{t+1} = x_t + v_{t+1}` (`0 ≤ β < 1`,
     `λ > 0`) satisfies the exact second-order recurrence `x_{t+1} = (1 + β - α) x_t - β x_{t-1}`
     with `α = η λ` and characteristic polynomial `p(μ) = μ² - (1 + β - α) μ + β`.
   - `heavyBall_schur_stability_iff`: exact Jury/Schur stability — ALL complex roots satisfy
     `‖μ‖ < 1` **iff** `0 < η λ < 2(1 + β)` (strictly widening `O03`'s GD `2/η` threshold by
     `(1 + β)` and recovering `O03` at `β = 0`!).
   - `heavyBall_boundary_and_divergence`: exact period-2 oscillation `x_t = (-1)^t` at
     `η λ = 2(1 + β)` (plus stationary root `μ = 1` at `α = 0`), real unstable root `μ < -1` for
     `α > 2(1 + β)`, and real unstable root `μ > 1` for `α < 0`.
   - `heavyBall_optimal_contraction_rate`: exact Polyak rate `√β` — in the underdamped/critical
     regime `(1 - √β)² ≤ α ≤ (1 + √β)²`, every complex root satisfies `‖μ‖ = √β`, and the exact
     quadratic Lyapunov energy `V(x, y) = x² - b x y + β y²` contracts identically as
     `V(x_{t+1}, x_t) = β^t V(x_1, x_0)` (giving explicit `x_t² ≤ C β^t` convergence!).

2. **Noise-Driven Sharpness Drift Along High-D Zero-Loss Fibers (`D-5`, `O03 × D04 × M03`)**:
   - Coupled `m`-dimensional bilinear zero-loss valley `ℓ_ε(x, s) = ½ ∑_k (s_k x_k - ε_k)²`
     (zero-loss fiber `{x = 0}` with Hessian sharpness `∂²L/∂x_k² = s_k²`, arbitrary `m ≥ 1`).
   - `valley_label_noise_exact_2step_drift`: starting from ANY point `(0, s)` on the zero-loss
     fiber, 2 steps of label-noise SGD with zero-mean uncorrelated noise (`𝔼[ε_k²] = σ_k²`) induce
     exact negative expected sharpness drift `𝔼[s_{2,k} - s_k] = -η³ s_k³ σ_k² < 0`!
   - `valley_equilibrium_flatness_drift`: combining `D04`'s fast-mode variance recurrence
     `v_{t+1} = (1 - η s_k²)² v_t + η² s_k² σ_k²` (equilibrium `v_* = η σ_k² / (2 - η s_k²)` for
     `0 < η s_k² < 2`!) with the slow fiber drift gives
     `𝔼[Δ s_k] = -η² s_k σ_k² / (2 - η s_k²) < 0` — strictly **monotone in sharpness `s_k`** (flattens
     the sharpest modes strictly fastest, and diverges to `-∞` at `O03`'s Edge of Stability
     `η s_k² → 2⁻`!).
3. **Concrete Quantitative Witnesses (`momentumEoSAndFlatness_o06_witnesses`)**:
   - `β = 81/100`: EoS widens `2.00 → 3.62`, exact period-2 oscillation at `η λ = 3.62`,
     Lyapunov `0.81^t` contraction at `α = 5/2`, vs. GD divergence at `α = 5/2`;
   - `m = 2` valley (`η = 1/10, σ² = 1, s = (4, 1)`): sharp mode (`η s₁² = 1.6` near EoS) drifts
     **19× faster** in equilibrium flatness rate (`-1/10` vs. `-1/190`) than the flat mode!
-/

open scoped BigOperators
open Real Complex

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Heavy-Ball Momentum Edge of Stability (`O-2`) -/

/-- One step of discrete Heavy-Ball momentum on quadratic mode `λ`:
`v' = β v - η λ x`, `x' = x + v'`. -/
def heavyBallStep (β η lam : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let v' := β * s.2 - η * lam * s.1
  (s.1 + v', v')

/-- Second-order recurrence form of Heavy-Ball momentum: `x_{t+1} = (1 + β - η λ) x_t - β x_{t-1}`. -/
lemma heavyBall_second_order (β η lam : ℝ) (s : ℝ × ℝ) :
    (heavyBallStep β η lam (heavyBallStep β η lam s)).1 =
      (1 + β - η * lam) * (heavyBallStep β η lam s).1 - β * s.1 := by
  simp only [heavyBallStep]; ring

/-- Complex characteristic polynomial `p(μ) = μ² - b μ + β` of Heavy-Ball with `b = 1 + β - α`. -/
def hbCharPoly (β α : ℝ) (μ : ℂ) : ℂ :=
  μ ^ 2 - ((1 + β - α : ℝ) : ℂ) * μ + (β : ℂ)

/-- **O06 Theorem 1 (`O-2` Exact Heavy-Ball Jury/Schur Stability `0 < η λ < 2(1 + β)`)**:
For ANY momentum `0 ≤ β < 1` and ANY real `α = η λ`:
Every complex root `μ` of `μ² - (1 + β - α) μ + β = 0` satisfies `‖μ‖ < 1` **iff**
`0 < α ∧ α < 2 * (1 + β)`.
At `β = 0`, this recovers `O03`'s exact GD threshold `0 < η λ < 2`; for `β > 0`, momentum strictly
widens the Edge of Stability threshold by factor `(1 + β)`. -/
theorem heavyBall_schur_stability_iff {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ μ : ℂ, hbCharPoly β α μ = 0 → ‖μ‖ < 1) ↔ (0 < α ∧ α < 2 * (1 + β)) := by
  set b : ℝ := 1 + β - α
  have hroot_pair : ∀ (μ₁ μ₂ : ℂ),
      μ₁ + μ₂ = (b : ℂ) → μ₁ * μ₂ = (β : ℂ) →
      ((‖μ₁‖ < 1 ∧ ‖μ₂‖ < 1) ↔ |b| < 1 + β) := by
    intro μ₁ μ₂ hsum hprod
    constructor
    · rintro ⟨h1, h2⟩
      have htri : ‖(b : ℂ)‖ ≤ ‖μ₁‖ + ‖μ₂‖ := by rw [← hsum]; exact norm_add_le μ₁ μ₂
      rw [Complex.norm_real, Real.norm_eq_abs] at htri
      -- Sharp Schur bound: `(1 - ‖μ₁‖)(1 - ‖μ₂‖) > 0` implies `‖μ₁‖ + ‖μ₂‖ < 1 + ‖μ₁‖‖μ₂‖ = 1 + β`!
      have hmul_norm : ‖μ₁‖ * ‖μ₂‖ = β := by
        have := congr_arg (fun z : ℂ => ‖z‖) hprod
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0] using this
      nlinarith
    · intro hb
      have hmul_norm : ‖μ₁‖ * ‖μ₂‖ = β := by
        have := congr_arg (fun z : ℂ => ‖z‖) hprod
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ0] using this
      -- Check whether discriminant is non-positive (complex conjugate roots) or positive (real roots)
      have hdisc_eq : (μ₁ - μ₂) ^ 2 = ((b ^ 2 - 4 * β : ℝ) : ℂ) := by
        have : (μ₁ - μ₂) ^ 2 = (μ₁ + μ₂) ^ 2 - 4 * (μ₁ * μ₂) := by ring
        rw [this, hsum, hprod]; push_cast; ring
      by_cases hdisc : b ^ 2 ≤ 4 * β
      · -- Complex roots: `‖μ₁‖ = ‖μ₂‖ = √β < 1`
        have him_eq : μ₁.im = -μ₂.im := by
          have := congr_arg Complex.im hsum
          simp only [Complex.add_im, Complex.ofReal_im] at this
          linarith
        have hre_eq : μ₁.re = μ₂.re ∨ μ₂.im = 0 := by
          have h := congr_arg Complex.im hprod
          simp only [Complex.mul_im, Complex.ofReal_im] at h
          rw [him_eq] at h
          by_cases hi : μ₂.im = 0
          · right; exact hi
          · left
            have hfac : (μ₁.re - μ₂.re) * μ₂.im = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hi)
        have hnorm_eq : ‖μ₁‖ = ‖μ₂‖ := by
          rcases hre_eq with hre | hi
          · apply congr_arg Real.sqrt
            rw [Complex.normSq_apply, Complex.normSq_apply, hre, him_eq]; ring
          · have hi1 : μ₁.im = 0 := by linarith
            have hd_im : ((μ₁ - μ₂) ^ 2).re = (μ₁.re - μ₂.re) ^ 2 := by
              rw [show μ₁ - μ₂ = ((μ₁.re - μ₂.re : ℝ) : ℂ) by
                apply Complex.ext <;> simp [hi, hi1]]
              norm_cast
            have hd_re : ((μ₁ - μ₂) ^ 2).re = b ^ 2 - 4 * β := by
              rw [hdisc_eq, Complex.ofReal_re]
            have hre0 : μ₁.re = μ₂.re := by nlinarith
            apply congr_arg Real.sqrt
            rw [Complex.normSq_apply, Complex.normSq_apply, hre0, hi, hi1]
        have hsq : ‖μ₁‖ ^ 2 = β := by
          calc ‖μ₁‖ ^ 2 = ‖μ₁‖ * ‖μ₁‖ := sq _
            _ = ‖μ₁‖ * ‖μ₂‖ := by rw [hnorm_eq]
            _ = β := hmul_norm
        have h1 : ‖μ₁‖ < 1 := by nlinarith [norm_nonneg μ₁]
        exact ⟨h1, by rwa [← hnorm_eq]⟩
      · -- Positive discriminant: real roots with `r₁ + r₂ = b`, `r₁ r₂ = β`, `|b| < 1 + β`
        push_neg at hdisc
        have hs_pos : 0 < Real.sqrt (b ^ 2 - 4 * β) := Real.sqrt_pos.mpr (by linarith)
        have hsq_s : Real.sqrt (b ^ 2 - 4 * β) ^ 2 = b ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
        set s : ℝ := Real.sqrt (b ^ 2 - 4 * β)
        have hsub : μ₁ - μ₂ = (s : ℂ) ∨ μ₁ - μ₂ = -(s : ℂ) := by
          have : (μ₁ - μ₂ - (s : ℂ)) * (μ₁ - μ₂ + (s : ℂ)) = 0 := by
            have := hdisc_eq; rw [← hsq_s] at this; push_cast at this; linear_combination this
          rcases mul_eq_zero.mp this with h | h
          · left; linear_combination h
          · right; linear_combination h
        have hroots_real : ∃ r₁ r₂ : ℝ, μ₁ = (r₁ : ℂ) ∧ μ₂ = (r₂ : ℂ) ∧
            r₁ + r₂ = b ∧ r₁ * r₂ = β := by
          rcases hsub with hs1 | hs2
          · refine ⟨(b + s) / 2, (b - s) / 2, ?_, ?_, by ring, by nlinarith⟩
            · apply mul_left_cancel₀ (two_ne_zero' ℂ); push_cast; linear_combination hsum + hs1
            · apply mul_left_cancel₀ (two_ne_zero' ℂ); push_cast; linear_combination hsum - hs1
          · refine ⟨(b - s) / 2, (b + s) / 2, ?_, ?_, by ring, by nlinarith⟩
            · apply mul_left_cancel₀ (two_ne_zero' ℂ); push_cast; linear_combination hsum + hs2
            · apply mul_left_cancel₀ (two_ne_zero' ℂ); push_cast; linear_combination hsum - hs2
        rcases hroots_real with ⟨r₁, r₂, hr₁, hr₂, hrs, hrp⟩
        rw [abs_lt] at hb
        have hp1 : 0 < (1 - r₁) * (1 - r₂) := by nlinarith
        have hpm1 : 0 < (1 + r₁) * (1 + r₂) := by nlinarith
        have hpos_iff : ∀ u v : ℝ, u * v = β → 0 < (1 - u) * (1 - v) → 0 < (1 + u) * (1 + v) →
            |u| < 1 ∧ |v| < 1 := by
          intro u v huv h1 h2
          rw [abs_lt, abs_lt]
          have hlt1 : u < 1 := by by_contra hge; push_neg at hge; nlinarith
          have hgt1 : -1 < u := by by_contra hle; push_neg at hle; nlinarith
          have hlt2 : v < 1 := by by_contra hge; push_neg at hge; nlinarith
          have hgt2 : -1 < v := by by_contra hle; push_neg at hle; nlinarith
          exact ⟨⟨hgt1, hlt1⟩, ⟨hgt2, hlt2⟩⟩
        rcases hpos_iff r₁ r₂ hrp hp1 hpm1 with ⟨h1, h2⟩
        rw [hr₁, hr₂, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact ⟨h1, h2⟩
  have hb_iff : |b| < 1 + β ↔ (0 < α ∧ α < 2 * (1 + β)) := by
    rw [abs_lt]; dsimp only [b]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hb_iff]
  constructor
  · intro hall
    by_cases hdisc : b ^ 2 ≤ 4 * β
    · -- Construct exact complex conjugate root pair
      set ω : ℝ := Real.sqrt (4 * β - b ^ 2) / 2
      have hω_sq : ω ^ 2 = β - b ^ 2 / 4 := by
        dsimp only [ω]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      let μ₁ : ℂ := ⟨b / 2, ω⟩
      let μ₂ : ℂ := ⟨b / 2, -ω⟩
      have hsum : μ₁ + μ₂ = (b : ℂ) := by apply Complex.ext <;> simp [μ₁, μ₂] <;> ring
      have hprod : μ₁ * μ₂ = (β : ℂ) := by
        apply Complex.ext
        · simp [μ₁, μ₂, Complex.mul_re]; linarith
        · simp [μ₁, μ₂, Complex.mul_im]; ring
      have h1 : hbCharPoly β α μ₁ = 0 := by
        dsimp only [hbCharPoly]; change μ₁ ^ 2 - (b : ℂ) * μ₁ + (β : ℂ) = 0
        rw [← hsum, ← hprod]; ring
      have h2 : hbCharPoly β α μ₂ = 0 := by
        dsimp only [hbCharPoly]; change μ₂ ^ 2 - (b : ℂ) * μ₂ + (β : ℂ) = 0
        rw [← hsum, ← hprod]; ring
      exact (hroot_pair μ₁ μ₂ hsum hprod).mp ⟨hall μ₁ h1, hall μ₂ h2⟩
    · push_neg at hdisc
      set s : ℝ := Real.sqrt (b ^ 2 - 4 * β)
      have hs_sq : s ^ 2 = b ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
      let μ₁ : ℂ := (((b + s) / 2 : ℝ) : ℂ)
      let μ₂ : ℂ := (((b - s) / 2 : ℝ) : ℂ)
      have hsum : μ₁ + μ₂ = (b : ℂ) := by dsimp only [μ₁, μ₂]; push_cast; ring
      have hprod : μ₁ * μ₂ = (β : ℂ) := by
        dsimp only [μ₁, μ₂]
        rw [← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (by nlinarith : (b + s) / 2 * ((b - s) / 2) = β)
      have h1 : hbCharPoly β α μ₁ = 0 := by
        dsimp only [hbCharPoly]; change μ₁ ^ 2 - (b : ℂ) * μ₁ + (β : ℂ) = 0
        rw [← hsum, ← hprod]; ring
      have h2 : hbCharPoly β α μ₂ = 0 := by
        dsimp only [hbCharPoly]; change μ₂ ^ 2 - (b : ℂ) * μ₂ + (β : ℂ) = 0
        rw [← hsum, ← hprod]; ring
      exact (hroot_pair μ₁ μ₂ hsum hprod).mp ⟨hall μ₁ h1, hall μ₂ h2⟩
  · intro hb μ hμ
    set μ₂ : ℂ := (b : ℂ) - μ
    have hsum : μ + μ₂ = (b : ℂ) := by dsimp only [μ₂]; ring
    have hprod : μ * μ₂ = (β : ℂ) := by
      dsimp only [μ₂]
      have : hbCharPoly β α μ = μ ^ 2 - (b : ℂ) * μ + (β : ℂ) := rfl
      rw [this] at hμ
      linear_combination -hμ
    exact ((hroot_pair μ μ₂ hsum hprod).mpr hb).1

/-- **O06 Theorem 1b (`O-2` Exact Boundary Period-2 Oscillation & Instability Modes)**:
1. At `η λ = 2(1 + β)`: `μ = -1` is a root and `(x₀, v₀) = (1, 2)` produces exact period-2
   oscillation `x_t = (-1)^t` (never decaying!);
2. At `η λ = 0`: `μ = 1` is a stationary root;
3. For `η λ > 2(1 + β)` (or `η λ < 0`), there is an explicit real root with `|μ| > 1`. -/
theorem heavyBall_boundary_and_divergence {β : ℝ} (hβ0 : 0 ≤ β) :
    (∀ (η lam : ℝ), η * lam = 2 * (1 + β) →
      hbCharPoly β (η * lam) (-1) = 0 ∧
      ∀ t : ℕ, ((heavyBallStep β η lam)^[t] (1, 2)).1 = (-1 : ℝ) ^ t ∧
        ((heavyBallStep β η lam)^[t] (1, 2)).2 = 2 * (-1 : ℝ) ^ t) ∧
    (hbCharPoly β 0 1 = 0) ∧
    (∀ α : ℝ, 2 * (1 + β) < α → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ r < -1) ∧
    (∀ α : ℝ, α < 0 → ∃ r : ℝ, hbCharPoly β α (r : ℂ) = 0 ∧ 1 < r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η lam hα
    refine ⟨by simp only [hbCharPoly, hα]; push_cast; ring, ?_⟩
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with ⟨hx, hv⟩
        dsimp only [heavyBallStep]
        rw [hx, hv, hα, pow_succ]
        constructor <;> ring
  · simp only [hbCharPoly]; push_cast; ring
  · intro α hα
    set b : ℝ := 1 + β - α
    have hb_lt : b < -(1 + β) := by dsimp only [b]; linarith
    have hdisc : 0 < b ^ 2 - 4 * β := by nlinarith [sq_nonneg (1 - β)]
    set s : ℝ := Real.sqrt (b ^ 2 - 4 * β)
    have hs_sq : s ^ 2 = b ^ 2 - 4 * β := Real.sq_sqrt hdisc.le
    refine ⟨(b - s) / 2, ?_, ?_⟩
    · dsimp only [hbCharPoly]; change (((b - s) / 2 : ℝ) : ℂ) ^ 2 - (b : ℂ) * (((b - s) / 2 : ℝ) : ℂ) + (β : ℂ) = 0
      norm_cast; nlinarith
    · have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
      have hsq_cmp : (b + 2) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
  · intro α hα
    set b : ℝ := 1 + β - α
    have hb_gt : 1 + β < b := by dsimp only [b]; linarith
    have hdisc : 0 < b ^ 2 - 4 * β := by nlinarith [sq_nonneg (1 - β)]
    set s : ℝ := Real.sqrt (b ^ 2 - 4 * β)
    have hs_sq : s ^ 2 = b ^ 2 - 4 * β := Real.sq_sqrt hdisc.le
    refine ⟨(b + s) / 2, ?_, ?_⟩
    · dsimp only [hbCharPoly]; change (((b + s) / 2 : ℝ) : ℂ) ^ 2 - (b : ℂ) * (((b + s) / 2 : ℝ) : ℂ) + (β : ℂ) = 0
      norm_cast; nlinarith
    · have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
      have hsq_cmp : (2 - b) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith

/-- **O06 Theorem 1c (`O-2` Exact Polyak `√β` Optimal Contraction Rate & Real Lyapunov Decay)**:
In the underdamped/critical regime `(1 - √β)² ≤ η λ ≤ (1 + √β)²` (`0 < β < 1`):
1. Every complex root of `hbCharPoly` has exact modulus `‖μ‖ = √β`;
2. The real quadratic energy `V(x, y) = x² - b x y + β y²` (`b = 1 + β - η λ`) satisfies the exact
   multiplicative contraction `V(x_{t+1}, x_t) = β^t V(x_1, x_0)` for ALL `t : ℕ`;
3. Whenever strictly underdamped (`b² < 4 β`), `x_t² ≤ (V(x_1, x_0) / (1 - b²/(4β))) · β^t`! -/
theorem heavyBall_optimal_contraction_rate {β η lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hlo : (1 - Real.sqrt β) ^ 2 ≤ η * lam)
    (hhi : η * lam ≤ (1 + Real.sqrt β) ^ 2) :
    let b : ℝ := 1 + β - η * lam
    (b ^ 2 ≤ 4 * β) ∧
    (∀ μ : ℂ, hbCharPoly β (η * lam) μ = 0 → ‖μ‖ = Real.sqrt β) ∧
    (∀ s : ℝ × ℝ, ∀ t : ℕ,
      let st := (heavyBallStep β η lam)^[t] s
      let st1 := (heavyBallStep β η lam)^[t + 1] s
      let s1 := heavyBallStep β η lam s
      let V : ℝ → ℝ → ℝ := fun x y => x ^ 2 - b * x * y + β * y ^ 2
      V st1.1 st.1 = β ^ t * V s1.1 s.1 ∧
      (b ^ 2 < 4 * β →
        st1.1 ^ 2 ≤ (V s1.1 s.1 / (1 - b ^ 2 / (4 * β))) * β ^ t)) := by
  intro b
  have hsqβ : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
  have hb_abs : |b| ≤ 2 * Real.sqrt β := by
    rw [abs_le]; dsimp only [b]; constructor <;> nlinarith
  have hb2 : b ^ 2 ≤ 4 * β := by
    have := sq_le_sq' (by linarith [Real.sqrt_nonneg β]) (abs_le.mp hb_abs).2
    nlinarith [abs_le.mp hb_abs]
  refine ⟨hb2, ?_, ?_⟩
  · intro μ hμ
    have hsum : μ + ((b : ℂ) - μ) = (b : ℂ) := by ring
    have hprod : μ * ((b : ℂ) - μ) = (β : ℂ) := by
      have : hbCharPoly β (η * lam) μ = μ ^ 2 - (b : ℂ) * μ + (β : ℂ) := rfl
      rw [this] at hμ; linear_combination -hμ
    have hre_sq : (μ.re - b / 2) ^ 2 + (β - b ^ 2 / 4 - μ.im ^ 2) = 0 ∧
        (2 * μ.re - b) * μ.im = 0 := by
      have hr := congr_arg Complex.re hμ
      have hi := congr_arg Complex.im hμ
      simp only [hbCharPoly, sq, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hr
      simp only [hbCharPoly, sq, Complex.add_im, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im] at hi
      constructor <;> linarith
    have hnormSq : Complex.normSq μ = β := by
      rw [Complex.normSq_apply]
      rcases mul_eq_zero.mp hre_sq.2 with hre | him
      · have : μ.re = b / 2 := by linarith
        rw [this] at hre_sq; nlinarith
      · have hre_eq : μ.re = b / 2 := by
          rw [him] at hre_sq; nlinarith [sq_nonneg (μ.re - b / 2)]
        rw [him, hre_eq] at hre_sq ⊢; nlinarith
    rw [Complex.norm_def, hnormSq]
  · intro s t
    let V : ℝ → ℝ → ℝ := fun x y => x ^ 2 - b * x * y + β * y ^ 2
    have hstep_V : ∀ u : ℝ × ℝ,
        V (heavyBallStep β η lam (heavyBallStep β η lam u)).1 (heavyBallStep β η lam u).1 =
          β * V (heavyBallStep β η lam u).1 u.1 := by
      intro u
      rw [heavyBall_second_order]
      dsimp only [V, b]; ring
    have hiter_V : ∀ k : ℕ,
        V ((heavyBallStep β η lam)^[k + 1] s).1 ((heavyBallStep β η lam)^[k] s).1 =
          β ^ k * V (heavyBallStep β η lam s).1 s.1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have h1 : (heavyBallStep β η lam)^[k + 1 + 1] s =
              heavyBallStep β η lam (heavyBallStep β η lam ((heavyBallStep β η lam)^[k] s)) := by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have h2 : (heavyBallStep β η lam)^[k + 1] s =
              heavyBallStep β η lam ((heavyBallStep β η lam)^[k] s) :=
            Function.iterate_succ_apply' _ _ _
          rw [h1, h2, hstep_V, ← h2, ih, pow_succ]; ring
    refine ⟨hiter_V t, ?_⟩
    intro hstrict
    set x : ℝ := ((heavyBallStep β η lam)^[t + 1] s).1
    set y : ℝ := ((heavyBallStep β η lam)^[t] s).1
    have hdenom_pos : 0 < 1 - b ^ 2 / (4 * β) := by
      have : b ^ 2 / (4 * β) < 1 := (div_lt_one (by positivity)).mpr hstrict
      linarith
    have hcoerc : (1 - b ^ 2 / (4 * β)) * x ^ 2 ≤ V x y := by
      dsimp only [V]
      have hcomp : V x y - (1 - b ^ 2 / (4 * β)) * x ^ 2 =
          (b ^ 2 / (4 * β)) * x ^ 2 - b * x * y + β * y ^ 2 := by dsimp only [V]; ring
      have hsq : (b ^ 2 / (4 * β)) * x ^ 2 - b * x * y + β * y ^ 2 =
          β * (y - (b / (2 * β)) * x) ^ 2 := by field_simp [hβ0.ne']; ring
      linarith [hcomp, hsq, mul_nonneg hβ0.le (sq_nonneg (y - (b / (2 * β)) * x))]
    have hVt := hiter_V t
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom_pos]
    have h1 : (1 - b ^ 2 / (4 * β)) * x ^ 2 ≤ β ^ t * V (heavyBallStep β η lam s).1 s.1 :=
      le_trans hcoerc (by simpa [x, y] using hVt.le)
    linarith

/-! ### 2. Noise-Driven Sharpness Drift Along Zero-Loss Fibers (`D-5`, `O03 × D04 × M03`) -/

/-- One step of label-noise SGD on the coupled `m`-mode bilinear zero-loss valley
`ℓ_ε(x, s) = (1/2) ∑_k (s_k x_k - ε_k)²` (zero-loss fiber `{x = 0}`, sharpness `s_k²`). -/
def valleyNoiseSGD {m : ℕ} (η : ℝ) (x s ε : Fin m → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun k => x k - η * s k * (s k * x k - ε k),
   fun k => s k - η * x k * (s k * x k - ε k))

/-- **O06 Theorem 2a (`D-5` Exact 2-Step Noise-Driven Flatness Drift Along Zero-Loss Fiber)**:
Starting from ANY point `(0, s)` on the `m`-dimensional zero-loss fiber `{x = 0}` with ANY
sharpnesses `s_k > 0`, 2 steps of label-noise SGD with independent zero-mean noise
(`𝔼[ε_{0,k}²] = σ_k²`, `𝔼[ε_{1,k}] = 0`) leave `s_1 = s` unchanged and strictly decrease every
mode's expected sharpness by the exact cubic law **`𝔼[s_{2,k} - s_k] = -η³ s_k³ σ_k² < 0`**! -/
theorem valley_label_noise_exact_2step_drift {m : ℕ} {ι : Type*} [Fintype ι]
    (wt : ι → ℝ) (ε₀ ε₁ : ι → Fin m → ℝ) (η : ℝ) (s σSq : Fin m → ℝ)
    (hη : 0 < η) (hs : ∀ k, 0 < s k) (hσ : ∀ k, 0 < σSq k)
    (hvar0 : ∀ k, ∑ ω, wt ω * (ε₀ ω k) ^ 2 = σSq k)
    (hcross : ∀ k, ∑ ω, wt ω * (ε₀ ω k * ε₁ ω k) = 0) :
    let step1 := fun ω => valleyNoiseSGD η 0 s (ε₀ ω)
    let step2 := fun ω => valleyNoiseSGD η (step1 ω).1 (step1 ω).2 (ε₁ ω)
    (∀ ω k, (step1 ω).2 k = s k) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) = -(η ^ 3 * (s k) ^ 3 * σSq k)) ∧
    (∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) < 0) := by
  intro step1 step2
  have hs1 : ∀ ω k, (step1 ω).2 k = s k := by
    intro ω k; simp [step1, valleyNoiseSGD]
  have hx1 : ∀ ω k, (step1 ω).1 k = η * s k * ε₀ ω k := by
    intro ω k; simp [step1, valleyNoiseSGD]
  have hdrift : ∀ k, ∑ ω, wt ω * ((step2 ω).2 k - s k) = -(η ^ 3 * (s k) ^ 3 * σSq k) := by
    intro k
    have hpt : ∀ ω, (step2 ω).2 k - s k =
        -(η ^ 3 * (s k) ^ 3) * (ε₀ ω k) ^ 2 + (η ^ 2 * s k) * (ε₀ ω k * ε₁ ω k) := by
      intro ω
      dsimp only [step2, valleyNoiseSGD]
      rw [hs1 ω k, hx1 ω k]; ring
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    calc ∑ ω, wt ω * (-(η ^ 3 * (s k) ^ 3) * (ε₀ ω k) ^ 2) +
            ∑ ω, wt ω * ((η ^ 2 * s k) * (ε₀ ω k * ε₁ ω k))
        = -(η ^ 3 * (s k) ^ 3) * (∑ ω, wt ω * (ε₀ ω k) ^ 2) +
            (η ^ 2 * s k) * (∑ ω, wt ω * (ε₀ ω k * ε₁ ω k)) := by
            congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring)
      _ = -(η ^ 3 * (s k) ^ 3 * σSq k) := by rw [hvar0 k, hcross k]; ring
  refine ⟨hs1, hdrift, fun k => ?_⟩
  rw [hdrift k]
  have : 0 < η ^ 3 * (s k) ^ 3 * σSq k := by
    have := hs k; have := hσ k; positivity
  linarith

/-- **O06 Theorem 2b (`D-5 × D04 × O03` Fast-Equilibrium Flatness Drift & EoS Acceleration)**:
Coupling `D04`'s variance recurrence `v_{t+1} = (1 - η s_k²)² v_t + η² s_k² σ_k²` (stable iff
`0 < η s_k² < 2`, i.e., `O03`'s Edge of Stability!) to the slow fiber drift `Δs_k = -η s_k v_*`:
1. Exact fast-mode equilibrium variance `v_*(s_k) = η σ_k² / (2 - η s_k²)`;
2. Exact equilibrium flatness drift `drift(s_k) = -η² s_k σ_k² / (2 - η s_k²) < 0`;
3. **Strict sharpness ordering**: if `0 < s_flat < s_sharp` and `η s_sharp² < 2`, the sharper mode
   flattens **STRICTLY faster** (`drift(s_sharp) < drift(s_flat) < 0`) — proving implicit bias
   toward flat minima across all active modes!
4. Reuses `D04.wsd_stable_noise_floor_and_decay_drop` directly for global convergence to `v_*`. -/
theorem valley_equilibrium_flatness_drift {η σSq s_k : ℝ}
    (hη : 0 < η) (hσ : 0 < σSq) (hs : 0 < s_k) (heos : η * s_k ^ 2 < 2) :
    let vStar : ℝ := η * σSq / (2 - η * s_k ^ 2)
    let drift : ℝ → ℝ := fun s => -(η ^ 2 * s * σSq / (2 - η * s ^ 2))
    -- 1. Fixed point of D04 variance recurrence with λ = s_k², noise = s_k² σ²
    ((1 - η * s_k ^ 2) ^ 2 * vStar + η ^ 2 * (s_k ^ 2 * σSq) = vStar) ∧
    -- 2. Exact negative flatness drift matching -η s_k vStar
    (-η * s_k * vStar = drift s_k ∧ drift s_k < 0) ∧
    -- 3. Global convergence of fast-mode variance v_n → vStar (reusing D04!)
    (∀ v₀ : ℝ, ∀ n : ℕ,
      noisyVarIter (fun _ => η) (s_k ^ 2) (s_k ^ 2 * σSq) v₀ n - vStar =
        (1 - η * s_k ^ 2) ^ (2 * n) * (v₀ - vStar)) ∧
    -- 4. Strict sharpness monotonicity: sharper mode flattens strictly faster!
    (∀ s_flat : ℝ, 0 < s_flat → s_flat < s_k → drift s_k < drift s_flat) := by
  intro vStar drift
  have hden : 0 < 2 - η * s_k ^ 2 := by linarith
  have hlam : 0 < s_k ^ 2 := sq_pos_of_pos hs
  have hv_eq : stableNoiseFloor η (s_k ^ 2) (s_k ^ 2 * σSq) = vStar := by
    unfold stableNoiseFloor; dsimp only [vStar]; field_simp [hlam.ne', hden.ne']
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [vStar]; field_simp [hden.ne']; ring
  · dsimp only [vStar, drift]; field_simp [hden.ne']
  · dsimp only [drift]
    have hpos : 0 < η ^ 2 * s_k * σSq / (2 - η * s_k ^ 2) := by positivity
    linarith
  · intro v₀ n
    have hwsd := (wsd_stable_noise_floor_and_decay_drop (v₀ := v₀) hη hlam heos
      (mul_pos hlam hσ)).2.1 n
    rw [hv_eq] at hwsd; linarith
  · intro s_flat hsf hlt
    dsimp only [drift]
    have hsq_lt : s_flat ^ 2 < s_k ^ 2 := by nlinarith
    have hden_f : 0 < 2 - η * s_flat ^ 2 := by nlinarith
    have hnum_lt : η ^ 2 * s_flat * σSq < η ^ 2 * s_k * σSq := by
      have : 0 < η ^ 2 * σSq := by positivity
      nlinarith
    have hquot_lt : η ^ 2 * s_flat * σSq / (2 - η * s_flat ^ 2) <
        η ^ 2 * s_k * σSq / (2 - η * s_k ^ 2) := by
      rw [div_lt_div_iff₀ hden_f hden]
      have hden_lt : 2 - η * s_k ^ 2 < 2 - η * s_flat ^ 2 := by nlinarith
      have hnum_k_pos : 0 < η ^ 2 * s_k * σSq := by positivity
      calc η ^ 2 * s_flat * σSq * (2 - η * s_k ^ 2)
          < η ^ 2 * s_k * σSq * (2 - η * s_k ^ 2) := mul_lt_mul_of_pos_right hnum_lt hden
        _ < η ^ 2 * s_k * σSq * (2 - η * s_flat ^ 2) := mul_lt_mul_of_pos_left hden_lt hnum_k_pos
    linarith

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **O06 Concrete Witnesses**:
1. **Heavy-Ball Momentum `β = 81/100` (`√β = 9/10`)**:
   - EoS boundary widens strictly from `2` (GD) to **`3.62 = 2 * (1 + 81/100)`**;
   - At `α = 5/2 = 2.5` (where GD diverges: `|1 - 2.5| = 1.5 > 1`!), momentum is strictly stable
     and contracts at exact optimal rate `9/10` (`V_t = (81/100)^t V_0`!);
   - At `α = 3.62`, exact period-2 oscillation `x_t = (-1)^t` occurs;
2. **Sharpness-ordered flatness drift (`η = 1/10, σ² = 1, s_sharp = 4, s_flat = 1`)**:
   - Sharp mode (`η s_sharp² = 1.6 < 2`) drifts at `-1/10`, flat mode (`η s_flat² = 0.1`) drifts at
     `-1/190` — the sharp mode flattens **exactly `19×` faster**! -/
theorem momentumEoSAndFlatness_o06_witnesses :
    -- 1. β = 81/100 momentum EoS & GD-vs-momentum separation at α = 5/2
    ((2 * (1 + (81 / 100 : ℝ)) = 181 / 50) ∧
     (∀ μ : ℂ, hbCharPoly (81 / 100) (5 / 2) μ = 0 → ‖μ‖ = 9 / 10) ∧
     (1 < |1 - (5 / 2 : ℝ)|) ∧
     (∀ t : ℕ, ((heavyBallStep (81 / 100) (181 / 50) 1)^[t] (1, 2)).1 = (-1 : ℝ) ^ t)) ∧
    -- 2. 19× sharpness-ordered flatness drift ratio
    (let drift : ℝ → ℝ := fun s => -((1 / 10 : ℝ) ^ 2 * s * 1 / (2 - (1 / 10 : ℝ) * s ^ 2))
     drift 4 = -(1 / 10) ∧
     drift 1 = -(1 / 190) ∧
     drift 4 = 19 * drift 1) := by
  refine ⟨⟨by norm_num, ?_, by norm_num, ?_⟩, ?_⟩
  · intro μ hμ
    have hsqrt : Real.sqrt (81 / 100 : ℝ) = 9 / 10 := by
      rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h := (heavyBall_optimal_contraction_rate (β := 81 / 100) (η := 5 / 2) (lam := 1)
      (by norm_num) (by norm_num) (by rw [hsqrt]; norm_num) (by rw [hsqrt]; norm_num)).2.1 μ
      (by simpa using hμ)
    rwa [hsqrt] at h
  · intro t
    exact ((heavyBall_boundary_and_divergence (β := 81 / 100) (by norm_num)).1
      (181 / 50) 1 (by norm_num)).2 t |>.1
  · intro drift; dsimp only [drift]; norm_num

end TheoryLab.NNSubRiemannian
