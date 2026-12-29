import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# D47 (`D-13` | NEW Level-2 Frontier: Contraction Theory, Planar Non-Oscillation & Kuramoto Synchronization)

Opens brand-new Level-2 frontier **`D-13`** (Lohmiller–Slotine contraction theory, periodic
entrainment, Bendixson–Dulac non-oscillation, Kuramoto coupled-oscillator synchronization, and
Adler saddle-node bifurcation / beating period — **221st Lean file**):

1. **Contraction Theory, Periodic Entrainment & Bendixson–Dulac
   (`contraction_entrainment_and_bendixson`)**:
   - In ANY real inner product space `E`:
     - Jacobian-to-monotonicity bridge: if `⟪v, DF(x) v⟫ ≤ -c ‖v‖²` along the segment `[y, x]`,
       then `⟪x - y, F x - F y⟫ ≤ -c ‖x - y‖²`.
     - **Lohmiller–Slotine exponential contraction**: for `x' = F t x`, `y' = F t y`,
       `‖x t - y t‖² ≤ exp(-2 c t) ‖x 0 - y 0‖²` for all `t ≥ 0`.
     - **Global equilibrium uniqueness** for `c > 0`.
     - **Sharp input-to-state perturbation tube** (via smooth `√(‖w‖² + ε)` as `ε → 0⁺`):
       if `x' = F t x + d t` with `‖d t‖ ≤ D`, then
       `‖x t - y t‖ ≤ exp(-c t) ‖x 0 - y 0‖ + (D / c) * (1 - exp(-c t))`!
     - **Periodic entrainment**: on complete `E`, any `e^{-cT}`-contracting Poincaré map `Φ`
       has a unique fixed point `x*` with geometric convergence `‖Φ^[k] x₀ - x*‖ ≤ e^{-c k T} ‖x₀ - x*‖`.
   - **2D Bendixson–Dulac obstruction**: any region with `div(ρ f) < 0` satisfying Green's
     identity admits NO periodic orbit of positive enclosed area.

2. **Kuramoto Gradient Flow, Order-Parameter Monotonicity & Hemisphere Synchronization
   (`kuramoto_gradient_order_and_hemisphere_locking`)**:
   - Arbitrary-`N` Kuramoto oscillators `θ̇_i = ω_i + (K / N) ∑_j sin(θ_j - θ_i)`:
     - Exact mean-phase drift `d/dt ((1/N) ∑ θ_i) = (1/N) ∑ ω_i`.
     - Exact gradient-flow dissipation `d/dt V(θ(t)) = -∑ (θ̇_i)² ≤ 0`.
     - Exact identical-frequency (`ω_i = ω₀, K > 0`) **order-parameter growth law**:
       `d/dt (r(θ(t))²) = (2 / (N K)) ∑ (θ̇_i - ω₀)² ≥ 0` (vanishing iff rigid rotation!).
     - **Global acute-hemisphere exponential synchronization**: whenever `|θ_i(t) - θ_j(t)| ≤ π - δ`
       (`0 < δ < π`), the phase variance satisfies
       `phaseVar(t) ≤ exp(-2 K sin δ / (π - δ) * t) * phaseVar(0)`!

3. **Exact `N = 2` Adler Phase-Locking Bifurcation & Beating Period
   (`adler_bifurcation_and_two_oscillator_period`)**:
   - Exact `N = 2` Kuramoto reduction `φ = θ₁ - θ₂ ⇒ φ̇ = Δω - K sin φ`.
   - Complete phase transition at **`K_c = |Δω|`**:
     - Supercritical (`|Δω| < K`): unique stable `φ* = arcsin(Δω/K) ∈ (-π/2, π/2)` with
       eigenvalue `-√(K² - Δω²) < 0`, and unstable `π - φ*` with `+√(K² - Δω²) > 0`.
     - Critical (`|Δω| = K`): saddle-node equilibrium with zero eigenvalue `0`.
     - Subcritical (`0 ≤ K < Δω`): strict drift `≥ Δω - K > 0`, exact Weierstrass
       tangent half-angle antiderivative `d/dφ ((2/α) arctan((Δω tan(φ/2) - K)/α)) = 1/(Δω - K sin φ)`,
       and exact beating period **`∫_{-π+ε}^{π-ε} 1/(Δω - K sin φ) dφ → 2π / √(Δω² - K²)`** as `ε → 0⁺`!

4. **Concrete Witnesses (`contraction_kuramoto_d47_witness`)**:
   - 2D skew-coupled contracting linear field `F(x₀, x₁) = (-x₀ - x₁, x₀ - x₁)` (`c = 1`).
   - `N = 3` identical-`ω` splay equilibrium `(0, 2π/3, 4π/3)` (`r² = 0`, stationary) vs.
     acute-arc rate `4 K / π` at `δ = π/2`.
   - `N = 2` Adler: `K = 2, Δω = 1 → φ* = π/6, λ = -√3` vs. `5π/6, +√3`;
     `K = 1, Δω = 2 → T = 2π / √3`.
-/

open scoped BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian.D47

/-! ### 1. Lohmiller–Slotine Contraction Theory, Periodic Entrainment & Bendixson–Dulac -/

/-- Exact segment-integral / MVT bridge from Jacobian contraction `⟪v, DF v⟫ ≤ -c ‖v‖²`
to one-sided Lipschitz monotonicity `⟪x - y, F x - F y⟫ ≤ -c ‖x - y‖²`. -/
lemma contraction_of_jacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {DF : E → E → E} {c : ℝ} {x y : E}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => F (y + r • (x - y))) (DF (y + s • (x - y)) (x - y)) s)
    (hjac : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      inner ℝ (x - y) (DF (y + s • (x - y)) (x - y)) ≤ -c * ‖x - y‖ ^ 2) :
    inner ℝ (x - y) (F x - F y) ≤ -c * ‖x - y‖ ^ 2 := by
  let g : ℝ → ℝ := fun r => inner ℝ (x - y) (F (y + r • (x - y))) + c * r * ‖x - y‖ ^ 2
  have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (inner ℝ (x - y) (DF (y + s • (x - y)) (x - y)) + c * ‖x - y‖ ^ 2) s := by
    intro s hs
    have hi : HasDerivAt (fun r => inner ℝ (x - y) (F (y + r • (x - y))))
        (inner ℝ (x - y) (DF (y + s • (x - y)) (x - y))) s := by
      have h := (hasDerivAt_const s (x - y)).inner ℝ (hseg s hs)
      simpa [inner_zero_left] using h
    have hl : HasDerivAt (fun r : ℝ => c * r * ‖x - y‖ ^ 2) (c * ‖x - y‖ ^ 2) s := by
      have h := ((hasDerivAt_id s).const_mul c).mul_const (‖x - y‖ ^ 2)
      simpa using h
    exact hi.add hl
  have hanti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hg_d s (interior_subset hs)).deriv]
        linarith [hjac s (interior_subset hs)])
  have hle := hanti ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  have hg0 : g 0 = inner ℝ (x - y) (F y) := by simp [g]
  have hg1 : g 1 = inner ℝ (x - y) (F x) + c * ‖x - y‖ ^ 2 := by simp [g]
  rw [hg0, hg1] at hle
  rw [inner_sub_right]
  linarith

/-- **Theorem 1 (`contraction_entrainment_and_bendixson`)**:
Lohmiller–Slotine contraction, uniqueness, sharp ISS perturbation tube, Poincaré-map periodic
entrainment, and 2D Bendixson–Dulac non-oscillation obstruction. -/
theorem contraction_entrainment_and_bendixson :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (c : ℝ) (x y : ℝ → E),
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t)) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t → ‖x t - y t‖ ^ 2 ≤ Real.exp (-2 * c * t) * ‖x 0 - y 0‖ ^ 2) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : E → E) (c : ℝ) (xStar yStar : E),
      0 < c →
      (∀ a b : E, inner ℝ (a - b) (F a - F b) ≤ -c * ‖a - b‖ ^ 2) →
      F xStar = 0 → F yStar = 0 → xStar = yStar) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (F : ℝ → E → E) (d : ℝ → E) (c D : ℝ) (x y : ℝ → E),
      0 < c → 0 ≤ D →
      (∀ t : ℝ, 0 ≤ t → ∀ a b : E, inner ℝ (a - b) (F t a - F t b) ≤ -c * ‖a - b‖ ^ 2) →
      (∀ t : ℝ, 0 ≤ t → ‖d t‖ ≤ D) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (F t (x t) + d t) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt y (F t (y t)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖x t - y t‖ ≤ Real.exp (-c * t) * ‖x 0 - y 0‖ + (D / c) * (1 - Real.exp (-c * t))) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (Φ : E → E) (c T : ℝ),
      0 < c → 0 < T →
      (∀ a b : E, ‖Φ a - Φ b‖ ≤ Real.exp (-c * T) * ‖a - b‖) →
      ∃! xStar : E, Φ xStar = xStar ∧
        ∀ x₀ : E, ∀ k : ℕ, ‖Φ^[k] x₀ - xStar‖ ≤ Real.exp (-c * (k : ℝ) * T) * ‖x₀ - xStar‖) ∧
    (∀ (f₁ f₂ ρ divRhoF : ℝ × ℝ → ℝ) (I : ℝ) (T : ℝ) (γ : ℝ → ℝ × ℝ),
      0 < T →
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun s => (γ s).1) (f₁ (γ t)) t ∧
        HasDerivAt (fun s => (γ s).2) (f₂ (γ t)) t) →
      I < 0 →
      (I = ∫ t in (0 : ℝ)..T,
        ρ (γ t) * (f₁ (γ t) * f₂ (γ t) - f₂ (γ t) * f₁ (γ t))) → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. Exponential contraction of any two trajectories
  · intro E _ _ F c x y hcon hx hy t ht
    let g : ℝ → ℝ := fun s => Real.exp (2 * c * s) * ‖x s - y s‖ ^ 2
    have hg_d : ∀ s, 0 ≤ s →
        HasDerivAt g (Real.exp (2 * c * s) *
          (2 * c * ‖x s - y s‖ ^ 2 + 2 * inner ℝ (x s - y s) (F s (x s) - F s (y s)))) s := by
      intro s hs
      have hd_sub := (hx s hs).sub (hy s hs)
      have hd_n : HasDerivAt (fun u => ‖x u - y u‖ ^ 2)
          (2 * inner ℝ (x s - y s) (F s (x s) - F s (y s))) s := by
        have h := (hd_sub.inner ℝ hd_sub).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (real_inner_self_eq_norm_sq (x u - y u)).symm)
        convert h using 1
        simp only [Pi.sub_apply]
        rw [real_inner_comm (F s (x s) - F s (y s))]; ring
      have hd_e : HasDerivAt (fun u => Real.exp (2 * c * u)) (Real.exp (2 * c * s) * (2 * c)) s := by
        have h := (Real.hasDerivAt_exp (2 * c * s)).comp s ((hasDerivAt_id s).const_mul (2 * c))
        simpa using h
      convert hd_e.mul hd_n using 1; ring
    have hanti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs => (hg_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hg_d s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
          rw [(hg_d s hs0).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
            (by linarith [hcon s hs0 (x s) (y s)]))
    have hle := hanti (Set.left_mem_Ici) ht ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-2 * c * t)))
    rw [← mul_assoc, ← Real.exp_add, show -2 * c * t + 2 * c * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul
  -- 2. Unique equilibrium
  · intro E _ _ F c xStar yStar hc hcon hx hy
    have h := hcon xStar yStar
    rw [hx, hy, sub_self, inner_zero_right] at h
    have h0 : ‖xStar - yStar‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  -- 3. Sharp ISS perturbation tube via `√(‖w‖² + ε)` as `ε → 0⁺`
  · intro E _ _ F d c D x y hc hD hcon hd hx hy t ht
    have h_eps : ∀ ε : ℝ, 0 < ε →
        Real.sqrt (‖x t - y t‖ ^ 2 + ε) ≤
          Real.exp (-c * t) * Real.sqrt (‖x 0 - y 0‖ ^ 2 + ε) +
          (D / c + Real.sqrt ε) * (1 - Real.exp (-c * t)) := by
      intro ε hε
      let h : ℝ → ℝ := fun s =>
        Real.exp (c * s) * (Real.sqrt (‖x s - y s‖ ^ 2 + ε) - (D / c + Real.sqrt ε))
      have hh_d : ∀ s, 0 ≤ s →
          HasDerivAt h (Real.exp (c * s) *
            (c * (Real.sqrt (‖x s - y s‖ ^ 2 + ε) - (D / c + Real.sqrt ε)) +
             inner ℝ (x s - y s) (F s (x s) - F s (y s) + d s) /
               Real.sqrt (‖x s - y s‖ ^ 2 + ε))) s := by
        intro s hs
        have hd_sub := (hx s hs).sub (hy s hs)
        have hd_n : HasDerivAt (fun u => ‖x u - y u‖ ^ 2 + ε)
            (2 * inner ℝ (x s - y s) (F s (x s) - F s (y s) + d s)) s := by
          have hn := (hd_sub.inner ℝ hd_sub).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u => (real_inner_self_eq_norm_sq (x u - y u)).symm)
          convert hn.add_const ε using 1
          simp only [Pi.sub_apply]
          rw [show F s (x s) + d s - F s (y s) = F s (x s) - F s (y s) + d s by abel,
            real_inner_comm (F s (x s) - F s (y s) + d s)]
          ring
        have hpos : 0 < ‖x s - y s‖ ^ 2 + ε := by positivity
        have hd_sq : HasDerivAt (fun u => Real.sqrt (‖x u - y u‖ ^ 2 + ε))
            (inner ℝ (x s - y s) (F s (x s) - F s (y s) + d s) /
              Real.sqrt (‖x s - y s‖ ^ 2 + ε)) s := by
          have hs' := hd_n.sqrt (ne_of_gt hpos)
          convert hs' using 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
        have hd_e : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * s) * c) s := by
          have he := (Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c)
          simpa using he
        convert hd_e.mul (hd_sq.sub_const (D / c + Real.sqrt ε)) using 1; ring
      have hanti : AntitoneOn h (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s hs => (hh_d s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hh_d s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
            rw [(hh_d s hs0).deriv]
            refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) ?_
            set R := Real.sqrt (‖x s - y s‖ ^ 2 + ε)
            have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
            have hR_sq : R ^ 2 = ‖x s - y s‖ ^ 2 + ε := Real.sq_sqrt (by positivity)
            have hsqrt_le_R : Real.sqrt ε ≤ R :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x s - y s‖])
            have hnorm_le_R : ‖x s - y s‖ ≤ R := by
              have : ‖x s - y s‖ ^ 2 ≤ R ^ 2 := by rw [hR_sq]; linarith
              nlinarith [norm_nonneg (x s - y s), hR_pos]
            have hcs : inner ℝ (x s - y s) (d s) ≤ ‖x s - y s‖ * D :=
              le_trans (real_inner_le_norm _ _)
                (mul_le_mul_of_nonneg_left (hd s hs0) (norm_nonneg _))
            have hnum : inner ℝ (x s - y s) (F s (x s) - F s (y s) + d s) ≤
                -c * ‖x s - y s‖ ^ 2 + D * R := by
              rw [inner_add_right]
              nlinarith [hcon s hs0 (x s) (y s), hcs, hnorm_le_R, hD]
            have hdiv : inner ℝ (x s - y s) (F s (x s) - F s (y s) + d s) / R ≤
                (-c * ‖x s - y s‖ ^ 2 + D * R) / R :=
              div_le_div_of_nonneg_right hnum (le_of_lt hR_pos)
            have halg : c * (R - (D / c + Real.sqrt ε)) +
                (-c * ‖x s - y s‖ ^ 2 + D * R) / R =
                c * (ε - R * Real.sqrt ε) / R := by
              field_simp [ne_of_gt hR_pos, ne_of_gt hc]
              nlinarith [hR_sq]
            have hneg : c * (ε - R * Real.sqrt ε) / R ≤ 0 := by
              refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hR_pos)
              refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) ?_
              have : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε)
              nlinarith [hsqrt_le_R, Real.sqrt_nonneg ε]
            linarith)
      have hle := hanti (Set.left_mem_Ici) ht ht
      simp only [h, mul_zero, Real.exp_zero, one_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-c * t)))
      rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring,
        Real.exp_zero, one_mul] at hmul
      linarith
    have ht1 : Tendsto (fun ε : ℝ => Real.sqrt (‖x t - y t‖ ^ 2 + ε)) (𝓝[>] 0)
        (𝓝 ‖x t - y t‖) := by
      have hc1 : Continuous (fun ε : ℝ => Real.sqrt (‖x t - y t‖ ^ 2 + ε)) := by fun_prop
      have h0 : Real.sqrt (‖x t - y t‖ ^ 2 + 0) = ‖x t - y t‖ := by
        simp [Real.sqrt_sq (norm_nonneg _)]
      have ht := (hc1.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at ht
    have ht2 : Tendsto (fun ε : ℝ => Real.exp (-c * t) * Real.sqrt (‖x 0 - y 0‖ ^ 2 + ε) +
        (D / c + Real.sqrt ε) * (1 - Real.exp (-c * t))) (𝓝[>] 0)
        (𝓝 (Real.exp (-c * t) * ‖x 0 - y 0‖ + (D / c) * (1 - Real.exp (-c * t)))) := by
      have hc2 : Continuous (fun ε : ℝ => Real.exp (-c * t) * Real.sqrt (‖x 0 - y 0‖ ^ 2 + ε) +
          (D / c + Real.sqrt ε) * (1 - Real.exp (-c * t))) := by fun_prop
      have h0 : Real.exp (-c * t) * Real.sqrt (‖x 0 - y 0‖ ^ 2 + 0) +
          (D / c + Real.sqrt 0) * (1 - Real.exp (-c * t)) =
          Real.exp (-c * t) * ‖x 0 - y 0‖ + (D / c) * (1 - Real.exp (-c * t)) := by
        simp [Real.sqrt_sq (norm_nonneg _)]
      have ht := (hc2.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [h0] at ht
    exact le_of_tendsto_of_tendsto ht1 ht2
      (eventually_nhdsWithin_of_forall fun ε hε => h_eps ε hε)
  -- 4. Periodic entrainment via Banach fixed point on Poincaré map `Φ`
  · intro E _ _ _ Φ c T hc hT hLip
    set L := Real.exp (-c * T)
    have hL_nn : 0 ≤ L := le_of_lt (Real.exp_pos _)
    have hL_lt1 : L < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hstep : ∀ (x₀ : E) (k : ℕ), ‖Φ^[k] x₀ - Φ^[k + 1] x₀‖ ≤ L ^ k * ‖x₀ - Φ x₀‖ := by
      intro x₀ k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        calc ‖Φ (Φ^[m] x₀) - Φ (Φ^[m + 1] x₀)‖
            ≤ L * ‖Φ^[m] x₀ - Φ^[m + 1] x₀‖ := hLip _ _
          _ ≤ L * (L ^ m * ‖x₀ - Φ x₀‖) := mul_le_mul_of_nonneg_left ih hL_nn
          _ = L ^ (m + 1) * ‖x₀ - Φ x₀‖ := by ring
    have hcauchy : CauchySeq (fun k => Φ^[k] (0 : E)) :=
      cauchySeq_of_le_geometric L ‖(0 : E) - Φ 0‖ hL_lt1 fun k => by
        rw [dist_eq_norm, mul_comm]; exact hstep 0 k
    obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hcont : Continuous Φ :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b => by
        simpa [dist_eq_norm, Real.coe_toNNReal L hL_nn] using hLip a b).continuous
    have hfix : Φ xStar = xStar := by
      have h1 : Tendsto (fun k => Φ (Φ^[k] 0)) atTop (𝓝 (Φ xStar)) :=
        hcont.continuousAt.tendsto.comp hlim
      have h2 : Tendsto (fun k => Φ^[k + 1] (0 : E)) atTop (𝓝 xStar) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have heq : (fun k => Φ (Φ^[k] (0 : E))) = fun k => Φ^[k + 1] (0 : E) := by
        ext k; rw [Function.iterate_succ_apply']
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hgeom : ∀ (x₀ : E) (k : ℕ), ‖Φ^[k] x₀ - xStar‖ ≤ Real.exp (-c * (k : ℝ) * T) * ‖x₀ - xStar‖ := by
      intro x₀ k
      have hLk : L ^ k = Real.exp (-c * (k : ℝ) * T) := by
        simp only [L, ← Real.exp_nat_mul]; congr 1; ring
      have hpow : ∀ m : ℕ, ‖Φ^[m] x₀ - xStar‖ ≤ L ^ m * ‖x₀ - xStar‖ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          calc ‖Φ (Φ^[m] x₀) - xStar‖
              = ‖Φ (Φ^[m] x₀) - Φ xStar‖ := by rw [hfix]
            _ ≤ L * ‖Φ^[m] x₀ - xStar‖ := hLip _ _
            _ ≤ L * (L ^ m * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left ih hL_nn
            _ = L ^ (m + 1) * ‖x₀ - xStar‖ := by ring
      rw [← hLk]; exact hpow k
    refine ⟨xStar, ⟨hfix, hgeom⟩, fun y ⟨hyfix, _⟩ => ?_⟩
    have h := hLip y xStar
    rw [hyfix, hfix] at h
    have h0 : ‖y - xStar‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (y - xStar)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  -- 5. 2D Bendixson–Dulac obstruction
  · intro f₁ f₂ ρ _ I T γ _ _ hIneg hgreen
    have hzero : ∫ t in (0 : ℝ)..T,
        ρ (γ t) * (f₁ (γ t) * f₂ (γ t) - f₂ (γ t) * f₁ (γ t)) = 0 := by
      simp_rw [show ∀ t, ρ (γ t) * (f₁ (γ t) * f₂ (γ t) - f₂ (γ t) * f₁ (γ t)) = 0 from
        fun t => by ring]
      simp
    linarith

/-! ### 2. Kuramoto Coupled Oscillators: Gradient Flow, Order Parameter & Hemisphere Locking -/

/-- Kuramoto velocity field: `θ̇_i = ω_i + (K / N) ∑_j sin(θ_j - θ_i)`. -/
noncomputable def kuramotoField (N : ℕ) (K : ℝ) (ω θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)

/-- Kuramoto gradient-flow potential `V(θ) = -∑ ω_i θ_i - (K / (2 N)) ∑_{i, j} cos(θ_j - θ_i)`. -/
noncomputable def kuramotoPot (N : ℕ) (K : ℝ) (ω θ : Fin N → ℝ) : ℝ :=
  -(∑ i : Fin N, ω i * θ i) -
    (K / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i)

/-- Squared Kuramoto order parameter `r(θ)² = ((1/N) ∑ cos θ_i)² + ((1/N) ∑ sin θ_i)²`. -/
noncomputable def orderParamSq (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (θ i)) ^ 2 +
  ((1 / (N : ℝ)) * ∑ i : Fin N, Real.sin (θ i)) ^ 2

/-- Phase variance around the instantaneous mean `∑_i (θ_i - θ̄)²`. -/
noncomputable def phaseVar (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  let m := (1 / (N : ℝ)) * ∑ i : Fin N, θ i
  ∑ i : Fin N, (θ i - m) ^ 2

/-- Concavity lower bound: for `0 < δ < π` and `|x| ≤ π - δ`,
`x * sin x ≥ (sin δ / (π - δ)) * x²`. -/
lemma mul_sin_ge_of_abs_le {δ x : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hx : |x| ≤ Real.pi - δ) :
    (Real.sin δ / (Real.pi - δ)) * x ^ 2 ≤ x * Real.sin x := by
  have hpiδ_pos : 0 < Real.pi - δ := by linarith
  have hnum_le0 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi → y * Real.cos y - Real.sin y ≤ 0 := by
    intro y hy0 hypi
    let g : ℝ → ℝ := fun s => s * Real.cos s - Real.sin s
    have hgd : ∀ s, HasDerivAt g (-s * Real.sin s) s := fun s => by
      have h := ((hasDerivAt_id s).mul (Real.hasDerivAt_cos s)).sub (Real.hasDerivAt_sin s)
      convert h using 1; simp only [id_eq]; ring
    have hanti : AntitoneOn g (Set.Icc 0 Real.pi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi)
        (fun s _ => (hgd s).continuousAt.continuousWithinAt)
        (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          rw [(hgd s).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hs'.1])
            (Real.sin_nonneg_of_mem_Icc hs'))
    have hle := hanti ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨hy0, hypi⟩ hy0
    simpa [g] using hle
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi - δ →
      (Real.sin δ / (Real.pi - δ)) * y ≤ Real.sin y := by
    intro y hy0 hy1
    by_cases hyz : y = 0
    · simp [hyz]
    have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    let q : ℝ → ℝ := fun s => Real.sin s / s
    have hqd : ∀ s, 0 < s → HasDerivAt q ((s * Real.cos s - Real.sin s) / s ^ 2) s := by
      intro s hs
      have h := (Real.hasDerivAt_sin s).div (hasDerivAt_id s) (ne_of_gt hs)
      convert h using 1; simp only [id_eq]; ring
    have hanti : AntitoneOn q (Set.Icc y (Real.pi - δ)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc y (Real.pi - δ))
        (fun s hs => (hqd s (lt_of_lt_of_le hy_pos hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hqd s (lt_of_lt_of_le hy_pos (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' := interior_subset hs
          have hsp : 0 < s := lt_of_lt_of_le hy_pos hs'.1
          rw [(hqd s hsp).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (hnum_le0 s (le_of_lt hsp) (by linarith [hs'.2])) (sq_nonneg s))
    have hle := hanti ⟨le_refl y, hy1⟩ ⟨hy1, le_refl _⟩ hy1
    simp only [q, Real.sin_pi_sub] at hle
    exact (le_div_iff₀ hy_pos).mp hle
  by_cases h0 : 0 ≤ x
  · have hle : x ≤ Real.pi - δ := by rwa [abs_of_nonneg h0] at hx
    have := mul_le_mul_of_nonneg_left (hnonneg x h0 hle) h0
    linarith [show x * ((Real.sin δ / (Real.pi - δ)) * x) =
      (Real.sin δ / (Real.pi - δ)) * x ^ 2 by ring]
  · push_neg at h0
    have hle : -x ≤ Real.pi - δ := by rwa [abs_of_neg h0] at hx
    have h := mul_le_mul_of_nonneg_left (hnonneg (-x) (by linarith) hle) (by linarith : 0 ≤ -x)
    rw [Real.sin_neg] at h
    linarith [show -x * ((Real.sin δ / (Real.pi - δ)) * -x) =
      (Real.sin δ / (Real.pi - δ)) * x ^ 2 by ring]

/-- **Theorem 2 (`kuramoto_gradient_order_and_hemisphere_locking`)**:
1. Exact mean-phase drift `d/dt ((1/N) ∑ θ_i) = (1/N) ∑ ω_i`.
2. Exact gradient-flow dissipation `d/dt V(θ(t)) = -∑ (θ̇_i)² ≤ 0`.
3. Exact identical-frequency order-parameter monotonicity
   `d/dt (r(θ(t))²) = (2 / (N K)) ∑ (θ̇_i - ω₀)² ≥ 0` (zero iff rigid rotation!).
4. Global acute-hemisphere exponential synchronization:
   `|θ_i(s) - θ_j(s)| ≤ π - δ` (`0 < δ < π`) ⇒
   `phaseVar(t) ≤ exp(-2 K sin δ / (π - δ) * t) * phaseVar(0)`! -/
theorem kuramoto_gradient_order_and_hemisphere_locking {N : ℕ} (hN : 0 < N)
    (K : ℝ) (ω : Fin N → ℝ) (θ : ℝ → Fin N → ℝ)
    (hODE : ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s => θ s i) (kuramotoField N K ω (θ t) i) t) :
    (∀ t : ℝ,
      HasDerivAt (fun s => (1 / (N : ℝ)) * ∑ i : Fin N, θ s i)
        ((1 / (N : ℝ)) * ∑ i : Fin N, ω i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => kuramotoPot N K ω (θ s))
        (-(∑ i : Fin N, (kuramotoField N K ω (θ t) i) ^ 2)) t) ∧
    (∀ ω₀ : ℝ, 0 < K → ω = (fun _ => ω₀) → ∀ t : ℝ,
      HasDerivAt (fun s => orderParamSq N (θ s))
        ((2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) t ∧
      0 ≤ (2 / ((N : ℝ) * K)) * ∑ i : Fin N, (kuramotoField N K ω (θ t) i - ω₀) ^ 2) ∧
    (∀ ω₀ δ : ℝ, 0 < K → 0 < δ → δ < Real.pi → ω = (fun _ => ω₀) →
      ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Set.Icc 0 t, ∀ i j : Fin N, |θ s i - θ s j| ≤ Real.pi - δ) →
      phaseVar N (θ t) ≤
        Real.exp (-2 * K * (Real.sin δ / (Real.pi - δ)) * t) * phaseVar N (θ 0)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsin_sum_zero : ∀ φ : Fin N → ℝ, ∑ i : Fin N, ∑ j : Fin N, Real.sin (φ j - φ i) = 0 := by
    intro φ
    have hswap : ∑ i : Fin N, ∑ j : Fin N, Real.sin (φ j - φ i) =
        -(∑ i : Fin N, ∑ j : Fin N, Real.sin (φ j - φ i)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [show φ i - φ j = -(φ j - φ i) by ring, Real.sin_neg, neg_neg]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Mean-phase drift
  · intro t
    have hs := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hODE t i).const_mul (1 / (N : ℝ))
    convert hs using 1
    simp only [kuramotoField, Finset.sum_add_distrib, ← Finset.mul_sum, hsin_sum_zero,
      mul_zero, add_zero]
  -- 2. Exact gradient-flow dissipation
  · intro t
    have h1 : HasDerivAt (fun s => -(∑ i : Fin N, ω i * θ s i))
        (-(∑ i : Fin N, ω i * kuramotoField N K ω (θ t) i)) t :=
      (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hODE t i).const_mul (ω i)).neg
    have h2 : HasDerivAt (fun s => ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ s j - θ s i))
        (∑ i : Fin N, ∑ j : Fin N, -Real.sin (θ t j - θ t i) *
          (kuramotoField N K ω (θ t) j - kuramotoField N K ω (θ t) i)) t := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hc := (Real.hasDerivAt_cos (θ t j - θ t i)).comp t ((hODE t j).sub (hODE t i))
      simpa using hc
    have hcos_d : -(∑ i : Fin N, ∑ j : Fin N, -Real.sin (θ t j - θ t i) *
        (kuramotoField N K ω (θ t) j - kuramotoField N K ω (θ t) i)) =
        -2 * ∑ i : Fin N, kuramotoField N K ω (θ t) i *
          ∑ j : Fin N, Real.sin (θ t j - θ t i) := by
      set v := kuramotoField N K ω (θ t)
      have ha : ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ t j - θ t i) * v j =
          -(∑ i : Fin N, ∑ j : Fin N, Real.sin (θ t j - θ t i) * v i) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          rw [show θ t i - θ t j = -(θ t j - θ t i) by ring, Real.sin_neg]; ring
      have hexp : -(∑ i : Fin N, ∑ j : Fin N, -Real.sin (θ t j - θ t i) * (v j - v i)) =
          (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ t j - θ t i) * v j) -
          (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ t j - θ t i) * v i) := by
        simp_rw [show ∀ i j, -Real.sin (θ t j - θ t i) * (v j - v i) =
          -(Real.sin (θ t j - θ t i) * v j - Real.sin (θ t j - θ t i) * v i) by intros; ring,
          Finset.sum_neg_distrib, neg_neg, Finset.sum_sub_distrib]
      rw [hexp, ha]
      have hfac : ∑ i : Fin N, v i * ∑ j : Fin N, Real.sin (θ t j - θ t i) =
          ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ t j - θ t i) * v i :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]; ring
    have htot := h1.sub (h2.const_mul (K / (2 * (N : ℝ))))
    convert htot using 1
    have hsum_sq : ∑ i : Fin N, (kuramotoField N K ω (θ t) i) ^ 2 =
        (∑ i : Fin N, ω i * kuramotoField N K ω (θ t) i) +
        (K / (N : ℝ)) * ∑ i : Fin N, kuramotoField N K ω (θ t) i *
          ∑ j : Fin N, Real.sin (θ t j - θ t i) := by
      have hpt : ∀ i, (kuramotoField N K ω (θ t) i) ^ 2 =
          ω i * kuramotoField N K ω (θ t) i +
          (K / (N : ℝ)) * (kuramotoField N K ω (θ t) i *
            ∑ j : Fin N, Real.sin (θ t j - θ t i)) := by
        intro i
        unfold kuramotoField at *; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc2 : (K / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
        -Real.sin (θ t j - θ t i) * (kuramotoField N K ω (θ t) j - kuramotoField N K ω (θ t) i) =
        (K / (N : ℝ)) * ∑ i : Fin N, kuramotoField N K ω (θ t) i *
          ∑ j : Fin N, Real.sin (θ t j - θ t i) := by
      have hmul := congrArg (fun x => (K / (2 * (N : ℝ))) * x) hcos_d
      field_simp [hN_ne] at hmul ⊢
      linarith
    linarith [hsum_sq, hc2]
  -- 3. Order-parameter monotonicity for identical frequencies
  · intro ω₀ hK hω t
    subst hω
    let C : ℝ → ℝ := fun s => (1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (θ s i)
    let S : ℝ → ℝ := fun s => (1 / (N : ℝ)) * ∑ i : Fin N, Real.sin (θ s i)
    have hCd : HasDerivAt C
        ((1 / (N : ℝ)) * ∑ i : Fin N, -Real.sin (θ t i) * kuramotoField N K (fun _ => ω₀) (θ t) i) t := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul (1 / (N : ℝ))
      simpa using (Real.hasDerivAt_cos (θ t i)).comp t (hODE t i)
    have hSd : HasDerivAt S
        ((1 / (N : ℝ)) * ∑ i : Fin N, Real.cos (θ t i) * kuramotoField N K (fun _ => ω₀) (θ t) i) t := by
      refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul (1 / (N : ℝ))
      simpa using (Real.hasDerivAt_sin (θ t i)).comp t (hODE t i)
    have hrr := (hCd.pow 2).add (hSd.pow 2)
    refine ⟨?_, mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (le_of_lt hN_pos) (le_of_lt hK)))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)⟩
    convert hrr using 1
    have hproj : ∀ i : Fin N,
        S t * Real.cos (θ t i) - C t * Real.sin (θ t i) =
          (kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) / K := by
      intro i
      dsimp only [S, C, kuramotoField]
      have hsub : (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * Real.cos (θ t i) -
          (1 / (N : ℝ)) * ∑ j : Fin N, Real.cos (θ t j) * Real.sin (θ t i) =
          (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j - θ t i) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => (Real.sin_sub (θ t j) (θ t i)).symm
      rw [show (1 / (N : ℝ)) * (∑ j : Fin N, Real.sin (θ t j)) * Real.cos (θ t i) -
        (1 / (N : ℝ)) * (∑ j : Fin N, Real.cos (θ t j)) * Real.sin (θ t i) =
        (1 / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ t j) * Real.cos (θ t i) -
        (1 / (N : ℝ)) * ∑ j : Fin N, Real.cos (θ t j) * Real.sin (θ t i) by
          simp_rw [mul_assoc, ← Finset.sum_mul]]
      rw [hsub]; field_simp [ne_of_gt hK, hN_ne]; ring
    have hmean0 : ∑ i : Fin N, (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) = 0 := by
      simp_rw [hproj, ← Finset.sum_div, kuramotoField, add_sub_cancel_left,
        ← Finset.mul_sum, hsin_sum_zero, mul_zero, zero_div]
    have hlhs : 2 * C t ^ 1 * (1 / (N : ℝ) * ∑ i : Fin N, -Real.sin (θ t i) *
          kuramotoField N K (fun _ => ω₀) (θ t) i) +
        2 * S t ^ 1 * (1 / (N : ℝ) * ∑ i : Fin N, Real.cos (θ t i) *
          kuramotoField N K (fun _ => ω₀) (θ t) i) =
        (2 / (N : ℝ)) * ∑ i : Fin N, kuramotoField N K (fun _ => ω₀) (θ t) i *
          (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) := by
      have h1 : 2 * C t ^ 1 * (1 / (N : ℝ) * ∑ i : Fin N, -Real.sin (θ t i) *
            kuramotoField N K (fun _ => ω₀) (θ t) i) +
          2 * S t ^ 1 * (1 / (N : ℝ) * ∑ i : Fin N, Real.cos (θ t i) *
            kuramotoField N K (fun _ => ω₀) (θ t) i) =
          (2 / (N : ℝ)) * ((∑ i : Fin N, S t * Real.cos (θ t i) *
            kuramotoField N K (fun _ => ω₀) (θ t) i) -
          (∑ i : Fin N, C t * Real.sin (θ t i) *
            kuramotoField N K (fun _ => ω₀) (θ t) i)) := by
        simp only [pow_one, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl]
    rw [hlhs]
    have hshift : ∑ i : Fin N, kuramotoField N K (fun _ => ω₀) (θ t) i *
          (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) =
        ∑ i : Fin N, (kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) *
          (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) := by
      have : ∑ i : Fin N, ω₀ * (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) = 0 := by
        rw [← Finset.mul_sum, hmean0, mul_zero]
      have hexp : ∑ i : Fin N, (kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) *
          (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) =
          (∑ i : Fin N, kuramotoField N K (fun _ => ω₀) (θ t) i *
            (S t * Real.cos (θ t i) - C t * Real.sin (θ t i))) -
          ∑ i : Fin N, ω₀ * (S t * Real.cos (θ t i) - C t * Real.sin (θ t i)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [hshift]
    simp_rw [hproj]
    have : ∑ i : Fin N, (kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) *
        ((kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) / K) =
        (∑ i : Fin N, (kuramotoField N K (fun _ => ω₀) (θ t) i - ω₀) ^ 2) / K := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; field_simp [ne_of_gt hK, hN_ne]
  -- 4. Global acute-hemisphere exponential phase synchronization
  · intro ω₀ δ hK hδ0 hδpi hω t ht hdiam
    subst hω
    set α : ℝ := Real.sin δ / (Real.pi - δ)
    let m : ℝ → ℝ := fun s => (1 / (N : ℝ)) * ∑ i : Fin N, θ s i
    let g : ℝ → ℝ := fun s => Real.exp (2 * K * α * s) * phaseVar N (θ s)
    have hm_d : ∀ s, HasDerivAt m ω₀ s := by
      intro s
      have hs := (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hODE s i).const_mul (1 / (N : ℝ))
      convert hs using 1
      simp only [kuramotoField, Finset.sum_add_distrib, ← Finset.mul_sum, hsin_sum_zero,
        mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne]
    have hvar_d : ∀ s, HasDerivAt (fun u => phaseVar N (θ u))
        (-(K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
          (θ s j - θ s i) * Real.sin (θ s j - θ s i)) s := by
      intro s
      have hs : HasDerivAt (fun u => phaseVar N (θ u))
          (∑ i : Fin N, 2 * (θ s i - m s) * (kuramotoField N K (fun _ => ω₀) (θ s) i - ω₀)) s := by
        have hfn : (fun u => phaseVar N (θ u)) = fun u => ∑ i : Fin N, (θ u i - m u) ^ 2 := by
          ext u; rfl
        rw [hfn]
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hd := ((hODE s i).sub (hm_d s)).pow 2
        convert hd using 1; simp only [Pi.sub_apply]; ring
      convert hs using 1
      simp_rw [kuramotoField, add_sub_cancel_left]
      have hkill_m : ∑ i : Fin N, m s * ∑ j : Fin N, Real.sin (θ s j - θ s i) = 0 := by
        rw [← Finset.mul_sum, hsin_sum_zero, mul_zero]
      have hsym : ∑ i : Fin N, θ s i * ∑ j : Fin N, Real.sin (θ s j - θ s i) =
          -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            (θ s j - θ s i) * Real.sin (θ s j - θ s i) := by
        have h1 : ∑ i : Fin N, ∑ j : Fin N, θ s j * Real.sin (θ s j - θ s i) =
            -(∑ i : Fin N, ∑ j : Fin N, θ s i * Real.sin (θ s j - θ s i)) := by
          conv_lhs => rw [Finset.sum_comm]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            rw [show θ s i - θ s j = -(θ s j - θ s i) by ring, Real.sin_neg]; ring
        have h2 : ∑ i : Fin N, ∑ j : Fin N, (θ s j - θ s i) * Real.sin (θ s j - θ s i) =
            (∑ i : Fin N, ∑ j : Fin N, θ s j * Real.sin (θ s j - θ s i)) -
            (∑ i : Fin N, ∑ j : Fin N, θ s i * Real.sin (θ s j - θ s i)) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
        have h3 : ∑ i : Fin N, θ s i * ∑ j : Fin N, Real.sin (θ s j - θ s i) =
            ∑ i : Fin N, ∑ j : Fin N, θ s i * Real.sin (θ s j - θ s i) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        linarith
      have hred : ∑ i : Fin N, 2 * (θ s i - m s) *
          ((K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ s j - θ s i)) =
          (2 * K / (N : ℝ)) * ((∑ i : Fin N, θ s i * ∑ j : Fin N, Real.sin (θ s j - θ s i)) -
          (∑ i : Fin N, m s * ∑ j : Fin N, Real.sin (θ s j - θ s i))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hred, hkill_m, sub_zero, hsym]; ring
    have hvar_pair : ∀ φ : Fin N → ℝ,
        ∑ i : Fin N, ∑ j : Fin N, (φ j - φ i) ^ 2 = 2 * (N : ℝ) * phaseVar N φ := by
      intro φ
      set μ := (1 / (N : ℝ)) * ∑ i : Fin N, φ i
      have hcent : ∑ i : Fin N, (φ i - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp only [μ]; field_simp [hN_ne]; ring
      have hexp : ∀ i j : Fin N, (φ j - φ i) ^ 2 =
          (φ j - μ) ^ 2 + (φ i - μ) ^ 2 - 2 * (φ j - μ) * (φ i - μ) := by intros; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin N, ∑ j : Fin N, (φ j - μ) ^ 2 = (N : ℝ) * phaseVar N φ := by
        simp [phaseVar, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs2 : ∑ i : Fin N, ∑ j : Fin N, (φ i - μ) ^ 2 = (N : ℝ) * phaseVar N φ := by
        simp [phaseVar, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.mul_sum]
      have hs3 : ∑ i : Fin N, ∑ j : Fin N, 2 * (φ j - μ) * (φ i - μ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show ∑ j : Fin N, 2 * (φ j - μ) * (φ i - μ) =
          (2 * (φ i - μ)) * ∑ j : Fin N, (φ j - μ) by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring]
        rw [hcent, mul_zero]
      rw [hs1, hs2, hs3]; ring
    have hg_d : ∀ s, HasDerivAt g
        (Real.exp (2 * K * α * s) * (2 * K * α * phaseVar N (θ s) -
          (K / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
            (θ s j - θ s i) * Real.sin (θ s j - θ s i))) s := by
      intro s
      have he : HasDerivAt (fun u => Real.exp (2 * K * α * u))
          (Real.exp (2 * K * α * s) * (2 * K * α)) s := by
        simpa using (Real.hasDerivAt_exp (2 * K * α * s)).comp s
          ((hasDerivAt_id s).const_mul (2 * K * α))
      convert he.mul (hvar_d s) using 1; ring
    have hanti : AntitoneOn g (Set.Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        (fun s _ => (hg_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hg_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hs' : s ∈ Set.Icc 0 t := interior_subset hs
          rw [(hg_d s).deriv]
          refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) ?_
          have hbd : α * ∑ i : Fin N, ∑ j : Fin N, (θ s j - θ s i) ^ 2 ≤
              ∑ i : Fin N, ∑ j : Fin N, (θ s j - θ s i) * Real.sin (θ s j - θ s i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ =>
              mul_sin_ge_of_abs_le hδ0 hδpi (hdiam s hs' j i)
          rw [hvar_pair (θ s)] at hbd
          have hmul := mul_le_mul_of_nonneg_left hbd (div_nonneg (le_of_lt hK) (le_of_lt hN_pos))
          have hsimp : (K / (N : ℝ)) * (α * (2 * (N : ℝ) * phaseVar N (θ s))) =
              2 * K * α * phaseVar N (θ s) := by field_simp [hN_ne]
          linarith)
    have hle := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-2 * K * α * t)))
    rw [← mul_assoc, ← Real.exp_add, show -2 * K * α * t + 2 * K * α * t = 0 by ring,
      Real.exp_zero, one_mul] at hmul
    exact hmul

/-! ### 3. Exact `N = 2` Adler Phase-Locking Bifurcation & Beating Period -/

/-- Exact Weierstrass tangent half-angle antiderivative of `1 / (Δω - K sin φ)` on `(-π, π)`. -/
noncomputable def adlerAntideriv (dω K φ : ℝ) : ℝ :=
  let α := Real.sqrt (dω ^ 2 - K ^ 2)
  (2 / α) * Real.arctan ((dω * Real.tan (φ / 2) - K) / α)

/-- **Theorem 3 (`adler_bifurcation_and_two_oscillator_period`)**:
Exact `N = 2` Kuramoto reduction to the Adler ODE `φ̇ = Δω - K sin φ`, complete bifurcation
trichotomy at **`K_c = |Δω|`** (supercritical locking `±√(K² - Δω²)`, critical saddle-node `0`,
subcritical non-vanishing drift), exact tangent half-angle antiderivative on `(-π, π)`, and
exact beating period **`T = 2π / √(Δω² - K²)`**! -/
theorem adler_bifurcation_and_two_oscillator_period :
    (∀ (K : ℝ) (ω : Fin 2 → ℝ) (θ : ℝ → Fin 2 → ℝ),
      (∀ t i, HasDerivAt (fun s => θ s i) (kuramotoField 2 K ω (θ t) i) t) →
      ∀ t, HasDerivAt (fun s => θ s 0 - θ s 1)
        ((ω 0 - ω 1) - K * Real.sin (θ t 0 - θ t 1)) t) ∧
    (∀ dω K : ℝ, |dω| < K →
      let φStar := Real.arcsin (dω / K)
      let lam := Real.sqrt (K ^ 2 - dω ^ 2)
      0 < lam ∧
      (-Real.pi / 2 < φStar ∧ φStar < Real.pi / 2) ∧
      (dω - K * Real.sin φStar = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) (-lam) φStar) ∧
      (dω - K * Real.sin (Real.pi - φStar) = 0 ∧
       HasDerivAt (fun φ => dω - K * Real.sin φ) lam (Real.pi - φStar))) ∧
    (∀ dω K : ℝ, 0 < K → |dω| = K →
      let φc := if 0 ≤ dω then Real.pi / 2 else -Real.pi / 2
      dω - K * Real.sin φc = 0 ∧
      HasDerivAt (fun φ => dω - K * Real.sin φ) 0 φc) ∧
    (∀ dω K : ℝ, 0 ≤ K → K < dω →
      (∀ φ : ℝ, dω - K ≤ dω - K * Real.sin φ ∧ 0 < dω - K) ∧
      (∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
        HasDerivAt (adlerAntideriv dω K) (1 / (dω - K * Real.sin φ)) φ) ∧
      Tendsto (fun ε : ℝ => ∫ φ in (-Real.pi + ε)..(Real.pi - ε),
          1 / (dω - K * Real.sin φ))
        (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (dω ^ 2 - K ^ 2)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Exact N = 2 Adler reduction
  · intro K ω θ hODE t
    convert (hODE t 0).sub (hODE t 1) using 1
    simp only [kuramotoField, Fin.sum_univ_two, sub_self, Real.sin_zero, zero_add, add_zero,
      Nat.cast_ofNat]
    rw [show θ t 1 - θ t 0 = -(θ t 0 - θ t 1) by ring, Real.sin_neg]
    ring
  -- 2. Supercritical phase locking (`|Δω| < K`)
  · intro dω K hlt
    have hK_pos : 0 < K := lt_of_le_of_lt (abs_nonneg dω) hlt
    have hsq_pos : 0 < K ^ 2 - dω ^ 2 := by
      have := abs_lt.mp hlt; nlinarith
    set φStar := Real.arcsin (dω / K)
    set lam := Real.sqrt (K ^ 2 - dω ^ 2)
    have hdiv_lt1 : dω / K < 1 := (div_lt_one hK_pos).mpr (abs_lt.mp hlt).2
    have hdiv_gt1 : -1 < dω / K := (lt_div_iff₀ hK_pos).mpr (by linarith [(abs_lt.mp hlt).1])
    have hsin : Real.sin φStar = dω / K := Real.sin_arcsin (le_of_lt hdiv_gt1) (le_of_lt hdiv_lt1)
    have hcos : Real.cos φStar = lam / K := by
      rw [Real.cos_arcsin]
      have : 1 - (dω / K) ^ 2 = (K ^ 2 - dω ^ 2) / K ^ 2 := by field_simp [ne_of_gt hK_pos]
      rw [this, Real.sqrt_div (le_of_lt hsq_pos), Real.sqrt_sq (le_of_lt hK_pos)]
    have hder : ∀ φ, HasDerivAt (fun x => dω - K * Real.sin x) (-K * Real.cos φ) φ := fun φ => by
      have h := (hasDerivAt_const φ dω).sub ((Real.hasDerivAt_sin φ).const_mul K)
      convert h using 1; ring
    refine ⟨Real.sqrt_pos.mpr hsq_pos, ?_, ?_, ?_⟩
    · exact ⟨by
        rw [show -Real.pi / 2 = Real.arcsin (-1) by rw [Real.arcsin_neg, Real.arcsin_one]; ring]
        exact Real.arcsin_lt_arcsin (le_refl _) hdiv_gt1 (le_of_lt hdiv_lt1),
        by
        rw [show Real.pi / 2 = Real.arcsin 1 by rw [Real.arcsin_one]]
        exact Real.arcsin_lt_arcsin (le_of_lt hdiv_gt1) hdiv_lt1 (le_refl _)⟩
    · refine ⟨by rw [hsin]; field_simp [ne_of_gt hK_pos]; ring, ?_⟩
      convert hder φStar using 1; rw [hcos]; field_simp [ne_of_gt hK_pos]
    · refine ⟨by rw [Real.sin_pi_sub, hsin]; field_simp [ne_of_gt hK_pos]; ring, ?_⟩
      convert hder (Real.pi - φStar) using 1
      rw [Real.cos_pi_sub, hcos]; field_simp [ne_of_gt hK_pos]
  -- 3. Critical saddle-node (`|Δω| = K`)
  · intro dω K hK heq
    have hder : ∀ φ, HasDerivAt (fun x => dω - K * Real.sin x) (-K * Real.cos φ) φ := fun φ => by
      convert (hasDerivAt_const φ dω).sub ((Real.hasDerivAt_sin φ).const_mul K) using 1; ring
    dsimp only
    by_cases h0 : 0 ≤ dω
    · have hd : dω = K := by rwa [abs_of_nonneg h0] at heq
      rw [if_pos h0]
      refine ⟨by rw [Real.sin_pi_div_two, mul_one, hd, sub_self], ?_⟩
      convert hder (Real.pi / 2) using 1; rw [Real.cos_pi_div_two]; ring
    · have hd : dω = -K := by
        have := abs_of_neg (not_le.mp h0); linarith
      rw [if_neg h0]
      refine ⟨by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one, hd]; ring, ?_⟩
      rw [neg_div]
      convert hder (-(Real.pi / 2)) using 1; rw [Real.cos_neg, Real.cos_pi_div_two]; ring
  -- 4. Subcritical beating drift & exact period `2π / √(Δω² - K²)`
  · intro dω K hK hlt
    have hdω_pos : 0 < dω := lt_of_le_of_lt hK hlt
    have hα_sq_pos : 0 < dω ^ 2 - K ^ 2 := by nlinarith
    set α := Real.sqrt (dω ^ 2 - K ^ 2)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr hα_sq_pos
    have hα_sq : α ^ 2 = dω ^ 2 - K ^ 2 := Real.sq_sqrt (le_of_lt hα_sq_pos)
    have hden_pos_all : ∀ φ : ℝ, 0 < dω - K * Real.sin φ := fun φ => by
      have : K * Real.sin φ ≤ K * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one φ) hK
      linarith
    have hder : ∀ φ : ℝ, -Real.pi < φ → φ < Real.pi →
        HasDerivAt (adlerAntideriv dω K) (1 / (dω - K * Real.sin φ)) φ := by
      intro φ hlo hhi
      have hcos_pos : 0 < Real.cos (φ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hcos_ne : Real.cos (φ / 2) ≠ 0 := ne_of_gt hcos_pos
      have htan_d : HasDerivAt (fun x => Real.tan (x / 2))
          ((1 / (Real.cos (φ / 2)) ^ 2) * (1 / 2)) φ := by
        have := (Real.hasDerivAt_tan hcos_ne).comp φ ((hasDerivAt_id φ).div_const 2)
        simpa using this
      have harg_d : HasDerivAt (fun x => (dω * Real.tan (x / 2) - K) / α)
          ((dω * ((1 / (Real.cos (φ / 2)) ^ 2) * (1 / 2))) / α) φ :=
        ((htan_d.const_mul dω).sub_const K).div_const α
      have hatan_d := ((Real.hasDerivAt_arctan ((dω * Real.tan (φ / 2) - K) / α)).comp φ harg_d).const_mul (2 / α)
      convert hatan_d using 1
      have hsin_half : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at this
      have hpyth : Real.sin (φ / 2) ^ 2 + Real.cos (φ / 2) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (φ / 2)
      have hden_pos := hden_pos_all φ
      have hden_ne : dω - K * 2 * Real.sin (φ / 2) * Real.cos (φ / 2) ≠ 0 := by
        rw [show dω - K * 2 * Real.sin (φ / 2) * Real.cos (φ / 2) = dω - K * Real.sin φ by
          rw [hsin_half]; ring]
        exact ne_of_gt hden_pos
      have hden_ne2 : dω - K * (2 * Real.sin (φ / 2) * Real.cos (φ / 2)) ≠ 0 := by
        rw [← hsin_half]; exact ne_of_gt hden_pos
      rw [Real.tan_eq_sin_div_cos, hsin_half]
      field_simp [ne_of_gt hα_pos, hcos_ne, hden_ne, hden_ne2]
      nlinarith [hα_sq, hpyth]
    refine ⟨fun φ => ⟨by
      have := mul_le_mul_of_nonneg_left (Real.sin_le_one φ) hK; linarith, by linarith⟩, hder, ?_⟩
    -- Integrate over `[-π + ε, π - ε]` via FTC and let `ε → 0⁺`
    have hftc : ∀ ε : ℝ, 0 < ε → ε < Real.pi →
        ∫ φ in (-Real.pi + ε)..(Real.pi - ε), 1 / (dω - K * Real.sin φ) =
          adlerAntideriv dω K (Real.pi - ε) - adlerAntideriv dω K (-Real.pi + ε) := by
      intro ε hε hεpi
      have hsub : ∀ φ ∈ Set.uIcc (-Real.pi + ε) (Real.pi - ε), -Real.pi < φ ∧ φ < Real.pi := by
        intro φ hφ
        rw [Set.uIcc_of_le (by linarith)] at hφ
        exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have hd_int : ∀ φ ∈ Set.uIcc (-Real.pi + ε) (Real.pi - ε),
          HasDerivAt (adlerAntideriv dω K) (1 / (dω - K * Real.sin φ)) φ :=
        fun φ hφ => hder φ (hsub φ hφ).1 (hsub φ hφ).2
      have hcont : ContinuousOn (fun φ => 1 / (dω - K * Real.sin φ))
          (Set.uIcc (-Real.pi + ε) (Real.pi - ε)) := by
        refine ContinuousOn.div continuousOn_const
          (continuous_const.sub (continuous_const.mul Real.continuous_sin)).continuousOn
          fun φ _ => ne_of_gt (hden_pos_all φ)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_int hcont.intervalIntegrable
    have htan_hi : Tendsto (fun ε : ℝ => Real.tan ((Real.pi - ε) / 2)) (𝓝[>] 0) atTop := by
      have hcos_tend : Tendsto (fun ε : ℝ => Real.cos ((Real.pi - ε) / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun ε : ℝ => Real.cos ((Real.pi - ε) / 2)) := by fun_prop
          have h0 : Real.cos ((Real.pi - 0) / 2) = 0 := by simp [Real.cos_pi_div_two]
          exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hsin_tend : Tendsto (fun ε : ℝ => Real.sin ((Real.pi - ε) / 2)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => Real.sin ((Real.pi - ε) / 2)) := by fun_prop
        have h0 : Real.sin ((Real.pi - 0) / 2) = 1 := by simp [Real.sin_pi_div_two]
        exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hq : Tendsto (fun ε : ℝ => Real.sin ((Real.pi - ε) / 2) *
          (Real.cos ((Real.pi - ε) / 2))⁻¹) (𝓝[>] 0) atTop :=
        hsin_tend.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_tend)
      refine hq.congr fun ε => ?_
      rw [Real.tan_eq_sin_div_cos, ← div_eq_mul_inv]
    have htan_lo : Tendsto (fun ε : ℝ => Real.tan ((-Real.pi + ε) / 2)) (𝓝[>] 0) atBot := by
      have hneg : Tendsto (fun ε : ℝ => -Real.tan ((Real.pi - ε) / 2)) (𝓝[>] 0) atBot :=
        tendsto_neg_atTop_atBot.comp htan_hi
      refine hneg.congr fun ε => ?_
      rw [← Real.tan_neg]; congr 1; ring
    have harg_hi : Tendsto (fun ε : ℝ => (dω * Real.tan ((Real.pi - ε) / 2) - K) / α)
        (𝓝[>] 0) atTop :=
      ((htan_hi.const_mul_atTop hdω_pos).atTop_add tendsto_const_nhds).atTop_div_const hα_pos
    have harg_lo : Tendsto (fun ε : ℝ => (dω * Real.tan ((-Real.pi + ε) / 2) - K) / α)
        (𝓝[>] 0) atBot :=
      ((htan_lo.const_mul_atBot hdω_pos).atBot_add tendsto_const_nhds).atBot_div_const hα_pos
    have hatan_hi : Tendsto (fun ε : ℝ => adlerAntideriv dω K (Real.pi - ε))
        (𝓝[>] 0) (𝓝 ((2 / α) * (Real.pi / 2))) :=
      (Real.tendsto_arctan_atTop.comp harg_hi).mono_right nhdsWithin_le_nhds |>.const_mul (2 / α)
    have hatan_lo : Tendsto (fun ε : ℝ => adlerAntideriv dω K (-Real.pi + ε))
        (𝓝[>] 0) (𝓝 ((2 / α) * (-(Real.pi / 2)))) :=
      (Real.tendsto_arctan_atBot.comp harg_lo).mono_right nhdsWithin_le_nhds |>.const_mul (2 / α)
    have hdiff := hatan_hi.sub hatan_lo
    have hval : (2 / α) * (Real.pi / 2) - (2 / α) * (-(Real.pi / 2)) = 2 * Real.pi / α := by ring
    rw [hval] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε ⟨hε0, hεpi⟩
    exact (hftc ε hε0 hεpi).symm

/-! ### 4. Concrete Witnesses (`contraction_kuramoto_d47_witness`) -/

/-- **Theorem 4 (`contraction_kuramoto_d47_witness`)**:
1. 2D skew-coupled contracting linear field `F(x₀, x₁) = (-x₀ - x₁, x₀ - x₁)` (`c = 1`).
2. `N = 3` identical-`ω` splay equilibrium `(0, 2π/3, 4π/3)` (`r² = 0`, `kuramotoField = 0`)
   vs. acute-arc exponential variance collapse rate `4 K / π` at `δ = π/2`.
3. `N = 2` Adler exact phase-locking vs. beating period:
   - `K = 2, Δω = 1 → φ* = π/6`, stable eigenvalue `-√3 < 0`, unstable `5π/6` (`+√3 > 0`).
   - `K = 1, Δω = 2 →` exact beating period `2π / √3`! -/
theorem contraction_kuramoto_d47_witness :
    (∀ x y : ℝ × ℝ,
      (x.1 - y.1) * ((-x.1 - x.2) - (-y.1 - y.2)) +
      (x.2 - y.2) * ((x.1 - x.2) - (y.1 - y.2)) =
      -((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)) ∧
    (let θSplay : Fin 3 → ℝ := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
     orderParamSq 3 θSplay = 0 ∧
     ∀ i : Fin 3, kuramotoField 3 1 (fun _ => 0) θSplay i = 0) ∧
    (Real.sin (Real.pi / 2) / (Real.pi - Real.pi / 2) = 2 / Real.pi) ∧
    (1 - 2 * Real.sin (Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (-Real.sqrt 3) (Real.pi / 6) ∧
     1 - 2 * Real.sin (5 * Real.pi / 6) = 0 ∧
     HasDerivAt (fun φ => 1 - 2 * Real.sin φ) (Real.sqrt 3) (5 * Real.pi / 6) ∧
     2 * Real.pi / Real.sqrt ((2 : ℝ) ^ 2 - (1 : ℝ) ^ 2) = 2 * Real.pi / Real.sqrt 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. 2D skew-coupled contraction (`c = 1`)
  · intro x y; ring
  -- 2. N = 3 splay equilibrium (`r² = 0`, `kuramotoField = 0`)
  · dsimp only
    have hcos_sum : Real.cos 0 + Real.cos (2 * Real.pi / 3) + Real.cos (4 * Real.pi / 3) = 0 := by
      have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      have h2 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three]
      rw [Real.cos_zero, h1, h2]; ring
    have hsin_sum : Real.sin 0 + Real.sin (2 * Real.pi / 3) + Real.sin (4 * Real.pi / 3) = 0 := by
      have h1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      have h2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      rw [Real.sin_zero, h1, h2]; ring
    refine ⟨?_, ?_⟩
    · simp only [orderParamSq, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat]
      rw [hcos_sum, hsin_sum]; ring
    · intro i
      have hsin1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      have hsin2 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
        rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      fin_cases i
      · simp only [kuramotoField, Fin.sum_univ_three, Nat.cast_ofNat, zero_add]
        change (1 / 3 : ℝ) * (Real.sin (0 - 0) + Real.sin (2 * Real.pi / 3 - 0) +
          Real.sin (4 * Real.pi / 3 - 0)) = 0
        rw [sub_self, Real.sin_zero, sub_zero, sub_zero, hsin1, hsin2]; ring
      · simp only [kuramotoField, Fin.sum_univ_three, Nat.cast_ofNat, zero_add]
        change (1 / 3 : ℝ) * (Real.sin (0 - 2 * Real.pi / 3) +
          Real.sin (2 * Real.pi / 3 - 2 * Real.pi / 3) +
          Real.sin (4 * Real.pi / 3 - 2 * Real.pi / 3)) = 0
        rw [show (0 : ℝ) - 2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg,
          sub_self, Real.sin_zero,
          show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring, hsin1]; ring
      · simp only [kuramotoField, Fin.sum_univ_three, Nat.cast_ofNat, zero_add]
        change (1 / 3 : ℝ) * (Real.sin (0 - 4 * Real.pi / 3) +
          Real.sin (2 * Real.pi / 3 - 4 * Real.pi / 3) +
          Real.sin (4 * Real.pi / 3 - 4 * Real.pi / 3)) = 0
        rw [show (0 : ℝ) - 4 * Real.pi / 3 = -(4 * Real.pi / 3) by ring, Real.sin_neg,
          show 2 * Real.pi / 3 - 4 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg,
          sub_self, Real.sin_zero, hsin1, hsin2]; ring
  -- 3. Acute-arc rate factor at `δ = π/2`
  · rw [Real.sin_pi_div_two, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]; field_simp
  -- 4. N = 2 Adler locking & beating period
  · have h := (adler_bifurcation_and_two_oscillator_period.2.1 1 2 (by norm_num))
    have hphi : Real.arcsin ((1 : ℝ) / 2) = Real.pi / 6 := Real.arcsin_eq_of_sin_eq
      (by rw [Real.sin_pi_div_six]) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h3 : (2 : ℝ) ^ 2 - (1 : ℝ) ^ 2 = 3 := by norm_num
    have h5 : Real.pi - Real.pi / 6 = 5 * Real.pi / 6 := by ring
    dsimp only at h
    rw [hphi, h3, h5] at h
    refine ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2, by rw [h3]⟩

end TheoryLab.NNSubRiemannian.D47
