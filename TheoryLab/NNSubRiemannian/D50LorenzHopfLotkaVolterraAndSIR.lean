import Mathlib

/-!
# D50 (`D-15` | NEW Level-2 Frontier: Lorenz Dissipative Chaos, Hopf Bifurcations, Lotka–Volterra & SIR/SIS `R₀ = 1`)

Opens brand-new Level-2 frontier **`D-15`** (**229th Lean file**), directly contrasting `A50`'s
conservative Hamiltonian `div = 0` with dissipative chaos, limit-cycle bifurcations,
predator–prey conservation, and epidemic phase transitions:

1. **Lorenz (1963) Dissipation, Global Absorbing Ball & Hopf Bifurcation
   (`lorenz_dissipation_absorbing_and_hopf`)**:
   - Exact constant negative divergence `div(X_Lorenz) = -(σ + 1 + β) < 0` and exact exponential
     phase-space volume contraction `V(t) = V₀ e^{-(σ+1+β)t} → 0`.
   - Exact Lyapunov function `W(x, y, z) = x² + y² + (z - ρ - σ)²` yielding a global Grönwall
     absorbing ball `W(t) ≤ e^{-2ct} W(0) + (M/(2c))(1 - e^{-2ct})` for ALL `σ, β > 0` and ALL
     `ρ ∈ ℝ` (positive invariance + finite-time entry into `M/(2c) + ε`).
   - Exact global exponential stability of the origin `(0, 0, 0)` for ALL `0 ≤ ρ < 1` (via
     `V₀ = x²/σ + y² + z²`).
   - Exact pitchfork bifurcation at `ρ = 1`: unique equilibrium `(0, 0, 0)` for `ρ ≤ 1` vs.
     symmetric equilibria `C± = (±√(β(ρ - 1)), ±√(β(ρ - 1)), ρ - 1)` for `ρ > 1`.
   - Exact Jacobian characteristic polynomial `λ³ + (σ + β + 1) λ² + β(σ + ρ) λ + 2 σ β(ρ - 1)`
     at `C±`, proving no Hopf bifurcation when `σ ≤ β + 1` and the unique exact Routh–Hurwitz
     Hopf threshold `ρ_H = σ(σ + β + 3)/(σ - β - 1) > 1` when `σ > β + 1`!

2. **Supercritical & Subcritical Hopf Bifurcation Normal Forms
   (`hopf_supercritical_and_subcritical_normal_forms`)**:
   - Supercritical Cartesian normal form `(x', y') = (μ x - ω y - x(x²+y²), ω x + μ y - y(x²+y²))`:
     exact radial Bernoulli ODE `u' = 2 u(μ - u)` (`u = x² + y²`), exponential origin decay for
     `μ < 0`, exact `Θ(1/√t)` critical slowing down `u(t) = u₀/(1 + 2 u₀ t)` at `μ = 0`, exact
     closed-form limit-cycle attraction `u(t) = μ/(1 + (μ/u₀ - 1)e^{-2μt}) → μ` for `μ > 0`, and
     exact rotating polar solution `(r(t) cos(ωt + θ₀), r(t) sin(ωt + θ₀))`.
   - Subcritical Hopf normal form `u' = 2 u(μ + u - u²)`: exact saddle-node fold of limit cycles
     at `μ_fold = -1/4` (`u* = 1/2`), exact bistable hysteresis sign trichotomy for `-1/4 < μ < 0`
     (`0 < u < u_-` decay, `u_- < u < u_+` growth, `u > u_+` decay), and global attraction to `u_+`
     for all `μ ≥ 0`!

3. **Lotka–Volterra Predator–Prey & Kermack–McKendrick SIR/SIS `R₀ = 1` Thresholds
   (`lotka_volterra_and_sir_sis_thresholds`)**:
   - Lotka–Volterra exact conserved first integral `δ x - γ log x + β y - α log y`, strict global
     minimum at `(γ/δ, α/β)`, exact Volterra `T`-periodic time-average theorem
     `(1/T) ∫_0^T x = γ/δ` and `(1/T) ∫_0^T y = α/β`, and Volterra's Fishing Principle
     (`ε ∈ (0, α)` raises mean prey and lowers mean predator!).
   - Kermack–McKendrick SIR exact population conservation `S + I + R = const`, exact first integral
     `S + I - (γ/β) log S = const`, epidemic threshold `I'(0) > 0 ↔ 1 < R₀ S(0)`, exact peak
     prevalence `I(t) ≤ S₀ + I₀ - (γ/β)(1 + log(R₀ S₀))` with equality **iff** `S(t) = 1/R₀`, and
     exact exponential final-size identity `S(t) = S₀ exp(-R₀ (R(t) - R₀))`!
   - SIS exact closed-form Bernoulli solution for ALL `t ≥ 0` (`R₀ ≠ 1` and critical `R₀ = 1`),
     proving the complete asymptotic trichotomy (`R₀ < 1` extinction, `R₀ = 1` `Θ(1/t)` critical
     extinction, `R₀ > 1` convergence to endemic equilibrium `1 - 1/R₀`)!

4. **Concrete Witnesses (`chaos_hopf_sir_d50_witness`)**:
   - Classic Lorenz `(10, 8/3, 28)`: `div = -41/3`, `ρ_H = 470/19 < 28`.
   - Supercritical Hopf `μ = 1, u₀ = 4` (`u(t) → 1`) and critical `μ = 0, u₀ = 1` (`1/(1 + 2t)`).
   - Subcritical fold `μ = -1/4` (`u* = 1/2`) & rational hysteresis `μ = -3/16` (`1/4, 3/4`).
   - Lotka–Volterra Fishing Principle shift `(1, 2) → (3/2, 3/2)`.
   - SIR `R₀ = 2, S₀ = 1, I₀ = 0` peak `1 - (1 + log 2)/2 > 0` at `S = 1/2`; SIS `R₀ = 2` endemic
     `1/2` vs. critical `R₀ = 1` decay `1/(4 + 2t)`.
-/

namespace TheoryLab.NNSubRiemannian.D50

open scoped BigOperators Matrix
open Filter Topology

/-! ### Helper calculus & elementary log inequalities -/

private lemma le_of_hasDerivAt_nonpos_Ici {g g' : ℝ → ℝ}
    (hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g (g' τ) τ)
    (hgn : ∀ τ : ℝ, 0 ≤ τ → g' τ ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    g t ≤ g 0 := by
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun τ hτ => (hgd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hgd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by rw [(hgd τ (interior_subset hτ)).deriv]; exact hgn τ (interior_subset hτ))
  exact hanti (Set.left_mem_Ici) ht ht

private lemma eq_of_hasDerivAt_zero_Ici {g : ℝ → ℝ}
    (hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ) {t : ℝ} (ht : 0 ≤ t) :
    g t = g 0 := by
  have h1 := le_of_hasDerivAt_nonpos_Ici hgd (fun _ _ => le_rfl) ht
  have h2 := le_of_hasDerivAt_nonpos_Ici (g := fun r => -g r) (g' := fun _ => 0)
    (fun τ hτ => by simpa using (hgd τ hτ).neg) (fun _ _ => le_rfl) ht
  linarith

/-- Elementary Gibbs/tangent inequality `u - 1 - log u ≥ 0` with equality iff `u = 1`. -/
lemma sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

lemma sub_one_sub_log_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt : Real.log u < u - 1 := Real.log_lt_sub_one_of_pos hu hne
    linarith
  · rintro rfl; simp

/-! ### Section 1: Lorenz (1963) Dissipation, Absorbing Ball, Origin Stability & Hopf Threshold -/

/-- Lorenz (1963) vector field `(σ(y - x), x(ρ - z) - y, x y - β z)`. -/
def lorenzField (σ ρ β : ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ * (w.2.1 - w.1), w.1 * (ρ - w.2.2) - w.2.1, w.1 * w.2.1 - β * w.2.2)

/-- Lorenz Jacobian matrix at `(x, y, z)`. -/
def lorenzJac (σ ρ β x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-σ, σ, 0], ![ρ - z, -1, -x], ![y, x, -β]]

/-- Lorenz cubic characteristic polynomial at `C±`. -/
def lorenzCharPoly (σ ρ β lam : ℝ) : ℝ :=
  lam ^ 3 + (σ + β + 1) * lam ^ 2 + β * (σ + ρ) * lam + 2 * σ * β * (ρ - 1)

/-- Lorenz global absorbing-ball Lyapunov function `W(x, y, z) = x² + y² + (z - ρ - σ)²`. -/
def lorenzLyapW (σ ρ : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  w.1 ^ 2 + w.2.1 ^ 2 + (w.2.2 - ρ - σ) ^ 2

/-- Lorenz origin-stability Lyapunov function `V₀(x, y, z) = x²/σ + y² + z²`. -/
noncomputable def lorenzLyapOrigin (σ : ℝ) (w : ℝ × ℝ × ℝ) : ℝ :=
  w.1 ^ 2 / σ + w.2.1 ^ 2 + w.2.2 ^ 2

/-- **Theorem 1 (`lorenz_dissipation_absorbing_and_hopf`)**:
1. Exact constant negative divergence `div(X_Lorenz) = -(σ + 1 + β) < 0` and exponential
   phase-space volume contraction `V(t) = V₀ e^{-(σ+1+β)t} → 0` (sharp contrast to `A50` Liouville).
2. Exact global absorbing ball via `W = x² + y² + (z - ρ - σ)²` and Grönwall for ALL `σ, β > 0`
   and ALL `ρ ∈ ℝ`: `W(t) ≤ e^{-2ct} W(0) + (M/(2c))(1 - e^{-2ct})`, positive invariance, and
   finite-time entry into `M/(2c) + ε`.
3. Exact global exponential origin decay for ALL `0 ≤ ρ < 1` via `V₀ = x²/σ + y² + z²`.
4. Exact pitchfork equilibria (`(0,0,0)` unique for `ρ ≤ 1` vs. `C±` for `ρ > 1`), exact `C±`
   characteristic polynomial via `Matrix.det_fin_three`, no Hopf bifurcation for `σ ≤ β + 1`, and
   unique exact Routh–Hurwitz Hopf threshold `ρ_H = σ(σ + β + 3)/(σ - β - 1) > 1` for `σ > β + 1`! -/
theorem lorenz_dissipation_absorbing_and_hopf
    (σ ρ β : ℝ) (hσ : 0 < σ) (hβ : 0 < β) :
    -- (1) Exact constant negative divergence & exponential volume contraction
    (∀ x y z : ℝ,
      deriv (fun u => (lorenzField σ ρ β (u, y, z)).1) x +
      deriv (fun u => (lorenzField σ ρ β (x, u, z)).2.1) y +
      deriv (fun u => (lorenzField σ ρ β (x, y, u)).2.2) z = -(σ + 1 + β) ∧
      Matrix.trace (lorenzJac σ ρ β x y z) = -(σ + 1 + β)) ∧
    -(σ + 1 + β) < 0 ∧
    (∀ V₀ : ℝ, 0 < V₀ →
      Tendsto (fun t : ℝ => V₀ * Real.exp (-(σ + 1 + β) * t)) atTop (nhds 0)) ∧
    -- (2) Global absorbing ball for ALL σ, β > 0 and ALL ρ ∈ ℝ
    (let c := min σ (min 1 (β / 2))
     let M := β * (ρ + σ) ^ 2
     0 < c ∧
     ∀ (x y z : ℝ → ℝ),
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (σ * (y τ - x τ)) τ) →
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (x τ * (ρ - z τ) - y τ) τ) →
       (∀ τ : ℝ, 0 ≤ τ → HasDerivAt z (x τ * y τ - β * z τ) τ) →
       (∀ τ : ℝ, 0 ≤ τ →
         HasDerivAt (fun r => lorenzLyapW σ ρ (x r, y r, z r))
           (-2 * (σ * (x τ) ^ 2 + (y τ) ^ 2 + β * (z τ - (ρ + σ) / 2) ^ 2 -
             β * (ρ + σ) ^ 2 / 4)) τ) ∧
       (∀ t : ℝ, 0 ≤ t →
         lorenzLyapW σ ρ (x t, y t, z t) ≤
           Real.exp (-2 * c * t) * lorenzLyapW σ ρ (x 0, y 0, z 0) +
             (M / (2 * c)) * (1 - Real.exp (-2 * c * t))) ∧
       (lorenzLyapW σ ρ (x 0, y 0, z 0) ≤ M / (2 * c) →
         ∀ t : ℝ, 0 ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c)) ∧
       (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
         ∀ t : ℝ, T ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c) + ε)) ∧
    -- (3) Global exponential origin stability for ALL 0 ≤ ρ < 1
    (0 ≤ ρ → ρ < 1 →
      let c₀ := min (σ * (1 - ρ) / 2) (min ((1 - ρ) / 2) β)
      0 < c₀ ∧
      ∀ (x y z : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (σ * (y τ - x τ)) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (x τ * (ρ - z τ) - y τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt z (x τ * y τ - β * z τ) τ) →
        (∀ t : ℝ, 0 ≤ t →
          lorenzLyapOrigin σ (x t, y t, z t) ≤
            Real.exp (-2 * c₀ * t) * lorenzLyapOrigin σ (x 0, y 0, z 0)) ∧
        Tendsto (fun t : ℝ => lorenzLyapOrigin σ (x t, y t, z t)) atTop (nhds 0)) ∧
    -- (4) Pitchfork equilibria at ρ = 1
    (ρ ≤ 1 → ∀ w : ℝ × ℝ × ℝ, lorenzField σ ρ β w = (0, 0, 0) ↔ w = (0, 0, 0)) ∧
    (1 < ρ →
      let r := Real.sqrt (β * (ρ - 1))
      lorenzField σ ρ β (r, r, ρ - 1) = (0, 0, 0) ∧
      lorenzField σ ρ β (-r, -r, ρ - 1) = (0, 0, 0) ∧
      r ≠ 0 ∧
      -- Exact characteristic polynomial at C±
      (∀ lam : ℝ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lorenzJac σ ρ β r r (ρ - 1)).det =
        lorenzCharPoly σ ρ β lam) ∧
      (∀ lam : ℝ, (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - lorenzJac σ ρ β (-r) (-r) (ρ - 1)).det =
        lorenzCharPoly σ ρ β lam)) ∧
    -- (5) Exact Routh–Hurwitz Hopf bifurcation threshold
    (∀ ρ' : ℝ, 1 < ρ' →
      ((∃ ω : ℝ, 0 < ω ∧
        -ω ^ 3 + β * (σ + ρ') * ω = 0 ∧
        -(σ + β + 1) * ω ^ 2 + 2 * σ * β * (ρ' - 1) = 0) ↔
       β + 1 < σ ∧ ρ' = σ * (σ + β + 3) / (σ - β - 1))) ∧
    (β + 1 < σ → 1 < σ * (σ + β + 3) / (σ - β - 1)) := by
  refine ⟨?_, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) divergence & trace
    intro x y z
    have h1 : HasDerivAt (fun u : ℝ => σ * (y - u)) (-σ) x := by
      simpa using ((hasDerivAt_const x y).sub (hasDerivAt_id x)).const_mul σ
    have h2 : HasDerivAt (fun u : ℝ => x * (ρ - z) - u) (-1) y := by
      simpa using (hasDerivAt_const y (x * (ρ - z))).sub (hasDerivAt_id y)
    have h3 : HasDerivAt (fun u : ℝ => x * y - β * u) (-β) z := by
      simpa using (hasDerivAt_const z (x * y)).sub ((hasDerivAt_id z).const_mul β)
    constructor
    · simp only [lorenzField]; rw [h1.deriv, h2.deriv, h3.deriv]; ring
    · simp [lorenzJac, Matrix.trace, Fin.sum_univ_three]; ring
  · -- (1b) volume → 0
    intro V₀ _hV₀
    have hneg : -(σ + 1 + β) < 0 := by linarith
    have ht : Tendsto (fun t : ℝ => -(σ + 1 + β) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg hneg tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul V₀
  · -- (2) global absorbing ball
    intro c M
    have hc_pos : 0 < c := lt_min hσ (lt_min one_pos (by linarith))
    have hc_σ : c ≤ σ := min_le_left _ _
    have hc_1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hc_β : c ≤ β / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hM_nn : 0 ≤ M := mul_nonneg hβ.le (sq_nonneg _)
    refine ⟨hc_pos, fun x y z hx hy hz => ?_⟩
    have hWd : ∀ τ : ℝ, 0 ≤ τ →
        HasDerivAt (fun r => lorenzLyapW σ ρ (x r, y r, z r))
          (-2 * (σ * (x τ) ^ 2 + (y τ) ^ 2 + β * (z τ - (ρ + σ) / 2) ^ 2 -
            β * (ρ + σ) ^ 2 / 4)) τ := fun τ hτ => by
      have hdx : HasDerivAt (fun r => (x r) ^ 2) (2 * x τ * (σ * (y τ - x τ))) τ := by
        simpa [pow_one, mul_assoc] using (hx τ hτ).pow 2
      have hdy : HasDerivAt (fun r => (y r) ^ 2) (2 * y τ * (x τ * (ρ - z τ) - y τ)) τ := by
        simpa [pow_one, mul_assoc] using (hy τ hτ).pow 2
      have hdz : HasDerivAt (fun r => (z r - ρ - σ) ^ 2)
          (2 * (z τ - ρ - σ) * (x τ * y τ - β * z τ)) τ := by
        simpa [pow_one, mul_assoc] using (((hz τ hτ).sub_const ρ).sub_const σ).pow 2
      exact ((hdx.add hdy).add hdz).congr_deriv (by ring)
    have hgron : ∀ t : ℝ, 0 ≤ t →
        lorenzLyapW σ ρ (x t, y t, z t) ≤
          Real.exp (-2 * c * t) * lorenzLyapW σ ρ (x 0, y 0, z 0) +
            (M / (2 * c)) * (1 - Real.exp (-2 * c * t)) := fun t ht => by
      let g : ℝ → ℝ := fun r => Real.exp (2 * c * r) * (lorenzLyapW σ ρ (x r, y r, z r) - M / (2 * c))
      have hgd : ∀ τ : ℝ, 0 ≤ τ →
          HasDerivAt g (Real.exp (2 * c * τ) *
            (2 * c * (lorenzLyapW σ ρ (x τ, y τ, z τ) - M / (2 * c)) +
              (-2 * (σ * (x τ) ^ 2 + (y τ) ^ 2 + β * (z τ - (ρ + σ) / 2) ^ 2 -
                β * (ρ + σ) ^ 2 / 4)))) τ := fun τ hτ => by
        have he : HasDerivAt (fun r => Real.exp (2 * c * r)) (Real.exp (2 * c * τ) * (2 * c)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (2 * c)).exp
        exact (he.mul ((hWd τ hτ).sub_const (M / (2 * c)))).congr_deriv (by ring)
      have hgn : ∀ τ : ℝ, 0 ≤ τ →
          Real.exp (2 * c * τ) *
            (2 * c * (lorenzLyapW σ ρ (x τ, y τ, z τ) - M / (2 * c)) +
              (-2 * (σ * (x τ) ^ 2 + (y τ) ^ 2 + β * (z τ - (ρ + σ) / 2) ^ 2 -
                β * (ρ + σ) ^ 2 / 4))) ≤ 0 := fun τ _ => by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        have hMsimp : 2 * c * (M / (2 * c)) = M := mul_div_cancel₀ M (by linarith)
        rw [mul_sub, hMsimp]
        have hz_ineq : β / 2 * (z τ - ρ - σ) ^ 2 - β * (ρ + σ) ^ 2 / 4 ≤
            β * (z τ - (ρ + σ) / 2) ^ 2 := by
          nlinarith [sq_nonneg (z τ - ρ - σ + (ρ + σ)), hβ.le]
        simp only [lorenzLyapW, M]
        nlinarith [sq_nonneg (x τ), sq_nonneg (y τ), sq_nonneg (z τ - ρ - σ),
          hc_σ, hc_1, hc_β, hz_ineq]
      have hle := le_of_hasDerivAt_nonpos_Ici hgd hgn ht
      simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
      have hmul : lorenzLyapW σ ρ (x t, y t, z t) - M / (2 * c) ≤
          Real.exp (-2 * c * t) * (lorenzLyapW σ ρ (x 0, y 0, z 0) - M / (2 * c)) := by
        have hpos : 0 < Real.exp (-2 * c * t) := Real.exp_pos _
        have h1 := mul_le_mul_of_nonneg_left hle hpos.le
        have hcan : Real.exp (-2 * c * t) * Real.exp (2 * c * t) = 1 := by
          rw [← Real.exp_add]; simp
        rw [← mul_assoc, hcan, one_mul] at h1
        exact h1
      linarith
    have hinv : lorenzLyapW σ ρ (x 0, y 0, z 0) ≤ M / (2 * c) →
        ∀ t : ℝ, 0 ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c) := fun h0 t ht => by
      have hg := hgron t ht
      have hle : Real.exp (-2 * c * t) * lorenzLyapW σ ρ (x 0, y 0, z 0) ≤
          Real.exp (-2 * c * t) * (M / (2 * c)) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos _).le
      linarith
    have hentry : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
        ∀ t : ℝ, T ≤ t → lorenzLyapW σ ρ (x t, y t, z t) ≤ M / (2 * c) + ε := fun ε hε => by
      have hW0_nn : 0 ≤ lorenzLyapW σ ρ (x 0, y 0, z 0) := by
        simp only [lorenzLyapW]; positivity
      refine ⟨max 0 (Real.log ((lorenzLyapW σ ρ (x 0, y 0, z 0) + 1) / ε) / (2 * c)),
        le_max_left _ _, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have htL : Real.log ((lorenzLyapW σ ρ (x 0, y 0, z 0) + 1) / ε) ≤ 2 * c * t := by
        have h1 := (le_max_right _ _).trans ht
        have := (div_le_iff₀ (show 0 < 2 * c by linarith)).mp h1
        linarith
      have harg_pos : 0 < (lorenzLyapW σ ρ (x 0, y 0, z 0) + 1) / ε := by positivity
      have hexp_le : Real.exp (-2 * c * t) * (lorenzLyapW σ ρ (x 0, y 0, z 0) + 1) ≤ ε := by
        have h1 : (lorenzLyapW σ ρ (x 0, y 0, z 0) + 1) / ε ≤ Real.exp (2 * c * t) := by
          rw [← Real.exp_log harg_pos]
          exact Real.exp_le_exp.mpr htL
        have h2 : lorenzLyapW σ ρ (x 0, y 0, z 0) + 1 ≤ ε * Real.exp (2 * c * t) := by
          rw [div_le_iff₀ hε] at h1; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-2 * c * t)).le
        have hcan : Real.exp (-2 * c * t) * Real.exp (2 * c * t) = 1 := by
          rw [← Real.exp_add]; simp
        linarith [show Real.exp (-2 * c * t) * (ε * Real.exp (2 * c * t)) = ε by
          rw [← mul_assoc, mul_comm _ ε, mul_assoc, hcan, mul_one]]
      have hgr := hgron t ht0
      have hR_nn : 0 ≤ M / (2 * c) := div_nonneg hM_nn (by linarith)
      nlinarith [Real.exp_pos (-2 * c * t)]
    exact ⟨hWd, hgron, hinv, hentry⟩
  · -- (3) global exponential origin stability for 0 ≤ ρ < 1
    intro hρ0 hρ1 c₀
    have hc0_pos : 0 < c₀ := lt_min (by nlinarith) (lt_min (by linarith) hβ)
    have hc_σ : c₀ ≤ σ * (1 - ρ) / 2 := min_le_left _ _
    have hc_1 : c₀ ≤ (1 - ρ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc_β : c₀ ≤ β := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨hc0_pos, fun x y z hx hy hz => ?_⟩
    have hdec : ∀ t : ℝ, 0 ≤ t →
        lorenzLyapOrigin σ (x t, y t, z t) ≤
          Real.exp (-2 * c₀ * t) * lorenzLyapOrigin σ (x 0, y 0, z 0) := fun t ht => by
      let g : ℝ → ℝ := fun r => Real.exp (2 * c₀ * r) * lorenzLyapOrigin σ (x r, y r, z r)
      have hgd : ∀ τ : ℝ, 0 ≤ τ →
          HasDerivAt g (Real.exp (2 * c₀ * τ) *
            (2 * c₀ * lorenzLyapOrigin σ (x τ, y τ, z τ) +
              (-2 * ((x τ) ^ 2 - (1 + ρ) * x τ * y τ + (y τ) ^ 2 + β * (z τ) ^ 2)))) τ :=
        fun τ hτ => by
          have he : HasDerivAt (fun r => Real.exp (2 * c₀ * r))
              (Real.exp (2 * c₀ * τ) * (2 * c₀)) τ := by
            simpa using ((hasDerivAt_id τ).const_mul (2 * c₀)).exp
          have hdx : HasDerivAt (fun r => (x r) ^ 2 / σ)
              (2 * x τ * (σ * (y τ - x τ)) / σ) τ := by
            simpa [pow_one, mul_assoc] using ((hx τ hτ).pow 2).div_const σ
          have hdy : HasDerivAt (fun r => (y r) ^ 2)
              (2 * y τ * (x τ * (ρ - z τ) - y τ)) τ := by
            simpa [pow_one, mul_assoc] using (hy τ hτ).pow 2
          have hdz : HasDerivAt (fun r => (z r) ^ 2)
              (2 * z τ * (x τ * y τ - β * z τ)) τ := by
            simpa [pow_one, mul_assoc] using (hz τ hτ).pow 2
          have hV : HasDerivAt (fun r => lorenzLyapOrigin σ (x r, y r, z r))
              (-2 * ((x τ) ^ 2 - (1 + ρ) * x τ * y τ + (y τ) ^ 2 + β * (z τ) ^ 2)) τ :=
            ((hdx.add hdy).add hdz).congr_deriv (by field_simp [hσ.ne']; ring)
          exact (he.mul hV).congr_deriv (by ring)
      have hgn : ∀ τ : ℝ, 0 ≤ τ →
          Real.exp (2 * c₀ * τ) *
            (2 * c₀ * lorenzLyapOrigin σ (x τ, y τ, z τ) +
              (-2 * ((x τ) ^ 2 - (1 + ρ) * x τ * y τ + (y τ) ^ 2 + β * (z τ) ^ 2))) ≤ 0 :=
        fun τ _ => by
          refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
          have hcoerc : ((1 - ρ) / 2) * ((x τ) ^ 2 + (y τ) ^ 2) ≤
              (x τ) ^ 2 - (1 + ρ) * x τ * y τ + (y τ) ^ 2 := by
            nlinarith [sq_nonneg (x τ - y τ), hρ0]
          have hx_term : c₀ * ((x τ) ^ 2 / σ) ≤ ((1 - ρ) / 2) * (x τ) ^ 2 := by
            have h1 : c₀ / σ ≤ (1 - ρ) / 2 := (div_le_iff₀ hσ).mpr (by linarith)
            calc c₀ * ((x τ) ^ 2 / σ) = (c₀ / σ) * (x τ) ^ 2 := by ring
              _ ≤ ((1 - ρ) / 2) * (x τ) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          simp only [lorenzLyapOrigin]
          nlinarith [sq_nonneg (y τ), sq_nonneg (z τ), hc_1, hc_β, hcoerc, hx_term]
      have hle := le_of_hasDerivAt_nonpos_Ici hgd hgn ht
      simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
      have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * c₀ * t)).le
      have hcan : Real.exp (-2 * c₀ * t) * Real.exp (2 * c₀ * t) = 1 := by
        rw [← Real.exp_add]; simp
      rw [← mul_assoc, hcan, one_mul] at h1
      exact h1
    have htend : Tendsto (fun t : ℝ => lorenzLyapOrigin σ (x t, y t, z t)) atTop (nhds 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => by
        simp only [lorenzLyapOrigin]; positivity)
        ((eventually_ge_atTop 0).mono hdec) ?_
      have ht : Tendsto (fun t : ℝ => -2 * c₀ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp ht).mul_const (lorenzLyapOrigin σ (x 0, y 0, z 0))
    exact ⟨hdec, htend⟩
  · -- (4a) unique equilibrium for ρ ≤ 1
    intro hρ1 ⟨x, y, z⟩
    constructor
    · intro h
      simp only [lorenzField, Prod.mk.injEq] at h
      rcases h with ⟨h1, h2, h3⟩
      have hyx : y = x := by
        have := (mul_eq_zero.mp h1).resolve_left hσ.ne'
        linarith
      subst y
      by_cases hx0 : x = 0
      · subst x
        have hz0 : z = 0 := by nlinarith
        simp [hz0]
      · have hz : z = ρ - 1 := by
          have : x * (ρ - 1 - z) = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_left hx0
          linarith
        rw [hz] at h3
        nlinarith [sq_pos_of_ne_zero hx0]
    · intro h; rw [h]; simp [lorenzField]
  · -- (4b) symmetric equilibria C± and characteristic polynomial for ρ > 1
    intro hρ1 r
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hβ (by linarith))
    have hr_sq : r ^ 2 = β * (ρ - 1) := Real.sq_sqrt (mul_nonneg hβ.le (by linarith))
    refine ⟨?_, ?_, hr_pos.ne', ?_, ?_⟩
    · simp only [lorenzField, Prod.mk.injEq]
      exact ⟨by ring, by ring, by nlinarith [hr_sq]⟩
    · simp only [lorenzField, Prod.mk.injEq]
      exact ⟨by ring, by ring, by nlinarith [hr_sq]⟩
    · intro lam
      rw [Matrix.det_fin_three]
      simp [lorenzJac, lorenzCharPoly]
      linear_combination (lam + 2 * σ) * hr_sq
    · intro lam
      rw [Matrix.det_fin_three]
      simp [lorenzJac, lorenzCharPoly]
      linear_combination (lam + 2 * σ) * hr_sq
  · -- (5a) exact Routh–Hurwitz Hopf iff
    intro ρ' hρ'
    constructor
    · rintro ⟨ω, hω, him, hre⟩
      have hω2 : ω ^ 2 = β * (σ + ρ') := by
        have : ω * (β * (σ + ρ') - ω ^ 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp this).resolve_left hω.ne']
      have hbal : (σ + β + 1) * (σ + ρ') = 2 * σ * (ρ' - 1) := by
        have : β * ((σ + β + 1) * (σ + ρ') - 2 * σ * (ρ' - 1)) = 0 := by
          rw [hω2] at hre; linarith
        linarith [(mul_eq_zero.mp this).resolve_left hβ.ne']
      have hlin : ρ' * (σ - β - 1) = σ * (σ + β + 3) := by linarith
      have hden_pos : 0 < σ - β - 1 := by
        have hrhs : 0 < σ * (σ + β + 3) := by positivity
        nlinarith
      exact ⟨by linarith, by field_simp [hden_pos.ne']; linarith⟩
    · rintro ⟨hσβ, hρeq⟩
      have hden_pos : 0 < σ - β - 1 := by linarith
      have hω_pos : 0 < β * (σ + ρ') := mul_pos hβ (by linarith)
      refine ⟨Real.sqrt (β * (σ + ρ')), Real.sqrt_pos.mpr hω_pos, ?_, ?_⟩
      · have hs : Real.sqrt (β * (σ + ρ')) ^ 2 = β * (σ + ρ') := Real.sq_sqrt hω_pos.le
        linear_combination -Real.sqrt (β * (σ + ρ')) * hs
      · rw [Real.sq_sqrt hω_pos.le]
        have hlin : ρ' * (σ - β - 1) = σ * (σ + β + 3) := by
          rw [hρeq]; field_simp [hden_pos.ne']
        nlinarith
  · -- (5b) ρ_H > 1 unconditionally when σ > β + 1
    intro hσβ
    rw [one_lt_div (by linarith)]
    nlinarith

/-! ### Section 2: Supercritical & Subcritical Hopf Bifurcation Normal Forms -/

/-- **Theorem 2 (`hopf_supercritical_and_subcritical_normal_forms`)**:
1. Supercritical Cartesian Hopf normal form `(x', y') = (μ x - ω y - x(x²+y²), ω x + μ y - y(x²+y²))`:
   exact radial Bernoulli ODE `u' = 2 u(μ - u)` (`u = x² + y²`), exponential origin decay for `μ < 0`,
   exact `Θ(1/√t)` critical slowing down `u(t) = u₀/(1 + 2 u₀ t)` at `μ = 0`, exact closed-form
   limit-cycle attraction `u(t) = μ/(1 + (μ/u₀ - 1)e^{-2μt}) → μ` for `μ > 0`, and exact rotating
   polar trajectory.
2. Subcritical Hopf normal form `u' = 2 u(μ + u - u²)`: exact saddle-node fold at `μ_fold = -1/4`
   (`u* = 1/2`), exact bistable hysteresis sign trichotomy for `-1/4 < μ < 0` (`u_- < u_+`), and
   loss of origin stability with global attraction to `u_+` for `μ ≥ 0`! -/
theorem hopf_supercritical_and_subcritical_normal_forms :
    -- (1) Supercritical Cartesian Hopf normal form
    (∀ (μ ω : ℝ) (x y : ℝ → ℝ),
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt x (μ * x τ - ω * y τ - x τ * ((x τ) ^ 2 + (y τ) ^ 2)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt y (ω * x τ + μ * y τ - y τ * ((x τ) ^ 2 + (y τ) ^ 2)) τ) →
      let u : ℝ → ℝ := fun r => (x r) ^ 2 + (y r) ^ 2
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt u (2 * u τ * (μ - u τ)) τ) ∧
      (μ < 0 → ∀ t : ℝ, 0 ≤ t → u t ≤ Real.exp (2 * μ * t) * u 0) ∧
      (μ = 0 → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        ∀ t : ℝ, 0 ≤ t → u t = u 0 / (1 + 2 * u 0 * t)) ∧
      (0 < μ → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        (∀ t : ℝ, 0 ≤ t → u t = μ / (1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t))) ∧
        Tendsto u atTop (nhds μ))) ∧
    -- (2) Exact rotating polar solution of supercritical Hopf
    (∀ (μ ω θ₀ : ℝ) (r : ℝ → ℝ) (t : ℝ),
      HasDerivAt r (r t * (μ - (r t) ^ 2)) t →
      let x := fun s => r s * Real.cos (ω * s + θ₀)
      let y := fun s => r s * Real.sin (ω * s + θ₀)
      HasDerivAt x (μ * x t - ω * y t - x t * ((x t) ^ 2 + (y t) ^ 2)) t ∧
      HasDerivAt y (ω * x t + μ * y t - y t * ((x t) ^ 2 + (y t) ^ 2)) t) ∧
    -- (3) Subcritical Hopf fold at μ = -1/4 & hysteresis trichotomy
    (∀ u : ℝ, 0 < u → 2 * u * (-(1 / 4 : ℝ) + u - u ^ 2) ≤ 0 ∧
      (2 * u * (-(1 / 4 : ℝ) + u - u ^ 2) = 0 ↔ u = 1 / 2)) ∧
    (∀ μ : ℝ, -(1 / 4 : ℝ) < μ → μ < 0 →
      let uMinus := (1 - Real.sqrt (1 + 4 * μ)) / 2
      let uPlus := (1 + Real.sqrt (1 + 4 * μ)) / 2
      0 < uMinus ∧ uMinus < uPlus ∧
      (∀ u : ℝ, 0 < u → u < uMinus → 2 * u * (μ + u - u ^ 2) < 0) ∧
      (∀ u : ℝ, uMinus < u → u < uPlus → 0 < 2 * u * (μ + u - u ^ 2)) ∧
      (∀ u : ℝ, uPlus < u → 2 * u * (μ + u - u ^ 2) < 0)) ∧
    (∀ μ : ℝ, 0 ≤ μ →
      let uPlus := (1 + Real.sqrt (1 + 4 * μ)) / 2
      0 < uPlus ∧
      (∀ u : ℝ, 0 < u → u < uPlus → 0 < 2 * u * (μ + u - u ^ 2)) ∧
      (∀ u : ℝ, uPlus < u → 2 * u * (μ + u - u ^ 2) < 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Supercritical Hopf
    intro μ ω x y hx hy u
    have hud : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt u (2 * u τ * (μ - u τ)) τ := fun τ hτ => by
      have h1 : HasDerivAt (fun r => (x r) ^ 2)
          (2 * x τ * (μ * x τ - ω * y τ - x τ * ((x τ) ^ 2 + (y τ) ^ 2))) τ := by
        simpa [pow_one, mul_assoc] using (hx τ hτ).pow 2
      have h2 : HasDerivAt (fun r => (y r) ^ 2)
          (2 * y τ * (ω * x τ + μ * y τ - y τ * ((x τ) ^ 2 + (y τ) ^ 2))) τ := by
        simpa [pow_one, mul_assoc] using (hy τ hτ).pow 2
      exact (h1.add h2).congr_deriv (by simp only [u]; ring)
    have hsub : μ < 0 → ∀ t : ℝ, 0 ≤ t → u t ≤ Real.exp (2 * μ * t) * u 0 := fun _ t ht => by
      let g : ℝ → ℝ := fun r => Real.exp (-2 * μ * r) * u r
      have hgd : ∀ τ : ℝ, 0 ≤ τ →
          HasDerivAt g (-2 * Real.exp (-2 * μ * τ) * (u τ) ^ 2) τ := fun τ hτ => by
        have he : HasDerivAt (fun r => Real.exp (-2 * μ * r))
            (Real.exp (-2 * μ * τ) * (-2 * μ)) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (-2 * μ)).exp
        exact (he.mul (hud τ hτ)).congr_deriv (by ring)
      have hle := le_of_hasDerivAt_nonpos_Ici hgd (fun τ _ => by
        have : 0 ≤ Real.exp (-2 * μ * τ) * (u τ) ^ 2 := by positivity
        linarith) ht
      simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
      have h1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * μ * t)).le
      have hcan : Real.exp (2 * μ * t) * Real.exp (-2 * μ * t) = 1 := by
        rw [← Real.exp_add]; simp
      rw [← mul_assoc, hcan, one_mul] at h1
      exact h1
    have hcrit : μ = 0 → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        ∀ t : ℝ, 0 ≤ t → u t = u 0 / (1 + 2 * u 0 * t) := fun hμ hu0 hupos t ht => by
      let g : ℝ → ℝ := fun r => 1 / u r - 2 * r
      have hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ => by
        have huτ : u τ ≠ 0 := (hupos τ hτ).ne'
        have hinv : HasDerivAt (fun r => (u r)⁻¹) (-(2 * u τ * (μ - u τ)) / (u τ) ^ 2) τ :=
          (hud τ hτ).inv huτ
        have h1 : HasDerivAt (fun r => 1 / u r) (-(2 * u τ * (μ - u τ)) / (u τ) ^ 2) τ := by
          simpa [one_div] using hinv
        have h2 : HasDerivAt (fun r => 2 * r) 2 τ := by simpa using (hasDerivAt_id τ).const_mul 2
        exact (h1.sub h2).congr_deriv (by subst hμ; field_simp [huτ]; ring)
      have heq := eq_of_hasDerivAt_zero_Ici hgd ht
      simp only [g, mul_zero, sub_zero] at heq
      have hden : 0 < 1 + 2 * u 0 * t := by nlinarith
      have hut : u t ≠ 0 := (hupos t ht).ne'
      have hfrac : 1 / u t = (1 + 2 * u 0 * t) / u 0 := by
        have : 1 / u t = 1 / u 0 + 2 * t := by linarith
        rw [this]; field_simp [hu0.ne']
      field_simp [hut, hu0.ne', hden.ne'] at hfrac ⊢
      linarith
    have hsup : 0 < μ → 0 < u 0 → (∀ τ : ℝ, 0 ≤ τ → 0 < u τ) →
        (∀ t : ℝ, 0 ≤ t → u t = μ / (1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t))) ∧
        Tendsto u atTop (nhds μ) := fun hμ hu0 hupos => by
      have hcf : ∀ t : ℝ, 0 ≤ t →
          u t = μ / (1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t)) := fun t ht => by
        let g : ℝ → ℝ := fun r => Real.exp (2 * μ * r) * (μ / u r - 1)
        have hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ => by
          have huτ : u τ ≠ 0 := (hupos τ hτ).ne'
          have he : HasDerivAt (fun r => Real.exp (2 * μ * r))
              (Real.exp (2 * μ * τ) * (2 * μ)) τ := by
            simpa using ((hasDerivAt_id τ).const_mul (2 * μ)).exp
          have hq : HasDerivAt (fun r => μ / u r - 1)
              (μ * (-(2 * u τ * (μ - u τ)) / (u τ) ^ 2)) τ := by
            simpa [div_eq_mul_inv] using (((hud τ hτ).inv huτ).const_mul μ).sub_const 1
          exact (he.mul hq).congr_deriv (by field_simp [huτ]; ring)
        have heq := eq_of_hasDerivAt_zero_Ici hgd ht
        simp only [g, mul_zero, Real.exp_zero, one_mul] at heq
        have hcan : Real.exp (-2 * μ * t) * Real.exp (2 * μ * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hmu_u : μ / u t = 1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t) := by
          have h1 : Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * (μ / u t - 1)) =
              Real.exp (-2 * μ * t) * (μ / u 0 - 1) := congrArg (Real.exp (-2 * μ * t) * ·) heq
          rw [← mul_assoc, hcan, one_mul] at h1
          linarith
        have hden_pos : 0 < 1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t) := by
          rw [← hmu_u]; exact div_pos hμ (hupos t ht)
        have hut : u t ≠ 0 := (hupos t ht).ne'
        field_simp [hut, hden_pos.ne'] at hmu_u ⊢
        linarith
      have htend : Tendsto u atTop (nhds μ) := by
        have ht_exp : Tendsto (fun t : ℝ => Real.exp (-2 * μ * t)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
        have hden : Tendsto (fun t : ℝ => 1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t))
            atTop (nhds 1) := by
          simpa using (ht_exp.const_mul (μ / u 0 - 1)).const_add 1
        have hq : Tendsto (fun t : ℝ => μ / (1 + (μ / u 0 - 1) * Real.exp (-2 * μ * t)))
            atTop (nhds μ) := by
          simpa using tendsto_const_nhds.div hden one_ne_zero
        exact hq.congr' ((eventually_ge_atTop 0).mono fun t ht => (hcf t ht).symm)
      exact ⟨hcf, htend⟩
    exact ⟨hud, hsub, hcrit, hsup⟩
  · -- (2) Rotating polar solution
    intro μ ω θ₀ r t hr x y
    have hθ : HasDerivAt (fun s : ℝ => ω * s + θ₀) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const θ₀
    have hsc : Real.cos (ω * t + θ₀) ^ 2 + Real.sin (ω * t + θ₀) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    constructor
    · exact (hr.mul hθ.cos).congr_deriv (by
        simp only [x, y]
        linear_combination (r t) ^ 3 * Real.cos (ω * t + θ₀) * hsc)
    · exact (hr.mul hθ.sin).congr_deriv (by
        simp only [x, y]
        linear_combination (r t) ^ 3 * Real.sin (ω * t + θ₀) * hsc)
  · -- (3) Subcritical fold at μ = -1/4
    intro u hu
    constructor
    · nlinarith [sq_nonneg (u - 1 / 2)]
    · constructor
      · intro h
        have hq : -(u - 1 / 2) ^ 2 = 0 := by
          have := (mul_eq_zero.mp h).resolve_left (by linarith)
          linarith
        nlinarith [sq_nonneg (u - 1 / 2)]
      · rintro rfl; ring
  · -- (4) Subcritical hysteresis for -1/4 < μ < 0
    intro μ hμlo hμhi uMinus uPlus
    have hd_pos : 0 < 1 + 4 * μ := by linarith
    have hs_pos : 0 < Real.sqrt (1 + 4 * μ) := Real.sqrt_pos.mpr hd_pos
    have hs_sq : Real.sqrt (1 + 4 * μ) ^ 2 = 1 + 4 * μ := Real.sq_sqrt hd_pos.le
    have hs_lt1 : Real.sqrt (1 + 4 * μ) < 1 := by nlinarith
    have hfac : ∀ u : ℝ, μ + u - u ^ 2 = (u - uMinus) * (uPlus - u) := fun u => by
      simp only [uMinus, uPlus]; linear_combination -(1 / 4 : ℝ) * hs_sq
    refine ⟨by change 0 < (1 - Real.sqrt (1 + 4 * μ)) / 2; linarith,
      by change (1 - Real.sqrt (1 + 4 * μ)) / 2 < (1 + Real.sqrt (1 + 4 * μ)) / 2; linarith,
      ?_, ?_, ?_⟩
    · intro u hu hlt; rw [hfac]
      have h1 : u - uMinus < 0 := by linarith
      have h2 : 0 < uPlus - u := by change u < (1 + Real.sqrt (1 + 4 * μ)) / 2 at *; linarith
      nlinarith
    · intro u h1 h2; rw [hfac]
      have hu : 0 < u := by change (1 - Real.sqrt (1 + 4 * μ)) / 2 < u at h1; linarith
      nlinarith
    · intro u hgt; rw [hfac]
      have hu : 0 < u := by change (1 + Real.sqrt (1 + 4 * μ)) / 2 < u at hgt; linarith
      have h1 : 0 < u - uMinus := by
        change (1 - Real.sqrt (1 + 4 * μ)) / 2 < u; linarith [hgt]
      nlinarith
  · -- (5) Subcritical μ ≥ 0
    intro μ hμ uPlus
    set uMinus := (1 - Real.sqrt (1 + 4 * μ)) / 2
    have hd_pos : 0 < 1 + 4 * μ := by linarith
    have hs_sq : Real.sqrt (1 + 4 * μ) ^ 2 = 1 + 4 * μ := Real.sq_sqrt hd_pos.le
    have hs_ge1 : 1 ≤ Real.sqrt (1 + 4 * μ) := by nlinarith [Real.sqrt_nonneg (1 + 4 * μ)]
    have hfac : ∀ u : ℝ, μ + u - u ^ 2 = (u - uMinus) * (uPlus - u) := fun u => by
      simp only [uMinus, uPlus]; linear_combination -(1 / 4 : ℝ) * hs_sq
    refine ⟨by change 0 < (1 + Real.sqrt (1 + 4 * μ)) / 2; linarith, ?_, ?_⟩
    · intro u hu hlt; rw [hfac]
      have h1 : uMinus ≤ 0 := by change (1 - Real.sqrt (1 + 4 * μ)) / 2 ≤ 0; linarith
      nlinarith
    · intro u hgt; rw [hfac]
      have h1 : uMinus ≤ 0 := by change (1 - Real.sqrt (1 + 4 * μ)) / 2 ≤ 0; linarith
      have hu : 0 < u := by change (1 + Real.sqrt (1 + 4 * μ)) / 2 < u at hgt; linarith
      nlinarith

/-! ### Section 3: Lotka–Volterra Conservation/Time-Average & Kermack–McKendrick SIR/SIS `R₀ = 1` -/

/-- Lotka–Volterra conserved first integral `H(x, y) = δ x - γ log x + β y - α log y`. -/
noncomputable def lvH (α β γ δ x y : ℝ) : ℝ :=
  δ * x - γ * Real.log x + β * y - α * Real.log y

/-- Kermack–McKendrick SIR conserved quantity `S + I - (γ/β) log S`. -/
noncomputable def sirInv (β γ S I : ℝ) : ℝ :=
  S + I - (γ / β) * Real.log S

/-- **Theorem 3 (`lotka_volterra_and_sir_sis_thresholds`)**:
1. Lotka–Volterra exact conservation of `lvH`, strict global minimum at `(γ/δ, α/β)`, exact
   Volterra `T`-periodic time-average theorem (`(1/T) ∫_0^T x = γ/δ`, `(1/T) ∫_0^T y = α/β`),
   and Volterra's Fishing Principle (`ε ∈ (0, α)` raises mean prey and lowers mean predator).
2. Kermack–McKendrick SIR exact population & invariant conservation, epidemic threshold
   `I'(0) > 0 ↔ 1 < R₀ S₀`, exact peak prevalence `I(t) ≤ S₀ + I₀ - (γ/β)(1 + log(R₀ S₀))` with
   equality **iff** `S(t) = 1/R₀`, and exact final-size equation `S(t) = S₀ exp(-R₀(R(t) - R₀))`.
3. SIS exact Bernoulli closed-form solution for ALL `t ≥ 0` (`R₀ ≠ 1` and critical `R₀ = 1`) and
   complete `R₀ < 1 / = 1 / > 1` asymptotic trichotomy (extinction, `Θ(1/t)`, endemic `1 - 1/R₀`)! -/
theorem lotka_volterra_and_sir_sis_thresholds :
    -- (1) Lotka–Volterra conservation, global minimum, time average & fishing principle
    (∀ (α β γ δ : ℝ), 0 < α → 0 < β → 0 < γ → 0 < δ →
      (∀ x y : ℝ, 0 < x → 0 < y →
        lvH α β γ δ (γ / δ) (α / β) ≤ lvH α β γ δ x y ∧
        (lvH α β γ δ x y = lvH α β γ δ (γ / δ) (α / β) ↔ x = γ / δ ∧ y = α / β)) ∧
      (∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, 0 < x τ ∧ 0 < y τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt x (x τ * (α - β * y τ)) τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (y τ * (δ * x τ - γ)) τ) →
        IntervalIntegrable x MeasureTheory.volume 0 T →
        IntervalIntegrable y MeasureTheory.volume 0 T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, lvH α β γ δ (x τ) (y τ) = lvH α β γ δ (x 0) (y 0)) ∧
        (x T = x 0 → y T = y 0 →
          (1 / T) * (∫ t in (0 : ℝ)..T, x t) = γ / δ ∧
          (1 / T) * (∫ t in (0 : ℝ)..T, y t) = α / β)) ∧
      (∀ ε : ℝ, 0 < ε → ε < α → γ / δ < (γ + ε) / δ ∧ (α - ε) / β < α / β)) ∧
    -- (2) Kermack–McKendrick SIR invariant, threshold, peak prevalence & final-size identity
    (∀ (β γ : ℝ), 0 < β → 0 < γ →
      let R₀ := β / γ
      ∀ (S I R : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → 0 < S τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt S (-β * S τ * I τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt I (β * S τ * I τ - γ * I τ) τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt R (γ * I τ) τ) →
        (∀ t : ℝ, 0 ≤ t → S t + I t + R t = S 0 + I 0 + R 0) ∧
        (∀ t : ℝ, 0 ≤ t → sirInv β γ (S t) (I t) = sirInv β γ (S 0) (I 0)) ∧
        (0 < I 0 → (0 < β * S 0 * I 0 - γ * I 0 ↔ 1 < R₀ * S 0)) ∧
        (1 < R₀ * S 0 → ∀ t : ℝ, 0 ≤ t →
          I t ≤ S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ∧
          (I t = S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ↔ S t = 1 / R₀)) ∧
        (∀ t : ℝ, 0 ≤ t → S t = S 0 * Real.exp (-R₀ * (R t - R 0)))) ∧
    -- (3) SIS exact Bernoulli closed form & R₀ = 1 phase-transition trichotomy
    (∀ (β γ : ℝ), 0 < β → 0 < γ →
      let R₀ := β / γ
      ∀ (I : ℝ → ℝ),
        (∀ τ : ℝ, 0 ≤ τ → 0 < I τ) →
        (∀ τ : ℝ, 0 ≤ τ → HasDerivAt I (β * (1 - I τ) * I τ - γ * I τ) τ) →
        (R₀ ≠ 1 →
          ∀ t : ℝ, 0 ≤ t →
            I t = (R₀ - 1) / (R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t))) ∧
        (R₀ < 1 → Tendsto I atTop (nhds 0)) ∧
        (R₀ = 1 → (∀ t : ℝ, 0 ≤ t → I t = I 0 / (1 + β * I 0 * t)) ∧
          Tendsto I atTop (nhds 0)) ∧
        (1 < R₀ → Tendsto I atTop (nhds (1 - 1 / R₀)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Lotka–Volterra
    intro α β γ δ hα hβ hγ hδ
    have hmin : ∀ x y : ℝ, 0 < x → 0 < y →
        lvH α β γ δ (γ / δ) (α / β) ≤ lvH α β γ δ x y ∧
        (lvH α β γ δ x y = lvH α β γ δ (γ / δ) (α / β) ↔ x = γ / δ ∧ y = α / β) := by
      intro x y hx hy
      have hux : 0 < δ * x / γ := by positivity
      have huy : 0 < β * y / α := by positivity
      have hgx : 0 ≤ δ * x / γ - 1 - Real.log (δ * x / γ) := sub_one_sub_log_nonneg hux
      have hgy : 0 ≤ β * y / α - 1 - Real.log (β * y / α) := sub_one_sub_log_nonneg huy
      have hdiff : lvH α β γ δ x y - lvH α β γ δ (γ / δ) (α / β) =
          γ * (δ * x / γ - 1 - Real.log (δ * x / γ)) +
          α * (β * y / α - 1 - Real.log (β * y / α)) := by
        simp only [lvH]
        rw [Real.log_div (mul_pos hδ hx).ne' hγ.ne', Real.log_mul hδ.ne' hx.ne',
            Real.log_div (mul_pos hβ hy).ne' hα.ne', Real.log_mul hβ.ne' hy.ne',
            Real.log_div hγ.ne' hδ.ne', Real.log_div hα.ne' hβ.ne']
        field_simp [hγ.ne', hδ.ne', hα.ne', hβ.ne']
        ring
      refine ⟨by nlinarith, ?_⟩
      constructor
      · intro heq
        have hsum0 : γ * (δ * x / γ - 1 - Real.log (δ * x / γ)) +
            α * (β * y / α - 1 - Real.log (β * y / α)) = 0 := by linarith
        have hx1 : δ * x / γ = 1 :=
          (sub_one_sub_log_eq_zero_iff hux).mp (by nlinarith)
        have hy1 : β * y / α = 1 :=
          (sub_one_sub_log_eq_zero_iff huy).mp (by nlinarith)
        exact ⟨by field_simp [hδ.ne', hγ.ne'] at hx1 ⊢; linarith,
               by field_simp [hβ.ne', hα.ne'] at hy1 ⊢; linarith⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hdyn : ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, 0 < x τ ∧ 0 < y τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt x (x τ * (α - β * y τ)) τ) →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, HasDerivAt y (y τ * (δ * x τ - γ)) τ) →
        IntervalIntegrable x MeasureTheory.volume 0 T →
        IntervalIntegrable y MeasureTheory.volume 0 T →
        (∀ τ ∈ Set.uIcc (0 : ℝ) T, lvH α β γ δ (x τ) (y τ) = lvH α β γ δ (x 0) (y 0)) ∧
        (x T = x 0 → y T = y 0 →
          (1 / T) * (∫ t in (0 : ℝ)..T, x t) = γ / δ ∧
          (1 / T) * (∫ t in (0 : ℝ)..T, y t) = α / β) := by
      intro x y T hT hpos hx hy hix hiy
      have hH_const : ∀ τ ∈ Set.uIcc (0 : ℝ) T,
          lvH α β γ δ (x τ) (y τ) = lvH α β γ δ (x 0) (y 0) := by
        intro τ hτ
        rw [Set.uIcc_of_le hT.le] at hτ
        have hHd : ∀ s ∈ Set.Icc (0 : ℝ) T,
            HasDerivAt (fun r => lvH α β γ δ (x r) (y r)) 0 s := fun s hs => by
          have hs' : s ∈ Set.uIcc (0 : ℝ) T := by rwa [Set.uIcc_of_le hT.le]
          have ⟨hxs, hys⟩ := hpos s hs'
          have h1 := (hx s hs').const_mul δ
          have h2 := ((hx s hs').log hxs.ne').const_mul γ
          have h3 := (hy s hs').const_mul β
          have h4 := ((hy s hs').log hys.ne').const_mul α
          exact (((h1.sub h2).add h3).sub h4).congr_deriv (by
            field_simp [hxs.ne', hys.ne']; ring)
        have hmono : AntitoneOn (fun r => lvH α β γ δ (x r) (y r)) (Set.Icc 0 T) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
            (fun s hs => (hHd s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hHd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [(hHd s (interior_subset hs)).deriv])
        have hmono' : MonotoneOn (fun r => lvH α β γ δ (x r) (y r)) (Set.Icc 0 T) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
            (fun s hs => (hHd s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hHd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => by rw [(hHd s (interior_subset hs)).deriv])
        have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
        exact le_antisymm (hmono h0mem hτ hτ.1) (hmono' h0mem hτ hτ.1)
      have havg : x T = x 0 → y T = y 0 →
          (1 / T) * (∫ t in (0 : ℝ)..T, x t) = γ / δ ∧
          (1 / T) * (∫ t in (0 : ℝ)..T, y t) = α / β := fun hxT hyT => by
        have hlogx : ∀ s ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun r => Real.log (x r)) (α - β * y s) s := fun s hs =>
          ((hx s hs).log (hpos s hs).1.ne').congr_deriv (by field_simp [(hpos s hs).1.ne'])
        have hlogy : ∀ s ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun r => Real.log (y r)) (δ * x s - γ) s := fun s hs =>
          ((hy s hs).log (hpos s hs).2.ne').congr_deriv (by field_simp [(hpos s hs).2.ne'])
        have hfy := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogx
          ((intervalIntegrable_const (c := α)).sub (hiy.const_mul β))
        have hfx := intervalIntegral.integral_eq_sub_of_hasDerivAt hlogy
          ((hix.const_mul δ).sub (intervalIntegrable_const (c := γ)))
        rw [hxT, sub_self, intervalIntegral.integral_sub intervalIntegrable_const
          (hiy.const_mul β), intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul] at hfy
        rw [hyT, sub_self, intervalIntegral.integral_sub (hix.const_mul δ)
          intervalIntegrable_const, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul] at hfx
        simp only [sub_zero, smul_eq_mul] at hfy hfx
        constructor
        · field_simp [hT.ne', hδ.ne']; linarith
        · field_simp [hT.ne', hβ.ne']; linarith
      exact ⟨hH_const, havg⟩
    have hfish : ∀ ε : ℝ, 0 < ε → ε < α → γ / δ < (γ + ε) / δ ∧ (α - ε) / β < α / β :=
      fun ε hε _ => ⟨by field_simp [hδ.ne']; linarith, by field_simp [hβ.ne']; linarith⟩
    exact ⟨hmin, hdyn, hfish⟩
  · -- (2) Kermack–McKendrick SIR
    intro β γ hβ hγ R₀ S I R hSpos hSd hId hRd
    have hR0_pos : 0 < R₀ := div_pos hβ hγ
    have hpop : ∀ t : ℝ, 0 ≤ t → S t + I t + R t = S 0 + I 0 + R 0 := fun t ht =>
      eq_of_hasDerivAt_zero_Ici (fun τ hτ =>
        (((hSd τ hτ).add (hId τ hτ)).add (hRd τ hτ)).congr_deriv (by ring)) ht
    have hinv : ∀ t : ℝ, 0 ≤ t → sirInv β γ (S t) (I t) = sirInv β γ (S 0) (I 0) := fun t ht =>
      eq_of_hasDerivAt_zero_Ici (fun τ hτ => by
        have hSτ := (hSpos τ hτ).ne'
        have hl := ((hSd τ hτ).log hSτ).const_mul (γ / β)
        exact (((hSd τ hτ).add (hId τ hτ)).sub hl).congr_deriv (by field_simp [hβ.ne', hSτ]; ring)) ht
    have hthr : 0 < I 0 → (0 < β * S 0 * I 0 - γ * I 0 ↔ 1 < R₀ * S 0) := fun hI0 => by
      simp only [R₀]
      constructor <;> intro h
      · have h1 : γ < β * S 0 := by nlinarith
        rw [div_mul_eq_mul_div, one_lt_div hγ]; exact h1
      · rw [div_mul_eq_mul_div, one_lt_div hγ] at h; nlinarith
    have hpeak : 1 < R₀ * S 0 → ∀ t : ℝ, 0 ≤ t →
        I t ≤ S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ∧
        (I t = S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) ↔ S t = 1 / R₀) := by
      intro _hR0S0 t ht
      have hu : 0 < R₀ * S t := mul_pos hR0_pos (hSpos t ht)
      have hdiff : S 0 + I 0 - (γ / β) * (1 + Real.log (R₀ * S 0)) - I t =
          (γ / β) * (R₀ * S t - 1 - Real.log (R₀ * S t)) := by
        have hi := hinv t ht
        simp only [sirInv] at hi
        rw [Real.log_mul hR0_pos.ne' (hSpos t ht).ne',
            Real.log_mul hR0_pos.ne' (hSpos 0 le_rfl).ne']
        have hS0 : S t + I t = S 0 + I 0 + (γ / β) * (Real.log (S t) - Real.log (S 0)) := by linarith
        have hR0γ : (γ / β) * R₀ = 1 := by simp only [R₀]; field_simp [hβ.ne', hγ.ne']
        linear_combination -hS0 - S t * hR0γ
      have hgb_pos : 0 < γ / β := div_pos hγ hβ
      refine ⟨by nlinarith [sub_one_sub_log_nonneg hu], ?_⟩
      constructor
      · intro heq
        have h1 : R₀ * S t = 1 := (sub_one_sub_log_eq_zero_iff hu).mp (by nlinarith)
        field_simp [hR0_pos.ne'] at h1 ⊢; linarith
      · intro hSeq
        have h1 : R₀ * S t = 1 := by rw [hSeq]; field_simp [hR0_pos.ne']
        rw [h1, Real.log_one] at hdiff; linarith
    have hfinal : ∀ t : ℝ, 0 ≤ t → S t = S 0 * Real.exp (-R₀ * (R t - R 0)) := fun t ht => by
      let g : ℝ → ℝ := fun r => S r * Real.exp (R₀ * (R r - R 0))
      have hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ => by
        have he : HasDerivAt (fun r => Real.exp (R₀ * (R r - R 0)))
            (Real.exp (R₀ * (R τ - R 0)) * (R₀ * (γ * I τ))) τ :=
          ((((hRd τ hτ).sub_const (R 0)).const_mul R₀).exp)
        exact ((hSd τ hτ).mul he).congr_deriv (by
          simp only [R₀]; field_simp [hγ.ne']; ring)
      have heq := eq_of_hasDerivAt_zero_Ici hgd ht
      simp only [g, sub_self, mul_zero, Real.exp_zero, mul_one] at heq
      have hcan : Real.exp (R₀ * (R t - R 0)) * Real.exp (-R₀ * (R t - R 0)) = 1 := by
        rw [← Real.exp_add, show R₀ * (R t - R 0) + -R₀ * (R t - R 0) = 0 by ring, Real.exp_zero]
      have h1 : (S t * Real.exp (R₀ * (R t - R 0))) * Real.exp (-R₀ * (R t - R 0)) =
          S 0 * Real.exp (-R₀ * (R t - R 0)) :=
        congrArg (· * Real.exp (-R₀ * (R t - R 0))) heq
      rw [mul_assoc, hcan, mul_one] at h1
      exact h1
    exact ⟨hpop, hinv, hthr, hpeak, hfinal⟩
  · -- (3) SIS closed form & R₀ = 1 trichotomy
    intro β γ hβ hγ R₀ I hIpos hId
    have hR0_pos : 0 < R₀ := div_pos hβ hγ
    have hcf : R₀ ≠ 1 → ∀ t : ℝ, 0 ≤ t →
        I t = (R₀ - 1) / (R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t)) :=
      fun hne t ht => by
        let g : ℝ → ℝ := fun r => Real.exp ((β - γ) * r) * ((R₀ - 1) / I r - R₀)
        have hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ => by
          have hIτ := (hIpos τ hτ).ne'
          have he : HasDerivAt (fun r => Real.exp ((β - γ) * r))
              (Real.exp ((β - γ) * τ) * (β - γ)) τ := by
            simpa using ((hasDerivAt_id τ).const_mul (β - γ)).exp
          have hq : HasDerivAt (fun r => (R₀ - 1) / I r - R₀)
              ((R₀ - 1) * (-(β * (1 - I τ) * I τ - γ * I τ) / (I τ) ^ 2)) τ := by
            simpa [div_eq_mul_inv] using (((hId τ hτ).inv hIτ).const_mul (R₀ - 1)).sub_const R₀
          exact (he.mul hq).congr_deriv (by simp only [R₀]; field_simp [hγ.ne', hIτ]; ring)
        have heq := eq_of_hasDerivAt_zero_Ici hgd ht
        simp only [g, mul_zero, Real.exp_zero, one_mul] at heq
        have hcan : Real.exp (-(β - γ) * t) * Real.exp ((β - γ) * t) = 1 := by
          rw [← Real.exp_add, show -(β - γ) * t + (β - γ) * t = 0 by ring, Real.exp_zero]
        have hrat : (R₀ - 1) / I t =
            R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t) := by
          have h1 : Real.exp (-(β - γ) * t) * (Real.exp ((β - γ) * t) * ((R₀ - 1) / I t - R₀)) =
              Real.exp (-(β - γ) * t) * ((R₀ - 1) / I 0 - R₀) :=
            congrArg (Real.exp (-(β - γ) * t) * ·) heq
          rw [← mul_assoc, hcan, one_mul] at h1
          linarith
        have hden_ne : R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t) ≠ 0 := by
          rw [← hrat]
          exact div_ne_zero (sub_ne_zero.mpr hne) (hIpos t ht).ne'
        have hIt := (hIpos t ht).ne'
        have hmul : R₀ - 1 = I t * (R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t)) := by
          have := congrArg (I t * ·) hrat
          field_simp [hIt] at this
          linarith
        rw [eq_div_iff hden_ne]
        exact hmul.symm
    have hsub : R₀ < 1 → Tendsto I atTop (nhds 0) := fun hlt => by
      have hβγ : β - γ < 0 := by
        have := (div_lt_one hγ).mp hlt; linarith
      have h1R0_pos : 0 < 1 - R₀ := by linarith
      have hc_pos : 0 < (1 - R₀) / I 0 + R₀ := by positivity [hIpos 0 le_rfl]
      have hbot : Tendsto (fun t : ℝ => Real.exp ((γ - β) * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id)
      have hden : Tendsto (fun t : ℝ =>
          ((1 - R₀) / I 0 + R₀) * Real.exp ((γ - β) * t) - R₀) atTop atTop :=
        (hbot.const_mul_atTop hc_pos).atTop_add tendsto_const_nhds
      have hq : Tendsto (fun t : ℝ =>
          (1 - R₀) / (((1 - R₀) / I 0 + R₀) * Real.exp ((γ - β) * t) - R₀)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hden
      refine hq.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
      rw [hcf hlt.ne t ht]
      have hpos_e : Real.exp (-(β - γ) * t) = Real.exp ((γ - β) * t) := by congr 1; ring
      rw [hpos_e]
      have hden_eq : R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp ((γ - β) * t) =
          -(((1 - R₀) / I 0 + R₀) * Real.exp ((γ - β) * t) - R₀) := by ring
      rw [hden_eq, div_neg, ← neg_div, neg_sub]
    have hcrit : R₀ = 1 → (∀ t : ℝ, 0 ≤ t → I t = I 0 / (1 + β * I 0 * t)) ∧
        Tendsto I atTop (nhds 0) := fun heq1 => by
      have hβγ : β = γ := by rw [show R₀ = β / γ from rfl, div_eq_one_iff_eq hγ.ne'] at heq1; exact heq1
      have hsol : ∀ t : ℝ, 0 ≤ t → I t = I 0 / (1 + β * I 0 * t) := fun t ht => by
        let g : ℝ → ℝ := fun r => 1 / I r - β * r
        have hgd : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ => by
          have hIτ := (hIpos τ hτ).ne'
          have h1 : HasDerivAt (fun r => 1 / I r) (-(β * (1 - I τ) * I τ - γ * I τ) / (I τ) ^ 2) τ := by
            simpa [one_div] using (hId τ hτ).inv hIτ
          have h2 : HasDerivAt (fun r => β * r) β τ := by simpa using (hasDerivAt_id τ).const_mul β
          exact (h1.sub h2).congr_deriv (by rw [hβγ]; field_simp [hIτ]; ring)
        have heq := eq_of_hasDerivAt_zero_Ici hgd ht
        simp only [g, mul_zero, sub_zero] at heq
        have hI0 := (hIpos 0 le_rfl).ne'
        have hIt := (hIpos t ht).ne'
        have hprod_nn : 0 ≤ β * I 0 * t := mul_nonneg (mul_nonneg hβ.le (hIpos 0 le_rfl).le) ht
        have hden : 0 < 1 + β * I 0 * t := by linarith
        rw [eq_div_iff hden.ne']
        have hfrac : 1 / I t = (1 + β * I 0 * t) / I 0 := by
          have : 1 / I t = 1 / I 0 + β * t := by linarith
          rw [this]; field_simp [hI0]
        field_simp [hIt, hI0] at hfrac
        linarith
      have hden_top : Tendsto (fun t : ℝ => 1 + β * I 0 * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1
          (Tendsto.const_mul_atTop (mul_pos hβ (hIpos 0 le_rfl)) tendsto_id)
      have htend : Tendsto I atTop (nhds 0) :=
        (tendsto_const_nhds.div_atTop hden_top).congr'
          ((eventually_ge_atTop 0).mono fun t ht => (hsol t ht).symm)
      exact ⟨hsol, htend⟩
    have hsup : 1 < R₀ → Tendsto I atTop (nhds (1 - 1 / R₀)) := fun hgt => by
      have hβγ : 0 < β - γ := by have := (one_lt_div hγ).mp hgt; linarith
      have ht_exp : Tendsto (fun t : ℝ => Real.exp (-(β - γ) * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
      have hden : Tendsto (fun t : ℝ =>
          R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t)) atTop (nhds R₀) := by
        simpa using (ht_exp.const_mul ((R₀ - 1) / I 0 - R₀)).const_add R₀
      have hq : Tendsto (fun t : ℝ =>
          (R₀ - 1) / (R₀ + ((R₀ - 1) / I 0 - R₀) * Real.exp (-(β - γ) * t)))
          atTop (nhds ((R₀ - 1) / R₀)) :=
        tendsto_const_nhds.div hden hR0_pos.ne'
      have heq_lim : (R₀ - 1) / R₀ = 1 - 1 / R₀ := by field_simp [hR0_pos.ne']
      rw [heq_lim] at hq
      exact hq.congr' ((eventually_ge_atTop 0).mono fun t ht => (hcf hgt.ne' t ht).symm)
    exact ⟨hcf, hsub, hcrit, hsup⟩

/-! ### Section 4: Concrete Witnesses -/

/-- **Theorem 4 (`chaos_hopf_sir_d50_witness`)**:
1. Classic Lorenz `(σ, ρ, β) = (10, 28, 8/3)`: exact `div = -41/3 < 0`, exact Hopf threshold
   `ρ_H = 470/19 < 28`.
2. Supercritical Hopf `μ = 1, u₀ = 4` (`1 / (1 - (3/4) e^{-2t}) → 1`) and critical `μ = 0, u₀ = 1`
   (`1 / (1 + 2t)`).
3. Subcritical Hopf fold `μ = -1/4` (`u* = 1/2`) and rational hysteresis `μ = -3/16` (`1/4, 3/4`).
4. Lotka–Volterra Fishing Principle shift `(1, 2) → (3/2, 3/2)` at `(2, 1, 1, 1), ε = 1/2`.
5. SIR `R₀ = 2, S₀ = 1, I₀ = 0` peak `1 - (1 + log 2)/2 > 0` at `S = 1/2`, and SIS `R₀ = 2`
   endemic `1/2` (`1/(2 + 2 e^{-t})`) vs. critical `R₀ = 1` (`1/(4 + 2t)`). -/
theorem chaos_hopf_sir_d50_witness :
    -- (1) Classic Lorenz (10, 28, 8/3)
    (Matrix.trace (lorenzJac 10 28 (8 / 3) 0 0 0) = -(41 / 3 : ℝ) ∧
     (10 : ℝ) * (10 + 8 / 3 + 3) / (10 - 8 / 3 - 1) = 470 / 19 ∧
     (470 / 19 : ℝ) < 28) ∧
    -- (2) Supercritical & critical Hopf closed forms
    ((∀ t : ℝ, (1 : ℝ) / (1 + (1 / 4 - 1) * Real.exp (-2 * t)) =
       1 / (1 - (3 / 4 : ℝ) * Real.exp (-2 * t))) ∧
     Tendsto (fun t : ℝ => (1 : ℝ) / (1 - (3 / 4 : ℝ) * Real.exp (-2 * t))) atTop (nhds 1) ∧
     (∀ t : ℝ, (1 : ℝ) / (1 + 2 * 1 * t) = 1 / (1 + 2 * t))) ∧
    -- (3) Subcritical fold & exact rational hysteresis roots (1/4, 3/4)
    (2 * (1 / 2 : ℝ) * (-(1 / 4) + 1 / 2 - (1 / 2) ^ 2) = 0 ∧
     (1 - Real.sqrt (1 + 4 * (-(3 / 16 : ℝ)))) / 2 = 1 / 4 ∧
     (1 + Real.sqrt (1 + 4 * (-(3 / 16 : ℝ)))) / 2 = 3 / 4) ∧
    -- (4) Lotka–Volterra Fishing Principle shift
    ((1 : ℝ) / 1 < (1 + 1 / 2) / 1 ∧ (2 - 1 / 2 : ℝ) / 1 < 2 / 1) ∧
    -- (5) SIR peak > 0 at S = 1/2 & SIS R₀ = 2 vs R₀ = 1
    ((1 : ℝ) + 0 - (1 / 2) * (1 + Real.log (2 * 1)) = 1 - (1 + Real.log 2) / 2 ∧
     0 < 1 - (1 + Real.log 2) / 2 ∧
     (∀ t : ℝ, (2 - 1 : ℝ) / (2 + ((2 - 1) / (1 / 4) - 2) * Real.exp (-(2 - 1) * t)) =
       1 / (2 + 2 * Real.exp (-t))) ∧
     (∀ t : ℝ, (1 / 4 : ℝ) / (1 + 2 * (1 / 4) * t) = 1 / (4 + 2 * t))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by norm_num, by norm_num⟩
    simp [lorenzJac, Matrix.trace, Fin.sum_univ_three]; norm_num
  · refine ⟨fun t => by ring, ?_, fun t => by ring⟩
    have ht : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
    have hden : Tendsto (fun t : ℝ => 1 - (3 / 4 : ℝ) * Real.exp (-2 * t)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (ht.const_mul (3 / 4 : ℝ))
    simpa [one_div] using hden.inv₀ one_ne_zero
  · have hsq : Real.sqrt (1 + 4 * (-(3 / 16 : ℝ))) = 1 / 2 := by
      rw [show (1 : ℝ) + 4 * -(3 / 16) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    exact ⟨by norm_num, by rw [hsq]; norm_num, by rw [hsq]; norm_num⟩
  · norm_num
  · refine ⟨by field_simp; ring, ?_, fun t => by norm_num; ring, fun t => ?_⟩
    · have hlog2 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
        linarith
      linarith
    · field_simp; ring

end TheoryLab.NNSubRiemannian.D50
