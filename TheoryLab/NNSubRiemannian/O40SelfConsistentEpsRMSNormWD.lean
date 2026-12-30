import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps
import TheoryLab.NNSubRiemannian.O08AdamWRmsNormEquilibrium

/-!
# O40 (`O-5` | `E04 × E07 × O08`):
# Self-Consistent `ε > 0` RMSNorm Leakage, Weight-Decay Bifurcation & Coupled `AdamW` Dynamics

Closes `FRAMEWORK.md` **`O-5`**'s core open gap (*"open: self-consistent evolution of `ε > 0` leakage
along training"*), reusing `E04` (`rmsNormEps`, `rmsNormEpsLeakage`, `contDiff_rmsNormEps`,
`rotEqRadius`), `E07` (`normEqRadius`), and `O08` (`leakageAbsorbRadius`,
`adamw_radial_leakage_absorbing_ball`):

1. **Exact `RMSNorm_ε` Fréchet Derivative, Self-Adjointness & Pullback Splitting**
   (`rmsNormEps_fderiv_exact`, `rmsNormEps_fderiv_selfAdjoint`, `rmsNormEps_pullback_split`):
   - Exact closed form for ALL `v, h` (including `v = 0`):
     `D(RMSNorm_ε)(v)[h] = (√d / √(‖v‖² + dε)) • (h - (⟨v, h⟩ / (‖v‖² + dε)) • v)`;
   - Exact self-adjointness `⟨D(v)[h₁], h₂⟩ = ⟨h₁, D(v)[h₂]⟩`;
   - Exact radial/tangential splitting yielding the self-consistent leakage bound
     `|⟨v, D(v)[h]⟩| ≤ (d ε √d / (‖v‖² + d ε)^(3/2)) · ‖v‖ · |⟨v̂, h⟩| ≤ (|⟨v̂, h⟩| / √ε) · ‖v‖`
     (dimension-free `1/√ε` bound for ALL `v`, plus `O(ε / ‖v‖²)` quenching for large `‖v‖`).

2. **Tangential `RMSNorm_ε + SGDW` Exact Closed Recursion, `1/4 → 1/2` Exponent Shift & Chaos Cure**
   (`rmsnormEps_sgdw_tangential_step`, `rmsnormEps_sgdw_unique_eq_and_scaling`,
   `rmsnormEps_sgdw_global_contraction_and_chaos_cure`, `rmsnormEps_sgdw_local_stability`):
   - Exact 1D map `u_{n+1} = (1 - ηλ)² u_n + η² d b² / (u_n + dε)` (`u_n = ‖W_n‖²`);
   - Unique `u_* = (-γ + √(γ² + 4 u₀²))/2` (`γ = dε`, `u₀ = rotEqRadius η lam (d b²)²`) with exact
     two-sided crossover from `r_* = Θ((η/(λ))^{1/4})` (`γ ≤ u₀`) to `r_* = Θ(√(η/(ελ)))` (`u₀ ≤ γ`);
   - **Cures `E07`'s `ηλ = 1` period-2 chaos**: global geometric contraction for ALL `u₀ ≥ 0` whenever
     `(1 - q) u_* < (1 + q) γ` (in particular `K ≤ γ²` even at `ηλ = 1`, `q = 0`!), and strict local
     stability `|f'(u_*)| < 1` for ALL `0 < ηλ < 2` and ALL `ε > 0`!

3. **Exact `ε_c = (a₀ / λ)²` Origin-Collapse Bifurcation Under Self-Consistent Radial Feedback**
   (`rmsnormEps_radial_step_exact`, `rmsnormEps_origin_collapse_subcritical`,
   `rmsnormEps_origin_collapse_critical`, `rmsnormEps_radial_supercritical_convergence`):
   - For linear radial feedback `h = a₀ • W` (`a(r) = a₀ r, b = 0`), exact 1D recursion `r_{n+1} = ((1 - ηλ) + η a₀ γ √d / (r_n² + γ)^{3/2}) r_n`;
   - Exact dimension-free threshold `ε_c = (a₀ / λ)²`:
     - `ε > ε_c`: global geometric collapse `r_n ≤ μ^n r₀ → 0` (`μ < 1`);
     - `ε = ε_c`: strict monotone collapse `r_n → 0`;
     - `ε < ε_c`: unique positive equilibrium `r_* = √(d ((ε a₀ / λ)^{2/3} - ε))` with global
       monotone convergence from ALL `r₀ > 0` whenever `η (λ + 2 a₀ / √ε) ≤ 1`.

4. **Mixed Radial+Tangential Self-Consistent Absorbing Annulus & Effective-LR Lock**
   (`rmsnormEps_sgdw_self_consistent_annulus`):
   - Discharges `O08.adamw_radial_leakage_absorbing_ball` self-consistently without prescribing `δ`,
     locking `‖W_n‖ ∈ [r_lo, r_hi]`, actual leakage `α_ε(W_n) ≤ dε / (r_lo² + dε)`, and effective LR
     `η_eff(W_n) ∈ [η √d / √(r_hi² + dε), η √d / √(r_lo² + dε)]`.

5. **Coupled `AdamW + RMSNorm_ε` Double-`ε` Equilibrium, Regime Cap & Invariant Trap**
   (`adamw_rmsnormEps_double_eps_equilibrium`, `adamw_rmsnormEps_coupled_invariant_trap`,
   `rmsprop_zero_eps_adam_step1_cancel`):
   - Unique positive equilibrium `(u_*, v_*)` for ALL `ε_n, ε_a > 0`;
   - When `b ≤ ε_a √ε_n`, `AdamW` is **permanently stuck in the SGDW regime** (`√v_* < ε_a` for ALL `r ≥ 0`);
   - At `ε_a = 0`, exact `RMSProp` cancellation recovers `u_* = (normEqRadius η lam 1)²`.

6. **Concrete Quantitative Witness (`o40_self_consistent_eps_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian.O40

/-! ### 1. Exact `RMSNorm_ε` Fréchet Derivative, Self-Adjointness & Pullback Splitting -/

/-- Closed-form action of `D(RMSNorm_ε)(v)` on any tangent vector `h`. -/
noncomputable def rmsNormEpsDeriv {d : ℕ} (ε : ℝ) (v h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let s := inner ℝ v v + (d : ℝ) * ε
  (Real.sqrt (d : ℝ) / Real.sqrt s) • (h - (inner ℝ v h / s) • v)

/-- Exact Fréchet derivative of `rmsNormEps ε` in every direction `h` (including `v = 0`). -/
theorem rmsNormEps_fderiv_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v h = rmsNormEpsDeriv ε v h := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := inner ℝ v v + (d : ℝ) * ε
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ inner ℝ v v := real_inner_self_nonneg
    nlinarith
  have hdiff : DifferentiableAt ℝ (rmsNormEps (d := d) ε) v :=
    (contDiff_rmsNormEps hd hε).contDiffAt.differentiableAt (by norm_num)
  have hd1 : HasDerivAt (fun t : ℝ => rmsNormEps ε (v + t • h))
      (fderiv ℝ (rmsNormEps ε) v h) 0 := by
    have hpath : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
      simpa only [one_smul, zero_add] using
        (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
    have hcomp : HasFDerivAt (rmsNormEps ε) (fderiv ℝ (rmsNormEps ε) v) (v + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 hpath
  have hd2 : HasDerivAt (fun t : ℝ => rmsNormEps ε (v + t • h))
      (rmsNormEpsDeriv ε v h) 0 := by
    have hfun : (fun t : ℝ => rmsNormEps ε (v + t • h)) =
        fun t : ℝ =>
          (Real.sqrt (d : ℝ) /
            Real.sqrt (inner ℝ v v + 2 * inner ℝ v h * t + inner ℝ h h * t ^ 2 + (d : ℝ) * ε)) •
            (v + t • h) := by
      funext t
      unfold rmsNormEps
      congr 3
      have hcomm : inner ℝ h v = inner ℝ v h := real_inner_comm _ _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hcomm]
      ring
    rw [hfun]
    have hpoly : HasDerivAt
        (fun t : ℝ => inner ℝ v v + 2 * inner ℝ v h * t + inner ℝ h h * t ^ 2 + (d : ℝ) * ε)
        (2 * inner ℝ v h) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => inner ℝ v v + 2 * inner ℝ v h * t)
          (2 * inner ℝ v h) 0 := by
        simpa only [zero_add, mul_one] using
          (hasDerivAt_const (0 : ℝ) (inner ℝ v v)).add
            ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ v h))
      have h2 : HasDerivAt (fun t : ℝ => inner ℝ h h * t ^ 2) 0 0 := by
        simpa only [mul_zero, pow_one, Nat.add_one_sub_one, Nat.cast_ofNat, zero_mul] using
          (hasDerivAt_pow 2 (0 : ℝ)).const_mul (inner ℝ h h)
      simpa only [add_zero] using (h1.add h2).add_const ((d : ℝ) * ε)
    have hval0 : inner ℝ v v + 2 * inner ℝ v h * (0 : ℝ) + inner ℝ h h * (0 : ℝ) ^ 2 + (d : ℝ) * ε = s := by
      dsimp only [s]; ring
    have hrt : HasDerivAt
        (fun t : ℝ =>
          Real.sqrt (inner ℝ v v + 2 * inner ℝ v h * t + inner ℝ h h * t ^ 2 + (d : ℝ) * ε))
        ((2 * inner ℝ v h) / (2 * Real.sqrt s)) 0 := by
      simpa only [hval0] using hpoly.sqrt (by rw [hval0]; exact hs_pos.ne')
    have hcoef : HasDerivAt
        (fun t : ℝ =>
          Real.sqrt (d : ℝ) /
            Real.sqrt (inner ℝ v v + 2 * inner ℝ v h * t + inner ℝ h h * t ^ 2 + (d : ℝ) * ε))
        (-(Real.sqrt (d : ℝ) * inner ℝ v h / (s * Real.sqrt s))) 0 := by
      have hc := (hasDerivAt_const (0 : ℝ) (Real.sqrt (d : ℝ))).div hrt
        (by rw [hval0]; exact (Real.sqrt_pos.mpr hs_pos).ne')
      refine hc.congr_deriv ?_
      rw [hval0]
      have hrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have hsq_rt : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
      field_simp [hrt_ne, hs_pos.ne']
      rw [hsq_rt]; ring
    have hvec : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
      simpa only [one_smul, zero_add] using
        (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
    have hprod := hcoef.smul hvec
    refine hprod.congr_deriv ?_
    unfold rmsNormEpsDeriv
    rw [hval0]
    simp only [zero_smul, add_zero, smul_sub, smul_smul]
    have heq1 : Real.sqrt (d : ℝ) / Real.sqrt s * (inner ℝ v h / s) =
        Real.sqrt (d : ℝ) * inner ℝ v h / (s * Real.sqrt s) := by
      have hrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hrt_ne, hs_pos.ne']
    rw [neg_smul, heq1]
    abel
  exact hd1.unique hd2

/-- `D(RMSNorm_ε)(v)` is exact self-adjoint for ALL `v, h₁, h₂`. -/
theorem rmsNormEps_fderiv_selfAdjoint {d : ℕ} (ε : ℝ)
    (v h₁ h₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rmsNormEpsDeriv ε v h₁) h₂ = inner ℝ h₁ (rmsNormEpsDeriv ε v h₂) := by
  unfold rmsNormEpsDeriv
  have h1 : inner ℝ h₁ v = inner ℝ v h₁ := real_inner_comm _ _
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    RCLike.conj_to_real, h1]
  ring

/-- **O40 Theorem 1 (Exact Pullback Splitting & Self-Consistent Dimension-Free `1/√ε` Leakage)**:
For ANY `d > 0`, `ε > 0`, `v ≠ 0`, and downstream gradient `h`, let `r = ‖v‖`, `γ = d ε`,
`s = r² + γ`, `α = rmsNormEpsLeakage ε v = γ / s`, `v̂ = r⁻¹ • v`, `a = ⟨v̂, h⟩`,
`hPerp = h - a • v̂`, and pullback gradient `g = rmsNormEpsDeriv ε v h`:
1. Exact radial inner product `⟨v, g⟩ = α * (√d / √s) * r * a`;
2. Exact squared norm `‖g‖² = (d / s) * (‖hPerp‖² + α² * a²)`;
3. Exact universal dimension-free self-consistent leakage bound `|⟨v, g⟩| ≤ (|a| / √ε) * r`,
   plus large-norm `O(ε / r²)` quenching `|⟨v, g⟩| ≤ (d ε √d * |a|) / r²`. -/
theorem rmsNormEps_pullback_split {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (h : EuclideanSpace ℝ (Fin d)) :
    let r := ‖v‖
    let γ := (d : ℝ) * ε
    let s := r ^ 2 + γ
    let α := rmsNormEpsLeakage ε v
    let vHat := r⁻¹ • v
    let a := inner ℝ vHat h
    let hPerp := h - a • vHat
    let g := rmsNormEpsDeriv ε v h
    (inner ℝ v g = α * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a) ∧
    (‖g‖ ^ 2 = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2)) ∧
    (|inner ℝ v g| ≤ (|a| / Real.sqrt ε) * r) ∧
    (|inner ℝ v g| ≤ (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2) := by
  intro r γ s α vHat a hPerp g
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ_pos : 0 < γ := mul_pos hd_pos hε
  have hr_pos : 0 < r := norm_pos_iff.mpr hv
  have hs_pos : 0 < s := by positivity
  have hvv : inner ℝ v v = r ^ 2 := real_inner_self_eq_norm_sq v
  have hvh : inner ℝ v h = r * a := by
    dsimp only [a, vHat]
    rw [inner_smul_left, RCLike.conj_to_real]
    field_simp [hr_pos.ne']
  have hα_eq : α = γ / s := by
    dsimp only [α, rmsNormEpsLeakage, s, γ]; rw [hvv]
  have hrad : inner ℝ v g = α * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a := by
    dsimp only [g, rmsNormEpsDeriv]
    rw [hvv, hα_eq, inner_smul_right, inner_sub_right, inner_smul_right, hvv, hvh]
    change (Real.sqrt (d : ℝ) / Real.sqrt s) * (r * a - (r * a / s) * r ^ 2) =
      (γ / s) * (Real.sqrt (d : ℝ) / Real.sqrt s) * r * a
    have hγs : s - r ^ 2 = γ := by dsimp only [s]; ring
    field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    nlinarith [hγs]
  have hvHat_norm : inner ℝ vHat vHat = 1 := by
    dsimp only [vHat]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hvv]
    field_simp [hr_pos.ne']
  have hperp_sq : ‖hPerp‖ ^ 2 = ‖h‖ ^ 2 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq hPerp]
    dsimp only [hPerp]
    have hc : inner ℝ h vHat = a := real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hvHat_norm, hc, real_inner_self_eq_norm_sq]
    have ha_eq : inner ℝ vHat h = a := rfl
    rw [ha_eq]; ring
  have hgnorm : ‖g‖ ^ 2 = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2) := by
    rw [← real_inner_self_eq_norm_sq g]
    dsimp only [g, rmsNormEpsDeriv]
    rw [show inner ℝ v v + (d : ℝ) * ε = s from by dsimp only [s, γ]; rw [hvv]]
    have hc : inner ℝ h v = inner ℝ v h := real_inner_comm _ _
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      RCLike.conj_to_real, hvv, hc, hvh, real_inner_self_eq_norm_sq]
    rw [hperp_sq, hα_eq]
    have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hγs : s - r ^ 2 = γ := by dsimp only [s]; ring
    field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    rw [hsqd, hsqs]
    rw [show γ = s - r ^ 2 by linarith]
    ring
  have hcoeff_nn : 0 ≤ α * (Real.sqrt (d : ℝ) / Real.sqrt s) := by
    rw [hα_eq]; positivity
  have habs_rad : |inner ℝ v g| = (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r * |a| := by
    rw [hrad, hα_eq]
    have hfac_eq : γ / s * (Real.sqrt (d : ℝ) / Real.sqrt s) * r =
        (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r := by
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    rw [hfac_eq, abs_mul, abs_of_nonneg (by positivity)]
  have hbound_univ : |inner ℝ v g| ≤ (|a| / Real.sqrt ε) * r := by
    rw [habs_rad]
    have hden_ge : γ * Real.sqrt γ ≤ s * Real.sqrt s :=
      mul_le_mul (by dsimp only [s]; linarith [sq_nonneg r])
        (Real.sqrt_le_sqrt (by dsimp only [s]; linarith [sq_nonneg r]))
        (Real.sqrt_nonneg γ) hs_pos.le
    have hfrac : γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s) ≤ 1 / Real.sqrt ε := by
      calc γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)
          ≤ γ * Real.sqrt (d : ℝ) / (γ * Real.sqrt γ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = Real.sqrt (d : ℝ) / Real.sqrt γ := by
            field_simp [hγ_pos.ne', (Real.sqrt_pos.mpr hγ_pos).ne']
        _ = 1 / Real.sqrt ε := by
            dsimp only [γ]; rw [Real.sqrt_mul hd_pos.le]
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hε).ne']
    calc (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r * |a|
        ≤ (1 / Real.sqrt ε) * r * |a| := by
          gcongr
      _ = (|a| / Real.sqrt ε) * r := by ring
  have hbound_large : |inner ℝ v g| ≤ (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2 := by
    rw [habs_rad]
    have hden_ge : r ^ 3 ≤ s * Real.sqrt s := by
      have hs_ge : r ^ 2 ≤ s := by dsimp only [s]; linarith
      have hrt_ge : r ≤ Real.sqrt s := by
        simpa [Real.sqrt_sq hr_pos.le] using Real.sqrt_le_sqrt hs_ge
      nlinarith [sq_nonneg r]
    calc (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r * |a|
        ≤ (γ * Real.sqrt (d : ℝ) / r ^ 3) * r * |a| := by
          gcongr
      _ = (γ * Real.sqrt (d : ℝ) * |a|) / r ^ 2 := by
          field_simp [hr_pos.ne']
  exact ⟨hrad, hgnorm, hbound_univ, hbound_large⟩

/-! ### 2. Tangential `RMSNorm_ε + SGDW`: Exact Recursion, `1/4 → 1/2` Shift & Chaos Cure -/

/-- Exact 1D tangential `RMSNorm_ε + SGDW` squared-norm step map
`f(u) = q u + K / (u + γ)`. -/
noncomputable def epsSgdwMap (q K γ u : ℝ) : ℝ :=
  q * u + K / (u + γ)

/-- Unique positive fixed point `u_* = (-γ + √(γ² + 4 u₀²)) / 2` of `u (u + γ) = u₀²`. -/
noncomputable def epsSgdwEqSq (γ u₀ : ℝ) : ℝ :=
  (-γ + Real.sqrt (γ ^ 2 + 4 * u₀ ^ 2)) / 2

/-- Exact discrete step identity for `‖W_{n+1}‖²` under tangential `RMSNorm_ε + SGDW`. -/
theorem rmsnormEps_sgdw_tangential_step {d : ℕ} {ε η lam b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (W h : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W h = 0) (hb : ‖h‖ = b) :
    let g := rmsNormEpsDeriv ε W h
    let W' := (1 - η * lam) • W + η • g
    ‖W'‖ ^ 2 = epsSgdwMap ((1 - η * lam) ^ 2) (η ^ 2 * (d : ℝ) * b ^ 2) ((d : ℝ) * ε) (‖W‖ ^ 2) := by
  intro g W'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := ‖W‖ ^ 2 + (d : ℝ) * ε
  have hs_pos : 0 < s := by positivity
  have hvv : inner ℝ W W = ‖W‖ ^ 2 := real_inner_self_eq_norm_sq W
  have hg_eq : g = (Real.sqrt (d : ℝ) / Real.sqrt s) • h := by
    dsimp only [g, rmsNormEpsDeriv]
    rw [hvv, horth, zero_div, zero_smul, sub_zero]
  have hWg : inner ℝ W g = 0 := by
    rw [hg_eq, inner_smul_right, horth, mul_zero]
  have hg_sq : ‖g‖ ^ 2 = (d : ℝ) * b ^ 2 / s := by
    rw [hg_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt hs_pos.le, hb]
    ring
  rw [← real_inner_self_eq_norm_sq W']
  dsimp only [W', epsSgdwMap]
  have hc : inner ℝ g W = 0 := by rw [real_inner_comm]; exact hWg
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hWg, hc, real_inner_self_eq_norm_sq]
  rw [hg_sq]
  dsimp only [s]
  ring

/-- **O40 Theorem 2a (Unique `RMSNorm_ε + SGDW` Equilibrium, `1/4 → 1/2` Exponent Shift & LR Cap)**:
For ALL `η, λ, b, ε > 0`, `η λ < 2`, `d > 0`, set `γ = d ε`, `q = (1 - η λ)²`, `K = η² d b²`,
`u₀ = (rotEqRadius η lam (d b²))² = √(η d b² / (λ (2 - η λ)))`, and `u_* = epsSgdwEqSq γ u₀`:
1. `u_*` is the **unique** positive fixed point of `epsSgdwMap q K γ`, and satisfies `u_* (u_* + γ) = u₀²`;
2. Strict shrinkage `0 < u_* < u₀`, `u_* < u₀² / γ`, and equilibrium effective-LR cap
   `η √d / √(u_* + γ) < η / √ε`;
3. Two-sided exponent-shift sandwich:
   - Small-`ε` (`γ ≤ u₀`): `u₀ / 2 ≤ u_* < u₀` (`r_* = Θ((η d b² / λ)^{1/4})`, recovering `E04/E07`);
   - Large-`ε` (`u₀ ≤ γ`): `u₀² / (2 γ) ≤ u_* < u₀² / γ` (`r_* = Θ(√(η b² / (ε λ)))`). -/
theorem rmsnormEps_sgdw_unique_eq_and_scaling {d : ℕ} {η lam b ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hε : 0 < ε) :
    let γ := (d : ℝ) * ε
    let q := (1 - η * lam) ^ 2
    let K := η ^ 2 * (d : ℝ) * b ^ 2
    let u₀ := rotEqRadius η lam ((d : ℝ) * b ^ 2) ^ 2
    let uStar := epsSgdwEqSq γ u₀
    (0 < uStar ∧ uStar * (uStar + γ) = u₀ ^ 2) ∧
    (∃! u : ℝ, 0 < u ∧ epsSgdwMap q K γ u = u) ∧
    (uStar < u₀ ∧ uStar < u₀ ^ 2 / γ ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ) < η / Real.sqrt ε) ∧
    (γ ≤ u₀ → u₀ / 2 ≤ uStar) ∧
    (u₀ ≤ γ → u₀ ^ 2 / (2 * γ) ≤ uStar) := by
  intro γ q K u₀ uStar
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ_pos : 0 < γ := mul_pos hd_pos hε
  have h2m_pos : 0 < 2 - η * lam := by linarith
  have hu₀_sq : u₀ ^ 2 = η * (d : ℝ) * b ^ 2 / (lam * (2 - η * lam)) := by
    dsimp only [u₀, rotEqRadius]
    have hnn : 0 ≤ η * ((d : ℝ) * b ^ 2) / (lam * (2 - η * lam)) := by positivity
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hnn]
    ring
  have hu₀_pos : 0 < u₀ := by
    dsimp only [u₀, rotEqRadius]
    have hpos : 0 < η * ((d : ℝ) * b ^ 2) / (lam * (2 - η * lam)) := by positivity
    exact sq_pos_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hpos))
  have h1mq_eq : 1 - q = η * lam * (2 - η * lam) := by dsimp only [q]; ring
  have h1mq_pos : 0 < 1 - q := by rw [h1mq_eq]; positivity
  have hK_eq : K = (1 - q) * u₀ ^ 2 := by
    rw [h1mq_eq, hu₀_sq]; dsimp only [K]
    field_simp [(mul_pos hlam h2m_pos).ne']
  have hdisc_pos : 0 < γ ^ 2 + 4 * u₀ ^ 2 := by positivity
  have hsqrt_gt : γ < Real.sqrt (γ ^ 2 + 4 * u₀ ^ 2) := by
    have : Real.sqrt (γ ^ 2) < Real.sqrt (γ ^ 2 + 4 * u₀ ^ 2) :=
      Real.sqrt_lt_sqrt (sq_nonneg γ) (by nlinarith [sq_pos_of_pos hu₀_pos])
    rwa [Real.sqrt_sq hγ_pos.le] at this
  have huStar_pos : 0 < uStar := by dsimp only [uStar, epsSgdwEqSq]; linarith
  have huStar_quad : uStar * (uStar + γ) = u₀ ^ 2 := by
    dsimp only [uStar, epsSgdwEqSq]
    have hsq := Real.sq_sqrt hdisc_pos.le
    nlinarith [hsq]
  have hfix_iff : ∀ u : ℝ, 0 < u → (epsSgdwMap q K γ u = u ↔ u * (u + γ) = u₀ ^ 2) := by
    intro u hu
    have hden : 0 < u + γ := by linarith
    unfold epsSgdwMap
    rw [hK_eq]
    constructor <;> intro h
    · have h1 : (1 - q) * u = (1 - q) * u₀ ^ 2 / (u + γ) := by linarith
      have h2 : (1 - q) * (u * (u + γ)) = (1 - q) * u₀ ^ 2 := by
        have := congrArg (fun x => x * (u + γ)) h1
        dsimp only at this
        rw [div_mul_cancel₀ _ hden.ne'] at this; linarith
      exact mul_left_cancel₀ h1mq_pos.ne' h2
    · have h1 : (1 - q) * u₀ ^ 2 / (u + γ) = (1 - q) * u := by
        rw [← h]; field_simp [hden.ne']
      linarith
  have huniq : ∃! u : ℝ, 0 < u ∧ epsSgdwMap q K γ u = u := by
    refine ⟨uStar, ⟨huStar_pos, (hfix_iff uStar huStar_pos).mpr huStar_quad⟩, ?_⟩
    rintro u ⟨hu_pos, hufix⟩
    have hq := (hfix_iff u hu_pos).mp hufix
    have hfac : (u - uStar) * (u + uStar + γ) = 0 := by linarith
    have : u + uStar + γ ≠ 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right this]
  have huStar_lt_u₀ : uStar < u₀ := by nlinarith [huStar_quad, huStar_pos, hγ_pos]
  have huStar_lt_ratio : uStar < u₀ ^ 2 / γ := by
    rw [lt_div_iff₀ hγ_pos]; nlinarith [huStar_quad, sq_pos_of_pos huStar_pos]
  have hlr_cap : η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ) < η / Real.sqrt ε := by
    have hrt_lt : Real.sqrt γ < Real.sqrt (uStar + γ) :=
      Real.sqrt_lt_sqrt hγ_pos.le (by linarith)
    calc η * Real.sqrt (d : ℝ) / Real.sqrt (uStar + γ)
        < η * Real.sqrt (d : ℝ) / Real.sqrt γ :=
          div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr hγ_pos) hrt_lt
      _ = η / Real.sqrt ε := by
          dsimp only [γ]; rw [Real.sqrt_mul hd_pos.le]
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hε).ne']
  have hsmall : γ ≤ u₀ → u₀ / 2 ≤ uStar := fun hle => by
    dsimp only [uStar, epsSgdwEqSq]
    have hsq_le : (γ + u₀) ^ 2 ≤ γ ^ 2 + 4 * u₀ ^ 2 := by nlinarith
    have hrt_ge : γ + u₀ ≤ Real.sqrt (γ ^ 2 + 4 * u₀ ^ 2) := by
      simpa [Real.sqrt_sq (by linarith : 0 ≤ γ + u₀)] using Real.sqrt_le_sqrt hsq_le
    linarith
  have hlarge : u₀ ≤ γ → u₀ ^ 2 / (2 * γ) ≤ uStar := fun hle => by
    dsimp only [uStar, epsSgdwEqSq]
    have hsq_le : (γ + u₀ ^ 2 / γ) ^ 2 ≤ γ ^ 2 + 4 * u₀ ^ 2 := by
      have hu2 : u₀ ^ 2 ≤ γ ^ 2 := by nlinarith [hu₀_pos]
      have hu4 : u₀ ^ 4 ≤ u₀ ^ 2 * γ ^ 2 := by nlinarith [sq_nonneg u₀]
      field_simp [hγ_pos.ne']
      nlinarith [hu4]
    have hrt_ge : γ + u₀ ^ 2 / γ ≤ Real.sqrt (γ ^ 2 + 4 * u₀ ^ 2) := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ γ + u₀ ^ 2 / γ)] using Real.sqrt_le_sqrt hsq_le
    have hdiv_eq : u₀ ^ 2 / (2 * γ) = (u₀ ^ 2 / γ) / 2 := by ring
    linarith
  exact ⟨⟨huStar_pos, huStar_quad⟩, huniq, ⟨huStar_lt_u₀, huStar_lt_ratio, hlr_cap⟩, hsmall, hlarge⟩

/-- **O40 Theorem 2b (Global Geometric Contraction & Cure of `E07`'s `η λ = 1` Period-2 Chaos)**:
For ANY `q ≥ 0` (`q < 1`), `K > 0`, `γ > 0`, and unique fixed point `u_* > 0`:
1. Exact algebraic factorization `f(u) - u_* = (u - u_*) * (q - (1 - q) u_* / (u + γ))` for all `u ≥ 0`;
2. Whenever **`(1 - q) u_* < (1 + q) γ`** (satisfied in particular whenever `K ≤ γ²`, INCLUDING at
   `q = 0`, i.e., `η λ = 1`, where `E07` had period-2 oscillation `2, 1/2, 2, ...`!),
   `ρ = max q ((1 - q) u_* / γ - q) < 1` and `|f^[n](u₀) - u_*| ≤ ρ^n |u₀ - u_*|` for ALL `u₀ ≥ 0`;
3. **Unconditional local asymptotic stability**: for ALL `0 ≤ q < 1` and ALL `γ > 0, K > 0`,
   `|f'(u_*)| < 1` strictly (unlike `ε = 0` at `η λ = 1` where `|f'(u_*)| = 1`)! -/
theorem rmsnormEps_sgdw_global_contraction_and_chaos_cure {q K γ uStar : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 < K) (hγ : 0 < γ)
    (huStar_pos : 0 < uStar) (hfix : epsSgdwMap q K γ uStar = uStar) :
    let ρ := max q ((1 - q) * uStar / γ - q)
    (∀ u : ℝ, 0 ≤ u →
      epsSgdwMap q K γ u - uStar = (u - uStar) * (q - (1 - q) * uStar / (u + γ))) ∧
    ((1 - q) * uStar < (1 + q) * γ →
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
        |(epsSgdwMap q K γ)^[n] u₀ - uStar| ≤ ρ ^ n * |u₀ - uStar|)) ∧
    (HasDerivAt (epsSgdwMap q K γ) (q - (1 - q) * uStar / (uStar + γ)) uStar ∧
      |q - (1 - q) * uStar / (uStar + γ)| < 1) := by
  intro ρ
  have h1mq_pos : 0 < 1 - q := by linarith
  have hs_pos : 0 < uStar + γ := by linarith
  have hK_eq : K = (1 - q) * uStar * (uStar + γ) := by
    unfold epsSgdwMap at hfix
    have h1 : K / (uStar + γ) = (1 - q) * uStar := by linarith
    exact (div_eq_iff hs_pos.ne').mp h1
  have hfac : ∀ u : ℝ, 0 ≤ u →
      epsSgdwMap q K γ u - uStar = (u - uStar) * (q - (1 - q) * uStar / (u + γ)) := by
    intro u hu
    have hden : 0 < u + γ := by linarith
    unfold epsSgdwMap
    rw [hK_eq]
    field_simp [hden.ne']
    ring
  have hglobal : (1 - q) * uStar < (1 + q) * γ →
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
        |(epsSgdwMap q K γ)^[n] u₀ - uStar| ≤ ρ ^ n * |u₀ - uStar|) := by
    intro hcond
    have hρ_nn : 0 ≤ ρ := le_trans hq0 (le_max_left _ _)
    have hρ_lt : ρ < 1 := by
      refine max_lt hq1 ?_
      have hdiv : (1 - q) * uStar / γ < 1 + q := (div_lt_iff₀ hγ).mpr hcond
      linarith
    have hstep_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ epsSgdwMap q K γ u := fun u hu => by
      unfold epsSgdwMap; positivity
    have hstep_contr : ∀ u : ℝ, 0 ≤ u →
        |epsSgdwMap q K γ u - uStar| ≤ ρ * |u - uStar| := fun u hu => by
      rw [hfac u hu, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hpos : 0 < (1 - q) * uStar / (u + γ) := by positivity
      have hle : (1 - q) * uStar / (u + γ) ≤ (1 - q) * uStar / γ :=
        div_le_div_of_nonneg_left (by positivity) hγ (by linarith)
      rw [abs_le]
      exact ⟨by linarith [le_max_right q ((1 - q) * uStar / γ - q)],
        by linarith [le_max_left q ((1 - q) * uStar / γ - q)]⟩
    refine ⟨hρ_nn, hρ_lt, fun u₀ hu₀ n => ?_⟩
    have hnn_iter : ∀ k : ℕ, 0 ≤ (epsSgdwMap q K γ)^[k] u₀ := fun k => by
      induction k with
      | zero => exact hu₀
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_nn _ ih
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep_contr _ (hnn_iter n)).trans (mul_le_mul_of_nonneg_left ih hρ_nn)
  have hderiv : HasDerivAt (epsSgdwMap q K γ) (q - (1 - q) * uStar / (uStar + γ)) uStar := by
    unfold epsSgdwMap
    have h1 : HasDerivAt (fun u : ℝ => q * u) q uStar := by
      simpa only [mul_one] using (hasDerivAt_id uStar).const_mul q
    have hden : HasDerivAt (fun u : ℝ => u + γ) 1 uStar :=
      (hasDerivAt_id uStar).add_const γ
    have h2 : HasDerivAt (fun u : ℝ => K / (u + γ)) (-K / (uStar + γ) ^ 2) uStar := by
      have hc := (hasDerivAt_const uStar K).div hden hs_pos.ne'
      refine hc.congr_deriv ?_; ring
    refine (h1.add h2).congr_deriv ?_
    rw [hK_eq]
    field_simp [hs_pos.ne']
    ring
  have hderiv_lt : |q - (1 - q) * uStar / (uStar + γ)| < 1 := by
    have hpos : 0 < (1 - q) * uStar / (uStar + γ) := by positivity
    have hlt : (1 - q) * uStar / (uStar + γ) < 1 - q := by
      rw [div_lt_iff₀ hs_pos]; nlinarith [h1mq_pos, hγ]
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hfac, hglobal, hderiv, hderiv_lt⟩

/-! ### 3. Exact `ε_c = (a₀ / λ)²` Origin-Collapse Bifurcation Under Radial Leakage -/

/-- Exact 1D radial map for `RMSNorm_ε + SGDW` under linear radial feedback `h = a₀ • W`
(`a(r) = a₀ r, b = 0`): `f(r) = ((1 - ηλ) + η a₀ (dε) √d / ((r² + dε) √(r² + dε))) * r`. -/
noncomputable def epsRadialMap (d : ℕ) (η lam a₀ ε r : ℝ) : ℝ :=
  let γ := (d : ℝ) * ε
  let s := r ^ 2 + γ
  ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r

/-- Exact norm-step reduction for linear radial feedback `h = a₀ • W` (all `W ∈ ℝ^d`, incl. `W = 0`).
(Note: constant-norm `h = a₀ • Ŵ` lacks the trailing factor of `‖W‖` and yields a different map
without the `ε_c = (a₀ / λ)²` collapse bifurcation.) -/
theorem rmsnormEps_radial_step_exact {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (h1m : 0 ≤ 1 - η * lam) (hη : 0 ≤ η) (ha₀ : 0 ≤ a₀)
    (W : EuclideanSpace ℝ (Fin d)) :
    let h := a₀ • W
    let W' := (1 - η * lam) • W + η • rmsNormEpsDeriv ε W h
    ‖W'‖ = epsRadialMap d η lam a₀ ε ‖W‖ := by
  intro h W'
  by_cases hW : W = 0
  · subst hW
    simp [W', h, rmsNormEpsDeriv, epsRadialMap]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    set γ := (d : ℝ) * ε
    set s := ‖W‖ ^ 2 + γ
    have hs_pos : 0 < s := by positivity
    have hvv : inner ℝ W W = ‖W‖ ^ 2 := real_inner_self_eq_norm_sq W
    have hg : rmsNormEpsDeriv ε W h =
        (a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) • W := by
      unfold rmsNormEpsDeriv
      dsimp only [h]
      have hvh : inner ℝ W (a₀ • W) = a₀ * ‖W‖ ^ 2 := by
        rw [inner_smul_right, hvv]
      rw [hvv, hvh, ← sub_smul, smul_smul]
      congr 1
      have hγs : s - ‖W‖ ^ 2 = γ := by dsimp only [s]; ring
      change Real.sqrt (d : ℝ) / Real.sqrt s * (a₀ - a₀ * ‖W‖ ^ 2 / s) =
        a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
      rw [← hγs]; ring
    have hW'_eq : W' =
        ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) • W := by
      dsimp only [W']; rw [hg, smul_smul, ← add_smul]; congr 1; ring
    have hcoeff_nn : 0 ≤ (1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s) := by
      positivity
    rw [hW'_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff_nn]
    rfl

private lemma radial_coeff_le_inv_sqrt {d : ℕ} {ε r : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ((d : ℝ) * ε) * Real.sqrt (d : ℝ) / ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε)) ≤
      1 / Real.sqrt ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set γ := (d : ℝ) * ε
  have hγ_pos : 0 < γ := mul_pos hd_pos hε
  have hs_ge : γ ≤ r ^ 2 + γ := by linarith [sq_nonneg r]
  have hden : γ * Real.sqrt γ ≤ (r ^ 2 + γ) * Real.sqrt (r ^ 2 + γ) :=
    mul_le_mul hs_ge (Real.sqrt_le_sqrt hs_ge) (Real.sqrt_nonneg γ) (by linarith)
  calc γ * Real.sqrt (d : ℝ) / ((r ^ 2 + γ) * Real.sqrt (r ^ 2 + γ))
      ≤ γ * Real.sqrt (d : ℝ) / (γ * Real.sqrt γ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 1 / Real.sqrt ε := by
        dsimp only [γ]; rw [Real.sqrt_mul hd_pos.le]
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hε).ne']

private lemma radial_coeff_lt_inv_sqrt {d : ℕ} {ε r : ℝ} (hd : 0 < d) (hε : 0 < ε) (hr : 0 < r) :
    ((d : ℝ) * ε) * Real.sqrt (d : ℝ) / ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε)) <
      1 / Real.sqrt ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set γ := (d : ℝ) * ε
  have hγ_pos : 0 < γ := mul_pos hd_pos hε
  have hs_gt : γ < r ^ 2 + γ := by nlinarith [sq_pos_of_pos hr]
  have hden : γ * Real.sqrt γ < (r ^ 2 + γ) * Real.sqrt (r ^ 2 + γ) :=
    mul_lt_mul'' hs_gt (Real.sqrt_lt_sqrt hγ_pos.le hs_gt) hγ_pos.le (Real.sqrt_nonneg γ)
  calc γ * Real.sqrt (d : ℝ) / ((r ^ 2 + γ) * Real.sqrt (r ^ 2 + γ))
      < γ * Real.sqrt (d : ℝ) / (γ * Real.sqrt γ) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hden
    _ = 1 / Real.sqrt ε := by
        dsimp only [γ]; rw [Real.sqrt_mul hd_pos.le]
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hε).ne']

private lemma continuous_epsRadialMap {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    Continuous (epsRadialMap d η lam a₀ ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ_pos : 0 < (d : ℝ) * ε := mul_pos hd_pos hε
  unfold epsRadialMap
  have hs : Continuous (fun r : ℝ => r ^ 2 + (d : ℝ) * ε) :=
    (continuous_pow 2).add continuous_const
  have hden : Continuous (fun r : ℝ => (r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε)) :=
    hs.mul (Real.continuous_sqrt.comp hs)
  have hne : ∀ r : ℝ, (r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε) ≠ 0 := fun r =>
    (mul_pos (by linarith [sq_nonneg r]) (Real.sqrt_pos.mpr (by linarith [sq_nonneg r]))).ne'
  exact (continuous_const.add (continuous_const.div hden hne)).mul continuous_id

/-- **O40 Theorem 3a (Subcritical Collapse: `ε > (a₀ / λ)² ⇒ r_n ≤ μ^n r₀ → 0`)**:
Dimension-free catastrophic norm collapse of `RMSNorm_ε + SGDW` under radial feedback. -/
theorem rmsnormEps_origin_collapse_subcritical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_gt : (a₀ / lam) ^ 2 < ε) :
    let μ := (1 - η * lam) + η * a₀ / Real.sqrt ε
    (0 < μ ∧ μ < 1) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap d η lam a₀ ε)^[n] r₀ ≤ μ ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0)) := by
  intro μ
  have hε_pos : 0 < ε := lt_of_le_of_lt (sq_nonneg _) hε_gt
  have hsqrt_gt : a₀ / lam < Real.sqrt ε := by
    have := Real.sqrt_lt_sqrt (sq_nonneg _) hε_gt
    rwa [Real.sqrt_sq (div_nonneg ha₀.le hlam.le)] at this
  have hfrac_lt : a₀ / Real.sqrt ε < lam := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hε_pos)]
    have := (div_lt_iff₀ hlam).mp hsqrt_gt; linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; linarith [div_pos (mul_pos hη ha₀) (Real.sqrt_pos.mpr hε_pos)]
  have hμ_lt : μ < 1 := by
    dsimp only [μ]
    have : η * (a₀ / Real.sqrt ε) < η * lam := mul_lt_mul_of_pos_left hfrac_lt hη
    linarith [show η * a₀ / Real.sqrt ε = η * (a₀ / Real.sqrt ε) by ring]
  have hstep_le : ∀ r : ℝ, 0 ≤ r → epsRadialMap d η lam a₀ ε r ≤ μ * r := fun r hr => by
    unfold epsRadialMap
    have hc := radial_coeff_le_inv_sqrt (d := d) (ε := ε) (r := r) hd hε_pos
    have hm : η * a₀ * (((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
        ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε))) ≤ η * a₀ / Real.sqrt ε := by
      have := mul_le_mul_of_nonneg_left hc (mul_nonneg hη.le ha₀.le)
      linarith [show η * a₀ * (1 / Real.sqrt ε) = η * a₀ / Real.sqrt ε by ring]
    have hmul_eq : η * a₀ * ((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
        ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε)) =
        η * a₀ * (((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
          ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε))) := by ring
    dsimp only [μ]; rw [hmul_eq]; nlinarith
  have hstep_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ epsRadialMap d η lam a₀ ε r := fun r hr => by
    unfold epsRadialMap
    exact mul_nonneg (add_nonneg (by linarith) (by positivity)) hr
  refine ⟨⟨hμ_pos, hμ_lt⟩, fun r₀ hr₀ => ?_⟩
  have hnn : ∀ n, 0 ≤ (epsRadialMap d η lam a₀ ε)^[n] r₀ := fun n => by
    induction n with
    | zero => exact hr₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep_nn _ ih
  have hbd : ∀ n, (epsRadialMap d η lam a₀ ε)^[n] r₀ ≤ μ ^ n * r₀ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hstep_le _ (hnn n)).trans (mul_le_mul_of_nonneg_left ih hμ_pos.le)
  have htend : Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0) :=
    squeeze_zero hnn hbd
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_pos.le hμ_lt).mul_const r₀)
  exact ⟨hbd, htend⟩

/-- **O40 Theorem 3b (Critical Collapse: `ε = (a₀ / λ)² ⇒` strict decay to `0` for all `r₀ > 0`)**. -/
theorem rmsnormEps_origin_collapse_critical {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (ha₀ : 0 < a₀) (hε_eq : ε = (a₀ / lam) ^ 2) :
    ∀ r₀ : ℝ, 0 < r₀ →
      (∀ n : ℕ, epsRadialMap d η lam a₀ ε ((epsRadialMap d η lam a₀ ε)^[n] r₀) <
        (epsRadialMap d η lam a₀ ε)^[n] r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds 0) := by
  have hε_pos : 0 < ε := by rw [hε_eq]; positivity
  have hsqrt_eq : Real.sqrt ε = a₀ / lam := by
    rw [hε_eq, Real.sqrt_sq (div_nonneg ha₀.le hlam.le)]
  have hfrac_eq : a₀ / Real.sqrt ε = lam := by
    rw [hsqrt_eq]; field_simp [hlam.ne', ha₀.ne']
  have hlt : ∀ r : ℝ, 0 < r → epsRadialMap d η lam a₀ ε r < r := fun r hr => by
    unfold epsRadialMap
    have hc := radial_coeff_lt_inv_sqrt (d := d) (ε := ε) (r := r) hd hε_pos hr
    have hm : η * a₀ * (((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
        ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε))) < η * lam := by
      have := mul_lt_mul_of_pos_left hc (mul_pos hη ha₀)
      have heq : η * a₀ * (1 / Real.sqrt ε) = η * lam := by
        rw [show η * a₀ * (1 / Real.sqrt ε) = η * (a₀ / Real.sqrt ε) by ring, hfrac_eq]
      linarith
    have hmul_eq : η * a₀ * ((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
        ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε)) =
        η * a₀ * (((d : ℝ) * ε) * Real.sqrt (d : ℝ) /
          ((r ^ 2 + (d : ℝ) * ε) * Real.sqrt (r ^ 2 + (d : ℝ) * ε))) := by ring
    dsimp only; rw [hmul_eq]; nlinarith
  have hpos_step : ∀ r : ℝ, 0 < r → 0 < epsRadialMap d η lam a₀ ε r := fun r hr => by
    unfold epsRadialMap
    have : 0 < 1 - η * lam := by linarith
    positivity
  intro r₀ hr₀
  set seq : ℕ → ℝ := fun n => (epsRadialMap d η lam a₀ ε)^[n] r₀
  have hpos : ∀ n, 0 < seq n := fun n => by
    induction n with
    | zero => exact hr₀
    | succ n ih =>
      show 0 < (epsRadialMap d η lam a₀ ε)^[n + 1] r₀
      rw [Function.iterate_succ_apply']; exact hpos_step _ ih
  have hdec : ∀ n, seq (n + 1) < seq n := fun n => by
    show (epsRadialMap d η lam a₀ ε)^[n + 1] r₀ < seq n
    rw [Function.iterate_succ_apply']; exact hlt (seq n) (hpos n)
  have hanti : Antitone seq := antitone_nat_of_succ_le fun n => (hdec n).le
  have hbdd : BddBelow (Set.range seq) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n).le⟩
  set L := ⨅ n, seq n
  have hL_tend : Tendsto seq atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nn : 0 ≤ L := le_ciInf fun n => (hpos n).le
  have hf_tend : Tendsto (fun n => seq (n + 1)) atTop (nhds (epsRadialMap d η lam a₀ ε L)) := by
    have heq : (fun n => seq (n + 1)) = fun n => epsRadialMap d η lam a₀ ε (seq n) := by
      funext n; dsimp only [seq]; rw [Function.iterate_succ_apply']
    rw [heq]
    exact ((continuous_epsRadialMap (d := d) (η := η) (lam := lam) (a₀ := a₀) hd hε_pos).tendsto L).comp hL_tend
  have hL_fix : epsRadialMap d η lam a₀ ε L = L :=
    tendsto_nhds_unique hf_tend (hL_tend.comp (tendsto_add_atTop_nat 1))
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    linarith [hlt L hL_pos]
  rw [hL_zero] at hL_tend
  exact ⟨fun n => by have := hdec n; dsimp only [seq] at this; rwa [Function.iterate_succ_apply'] at this, hL_tend⟩

private lemma hasDerivAt_epsRadialMap {d : ℕ} {η lam a₀ ε : ℝ} (hd : 0 < d) (hε_pos : 0 < ε)
    (r : ℝ) :
    let γ := (d : ℝ) * ε
    let s := r ^ 2 + γ
    HasDerivAt (epsRadialMap d η lam a₀ ε)
      ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s)) r := by
  intro γ s
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ_pos : 0 < γ := mul_pos hd_pos hε_pos
  have hs_pos : 0 < s := by positivity
  have hrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hs_d : HasDerivAt (fun x : ℝ => x ^ 2 + γ) (2 * r) r := by
    simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
      (hasDerivAt_pow 2 r).add_const γ
  have hrt_d : HasDerivAt (fun x : ℝ => Real.sqrt (x ^ 2 + γ)) (r / Real.sqrt s) r :=
    (hs_d.sqrt hs_pos.ne').congr_deriv (by
      change 2 * r / (2 * Real.sqrt s) = r / Real.sqrt s; ring)
  have hden_d : HasDerivAt (fun x : ℝ => (x ^ 2 + γ) * Real.sqrt (x ^ 2 + γ))
      (3 * r * Real.sqrt s) r :=
    (hs_d.mul hrt_d).congr_deriv (by
      change 2 * r * Real.sqrt s + s * (r / Real.sqrt s) = 3 * r * Real.sqrt s
      field_simp [hrt_pos.ne']; rw [hsq]; ring)
  have hc_d : HasDerivAt (fun x : ℝ =>
      (1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / ((x ^ 2 + γ) * Real.sqrt (x ^ 2 + γ)))
      (-(η * a₀ * γ * Real.sqrt (d : ℝ) * (3 * r) / (s ^ 2 * Real.sqrt s))) r := by
    have hd0 := (hasDerivAt_const r (1 - η * lam)).add
      ((hasDerivAt_const r (η * a₀ * γ * Real.sqrt (d : ℝ))).div hden_d
        (mul_pos hs_pos hrt_pos).ne')
    refine hd0.congr_deriv ?_
    change 0 + (0 * (s * Real.sqrt s) - η * a₀ * γ * Real.sqrt (d : ℝ) * (3 * r * Real.sqrt s)) /
        (s * Real.sqrt s) ^ 2 =
      -(η * a₀ * γ * Real.sqrt (d : ℝ) * (3 * r) / (s ^ 2 * Real.sqrt s))
    field_simp [hs_pos.ne', hrt_pos.ne']
    ring
  unfold epsRadialMap
  refine (hc_d.mul (hasDerivAt_id r)).congr_deriv ?_
  change -(η * a₀ * γ * Real.sqrt (d : ℝ) * (3 * r) / (s ^ 2 * Real.sqrt s)) * r +
      ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * 1 =
    (1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s)
  field_simp [hs_pos.ne', hrt_pos.ne']
  rw [show γ = s - r ^ 2 by dsimp only [s]; ring]
  ring

private lemma monotoneOn_epsRadialMap {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (ha₀ : 0 < a₀) (hε_pos : 0 < ε)
    (hstep_ok : η * (lam + 2 * a₀ / Real.sqrt ε) ≤ 1) :
    MonotoneOn (epsRadialMap d η lam a₀ ε) (Set.Ici 0) := by
  have _ := hlam
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set γ := (d : ℝ) * ε
  have hγ_pos : 0 < γ := mul_pos hd_pos hε_pos
  have hf_deriv := fun r => hasDerivAt_epsRadialMap (d := d) (η := η) (lam := lam) (a₀ := a₀) hd hε_pos r
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_epsRadialMap (d := d) (η := η) (lam := lam) (a₀ := a₀) hd hε_pos).continuousOn
    (fun r _ => (hf_deriv r).differentiableAt.differentiableWithinAt)
    (fun r _ => ?_)
  rw [(hf_deriv r).deriv]
  set s := r ^ 2 + γ
  have hs_pos : 0 < s := by positivity
  have hrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hnum_ge : -2 * s ≤ γ - 2 * r ^ 2 := by dsimp only [s]; linarith [hγ_pos]
  have hterm_ge : -(2 / Real.sqrt ε) ≤
      γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s) := by
    have h1 : γ * Real.sqrt (d : ℝ) * (-2 * s) / (s ^ 2 * Real.sqrt s) ≤
        γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum_ge (by positivity)) (by positivity)
    have h2 : γ * Real.sqrt (d : ℝ) * (-2 * s) / (s ^ 2 * Real.sqrt s) =
        -2 * (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) := by
      field_simp [hs_pos.ne', hrt_pos.ne']
    have h3 : γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s) ≤ 1 / Real.sqrt ε :=
      radial_coeff_le_inv_sqrt (d := d) (ε := ε) (r := r) hd hε_pos
    have h4 : -(2 / Real.sqrt ε) ≤ -2 * (γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
      linarith [show 2 * (1 / Real.sqrt ε) = 2 / Real.sqrt ε by ring]
    exact h4.trans (h2 ▸ h1)
  have hmul_ge := mul_le_mul_of_nonneg_left hterm_ge (mul_nonneg hη.le ha₀.le)
  have heq_f : η * a₀ * γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s) =
      η * a₀ * (γ * Real.sqrt (d : ℝ) * (γ - 2 * r ^ 2) / (s ^ 2 * Real.sqrt s)) := by ring
  rw [heq_f]
  have heq_r : η * a₀ * -(2 / Real.sqrt ε) = -(η * (2 * a₀ / Real.sqrt ε)) := by ring
  linarith [hstep_ok, hmul_ge, heq_r]

/-- **O40 Theorem 3c (Supercritical Positive Equilibrium: `ε < (a₀ / λ)² ⇒ r_n → r_* > 0`)**:
Exact closed-form equilibrium `r_* = √(d ((ε a₀ / λ)^{2/3} - ε))` with global monotone convergence
from ALL `r₀ > 0` under the non-overshoot step-size bound `η (λ + 2 a₀ / √ε) ≤ 1`! -/
theorem rmsnormEps_radial_supercritical_convergence {d : ℕ} {η lam a₀ ε : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (ha₀ : 0 < a₀) (hε_pos : 0 < ε)
    (hε_lt : ε < (a₀ / lam) ^ 2) (hstep_ok : η * (lam + 2 * a₀ / Real.sqrt ε) ≤ 1) :
    let rStar := Real.sqrt ((d : ℝ) * ((ε * a₀ / lam) ^ ((2 : ℝ) / 3) - ε))
    (0 < rStar ∧ epsRadialMap d η lam a₀ ε rStar = rStar) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap d η lam a₀ ε)^[n] r₀) atTop (nhds rStar)) := by
  intro rStar
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set γ := (d : ℝ) * ε
  have hγ_pos : 0 < γ := mul_pos hd_pos hε_pos
  set sStar := (d : ℝ) * (ε * a₀ / lam) ^ ((2 : ℝ) / 3)
  have hsStar_gt_γ : γ < sStar := by
    dsimp only [γ, sStar]
    have hbase_pos : 0 < ε * a₀ / lam := by positivity
    have hε_cube : ε ^ 3 < (ε * a₀ / lam) ^ 2 := by
      have : ε < a₀ ^ 2 / lam ^ 2 := by rwa [div_pow] at hε_lt
      have : ε * lam ^ 2 < a₀ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hlam)).mp this
      have hmul := mul_lt_mul_of_pos_left this (sq_pos_of_pos hε_pos)
      field_simp [hlam.ne']
      linarith
    have hlt_pow : ε < (ε * a₀ / lam) ^ ((2 : ℝ) / 3) := by
      have h1 : (ε ^ 3) ^ ((1 : ℝ) / 3) < ((ε * a₀ / lam) ^ 2) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) hε_cube (by norm_num)
      have hl : (ε ^ 3) ^ ((1 : ℝ) / 3) = ε := by
        rw [← Real.rpow_natCast ε 3, ← Real.rpow_mul hε_pos.le]; norm_num
      have hr : ((ε * a₀ / lam) ^ 2) ^ ((1 : ℝ) / 3) = (ε * a₀ / lam) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (ε * a₀ / lam) 2, ← Real.rpow_mul hbase_pos.le]; norm_num
      rwa [hl, hr] at h1
    nlinarith
  have hrStar_pos : 0 < rStar := by
    dsimp only [rStar]
    exact Real.sqrt_pos.mpr (by dsimp only [sStar, γ] at hsStar_gt_γ; linarith)
  have hrStar_s : rStar ^ 2 + γ = sStar := by
    dsimp only [rStar, γ, sStar]
    rw [Real.sq_sqrt (by dsimp only [sStar, γ] at hsStar_gt_γ; linarith)]
    ring
  have hsStar_pos : 0 < sStar := by linarith
  have hprod_eq : sStar * Real.sqrt sStar = γ * Real.sqrt (d : ℝ) * a₀ / lam := by
    have hsq_eq : (sStar * Real.sqrt sStar) ^ 2 = (γ * Real.sqrt (d : ℝ) * a₀ / lam) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsStar_pos.le]
      have hc : ((ε * a₀ / lam) ^ ((2 : ℝ) / 3)) ^ 3 = (ε * a₀ / lam) ^ 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity : 0 ≤ ε * a₀ / lam)]
        norm_num
      dsimp only [sStar, γ]
      calc ((d : ℝ) * (ε * a₀ / lam) ^ ((2 : ℝ) / 3)) ^ 2 * ((d : ℝ) * (ε * a₀ / lam) ^ ((2 : ℝ) / 3))
          = (d : ℝ) ^ 3 * ((ε * a₀ / lam) ^ ((2 : ℝ) / 3)) ^ 3 := by ring
        _ = (d : ℝ) ^ 3 * (ε * a₀ / lam) ^ 2 := by rw [hc]
        _ = ((d : ℝ) * ε * Real.sqrt (d : ℝ) * a₀ / lam) ^ 2 := by
            simp only [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
    nlinarith [mul_pos hsStar_pos (Real.sqrt_pos.mpr hsStar_pos),
      div_pos (mul_pos (mul_pos hγ_pos (Real.sqrt_pos.mpr hd_pos)) ha₀) hlam]
  have hcmp : ∀ r : ℝ, 0 < r →
      (r < rStar → r < epsRadialMap d η lam a₀ ε r) ∧
      (r = rStar → epsRadialMap d η lam a₀ ε r = r) ∧
      (rStar < r → epsRadialMap d η lam a₀ ε r < r) := by
    intro r hr
    set s := r ^ 2 + γ
    have hs_pos : 0 < s := by positivity
    have hcoeff_eq : η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s) =
        η * lam * ((sStar * Real.sqrt sStar) / (s * Real.sqrt s)) := by
      rw [hprod_eq]; field_simp [hlam.ne', hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
    · have hs_lt : s < sStar := by dsimp only [s]; rw [← hrStar_s]; nlinarith
      have hden_lt : s * Real.sqrt s < sStar * Real.sqrt sStar :=
        mul_lt_mul'' hs_lt (Real.sqrt_lt_sqrt hs_pos.le hs_lt) hs_pos.le (Real.sqrt_nonneg s)
      have hrat_gt : 1 < (sStar * Real.sqrt sStar) / (s * Real.sqrt s) :=
        (one_lt_div (by positivity)).mpr hden_lt
      unfold epsRadialMap
      change ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r > r
      rw [hcoeff_eq]
      have : η * lam < η * lam * ((sStar * Real.sqrt sStar) / (s * Real.sqrt s)) := by nlinarith [mul_pos hη hlam]
      nlinarith
    · subst heq
      unfold epsRadialMap
      change ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / ((rStar ^ 2 + γ) * Real.sqrt (rStar ^ 2 + γ))) * rStar = rStar
      rw [hrStar_s]
      have hrat : η * a₀ * γ * Real.sqrt (d : ℝ) / (sStar * Real.sqrt sStar) = η * lam := by
        rw [hprod_eq]; field_simp [hlam.ne', hγ_pos.ne', ha₀.ne', (Real.sqrt_pos.mpr hd_pos).ne']
      rw [hrat]; ring
    · have hs_gt : sStar < s := by dsimp only [s]; rw [← hrStar_s]; nlinarith
      have hden_gt : sStar * Real.sqrt sStar < s * Real.sqrt s :=
        mul_lt_mul'' hs_gt (Real.sqrt_lt_sqrt hsStar_pos.le hs_gt) hsStar_pos.le (Real.sqrt_nonneg sStar)
      have hrat_lt : (sStar * Real.sqrt sStar) / (s * Real.sqrt s) < 1 :=
        (div_lt_one (by positivity)).mpr hden_gt
      unfold epsRadialMap
      change ((1 - η * lam) + η * a₀ * γ * Real.sqrt (d : ℝ) / (s * Real.sqrt s)) * r < r
      rw [hcoeff_eq]
      have : η * lam * ((sStar * Real.sqrt sStar) / (s * Real.sqrt s)) < η * lam := by nlinarith [mul_pos hη hlam]
      nlinarith
  have hmono : MonotoneOn (epsRadialMap d η lam a₀ ε) (Set.Ici 0) :=
    monotoneOn_epsRadialMap hd hη hlam ha₀ hε_pos hstep_ok
  refine ⟨⟨hrStar_pos, (hcmp rStar hrStar_pos).2.1 rfl⟩, fun r₀ hr₀ => ?_⟩
  set seq : ℕ → ℝ := fun n => (epsRadialMap d η lam a₀ ε)^[n] r₀
  have hsucc : ∀ n, seq (n + 1) = epsRadialMap d η lam a₀ ε (seq n) :=
    fun n => Function.iterate_succ_apply' _ n r₀
  by_cases hle : r₀ ≤ rStar
  · have hstep_bnd : ∀ n, r₀ ≤ seq n ∧ seq n ≤ rStar := fun n => by
      induction n with
      | zero => exact ⟨le_rfl, hle⟩
      | succ n ih =>
        have hp : 0 < seq n := lt_of_lt_of_le hr₀ ih.1
        have hge : seq n ≤ seq (n + 1) := by
          rw [hsucc n]
          rcases eq_or_lt_of_le ih.2 with heq | hlt
          · rw [(hcmp _ hp).2.1 heq]
          · exact ((hcmp _ hp).1 hlt).le
        have hup : seq (n + 1) ≤ rStar := by
          calc seq (n + 1) = epsRadialMap d η lam a₀ ε (seq n) := hsucc n
            _ ≤ epsRadialMap d η lam a₀ ε rStar := hmono hp.le hrStar_pos.le ih.2
            _ = rStar := (hcmp rStar hrStar_pos).2.1 rfl
        exact ⟨ih.1.trans hge, hup⟩
    have hmon : Monotone seq := monotone_nat_of_le_succ fun n => by
      have hp : 0 < seq n := lt_of_lt_of_le hr₀ (hstep_bnd n).1
      rw [hsucc n]
      rcases eq_or_lt_of_le (hstep_bnd n).2 with heq | hlt
      · rw [(hcmp _ hp).2.1 heq]
      · exact ((hcmp _ hp).1 hlt).le
    have hbdd : BddAbove (Set.range seq) := ⟨rStar, by rintro _ ⟨n, rfl⟩; exact (hstep_bnd n).2⟩
    set L := ⨆ n, seq n
    have hL_tend : Tendsto seq atTop (nhds L) := tendsto_atTop_ciSup hmon hbdd
    have hL_pos : 0 < L := lt_of_lt_of_le hr₀ (le_ciSup hbdd 0)
    have hf_tend : Tendsto (fun n => seq (n + 1)) atTop (nhds (epsRadialMap d η lam a₀ ε L)) := by
      have heq : (fun n => seq (n + 1)) = fun n => epsRadialMap d η lam a₀ ε (seq n) := funext hsucc
      rw [heq]
      exact ((continuous_epsRadialMap (d := d) (η := η) (lam := lam) (a₀ := a₀) hd hε_pos).tendsto L).comp hL_tend
    have hL_fix : epsRadialMap d η lam a₀ ε L = L :=
      tendsto_nhds_unique hf_tend (hL_tend.comp (tendsto_add_atTop_nat 1))
    have hL_eq : L = rStar := by
      rcases lt_trichotomy L rStar with h | h | h
      · linarith [(hcmp L hL_pos).1 h]
      · exact h
      · linarith [(hcmp L hL_pos).2.2 h]
    rwa [hL_eq] at hL_tend
  · have hge : rStar ≤ r₀ := le_of_not_ge hle
    have hstep_bnd : ∀ n, rStar ≤ seq n ∧ seq n ≤ r₀ := fun n => by
      induction n with
      | zero => exact ⟨hge, le_rfl⟩
      | succ n ih =>
        have hp : 0 < seq n := lt_of_lt_of_le hrStar_pos ih.1
        have hdn : seq (n + 1) ≤ seq n := by
          rw [hsucc n]
          rcases eq_or_lt_of_le ih.1 with heq | hgt
          · rw [(hcmp _ hp).2.1 heq.symm]
          · exact ((hcmp _ hp).2.2 hgt).le
        have hlo : rStar ≤ seq (n + 1) := by
          calc rStar = epsRadialMap d η lam a₀ ε rStar := ((hcmp rStar hrStar_pos).2.1 rfl).symm
            _ ≤ epsRadialMap d η lam a₀ ε (seq n) := hmono hrStar_pos.le hp.le ih.1
            _ = seq (n + 1) := (hsucc n).symm
        exact ⟨hlo, hdn.trans ih.2⟩
    have hanti : Antitone seq := antitone_nat_of_succ_le fun n => by
      have hp : 0 < seq n := lt_of_lt_of_le hrStar_pos (hstep_bnd n).1
      rw [hsucc n]
      rcases eq_or_lt_of_le (hstep_bnd n).1 with heq | hgt
      · rw [(hcmp _ hp).2.1 heq.symm]
      · exact ((hcmp _ hp).2.2 hgt).le
    have hbdd : BddBelow (Set.range seq) := ⟨rStar, by rintro _ ⟨n, rfl⟩; exact (hstep_bnd n).1⟩
    set L := ⨅ n, seq n
    have hL_tend : Tendsto seq atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
    have hL_pos : 0 < L := lt_of_lt_of_le hrStar_pos (le_ciInf fun n => (hstep_bnd n).1)
    have hf_tend : Tendsto (fun n => seq (n + 1)) atTop (nhds (epsRadialMap d η lam a₀ ε L)) := by
      have heq : (fun n => seq (n + 1)) = fun n => epsRadialMap d η lam a₀ ε (seq n) := funext hsucc
      rw [heq]
      exact ((continuous_epsRadialMap (d := d) (η := η) (lam := lam) (a₀ := a₀) hd hε_pos).tendsto L).comp hL_tend
    have hL_fix : epsRadialMap d η lam a₀ ε L = L :=
      tendsto_nhds_unique hf_tend (hL_tend.comp (tendsto_add_atTop_nat 1))
    have hL_eq : L = rStar := by
      rcases lt_trichotomy L rStar with h | h | h
      · linarith [(hcmp L hL_pos).1 h]
      · exact h
      · linarith [(hcmp L hL_pos).2.2 h]
    rwa [hL_eq] at hL_tend

/-! ### 4. General Mixed Radial+Tangential Self-Consistent Absorbing Annulus (`E04 × O08`) -/

private lemma rmsNormEps_step_orth_decomp {d : ℕ} {η lam ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {w h : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) :
    let r := ‖w‖
    let s := r ^ 2 + (d : ℝ) * ε
    let vHat := r⁻¹ • w
    let a := inner ℝ vHat h
    let hp := h - a • vHat
    let c₀ := Real.sqrt (d : ℝ) / Real.sqrt s
    let α₀ := rmsNormEpsLeakage ε w
    let rEff := (1 - η * lam) * r + η * c₀ * (α₀ * a)
    ‖(1 - η * lam) • w + η • rmsNormEpsDeriv ε w h‖ ^ 2 =
      rEff ^ 2 + (η * c₀) ^ 2 * ‖hp‖ ^ 2 := by
  intro r s vHat a hp c₀ α₀ rEff
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_pos : 0 < r := norm_pos_iff.mpr hw
  have hs_pos : 0 < s := by positivity
  have hvHat_1 : inner ℝ vHat vHat = 1 := by
    dsimp only [vHat]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    change r⁻¹ * (r⁻¹ * r ^ 2) = 1
    field_simp [hr_pos.ne']
  have horth_hp : inner ℝ vHat hp = 0 := by
    dsimp only [hp]
    rw [inner_sub_right, inner_smul_right, hvHat_1, mul_one, show inner ℝ vHat h = a from rfl,
      sub_self]
  have hw_eq_r : w = r • vHat := by
    dsimp only [vHat]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hvh_eq : inner ℝ w h = r * a := by
    dsimp only [a, vHat]; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [hr_pos.ne']
  have hhh : h = a • vHat + hp := by dsimp only [hp]; abel
  have hrad_c : a - r * a / s * r = α₀ * a := by
    dsimp only [α₀]; unfold rmsNormEpsLeakage; rw [real_inner_self_eq_norm_sq]
    change a - r * a / s * r = (d : ℝ) * ε / s * a
    have hγs : s - r ^ 2 = (d : ℝ) * ε := by dsimp only [s]; ring
    field_simp [hs_pos.ne']
    rw [show a * (s - r ^ 2) = a * (d : ℝ) * ε by rw [hγs]; ring]
  have hinner_d : rmsNormEpsDeriv ε w h = c₀ • ((α₀ * a) • vHat + hp) := by
    have hww : inner ℝ w w + (d : ℝ) * ε = s := by
      dsimp only [s, r]; rw [real_inner_self_eq_norm_sq]
    have hv_term : (inner ℝ w h / s) • w = (r * a / s * r) • vHat := by
      rw [hvh_eq, congrArg ((r * a / s) • ·) hw_eq_r, smul_smul]
    unfold rmsNormEpsDeriv
    dsimp only
    rw [hww, hv_term, hhh]
    change c₀ • ((a • vHat + hp) - (r * a / s * r) • vHat) = c₀ • ((α₀ * a) • vHat + hp)
    rw [show a • vHat + hp - (r * a / s * r) • vHat = (a - r * a / s * r) • vHat + hp by
      rw [sub_smul]; abel, hrad_c]
  have hdecomp : (1 - η * lam) • w + η • rmsNormEpsDeriv ε w h = rEff • vHat + (η * c₀) • hp := by
    have hw_term : (1 - η * lam) • w = ((1 - η * lam) * r) • vHat := by
      rw [congrArg ((1 - η * lam) • ·) hw_eq_r, smul_smul]
    have hd_term : η • rmsNormEpsDeriv ε w h = (η * c₀ * (α₀ * a)) • vHat + (η * c₀) • hp := by
      rw [hinner_d, smul_add, smul_add, smul_smul η c₀, smul_smul (η * c₀) (α₀ * a), smul_smul η c₀ hp]
    rw [hw_term, hd_term, ← add_assoc, ← add_smul]
  rw [hdecomp, ← real_inner_self_eq_norm_sq]
  have hc : inner ℝ hp vHat = 0 := by rw [real_inner_comm]; exact horth_hp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hvHat_1, horth_hp, hc, real_inner_self_eq_norm_sq]
  ring

/-- **O40 Theorem 4 (Self-Consistent Absorbing Annulus & Effective-LR Lock for `RMSNorm_ε + SGDW`)**:
Without prescribing ANY constant leakage parameter `δ`, discharges `O08.adamw_radial_leakage_absorbing_ball`
directly from `rmsNormEps_pullback_split` for ANY mixed trajectory `W_{n+1} = (1 - ηλ) W_n + η D(W_n)[h_n]`
with `b₀ ≤ ‖h_n^⊥‖ ≤ B` (`0 < b₀ ≤ B`) and `|⟨Ŵ_n, h_n⟩| ≤ A`:
1. Global geometric absorption into `r_hi = leakageAbsorbRadius η lam α_max δ_max` (`α_max = √((B²+A²)/ε)`,
   `δ_max = A / √ε`);
2. Self-consistent positive invariance of the annulus `[r_lo, r_hi]` (`r_lo = η b₀ √d / √(r_hi² + dε) > 0`);
3. Exact self-consistent leakage lock `α_ε(W_n) ≤ dε / (r_lo² + dε)` and two-sided effective-LR lock! -/
theorem rmsnormEps_sgdw_self_consistent_annulus {d : ℕ} {η lam ε b₀ B A : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1) (hε : 0 < ε)
    (hb₀ : 0 < b₀) (hB : b₀ ≤ B) (hA : 0 ≤ A)
    (W h : ℕ → EuclideanSpace ℝ (Fin d))
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • rmsNormEpsDeriv ε (W n) (h n))
    (hrad : ∀ n, W n ≠ 0 → |inner ℝ (‖W n‖⁻¹ • W n) (h n)| ≤ A)
    (hperp_lo : ∀ n, W n ≠ 0 → b₀ ≤ ‖h n - inner ℝ (‖W n‖⁻¹ • W n) (h n) • (‖W n‖⁻¹ • W n)‖)
    (hperp_hi : ∀ n, ‖h n‖ ≤ Real.sqrt (B ^ 2 + A ^ 2)) :
    let αMax := Real.sqrt ((B ^ 2 + A ^ 2) / ε)
    let δMax := A / Real.sqrt ε
    let rHi := leakageAbsorbRadius η lam αMax δMax
    let rLo := η * b₀ * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε)
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < rLo ∧ rLo ≤ rHi ∧
    (∀ n, max (‖W n‖ ^ 2 - rHi ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - rHi ^ 2) 0) ∧
    (∀ n, rLo ≤ ‖W n‖ → ‖W n‖ ≤ rHi →
      rLo ≤ ‖W (n + 1)‖ ∧ ‖W (n + 1)‖ ≤ rHi ∧
      rmsNormEpsLeakage ε (W n) ≤ (d : ℝ) * ε / (rLo ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ∧
      η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤
        η * Real.sqrt (d : ℝ) / Real.sqrt (rLo ^ 2 + (d : ℝ) * ε)) := by
  intro αMax δMax rHi rLo ρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hγ_pos : 0 < (d : ℝ) * ε := mul_pos hd_pos hε
  have hB_pos : 0 < B := lt_of_lt_of_le hb₀ hB
  have hα_pos : 0 < αMax := Real.sqrt_pos.mpr (by positivity)
  have hδ_nn : 0 ≤ δMax := by positivity
  have hgnorm_le : ∀ n, ‖rmsNormEpsDeriv ε (W n) (h n)‖ ≤ αMax := fun n => by
    have hsq : ‖rmsNormEpsDeriv ε (W n) (h n)‖ ^ 2 ≤ αMax ^ 2 := by
      by_cases hW : W n = 0
      · have h0 : rmsNormEpsDeriv ε (W n) (h n) = (1 / Real.sqrt ε) • h n := by
          rw [hW]; unfold rmsNormEpsDeriv
          simp only [inner_zero_left, zero_add, zero_div, zero_smul, sub_zero]
          congr 1; rw [Real.sqrt_mul hd_pos.le]
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hε).ne']
        rw [h0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt hε.le, show αMax ^ 2 = (B ^ 2 + A ^ 2) / ε from Real.sq_sqrt (by positivity)]
        have hh_sq : ‖h n‖ ^ 2 ≤ B ^ 2 + A ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (hperp_hi n) 2
          rwa [Real.sq_sqrt (by positivity)] at this
        have := div_le_div_of_nonneg_right hh_sq hε.le
        linarith [show 1 / ε * ‖h n‖ ^ 2 = ‖h n‖ ^ 2 / ε by ring]
      · have hsp := rmsNormEps_pullback_split hd hε hW (h n)
        have hα_le1 := (rmsNormEps_leakage_bounds hd hε (W n)).2.1
        have hα_nn := (rmsNormEps_leakage_bounds hd hε (W n)).1.le
        set vHat := ‖W n‖⁻¹ • W n
        set a := inner ℝ vHat (h n)
        set hp := h n - a • vHat
        have hvHat_1 : inner ℝ vHat vHat = 1 := by
          dsimp only [vHat]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          field_simp [(norm_pos_iff.mpr hW).ne']
        have hpyth : ‖hp‖ ^ 2 + a ^ 2 = ‖h n‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq hp]
          dsimp only [hp]
          have hc : inner ℝ (h n) vHat = a := real_inner_comm _ _
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hvHat_1, hc, real_inner_self_eq_norm_sq]
          rw [show inner ℝ vHat (h n) = a from rfl]; ring
        have hα2_le1 : rmsNormEpsLeakage ε (W n) ^ 2 ≤ 1 := by nlinarith
        have hsum_le : ‖hp‖ ^ 2 + rmsNormEpsLeakage ε (W n) ^ 2 * a ^ 2 ≤ B ^ 2 + A ^ 2 := by
          have hh_sq : ‖h n‖ ^ 2 ≤ B ^ 2 + A ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hperp_hi n) 2
            rwa [Real.sq_sqrt (by positivity)] at this
          nlinarith [sq_nonneg a]
        have hs_ge : (d : ℝ) * ε ≤ ‖W n‖ ^ 2 + (d : ℝ) * ε := by linarith [sq_nonneg ‖W n‖]
        have hds_le : (d : ℝ) / (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤ 1 / ε := by
          calc (d : ℝ) / (‖W n‖ ^ 2 + (d : ℝ) * ε)
              ≤ (d : ℝ) / ((d : ℝ) * ε) := div_le_div_of_nonneg_left hd_pos.le hγ_pos hs_ge
            _ = 1 / ε := by field_simp [hd_pos.ne', hε.ne']
        rw [hsp.2.1, show αMax ^ 2 = (B ^ 2 + A ^ 2) / ε from Real.sq_sqrt (by positivity)]
        calc ((d : ℝ) / (‖W n‖ ^ 2 + (d : ℝ) * ε)) *
              (‖hp‖ ^ 2 + rmsNormEpsLeakage ε (W n) ^ 2 * a ^ 2)
            ≤ (1 / ε) * (B ^ 2 + A ^ 2) :=
              mul_le_mul hds_le hsum_le (by positivity) (by positivity)
          _ = (B ^ 2 + A ^ 2) / ε := by ring
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hα_pos.le] using Real.sqrt_le_sqrt hsq
  have hleak_le : ∀ n, |inner ℝ (W n) (rmsNormEpsDeriv ε (W n) (h n))| ≤ δMax * ‖W n‖ := fun n => by
    by_cases hW : W n = 0
    · simp [hW]
    · have hsp := (rmsNormEps_pullback_split hd hε hW (h n)).2.2.1
      have ha_le := hrad n hW
      exact hsp.trans (by dsimp only [δMax]; gcongr)
  have hO08 := adamw_radial_leakage_absorbing_ball W (fun n => rmsNormEpsDeriv ε (W n) (h n))
    hη hlam hηlam hα_pos.le hδ_nn (Or.inl hα_pos) hstep hgnorm_le hleak_le
  have hrHi_pos : 0 < rHi := hO08.1
  have hrLo_pos : 0 < rLo := by dsimp only [rLo]; positivity
  have hrLo_le_rHi : rLo ≤ rHi := by
    have hfix := hO08.2.1
    have hds_le : (d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε) ≤ 1 / ε :=
      (div_le_div_of_nonneg_left hd_pos.le hγ_pos (by linarith [sq_nonneg rHi])).trans_eq
        (by field_simp [hd_pos.ne', hε.ne'])
    have hb_le : b₀ ^ 2 ≤ B ^ 2 + A ^ 2 := by nlinarith [sq_nonneg A]
    have hsq : rLo ^ 2 ≤ rHi ^ 2 := by
      dsimp only [rLo]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity)]
      have h1 : η ^ 2 * b₀ ^ 2 * (d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε) ≤ η ^ 2 * αMax ^ 2 := by
        rw [show αMax ^ 2 = (B ^ 2 + A ^ 2) / ε from Real.sq_sqrt (by positivity)]
        have hmul := mul_le_mul hds_le hb_le (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg η)
        have hl : η ^ 2 * (((d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε)) * b₀ ^ 2) =
            η ^ 2 * b₀ ^ 2 * (d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε) := by ring
        have hr : η ^ 2 * ((1 / ε) * (B ^ 2 + A ^ 2)) = η ^ 2 * ((B ^ 2 + A ^ 2) / ε) := by ring
        linarith
      nlinarith [sq_nonneg (1 - η * lam), mul_nonneg (mul_nonneg hη.le (by linarith : 0 ≤ 1 - η * lam)) hδ_nn, hrHi_pos]
    simpa [Real.sqrt_sq hrLo_pos.le, Real.sqrt_sq hrHi_pos.le] using Real.sqrt_le_sqrt hsq
  refine ⟨hrLo_pos, hrLo_le_rHi, hO08.2.2.2.1, fun n hlo hhi => ?_⟩
  have hW_ne : W n ≠ 0 := by intro h0; rw [h0, norm_zero] at hlo; linarith
  have hhi' : ‖W (n + 1)‖ ≤ rHi := hO08.2.2.1 n hhi
  have hlo' : rLo ≤ ‖W (n + 1)‖ := by
    set r := ‖W n‖
    set vHat := r⁻¹ • W n
    set a := inner ℝ vHat (h n)
    set hp := h n - a • vHat
    have hhp_ge : b₀ ≤ ‖hp‖ := hperp_lo n hW_ne
    have hs_le : r ^ 2 + (d : ℝ) * ε ≤ rHi ^ 2 + (d : ℝ) * ε := by nlinarith [norm_nonneg (W n)]
    have hW1_sq : rLo ^ 2 ≤ ‖W (n + 1)‖ ^ 2 := by
      set s := r ^ 2 + (d : ℝ) * ε
      have hs_pos : 0 < s := by positivity
      set c₀ := Real.sqrt (d : ℝ) / Real.sqrt s
      set α₀ := rmsNormEpsLeakage ε (W n)
      set rEff := (1 - η * lam) * r + η * c₀ * (α₀ * a)
      have hpyth : ‖W (n + 1)‖ ^ 2 = rEff ^ 2 + (η * c₀) ^ 2 * ‖hp‖ ^ 2 := by
        rw [hstep n]
        exact rmsNormEps_step_orth_decomp (η := η) (lam := lam) (ε := ε) (h := h n) hd hε hW_ne
      have hrLo_sq : rLo ^ 2 = η ^ 2 * ((d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε)) * b₀ ^ 2 := by
        dsimp only [rLo]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity)]; ring
      have hcoef_sq : (η * c₀) ^ 2 = η ^ 2 * ((d : ℝ) / s) := by
        dsimp only [c₀]; rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hs_pos.le]
      rw [hpyth, hcoef_sq, hrLo_sq]
      have hds_le : (d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε) ≤ (d : ℝ) / s :=
        div_le_div_of_nonneg_left hd_pos.le hs_pos hs_le
      have hhp_sq : b₀ ^ 2 ≤ ‖hp‖ ^ 2 := pow_le_pow_left₀ hb₀.le hhp_ge 2
      have hterm : η ^ 2 * ((d : ℝ) / (rHi ^ 2 + (d : ℝ) * ε)) * b₀ ^ 2 ≤
          η ^ 2 * ((d : ℝ) / s) * ‖hp‖ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hds_le (sq_nonneg η)) hhp_sq (sq_nonneg b₀) (by positivity)
      linarith [sq_nonneg rEff]
    simpa [Real.sqrt_sq hrLo_pos.le, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hW1_sq
  have hleak_lock : rmsNormEpsLeakage ε (W n) ≤ (d : ℝ) * ε / (rLo ^ 2 + (d : ℝ) * ε) := by
    unfold rmsNormEpsLeakage
    rw [real_inner_self_eq_norm_sq]
    exact div_le_div_of_nonneg_left hγ_pos.le (by positivity) (by nlinarith [hrLo_pos])
  have hlr_lo : η * Real.sqrt (d : ℝ) / Real.sqrt (rHi ^ 2 + (d : ℝ) * ε) ≤
      η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (W n)]))
  have hlr_hi : η * Real.sqrt (d : ℝ) / Real.sqrt (‖W n‖ ^ 2 + (d : ℝ) * ε) ≤
      η * Real.sqrt (d : ℝ) / Real.sqrt (rLo ^ 2 + (d : ℝ) * ε) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [hrLo_pos]))
  exact ⟨hlo', hhi', hleak_lock, hlr_lo, hlr_hi⟩

/-! ### 5. Coupled `AdamW + RMSNorm_ε`: Double-`ε` Phase Threshold & `RMSProp` Cancellation -/

/-- **O40 Theorem 5a (Double-`ε` `AdamW + RMSNorm_ε` Unique Equilibrium & Regime-Lock Threshold)**:
For the coupled tangential steady state `v_* = d b² / (u_* + d ε_n)` and
`u_* = (η / (λ (2 - η λ))) · v_* / (√v_* + ε_a)²` (`u_* = ‖W_*‖²`):
1. For ALL `d > 0` and `η, λ, b, ε_n, ε_a > 0`, `η λ < 2`, there is a **UNIQUE** positive
   equilibrium `(u_*, v_*)`, satisfying `0 < v_* < b² / ε_n` and `0 < u_* < (normEqRadius η lam 1)²`;
2. **Exact Double-`ε` Trap**: whenever `b ≤ ε_a √ε_n`, we have `√v_* < ε_a` strictly at **EVERY**
   weight norm `r ≥ 0` (`AdamW` can NEVER enter the scale-invariant Adam regime!) and
   `u_* < η b² / (λ (2 - η λ) ε_n ε_a²)`;
3. **Exact `ε_a = 0` Cancellation**: at `ε_a = 0`, `u_* = (normEqRadius η lam 1)²` independently
   of `ε_n, b, d`! -/
theorem adamw_rmsnormEps_double_eps_equilibrium {d : ℕ} {η lam b εn εa : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hb : 0 < b) (hεn : 0 < εn) (hεa : 0 < εa) :
    let uAdam := normEqRadius η lam 1 ^ 2
    let vOf := fun u : ℝ => (d : ℝ) * b ^ 2 / (u + (d : ℝ) * εn)
    (∃! u : ℝ, 0 < u ∧ u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2)) ∧
    (∀ u : ℝ, 0 < u → u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2) →
      vOf u < b ^ 2 / εn ∧ u < uAdam ∧
      (b ≤ εa * Real.sqrt εn →
        Real.sqrt (vOf u) < εa ∧ u < uAdam * b ^ 2 / (εn * εa ^ 2))) ∧
    (∀ u : ℝ, 0 < u →
      (u = uAdam * (vOf u / (Real.sqrt (vOf u) + 0) ^ 2) ↔ u = uAdam)) := by
  intro uAdam vOf
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h2m_pos : 0 < 2 - η * lam := by linarith
  have huAdam_pos : 0 < uAdam := by
    dsimp only [uAdam, normEqRadius]
    rw [one_mul, Real.sq_sqrt (div_pos hη (mul_pos hlam h2m_pos)).le]
    positivity
  have hfix_iff : ∀ u : ℝ, 0 < u →
      (u = uAdam * (vOf u / (Real.sqrt (vOf u) + εa) ^ 2) ↔
       u * (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn)) ^ 2 =
         uAdam * ((d : ℝ) * b ^ 2)) := fun u hu => by
    have hden : 0 < u + (d : ℝ) * εn := by positivity
    have hrt_den : 0 < Real.sqrt (u + (d : ℝ) * εn) := Real.sqrt_pos.mpr hden
    have hv_pos : 0 < vOf u := div_pos (by positivity) hden
    have hrt_v : Real.sqrt (vOf u) = Real.sqrt ((d : ℝ) * b ^ 2) / Real.sqrt (u + (d : ℝ) * εn) :=
      Real.sqrt_div (by positivity) _
    have hfrac : vOf u / (Real.sqrt (vOf u) + εa) ^ 2 =
        (d : ℝ) * b ^ 2 / (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn)) ^ 2 := by
      rw [hrt_v]; dsimp only [vOf]
      have hsum_pos : 0 < Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn) := by positivity
      have hsq : Real.sqrt (u + (d : ℝ) * εn) ^ 2 = u + (d : ℝ) * εn := Real.sq_sqrt hden.le
      field_simp [hden.ne', hrt_den.ne', hsum_pos.ne']
      nlinarith [hsq]
    rw [hfrac]
    have hsum_pos : 0 < Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn) := by positivity
    rw [show uAdam * ((d : ℝ) * b ^ 2 /
          (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn)) ^ 2) =
        uAdam * ((d : ℝ) * b ^ 2) /
          (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn)) ^ 2 by ring]
    exact eq_div_iff (sq_pos_of_pos hsum_pos).ne'
  let q : ℝ → ℝ := fun u =>
    u * (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u + (d : ℝ) * εn)) ^ 2
  have hcont : ContinuousOn q (Set.Icc 0 uAdam) :=
    (continuous_id.mul ((continuous_const.add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.add continuous_const)))).pow 2)).continuousOn
  have hq0 : q 0 ≤ uAdam * ((d : ℝ) * b ^ 2) := by simp [q]; positivity
  have hqA : uAdam * ((d : ℝ) * b ^ 2) ≤ q uAdam := by
    dsimp only [q]
    have hsq : (d : ℝ) * b ^ 2 ≤
        (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (uAdam + (d : ℝ) * εn)) ^ 2 := by
      have h1 : Real.sqrt ((d : ℝ) * b ^ 2) ≤
          Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (uAdam + (d : ℝ) * εn) := by
        linarith [mul_pos hεa (Real.sqrt_pos.mpr (by positivity : 0 < uAdam + (d : ℝ) * εn))]
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    nlinarith
  rcases intermediate_value_Icc huAdam_pos.le hcont ⟨hq0, hqA⟩ with ⟨u0, ⟨hu0_nn, _⟩, hu0_eq⟩
  have hu0_pos : 0 < u0 := by
    by_contra hle; push_neg at hle
    have : u0 = 0 := le_antisymm hle hu0_nn
    rw [this] at hu0_eq; simp [q] at hu0_eq
    rcases hu0_eq with h1 | h2 | h3
    · exact huAdam_pos.ne' h1
    · exact hd.ne' h2
    · exact hb.ne' h3
  have hstrict : ∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < u₂ → q u₁ < q u₂ := fun u₁ u₂ h1 h12 => by
    dsimp only [q]
    have hrt : Real.sqrt (u₁ + (d : ℝ) * εn) < Real.sqrt (u₂ + (d : ℝ) * εn) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hsq : (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u₁ + (d : ℝ) * εn)) ^ 2 <
        (Real.sqrt ((d : ℝ) * b ^ 2) + εa * Real.sqrt (u₂ + (d : ℝ) * εn)) ^ 2 :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
    exact mul_lt_mul'' h12 hsq h1.le (by positivity)
  refine ⟨⟨u0, ⟨hu0_pos, (hfix_iff u0 hu0_pos).mpr hu0_eq⟩, ?_⟩, ?_, ?_⟩
  · rintro u ⟨hu_pos, hufix⟩
    have hqu := (hfix_iff u hu_pos).mp hufix
    rcases lt_trichotomy u u0 with hlt | heq | hgt
    · linarith [hstrict u u0 hu_pos hlt]
    · exact heq
    · linarith [hstrict u0 u hu0_pos hgt]
  · intro u hu hufix
    have hv_lt : vOf u < b ^ 2 / εn := by
      dsimp only [vOf]
      calc (d : ℝ) * b ^ 2 / (u + (d : ℝ) * εn)
          < (d : ℝ) * b ^ 2 / ((d : ℝ) * εn) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
        _ = b ^ 2 / εn := by field_simp [hd_pos.ne', hεn.ne']
    have hv_pos : 0 < vOf u := div_pos (by positivity) (by positivity)
    have hratio_lt1 : vOf u / (Real.sqrt (vOf u) + εa) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have : Real.sqrt (vOf u) < Real.sqrt (vOf u) + εa := by linarith
      have := pow_lt_pow_left₀ this (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt hv_pos.le] at this
    have hu_lt : u < uAdam := by rw [hufix]; nlinarith
    refine ⟨hv_lt, hu_lt, fun hcap => ?_⟩
    have hv_lt_eps : vOf u < εa ^ 2 := by
      have hb_sq : b ^ 2 ≤ εa ^ 2 * εn := by
        have := pow_le_pow_left₀ hb.le hcap 2
        rw [mul_pow, Real.sq_sqrt hεn.le] at this; exact this
      exact hv_lt.trans_le ((div_le_iff₀ hεn).mpr hb_sq)
    have hrt_lt : Real.sqrt (vOf u) < εa := by
      simpa [Real.sqrt_sq hεa.le] using Real.sqrt_lt_sqrt hv_pos.le hv_lt_eps
    have hu_cap : u < uAdam * b ^ 2 / (εn * εa ^ 2) := by
      rw [hufix]
      have hrat : vOf u / (Real.sqrt (vOf u) + εa) ^ 2 < b ^ 2 / (εn * εa ^ 2) := by
        have hden : εa ^ 2 < (Real.sqrt (vOf u) + εa) ^ 2 :=
          pow_lt_pow_left₀ (by linarith [Real.sqrt_pos.mpr hv_pos]) hεa.le (by norm_num)
        calc vOf u / (Real.sqrt (vOf u) + εa) ^ 2
            < (b ^ 2 / εn) / (Real.sqrt (vOf u) + εa) ^ 2 :=
              div_lt_div_of_pos_right hv_lt (by positivity)
          _ < (b ^ 2 / εn) / εa ^ 2 :=
              div_lt_div_of_pos_left (by positivity) (sq_pos_of_pos hεa) hden
          _ = b ^ 2 / (εn * εa ^ 2) := by ring
      have hmul := mul_lt_mul_of_pos_left hrat huAdam_pos
      linarith [show uAdam * (b ^ 2 / (εn * εa ^ 2)) = uAdam * b ^ 2 / (εn * εa ^ 2) by ring]
    exact ⟨hrt_lt, hu_cap⟩
  · intro u hu
    have hv_pos : 0 < vOf u := div_pos (by positivity) (by positivity)
    rw [add_zero, Real.sq_sqrt hv_pos.le, div_self hv_pos.ne', mul_one]

/-- **O40 Theorem 5b (Coupled `(W_n, v_n)` Invariant Trap & Exact `RMSProp` Step-1 Cancellation)**:
1. For ANY `0 ≤ β₂ < 1`, `0 < ηλ < 1`, `ε_n, ε_a > 0`, `v₀ ≥ 0`, and `‖h_n‖ ≤ B`, the coupled
   `AdamW + RMSNorm_ε` trajectory satisfies uniform `0 ≤ v_n ≤ max v₀ (B² / ε_n)` and uniform
   weight-norm ball invariance `‖W_n‖ ≤ max ‖W₀‖ (B / (λ √ε_n ε_a))`;
2. At `ε_a = 0` with `v₀ = 0` and pure tangential `h₀` (`‖h₀‖ = b > 0`), `RMSNorm_ε`'s scale factor
   cancels **identically** at Step 1: `‖W₁‖² = (1 - ηλ)² ‖W₀‖² + η² / (1 - β₂)`! -/
theorem adamw_rmsnormEps_coupled_invariant_trap {d : ℕ} {η lam β₂ εn εa B : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hεn : 0 < εn) (hεa : 0 < εa) (hB : 0 ≤ B)
    (W h : ℕ → EuclideanSpace ℝ (Fin d)) (v : ℕ → ℝ)
    (hv0 : 0 ≤ v 0) (hh : ∀ n, ‖h n‖ ≤ B)
    (hvstep : ∀ n, v (n + 1) = β₂ * v n + (1 - β₂) * ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2)
    (hWstep : ∀ n, W (n + 1) = (1 - η * lam) • W n +
      (η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)) :
    let vCap := max (v 0) (B ^ 2 / εn)
    let rCap := max ‖W 0‖ (B / (lam * Real.sqrt εn * εa))
    ∀ n : ℕ, 0 ≤ v n ∧ v n ≤ vCap ∧ ‖W n‖ ≤ rCap := by
  intro vCap rCap
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hgnorm_le : ∀ n, ‖rmsNormEpsDeriv εn (W n) (h n)‖ ≤ B / Real.sqrt εn := fun n => by
    have hsq : ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2 ≤ (B / Real.sqrt εn) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hεn.le]
      by_cases hW : W n = 0
      · have h0 : rmsNormEpsDeriv εn (W n) (h n) = (1 / Real.sqrt εn) • h n := by
          rw [hW]; unfold rmsNormEpsDeriv
          simp only [inner_zero_left, zero_add, zero_div, zero_smul, sub_zero]
          congr 1; rw [Real.sqrt_mul hd_pos.le]
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hεn).ne']
        rw [h0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt hεn.le]
        have hh_sq := pow_le_pow_left₀ (norm_nonneg _) (hh n) 2
        linarith [div_le_div_of_nonneg_right hh_sq hεn.le,
          show 1 / εn * ‖h n‖ ^ 2 = ‖h n‖ ^ 2 / εn by ring]
      · have hsp := (rmsNormEps_pullback_split hd hεn hW (h n)).2.1
        set vHat := ‖W n‖⁻¹ • W n
        set a := inner ℝ vHat (h n)
        set hp := h n - a • vHat
        have hvHat_1 : inner ℝ vHat vHat = 1 := by
          dsimp only [vHat]
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
          field_simp [(norm_pos_iff.mpr hW).ne']
        have hpyth : ‖hp‖ ^ 2 + a ^ 2 = ‖h n‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq hp]; dsimp only [hp]
          have hc : inner ℝ (h n) vHat = a := real_inner_comm _ _
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hvHat_1, hc, real_inner_self_eq_norm_sq]
          rw [show inner ℝ vHat (h n) = a from rfl]; ring
        have hα := rmsNormEps_leakage_bounds hd hεn (W n)
        have hα2 : rmsNormEpsLeakage εn (W n) ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2.1]
        have hsum_le : ‖hp‖ ^ 2 + rmsNormEpsLeakage εn (W n) ^ 2 * a ^ 2 ≤ B ^ 2 := by
          have hh_sq := pow_le_pow_left₀ (norm_nonneg _) (hh n) 2
          nlinarith [sq_nonneg a]
        have hds : (d : ℝ) / (‖W n‖ ^ 2 + (d : ℝ) * εn) ≤ 1 / εn :=
          (div_le_div_of_nonneg_left hd_pos.le (mul_pos hd_pos hεn) (by linarith [sq_nonneg ‖W n‖])).trans_eq
            (by field_simp [hd_pos.ne', hεn.ne'])
        rw [hsp]
        exact (mul_le_mul hds hsum_le (by positivity) (by positivity)).trans_eq (by ring)
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ B / Real.sqrt εn)] using
      Real.sqrt_le_sqrt hsq
  intro n
  induction n with
  | zero => exact ⟨hv0, le_max_left _ _, le_max_left _ _⟩
  | succ n ih =>
    have hvn1_nn : 0 ≤ v (n + 1) := by rw [hvstep n]; nlinarith [ih.1, sq_nonneg ‖rmsNormEpsDeriv εn (W n) (h n)‖]
    have hg_sq : ‖rmsNormEpsDeriv εn (W n) (h n)‖ ^ 2 ≤ B ^ 2 / εn := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hgnorm_le n) 2
      rwa [div_pow, Real.sq_sqrt hεn.le] at this
    have hvn1_le : v (n + 1) ≤ vCap := by
      rw [hvstep n]
      have : B ^ 2 / εn ≤ vCap := le_max_right _ _
      nlinarith [ih.2.1]
    have hW1_le : ‖W (n + 1)‖ ≤ rCap := by
      rw [hWstep n]
      calc ‖(1 - η * lam) • W n + (η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)‖
          ≤ ‖(1 - η * lam) • W n‖ +
              ‖(η / (Real.sqrt (v (n + 1)) + εa)) • rmsNormEpsDeriv εn (W n) (h n)‖ := norm_add_le _ _
        _ = (1 - η * lam) * ‖W n‖ +
              (η / (Real.sqrt (v (n + 1)) + εa)) * ‖rmsNormEpsDeriv εn (W n) (h n)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
        _ ≤ (1 - η * lam) * rCap + (η / εa) * (B / Real.sqrt εn) := by
            refine add_le_add (mul_le_mul_of_nonneg_left ih.2.2 (by linarith)) ?_
            exact mul_le_mul (div_le_div_of_nonneg_left hη.le hεa (by linarith [Real.sqrt_nonneg (v (n + 1))]))
              (hgnorm_le n) (norm_nonneg _) (by positivity)
        _ ≤ rCap := by
            have hr_ge : B / (lam * Real.sqrt εn * εa) ≤ rCap := le_max_right _ _
            have hstep_eq : (η / εa) * (B / Real.sqrt εn) = η * lam * (B / (lam * Real.sqrt εn * εa)) := by
              field_simp [hlam.ne', hεa.ne', (Real.sqrt_pos.mpr hεn).ne']
            rw [hstep_eq]; nlinarith [mul_pos hη hlam]
    exact ⟨hvn1_nn, hvn1_le, hW1_le⟩

/-- Exact Step-1 cancellation of `RMSNorm_ε` scale factor under `RMSProp(ε_a = 0)` (`v₀ = 0`). -/
theorem rmsprop_zero_eps_adam_step1_cancel {d : ℕ} {η lam β₂ εn b : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hβ₂1 : β₂ < 1) (hb : 0 < b)
    (W₀ h₀ : EuclideanSpace ℝ (Fin d)) (horth : inner ℝ W₀ h₀ = 0) (hnorm : ‖h₀‖ = b) :
    let g₀ := rmsNormEpsDeriv εn W₀ h₀
    let v₁ := (1 - β₂) * ‖g₀‖ ^ 2
    let W₁ := (1 - η * lam) • W₀ + (η / Real.sqrt v₁) • g₀
    ‖W₁‖ ^ 2 = (1 - η * lam) ^ 2 * ‖W₀‖ ^ 2 + η ^ 2 / (1 - β₂) := by
  intro g₀ v₁ W₁
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1mb_pos : 0 < 1 - β₂ := by linarith
  set s := ‖W₀‖ ^ 2 + (d : ℝ) * εn
  have hs_pos : 0 < s := by positivity
  have hg₀ : g₀ = (Real.sqrt (d : ℝ) / Real.sqrt s) • h₀ := by
    dsimp only [g₀, rmsNormEpsDeriv]
    rw [real_inner_self_eq_norm_sq, horth, zero_div, zero_smul, sub_zero]
  have hWg : inner ℝ W₀ g₀ = 0 := by rw [hg₀, inner_smul_right, horth, mul_zero]
  have hg_pos : 0 < ‖g₀‖ := by
    rw [hg₀, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (Real.sqrt_pos.mpr hd_pos)
      (Real.sqrt_pos.mpr hs_pos)), hnorm]
    positivity
  have hunit_sq : ‖(η / Real.sqrt v₁) • g₀‖ ^ 2 = η ^ 2 / (1 - β₂) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by dsimp only [v₁]; positivity)]
    dsimp only [v₁]
    field_simp [h1mb_pos.ne', hg_pos.ne']
  rw [← real_inner_self_eq_norm_sq W₁]
  dsimp only [W₁]
  have hc : inner ℝ g₀ W₀ = 0 := by rw [real_inner_comm]; exact hWg
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hWg, hc, real_inner_self_eq_norm_sq]
  rw [← hunit_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-! ### 6. Concrete Quantitative Witness (`o40_self_consistent_eps_witness`) -/

/-- **O40 Concrete Quantitative Witness**:
1. **Cures `E07`'s `η λ = 1` period-2 chaos**: at `q = 0, K = 1, γ = 1` (`d = 2, ε = 1/2, η = 1, λ = 1`),
   `u_* = (√5 - 1)/2` contracts globally with rate `ρ = (√5 - 1)/2 < 1` for ALL `u₀ ≥ 0`;
2. **Sharp `ε_c = 1` radial collapse bifurcation (`d = 1, a₀ = 1, λ = 1`)**:
   - `ε = 4 > 1`: global geometric collapse `(3/4)^n r₀ → 0` at `η = 1/2`;
   - `ε = 1/8 < 1`: global monotone convergence from ALL `r₀ > 0` to exact `r_* = √(1/8)` at `η = 1/8`;
3. **Double-`ε` AdamW regime lock (`b = 1, ε_n = 1/4, ε_a = 3`)**: `b / √ε_n = 2 < 3 = ε_a`, so
   `√v_* < 3` strictly at ALL weights `r ≥ 0` (permanently trapped in SGDW regime!), whereas `ε_a = 0`
   recovers exact `u_* = uAdam`;
4. **Exponent shift (`d = 1, η = 1/4, λ = 1, b = 1`)**: `γ = 1/100 < u₀ = √(1/7)` stays `≥ u₀ / 2`
   while `γ = 10 > u₀` shrinks to `[u₀²/20, u₀²/10)`! -/
theorem o40_self_consistent_eps_witness :
    (let uStar := epsSgdwEqSq 1 1
     uStar = (Real.sqrt 5 - 1) / 2 ∧
     ∀ u₀ : ℝ, 0 ≤ u₀ → ∀ n : ℕ,
       |(epsSgdwMap 0 1 1)^[n] u₀ - uStar| ≤ uStar ^ n * |u₀ - uStar|) ∧
    (∀ r₀ : ℝ, 0 ≤ r₀ →
      (∀ n : ℕ, (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀ ≤ (3 / 4) ^ n * r₀) ∧
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 2) 1 1 4)^[n] r₀) atTop (nhds 0)) ∧
    (∀ r₀ : ℝ, 0 < r₀ →
      Tendsto (fun n : ℕ => (epsRadialMap 1 (1 / 8) 1 1 (1 / 8))^[n] r₀) atTop
        (nhds (Real.sqrt (1 / 8)))) ∧
    (∃! u : ℝ, 0 < u ∧
      u = normEqRadius (1 / 2) 1 1 ^ 2 *
        ((1 * 1 ^ 2 / (u + 1 * (1 / 4))) / (Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) + 3) ^ 2) ∧
      Real.sqrt (1 * 1 ^ 2 / (u + 1 * (1 / 4))) < 3) ∧
    (let u₀ := rotEqRadius (1 / 4) 1 (1 * 1 ^ 2) ^ 2
     u₀ / 2 ≤ epsSgdwEqSq (1 / 100) u₀ ∧
     u₀ ^ 2 / 20 ≤ epsSgdwEqSq 10 u₀ ∧ epsSgdwEqSq 10 u₀ < u₀ ^ 2 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro uStar
    have hu_eq : uStar = (Real.sqrt 5 - 1) / 2 := by
      dsimp only [uStar, epsSgdwEqSq]; norm_num; ring
    have hu_pos : 0 < uStar := by rw [hu_eq]; nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hfix : epsSgdwMap 0 1 1 uStar = uStar := by
      unfold epsSgdwMap; rw [hu_eq]
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      have hrt_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hden : (Real.sqrt 5 - 1) / 2 + 1 ≠ 0 := by linarith
      have hden2 : Real.sqrt 5 - 1 + 2 ≠ 0 := by linarith
      field_simp [hden, hden2]
      nlinarith [hsq]
    have hcond : (1 - (0 : ℝ)) * uStar < (1 + 0) * 1 := by
      rw [hu_eq]
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith [hsq]
    have hglob := (rmsnormEps_sgdw_global_contraction_and_chaos_cure
      le_rfl (by norm_num) (by norm_num) (by norm_num) hu_pos hfix).2.1 hcond
    have hρ_eq : max (0 : ℝ) ((1 - 0) * uStar / 1 - 0) = uStar := by
      rw [show (1 - (0 : ℝ)) * uStar / 1 - 0 = uStar by ring, max_eq_right hu_pos.le]
    exact ⟨hu_eq, fun u₀ hu₀ n => by have := hglob.2.2 u₀ hu₀ n; rwa [hρ_eq] at this⟩
  · have hsub := rmsnormEps_origin_collapse_subcritical (d := 1) (η := 1 / 2) (lam := 1)
      (a₀ := 1) (ε := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have hμ : (1 - (1 / 2 : ℝ) * 1) + (1 / 2) * 1 / Real.sqrt 4 = 3 / 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    intro r₀ hr₀
    have hr := hsub.2 r₀ hr₀
    rwa [hμ] at hr
  · intro r₀ hr₀
    have hstep_ok : (1 / 8 : ℝ) * (1 + 2 * 1 / Real.sqrt (1 / 8)) ≤ 1 := by
      have hrt : (1 / 3 : ℝ) ≤ Real.sqrt (1 / 8) := by
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)] using
          Real.sqrt_le_sqrt (by norm_num : (1 / 3 : ℝ) ^ 2 ≤ 1 / 8)
      have hdiv : 2 / Real.sqrt (1 / 8) ≤ 6 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
      linarith
    have hsup := (rmsnormEps_radial_supercritical_convergence (d := 1) (η := 1 / 8) (lam := 1)
      (a₀ := 1) (ε := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hstep_ok).2 r₀ hr₀
    have hr_eq : Real.sqrt (((1 : ℕ) : ℝ) * (((1 / 8 : ℝ) * 1 / 1) ^ ((2 : ℝ) / 3) - 1 / 8)) =
        Real.sqrt (1 / 8) := by
      congr 1
      have hpow : ((1 / 8 : ℝ)) ^ ((2 : ℝ) / 3) = 1 / 4 := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
      simp only [Nat.cast_one, one_mul, mul_one, div_one, hpow]
      norm_num
    rwa [hr_eq] at hsup
  · have hdb := adamw_rmsnormEps_double_eps_equilibrium (d := 1) (η := 1 / 2) (lam := 1)
      (b := 1) (εn := 1 / 4) (εa := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rcases hdb.1 with ⟨u, ⟨hu_pos, hufix⟩, huniq⟩
    have hcap : (1 : ℝ) ≤ 3 * Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    refine ⟨u, ⟨hu_pos, by simpa using hufix, by simpa using ((hdb.2.1 u hu_pos hufix).2.2 hcap).1⟩, ?_⟩
    rintro u' ⟨hu'_pos, hu'_fix, _⟩
    exact huniq u' ⟨hu'_pos, by simpa using hu'_fix⟩
  · intro u₀
    have h1 := rmsnormEps_sgdw_unique_eq_and_scaling (d := 1) (η := 1 / 4) (lam := 1)
      (b := 1) (ε := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h2 := rmsnormEps_sgdw_unique_eq_and_scaling (d := 1) (η := 1 / 4) (lam := 1)
      (b := 1) (ε := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hu₀_def : rotEqRadius (1 / 4) 1 (((1 : ℕ) : ℝ) * 1 ^ 2) ^ 2 = u₀ := by
      dsimp only [u₀]; simp only [Nat.cast_one]
    have hu₀_eq : u₀ = Real.sqrt (1 / 7) := by
      dsimp only [u₀, rotEqRadius]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
    have hsmall : ((1 : ℕ) : ℝ) * (1 / 100) ≤ rotEqRadius (1 / 4) 1 (((1 : ℕ) : ℝ) * 1 ^ 2) ^ 2 := by
      rw [hu₀_def, hu₀_eq]; norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 100)] using
        Real.sqrt_le_sqrt (by norm_num : (1 / 100 : ℝ) ^ 2 ≤ 1 / 7)
    have hlarge : rotEqRadius (1 / 4) 1 (((1 : ℕ) : ℝ) * 1 ^ 2) ^ 2 ≤ ((1 : ℕ) : ℝ) * 10 := by
      rw [hu₀_def, hu₀_eq]; norm_num
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)] using
        Real.sqrt_le_sqrt (by norm_num : (1 / 7 : ℝ) ≤ 10 ^ 2)
    refine ⟨?_, ?_, ?_⟩
    · have r1 := h1.2.2.2.1 hsmall
      rw [hu₀_def] at r1
      simpa only [Nat.cast_one, one_mul] using r1
    · have r2 := h2.2.2.2.2 hlarge
      rw [hu₀_def] at r2
      simpa only [Nat.cast_one, one_mul, show (2 : ℝ) * 10 = 20 by norm_num] using r2
    · have r3 := h2.2.2.1.2.1
      rw [hu₀_def] at r3
      simpa only [Nat.cast_one, one_mul] using r3

end TheoryLab.NNSubRiemannian.O40
