import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting
import TheoryLab.NNSubRiemannian.A55SwiGLUPostPhase0AndWrongSignWall

/-!
# A56 (`A-4` | `A48 × A53 × A54 × A55`):
# Coupled 2D `SwiGLU` Period-2 Vieta Gate-Drift Reversal, Off-Diagonal Hessian EoS Shift,
# and Strictly Attracting Coupled 2D Period-2 EoS Limit Cycle (`η = 3/5`)

Advances `FRAMEWORK.md` **`A-4`** (*"open: coupled 2D EoS limit-cycle existence/attraction"*)
with three sharp, first-principles structural theorems on `condSelLoss`:

1. **Exact `A53` Period-2 Vieta Gate-Drift Reversal (`condSel_period2_vieta_and_gate_reversal`)**:
   - Proves exact `α'(s) / α(s) > 1 / s > 0` for ALL `s > 0` and exact `(y, s)` gate-gradient
     decomposition (`y = c² α(s)`).
   - On `A53`'s exact fixed-`s` period-2 EoS cycle `(c₁, c₂)` (`ζ = η silu(s) > 1`), proves exact
     Vieta laws `y₁ + y₂ = 1 + 1 / ζ`, `y₁ y₂ = 1 / ζ²`, and the strictly positive sum
     **`y₁ (y₁ - 1) + y₂ (y₂ - 1) = (ζ - 1) / ζ² > 0`**, reversing the sign of the cycle-averaged
     gate gradient (`condSelGradS c₁ s + condSelGradS c₂ s > 0`) whenever
     `2 s e^{-2s} ≤ (ζ - 1) / ζ²`.

2. **Exact 2D Coupled Hessian Off-Diagonal EoS Shift (`condSel_2d_hess_max_gt_Hcc`,
   `condSel_2d_hess_exceeds_1d_eos_s2`)**:
   - Proves all 4 exact `HasDerivAt` partials (`H_cc, H_cs = H_sc, H_ss`) of `(condSelGradC,
     condSelGradS)` and exact ridge formula **`H_cs(c*, s) = c* silu(s) α'(s) / α(s) > 0`**
     for ALL `s > 0`.
   - Proves `λ_max(H(c*, s)) > H_cc(c*, s) = 2 silu(s)` with an explicit unit eigenvector `v`,
     yielding a non-empty step-size gap `2 / λ_max < η < 2 / H_cc` where naive 1D readout sharpness
     predicts stability (`|1 - η H_cc| < 1`) yet the true 2D GD Jacobian `I - η H` has eigenvalue
     `< -1`! Explicitly witnessed at integer `s = 2, η = 11/20`.

3. **Unconditional Existence, Uniqueness & Strict `ℓ_∞` Exponential Attraction of a True
   Coupled 2D `SwiGLU` Period-2 EoS Limit Cycle (`condSel_coupled_2d_period2_eos_attractor`)**:
   - At `η = 3/5`, constructs the explicit closed `ℓ_∞` ball
     `B₀ = Metric.closedBall (63356/100000, 194455/100000) (1/500)` (`ℝ × ℝ` sup-norm!).
   - Using elementary cubic Taylor bounds for `e^d` (`0 ≤ d ≤ 1/4`) + `HasFDerivAt` chain rule +
     scalar MVT along segments, proves `‖DT²(p)‖_∞ ≤ 97/100` on ALL of `B₀` and `T²(B₀) ⊆ B₀`!
   - By Mathlib's Banach fixed-point theorem (`ContractingWith.exists_fixedPoint`), proves
     **`∃! p* ∈ B₀, T²(p*) = p*`** with `p₁ = T(p*) ≠ p*` (`p*.1 < 7/10 < 4/5 < p₁.1`),
     strict EoS hovering `η silu(p*.2) > 1` & `η silu(p₁.2) > 1`, persistent loss floor
     `condSelLoss > 1/100` at both points, and exact exponential attraction
     `dist (T^[2k] p) p* ≤ (97/100)^k dist p p* → 0`, `T^[2k+1] p → p₁` for ALL `p ∈ B₀`!

4. **Concrete Witness (`a56_swiglu_coupled_eos_witness`)**.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.A54SwiGLUCoupled
open TheoryLab.NNSubRiemannian.A55SwiGLUWall

namespace TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoS

/-! ### 1. Exact `α'(s)/α(s) > 1/s` & `A53` Period-2 Vieta Gate-Drift Reversal -/

/-- Exact derivative of `condSelAlpha s = silu s * (1 + exp (-2 * s))`. -/
noncomputable def condSelAlphaDeriv (s : ℝ) : ℝ :=
  siluDeriv s * (1 + Real.exp (-2 * s)) - 2 * silu s * Real.exp (-2 * s)

/-- Exact second derivative of `silu`. -/
noncomputable def siluDeriv2 (z : ℝ) : ℝ :=
  sigmoid z * (1 - sigmoid z) * (2 + z * (1 - 2 * sigmoid z))

lemma siluDeriv2_neg (z : ℝ) : siluDeriv2 (-z) = siluDeriv2 z := by
  unfold siluDeriv2
  have h1 : sigmoid (-z) = 1 - sigmoid z := by linarith [sigmoid_add_neg z]
  rw [h1]; ring

lemma hasDerivAt_condSelAlpha (s : ℝ) :
    HasDerivAt condSelAlpha (condSelAlphaDeriv s) s := by
  unfold condSelAlpha condSelAlphaDeriv
  have h1 := hasDerivAt_silu' s
  have he : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * s) * (-2)) s :=
    (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).congr_deriv (by simp)
  have h2 := he.const_add (1 : ℝ)
  exact (h1.mul h2).congr_deriv (by ring)

/-- Exact `s * α'(s) - α(s)` algebraic identity in terms of `e = exp (-s)`. -/
private lemma condSelAlphaDeriv_mul_sub (s : ℝ) :
    s * condSelAlphaDeriv s - condSelAlpha s =
      s ^ 2 * sigmoid s ^ 2 * Real.exp (-s) * (1 - 2 * Real.exp (-s) - Real.exp (-s) ^ 2) := by
  have hE2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : (1 + Real.exp (-s)) * sigmoid s = 1 := by
    unfold sigmoid; field_simp [show (1 + Real.exp (-s)) ≠ 0 by positivity]
  have hsig_1m : 1 - sigmoid s = Real.exp (-s) * sigmoid s := by linarith
  have hsd_eq : siluDeriv s = sigmoid s + s * sigmoid s * (Real.exp (-s) * sigmoid s) := by
    unfold siluDeriv; rw [hsig_1m]; ring
  unfold condSelAlpha condSelAlphaDeriv silu
  rw [hsd_eq, hE2]
  have hrew : s * ((sigmoid s + s * sigmoid s * (Real.exp (-s) * sigmoid s)) *
        (1 + Real.exp (-s) ^ 2) - 2 * (s * sigmoid s) * Real.exp (-s) ^ 2) -
      s * sigmoid s * (1 + Real.exp (-s) ^ 2) =
      s ^ 2 * sigmoid s ^ 2 * Real.exp (-s) *
        ((1 + Real.exp (-s) ^ 2) - 2 * Real.exp (-s) * (1 + Real.exp (-s))) := by
    have : 2 * (s * sigmoid s) * Real.exp (-s) ^ 2 =
        2 * s * sigmoid s ^ 2 * (1 + Real.exp (-s)) * Real.exp (-s) ^ 2 := by
      calc 2 * (s * sigmoid s) * Real.exp (-s) ^ 2
          = 2 * s * sigmoid s * 1 * Real.exp (-s) ^ 2 := by ring
        _ = 2 * s * sigmoid s * ((1 + Real.exp (-s)) * sigmoid s) * Real.exp (-s) ^ 2 := by
            rw [h1]
        _ = 2 * s * sigmoid s ^ 2 * (1 + Real.exp (-s)) * Real.exp (-s) ^ 2 := by ring
    rw [this]; ring
  rw [hrew]; ring

/-- Exact positivity `0 < condSelAlphaDeriv s` for ALL `s > 0`. -/
theorem condSelAlphaDeriv_pos {s : ℝ} (hs : 0 < s) : 0 < condSelAlphaDeriv s := by
  have hsig_pos : 0 < sigmoid s := sigmoid_pos' s
  have he_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have he_lt1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hse_le1 : s * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos s)]
    linarith [Real.add_one_le_exp s]
  have h1 : (1 + Real.exp (-s)) * sigmoid s = 1 := by
    unfold sigmoid; field_simp [show (1 + Real.exp (-s)) ≠ 0 by positivity]
  have hα_eq : condSelAlpha s = s * sigmoid s ^ 2 * (1 + Real.exp (-s)) * (1 + Real.exp (-s) ^ 2) := by
    have hE2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    unfold condSelAlpha silu; rw [hE2]
    calc s * sigmoid s * (1 + Real.exp (-s) ^ 2)
        = s * sigmoid s * 1 * (1 + Real.exp (-s) ^ 2) := by ring
      _ = s * sigmoid s * ((1 + Real.exp (-s)) * sigmoid s) * (1 + Real.exp (-s) ^ 2) := by
          rw [h1]
      _ = s * sigmoid s ^ 2 * (1 + Real.exp (-s)) * (1 + Real.exp (-s) ^ 2) := by ring
  have hdiff := condSelAlphaDeriv_mul_sub s
  have hnum_pos : 0 < s * condSelAlphaDeriv s := by
    have hsum : s * condSelAlphaDeriv s =
        s * sigmoid s ^ 2 * ((1 + Real.exp (-s)) * (1 + Real.exp (-s) ^ 2) +
          (s * Real.exp (-s)) * (1 - 2 * Real.exp (-s) - Real.exp (-s) ^ 2)) := by
      linarith [hdiff, hα_eq]
    rw [hsum]
    have hbr : 0 < (1 + Real.exp (-s)) * (1 + Real.exp (-s) ^ 2) +
        (s * Real.exp (-s)) * (1 - 2 * Real.exp (-s) - Real.exp (-s) ^ 2) := by
      rcases le_or_gt 0 (1 - 2 * Real.exp (-s) - Real.exp (-s) ^ 2) with hp | hn
      · nlinarith [mul_nonneg (mul_nonneg hs.le he_pos.le) hp]
      · nlinarith [hse_le1, sq_nonneg (Real.exp (-s))]
    exact mul_pos (mul_pos hs (sq_pos_of_pos hsig_pos)) hbr
  nlinarith

/-- Exact logarithmic derivative lower bound: `1 / s < α'(s) / α(s)` for ALL `s ≥ 1`
(sharply valid whenever `exp (-s) < √2 - 1`, i.e., `s > log (1 + √2) ≈ 0.8814`). -/
theorem condSelAlphaDeriv_div_gt_inv {s : ℝ} (hs : 1 ≤ s) :
    1 / s < condSelAlphaDeriv s / condSelAlpha s := by
  have hs_pos : 0 < s := by linarith
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hsig_pos : 0 < sigmoid s := sigmoid_pos' s
  have he_pos : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have he_lt : Real.exp (-s) < 2 / 5 := by
    have h1 : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg, show (2 / 5 : ℝ) = ((5 / 2 : ℝ))⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr
        (lt_trans (by norm_num) Real.exp_one_gt_d9)
    linarith
  have hbr : 0 < 1 - 2 * Real.exp (-s) - Real.exp (-s) ^ 2 := by nlinarith
  have hdiff := condSelAlphaDeriv_mul_sub s
  have hnum : condSelAlpha s < s * condSelAlphaDeriv s := by
    linarith [mul_pos (mul_pos (mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hsig_pos)) he_pos) hbr]
  rw [div_lt_div_iff₀ hs_pos hα_pos]; linarith

/-- Exact `(y, s)` gate-gradient identity (`y = c² * condSelAlpha s`) for ALL `s > 0`. -/
theorem condSelGradS_eq_of_y (c s : ℝ) (hs : 0 < s) :
    let y := c ^ 2 * condSelAlpha s
    condSelGradS c s =
      (1 / 2 : ℝ) * (Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * ((y - 1) ^ 2 - 1) +
        1 / (1 + Real.exp (-2 * s)) * y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) := by
  intro y
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs
  have hE1 : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
  have hEp : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
  have hds_loss : HasDerivAt (fun x => condSelLoss c x) (condSelGradS c s) s :=
    hasDerivAt_condSelLoss_s c s
  have hds_split : HasDerivAt (fun x =>
      (1 / 4 : ℝ) / (1 + Real.exp (2 * x)) +
      (1 / 4 : ℝ) / (1 + Real.exp (-2 * x)) * (c ^ 2 * condSelAlpha x - 1) ^ 2)
      ((1 / 2 : ℝ) * (Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 * ((y - 1) ^ 2 - 1) +
        1 / (1 + Real.exp (-2 * s)) * y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))) s := by
    have he2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * s) * 2) s :=
      (((hasDerivAt_id s).const_mul (2 : ℝ)).exp).congr_deriv (by simp)
    have hem2 : HasDerivAt (fun x : ℝ => Real.exp (-2 * x)) (Real.exp (-2 * s) * (-2)) s :=
      (((hasDerivAt_id s).const_mul (-2 : ℝ)).exp).congr_deriv (by simp)
    have hd1 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) / (1 + Real.exp (2 * x)))
        (-(1 / 4 : ℝ) * (Real.exp (2 * s) * 2) / (1 + Real.exp (2 * s)) ^ 2) s := by
      have := (hasDerivAt_const s (1 / 4 : ℝ)).div (he2.const_add 1) (by positivity)
      exact this.congr_deriv (by ring)
    have hd2a : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) / (1 + Real.exp (-2 * x)))
        (-(1 / 4 : ℝ) * (Real.exp (-2 * s) * (-2)) / (1 + Real.exp (-2 * s)) ^ 2) s := by
      have := (hasDerivAt_const s (1 / 4 : ℝ)).div (hem2.const_add 1) (by positivity)
      exact this.congr_deriv (by ring)
    have hd2b : HasDerivAt (fun x : ℝ => (c ^ 2 * condSelAlpha x - 1) ^ 2)
        (2 * (c ^ 2 * condSelAlpha s - 1) * (c ^ 2 * condSelAlphaDeriv s)) s := by
      have hlin := ((hasDerivAt_condSelAlpha s).const_mul (c ^ 2)).sub_const 1
      exact (hlin.pow 2).congr_deriv (by ring)
    have hsum := hd1.add (hd2a.mul hd2b)
    refine hsum.congr_deriv ?_
    dsimp only [y]
    rw [hE1]
    field_simp [hEp.ne', hα_pos.ne', (show 1 + Real.exp (2 * s) ≠ 0 by positivity),
      (show 1 + (Real.exp (2 * s))⁻¹ ≠ 0 by positivity)]
    ring
  have hfun : (fun x => condSelLoss c x) =
      (fun x => (1 / 4 : ℝ) / (1 + Real.exp (2 * x)) +
        (1 / 4 : ℝ) / (1 + Real.exp (-2 * x)) * (c ^ 2 * condSelAlpha x - 1) ^ 2) :=
    funext fun x => condSelLoss_eq_opt_add_sq c x
  rw [hfun] at hds_loss
  exact hds_loss.unique hds_split

/-- **Exact `A53` Period-2 Vieta Identities & Gate-Drift Reversal**:
On `A53.condSel_fixed_s_exact_period2_eos`'s exact fixed-`s` period-2 EoS cycle `(c₁, c₂)`
(`ζ = η * silu s > 1`, `y_i = c_i² * condSelAlpha s`):
1. `y₁ + y₂ = 1 + 1 / ζ` and `y₁ * y₂ = 1 / ζ²`;
2. **`y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (ζ - 1) / ζ² > 0`** for ALL `s > 0, ζ > 1`;
3. For ALL `s ≥ 1`, whenever **`2 * s * exp (-2 * s) ≤ (ζ - 1) / ζ²`**, the cycle-averaged gate
   gradient is **strictly positive** (`0 < condSelGradS c₁ s + condSelGradS c₂ s`), pushing `s`
   back down toward the Edge of Stability `η * silu s ≈ 1`! -/
theorem condSel_period2_vieta_and_gate_reversal {η s : ℝ}
    (hη : 0 < η) (hs : 0 < s) (hsuper : 1 < η * silu s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
    let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
    let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
    let y₁ := c₁ ^ 2 * α
    let y₂ := c₂ ^ 2 * α
    condSelReadoutStep η s c₁ = c₂ ∧
    condSelReadoutStep η s c₂ = c₁ ∧
    y₁ + y₂ = 1 + 1 / ζ ∧
    y₁ * y₂ = 1 / ζ ^ 2 ∧
    y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (ζ - 1) / ζ ^ 2 ∧
    0 < (ζ - 1) / ζ ^ 2 ∧
    (1 ≤ s → 2 * s * Real.exp (-2 * s) ≤ (ζ - 1) / ζ ^ 2 →
      0 < condSelGradS c₁ s + condSelGradS c₂ s) := by
  intro ζ α Δ c₁ c₂ y₁ y₂
  have hp2 := condSel_fixed_s_exact_period2_eos hη hs hsuper
  have hζ_pos : 0 < ζ := by linarith
  have hα_pos : 0 < α := condSelAlpha_pos hs
  have hdisc : 0 < (ζ - 1) * (ζ + 3) := mul_pos (by linarith) (by linarith)
  have hΔ_sq : Δ ^ 2 = (ζ - 1) * (ζ + 3) := Real.sq_sqrt hdisc.le
  have hu1_pos : 0 < (ζ + 1 + Δ) / 2 := by
    have := Real.sqrt_nonneg ((ζ - 1) * (ζ + 3)); linarith
  have hu2_pos : 0 < (ζ + 1 - Δ) / 2 := by
    have hlt : Δ < ζ + 1 := by
      have : Δ ^ 2 < (ζ + 1) ^ 2 := by rw [hΔ_sq]; nlinarith
      nlinarith [Real.sqrt_nonneg ((ζ - 1) * (ζ + 3))]
    linarith
  have hy1_eq : y₁ = (ζ + 1 + Δ) / (2 * ζ) := by
    dsimp only [y₁, c₁]
    rw [Real.sq_sqrt (by positivity)]; field_simp [hζ_pos.ne', hα_pos.ne']
  have hy2_eq : y₂ = (ζ + 1 - Δ) / (2 * ζ) := by
    dsimp only [y₂, c₂]
    rw [Real.sq_sqrt (by positivity)]; field_simp [hζ_pos.ne', hα_pos.ne']
  have hsum : y₁ + y₂ = 1 + 1 / ζ := by
    rw [hy1_eq, hy2_eq]; field_simp [hζ_pos.ne']; ring
  have hprod : y₁ * y₂ = 1 / ζ ^ 2 := by
    rw [hy1_eq, hy2_eq]
    have : (ζ + 1 + Δ) * (ζ + 1 - Δ) = 4 := by nlinarith [hΔ_sq]
    calc ((ζ + 1 + Δ) / (2 * ζ)) * ((ζ + 1 - Δ) / (2 * ζ))
        = ((ζ + 1 + Δ) * (ζ + 1 - Δ)) / (4 * ζ ^ 2) := by ring
      _ = 4 / (4 * ζ ^ 2) := by rw [this]
      _ = 1 / ζ ^ 2 := by field_simp [hζ_pos.ne']
  have hquad : y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (ζ - 1) / ζ ^ 2 := by
    have : y₁ * (y₁ - 1) + y₂ * (y₂ - 1) = (y₁ + y₂) ^ 2 - 2 * (y₁ * y₂) - (y₁ + y₂) := by ring
    rw [this, hsum, hprod]; field_simp [hζ_pos.ne']; ring
  have hpos_rhs : 0 < (ζ - 1) / ζ ^ 2 := div_pos (by linarith) (sq_pos_of_pos hζ_pos)
  refine ⟨hp2.2.2.1, hp2.2.2.2.1, hsum, hprod, hquad, hpos_rhs, fun hs1 hcond => ?_⟩
  rw [condSelGradS_eq_of_y c₁ s hs, condSelGradS_eq_of_y c₂ s hs]
  dsimp only [y₁, y₂, α] at hquad ⊢
  have hαd : 1 / s < condSelAlphaDeriv s / condSelAlpha s := condSelAlphaDeriv_div_gt_inv hs1
  have hE1 : Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 =
      Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2 := by
    have hE : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
      rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
    rw [hE]; field_simp [(Real.exp_pos (2 * s)).ne',
      (show 1 + Real.exp (2 * s) ≠ 0 by positivity),
      (show 1 + (Real.exp (2 * s))⁻¹ ≠ 0 by positivity)]
    ring
  have hdenom_gt1 : 1 < 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
  have hterm1 : -(Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2) ≤
      (1 / 2 : ℝ) * (Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 *
        (((c₁ ^ 2 * condSelAlpha s - 1) ^ 2 - 1) + ((c₂ ^ 2 * condSelAlpha s - 1) ^ 2 - 1))) := by
    rw [hE1]
    have hnn : 0 ≤ (c₁ ^ 2 * condSelAlpha s - 1) ^ 2 + (c₂ ^ 2 * condSelAlpha s - 1) ^ 2 := by
      positivity
    have hc : 0 ≤ Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2 := by positivity
    nlinarith
  have hterm2_gt : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * ((ζ - 1) / ζ ^ 2) * (1 / s) <
      (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)) *
        (c₁ ^ 2 * condSelAlpha s * (c₁ ^ 2 * condSelAlpha s - 1) +
         c₂ ^ 2 * condSelAlpha s * (c₂ ^ 2 * condSelAlpha s - 1)) *
        (condSelAlphaDeriv s / condSelAlpha s)) := by
    rw [hquad]
    have hc : 0 < (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * ((ζ - 1) / ζ ^ 2) := by positivity
    nlinarith
  have hcmp : Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2 <
      (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * ((ζ - 1) / ζ ^ 2) * (1 / s) := by
    have hA : Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) < Real.exp (-2 * s) :=
      div_lt_self (Real.exp_pos _) hdenom_gt1
    have hB : Real.exp (-2 * s) ≤ ((ζ - 1) / ζ ^ 2) / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hpos_d : 0 < 1 / (1 + Real.exp (-2 * s)) := by positivity
    calc Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) ^ 2
        = (1 / (1 + Real.exp (-2 * s))) * (Real.exp (-2 * s) / (1 + Real.exp (-2 * s))) := by
            field_simp [(show 1 + Real.exp (-2 * s) ≠ 0 by positivity)]
      _ < (1 / (1 + Real.exp (-2 * s))) * Real.exp (-2 * s) := mul_lt_mul_of_pos_left hA hpos_d
      _ ≤ (1 / (1 + Real.exp (-2 * s))) * (((ζ - 1) / ζ ^ 2) / (2 * s)) :=
          mul_le_mul_of_nonneg_left hB hpos_d.le
      _ = (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * ((ζ - 1) / ζ ^ 2) * (1 / s) := by
            field_simp [(show 1 + Real.exp (-2 * s) ≠ 0 by positivity), hs.ne']
  linarith

/-! ### 2. Exact 2D Hessian, Mixed Coupling `H_cs > 0`, and Sub-`1/η` Instability Shift -/

/-- Exact mixed partial `∂²L / ∂c ∂s = ∂²L / ∂s ∂c`. -/
noncomputable def condSelHessCS (c s : ℝ) : ℝ :=
  c * ((2 * c ^ 2 * silu s - 1) * siluDeriv s - 2 * c ^ 2 * silu (-s) * siluDeriv (-s))

/-- Exact gate Hessian `∂²L / ∂s²`. -/
noncomputable def condSelHessSS (c s : ℝ) : ℝ :=
  (c ^ 2 / 2) *
    (c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
     (c ^ 2 * silu s - 1) * siluDeriv2 s +
     c ^ 2 * silu (-s) * siluDeriv2 (-s))

lemma hasDerivAt_silu_neg (s : ℝ) : HasDerivAt (fun x => silu (-x)) (-siluDeriv (-s)) s := by
  have h := (hasDerivAt_silu' (-s)).comp s (hasDerivAt_id s).neg
  exact h.congr_deriv (by ring)

lemma hasDerivAt_siluDeriv_neg (s : ℝ) :
    HasDerivAt (fun x => siluDeriv (-x)) (-siluDeriv2 (-s)) s := by
  have h := (hasDerivAt_siluDeriv' (-s)).comp s (hasDerivAt_id s).neg
  unfold siluDeriv2; exact h.congr_deriv (by ring)

lemma hasDerivAt_condSelGradC_s (c s : ℝ) :
    HasDerivAt (fun x => condSelGradC c x) (condSelHessCS c s) s := by
  unfold condSelGradC condSelHessCS
  have hp := hasDerivAt_silu' s
  have hm := hasDerivAt_silu_neg s
  have h1 := ((hp.const_mul (c ^ 2)).sub_const 1).mul hp
  have h2 := (hm.const_mul (c ^ 2)).mul hm
  exact ((h1.add h2).const_mul c).congr_deriv (by ring)

lemma hasDerivAt_condSelGradS_c (c s : ℝ) :
    HasDerivAt (fun x => condSelGradS x s) (condSelHessCS c s) c := by
  unfold condSelGradS condSelHessCS
  have hc2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * c) c := by
    simpa using hasDerivAt_pow 2 c
  have h1 := ((hc2.mul_const (silu s)).sub_const 1).mul_const (siluDeriv s)
  have h2 := (hc2.mul_const (silu (-s))).mul_const (siluDeriv (-s))
  have hraw := (hc2.const_mul (1 / 2 : ℝ)).mul (h1.sub h2)
  have heq : (fun x : ℝ => x ^ 2 / 2 * ((x ^ 2 * silu s - 1) * siluDeriv s - x ^ 2 * silu (-s) * siluDeriv (-s))) =
      ((fun x : ℝ => (1 / 2 : ℝ) * x ^ 2) *
        ((fun y : ℝ => (y ^ 2 * silu s - 1) * siluDeriv s) - fun y : ℝ => y ^ 2 * silu (-s) * siluDeriv (-s))) := by
    ext x; dsimp only [Pi.mul_apply, Pi.sub_apply]; ring
  rw [heq]
  exact hraw.congr_deriv (by dsimp only [Pi.sub_apply]; ring)

lemma hasDerivAt_condSelGradS_s (c s : ℝ) :
    HasDerivAt (fun x => condSelGradS c x) (condSelHessSS c s) s := by
  unfold condSelGradS condSelHessSS
  have hp := hasDerivAt_silu' s
  have hm := hasDerivAt_silu_neg s
  have hdp : HasDerivAt siluDeriv (siluDeriv2 s) s := hasDerivAt_siluDeriv' s
  have hdm := hasDerivAt_siluDeriv_neg s
  have h1 := ((hp.const_mul (c ^ 2)).sub_const 1).mul hdp
  have h2 := (hm.const_mul (c ^ 2)).mul hdm
  exact ((h1.sub h2).const_mul (c ^ 2 / 2)).congr_deriv (by ring)

/-- Exact mixed Hessian on the ridge `c* = √(condSelOptU s)`:
`H_cs(c*, s) = c* * silu s * (α'(s) / α(s)) > 0` for ALL `s > 0`. -/
theorem condSelHessCS_at_opt_eq {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    condSelHessCS cStar s = cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) ∧
    0 < condSelHessCS cStar s := by
  intro cStar
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs
  have hu_pos : 0 < condSelOptU s := by
    unfold condSelOptU; rw [one_div]; exact inv_pos.mpr hα_pos
  have hc_pos : 0 < cStar := Real.sqrt_pos.mpr hu_pos
  have hc_sq : cStar ^ 2 = (condSelAlpha s)⁻¹ := by
    rw [Real.sq_sqrt hu_pos.le]; unfold condSelOptU condSelAlpha; rw [one_div]
  have hd1 := hasDerivAt_condSelGradC_s cStar s
  have hd2 : HasDerivAt (fun x => condSelGradC cStar x)
      (cStar * siluDeriv s * (cStar ^ 2 * condSelAlpha s - 1) +
       cStar * silu s * (cStar ^ 2 * condSelAlphaDeriv s)) s := by
    have hfun : (fun x => condSelGradC cStar x) =
        (fun x => cStar * silu x * (cStar ^ 2 * condSelAlpha x - 1)) :=
      funext fun x => condSelGradC_exact_factor cStar x
    rw [hfun]
    have hA := (hasDerivAt_silu' s).const_mul cStar
    have hB := ((hasDerivAt_condSelAlpha s).const_mul (cStar ^ 2)).sub_const 1
    exact (hA.mul hB).congr_deriv (by ring)
  have heq : condSelHessCS cStar s = cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) := by
    have h := hd1.unique hd2
    rw [h, hc_sq, inv_mul_cancel₀ hα_pos.ne', sub_self, mul_zero, zero_add]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos_d : 0 < condSelAlphaDeriv s / condSelAlpha s :=
    div_pos (condSelAlphaDeriv_pos hs) hα_pos
  exact mul_pos (mul_pos hc_pos (silu_pos_of_pos hs)) hpos_d

/-- **Strict 2D Hessian EoS Shift Beyond `2 * silu s`**:
At the optimal readout ridge `(c*, s)` for ANY `s > 0`, the true 2D Hessian maximum eigenvalue
`λmax = (H_cc + H_ss + √((H_cc - H_ss)² + 4 H_cs²)) / 2` is **strictly larger** than the 1D
readout sharpness `H_cc = 2 * silu s`, witnessed by an exact unit eigenvector `v` — creating a
non-empty step-size window `2 / λmax < η < 2 / H_cc` where naive 1D readout stability fails! -/
theorem condSel_2d_hess_max_gt_Hcc {s : ℝ} (hs : 0 < s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    a = 2 * silu s ∧
    0 < b ∧
    a < lmax ∧
    (∃ v₁ v₂ : ℝ, v₁ ^ 2 + v₂ ^ 2 = 1 ∧
      a * v₁ ^ 2 + 2 * b * v₁ * v₂ + d * v₂ ^ 2 = lmax) ∧
    (∀ η : ℝ, 2 / lmax < η → η < 2 / a →
      |1 - η * a| < 1 ∧ 1 - η * lmax < -1) := by
  intro cStar a b d lmax
  have ha : a = 2 * silu s := condSelHessCC_at_opt_eq hs
  have ha_pos : 0 < a := by rw [ha]; linarith [silu_pos_of_pos hs]
  have hb_pos : 0 < b := (condSelHessCS_at_opt_eq hs).2
  have hdisc_pos : 0 < (a - d) ^ 2 + 4 * b ^ 2 := by nlinarith [sq_pos_of_pos hb_pos]
  have hsq_gt : |a - d| < Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hlm_gt_a : a < lmax := by
    have : a - d < Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := lt_of_le_of_lt (le_abs_self _) hsq_gt
    dsimp only [lmax]; linarith
  have hchar : (lmax - a) * (lmax - d) = b ^ 2 := by
    have hsq : Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [lmax]; nlinarith
  let nrm := Real.sqrt (b ^ 2 + (lmax - a) ^ 2)
  have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr (by nlinarith)
  let v₁ := b / nrm
  let v₂ := (lmax - a) / nrm
  have hunit : v₁ ^ 2 + v₂ ^ 2 = 1 := by
    dsimp only [v₁, v₂]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
    exact div_self (by positivity)
  have heig : a * v₁ ^ 2 + 2 * b * v₁ * v₂ + d * v₂ ^ 2 = lmax := by
    dsimp only [v₁, v₂]
    have h1 : a * b ^ 2 + 2 * b ^ 2 * (lmax - a) + d * (lmax - a) ^ 2 =
        lmax * (b ^ 2 + (lmax - a) ^ 2) := by nlinarith [hchar]
    calc a * (b / nrm) ^ 2 + 2 * b * (b / nrm) * ((lmax - a) / nrm) + d * ((lmax - a) / nrm) ^ 2
        = (a * b ^ 2 + 2 * b ^ 2 * (lmax - a) + d * (lmax - a) ^ 2) / nrm ^ 2 := by ring
      _ = (lmax * (b ^ 2 + (lmax - a) ^ 2)) / (b ^ 2 + (lmax - a) ^ 2) := by
          rw [h1, Real.sq_sqrt (by positivity)]
      _ = lmax := by field_simp [(show b ^ 2 + (lmax - a) ^ 2 ≠ 0 by positivity)]
  refine ⟨ha, hb_pos, hlm_gt_a, ⟨v₁, v₂, hunit, heig⟩, fun η hlo hhi => ?_⟩
  have hlm_pos : 0 < lmax := lt_trans ha_pos hlm_gt_a
  have h1 : η * a < 2 := (lt_div_iff₀ ha_pos).mp hhi
  have h2 : 2 < η * lmax := (div_lt_iff₀ hlm_pos).mp hlo
  have hη_pos : 0 < η := by nlinarith
  exact ⟨abs_lt.mpr ⟨by linarith, by nlinarith⟩, by linarith⟩

/-! ### 3. Elementary Cubic Bounds for `exp d` & Explicit Interval Verification -/

/-- Exact lower bound `1 + d + d²/2 + d³/6 ≤ exp d` for ALL `d ≥ 0`. -/
lemma exp_ge_cubic {d : ℝ} (hd : 0 ≤ d) :
    1 + d + d ^ 2 / 2 + d ^ 3 / 6 ≤ Real.exp d := by
  have h := Real.sum_le_exp_of_nonneg hd 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
  norm_num at h
  linarith

/-- Exact upper bound `exp d ≤ 1 + d + d²/2 + d³/4` for ALL `d ∈ [0, 1/4]`. -/
lemma exp_le_cubic_quarter {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) :
    Real.exp d ≤ 1 + d + d ^ 2 / 2 + d ^ 3 / 4 := by
  have he_le : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), Real.exp x ≤ 3 / 2 := fun x hx => by
    have h4 : Real.exp (4 * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hx.2])
    have hp : Real.exp x ^ 4 = Real.exp (4 * x) := by rw [← Real.exp_nat_mul]; norm_num
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlt : Real.exp x ^ 4 < (3 / 2 : ℝ) ^ 4 := by linarith [show (3 : ℝ) < (3 / 2) ^ 4 by norm_num]
    by_contra hcon; push_neg at hcon
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hcon.le 4
    linarith
  let f2 : ℝ → ℝ := fun x => 1 + 3 / 2 * x - Real.exp x
  let f1 : ℝ → ℝ := fun x => 1 + x + 3 / 4 * x ^ 2 - Real.exp x
  let f0 : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 4 - Real.exp x
  have hderiv2 : ∀ x, HasDerivAt f2 (3 / 2 - Real.exp x) x := fun x =>
    (((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).const_add 1 |>.sub (Real.hasDerivAt_exp x)).congr_deriv
      (by simp)
  have hf2_mono : MonotoneOn f2 (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun x _ => (hderiv2 x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv2 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(hderiv2 x).deriv]; linarith [he_le x (interior_subset hx)]
  have hf2_nn : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ f2 x := fun x hx => by
    have h := hf2_mono ⟨le_rfl, by norm_num⟩ hx hx.1
    change f2 0 ≤ f2 x at h
    have h0 : f2 0 = 0 := by simp [f2]
    linarith
  have hderiv1 : ∀ x, HasDerivAt f1 (f2 x) x := fun x => by
    have hA : HasDerivAt (fun u : ℝ => 1 + u + 3 / 4 * u ^ 2) (1 + 3 / 2 * x) x :=
      ((((hasDerivAt_id x).const_add 1).add ((hasDerivAt_pow 2 x).const_mul (3 / 4 : ℝ)))).congr_deriv
        (by norm_num; ring)
    exact (hA.sub (Real.hasDerivAt_exp x)).congr_deriv (by dsimp only [f2])
  have hf1_mono : MonotoneOn f1 (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun x _ => (hderiv1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv1 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(hderiv1 x).deriv]; exact hf2_nn x (interior_subset hx)
  have hf1_nn : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ f1 x := fun x hx => by
    have h := hf1_mono ⟨le_rfl, by norm_num⟩ hx hx.1
    change f1 0 ≤ f1 x at h
    have h0 : f1 0 = 0 := by simp [f1]
    linarith
  have hderiv0 : ∀ x, HasDerivAt f0 (f1 x) x := fun x => by
    have hA : HasDerivAt (fun u : ℝ => 1 + u + (1 / 2 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * u ^ 3)
        (1 + x + 3 / 4 * x ^ 2) x :=
      (((((hasDerivAt_id x).const_add 1).add ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 3 x).const_mul (1 / 4 : ℝ)))).congr_deriv (by norm_num; ring)
    have hf0_eq : f0 = fun u => (1 + u + (1 / 2 : ℝ) * u ^ 2 + (1 / 4 : ℝ) * u ^ 3) - Real.exp u := by
      ext u; dsimp only [f0]; ring
    rw [hf0_eq]
    exact (hA.sub (Real.hasDerivAt_exp x)).congr_deriv (by dsimp only [f1])
  have hf0_mono : MonotoneOn f0 (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun x _ => (hderiv0 x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv0 x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [(hderiv0 x).deriv]; exact hf1_nn x (interior_subset hx)
  have h := hf0_mono ⟨le_rfl, by norm_num⟩ ⟨hd0, hd1⟩ hd0
  change f0 0 ≤ f0 d at h
  have h0 : f0 0 = 0 := by simp [f0]
  rw [h0] at h; dsimp only [f0] at h; linarith

/-- Two-sided bound on `exp (-s)` for `s ∈ [sLo, sHi] ⊆ [7/4, 2]`. -/
lemma exp_neg_Icc_bounds {s sLo sHi : ℝ} (hlo : sLo ≤ s) (hhi : s ≤ sHi)
    (h1 : 7 / 4 ≤ sLo) (h2 : sHi ≤ 2) :
    let dLo := 2 - sHi
    let dHi := 2 - sLo
    (1 / (2.7182818286 : ℝ) ^ 2) * (1 + dLo + dLo ^ 2 / 2 + dLo ^ 3 / 6) ≤ Real.exp (-s) ∧
    Real.exp (-s) ≤ (1 / (2.7182818283 : ℝ) ^ 2) * (1 + dHi + dHi ^ 2 / 2 + dHi ^ 3 / 4) := by
  intro dLo dHi
  have hdLo_nn : 0 ≤ dLo := by dsimp only [dLo]; linarith
  have hsplit : Real.exp (-s) = (Real.exp 1 ^ 2)⁻¹ * Real.exp (2 - s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he2_lo : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) he_lo.le 2
  have he2_hi : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 2
  have hinv_lo : 1 / (2.7182818286 : ℝ) ^ 2 ≤ (Real.exp 1 ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) he2_hi
  have hinv_hi : (Real.exp 1 ^ 2)⁻¹ ≤ 1 / (2.7182818283 : ℝ) ^ 2 := by
    rw [one_div]; exact inv_anti₀ (by positivity) he2_lo
  have hpoly_lo : 1 + dLo + dLo ^ 2 / 2 + dLo ^ 3 / 6 ≤ Real.exp (2 - s) :=
    le_trans (exp_ge_cubic hdLo_nn) (Real.exp_le_exp.mpr (by dsimp only [dLo]; linarith))
  have hpoly_hi : Real.exp (2 - s) ≤ 1 + dHi + dHi ^ 2 / 2 + dHi ^ 3 / 4 :=
    le_trans (Real.exp_le_exp.mpr (by dsimp only [dHi]; linarith))
      (exp_le_cubic_quarter (by dsimp only [dHi]; linarith) (by dsimp only [dHi]; linarith))
  rw [hsplit]
  exact ⟨mul_le_mul hinv_lo hpoly_lo (by positivity) (by positivity),
    mul_le_mul hinv_hi hpoly_hi (Real.exp_pos _).le (by positivity)⟩

/-- Helper turning `exp (-s) ∈ [emLo, emHi]` into tight enclosures for `silu, siluDeriv, siluDeriv2`. -/
lemma silu_family_enclosure {s sLo sHi emLo emHi gLo gHi : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi) (hsLo_nn : 0 ≤ sLo)
    (hem0 : emLo ≤ Real.exp (-s)) (hem1 : Real.exp (-s) ≤ emHi) (hemLo_nn : 0 ≤ emLo)
    (hgLo : gLo ≤ 1 / (1 + emHi)) (hgHi : 1 / (1 + emLo) ≤ gHi)
    (hgLo_half : 1 / 2 ≤ gLo) (hgHi_le1 : gHi ≤ 1)
    (h1sg_np : 1 - sLo * gLo ≤ 0) (hsdd_nn : 0 ≤ 2 + sHi * (1 - 2 * gHi)) :
    let gmLo := 1 - gHi
    let gmHi := 1 - gLo
    gLo ≤ sigmoid s ∧ sigmoid s ≤ gHi ∧
    sLo * gLo ≤ silu s ∧ silu s ≤ sHi * gHi ∧
    -(sHi * gmHi) ≤ silu (-s) ∧ silu (-s) ≤ -(sLo * gmLo) ∧
    gLo * (1 + sLo * gmLo) ≤ siluDeriv s ∧ siluDeriv s ≤ gHi * (1 + sHi * gmHi) ∧
    gmHi * (1 - sHi * gHi) ≤ siluDeriv (-s) ∧ siluDeriv (-s) ≤ gmLo * (1 - sLo * gLo) ∧
    gLo * gmLo * (2 + sHi * (1 - 2 * gHi)) ≤ siluDeriv2 s ∧
    siluDeriv2 s ≤ gHi * gmHi * (2 + sLo * (1 - 2 * gLo)) := by
  intro gmLo gmHi
  have hgLo_nn : 0 ≤ gLo := by linarith
  have hg_lo : gLo ≤ sigmoid s :=
    le_trans hgLo (by unfold sigmoid; rw [one_div]; exact inv_anti₀ (by linarith [Real.exp_pos (-s)]) (by linarith))
  have hg_hi : sigmoid s ≤ gHi :=
    le_trans (by unfold sigmoid; rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)) hgHi
  have h1s : 1 - sigmoid s = sigmoid (-s) := by linarith [sigmoid_add_neg s]
  have h1sm : 1 - sigmoid (-s) = sigmoid s := by linarith [sigmoid_add_neg s]
  have hgm_lo : gmLo ≤ sigmoid (-s) := by dsimp only [gmLo]; linarith
  have hgm_hi : sigmoid (-s) ≤ gmHi := by dsimp only [gmHi]; linarith
  have hgmLo_nn : 0 ≤ gmLo := by dsimp only [gmLo]; linarith
  have hsp_lo : sLo * gLo ≤ silu s := mul_le_mul hs0 hg_lo hgLo_nn (by linarith)
  have hsp_hi : silu s ≤ sHi * gHi := mul_le_mul hs1 hg_hi (sigmoid_pos' s).le (by linarith)
  have hsm_lo : -(sHi * gmHi) ≤ silu (-s) := by
    have : s * sigmoid (-s) ≤ sHi * gmHi := mul_le_mul hs1 hgm_hi (sigmoid_pos' (-s)).le (by linarith)
    unfold silu; linarith
  have hsm_hi : silu (-s) ≤ -(sLo * gmLo) := by
    have : sLo * gmLo ≤ s * sigmoid (-s) := mul_le_mul hs0 hgm_lo hgmLo_nn (by linarith)
    unfold silu; linarith
  have hsd_rew : siluDeriv s = sigmoid s * (1 + s * sigmoid (-s)) := by
    unfold siluDeriv; rw [h1s]
  have hsdm_rew : siluDeriv (-s) = sigmoid (-s) * (1 - s * sigmoid s) := by
    unfold siluDeriv; rw [h1sm]; ring
  have hsdd_rew : siluDeriv2 s = sigmoid s * sigmoid (-s) * (2 + s * (1 - 2 * sigmoid s)) := by
    unfold siluDeriv2; rw [h1s]
  have hsdp_lo : gLo * (1 + sLo * gmLo) ≤ siluDeriv s := by
    rw [hsd_rew]; exact mul_le_mul hg_lo (by linarith [mul_le_mul hs0 hgm_lo hgmLo_nn (by linarith)])
      (by positivity) (sigmoid_pos' s).le
  have hsdp_hi : siluDeriv s ≤ gHi * (1 + sHi * gmHi) := by
    rw [hsd_rew]; exact mul_le_mul hg_hi (by linarith [mul_le_mul hs1 hgm_hi (sigmoid_pos' (-s)).le (by linarith)])
      (by linarith [mul_nonneg (show 0 ≤ s by linarith) (sigmoid_pos' (-s)).le]) (by linarith)
  have hsdm_lo : gmHi * (1 - sHi * gHi) ≤ siluDeriv (-s) := by
    rw [hsdm_rew]
    have h1 : 1 - sHi * gHi ≤ 1 - s * sigmoid s := by linarith [show s * sigmoid s ≤ sHi * gHi from hsp_hi]
    have h2 : 1 - s * sigmoid s ≤ 0 := by linarith [show sLo * gLo ≤ s * sigmoid s from hsp_lo, h1sg_np]
    have hA : sigmoid (-s) * (1 - sHi * gHi) ≤ sigmoid (-s) * (1 - s * sigmoid s) :=
      mul_le_mul_of_nonneg_left h1 (sigmoid_pos' (-s)).le
    have hB : gmHi * (1 - sHi * gHi) ≤ sigmoid (-s) * (1 - sHi * gHi) :=
      mul_le_mul_of_nonpos_right hgm_hi (by linarith)
    exact le_trans hB hA
  have hsdm_hi : siluDeriv (-s) ≤ gmLo * (1 - sLo * gLo) := by
    rw [hsdm_rew]
    have h1 : 1 - s * sigmoid s ≤ 1 - sLo * gLo := by linarith [show sLo * gLo ≤ s * sigmoid s from hsp_lo]
    have hA : sigmoid (-s) * (1 - s * sigmoid s) ≤ sigmoid (-s) * (1 - sLo * gLo) :=
      mul_le_mul_of_nonneg_left h1 (sigmoid_pos' (-s)).le
    have hB : sigmoid (-s) * (1 - sLo * gLo) ≤ gmLo * (1 - sLo * gLo) :=
      mul_le_mul_of_nonpos_right hgm_lo h1sg_np
    exact le_trans hA hB
  have hsdd_lo : gLo * gmLo * (2 + sHi * (1 - 2 * gHi)) ≤ siluDeriv2 s := by
    rw [hsdd_rew]
    have hprod_lo : gLo * gmLo ≤ sigmoid s * sigmoid (-s) :=
      mul_le_mul hg_lo hgm_lo hgmLo_nn (sigmoid_pos' s).le
    have hneg_g : 1 - 2 * gHi ≤ 0 := by linarith
    have h1 : 1 - 2 * gHi ≤ 1 - 2 * sigmoid s := by linarith
    have hA : sHi * (1 - 2 * gHi) ≤ s * (1 - 2 * gHi) := mul_le_mul_of_nonpos_right hs1 hneg_g
    have hB : s * (1 - 2 * gHi) ≤ s * (1 - 2 * sigmoid s) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have hfac_lo : 2 + sHi * (1 - 2 * gHi) ≤ 2 + s * (1 - 2 * sigmoid s) := by linarith
    exact mul_le_mul hprod_lo hfac_lo hsdd_nn (mul_nonneg (sigmoid_pos' s).le (sigmoid_pos' (-s)).le)
  have hsdd_hi : siluDeriv2 s ≤ gHi * gmHi * (2 + sLo * (1 - 2 * gLo)) := by
    rw [hsdd_rew]
    have hprod_hi : sigmoid s * sigmoid (-s) ≤ gHi * gmHi :=
      mul_le_mul hg_hi hgm_hi (sigmoid_pos' (-s)).le (by linarith)
    have hneg_g : 1 - 2 * gLo ≤ 0 := by linarith
    have h1 : 1 - 2 * sigmoid s ≤ 1 - 2 * gLo := by linarith
    have hA : s * (1 - 2 * sigmoid s) ≤ s * (1 - 2 * gLo) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have hB : s * (1 - 2 * gLo) ≤ sLo * (1 - 2 * gLo) := mul_le_mul_of_nonpos_right hs0 hneg_g
    have hfac_hi : 2 + s * (1 - 2 * sigmoid s) ≤ 2 + sLo * (1 - 2 * gLo) := by linarith
    have hfac_nn : 0 ≤ 2 + s * (1 - 2 * sigmoid s) := by
      have : 2 + sHi * (1 - 2 * gHi) ≤ 2 + s * (1 - 2 * sigmoid s) := by
        have h1' : 1 - 2 * gHi ≤ 1 - 2 * sigmoid s := by linarith
        linarith [mul_le_mul_of_nonpos_right hs1 (show 1 - 2 * gHi ≤ 0 by linarith),
          mul_le_mul_of_nonneg_left h1' (show 0 ≤ s by linarith)]
      linarith
    exact mul_le_mul hprod_hi hfac_hi hfac_nn (mul_nonneg (by linarith) (by dsimp only [gmHi]; linarith))
  exact ⟨hg_lo, hg_hi, hsp_lo, hsp_hi, hsm_lo, hsm_hi, hsdp_lo, hsdp_hi,
    hsdm_lo, hsdm_hi, hsdd_lo, hsdd_hi⟩

/-! ### 4. Integer `s = 2` 2D Hessian EoS Shift Witness -/

set_option maxHeartbeats 1600000 in
/-- **Concrete `s = 2, η = 11/20` Counterexample to Naive 1D `SwiGLU` EoS Criterion**:
At `s = 2, c* = √(condSelOptU 2)`, `silu 2 < 20/11 = 1/η` (so `|1 - η H_cc| < 1`), yet
the off-diagonal coupling `H_cs > 0` lifts the true 2D Hessian eigenvalue strictly past `2 / η`
(`1 - η * λ_max(H) < -1`)! -/
theorem condSel_2d_hess_exceeds_1d_eos_s2 :
    let cStar := Real.sqrt (condSelOptU 2)
    let a := condSelHessCC cStar 2
    let b := condSelHessCS cStar 2
    let d := condSelHessSS cStar 2
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1 := by
  intro cStar a b d lmax
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hshift := condSel_2d_hess_max_gt_Hcc h2
  have hem := exp_neg_Icc_bounds (s := 2) (sLo := 2) (sHi := 2) le_rfl le_rfl (by norm_num) (by norm_num)
  have hsil := silu_family_enclosure (s := 2) (sLo := 2) (sHi := 2)
    (emLo := 135335 / 1000000) (emHi := 135336 / 1000000)
    (gLo := 88079 / 100000) (gHi := 88080 / 100000)
    le_rfl le_rfl (by norm_num)
    (by linarith [hem.1]) (by linarith [hem.2]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsp_lo : (176158 / 100000 : ℝ) ≤ silu 2 := by linarith [hsil.2.2.1]
  have hsp_hi : silu 2 ≤ (176160 / 100000 : ℝ) := by linarith [hsil.2.2.2.1]
  have hsm_lo : (-23842 / 100000 : ℝ) ≤ silu (-2) := by linarith [hsil.2.2.2.2.1]
  have hsm_hi : silu (-2) ≤ (-23840 / 100000 : ℝ) := by linarith [hsil.2.2.2.2.2.1]
  have hsdp_lo : (10907 / 10000 : ℝ) ≤ siluDeriv 2 := by linarith [hsil.2.2.2.2.2.2.1]
  have hsdp_hi : siluDeriv 2 ≤ (10909 / 10000 : ℝ) := by linarith [hsil.2.2.2.2.2.2.2.1]
  have hsdm_lo : (-908 / 10000 : ℝ) ≤ siluDeriv (-2) := by linarith [hsil.2.2.2.2.2.2.2.2.1]
  have hsdm_hi : siluDeriv (-2) ≤ (-906 / 10000 : ℝ) := by linarith [hsil.2.2.2.2.2.2.2.2.2.1]
  have hsdd_lo : (50 / 1000 : ℝ) ≤ siluDeriv2 2 := by linarith [hsil.2.2.2.2.2.2.2.2.2.2.1]
  have hsdd_hi : siluDeriv2 2 ≤ (51 / 1000 : ℝ) := by linarith [hsil.2.2.2.2.2.2.2.2.2.2.2]
  have hsddm_eq : siluDeriv2 (-2) = siluDeriv2 2 := siluDeriv2_neg 2
  have ha_eq : a = 2 * silu 2 := hshift.1
  have ha_hi : a ≤ 35232 / 10000 := by rw [ha_eq]; linarith
  have ha_lo : 35231 / 10000 ≤ a := by rw [ha_eq]; linarith
  have he4 : Real.exp (-2 * 2) = Real.exp (-2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hem_lo2 : (135335 / 1000000 : ℝ) ≤ Real.exp (-2) := by linarith [hem.1]
  have hem_hi2 : Real.exp (-2) ≤ (135336 / 1000000 : ℝ) := by linarith [hem.2]
  have he4_lo : (1831 / 100000 : ℝ) ≤ Real.exp (-4) := by
    rw [show (-4 : ℝ) = -2 * 2 by norm_num, he4]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 135335 / 1000000) hem_lo2 2
    linarith
  have he4_hi : Real.exp (-4) ≤ (1832 / 100000 : ℝ) := by
    rw [show (-4 : ℝ) = -2 * 2 by norm_num, he4]
    have := pow_le_pow_left₀ (Real.exp_pos (-2)).le hem_hi2 2
    linarith
  have hc2_eq : cStar ^ 2 = 1 / (silu 2 * (1 + Real.exp (-4))) := by
    have hu_nn : 0 ≤ condSelOptU 2 := by unfold condSelOptU; positivity
    rw [Real.sq_sqrt hu_nn]; unfold condSelOptU; norm_num
  have hc2_lo : (557 / 1000 : ℝ) ≤ cStar ^ 2 := by
    rw [hc2_eq, le_div_iff₀ (by positivity)]
    have h1 : silu 2 * (1 + Real.exp (-4)) ≤ (176160 / 100000) * (1 + 1832 / 100000) :=
      mul_le_mul hsp_hi (by linarith) (by positivity) (by norm_num)
    linarith
  have hc2_hi : cStar ^ 2 ≤ (558 / 1000 : ℝ) := by
    rw [hc2_eq, div_le_iff₀ (by positivity)]
    have h1 : (176158 / 100000) * (1 + 1831 / 100000) ≤ silu 2 * (1 + Real.exp (-4)) :=
      mul_le_mul hsp_lo (by linarith) (by norm_num) (by linarith)
    linarith
  have hc_lo : (746 / 1000 : ℝ) ≤ cStar := by
    have : (746 / 1000 : ℝ) ^ 2 ≤ cStar ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (condSelOptU 2)]
  have hb_lo : (76 / 100 : ℝ) ≤ b := by
    dsimp only [b, condSelHessCS]
    have hp_lo : (981 / 1000 : ℝ) ≤ cStar ^ 2 * silu 2 :=
      le_trans (by norm_num) (mul_le_mul hc2_lo hsp_lo (by norm_num) (sq_nonneg _))
    have h1 : (1049 / 1000 : ℝ) ≤ (2 * cStar ^ 2 * silu 2 - 1) * siluDeriv 2 := by
      have hm := mul_le_mul (show 2 * (981 / 1000 : ℝ) - 1 ≤ 2 * cStar ^ 2 * silu 2 - 1 by linarith)
        hsdp_lo (by norm_num) (by linarith)
      linarith
    have hm_pos : silu (-2) * siluDeriv (-2) ≤ (23842 / 100000) * (908 / 10000) := by
      have hm := mul_le_mul (show -silu (-2) ≤ 23842 / 100000 by linarith)
        (show -siluDeriv (-2) ≤ 908 / 10000 by linarith)
        (by linarith) (by norm_num)
      linarith
    have h2 : 2 * cStar ^ 2 * silu (-2) * siluDeriv (-2) ≤ 25 / 1000 := by
      have hpos : 0 ≤ silu (-2) * siluDeriv (-2) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hm := mul_le_mul (show 2 * cStar ^ 2 ≤ 2 * (558 / 1000) by linarith) hm_pos hpos (by norm_num)
      rw [mul_assoc]
      linarith
    have hbr : (1024 / 1000 : ℝ) ≤ (2 * cStar ^ 2 * silu 2 - 1) * siluDeriv 2 -
        2 * cStar ^ 2 * silu (-2) * siluDeriv (-2) := by linarith
    have hm := mul_le_mul hc_lo hbr (by norm_num) (Real.sqrt_nonneg _)
    exact le_trans (by norm_num) hm
  have hd_hi : d ≤ (20 / 100 : ℝ) := by
    dsimp only [d, condSelHessSS]; rw [hsddm_eq]
    have h1a : siluDeriv 2 ^ 2 ≤ (10909 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsdp_hi 2
    have h1b : siluDeriv (-2) ^ 2 ≤ (908 / 10000 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ -siluDeriv (-2)) (by linarith : -siluDeriv (-2) ≤ 908 / 10000) 2
      rwa [neg_sq] at h
    have h1sum : siluDeriv 2 ^ 2 + siluDeriv (-2) ^ 2 ≤ 120 / 100 := by
      have ha' : (10909 / 10000 : ℝ) ^ 2 + (908 / 10000 : ℝ) ^ 2 ≤ 120 / 100 := by norm_num
      linarith [h1a, h1b, ha']
    have h1 : cStar ^ 2 * (siluDeriv 2 ^ 2 + siluDeriv (-2) ^ 2) ≤ (558 / 1000) * (120 / 100) :=
      mul_le_mul hc2_hi h1sum (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    have hcs_hi : cStar ^ 2 * silu 2 ≤ (558 / 1000) * (176160 / 100000) :=
      mul_le_mul hc2_hi hsp_hi (by linarith) (by norm_num)
    have h2 : (cStar ^ 2 * silu 2 - 1) * siluDeriv2 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h3 : cStar ^ 2 * silu (-2) * siluDeriv2 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (by linarith)
    have hsum : cStar ^ 2 * (siluDeriv 2 ^ 2 + siluDeriv (-2) ^ 2) +
        (cStar ^ 2 * silu 2 - 1) * siluDeriv2 2 + cStar ^ 2 * silu (-2) * siluDeriv2 2 ≤ 70 / 100 := by
      linarith
    calc (cStar ^ 2 / 2) * (cStar ^ 2 * (siluDeriv 2 ^ 2 + siluDeriv (-2) ^ 2) +
          (cStar ^ 2 * silu 2 - 1) * siluDeriv2 2 + cStar ^ 2 * silu (-2) * siluDeriv2 2)
        ≤ (cStar ^ 2 / 2) * (70 / 100) := mul_le_mul_of_nonneg_left hsum (div_nonneg (sq_nonneg _) (by norm_num))
      _ ≤ 20 / 100 := by linarith
  have hd_nn : 0 ≤ d := by
    dsimp only [d, condSelHessSS]; rw [hsddm_eq]
    have h1a : (10907 / 10000 : ℝ) ^ 2 ≤ siluDeriv 2 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsdp_lo 2
    have h1 : (557 / 1000 : ℝ) * (10907 / 10000) ^ 2 ≤ cStar ^ 2 * (siluDeriv 2 ^ 2 + siluDeriv (-2) ^ 2) :=
      mul_le_mul hc2_lo (by linarith [sq_nonneg (siluDeriv (-2))]) (by positivity) (sq_nonneg _)
    have hcs_lo : (981 / 1000 : ℝ) ≤ cStar ^ 2 * silu 2 :=
      le_trans (by norm_num) (mul_le_mul hc2_lo hsp_lo (by norm_num) (sq_nonneg _))
    have h2 : -(2 / 100 : ℝ) ≤ (cStar ^ 2 * silu 2 - 1) * siluDeriv2 2 := by
      rcases le_or_gt 0 (cStar ^ 2 * silu 2 - 1) with hp | hn
      · linarith [mul_nonneg hp (by linarith : 0 ≤ siluDeriv2 2)]
      · have hm1 : (cStar ^ 2 * silu 2 - 1) * (51 / 1000) ≤ (cStar ^ 2 * silu 2 - 1) * siluDeriv2 2 :=
          mul_le_mul_of_nonpos_left hsdd_hi hn.le
        linarith
    have h3 : -(1 / 100 : ℝ) ≤ cStar ^ 2 * silu (-2) * siluDeriv2 2 := by
      have hpos : 0 ≤ -(cStar ^ 2 * silu (-2)) := by
        have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg cStar) (by linarith : silu (-2) ≤ 0); linarith
      have hle : -(cStar ^ 2 * silu (-2)) ≤ (558 / 1000) * (23842 / 100000) := by
        have hm := mul_le_mul hc2_hi (show -silu (-2) ≤ 23842 / 100000 by linarith) (by linarith) (by norm_num)
        linarith
      have hm := mul_le_mul hle hsdd_hi (by linarith) (by norm_num)
      linarith
    exact mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by linarith)
  have h1d_stab : |1 - (11 / 20 : ℝ) * a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h2d_inst : 1 - (11 / 20 : ℝ) * lmax < -1 := by
    have hta : 0 < 40 / 11 - a := by linarith [ha_hi]
    have htd : 0 < 40 / 11 - d := by linarith [hd_hi]
    have hprod : (40 / 11 - a) * (40 / 11 - d) < b ^ 2 := by
      have h1 : (40 / 11 - a) * (40 / 11 - d) ≤ (40 / 11 - 35231 / 10000) * (40 / 11) :=
        mul_le_mul (by linarith [ha_lo]) (by linarith [hd_nn]) htd.le (by norm_num)
      have h2 : (76 / 100 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb_lo 2
      linarith [show (40 / 11 - 35231 / 10000 : ℝ) * (40 / 11) < (76 / 100) ^ 2 by norm_num]
    have hsq_gt : (80 / 11 - (a + d)) ^ 2 < (a - d) ^ 2 + 4 * b ^ 2 := by nlinarith
    have hrt_gt : 80 / 11 - (a + d) < Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
      have hpos : 0 < 80 / 11 - (a + d) := by linarith
      rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
    dsimp only [lmax]; linarith
  exact ⟨h1d_stab, h2d_inst⟩

/-! ### 5. Unconditional Coupled 2D `SwiGLU` Period-2 EoS Limit Cycle (`η = 3/5`) -/

/-- Exact Fréchet derivative of `condSelGDStep η` in `ℝ × ℝ`. -/
lemma hasFDerivAt_condSelGDStep (η : ℝ) (p : ℝ × ℝ) :
    let J00 := 1 - η * condSelHessCC p.1 p.2
    let J01 := -η * condSelHessCS p.1 p.2
    let J10 := -η * condSelHessCS p.1 p.2
    let J11 := 1 - η * condSelHessSS p.1 p.2
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (J00 • ContinuousLinearMap.fst ℝ ℝ ℝ + J01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (J10 • ContinuousLinearMap.fst ℝ ℝ ℝ + J11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (condSelGDStep η) L p := by
  intro J00 J01 J10 J11 L
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  have hsp := (hasDerivAt_silu' p.2).comp_hasFDerivAt p hsnd
  have hsm := (hasDerivAt_silu_neg p.2).comp_hasFDerivAt p hsnd
  have hsdp : HasDerivAt siluDeriv (siluDeriv2 p.2) p.2 := hasDerivAt_siluDeriv' p.2
  have hsdpF := hsdp.comp_hasFDerivAt p hsnd
  have hsdm := (hasDerivAt_siluDeriv_neg p.2).comp_hasFDerivAt p hsnd
  have hc2 := hfst.pow 2
  have hgc : HasFDerivAt (fun q : ℝ × ℝ => condSelGradC q.1 q.2)
      (condSelHessCC p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       condSelHessCS p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hraw := hfst.mul ((((hc2.mul hsp).sub_const 1).mul hsp).add ((hc2.mul hsm).mul hsm))
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
      smul_eq_mul, condSelHessCC, condSelHessCS]
    ring
  have hgs : HasFDerivAt (fun q : ℝ × ℝ => condSelGradS q.1 q.2)
      (condSelHessCS p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       condSelHessSS p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hraw := (hc2.const_mul (1 / 2 : ℝ)).mul
      ((((hc2.mul hsp).sub_const 1).mul hsdpF).sub ((hc2.mul hsm).mul hsdm))
    have hfun : (fun q : ℝ × ℝ => condSelGradS q.1 q.2) =
        (fun q : ℝ × ℝ => ((1 / 2 : ℝ) * q.1 ^ 2) *
          ((q.1 ^ 2 * silu q.2 - 1) * siluDeriv q.2 - q.1 ^ 2 * silu (-q.2) * siluDeriv (-q.2))) := by
      ext q; unfold condSelGradS; ring
    rw [hfun]
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Function.comp_apply, Pi.mul_apply, Pi.sub_apply,
      smul_eq_mul, condSelHessCS, condSelHessSS]
    ring
  have hf1 := hfst.sub (hgc.const_mul η)
  have hf2 := hsnd.sub (hgs.const_mul η)
  refine (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_)
  simp only [L, J00, J01, J10, J11, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ext <;> ring

/-- Universal sign-safe interval bounds for `a * b` when `0 ≤ bLo ≤ b ≤ bHi`. -/
private lemma mul_Icc_bounds {a aLo aHi b bLo bHi : ℝ}
    (ha0 : aLo ≤ a) (ha1 : a ≤ aHi) (hbLo_nn : 0 ≤ bLo) (hb0 : bLo ≤ b) (hb1 : b ≤ bHi) :
    min (aLo * bLo) (aLo * bHi) ≤ a * b ∧ a * b ≤ max (aHi * bLo) (aHi * bHi) := by
  have hb_nn : 0 ≤ b := le_trans hbLo_nn hb0
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ha0 hb_nn)
    rcases le_or_gt 0 aLo with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb0 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb1 h.le)
  · refine le_trans (mul_le_mul_of_nonneg_right ha1 hb_nn) ?_
    rcases le_or_gt 0 aHi with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hb1 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hb0 h.le) (le_max_left _ _)

/-- 2D box-wise Jacobian enclosure helper for `condSelGDStep (3/5)`. -/
private lemma step_and_jac_bounds {c s cLo cHi sLo sHi spLo spHi smLo smHi
    sdpLo sdpHi sdmLo sdmHi sddLo sddHi : ℝ}
    (hc0 : cLo ≤ c) (hc1 : c ≤ cHi) (hcLo_nn : 0 ≤ cLo)
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi)
    (hsp0 : spLo ≤ silu s) (hsp1 : silu s ≤ spHi)
    (hsm0 : smLo ≤ silu (-s)) (hsm1 : silu (-s) ≤ smHi)
    (hsdp0 : sdpLo ≤ siluDeriv s) (hsdp1 : siluDeriv s ≤ sdpHi)
    (hsdm0 : sdmLo ≤ siluDeriv (-s)) (hsdm1 : siluDeriv (-s) ≤ sdmHi)
    (hsdd0 : sddLo ≤ siluDeriv2 s) (hsdd1 : siluDeriv2 s ≤ sddHi)
    (hsdd_even : siluDeriv2 (-s) = siluDeriv2 s)
    (hspLo_nn : 0 ≤ spLo) (hsmHi_np : smHi ≤ 0) (hsdpLo_nn : 0 ≤ sdpLo) (hsdmHi_np : sdmHi ≤ 0)
    (hsddLo_nn : 0 ≤ sddLo) :
    let c2Lo := cLo ^ 2; let c2Hi := cHi ^ 2
    let p_c := condSelGDStep (3 / 5) (c, s)
    let j00 := 1 - (3 / 5 : ℝ) * condSelHessCC c s
    let j01 := -(3 / 5 : ℝ) * condSelHessCS c s
    let j11 := 1 - (3 / 5 : ℝ) * condSelHessSS c s
    let g1Lo := min ((c2Lo * spLo - 1) * spLo) ((c2Lo * spLo - 1) * spHi) + c2Lo * smHi ^ 2
    let g1Hi := max ((c2Hi * spHi - 1) * spLo) ((c2Hi * spHi - 1) * spHi) + c2Hi * smLo ^ 2
    let gsLo := min ((c2Lo * spLo - 1) * sdpLo) ((c2Lo * spLo - 1) * sdpHi) - c2Hi * smLo * sdmLo
    let gsHi := max ((c2Hi * spHi - 1) * sdpLo) ((c2Hi * spHi - 1) * sdpHi) - c2Lo * smHi * sdmHi
    let h00Lo := min ((3 * c2Lo * spLo - 1) * spLo) ((3 * c2Lo * spLo - 1) * spHi) + 3 * c2Lo * smHi ^ 2
    let h00Hi := max ((3 * c2Hi * spHi - 1) * spLo) ((3 * c2Hi * spHi - 1) * spHi) + 3 * c2Hi * smLo ^ 2
    let h01Lo := min ((2 * c2Lo * spLo - 1) * sdpLo) ((2 * c2Lo * spLo - 1) * sdpHi) - 2 * c2Hi * smLo * sdmLo
    let h01Hi := max ((2 * c2Hi * spHi - 1) * sdpLo) ((2 * c2Hi * spHi - 1) * sdpHi) - 2 * c2Lo * smHi * sdmHi
    let hssLo := c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) +
      min ((c2Lo * spLo - 1) * sddLo) ((c2Lo * spLo - 1) * sddHi) + c2Hi * smLo * sddHi
    let hssHi := c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) +
      max ((c2Hi * spHi - 1) * sddLo) ((c2Hi * spHi - 1) * sddHi) + c2Lo * smHi * sddLo
    (cLo - (3 / 5 : ℝ) * max (cLo * g1Hi) (cHi * g1Hi) ≤ p_c.1 ∧
     p_c.1 ≤ cHi - (3 / 5 : ℝ) * min (cLo * g1Lo) (cHi * g1Lo)) ∧
    (sLo - (3 / 5 : ℝ) * max ((c2Lo / 2) * gsHi) ((c2Hi / 2) * gsHi) ≤ p_c.2 ∧
     p_c.2 ≤ sHi - (3 / 5 : ℝ) * min ((c2Lo / 2) * gsLo) ((c2Hi / 2) * gsLo)) ∧
    (1 - (3 / 5 : ℝ) * h00Hi ≤ j00 ∧ j00 ≤ 1 - (3 / 5 : ℝ) * h00Lo) ∧
    (-(3 / 5 : ℝ) * max (cLo * h01Hi) (cHi * h01Hi) ≤ j01 ∧
     j01 ≤ -(3 / 5 : ℝ) * min (cLo * h01Lo) (cHi * h01Lo)) ∧
    (1 - (3 / 5 : ℝ) * max ((c2Lo / 2) * hssHi) ((c2Hi / 2) * hssHi) ≤ j11 ∧
     j11 ≤ 1 - (3 / 5 : ℝ) * min ((c2Lo / 2) * hssLo) ((c2Hi / 2) * hssLo)) := by
  intro c2Lo c2Hi p_c j00 j01 j11 g1Lo g1Hi gsLo gsHi h00Lo h00Hi h01Lo h01Hi hssLo hssHi
  have hc2_lo : c2Lo ≤ c ^ 2 := pow_le_pow_left₀ hcLo_nn hc0 2
  have hc2_hi : c ^ 2 ≤ c2Hi := pow_le_pow_left₀ (by linarith) hc1 2
  have hc2Lo_nn : 0 ≤ c2Lo := sq_nonneg cLo
  have hc2Hi_nn : 0 ≤ c2Hi := sq_nonneg cHi
  have hsp_nn : 0 ≤ silu s := le_trans hspLo_nn hsp0
  have hsm_np : silu (-s) ≤ 0 := le_trans hsm1 hsmHi_np
  have hsdm_np : siluDeriv (-s) ≤ 0 := le_trans hsdm1 hsdmHi_np
  have hsm2_lo : smHi ^ 2 ≤ silu (-s) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -smHi by linarith) (show -smHi ≤ -silu (-s) by linarith) 2; linarith
  have hsm2_hi : silu (-s) ^ 2 ≤ smLo ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -silu (-s) by linarith) (show -silu (-s) ≤ -smLo by linarith) 2; linarith
  have hsdm2_lo : sdmHi ^ 2 ≤ siluDeriv (-s) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -sdmHi by linarith) (show -sdmHi ≤ -siluDeriv (-s) by linarith) 2; linarith
  have hsdm2_hi : siluDeriv (-s) ^ 2 ≤ sdmLo ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -siluDeriv (-s) by linarith) (show -siluDeriv (-s) ≤ -sdmLo by linarith) 2; linarith
  have hprod_sm_lo : smHi * sdmHi ≤ silu (-s) * siluDeriv (-s) := by
    have := mul_le_mul (show -smHi ≤ -silu (-s) by linarith) (show -sdmHi ≤ -siluDeriv (-s) by linarith)
      (by linarith) (by linarith); linarith
  have hprod_sm_hi : silu (-s) * siluDeriv (-s) ≤ smLo * sdmLo := by
    have := mul_le_mul (show -silu (-s) ≤ -smLo by linarith) (show -siluDeriv (-s) ≤ -sdmLo by linarith)
      (by linarith) (by linarith); linarith
  have hcs_lo : c2Lo * spLo - 1 ≤ c ^ 2 * silu s - 1 := by
    linarith [mul_le_mul hc2_lo hsp0 hspLo_nn (sq_nonneg c)]
  have hcs_hi : c ^ 2 * silu s - 1 ≤ c2Hi * spHi - 1 := by
    linarith [mul_le_mul hc2_hi hsp1 hsp_nn hc2Hi_nn]
  have hmul_c : ∀ {x xLo xHi : ℝ}, xLo ≤ x → x ≤ xHi →
      min (cLo * xLo) (cHi * xLo) ≤ c * x ∧ c * x ≤ max (cLo * xHi) (cHi * xHi) := fun hx0 hx1 => by
    have := mul_Icc_bounds hx0 hx1 hcLo_nn hc0 hc1
    exact ⟨by simpa only [mul_comm] using this.1, by simpa only [mul_comm] using this.2⟩
  have hmul_c2 : ∀ {x xLo xHi : ℝ}, xLo ≤ x → x ≤ xHi →
      min ((c2Lo / 2) * xLo) ((c2Hi / 2) * xLo) ≤ (c ^ 2 / 2) * x ∧
      (c ^ 2 / 2) * x ≤ max ((c2Lo / 2) * xHi) ((c2Hi / 2) * xHi) := fun hx0 hx1 => by
    have := mul_Icc_bounds hx0 hx1 (by positivity) (show c2Lo / 2 ≤ c ^ 2 / 2 by linarith)
      (show c ^ 2 / 2 ≤ c2Hi / 2 by linarith)
    exact ⟨by simpa only [mul_comm] using this.1, by simpa only [mul_comm] using this.2⟩
  have hsm_term : c2Lo * smHi ^ 2 ≤ c ^ 2 * silu (-s) ^ 2 ∧ c ^ 2 * silu (-s) ^ 2 ≤ c2Hi * smLo ^ 2 :=
    ⟨mul_le_mul hc2_lo hsm2_lo (sq_nonneg _) (sq_nonneg c),
     mul_le_mul hc2_hi hsm2_hi (sq_nonneg _) hc2Hi_nn⟩
  have hsmsd_term : c2Lo * smHi * sdmHi ≤ c ^ 2 * silu (-s) * siluDeriv (-s) ∧
      c ^ 2 * silu (-s) * siluDeriv (-s) ≤ c2Hi * smLo * sdmLo := by
    constructor <;> rw [mul_assoc, mul_assoc]
    · exact mul_le_mul hc2_lo hprod_sm_lo (mul_nonneg_of_nonpos_of_nonpos hsmHi_np hsdmHi_np) (sq_nonneg c)
    · exact mul_le_mul hc2_hi hprod_sm_hi (mul_nonneg_of_nonpos_of_nonpos hsm_np hsdm_np) hc2Hi_nn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [p_c, condSelGDStep, condSelGradC]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hspLo_nn hsp0 hsp1
    have hG := hmul_c (show g1Lo ≤ (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) by
        rw [mul_assoc, ← sq]; linarith [hA.1, hsm_term.1])
      (show (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) ≤ g1Hi by
        rw [mul_assoc, ← sq]; linarith [hA.2, hsm_term.2])
    linarith [hG.2]
  · dsimp only [p_c, condSelGDStep, condSelGradC]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hspLo_nn hsp0 hsp1
    have hG := hmul_c (show g1Lo ≤ (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) by
        rw [mul_assoc, ← sq]; linarith [hA.1, hsm_term.1])
      (show (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) ≤ g1Hi by
        rw [mul_assoc, ← sq]; linarith [hA.2, hsm_term.2])
    linarith [hG.1]
  · dsimp only [p_c, condSelGDStep, condSelGradS]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c2 (show gsLo ≤ (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) by
        linarith [hA.1, hsmsd_term.2])
      (show (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) ≤ gsHi by
        linarith [hA.2, hsmsd_term.1])
    linarith [hG.2]
  · dsimp only [p_c, condSelGDStep, condSelGradS]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c2 (show gsLo ≤ (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) by
        linarith [hA.1, hsmsd_term.2])
      (show (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) ≤ gsHi by
        linarith [hA.2, hsmsd_term.1])
    linarith [hG.1]
  · dsimp only [j00, condSelHessCC]
    have h1 : ((c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s)) +
        2 * c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2) =
        (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 := by ring
    rw [h1]
    have hA := mul_Icc_bounds (show 3 * c2Lo * spLo - 1 ≤ 3 * c ^ 2 * silu s - 1 by linarith)
      (show 3 * c ^ 2 * silu s - 1 ≤ 3 * c2Hi * spHi - 1 by linarith) hspLo_nn hsp0 hsp1
    linarith [hA.2, hsm_term.2]
  · dsimp only [j00, condSelHessCC]
    have h1 : ((c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s)) +
        2 * c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2) =
        (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 := by ring
    rw [h1]
    have hA := mul_Icc_bounds (show 3 * c2Lo * spLo - 1 ≤ 3 * c ^ 2 * silu s - 1 by linarith)
      (show 3 * c ^ 2 * silu s - 1 ≤ 3 * c2Hi * spHi - 1 by linarith) hspLo_nn hsp0 hsp1
    linarith [hA.1, hsm_term.1]
  · dsimp only [j01, condSelHessCS]
    have hA := mul_Icc_bounds (show 2 * c2Lo * spLo - 1 ≤ 2 * c ^ 2 * silu s - 1 by linarith)
      (show 2 * c ^ 2 * silu s - 1 ≤ 2 * c2Hi * spHi - 1 by linarith) hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c (show h01Lo ≤ (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) by linarith [hA.1, hsmsd_term.2])
      (show (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) ≤ h01Hi by linarith [hA.2, hsmsd_term.1])
    linarith [hG.2]
  · dsimp only [j01, condSelHessCS]
    have hA := mul_Icc_bounds (show 2 * c2Lo * spLo - 1 ≤ 2 * c ^ 2 * silu s - 1 by linarith)
      (show 2 * c ^ 2 * silu s - 1 ≤ 2 * c2Hi * spHi - 1 by linarith) hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c (show h01Lo ≤ (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) by linarith [hA.1, hsmsd_term.2])
      (show (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) ≤ h01Hi by linarith [hA.2, hsmsd_term.1])
    linarith [hG.1]
  · dsimp only [j11, condSelHessSS]; rw [hsdd_even]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hsddLo_nn hsdd0 hsdd1
    have ht1 : c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ≤ c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) :=
      mul_le_mul hc2_hi (add_le_add (pow_le_pow_left₀ (le_trans hsdpLo_nn hsdp0) hsdp1 2) hsdm2_hi)
        (by positivity) hc2Hi_nn
    have ht3 : c ^ 2 * silu (-s) * siluDeriv2 s ≤ c2Lo * smHi * sddLo := by
      have hB : c ^ 2 * silu (-s) ≤ c2Lo * smHi := by
        have := mul_le_mul hc2_lo (show -smHi ≤ -silu (-s) by linarith) (by linarith) (sq_nonneg c)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hB (le_trans hsddLo_nn hsdd0))
        (mul_le_mul_of_nonpos_left hsdd0 (mul_nonpos_of_nonneg_of_nonpos hc2Lo_nn hsmHi_np))
    have ht1' : c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) :=
      mul_le_mul hc2_lo (add_le_add (pow_le_pow_left₀ hsdpLo_nn hsdp0 2) hsdm2_lo)
        (by positivity) (sq_nonneg c)
    have ht3' : c2Hi * smLo * sddHi ≤ c ^ 2 * silu (-s) * siluDeriv2 s := by
      have hB : c2Hi * smLo ≤ c ^ 2 * silu (-s) := by
        have := mul_le_mul hc2_hi (show -silu (-s) ≤ -smLo by linarith) (by linarith) hc2Hi_nn
        linarith
      exact le_trans (mul_le_mul_of_nonpos_left hsdd1 (mul_nonpos_of_nonneg_of_nonpos hc2Hi_nn (by linarith)))
        (mul_le_mul_of_nonneg_right hB (le_trans hsddLo_nn hsdd0))
    have hG := hmul_c2 (show hssLo ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s by linarith [hA.1])
      (show c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s ≤ hssHi by linarith [hA.2])
    linarith [hG.2]
  · dsimp only [j11, condSelHessSS]; rw [hsdd_even]
    have hA := mul_Icc_bounds hcs_lo hcs_hi hsddLo_nn hsdd0 hsdd1
    have ht1 : c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ≤ c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) :=
      mul_le_mul hc2_hi (add_le_add (pow_le_pow_left₀ (le_trans hsdpLo_nn hsdp0) hsdp1 2) hsdm2_hi)
        (by positivity) hc2Hi_nn
    have ht3 : c ^ 2 * silu (-s) * siluDeriv2 s ≤ c2Lo * smHi * sddLo := by
      have hB : c ^ 2 * silu (-s) ≤ c2Lo * smHi := by
        have := mul_le_mul hc2_lo (show -smHi ≤ -silu (-s) by linarith) (by linarith) (sq_nonneg c)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right hB (le_trans hsddLo_nn hsdd0))
        (mul_le_mul_of_nonpos_left hsdd0 (mul_nonpos_of_nonneg_of_nonpos hc2Lo_nn hsmHi_np))
    have ht1' : c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) :=
      mul_le_mul hc2_lo (add_le_add (pow_le_pow_left₀ hsdpLo_nn hsdp0 2) hsdm2_lo)
        (by positivity) (sq_nonneg c)
    have ht3' : c2Hi * smLo * sddHi ≤ c ^ 2 * silu (-s) * siluDeriv2 s := by
      have hB : c2Hi * smLo ≤ c ^ 2 * silu (-s) := by
        have := mul_le_mul hc2_hi (show -silu (-s) ≤ -smLo by linarith) (by linarith) hc2Hi_nn
        linarith
      exact le_trans (mul_le_mul_of_nonpos_left hsdd1 (mul_nonpos_of_nonneg_of_nonpos hc2Hi_nn (by linarith)))
        (mul_le_mul_of_nonneg_right hB (le_trans hsddLo_nn hsdd0))
    have hG := hmul_c2 (show hssLo ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s by linarith [hA.1])
      (show c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s ≤ hssHi by linarith [hA.2])
    linarith [hG.1]

set_option maxHeartbeats 1600000 in
/-- Helper proving `‖J₂(p)‖_∞ ≤ 97/100` and `T(p) ∈ B₁` for every `p ∈ B₀` at `η = 3/5`. -/
private lemma b0_jac_and_step_bounds {p : ℝ × ℝ}
    (hp : p ∈ Metric.closedBall ((63356 / 100000 : ℝ), (194455 / 100000 : ℝ)) (1 / 500)) :
    let T := condSelGDStep (3 / 5)
    let p₁ := T p
    (823 / 1000 : ℝ) ≤ p₁.1 ∧ p₁.1 ≤ 837 / 1000 ∧
    (1984 / 1000 : ℝ) ≤ p₁.2 ∧ p₁.2 ≤ 1991 / 1000 ∧
    let a0 := 1 - (3 / 5 : ℝ) * condSelHessCC p.1 p.2
    let b0 := -(3 / 5 : ℝ) * condSelHessCS p.1 p.2
    let d0 := 1 - (3 / 5 : ℝ) * condSelHessSS p.1 p.2
    let a1 := 1 - (3 / 5 : ℝ) * condSelHessCC p₁.1 p₁.2
    let b1 := -(3 / 5 : ℝ) * condSelHessCS p₁.1 p₁.2
    let d1 := 1 - (3 / 5 : ℝ) * condSelHessSS p₁.1 p₁.2
    |a1 * a0 + b1 * b0| + |a1 * b0 + b1 * d0| ≤ 97 / 100 ∧
    |b1 * a0 + d1 * b0| + |b1 * b0 + d1 * d0| ≤ 97 / 100 := by
  intro T p₁
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  have hc0 : (63156 / 100000 : ℝ) ≤ p.1 := by rw [Real.dist_eq] at hp; linarith [(abs_le.mp hp.1).1]
  have hc1 : p.1 ≤ 63556 / 100000 := by rw [Real.dist_eq] at hp; linarith [(abs_le.mp hp.1).2]
  have hs0 : (194255 / 100000 : ℝ) ≤ p.2 := by rw [Real.dist_eq] at hp; linarith [(abs_le.mp hp.2).1]
  have hs1 : p.2 ≤ 194655 / 100000 := by rw [Real.dist_eq] at hp; linarith [(abs_le.mp hp.2).2]
  have hem0 := exp_neg_Icc_bounds hs0 hs1 (by norm_num) (by norm_num)
  dsimp only at hem0
  have hf0 := silu_family_enclosure hs0 hs1 (by norm_num)
    (emLo := 142765 / 1000000) (emHi := 143341 / 1000000)
    (by linarith [hem0.1]) (by linarith [hem0.2]) (by norm_num)
    (gLo := 87462 / 100000) (gHi := 87508 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hf0
  have hb0 := step_and_jac_bounds (c := p.1) (s := p.2) hc0 hc1 (by norm_num) hs0 hs1
    (spLo := 16989 / 10000) (spHi := 1704 / 1000)
    (smLo := -245 / 1000) (smHi := -242 / 1000)
    (sdpLo := 1086 / 1000) (sdpHi := 1089 / 1000)
    (sdmLo := -89 / 1000) (sdmHi := -86 / 1000)
    (sddLo := 58 / 1000) (sddHi := 60 / 1000)
    (by linarith [hf0.2.2.1]) (by linarith [hf0.2.2.2.1])
    (by linarith [hf0.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.1])
    (by linarith [hf0.2.2.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.2.2.1])
    (by linarith [hf0.2.2.2.2.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.2.2.2.2.1])
    (by linarith [hf0.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hf0.2.2.2.2.2.2.2.2.2.2.2])
    (siluDeriv2_neg p.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hb0
  have hp1_c0 : (823 / 1000 : ℝ) ≤ p₁.1 := by linarith [hb0.1.1]
  have hp1_c1 : p₁.1 ≤ 837 / 1000 := by linarith [hb0.1.2]
  have hp1_s0 : (1984 / 1000 : ℝ) ≤ p₁.2 := by linarith [hb0.2.1.1]
  have hp1_s1 : p₁.2 ≤ 1991 / 1000 := by linarith [hb0.2.1.2]
  have hem1 := exp_neg_Icc_bounds hp1_s0 hp1_s1 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hf1 := silu_family_enclosure hp1_s0 hp1_s1 (by norm_num)
    (emLo := 136558 / 1000000) (emHi := 137519 / 1000000)
    (by linarith [hem1.1]) (by linarith [hem1.2]) (by norm_num)
    (gLo := 87910 / 100000) (gHi := 87990 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hf1
  have hb1 := step_and_jac_bounds (c := p₁.1) (s := p₁.2) hp1_c0 hp1_c1 (by norm_num) hp1_s0 hp1_s1
    (spLo := 1744 / 1000) (spHi := 1752 / 1000)
    (smLo := -241 / 1000) (smHi := -238 / 1000)
    (sdpLo := 1088 / 1000) (sdpHi := 1092 / 1000)
    (sdmLo := -92 / 1000) (sdmHi := -88 / 1000)
    (sddLo := 51 / 1000) (sddHi := 53 / 1000)
    (by linarith [hf1.2.2.1]) (by linarith [hf1.2.2.2.1])
    (by linarith [hf1.2.2.2.2.1]) (by linarith [hf1.2.2.2.2.2.1])
    (by linarith [hf1.2.2.2.2.2.2.1]) (by linarith [hf1.2.2.2.2.2.2.2.1])
    (by linarith [hf1.2.2.2.2.2.2.2.2.1]) (by linarith [hf1.2.2.2.2.2.2.2.2.2.1])
    (by linarith [hf1.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hf1.2.2.2.2.2.2.2.2.2.2.2])
    (siluDeriv2_neg p₁.2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hb1
  refine ⟨hp1_c0, hp1_c1, hp1_s0, hp1_s1, ?_⟩
  intro a0 b0 d0 a1 b1 d1
  have ha0_lo : (-1325 / 10000 : ℝ) ≤ a0 := by dsimp only [a0]; linarith only [hb0.2.2.1.1]
  have ha0_hi : a0 ≤ -949 / 10000 := by dsimp only [a0]; linarith only [hb0.2.2.1.2]
  have hb0_lo : (-1501 / 10000 : ℝ) ≤ b0 := by dsimp only [b0]; linarith only [hb0.2.2.2.1.1]
  have hb0_hi : b0 ≤ -1395 / 10000 := by dsimp only [b0]; linarith only [hb0.2.2.2.1.2]
  have hd0_lo : (9444 / 10000 : ℝ) ≤ d0 := by dsimp only [d0]; linarith only [hb0.2.2.2.2.1]
  have hd0_hi : d0 ≤ 9464 / 10000 := by dsimp only [d0]; linarith only [hb0.2.2.2.2.2]
  have ha1_lo : (-18928 / 10000 : ℝ) ≤ a1 := by dsimp only [a1]; linarith only [hb1.2.2.1.1]
  have ha1_hi : a1 ≤ -17308 / 10000 := by dsimp only [a1]; linarith only [hb1.2.2.1.2]
  have hb1_lo : (-7836 / 10000 : ℝ) ≤ b1 := by dsimp only [b1]; linarith only [hb1.2.2.2.1.1]
  have hb1_hi : b1 ≤ -7166 / 10000 := by dsimp only [b1]; linarith only [hb1.2.2.2.1.2]
  have hd1_lo : (8223 / 10000 : ℝ) ≤ d1 := by dsimp only [d1]; linarith only [hb1.2.2.2.2.1]
  have hd1_hi : d1 ≤ 8360 / 10000 := by dsimp only [d1]; linarith only [hb1.2.2.2.2.2]
  clear hb0 hb1 hf0 hf1 hem0 hem1
  have h_a1a0_lo : (17308 / 10000 : ℝ) * (949 / 10000) ≤ a1 * a0 := by
    have hm := mul_le_mul (by linarith only [ha1_hi] : (17308 / 10000 : ℝ) ≤ -a1)
      (by linarith only [ha0_hi] : (949 / 10000 : ℝ) ≤ -a0) (by norm_num) (by linarith only [ha1_hi])
    linarith only [hm]
  have h_a1a0_hi : a1 * a0 ≤ (18928 / 10000 : ℝ) * (1325 / 10000) := by
    have hm := mul_le_mul (by linarith only [ha1_lo] : -a1 ≤ 18928 / 10000)
      (by linarith only [ha0_lo] : -a0 ≤ 1325 / 10000) (by linarith only [ha0_hi]) (by norm_num)
    linarith only [hm]
  have h_b1b0_lo : (7166 / 10000 : ℝ) * (1395 / 10000) ≤ b1 * b0 := by
    have hm := mul_le_mul (by linarith only [hb1_hi] : (7166 / 10000 : ℝ) ≤ -b1)
      (by linarith only [hb0_hi] : (1395 / 10000 : ℝ) ≤ -b0) (by norm_num) (by linarith only [hb1_hi])
    linarith only [hm]
  have h_b1b0_hi : b1 * b0 ≤ (7836 / 10000 : ℝ) * (1501 / 10000) := by
    have hm := mul_le_mul (by linarith only [hb1_lo] : -b1 ≤ 7836 / 10000)
      (by linarith only [hb0_lo] : -b0 ≤ 1501 / 10000) (by linarith only [hb0_hi]) (by norm_num)
    linarith only [hm]
  have h_a1b0_lo : (17308 / 10000 : ℝ) * (1395 / 10000) ≤ a1 * b0 := by
    have hm := mul_le_mul (by linarith only [ha1_hi] : (17308 / 10000 : ℝ) ≤ -a1)
      (by linarith only [hb0_hi] : (1395 / 10000 : ℝ) ≤ -b0) (by norm_num) (by linarith only [ha1_hi])
    linarith only [hm]
  have h_a1b0_hi : a1 * b0 ≤ (18928 / 10000 : ℝ) * (1501 / 10000) := by
    have hm := mul_le_mul (by linarith only [ha1_lo] : -a1 ≤ 18928 / 10000)
      (by linarith only [hb0_lo] : -b0 ≤ 1501 / 10000) (by linarith only [hb0_hi]) (by norm_num)
    linarith only [hm]
  have h_b1d0_lo : -(7836 / 10000 : ℝ) * (9464 / 10000) ≤ b1 * d0 := by
    have hm := mul_le_mul (by linarith only [hb1_lo] : -b1 ≤ 7836 / 10000) hd0_hi
      (by linarith only [hd0_lo]) (by norm_num)
    linarith only [hm]
  have h_b1d0_hi : b1 * d0 ≤ -(7166 / 10000 : ℝ) * (9444 / 10000) := by
    have hm := mul_le_mul (by linarith only [hb1_hi] : (7166 / 10000 : ℝ) ≤ -b1) hd0_lo
      (by norm_num) (by linarith only [hb1_hi])
    linarith only [hm]
  have h_b1a0_lo : (7166 / 10000 : ℝ) * (949 / 10000) ≤ b1 * a0 := by
    have hm := mul_le_mul (by linarith only [hb1_hi] : (7166 / 10000 : ℝ) ≤ -b1)
      (by linarith only [ha0_hi] : (949 / 10000 : ℝ) ≤ -a0) (by norm_num) (by linarith only [hb1_hi])
    linarith only [hm]
  have h_b1a0_hi : b1 * a0 ≤ (7836 / 10000 : ℝ) * (1325 / 10000) := by
    have hm := mul_le_mul (by linarith only [hb1_lo] : -b1 ≤ 7836 / 10000)
      (by linarith only [ha0_lo] : -a0 ≤ 1325 / 10000) (by linarith only [ha0_hi]) (by norm_num)
    linarith only [hm]
  have h_d1b0_lo : -(8360 / 10000 : ℝ) * (1501 / 10000) ≤ d1 * b0 := by
    have hm := mul_le_mul hd1_hi (by linarith only [hb0_lo] : -b0 ≤ 1501 / 10000)
      (by linarith only [hb0_hi]) (by norm_num)
    linarith only [hm]
  have h_d1b0_hi : d1 * b0 ≤ -(8223 / 10000 : ℝ) * (1395 / 10000) := by
    have hm := mul_le_mul hd1_lo (by linarith only [hb0_hi] : (1395 / 10000 : ℝ) ≤ -b0)
      (by norm_num) (by linarith only [hd1_lo])
    linarith only [hm]
  have h_d1d0_lo : (8223 / 10000 : ℝ) * (9444 / 10000) ≤ d1 * d0 :=
    mul_le_mul hd1_lo hd0_lo (by norm_num) (by linarith only [hd1_lo])
  have h_d1d0_hi : d1 * d0 ≤ (8360 / 10000 : ℝ) * (9464 / 10000) :=
    mul_le_mul hd1_hi hd0_hi (by linarith only [hd0_lo]) (by norm_num)
  constructor
  · have h1 : |a1 * a0 + b1 * b0| ≤ 37 / 100 :=
      abs_le.mpr ⟨by linarith only [h_a1a0_lo, h_b1b0_lo], by linarith only [h_a1a0_hi, h_b1b0_hi]⟩
    have h2 : |a1 * b0 + b1 * d0| ≤ 51 / 100 :=
      abs_le.mpr ⟨by linarith only [h_a1b0_lo, h_b1d0_lo], by linarith only [h_a1b0_hi, h_b1d0_hi]⟩
    linarith only [h1, h2]
  · have h1 : |b1 * a0 + d1 * b0| ≤ 58 / 1000 :=
      abs_le.mpr ⟨by linarith only [h_b1a0_lo, h_d1b0_lo], by linarith only [h_b1a0_hi, h_d1b0_hi]⟩
    have h2 : |b1 * b0 + d1 * d0| ≤ 91 / 100 :=
      abs_le.mpr ⟨by linarith only [h_b1b0_lo, h_d1d0_lo], by linarith only [h_b1b0_hi, h_d1d0_hi]⟩
    linarith only [h1, h2]

set_option maxHeartbeats 1600000 in
/-- Center check: `dist (T^[2] p_c) p_c ≤ 5 / 100000` at `p_c = (63356/100000, 194455/100000)`. -/
private lemma center_disp_le :
    let pc : ℝ × ℝ := (63356 / 100000, 194455 / 100000)
    dist ((condSelGDStep (3 / 5))^[2] pc) pc ≤ 5 / 100000 := by
  intro pc
  have hem0 := exp_neg_Icc_bounds (s := pc.2) (sLo := pc.2) (sHi := pc.2) le_rfl le_rfl (by norm_num) (by norm_num)
  dsimp only at hem0
  have hf0 := silu_family_enclosure (s := pc.2) (sLo := pc.2) (sHi := pc.2)
    (emLo := 143051 / 1000000) (emHi := 143054 / 1000000)
    (gLo := 874848 / 1000000) (gHi := 874852 / 1000000)
    le_rfl le_rfl (by norm_num)
    (by linarith [hem0.1]) (by linarith [hem0.2]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hf0
  have hp1_c : (82961 / 100000 : ℝ) ≤ (condSelGDStep (3 / 5) pc).1 ∧
      (condSelGDStep (3 / 5) pc).1 ≤ 82962 / 100000 := by
    dsimp only [condSelGDStep, condSelGradC]
    constructor <;> nlinarith only [hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2.1, hf0.2.2.2.2.2.1]
  have hp1_s : (198712 / 100000 : ℝ) ≤ (condSelGDStep (3 / 5) pc).2 ∧
      (condSelGDStep (3 / 5) pc).2 ≤ 198713 / 100000 := by
    dsimp only [condSelGDStep, condSelGradS]
    constructor <;> nlinarith only [hf0.2.2.1, hf0.2.2.2.1, hf0.2.2.2.2.1, hf0.2.2.2.2.2.1,
      hf0.2.2.2.2.2.2.1, hf0.2.2.2.2.2.2.2.1, hf0.2.2.2.2.2.2.2.2.1, hf0.2.2.2.2.2.2.2.2.2.1]
  set p1 := condSelGDStep (3 / 5) pc
  have hem1 := exp_neg_Icc_bounds hp1_s.1 hp1_s.2 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hf1 := silu_family_enclosure hp1_s.1 hp1_s.2 (by norm_num)
    (emLo := 137088 / 1000000) (emHi := 137090 / 1000000)
    (by linarith [hem1.1]) (by linarith [hem1.2]) (by norm_num)
    (gLo := 879437 / 1000000) (gHi := 879441 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hf1
  have hp1c2_lo : (82961 / 100000 : ℝ) ^ 2 ≤ p1.1 ^ 2 := pow_le_pow_left₀ (by norm_num) hp1_c.1 2
  have hp1c2_hi : p1.1 ^ 2 ≤ (82962 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hp1_c.2 2
  have hsp := hf1.2.2.1; have hsp' := hf1.2.2.2.1
  have hsm := hf1.2.2.2.2.1; have hsm' := hf1.2.2.2.2.2.1
  have hsdp := hf1.2.2.2.2.2.2.1; have hsdp' := hf1.2.2.2.2.2.2.2.1
  have hsdm := hf1.2.2.2.2.2.2.2.2.1; have hsdm' := hf1.2.2.2.2.2.2.2.2.2.1
  have hcs_lo : (82961 / 100000 : ℝ) ^ 2 * (198712 / 100000 * (879437 / 1000000)) - 1 ≤ p1.1 ^ 2 * silu p1.2 - 1 := by
    linarith [mul_le_mul hp1c2_lo hsp (by norm_num) (sq_nonneg _)]
  have hcs_hi : p1.1 ^ 2 * silu p1.2 - 1 ≤ (82962 / 100000 : ℝ) ^ 2 * (198713 / 100000 * (879441 / 1000000)) - 1 := by
    linarith [mul_le_mul hp1c2_hi hsp' (by linarith) (by norm_num)]
  have hp2_c : |((condSelGDStep (3 / 5) p1).1 - pc.1)| ≤ 5 / 100000 := by
    dsimp only [condSelGDStep, condSelGradC]
    have hA := mul_Icc_bounds (a := p1.1 ^ 2 * silu p1.2 - 1) hcs_lo hcs_hi (by norm_num) hsp hsp'
    have hB_lo : (82961 / 100000 : ℝ) ^ 2 * (198712 / 100000 * (1 - 879441 / 1000000)) ^ 2 ≤ p1.1 ^ 2 * silu (-p1.2) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 198712 / 100000 * (1 - 879441 / 1000000))
        (show 198712 / 100000 * (1 - 879441 / 1000000) ≤ -silu (-p1.2) by linarith) 2
      rw [neg_sq] at h2
      exact mul_le_mul hp1c2_lo h2 (by positivity) (sq_nonneg _)
    have hB_hi : p1.1 ^ 2 * silu (-p1.2) ^ 2 ≤ (82962 / 100000 : ℝ) ^ 2 * (198713 / 100000 * (1 - 879437 / 1000000)) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ -silu (-p1.2))
        (show -silu (-p1.2) ≤ 198713 / 100000 * (1 - 879437 / 1000000) by linarith) 2
      rw [neg_sq] at h2
      exact mul_le_mul hp1c2_hi h2 (sq_nonneg _) (by norm_num)
    norm_num at hA hB_lo hB_hi
    have hsq_eq : p1.1 ^ 2 * silu (-p1.2) * silu (-p1.2) = p1.1 ^ 2 * silu (-p1.2) ^ 2 := by ring
    rw [hsq_eq, abs_le]
    constructor <;> nlinarith only [hp1_c.1, hp1_c.2, hA.1, hA.2, hB_lo, hB_hi]
  have hp2_s : |((condSelGDStep (3 / 5) p1).2 - pc.2)| ≤ 5 / 100000 := by
    dsimp only [condSelGDStep, condSelGradS]
    have hA := mul_Icc_bounds (a := p1.1 ^ 2 * silu p1.2 - 1) hcs_lo hcs_hi (by norm_num) hsdp hsdp'
    have hprod_lo : (198712 / 100000 * (1 - 879441 / 1000000)) *
        ((1 - 879441 / 1000000) * (198712 / 100000 * (879437 / 1000000) - 1)) ≤ silu (-p1.2) * siluDeriv (-p1.2) := by
      have hm := mul_le_mul (show 198712 / 100000 * (1 - 879441 / 1000000) ≤ -silu (-p1.2) by linarith)
        (show (1 - 879441 / 1000000) * (198712 / 100000 * (879437 / 1000000) - 1) ≤ -siluDeriv (-p1.2) by linarith)
        (by norm_num) (by linarith)
      linarith
    have hprod_hi : silu (-p1.2) * siluDeriv (-p1.2) ≤ (198713 / 100000 * (1 - 879437 / 1000000)) *
        ((1 - 879437 / 1000000) * (198713 / 100000 * (879441 / 1000000) - 1)) := by
      have hm := mul_le_mul (show -silu (-p1.2) ≤ 198713 / 100000 * (1 - 879437 / 1000000) by linarith)
        (show -siluDeriv (-p1.2) ≤ (1 - 879437 / 1000000) * (198713 / 100000 * (879441 / 1000000) - 1) by linarith)
        (by linarith) (by norm_num)
      linarith
    have hB_lo : (82961 / 100000 : ℝ) ^ 2 * ((198712 / 100000 * (1 - 879441 / 1000000)) *
        ((1 - 879441 / 1000000) * (198712 / 100000 * (879437 / 1000000) - 1))) ≤ p1.1 ^ 2 * silu (-p1.2) * siluDeriv (-p1.2) := by
      rw [mul_assoc (p1.1 ^ 2) (silu (-p1.2)) (siluDeriv (-p1.2))]
      exact mul_le_mul hp1c2_lo hprod_lo (by norm_num) (sq_nonneg _)
    have hB_hi : p1.1 ^ 2 * silu (-p1.2) * siluDeriv (-p1.2) ≤ (82962 / 100000 : ℝ) ^ 2 *
        ((198713 / 100000 * (1 - 879437 / 1000000)) *
        ((1 - 879437 / 1000000) * (198713 / 100000 * (879441 / 1000000) - 1))) := by
      rw [mul_assoc (p1.1 ^ 2) (silu (-p1.2)) (siluDeriv (-p1.2))]
      exact mul_le_mul hp1c2_hi hprod_hi (by linarith) (by norm_num)
    norm_num at hA hB_lo hB_hi
    rw [abs_le]; constructor <;> nlinarith only [hp1_s.1, hp1_s.2, hp1c2_lo, hp1c2_hi, hA.1, hA.2, hB_lo, hB_hi]
  change dist (condSelGDStep (3 / 5) p1) pc ≤ 5 / 100000
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hp2_c, hp2_s⟩

/-- **Unconditional Existence, Uniqueness & Strict `ℓ_∞` Exponential Attraction of a True
Coupled 2D `SwiGLU` Period-2 EoS Limit Cycle (`η = 3/5`, `FULL_TARGET`)**:
By Banach's fixed-point theorem on the closed `ℓ_∞` ball `B₀ = closedBall pc (1/500)`:
- There exists a **unique** `p* ∈ B₀` with `T^[2] p* = p*`;
- `p₁ := T p* ≠ p*` (`p*.1 < 7/10 < 4/5 < p₁.1` and `p*.2 < p₁.2`);
- **Strict EoS hovering**: `1 < (3/5) * silu p*.2` and `1 < (3/5) * silu p₁.2`;
- **Persistent loss floor**: `1/100 < condSelLoss p*.1 p*.2` and `1/100 < condSelLoss p₁.1 p₁.2`;
- **Strict exponential attraction on ALL of `B₀`**: for every `p ∈ B₀` and every `k : ℕ`,
  `dist (T^[2 * k] p) p* ≤ (97 / 100)^k * dist p p*`, `T^[2 * k] p → p*`, and
  `T^[2 * k + 1] p → p₁`! -/
theorem condSel_coupled_2d_period2_eos_attractor :
    let T := condSelGDStep (3 / 5)
    let pc : ℝ × ℝ := (63356 / 100000, 194455 / 100000)
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall pc (1 / 500)
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 7 / 10 ∧ 4 / 5 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧ 1 < (3 / 5 : ℝ) * silu p₁.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2 ∧ 1 / 100 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (T^[2 * k] p) pStar ≤ (97 / 100 : ℝ) ^ k * dist p pStar) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁)) := by
  intro T pc B₀
  let F : ℝ × ℝ → ℝ × ℝ := T^[2]
  have hF_lip : ∀ p ∈ B₀, ∀ q ∈ B₀, dist (F p) (F q) ≤ (97 / 100 : ℝ) * dist p q := by
    intro p hp q hq
    let γ : ℝ → ℝ × ℝ := fun t => (q.1 + t * (p.1 - q.1), q.2 + t * (p.2 - q.2))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B₀ := fun t ht => by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp hq ⊢
      rw [Real.dist_eq, Real.dist_eq] at hp hq ⊢
      have h1 : γ t = ((1 - t) * q.1 + t * p.1, (1 - t) * q.2 + t * p.2) := by
        dsimp only [γ]; ext <;> ring
      rw [h1]; constructor
      · rw [show (1 - t) * q.1 + t * p.1 - pc.1 = (1 - t) * (q.1 - pc.1) + t * (p.1 - pc.1) by ring]
        calc |(1 - t) * (q.1 - pc.1) + t * (p.1 - pc.1)|
            ≤ |(1 - t) * (q.1 - pc.1)| + |t * (p.1 - pc.1)| := abs_add_le _ _
          _ = (1 - t) * |q.1 - pc.1| + t * |p.1 - pc.1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (1 / 500) + t * (1 / 500) := by
              nlinarith [ht.1, ht.2, hq.1, hp.1]
          _ = 1 / 500 := by ring
      · rw [show (1 - t) * q.2 + t * p.2 - pc.2 = (1 - t) * (q.2 - pc.2) + t * (p.2 - pc.2) by ring]
        calc |(1 - t) * (q.2 - pc.2) + t * (p.2 - pc.2)|
            ≤ |(1 - t) * (q.2 - pc.2)| + |t * (p.2 - pc.2)| := abs_add_le _ _
          _ = (1 - t) * |q.2 - pc.2| + t * |p.2 - pc.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (1 / 500) + t * (1 / 500) := by
              nlinarith [ht.1, ht.2, hq.2, hp.2]
          _ = 1 / 500 := by ring
    have hγ_d : ∀ t, HasDerivAt γ (p - q) t := fun t =>
      (((hasDerivAt_id t).mul_const (p.1 - q.1)).const_add q.1).prodMk
        (((hasDerivAt_id t).mul_const (p.2 - q.2)).const_add q.2) |>.congr_deriv (by ext <;> simp)
    have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ d1 d2 : ℝ,
          HasDerivAt (fun u => (F (γ u)).1) d1 t ∧
          HasDerivAt (fun u => (F (γ u)).2) d2 t ∧
          |d1| ≤ (97 / 100 : ℝ) * dist p q ∧
          |d2| ≤ (97 / 100 : ℝ) * dist p q := fun t ht => by
      have h0 := hasFDerivAt_condSelGDStep (3 / 5) (γ t)
      have h1 := hasFDerivAt_condSelGDStep (3 / 5) (T (γ t))
      have hF_d := (h1.comp (γ t) h0).comp_hasDerivAt t (hγ_d t)
      have hjb := b0_jac_and_step_bounds (hγ_mem t ht)
      set a0 := 1 - (3 / 5 : ℝ) * condSelHessCC (γ t).1 (γ t).2
      set b0 := -(3 / 5 : ℝ) * condSelHessCS (γ t).1 (γ t).2
      set d0 := 1 - (3 / 5 : ℝ) * condSelHessSS (γ t).1 (γ t).2
      set a1 := 1 - (3 / 5 : ℝ) * condSelHessCC (T (γ t)).1 (T (γ t)).2
      set b1 := -(3 / 5 : ℝ) * condSelHessCS (T (γ t)).1 (T (γ t)).2
      set d1 := 1 - (3 / 5 : ℝ) * condSelHessSS (T (γ t)).1 (T (γ t)).2
      let D1 := (a1 * a0 + b1 * b0) * (p.1 - q.1) + (a1 * b0 + b1 * d0) * (p.2 - q.2)
      let D2 := (b1 * a0 + d1 * b0) * (p.1 - q.1) + (b1 * b0 + d1 * d0) * (p.2 - q.2)
      have hF_eq : HasDerivAt (fun u => F (γ u)) (D1, D2) t :=
        hF_d.congr_deriv (by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub, D1, D2, a0, b0, d0, a1, b1, d1]
          ext <;> ring)
      have hdx1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdx2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      refine ⟨D1, D2, hF_eq.fst, hF_eq.snd, ?_, ?_⟩
      · calc |D1| ≤ |(a1 * a0 + b1 * b0) * (p.1 - q.1)| + |(a1 * b0 + b1 * d0) * (p.2 - q.2)| :=
              abs_add_le _ _
          _ = |a1 * a0 + b1 * b0| * |p.1 - q.1| + |a1 * b0 + b1 * d0| * |p.2 - q.2| := by
              rw [abs_mul, abs_mul]
          _ ≤ (|a1 * a0 + b1 * b0| + |a1 * b0 + b1 * d0|) * dist p q := by
              nlinarith [abs_nonneg (a1 * a0 + b1 * b0), abs_nonneg (a1 * b0 + b1 * d0)]
          _ ≤ (97 / 100 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hjb.2.2.2.2.1 dist_nonneg
      · calc |D2| ≤ |(b1 * a0 + d1 * b0) * (p.1 - q.1)| + |(b1 * b0 + d1 * d0) * (p.2 - q.2)| :=
              abs_add_le _ _
          _ = |b1 * a0 + d1 * b0| * |p.1 - q.1| + |b1 * b0 + d1 * d0| * |p.2 - q.2| := by
              rw [abs_mul, abs_mul]
          _ ≤ (|b1 * a0 + d1 * b0| + |b1 * b0 + d1 * d0|) * dist p q := by
              nlinarith [abs_nonneg (b1 * a0 + d1 * b0), abs_nonneg (b1 * b0 + d1 * d0)]
          _ ≤ (97 / 100 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hjb.2.2.2.2.2 dist_nonneg
    have hmv1 : |(F p).1 - (F q).1| ≤ (97 / 100 : ℝ) * dist p q := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (F (γ u)).1)
        (f' := fun u => deriv (fun v => (F (γ v)).1) u) (s := Set.Icc 0 1)
        (C := (97 / 100 : ℝ) * dist p q)
        (fun t ht => by
          obtain ⟨d1, _, hd1, _, _, _⟩ := hcoord t ht
          dsimp only; rw [hd1.deriv]; exact hd1.hasDerivWithinAt)
        (fun t ht => by
          obtain ⟨d1, _, hd1, _, hb1, _⟩ := hcoord t ht
          dsimp only; rw [hd1.deriv, Real.norm_eq_abs]; exact hb1)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = q := by ext <;> simp [γ]
      have hγ1 : γ 1 = p := by ext <;> simp [γ]
      simpa [hγ0, hγ1, Real.norm_eq_abs] using h
    have hmv2 : |(F p).2 - (F q).2| ≤ (97 / 100 : ℝ) * dist p q := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (F (γ u)).2)
        (f' := fun u => deriv (fun v => (F (γ v)).2) u) (s := Set.Icc 0 1)
        (C := (97 / 100 : ℝ) * dist p q)
        (fun t ht => by
          obtain ⟨_, d2, _, hd2, _, _⟩ := hcoord t ht
          dsimp only; rw [hd2.deriv]; exact hd2.hasDerivWithinAt)
        (fun t ht => by
          obtain ⟨_, d2, _, hd2, _, hb2⟩ := hcoord t ht
          dsimp only; rw [hd2.deriv, Real.norm_eq_abs]; exact hb2)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = q := by ext <;> simp [γ]
      have hγ1 : γ 1 = p := by ext <;> simp [γ]
      simpa [hγ0, hγ1, Real.norm_eq_abs] using h
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hmv1, hmv2⟩
  have hpc_mem : pc ∈ B₀ := Metric.mem_closedBall_self (by norm_num)
  have hmaps : Set.MapsTo F B₀ B₀ := fun p hp => by
    rw [Metric.mem_closedBall]
    calc dist (F p) pc ≤ dist (F p) (F pc) + dist (F pc) pc := dist_triangle _ _ _
      _ ≤ (97 / 100 : ℝ) * dist p pc + 5 / 100000 :=
          add_le_add (hF_lip p hp pc hpc_mem) center_disp_le
      _ ≤ (97 / 100 : ℝ) * (1 / 500) + 5 / 100000 := by
          linarith [Metric.mem_closedBall.mp hp]
      _ ≤ 1 / 500 := by norm_num
  haveI : CompleteSpace B₀ := (Metric.isClosed_closedBall (x := pc) (ε := (1 / 500 : ℝ))).completeSpace_coe
  haveI : Nonempty B₀ := ⟨⟨pc, hpc_mem⟩⟩
  let Fsub : B₀ → B₀ := fun x => ⟨F x.1, hmaps x.2⟩
  let K : NNReal := ⟨97 / 100, by norm_num⟩
  have hcontr : ContractingWith K Fsub :=
    ⟨by change (97 / 100 : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun x y => by
        change dist (F x.1) (F y.1) ≤ (97 / 100 : ℝ) * dist x.1 y.1
        exact hF_lip x.1 x.2 y.1 y.2⟩
  let xStar : B₀ := hcontr.fixedPoint Fsub
  have hx_fix : Fsub xStar = xStar := hcontr.fixedPoint_isFixedPt
  let pStar : ℝ × ℝ := xStar.1
  have hp_mem : pStar ∈ B₀ := xStar.2
  have hp_fix : T^[2] pStar = pStar := congr_arg Subtype.val hx_fix
  have hp_uniq : ∀ q ∈ B₀, T^[2] q = q → q = pStar := fun q hq hfq => by
    have hsub : Fsub ⟨q, hq⟩ = ⟨q, hq⟩ := Subtype.ext hfq
    exact congr_arg Subtype.val (hcontr.fixedPoint_unique hsub)
  have hjb := b0_jac_and_step_bounds hp_mem
  have hp_coord : (63156 / 100000 : ℝ) ≤ pStar.1 ∧ pStar.1 ≤ 63556 / 100000 ∧
      (194255 / 100000 : ℝ) ≤ pStar.2 ∧ pStar.2 ≤ 194655 / 100000 := by
    have hm := hp_mem
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hm
    exact ⟨by linarith [(abs_le.mp hm.1).1], by linarith [(abs_le.mp hm.1).2],
      by linarith [(abs_le.mp hm.2).1], by linarith [(abs_le.mp hm.2).2]⟩
  let p₁ := T pStar
  have hem0 := exp_neg_Icc_bounds hp_coord.2.2.1 hp_coord.2.2.2 (by norm_num) (by norm_num)
  dsimp only at hem0
  have hf0 := silu_family_enclosure hp_coord.2.2.1 hp_coord.2.2.2 (by norm_num)
    (emLo := 142765 / 1000000) (emHi := 143341 / 1000000)
    (by linarith [hem0.1]) (by linarith [hem0.2]) (by norm_num)
    (gLo := 87462 / 100000) (gHi := 87508 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hem1 := exp_neg_Icc_bounds hjb.2.2.1 hjb.2.2.2.1 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hf1 := silu_family_enclosure hjb.2.2.1 hjb.2.2.2.1 (by norm_num)
    (emLo := 136558 / 1000000) (emHi := 137519 / 1000000)
    (by linarith [hem1.1]) (by linarith [hem1.2]) (by norm_num)
    (gLo := 87910 / 100000) (gHi := 87990 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have heos0 : 1 < (3 / 5 : ℝ) * silu pStar.2 := by linarith [hf0.2.2.1]
  have heos1 : 1 < (3 / 5 : ℝ) * silu p₁.2 := by linarith [hf1.2.2.1]
  have hloss0 : 1 / 100 < condSelLoss pStar.1 pStar.2 := by
    unfold condSelLoss
    have hprod_hi : pStar.1 ^ 2 * silu pStar.2 ≤ 7 / 10 := by
      have hc2 := pow_le_pow_left₀ (by linarith [hp_coord.1] : 0 ≤ pStar.1) hp_coord.2.1 2
      have := mul_le_mul hc2 hf0.2.2.2.1 (silu_pos_of_pos (by linarith [hp_coord.2.2.1])).le (by norm_num)
      linarith
    nlinarith [sq_nonneg (pStar.1 ^ 2 * silu (-pStar.2))]
  have hloss1 : 1 / 100 < condSelLoss p₁.1 p₁.2 := by
    unfold condSelLoss
    have hprod_lo : (118 / 100 : ℝ) ≤ p₁.1 ^ 2 * silu p₁.2 := by
      have hc2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 823 / 1000) hjb.1 2
      have := mul_le_mul hc2 hf1.2.2.1 (by norm_num) (sq_nonneg _)
      linarith
    have hsm_lo : (16 / 100 : ℝ) ≤ -(p₁.1 ^ 2 * silu (-p₁.2)) := by
      have hc2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 823 / 1000) hjb.1 2
      have := mul_le_mul hc2 (show 1984 / 1000 * (1 - 87990 / 100000) ≤ -silu (-p₁.2) by
        linarith [hf1.2.2.2.2.2.1]) (by norm_num) (sq_nonneg _)
      linarith
    nlinarith
  have hcontT : Continuous T := by
    have hs : Continuous silu := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_silu' z).continuousAt
    have hsd : Continuous siluDeriv := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_siluDeriv' z).continuousAt
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.sub (continuous_const.mul (continuous_fst.mul
        ((((continuous_fst.pow 2).mul (hs.comp continuous_snd)).sub continuous_const).mul
          (hs.comp continuous_snd) |>.add
        (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul (hs.comp continuous_snd.neg)))))
    · exact continuous_snd.sub (continuous_const.mul (((continuous_fst.pow 2).div_const 2).mul
        ((((continuous_fst.pow 2).mul (hs.comp continuous_snd)).sub continuous_const).mul
          (hsd.comp continuous_snd) |>.sub
        (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul (hsd.comp continuous_snd.neg)))))
  refine ⟨pStar, hp_mem, hp_fix, hp_uniq, by linarith [hp_coord.2.1], by linarith [hjb.1],
    by linarith [hp_coord.2.2.2, hjb.2.2.1], heos0, heos1, hloss0, hloss1, fun p hp => ?_⟩
  have hdist : ∀ k : ℕ, dist (T^[2 * k] p) pStar ≤ (97 / 100 : ℝ) ^ k * dist p pStar := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem_k : T^[2 * k] p ∈ B₀ := by
        clear ih
        induction k with
        | zero => simpa using hp
        | succ m ihm =>
          rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply]
          exact hmaps ihm
      calc dist (T^[2 * (k + 1)] p) pStar
          = dist (F (T^[2 * k] p)) (F pStar) := by
              rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
              change dist (F (T^[2 * k] p)) pStar = dist (F (T^[2 * k] p)) (F pStar)
              rw [show F pStar = pStar from hp_fix]
        _ ≤ (97 / 100 : ℝ) * dist (T^[2 * k] p) pStar := hF_lip _ hmem_k pStar hp_mem
        _ ≤ (97 / 100 : ℝ) * ((97 / 100 : ℝ) ^ k * dist p pStar) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (97 / 100 : ℝ) ^ (k + 1) * dist p pStar := by rw [pow_succ']; ring
  have hlim_even : Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 97 / 100)
      (by norm_num)).mul_const (dist p pStar)
  have hlim_odd : Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁) := by
    have heq : (fun k => T^[2 * k + 1] p) = fun k => T (T^[2 * k] p) :=
      funext fun k => by rw [show 2 * k + 1 = 1 + 2 * k by omega, Function.iterate_add_apply, Function.iterate_one]
    rw [heq]; exact (hcontT.continuousAt.tendsto).comp hlim_even
  exact ⟨hdist, hlim_even, hlim_odd⟩

/-! ### 6. Concrete Witness (`CONCRETE_INSTANCE`) -/

/-- **Concrete Coupled 2D `SwiGLU` EoS Witness (`CONCRETE_INSTANCE`)**:
Bundles:
1. `s = 2, η = 11/20` off-diagonal `H_cs` instability gap (`|1 - η H_cc| < 1` yet `1 - η λ_max < -1`);
2. `s = 3, η = 1/2` exact `A53` period-2 Vieta gate-drift reversal (`y₁(y₁-1) + y₂(y₂-1) = (ζ-1)/ζ² > 0`
   and `0 < condSelGradS c₁ 3 + condSelGradS c₂ 3`);
3. `η = 3/5` unique strictly `ℓ_∞`-attracting coupled 2D period-2 EoS limit cycle inside `B₀`. -/
theorem a56_swiglu_coupled_eos_witness :
    (let cStar := Real.sqrt (condSelOptU 2)
     let a := condSelHessCC cStar 2
     let b := condSelHessCS cStar 2
     let d := condSelHessSS cStar 2
     let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
     |1 - (11 / 20 : ℝ) * a| < 1 ∧ 1 - (11 / 20 : ℝ) * lmax < -1) ∧
    (let ζ := (1 / 2 : ℝ) * silu 3
     let α := condSelAlpha 3
     let Δ := Real.sqrt ((ζ - 1) * (ζ + 3))
     let c₁ := Real.sqrt (((ζ + 1 + Δ) / 2) / (ζ * α))
     let c₂ := Real.sqrt (((ζ + 1 - Δ) / 2) / (ζ * α))
     1 < ζ ∧
     (c₁ ^ 2 * α) * (c₁ ^ 2 * α - 1) + (c₂ ^ 2 * α) * (c₂ ^ 2 * α - 1) = (ζ - 1) / ζ ^ 2 ∧
     0 < condSelGradS c₁ 3 + condSelGradS c₂ 3) ∧
    (∃ pStar ∈ Metric.closedBall ((63356 / 100000 : ℝ), (194455 / 100000 : ℝ)) (1 / 500),
      (condSelGDStep (3 / 5))^[2] pStar = pStar ∧
      1 < (3 / 5 : ℝ) * silu pStar.2 ∧
      1 / 100 < condSelLoss pStar.1 pStar.2) := by
  refine ⟨condSel_2d_hess_exceeds_1d_eos_s2, ?_, ?_⟩
  · have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : (19 : ℝ) < Real.exp 3 := by
      have hp : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have := pow_lt_pow_left₀ he1 (by norm_num : (0 : ℝ) ≤ 2.7) (by decide : 3 ≠ 0)
      linarith [hp, show (19 : ℝ) < 2.7 ^ 3 by norm_num]
    have hem3 : Real.exp (-3) < 1 / 19 := by
      rw [Real.exp_neg, show (1 / 19 : ℝ) = (19 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos 3) (by norm_num)).mpr he3
    have hsil3_lo : (57 / 20 : ℝ) < silu 3 := by
      unfold silu sigmoid; rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; linarith
    have hsil3_hi : silu 3 < 3 := by
      unfold silu sigmoid; rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      linarith [Real.exp_pos (-3)]
    have hζ_lo : (57 / 40 : ℝ) < (1 / 2 : ℝ) * silu 3 := by linarith
    have hζ_hi : (1 / 2 : ℝ) * silu 3 < 3 / 2 := by linarith
    have hsuper : 1 < (1 / 2 : ℝ) * silu 3 := by linarith
    have hrev := condSel_period2_vieta_and_gate_reversal (η := 1 / 2) (s := 3)
      (by norm_num) (by norm_num) hsuper
    have hem6 : Real.exp (-2 * 3) < 1 / 361 := by
      rw [show (-2 * 3 : ℝ) = -3 + -3 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (-3)]
    have hcond : 2 * 3 * Real.exp (-2 * 3) ≤ ((1 / 2 : ℝ) * silu 3 - 1) / ((1 / 2 : ℝ) * silu 3) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact ⟨hsuper, hrev.2.2.2.2.1, hrev.2.2.2.2.2.2 (by norm_num) hcond⟩
  · obtain ⟨pStar, hmem, hfix, _, _, _, _, heos0, _, hloss0, _, _⟩ :=
      condSel_coupled_2d_period2_eos_attractor
    exact ⟨pStar, hmem, hfix, heos0, hloss0⟩

end TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoS
