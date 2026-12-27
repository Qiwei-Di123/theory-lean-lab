import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# D43 (`D-7` | Level-2 Deepening toward `✅ SOLID`): Nonlinear Logistic Spurious-Shortcut
# Equilibrium & Dynamics, Multi-Class Temperature-Scaling Calibration Optimality, and
# Continuous-Measure Radon–Nikodym Importance Weighting / ESS Shift Bounds

Deepens the **Level-2 Distribution Shift, OOD Generalization, Calibration & Spurious Shortcuts
(`D-7`)** frontier (**205th Lean file in `TheoryLab`!**), resolving all three gaps beyond `D39`:

1. **`spurious_logistic_shortcut_phase_and_dro`**:
   - Nonlinear logistic ERM with majority fraction `p ∈ (1/2, 1)` (group `s = +1`, margin `a + b`)
     and minority fraction `1 - p` (group `s = -1`, margin `a - b`), where `a = w_c μ_c` is the
     core logit and `b = w_s μ_s` is the spurious logit.
   - Exact closed-form unique optimal spurious reliance `b*(a) = log u*(a)` for every core logit
     `a ∈ ℝ`, strict global optimality in `b`, strict decrease from `b*(0) = log(p/(1-p))` down
     to the **strictly positive persistent asymptote** `b*(+∞) = ½ log(p/(1-p)) > 0` (exact
     factor-of-2 drop, proving spurious shortcuts NEVER vanish under nonlinear logistic ERM!).
   - Exact initial gradient-flow simplicity bias at `(0, 0)` (`∂_a L = -1/2`, `∂_b L = -(p-1/2)`),
     everywhere negative core gradient `∂_a L < 0` (core grows unboundedly), trapping band
     `[bAsym, bInit]` restoring signs, and exact unique minority-group sign-flip threshold
     `a_flip = ½ log((3p - 1)/(1 - p))` where `a - b*(a)` crosses from negative to positive.
   - Sharp contrast with worst-group Group-DRO logistic loss: `b*_DRO(a) = 0` uniquely for all `a`.

2. **`temperature_scaling_multiclass_calibration`**:
   - Arbitrary `N ≥ 1` samples, arbitrary `K ≥ 2` classes, arbitrary logits `z : Fin N → Fin K → ℝ`,
     and arbitrary probability targets `y : Fin N → Fin K → ℝ`.
   - Exact cross-entropy identity, per-sample constant shift invariance, strict Top-1 / argmax
     order preservation for all `β = 1/T > 0`, and `β = 0` uniform ceiling `log K`.
   - Exact 1st derivative (`HasDerivAt`) = `(1/N) ∑_i (𝔼_{p_i(β)}[z_i] - 𝔼_{y_i}[z_i])` and
     exact 2nd derivative (`HasDerivAt`) = `(1/N) ∑_i Var_{p_i(β)}(z_i) ≥ 0`, strictly positive
     iff some sample has non-constant logits.
   - Global uniqueness of any stationary inverse temperature `β*`, exact overconfidence vs.
     underconfidence phase transition around `T = 1` (`β = 1`), and IVT existence of a unique
     finite positive temperature `T* = 1/β* > 0` under the strict interior moment condition.

3. **`covariate_shift_radon_nikodym_and_ess`**:
   - Arbitrary measurable space `(α, m)` with probability measures `μ, ν` and `ν ≪ μ`, using
     Mathlib's genuine Radon–Nikodym derivative `w(x) = (ν.rnDeriv μ x).toReal`.
   - Exact continuous unbiasedness (`∫ w ℓ dμ = ∫ ℓ dν` and integrability iff), unit mean
     `∫ w dμ = 1`, exact `χ²` variance formula `D_{χ²} = ∫ (w - 1)² dμ = ∫ w² dμ - 1 ≥ 0`
     with `D_{χ²} = 0 ↔ ν = μ`.
   - Continuous Cauchy–Schwarz TV shift bound `∫ |w - 1| dμ ≤ √D_{χ²}` and risk shift
     `|∫ ℓ dν - ∫ ℓ dμ| ≤ M √D_{χ²}` for bounded `|ℓ| ≤ M`.
   - Bounded density-ratio shift (`w ≤ B` a.e. `⇒ 1 ≤ B`, `∫ ℓ dν ≤ B ∫ ℓ dμ`, `D_{χ²} ≤ B - 1`,
     continuous Kish `ESS(n) = n / (1 + D_{χ²}) ∈ [n/B, n]`), IW second-moment bound
     `(∫ (w ℓ)² dμ) / n ≤ M² / ESS(n)`, and clipped-weight `w_C = min(w, C)` bias-variance trade-off.

4. **`shift_calibration_d43_witness`**:
   - Concrete witnesses for all three theorems: `p = 3/4` spurious logistic (`log 3 → ½ log 3`,
     flip at `½ log 5` vs DRO `0`); `K = 3, N = 1` overconfident temperature scaling (`z = [2,0,0]`,
     `y = [3/4, 1/8, 1/8]`, exact `β* = ½ log 6 < 1`, `T* > 1` strictly beats `T = 1`); and `Bool`
     Radon–Nikodym probability measures (`μ = (½, ½)`, `ν = (¾, ¼)`, `D_{χ²} = 1/4`, `ESS(100) = 80`).
-/

open BigOperators Filter MeasureTheory
open scoped Topology ENNReal

namespace TheoryLab.NNSubRiemannian.D43

noncomputable section

/-! ### Part 1: Nonlinear Logistic Spurious-Shortcut Equilibrium & Dynamics -/

def logLoss (z : ℝ) : ℝ := Real.log (1 + Real.exp (-z))

def sigTail (z : ℝ) : ℝ := 1 / (1 + Real.exp z)

def spurLogLoss (p a b : ℝ) : ℝ :=
  p * logLoss (a + b) + (1 - p) * logLoss (a - b)

def droLogLoss (a b : ℝ) : ℝ :=
  max (logLoss (a + b)) (logLoss (a - b))

def bAsym (p : ℝ) : ℝ := (1 / 2) * Real.log (p / (1 - p))

def bInit (p : ℝ) : ℝ := Real.log (p / (1 - p))

def aFlip (p : ℝ) : ℝ := (1 / 2) * Real.log ((3 * p - 1) / (1 - p))

def uStar (p a : ℝ) : ℝ :=
  ((2 * p - 1) + Real.sqrt ((2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * a))) /
    (2 * (1 - p) * Real.exp a)

def bStar (p a : ℝ) : ℝ := Real.log (uStar p a)

private lemma sigTail_pos (z : ℝ) : 0 < sigTail z := by
  unfold sigTail
  positivity

private lemma hasDerivAt_logLoss (z : ℝ) : HasDerivAt logLoss (-sigTail z) z := by
  unfold logLoss sigTail
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    have he := (hasDerivAt_neg z).exp
    simpa using he.const_add (1 : ℝ)
  have hpos : 0 < 1 + Real.exp (-z) := by positivity
  have hlog := h1.log hpos.ne'
  convert hlog using 1
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hden1 : 1 + Real.exp (-z) ≠ 0 := hpos.ne'
  have hden2 : 1 + Real.exp z ≠ 0 := by positivity
  rw [Real.exp_neg]
  field_simp [hexp_pos.ne', hden1, hden2]
  ring

private lemma logLoss_strictAnti : StrictAnti logLoss := fun _ _ hxy => by
  unfold logLoss
  exact Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)])

private lemma sigTail_strictAnti : StrictAnti sigTail := by
  intro x y hxy
  unfold sigTail
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Real.exp_lt_exp.mpr hxy])

private lemma uStar_pos {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (a : ℝ) : 0 < uStar p a := by
  unfold uStar
  have h1p : 0 < 1 - p := by linarith
  have hnum : 0 < (2 * p - 1) + Real.sqrt ((2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * a)) := by
    have hsq : 0 < Real.sqrt ((2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * a)) :=
      Real.sqrt_pos.mpr (by positivity)
    linarith
  exact div_pos hnum (by positivity)

private lemma uStar_quad_eq {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (a : ℝ) :
    (1 - p) * Real.exp a * (uStar p a) ^ 2 - (2 * p - 1) * uStar p a - p * Real.exp a = 0 := by
  have h1p : 0 < 1 - p := by linarith
  have hea : 0 < Real.exp a := Real.exp_pos a
  have hdisc_nn : 0 ≤ (2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * a) := by positivity
  have he2 : Real.exp (2 * a) = (Real.exp a) ^ 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add, sq]
  set s := Real.sqrt ((2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * a))
  have hs : s ^ 2 = (2 * p - 1) ^ 2 + 4 * p * (1 - p) * (Real.exp a) ^ 2 := by
    rw [← he2]; exact Real.sq_sqrt hdisc_nn
  unfold uStar
  change (1 - p) * Real.exp a * (((2 * p - 1) + s) / (2 * (1 - p) * Real.exp a)) ^ 2 -
    (2 * p - 1) * (((2 * p - 1) + s) / (2 * (1 - p) * Real.exp a)) - p * Real.exp a = 0
  field_simp [h1p.ne', hea.ne']
  linear_combination hs

private lemma uStar_rewrite {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (a : ℝ) :
    let q := (2 * p - 1) / (2 * (1 - p) * Real.exp a)
    uStar p a = q + Real.sqrt (q ^ 2 + p / (1 - p)) := by
  intro q
  have h1p : 0 < 1 - p := by linarith
  have hea : 0 < Real.exp a := Real.exp_pos a
  have hd : 0 < 2 * (1 - p) * Real.exp a := by positivity
  have he2 : Real.exp (2 * a) = (Real.exp a) ^ 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add, sq]
  unfold uStar
  rw [add_div]
  congr 1
  rw [← Real.sqrt_sq hd.le, ← Real.sqrt_div (by positivity)]
  congr 1
  dsimp only [q]
  rw [he2]
  field_simp [h1p.ne', hea.ne']
  ring

private lemma hasDerivAt_spurLogLoss_b (p a b : ℝ) :
    HasDerivAt (fun x => spurLogLoss p a x)
      ((1 - p) * sigTail (a - b) - p * sigTail (a + b)) b := by
  unfold spurLogLoss
  have h1 : HasDerivAt (fun x => logLoss (a + x)) (-sigTail (a + b)) b := by
    have ha : HasDerivAt (fun x : ℝ => a + x) 1 b := by
      simpa using (hasDerivAt_const b a).add (hasDerivAt_id b)
    simpa using (hasDerivAt_logLoss (a + b)).comp b ha
  have h2 : HasDerivAt (fun x => logLoss (a - x)) (sigTail (a - b)) b := by
    have ha : HasDerivAt (fun x : ℝ => a - x) (-1) b := by
      simpa using (hasDerivAt_const b a).sub (hasDerivAt_id b)
    have hc := (hasDerivAt_logLoss (a - b)).comp b ha
    convert hc using 1; ring
  convert (h1.const_mul p).add (h2.const_mul (1 - p)) using 1; ring

private lemma hasDerivAt_spurLogLoss_a (p a b : ℝ) :
    HasDerivAt (fun x => spurLogLoss p x b)
      (-(p * sigTail (a + b) + (1 - p) * sigTail (a - b))) a := by
  unfold spurLogLoss
  have h1 : HasDerivAt (fun x => logLoss (x + b)) (-sigTail (a + b)) a := by
    have ha : HasDerivAt (fun x : ℝ => x + b) 1 a := (hasDerivAt_id a).add_const b
    simpa using (hasDerivAt_logLoss (a + b)).comp a ha
  have h2 : HasDerivAt (fun x => logLoss (x - b)) (-sigTail (a - b)) a := by
    have ha : HasDerivAt (fun x : ℝ => x - b) 1 a := (hasDerivAt_id a).sub_const b
    simpa using (hasDerivAt_logLoss (a - b)).comp a ha
  convert (h1.const_mul p).add (h2.const_mul (1 - p)) using 1; ring

private lemma spurLogLoss_b_deriv_eq_zero_iff {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) (a b : ℝ) :
    (1 - p) * sigTail (a - b) - p * sigTail (a + b) = 0 ↔ b = bStar p a := by
  have h1p : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have hderiv_mono : StrictMono (fun x => (1 - p) * sigTail (a - x) - p * sigTail (a + x)) := by
    intro x y hxy
    have h1 : sigTail (a - x) < sigTail (a - y) := sigTail_strictAnti (by linarith)
    have h2 : sigTail (a + y) < sigTail (a + x) := sigTail_strictAnti (by linarith)
    nlinarith
  have hstat : (1 - p) * sigTail (a - bStar p a) - p * sigTail (a + bStar p a) = 0 := by
    unfold sigTail bStar
    have hu : 0 < uStar p a := uStar_pos hp1 hp2 a
    have hea : 0 < Real.exp a := Real.exp_pos a
    have hadd : Real.exp (a + Real.log (uStar p a)) = Real.exp a * uStar p a := by
      rw [Real.exp_add, Real.exp_log hu]
    have hsub : Real.exp (a - Real.log (uStar p a)) = Real.exp a / uStar p a := by
      rw [Real.exp_sub, Real.exp_log hu]
    rw [hadd, hsub]
    have hd1 : 1 + Real.exp a / uStar p a ≠ 0 := by positivity
    have hd2 : 1 + Real.exp a * uStar p a ≠ 0 := by positivity
    field_simp [hu.ne', hd1, hd2]
    have hq := uStar_quad_eq hp1 hp2 a
    linarith
  constructor
  · intro h0
    exact hderiv_mono.injective (h0.trans hstat.symm)
  · intro hb; subst hb; exact hstat

/-- **Theorem 1 (`D-7`)**: Exact nonlinear logistic spurious-shortcut equilibrium `b*(a)`,
strict factor-of-2 drop from `log(p/(1-p))` to the persistent positive asymptote
`½ log(p/(1-p)) > 0`, simplicity bias & unbounded core ascent, unique minority sign-flip
threshold `a_flip = ½ log((3p-1)/(1-p))`, and sharp Group-DRO zero-spurious uniqueness. -/
theorem spurious_logistic_shortcut_phase_and_dro {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    -- (1) Exact band & factor-of-2 asymptotic persistence: bAsym < b*(a) and b*(0) = bInit
    0 < bAsym p ∧ bInit p = 2 * bAsym p ∧ bStar p 0 = bInit p ∧
    (∀ a : ℝ, bAsym p < bStar p a) ∧
    StrictAnti (bStar p) ∧
    (∀ a : ℝ, 0 ≤ a → bAsym p < bStar p a ∧ bStar p a ≤ bInit p) ∧
    Tendsto (bStar p) atTop (𝓝 (bAsym p)) ∧
    -- (2) Unique global minimizer in b for every fixed core logit a
    (∀ a b : ℝ, b ≠ bStar p a → spurLogLoss p a (bStar p a) < spurLogLoss p a b) ∧
    -- (3) Initial simplicity bias at (0,0), everywhere core ascent & restoring band signs
    (HasDerivAt (fun x => spurLogLoss p x 0) (-(1 / 2)) 0 ∧
     HasDerivAt (fun y => spurLogLoss p 0 y) (-(p - 1 / 2)) 0 ∧
     (∀ a b : ℝ, (deriv (fun x => spurLogLoss p x b) a) < 0) ∧
     (∀ a b : ℝ, 0 ≤ a → b ≤ bAsym p → deriv (fun y => spurLogLoss p a y) b < 0) ∧
     (∀ a b : ℝ, 0 < a → bInit p ≤ b → 0 < deriv (fun y => spurLogLoss p a y) b)) ∧
    -- (4) Exact minority-group margin sign flip at aFlip = ½ log((3p-1)/(1-p))
    (0 < aFlip p ∧ bStar p (aFlip p) = aFlip p ∧
     (∀ a : ℝ, a < aFlip p → a - bStar p a < 0) ∧
     (∀ a : ℝ, aFlip p < a → 0 < a - bStar p a)) ∧
    -- (5) Group-DRO worst-group logistic loss uniquely forces b = 0 for every a
    (∀ a b : ℝ, droLogLoss a 0 = logLoss a ∧ (b ≠ 0 → droLogLoss a 0 < droLogLoss a b)) := by
  have h1p : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have hratio_gt1 : 1 < p / (1 - p) := (one_lt_div h1p).mpr (by linarith)
  have hbasym_pos : 0 < bAsym p := by
    unfold bAsym; linarith [Real.log_pos hratio_gt1]
  have hbinit_eq : bInit p = 2 * bAsym p := by unfold bInit bAsym; ring
  have hb0 : bStar p 0 = bInit p := by
    unfold bStar uStar bInit
    have hdisc : (2 * p - 1) ^ 2 + 4 * p * (1 - p) * Real.exp (2 * 0) = 1 := by
      simp; ring
    rw [hdisc, Real.sqrt_one, Real.exp_zero, mul_one]
    congr 1; field_simp [h1p.ne']; ring
  have hbasym_lt : ∀ a : ℝ, bAsym p < bStar p a := by
    intro a
    have hrew := uStar_rewrite hp1 hp2 a
    dsimp only at hrew
    have hq_pos : 0 < (2 * p - 1) / (2 * (1 - p) * Real.exp a) :=
      div_pos (by linarith) (by positivity)
    have hsqrt_gt : Real.sqrt (p / (1 - p)) < uStar p a := by
      rw [hrew]
      have h1 : Real.sqrt (p / (1 - p)) ≤
          Real.sqrt (((2 * p - 1) / (2 * (1 - p) * Real.exp a)) ^ 2 + p / (1 - p)) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ((2 * p - 1) / (2 * (1 - p) * Real.exp a))])
      linarith
    have heq : bAsym p = Real.log (Real.sqrt (p / (1 - p))) := by
      unfold bAsym; rw [Real.log_sqrt (div_nonneg hp0.le h1p.le)]; ring
    rw [heq]; unfold bStar
    exact Real.log_lt_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_gt
  have hanti : StrictAnti (bStar p) := by
    intro a₁ a₂ ha
    unfold bStar
    apply Real.log_lt_log (uStar_pos hp1 hp2 a₂)
    rw [uStar_rewrite hp1 hp2 a₂, uStar_rewrite hp1 hp2 a₁]
    have hq_lt : (2 * p - 1) / (2 * (1 - p) * Real.exp a₂) <
        (2 * p - 1) / (2 * (1 - p) * Real.exp a₁) := by
      apply div_lt_div_of_pos_left (by linarith) (by positivity)
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ha) (by positivity)
    have hq2_nn : 0 ≤ (2 * p - 1) / (2 * (1 - p) * Real.exp a₂) :=
      div_nonneg (by linarith) (by positivity)
    have hsq_lt : Real.sqrt (((2 * p - 1) / (2 * (1 - p) * Real.exp a₂)) ^ 2 + p / (1 - p)) <
        Real.sqrt (((2 * p - 1) / (2 * (1 - p) * Real.exp a₁)) ^ 2 + p / (1 - p)) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have htend : Tendsto (bStar p) atTop (𝓝 (bAsym p)) := by
    have hq_lim : Tendsto (fun a : ℝ => (2 * p - 1) / (2 * (1 - p) * Real.exp a)) atTop (𝓝 0) := by
      have he : Tendsto (fun a : ℝ => (Real.exp a)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        he.const_mul ((2 * p - 1) / (2 * (1 - p)))
    have hu_lim : Tendsto (uStar p) atTop (𝓝 (Real.sqrt (p / (1 - p)))) := by
      have heq : uStar p = fun a =>
          (2 * p - 1) / (2 * (1 - p) * Real.exp a) +
            Real.sqrt (((2 * p - 1) / (2 * (1 - p) * Real.exp a)) ^ 2 + p / (1 - p)) := by
        ext a; exact uStar_rewrite hp1 hp2 a
      rw [heq]
      have hsq : Tendsto (fun a : ℝ =>
          ((2 * p - 1) / (2 * (1 - p) * Real.exp a)) ^ 2 + p / (1 - p)) atTop (𝓝 (p / (1 - p))) := by
        simpa using (hq_lim.pow 2).add_const (p / (1 - p))
      simpa using hq_lim.add ((Real.continuous_sqrt.tendsto _).comp hsq)
    have heq : bAsym p = Real.log (Real.sqrt (p / (1 - p))) := by
      unfold bAsym; rw [Real.log_sqrt (div_nonneg hp0.le h1p.le)]; ring
    rw [heq]
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr (by positivity)).ne').tendsto.comp hu_lim
  have hderiv_mono : ∀ a : ℝ,
      StrictMono (fun x => (1 - p) * sigTail (a - x) - p * sigTail (a + x)) := by
    intro a x y hxy
    have h1 : sigTail (a - x) < sigTail (a - y) := sigTail_strictAnti (by linarith)
    have h2 : sigTail (a + y) < sigTail (a + x) := sigTail_strictAnti (by linarith)
    nlinarith
  have hmin_b : ∀ a b : ℝ, b ≠ bStar p a → spurLogLoss p a (bStar p a) < spurLogLoss p a b := by
    intro a b hne
    have hstat := (spurLogLoss_b_deriv_eq_zero_iff hp1 hp2 a (bStar p a)).mpr rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti_on : StrictAntiOn (fun x => spurLogLoss p a x) (Set.Iic (bStar p a)) :=
        strictAntiOn_of_deriv_neg (convex_Iic _)
          (fun x _ => (hasDerivAt_spurLogLoss_b p a x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [(hasDerivAt_spurLogLoss_b p a x).deriv, ← hstat]
            exact hderiv_mono a hx)
      exact hanti_on (Set.mem_Iic.mpr (le_of_lt hlt)) (Set.mem_Iic.mpr (le_refl _)) hlt
    · have hmono_on : StrictMonoOn (fun x => spurLogLoss p a x) (Set.Ici (bStar p a)) :=
        strictMonoOn_of_deriv_pos (convex_Ici _)
          (fun x _ => (hasDerivAt_spurLogLoss_b p a x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [(hasDerivAt_spurLogLoss_b p a x).deriv, ← hstat]
            exact hderiv_mono a hx)
      exact hmono_on (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
  have haflip_pos : 0 < aFlip p := by
    unfold aFlip
    have hgt1 : 1 < (3 * p - 1) / (1 - p) := (one_lt_div h1p).mpr (by linarith)
    linarith [Real.log_pos hgt1]
  have hflip_eq : bStar p (aFlip p) = aFlip p := by
    symm
    rw [← spurLogLoss_b_deriv_eq_zero_iff hp1 hp2 (aFlip p) (aFlip p)]
    unfold sigTail aFlip
    have he2 : Real.exp (2 * ((1 / 2) * Real.log ((3 * p - 1) / (1 - p)))) =
        (3 * p - 1) / (1 - p) := by
      rw [show 2 * ((1 / 2) * Real.log ((3 * p - 1) / (1 - p))) =
        Real.log ((3 * p - 1) / (1 - p)) by ring, Real.exp_log (div_pos (by linarith) h1p)]
    have hsub0 : (1 / 2) * Real.log ((3 * p - 1) / (1 - p)) -
        (1 / 2) * Real.log ((3 * p - 1) / (1 - p)) = 0 := by ring
    have hadd2 : (1 / 2) * Real.log ((3 * p - 1) / (1 - p)) +
        (1 / 2) * Real.log ((3 * p - 1) / (1 - p)) =
        2 * ((1 / 2) * Real.log ((3 * p - 1) / (1 - p))) := by ring
    rw [hsub0, hadd2, Real.exp_zero, he2]
    have hd : 1 + (3 * p - 1) / (1 - p) = 2 * p / (1 - p) := by
      field_simp [h1p.ne']; ring
    rw [hd]
    field_simp [h1p.ne', hp0.ne']; ring
  refine ⟨hbasym_pos, hbinit_eq, hb0, hbasym_lt, hanti,
    fun a ha => ⟨hbasym_lt a, by rw [← hb0]; exact hanti.antitone ha⟩,
    htend, hmin_b, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_spurLogLoss_a p 0 0 using 1
      unfold sigTail; norm_num; ring
    · convert hasDerivAt_spurLogLoss_b p 0 0 using 1
      unfold sigTail; norm_num; ring
    · intro a b
      rw [(hasDerivAt_spurLogLoss_a p a b).deriv]
      linarith [mul_pos hp0 (sigTail_pos (a + b)), mul_pos h1p (sigTail_pos (a - b))]
    · intro a b _ hb
      rw [(hasDerivAt_spurLogLoss_b p a b).deriv]
      have hstat := (spurLogLoss_b_deriv_eq_zero_iff hp1 hp2 a (bStar p a)).mpr rfl
      rw [← hstat]
      exact hderiv_mono a (lt_of_le_of_lt hb (hbasym_lt a))
    · intro a b ha hb
      rw [(hasDerivAt_spurLogLoss_b p a b).deriv]
      have hstat := (spurLogLoss_b_deriv_eq_zero_iff hp1 hp2 a (bStar p a)).mpr rfl
      rw [← hstat]
      have hlt : bStar p a < b := lt_of_lt_of_le (by rw [← hb0]; exact hanti ha) hb
      exact hderiv_mono a hlt
  · refine ⟨haflip_pos, hflip_eq, ?_, ?_⟩
    · intro a ha
      have h1 : bStar p (aFlip p) < bStar p a := hanti ha
      linarith [hflip_eq]
    · intro a ha
      have h1 : bStar p a < bStar p (aFlip p) := hanti ha
      linarith [hflip_eq]
  · intro a b
    refine ⟨by unfold droLogLoss; simp, fun hb => ?_⟩
    rw [show droLogLoss a 0 = logLoss a by unfold droLogLoss; simp]
    unfold droLogLoss
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · exact lt_of_lt_of_le (logLoss_strictAnti (show a + b < a by linarith)) (le_max_left _ _)
    · exact lt_of_lt_of_le (logLoss_strictAnti (show a - b < a by linarith)) (le_max_right _ _)

/-! ### Part 2: Multi-Class Temperature-Scaling Calibration Optimality -/

def tempSoftmax {K : ℕ} (β : ℝ) (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (β * z k) / ∑ j : Fin K, Real.exp (β * z j)

def tempLSE {K : ℕ} (β : ℝ) (z : Fin K → ℝ) : ℝ :=
  Real.log (∑ j : Fin K, Real.exp (β * z j))

def pMeanK {K : ℕ} (p v : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k * v k

def pVarK {K : ℕ} (p v : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, p k * (v k - pMeanK p v) ^ 2

def tempNLL {N K : ℕ} (β : ℝ) (z y : Fin N → Fin K → ℝ) : ℝ :=
  (∑ i : Fin N, (tempLSE β (z i) - ∑ k : Fin K, y i k * (β * z i k))) / (N : ℝ)

def tempNLLGrad {N K : ℕ} (β : ℝ) (z y : Fin N → Fin K → ℝ) : ℝ :=
  (∑ i : Fin N, (pMeanK (tempSoftmax β (z i)) (z i) - pMeanK (y i) (z i))) / (N : ℝ)

def tempNLLHess {N K : ℕ} (β : ℝ) (z : Fin N → Fin K → ℝ) : ℝ :=
  (∑ i : Fin N, pVarK (tempSoftmax β (z i)) (z i)) / (N : ℝ)

private lemma tempSoftmax_sum_pos {K : ℕ} (hK : 0 < K) (β : ℝ) (z : Fin K → ℝ) :
    0 < ∑ j : Fin K, Real.exp (β * z j) :=
  Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

private lemma tempSoftmax_pos {K : ℕ} (hK : 0 < K) (β : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    0 < tempSoftmax β z k :=
  div_pos (Real.exp_pos _) (tempSoftmax_sum_pos hK β z)

private lemma tempSoftmax_sum_one {K : ℕ} (hK : 0 < K) (β : ℝ) (z : Fin K → ℝ) :
    ∑ k : Fin K, tempSoftmax β z k = 1 := by
  unfold tempSoftmax
  rw [← Finset.sum_div, div_self (tempSoftmax_sum_pos hK β z).ne']

private lemma hasDerivAt_tempLSE {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) (β : ℝ) :
    HasDerivAt (fun t => tempLSE t z) (pMeanK (tempSoftmax β z) z) β := by
  unfold tempLSE
  have hsum : HasDerivAt (fun t => ∑ j : Fin K, Real.exp (t * z j))
      (∑ j : Fin K, Real.exp (β * z j) * z j) β := by
    have h1 := HasDerivAt.sum (u := Finset.univ) (fun j _ =>
      ((hasDerivAt_id β).mul_const (z j)).exp)
    convert h1 using 1
    · ext t; simp
    · exact Finset.sum_congr rfl fun j _ => by simp
  have hlog := hsum.log (tempSoftmax_sum_pos hK β z).ne'
  convert hlog using 1
  unfold pMeanK tempSoftmax
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma hasDerivAt_tempSoftmax {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) (k : Fin K) (β : ℝ) :
    HasDerivAt (fun t => tempSoftmax t z k)
      (tempSoftmax β z k * (z k - pMeanK (tempSoftmax β z) z)) β := by
  unfold tempSoftmax
  have hnum : HasDerivAt (fun t => Real.exp (t * z k)) (Real.exp (β * z k) * z k) β := by
    simpa using ((hasDerivAt_id β).mul_const (z k)).exp
  have hden : HasDerivAt (fun t => ∑ j : Fin K, Real.exp (t * z j))
      (∑ j : Fin K, Real.exp (β * z j) * z j) β := by
    have h1 := HasDerivAt.sum (u := Finset.univ) (fun j _ =>
      ((hasDerivAt_id β).mul_const (z j)).exp)
    convert h1 using 1
    · ext t; simp
    · exact Finset.sum_congr rfl fun j _ => by simp
  have hS := tempSoftmax_sum_pos hK β z
  have hq := hnum.div hden hS.ne'
  convert hq using 1
  unfold pMeanK
  have hS_eq : ∑ j : Fin K, Real.exp (β * z j) * z j =
      (∑ j : Fin K, Real.exp (β * z j)) *
        ∑ j : Fin K, Real.exp (β * z j) / (∑ l : Fin K, Real.exp (β * z l)) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hS.ne']
  rw [hS_eq]
  field_simp [hS.ne']

private lemma hasDerivAt_pMeanK_tempSoftmax {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) (β : ℝ) :
    HasDerivAt (fun t => pMeanK (tempSoftmax t z) z) (pVarK (tempSoftmax β z) z) β := by
  have h := HasDerivAt.sum (u := Finset.univ) (fun k _ =>
    (hasDerivAt_tempSoftmax hK z k β).mul_const (z k))
  have hvar : ∑ k : Fin K, tempSoftmax β z k * (z k - pMeanK (tempSoftmax β z) z) * z k =
      pVarK (tempSoftmax β z) z := by
    set p := tempSoftmax β z
    set m := pMeanK p z
    have hp1 : ∑ k : Fin K, p k = 1 := tempSoftmax_sum_one hK β z
    have hm : ∑ k : Fin K, p k * z k = m := rfl
    unfold pVarK
    have h0 : ∑ k : Fin K, p k * (z k - m) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, hm, sub_self]
    symm
    calc ∑ k : Fin K, p k * (z k - m) ^ 2
        = ∑ k : Fin K, p k * (z k - m) * z k - m * ∑ k : Fin K, p k * (z k - m) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin K, p k * (z k - m) * z k := by rw [h0, mul_zero, sub_zero]
  rw [← hvar]
  convert h using 1
  ext t; unfold pMeanK; simp

private lemma pVarK_nonneg_and_pos_iff {K : ℕ} (hK : 0 < K) (β : ℝ) (z : Fin K → ℝ) :
    0 ≤ pVarK (tempSoftmax β z) z ∧
    (0 < pVarK (tempSoftmax β z) z ↔ ∃ k₁ k₂ : Fin K, z k₁ ≠ z k₂) := by
  set p := tempSoftmax β z
  set m := pMeanK p z
  have hnn : 0 ≤ pVarK p z :=
    Finset.sum_nonneg fun k _ => mul_nonneg (tempSoftmax_pos hK β z k).le (sq_nonneg _)
  refine ⟨hnn, ?_⟩
  constructor
  · intro hpos
    by_contra hall
    push_neg at hall
    have hconst : ∀ k : Fin K, z k = z ⟨0, hK⟩ := fun k => hall k ⟨0, hK⟩
    have hm_eq : m = z ⟨0, hK⟩ := by
      change ∑ k : Fin K, p k * z k = z ⟨0, hK⟩
      have heq : ∑ k : Fin K, p k * z k = ∑ k : Fin K, p k * z ⟨0, hK⟩ :=
        Finset.sum_congr rfl fun k _ => by rw [hconst k]
      rw [heq, ← Finset.sum_mul, tempSoftmax_sum_one hK β z, one_mul]
    have hz : pVarK p z = 0 := by
      change ∑ k : Fin K, p k * (z k - m) ^ 2 = 0
      exact Finset.sum_eq_zero fun k _ => by rw [hconst k, hm_eq, sub_self]; ring
    linarith
  · rintro ⟨k₁, k₂, hne⟩
    apply lt_of_le_of_ne hnn
    intro hz
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      mul_nonneg (tempSoftmax_pos hK β z k).le (sq_nonneg _)).mp hz.symm
    have he1 : z k₁ = m := by
      rcases mul_eq_zero.mp (hzero k₁ (Finset.mem_univ _)) with hp | hsq
      · exact absurd hp (tempSoftmax_pos hK β z k₁).ne'
      · linarith [sq_eq_zero_iff.mp hsq]
    have he2 : z k₂ = m := by
      rcases mul_eq_zero.mp (hzero k₂ (Finset.mem_univ _)) with hp | hsq
      · exact absurd hp (tempSoftmax_pos hK β z k₂).ne'
      · linarith [sq_eq_zero_iff.mp hsq]
    exact hne (he1.trans he2.symm)

private lemma hasDerivAt_tempNLL {N K : ℕ} (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (β : ℝ) :
    HasDerivAt (fun t => tempNLL t z y) (tempNLLGrad β z y) β := by
  have h := (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_tempLSE hK (z i) β).sub
      (HasDerivAt.sum (u := Finset.univ) (fun k _ =>
        ((hasDerivAt_id β).mul_const (z i k)).const_mul (y i k))))).div_const (N : ℝ)
  convert h using 1
  · ext t; unfold tempNLL; simp
  · unfold tempNLLGrad pMeanK; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp

private lemma hasDerivAt_tempNLLGrad {N K : ℕ} (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (β : ℝ) :
    HasDerivAt (fun t => tempNLLGrad t z y) (tempNLLHess β z) β := by
  have h := (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_pMeanK_tempSoftmax hK (z i) β).sub_const (pMeanK (y i) (z i)))).div_const (N : ℝ)
  convert h using 1
  ext t; unfold tempNLLGrad; simp

private lemma pMeanK_tempSoftmax_tendsto_max {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    let M := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ z
    Tendsto (fun β : ℝ => pMeanK (tempSoftmax β z) z) atTop (𝓝 M) := by
  intro M
  rcases Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ z with ⟨kStar, _, hkStar⟩
  set m := Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ z
  have hm_le : ∀ k : Fin K, m ≤ z k := fun k => Finset.inf'_le z (Finset.mem_univ k)
  have hM_ge : ∀ k : Fin K, z k ≤ M := fun k => Finset.le_sup' z (Finset.mem_univ k)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := (K : ℝ) * (M - m)
  have hC_nn : 0 ≤ C := mul_nonneg (Nat.cast_nonneg K) (by linarith [hm_le kStar, hM_ge kStar])
  set B := (2 * C) / ε + 1
  use max 1 (Real.log B / (ε / 2))
  intro β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hβ)
  have hle_M : pMeanK (tempSoftmax β z) z ≤ M := by
    unfold pMeanK
    calc ∑ k : Fin K, tempSoftmax β z k * z k
        ≤ ∑ k : Fin K, tempSoftmax β z k * M :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hM_ge k) (tempSoftmax_pos hK β z k).le
      _ = (∑ k : Fin K, tempSoftmax β z k) * M := (Finset.sum_mul ..).symm
      _ = M := by rw [tempSoftmax_sum_one hK β z, one_mul]
  have hbad_weight : ∀ k : Fin K, z k < M - ε / 2 → tempSoftmax β z k ≤ Real.exp (-(β * (ε / 2))) := by
    intro k hk
    unfold tempSoftmax
    have hden_ge : Real.exp (β * M) ≤ ∑ j : Fin K, Real.exp (β * z j) := by
      have hz_eq : M = z kStar := hkStar
      rw [hz_eq]
      exact Finset.single_le_sum (f := fun j : Fin K => Real.exp (β * z j))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ kStar)
    calc Real.exp (β * z k) / ∑ j : Fin K, Real.exp (β * z j)
        ≤ Real.exp (β * z k) / Real.exp (β * M) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hden_ge
      _ = Real.exp (β * (z k - M)) := by rw [← Real.exp_sub]; ring_nf
      _ ≤ Real.exp (-(β * (ε / 2))) := Real.exp_le_exp.mpr (by nlinarith)
  have hgap_le : M - pMeanK (tempSoftmax β z) z ≤ ε / 2 + C * Real.exp (-(β * (ε / 2))) := by
    have hdiff_eq : M - pMeanK (tempSoftmax β z) z =
        ∑ k : Fin K, tempSoftmax β z k * (M - z k) := by
      unfold pMeanK
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, tempSoftmax_sum_one hK β z, one_mul]
    rw [hdiff_eq]
    have hterm : ∀ k : Fin K, tempSoftmax β z k * (M - z k) ≤
        tempSoftmax β z k * (ε / 2) + (M - m) * Real.exp (-(β * (ε / 2))) := by
      intro k
      by_cases hk : z k < M - ε / 2
      · have h1 := mul_le_mul_of_nonneg_right (hbad_weight k hk) (show 0 ≤ M - z k by linarith [hM_ge k])
        have h2 : Real.exp (-(β * (ε / 2))) * (M - z k) ≤ (M - m) * Real.exp (-(β * (ε / 2))) := by
          nlinarith [Real.exp_pos (-(β * (ε / 2))), hm_le k]
        have h3 : 0 ≤ tempSoftmax β z k * (ε / 2) :=
          mul_nonneg (tempSoftmax_pos hK β z k).le (by linarith)
        linarith
      · push_neg at hk
        have h1 : tempSoftmax β z k * (M - z k) ≤ tempSoftmax β z k * (ε / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (tempSoftmax_pos hK β z k).le
        have h2 : 0 ≤ (M - m) * Real.exp (-(β * (ε / 2))) :=
          mul_nonneg (by linarith [hm_le kStar, hM_ge kStar]) (Real.exp_pos _).le
        linarith
    calc ∑ k : Fin K, tempSoftmax β z k * (M - z k)
        ≤ ∑ k : Fin K, (tempSoftmax β z k * (ε / 2) + (M - m) * Real.exp (-(β * (ε / 2)))) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (∑ k : Fin K, tempSoftmax β z k) * (ε / 2) + C * Real.exp (-(β * (ε / 2))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          dsimp only [C]; ring
      _ = ε / 2 + C * Real.exp (-(β * (ε / 2))) := by rw [tempSoftmax_sum_one hK β z, one_mul]
  have hexp_lt : C * Real.exp (-(β * (ε / 2))) < ε / 2 := by
    have hlogB : Real.log B ≤ β * (ε / 2) := by
      have := le_trans (le_max_right _ _) hβ
      exact (div_le_iff₀ (by linarith : 0 < ε / 2)).mp this
    have hB_pos : 0 < B := by positivity
    have hB_le : B ≤ Real.exp (β * (ε / 2)) := by
      rw [← Real.exp_log hB_pos]; exact Real.exp_le_exp.mpr hlogB
    have hexp_inv : Real.exp (-(β * (ε / 2))) ≤ B⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hB_pos hB_le
    calc C * Real.exp (-(β * (ε / 2))) ≤ C * B⁻¹ := mul_le_mul_of_nonneg_left hexp_inv hC_nn
      _ < ε / 2 := by
          rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hB_pos]
          dsimp only [B]
          have : (ε / 2) * (2 * C / ε) = C := by field_simp [hε.ne']
          linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- **Theorem 2 (`D-7`)**: Multi-class (`N ≥ 1, K ≥ 2`) temperature-scaling calibration optimality:
exact cross-entropy form, shift invariance, Top-1 order preservation, exact 1st/2nd derivatives
(`𝔼_p[z] - 𝔼_y[z]` and `Var_p(z)`), strict convexity iff non-constant logits, unique global
optimum, overconfidence/underconfidence phase transition at `T = 1`, and IVT existence of a unique
finite positive temperature `T* = 1/β* > 0`. -/
theorem temperature_scaling_multiclass_calibration {N K : ℕ} (hN : 0 < N) (hK : 0 < K)
    (z y : Fin N → Fin K → ℝ) (hy_sum : ∀ i, ∑ k : Fin K, y i k = 1) :
    -- (1) Exact cross-entropy identity, uniform β = 0 ceiling, shift invariance & Top-1 lock
    (∀ β : ℝ, tempNLL β z y =
      (∑ i : Fin N, -∑ k : Fin K, y i k * Real.log (tempSoftmax β (z i) k)) / (N : ℝ)) ∧
    tempNLL 0 z y = Real.log (K : ℝ) ∧
    (∀ (β : ℝ) (c : Fin N → ℝ),
      tempNLL β (fun i k => z i k + c i) y = tempNLL β z y) ∧
    (∀ (β : ℝ), 0 < β → ∀ (i : Fin N) (k₁ k₂ : Fin K),
      tempSoftmax β (z i) k₁ > tempSoftmax β (z i) k₂ ↔ z i k₁ > z i k₂) ∧
    -- (2) Exact 1st & 2nd derivatives and strict convexity iff non-constant logits
    (∀ β : ℝ, HasDerivAt (fun t => tempNLL t z y) (tempNLLGrad β z y) β) ∧
    (∀ β : ℝ, HasDerivAt (fun t => tempNLLGrad t z y) (tempNLLHess β z) β) ∧
    (∀ β : ℝ, 0 ≤ tempNLLHess β z ∧
      (0 < tempNLLHess β z ↔ ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂)) ∧
    -- (3) Global uniqueness, overconfidence/underconfidence transition at T = 1 & IVT existence
    ((∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) →
      StrictMono (fun β => tempNLLGrad β z y) ∧
      (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) ∧
      (0 < tempNLLGrad 1 z y →
        (∀ β : ℝ, 1 < β → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → βStar < 1)) ∧
      (tempNLLGrad 1 z y < 0 →
        (∀ β : ℝ, β < 1 → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → 1 < βStar))) ∧
    ((∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) <
        (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) →
      (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) <
        (∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i)) / (N : ℝ) →
      ∃ βStar : ℝ, 0 < βStar ∧ tempNLLGrad βStar z y = 0 ∧
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hhess_iff : ∀ β : ℝ, 0 ≤ tempNLLHess β z ∧
      (0 < tempNLLHess β z ↔ ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) := by
    intro β
    unfold tempNLLHess
    have hnn : 0 ≤ (∑ i : Fin N, pVarK (tempSoftmax β (z i)) (z i)) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ => (pVarK_nonneg_and_pos_iff hK β (z i)).1) hN_pos.le
    refine ⟨hnn, ?_⟩
    rw [div_pos_iff_of_pos_right hN_pos]
    constructor
    · intro hpos
      by_contra hall
      push_neg at hall
      have h0 : ∑ i : Fin N, pVarK (tempSoftmax β (z i)) (z i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have := (pVarK_nonneg_and_pos_iff hK β (z i)).1
          by_contra hne
          rcases (pVarK_nonneg_and_pos_iff hK β (z i)).2.mp (lt_of_le_of_ne this (Ne.symm hne))
            with ⟨k₁, k₂, hk⟩
          exact hk (hall i k₁ k₂)
      linarith
    · rintro ⟨i, k₁, k₂, hne⟩
      exact lt_of_lt_of_le ((pVarK_nonneg_and_pos_iff hK β (z i)).2.mpr ⟨k₁, k₂, hne⟩)
        (Finset.single_le_sum (fun j _ => (pVarK_nonneg_and_pos_iff hK β (z j)).1) (Finset.mem_univ i))
  have hstrict_pack : (∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂) →
      StrictMono (fun β => tempNLLGrad β z y) ∧
      (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y) ∧
      (0 < tempNLLGrad 1 z y →
        (∀ β : ℝ, 1 < β → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → βStar < 1)) ∧
      (tempNLLGrad 1 z y < 0 →
        (∀ β : ℝ, β < 1 → tempNLL 1 z y < tempNLL β z y) ∧
        (∀ βStar : ℝ, tempNLLGrad βStar z y = 0 → 1 < βStar)) := by
    intro hnc
    have hg_mono : StrictMono (fun β => tempNLLGrad β z y) :=
      strictMono_of_deriv_pos (fun β => by
        rw [(hasDerivAt_tempNLLGrad hK z y β).deriv]
        exact (hhess_iff β).2.mpr hnc)
    have huniq : ∀ βStar : ℝ, tempNLLGrad βStar z y = 0 →
        ∀ β : ℝ, β ≠ βStar → tempNLL βStar z y < tempNLL β z y := by
      intro βStar h0 β hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha : StrictAntiOn (fun t => tempNLL t z y) (Set.Iic βStar) :=
          strictAntiOn_of_deriv_neg (convex_Iic _)
            (fun x _ => (hasDerivAt_tempNLL hK z y x).differentiableAt.continuousAt.continuousWithinAt)
            (fun x hx => by
              rw [interior_Iic] at hx
              rw [(hasDerivAt_tempNLL hK z y x).deriv, ← h0]; exact hg_mono hx)
        exact ha (Set.mem_Iic.mpr (le_of_lt hlt)) (Set.mem_Iic.mpr (le_refl _)) hlt
      · have hm : StrictMonoOn (fun t => tempNLL t z y) (Set.Ici βStar) :=
          strictMonoOn_of_deriv_pos (convex_Ici _)
            (fun x _ => (hasDerivAt_tempNLL hK z y x).differentiableAt.continuousAt.continuousWithinAt)
            (fun x hx => by
              rw [interior_Ici] at hx
              rw [(hasDerivAt_tempNLL hK z y x).deriv, ← h0]; exact hg_mono hx)
        exact hm (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (le_of_lt hgt)) hgt
    refine ⟨hg_mono, huniq, ?_, ?_⟩
    · intro hpos
      refine ⟨fun β hβ => ?_, fun βStar h0 => hg_mono.lt_iff_lt.mp (by linarith)⟩
      have hm : StrictMonoOn (fun t => tempNLL t z y) (Set.Ici 1) :=
        strictMonoOn_of_deriv_pos (convex_Ici _)
          (fun x _ => (hasDerivAt_tempNLL hK z y x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [(hasDerivAt_tempNLL hK z y x).deriv]; exact lt_trans hpos (hg_mono hx))
      exact hm (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (le_of_lt hβ)) hβ
    · intro hneg
      refine ⟨fun β hβ => ?_, fun βStar h0 => hg_mono.lt_iff_lt.mp (by linarith)⟩
      have ha : StrictAntiOn (fun t => tempNLL t z y) (Set.Iic 1) :=
        strictAntiOn_of_deriv_neg (convex_Iic _)
          (fun x _ => (hasDerivAt_tempNLL hK z y x).differentiableAt.continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [(hasDerivAt_tempNLL hK z y x).deriv]; exact lt_trans (hg_mono hx) hneg)
      exact ha (Set.mem_Iic.mpr (le_of_lt hβ)) (Set.mem_Iic.mpr (le_refl _)) hβ
  refine ⟨?_, ?_, ?_, ?_, hasDerivAt_tempNLL hK z y, hasDerivAt_tempNLLGrad hK z y,
    hhess_iff, hstrict_pack, ?_⟩
  · intro β; unfold tempNLL tempLSE tempSoftmax
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hlog : ∀ k : Fin K, Real.log (Real.exp (β * z i k) / ∑ j : Fin K, Real.exp (β * z i j)) =
        β * z i k - Real.log (∑ j : Fin K, Real.exp (β * z i j)) := fun k => by
      rw [Real.log_div (Real.exp_pos _).ne' (tempSoftmax_sum_pos hK β (z i)).ne', Real.log_exp]
    simp only [hlog, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy_sum i, one_mul]
    ring
  · unfold tempNLL tempLSE
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  · intro β c; unfold tempNLL tempLSE
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_eq : ∑ j : Fin K, Real.exp (β * (z i j + c i)) =
        Real.exp (β * c i) * ∑ j : Fin K, Real.exp (β * z i j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_add, Real.exp_add, mul_comm]
    rw [hsum_eq, Real.log_mul (Real.exp_pos _).ne' (tempSoftmax_sum_pos hK β (z i)).ne', Real.log_exp]
    have hyc : ∑ k : Fin K, y i k * (β * (z i k + c i)) =
        (∑ k : Fin K, y i k * (β * z i k)) + β * c i := by
      calc ∑ k : Fin K, y i k * (β * (z i k + c i))
          = ∑ k : Fin K, (y i k * (β * z i k) + y i k * (β * c i)) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin K, y i k * (β * z i k)) + (∑ k : Fin K, y i k) * (β * c i) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = _ := by rw [hy_sum i, one_mul]
    linarith
  · intro β hβ i k₁ k₂; unfold tempSoftmax
    have hS := tempSoftmax_sum_pos hK β (z i)
    rw [gt_iff_lt, gt_iff_lt, div_lt_div_iff_of_pos_right hS, Real.exp_lt_exp]
    exact mul_lt_mul_iff_right₀ hβ
  · intro hlo hhi
    have hnc : ∃ i : Fin N, ∃ k₁ k₂ : Fin K, z i k₁ ≠ z i k₂ := by
      by_contra hall; push_neg at hall
      have heq_m : ∀ i : Fin N, pMeanK (y i) (z i) = (∑ k : Fin K, z i k) / (K : ℝ) := by
        intro i; unfold pMeanK
        have hc : ∀ k : Fin K, z i k = z i ⟨0, hK⟩ := fun k => hall i k ⟨0, hK⟩
        have h1 : ∑ k : Fin K, y i k * z i k = z i ⟨0, hK⟩ := by
          calc ∑ k : Fin K, y i k * z i k = ∑ k : Fin K, y i k * z i ⟨0, hK⟩ :=
                Finset.sum_congr rfl fun k _ => by rw [hc k]
            _ = (∑ k : Fin K, y i k) * z i ⟨0, hK⟩ := (Finset.sum_mul ..).symm
            _ = z i ⟨0, hK⟩ := by rw [hy_sum i, one_mul]
        have h2 : (∑ k : Fin K, z i k) / (K : ℝ) = z i ⟨0, hK⟩ := by
          have := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hc k)
          rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne']
        linarith
      have : (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) =
          (∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) := by
        congr 1; exact Finset.sum_congr rfl fun i _ => heq_m i
      linarith
    have hg0 : tempNLLGrad 0 z y < 0 := by
      unfold tempNLLGrad
      have heq : ∀ i : Fin N, pMeanK (tempSoftmax 0 (z i)) (z i) = (∑ k : Fin K, z i k) / (K : ℝ) := by
        intro i; unfold pMeanK tempSoftmax
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]
      have hrew : (∑ i : Fin N, (pMeanK (tempSoftmax 0 (z i)) (z i) - pMeanK (y i) (z i))) / (N : ℝ) =
          (∑ i : Fin N, (∑ k : Fin K, z i k) / (K : ℝ)) / (N : ℝ) -
          (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) := by
        simp only [heq, Finset.sum_sub_distrib, sub_div]
      linarith
    have hlim : Tendsto (fun β : ℝ => tempNLLGrad β z y) atTop
        (𝓝 ((∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i)) / (N : ℝ) -
          (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ))) := by
      have hrew : (fun β : ℝ => tempNLLGrad β z y) = fun β =>
          (∑ i : Fin N, pMeanK (tempSoftmax β (z i)) (z i)) / (N : ℝ) -
          (∑ i : Fin N, pMeanK (y i) (z i)) / (N : ℝ) := by
        ext β; unfold tempNLLGrad; simp only [Finset.sum_sub_distrib, sub_div]
      rw [hrew]
      have hsum : Tendsto (fun β : ℝ => ∑ i : Fin N, pMeanK (tempSoftmax β (z i)) (z i)) atTop
          (𝓝 (∑ i : Fin N, Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (z i))) :=
        tendsto_finset_sum Finset.univ fun i _ => pMeanK_tempSoftmax_tendsto_max hK (z i)
      exact (hsum.div_const (N : ℝ)).sub_const _
    have hpos_ev : ∀ᶠ β : ℝ in atTop, 0 < tempNLLGrad β z y :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    rcases Filter.eventually_atTop.mp hpos_ev with ⟨B0, hB0⟩
    set B := max B0 1
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hB_grad : 0 < tempNLLGrad B z y := hB0 B (le_max_left _ _)
    have hcont : ContinuousOn (fun β => tempNLLGrad β z y) (Set.Icc 0 B) :=
      fun x _ => (hasDerivAt_tempNLLGrad hK z y x).differentiableAt.continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (tempNLLGrad 0 z y) (tempNLLGrad B z y) := ⟨hg0.le, hB_grad.le⟩
    rcases intermediate_value_Icc hB_pos.le hcont h0_mem with ⟨βStar, hmem, hzero⟩
    have hβ_pos : 0 < βStar := lt_of_le_of_ne hmem.1 (fun heq => by rw [← heq] at hzero; linarith)
    exact ⟨βStar, hβ_pos, hzero, (hstrict_pack hnc).2.1 βStar hzero⟩

/-! ### Part 3: Continuous-Measure Radon–Nikodym Importance Weighting & ESS Shift Bounds -/

def iwDensity {α : Type*} [MeasurableSpace α] (ν μ : Measure α) (x : α) : ℝ :=
  (ν.rnDeriv μ x).toReal

def chiSqDiv {α : Type*} [MeasurableSpace α] (ν μ : Measure α) : ℝ :=
  ∫ x, (iwDensity ν μ x - 1) ^ 2 ∂μ

def contESS (n : ℝ) (chiSq : ℝ) : ℝ := n / (1 + chiSq)

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (_hg_meas : AEStronglyMeasurable g μ)
    (hg_int : Integrable g μ) (hg2_int : Integrable (fun x => g x ^ 2) μ) :
    ∫ x, |g x| ∂μ ≤ Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set a := ∫ x, |g x| ∂μ
  set b := ∫ x, g x ^ 2 ∂μ
  have hdisc : ∀ t : ℝ, 0 ≤ b - 2 * a * t + t ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ x, (|g x| - t) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have heval : ∫ x, (|g x| - t) ^ 2 ∂μ = b - 2 * a * t + t ^ 2 := by
      have hsub_eq : (fun x => (|g x| - t) ^ 2) = fun x => (g x ^ 2 - (2 * t) * |g x|) + t ^ 2 := by
        ext x; rw [sub_sq, sq_abs]; ring
      have hgi : Integrable (fun x => g x ^ 2 - (2 * t) * |g x|) μ :=
        hg2_int.sub (hg_int.abs.const_mul (2 * t))
      rw [hsub_eq, integral_add hgi (integrable_const (t ^ 2)),
        integral_sub hg2_int (hg_int.abs.const_mul (2 * t)), integral_const_mul, integral_const]
      simp [a, b]; ring
    linarith
  have hsq : a ^ 2 ≤ b := by have := hdisc a; nlinarith
  have ha_nn : 0 ≤ a := integral_nonneg fun x => abs_nonneg _
  rw [← Real.sqrt_sq ha_nn]
  exact Real.sqrt_le_sqrt hsq

private lemma integrable_rnDeriv_mul_iff' {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) {f : α → ℝ} :
    Integrable (fun x => (ν.rnDeriv μ x).toReal * f x) μ ↔ Integrable f ν := by
  simpa [smul_eq_mul] using (integrable_rnDeriv_smul_iff (μ := ν) (ν := μ) (f := f) hνμ)

private lemma integral_rnDeriv_mul' {α : Type*} [MeasurableSpace α]
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) {f : α → ℝ} :
    ∫ x, (ν.rnDeriv μ x).toReal * f x ∂μ = ∫ x, f x ∂ν := by
  simpa [smul_eq_mul] using (integral_rnDeriv_smul (μ := ν) (ν := μ) (f := f) hνμ)

/-- **Theorem 3 (`D-7`)**: General continuous-measure Radon–Nikodym importance weighting for
arbitrary probability measures `ν ≪ μ`: exact unbiasedness, `χ²` variance & `χ² = 0 ↔ ν = μ`,
Cauchy–Schwarz TV / risk-shift bound, bounded density-ratio `ESS(n) ∈ [n/B, n]` & IW second-moment
bound, and clipped-weight bias-variance trade-off. -/
theorem covariate_shift_radon_nikodym_and_ess {α : Type*} [MeasurableSpace α]
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    let w := iwDensity ν μ
    -- (1) Exact continuous unbiasedness & unit expectation
    (∀ ℓ : α → ℝ, (Integrable (fun x => w x * ℓ x) μ ↔ Integrable ℓ ν) ∧
      ∫ x, w x * ℓ x ∂μ = ∫ x, ℓ x ∂ν) ∧
    (Integrable w μ ∧ ∫ x, w x ∂μ = 1) ∧
    -- (2) Exact χ² divergence identity, χ² = 0 ↔ ν = μ & TV / bounded-loss shift bound
    (Integrable (fun x => w x ^ 2) μ →
      0 ≤ chiSqDiv ν μ ∧
      chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 ∧
      (chiSqDiv ν μ = 0 ↔ ν = μ) ∧
      ∫ x, |w x - 1| ∂μ ≤ Real.sqrt (chiSqDiv ν μ) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ), 0 ≤ M → AEStronglyMeasurable ℓ μ →
        (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        |∫ x, ℓ x ∂ν - ∫ x, ℓ x ∂μ| ≤ M * Real.sqrt (chiSqDiv ν μ)) ∧
      (∀ (ℓ : α → ℝ) (M : ℝ) (n : ℝ), 0 ≤ M → 0 < n →
        AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
        (∫ x, (w x * ℓ x) ^ 2 ∂μ) / n ≤ M ^ 2 / contESS n (chiSqDiv ν μ))) ∧
    -- (3) Bounded density ratio w ≤ B a.e. ⇒ 1 ≤ B, χ² ≤ B - 1 & ESS ∈ [n/B, n]
    (∀ B : ℝ, (∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ ENNReal.ofReal B) →
      1 ≤ B ∧
      (∀ ℓ : α → ℝ, Integrable ℓ μ → (∀ᵐ x ∂μ, 0 ≤ ℓ x) → ∫ x, ℓ x ∂ν ≤ B * ∫ x, ℓ x ∂μ) ∧
      Integrable (fun x => w x ^ 2) μ ∧
      chiSqDiv ν μ ≤ B - 1 ∧
      (∀ n : ℝ, 0 < n → n / B ≤ contESS n (chiSqDiv ν μ) ∧ contESS n (chiSqDiv ν μ) ≤ n)) ∧
    -- (4) Clipped importance weight w_C = min(w, C) variance cap & bias bound
    (∀ (C M : ℝ) (ℓ : α → ℝ), 0 < C → 0 ≤ M →
      AEStronglyMeasurable ℓ μ → (∀ᵐ x ∂μ, |ℓ x| ≤ M) →
      let wC := fun x => min (w x) C
      ∫ x, (wC x) ^ 2 ∂μ ≤ C ∧
      |∫ x, wC x * ℓ x ∂μ - ∫ x, ℓ x ∂ν| ≤ M * ∫ x, (w x - wC x) ∂μ) := by
  intro w
  have hw_nn : ∀ x, 0 ≤ w x := fun x => ENNReal.toReal_nonneg
  have hw_int : Integrable w μ := by
    have := (integrable_rnDeriv_mul_iff' hνμ (f := fun _ : α => (1 : ℝ))).mpr (integrable_const 1)
    simpa [w, iwDensity] using this
  have hw_one : ∫ x, w x ∂μ = 1 := by
    have := Measure.integral_toReal_rnDeriv (μ := ν) (ν := μ) hνμ
    simpa [w, iwDensity, Measure.real] using this
  have hw_meas : AEStronglyMeasurable w μ := hw_int.aestronglyMeasurable
  have hchi_eq_and_nn : Integrable (fun x => w x ^ 2) μ →
      Integrable (fun x => (w x - 1) ^ 2) μ ∧ 0 ≤ chiSqDiv ν μ ∧
      chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 := by
    intro hw2
    have hsub_int : Integrable (fun x => (w x - 1) ^ 2) μ := by
      have heq : (fun x => (w x - 1) ^ 2) = fun x => w x ^ 2 - 2 * w x + 1 := by ext x; ring
      rw [heq]; exact (hw2.sub (hw_int.const_mul 2)).add (integrable_const 1)
    have hnn : 0 ≤ chiSqDiv ν μ := integral_nonneg fun x => sq_nonneg _
    have heval : chiSqDiv ν μ = (∫ x, w x ^ 2 ∂μ) - 1 := by
      change ∫ x, (w x - 1) ^ 2 ∂μ = _
      have heq : (fun x => (w x - 1) ^ 2) = fun x => (w x ^ 2 - 2 * w x) + 1 := by ext x; ring
      have hwi : Integrable (fun x => w x ^ 2 - 2 * w x) μ := hw2.sub (hw_int.const_mul 2)
      rw [heq, integral_add hwi (integrable_const 1),
        integral_sub hw2 (hw_int.const_mul 2), integral_const_mul, hw_one, integral_const]
      simp; ring
    exact ⟨hsub_int, hnn, heval⟩
  refine ⟨fun ℓ => ⟨integrable_rnDeriv_mul_iff' hνμ, integral_rnDeriv_mul' hνμ⟩,
    ⟨hw_int, hw_one⟩, ?_, ?_, ?_⟩
  · intro hw2
    rcases hchi_eq_and_nn hw2 with ⟨hsub_int, hchi_nn, hchi_eq⟩
    have htv : ∫ x, |w x - 1| ∂μ ≤ Real.sqrt (chiSqDiv ν μ) :=
      integral_abs_le_sqrt_integral_sq μ (hw_meas.sub aestronglyMeasurable_const)
        (hw_int.sub (integrable_const 1)) hsub_int
    have hiff : chiSqDiv ν μ = 0 ↔ ν = μ := by
      constructor
      · intro h0
        have hae0 : (fun x => (w x - 1) ^ 2) =ᵐ[μ] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hsub_int).mp h0
        have hnt : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≠ ⊤ := Measure.rnDeriv_ne_top ν μ
        have hrn1 : ν.rnDeriv μ =ᵐ[μ] 1 := by
          filter_upwards [hae0, hnt] with x hx hxtop
          have hw1 : (ν.rnDeriv μ x).toReal = 1 := by
            have h0' : (ν.rnDeriv μ x).toReal - 1 = 0 := sq_eq_zero_iff.mp (by simpa [w, iwDensity] using hx)
            linarith
          have : ν.rnDeriv μ x = ENNReal.ofReal ((ν.rnDeriv μ x).toReal) := (ENNReal.ofReal_toReal hxtop).symm
          rw [this, hw1, ENNReal.ofReal_one]; rfl
        exact (Measure.rnDeriv_eq_one_iff_eq hνμ).mp hrn1
      · intro heq; subst heq
        have hrn1 : ν.rnDeriv ν =ᵐ[ν] 1 := (Measure.rnDeriv_eq_one_iff_eq Measure.AbsolutelyContinuous.rfl).mpr rfl
        unfold chiSqDiv
        have hae0 : (fun x => (w x - 1) ^ 2) =ᵐ[ν] 0 := by
          filter_upwards [hrn1] with x hx
          simp [w, iwDensity, hx]
        rw [integral_congr_ae hae0]; simp
    refine ⟨hchi_nn, hchi_eq, hiff, htv, ?_, ?_⟩
    · intro ℓ M hM hℓ_meas hℓ_bd
      have hℓ_int_μ : Integrable ℓ μ := Integrable.mono' (integrable_const M) hℓ_meas
        (by filter_upwards [hℓ_bd] with x hx; simpa [Real.norm_eq_abs] using hx)
      have hwℓ_int : Integrable (fun x => w x * ℓ x) μ :=
        Integrable.mono' (hw_int.const_mul M) (hw_meas.mul hℓ_meas)
          (by
            filter_upwards [hℓ_bd] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x)]
            have := mul_le_mul_of_nonneg_left hx (hw_nn x)
            linarith)
      have hdiff_eq : ∫ x, ℓ x ∂ν - ∫ x, ℓ x ∂μ = ∫ x, (w x - 1) * ℓ x ∂μ := by
        rw [← integral_rnDeriv_mul' hνμ]
        change ∫ x, w x * ℓ x ∂μ - ∫ x, ℓ x ∂μ = ∫ x, (w x - 1) * ℓ x ∂μ
        rw [← integral_sub hwℓ_int hℓ_int_μ]
        congr 1; ext x; ring
      rw [hdiff_eq]
      calc |∫ x, (w x - 1) * ℓ x ∂μ|
          ≤ ∫ x, |(w x - 1) * ℓ x| ∂μ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => (w x - 1) * ℓ x)
        _ ≤ ∫ x, M * |w x - 1| ∂μ := by
            have hint_sub : Integrable (fun x => (w x - 1) * ℓ x) μ :=
              (hwℓ_int.sub hℓ_int_μ).congr (Eventually.of_forall fun x => by change w x * ℓ x - ℓ x = _; ring)
            apply integral_mono_ae hint_sub.abs
              ((hw_int.sub (integrable_const 1)).abs.const_mul M)
            filter_upwards [hℓ_bd] with x hx
            rw [abs_mul, mul_comm M]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg (w x - 1))
        _ = M * ∫ x, |w x - 1| ∂μ := integral_const_mul _ _
        _ ≤ M * Real.sqrt (chiSqDiv ν μ) := mul_le_mul_of_nonneg_left htv hM
    · intro ℓ M n _ hn hℓ_meas hℓ_bd
      have hM2_le : ∫ x, (w x * ℓ x) ^ 2 ∂μ ≤ M ^ 2 * ∫ x, w x ^ 2 ∂μ := by
        have hwℓ2_int : Integrable (fun x => (w x * ℓ x) ^ 2) μ :=
          Integrable.mono' (hw2.const_mul (M ^ 2)) ((hw_meas.mul hℓ_meas).pow 2)
            (by
              filter_upwards [hℓ_bd] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
              have hsq : ℓ x ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx]
              nlinarith [sq_nonneg (w x)])
        rw [← integral_const_mul]
        apply integral_mono_ae hwℓ2_int (hw2.const_mul (M ^ 2))
        filter_upwards [hℓ_bd] with x hx
        rw [mul_pow]
        have hsq : ℓ x ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx]
        nlinarith [sq_nonneg (w x)]
      unfold contESS
      have hd : 0 < 1 + chiSqDiv ν μ := by linarith
      rw [show M ^ 2 / (n / (1 + chiSqDiv ν μ)) = M ^ 2 * (1 + chiSqDiv ν μ) / n by
        field_simp [hn.ne', hd.ne']]
      exact div_le_div_of_nonneg_right (by nlinarith [hM2_le, hchi_eq]) hn.le
  · intro B hB
    have hB_nn : 0 ≤ B := by
      by_contra hneg; push_neg at hneg
      have h0 : ∀ᵐ x ∂μ, w x = 0 := by
        filter_upwards [hB] with x hx
        have : ν.rnDeriv μ x = 0 := le_antisymm (by simpa [ENNReal.ofReal_of_nonpos hneg.le] using hx) (zero_le _)
        simp [w, iwDensity, this]
      have : ∫ x, w x ∂μ = 0 := by rw [integral_congr_ae h0, integral_zero]
      linarith [hw_one]
    have hB_ae : ∀ᵐ x ∂μ, w x ≤ B := by
      filter_upwards [hB] with x hx
      calc (ν.rnDeriv μ x).toReal ≤ (ENNReal.ofReal B).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
        _ = B := ENNReal.toReal_ofReal hB_nn
    have h1_le_B : 1 ≤ B := by
      have hle : ∫ x, w x ∂μ ≤ ∫ _x, B ∂μ := integral_mono_ae hw_int (integrable_const B) hB_ae
      simp [hw_one] at hle; exact hle
    have hw2_int : Integrable (fun x => w x ^ 2) μ :=
      Integrable.mono' (hw_int.const_mul B) (hw_meas.pow 2)
        (by filter_upwards [hB_ae] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [hw_nn x])
    have hchi_le : chiSqDiv ν μ ≤ B - 1 := by
      have hsq_le : ∫ x, w x ^ 2 ∂μ ≤ B * ∫ x, w x ∂μ := by
        rw [← integral_const_mul]
        apply integral_mono_ae hw2_int (hw_int.const_mul B)
        filter_upwards [hB_ae] with x hx
        nlinarith [hw_nn x]
      rw [hw_one, mul_one] at hsq_le
      rw [(hchi_eq_and_nn hw2_int).2.2]
      linarith
    refine ⟨h1_le_B, ?_, hw2_int, hchi_le, ?_⟩
    · intro ℓ hℓ_int hℓ_nn
      rw [← integral_rnDeriv_mul' hνμ, ← integral_const_mul]
      have hwℓ_int : Integrable (fun x => w x * ℓ x) μ :=
        Integrable.mono' (hℓ_int.const_mul B) (hw_meas.mul hℓ_int.aestronglyMeasurable)
          (by filter_upwards [hB_ae, hℓ_nn] with x hx hl
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x), abs_of_nonneg hl]
              exact mul_le_mul_of_nonneg_right hx hl)
      apply integral_mono_ae hwℓ_int (hℓ_int.const_mul B)
      filter_upwards [hB_ae, hℓ_nn] with x hx hl
      exact mul_le_mul_of_nonneg_right hx hl
    · intro n hn; unfold contESS
      have hchi_nn := (hchi_eq_and_nn hw2_int).2.1
      have hB_pos : 0 < B := by linarith
      constructor
      · exact div_le_div_of_nonneg_left hn.le (by linarith) (by linarith)
      · exact div_le_self hn.le (by linarith)
  · intro C M ℓ hC _ hℓ_meas hℓ_bd wC
    have hwC_nn : ∀ x, 0 ≤ wC x := fun x => le_min (hw_nn x) hC.le
    have hwC_le_C : ∀ x, wC x ≤ C := fun x => min_le_right _ _
    have hwC_le_w : ∀ x, wC x ≤ w x := fun x => min_le_left _ _
    have hwC_meas : AEStronglyMeasurable wC μ := hw_meas.inf aestronglyMeasurable_const
    have hwC_int : Integrable wC μ :=
      Integrable.mono' (integrable_const C) hwC_meas
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hwC_nn x)]; exact hwC_le_C x)
    have hwC2_int : Integrable (fun x => wC x ^ 2) μ :=
      Integrable.mono' (integrable_const (C ^ 2)) (hwC_meas.pow 2)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [hwC_nn x, hwC_le_C x])
    have hwC_var : ∫ x, wC x ^ 2 ∂μ ≤ C := by
      calc ∫ x, wC x ^ 2 ∂μ ≤ ∫ x, C * w x ∂μ :=
            integral_mono hwC2_int (hw_int.const_mul C) fun x => by
              nlinarith [hwC_nn x, hwC_le_C x, hwC_le_w x]
        _ = C * ∫ x, w x ∂μ := integral_const_mul _ _
        _ = C := by rw [hw_one, mul_one]
    have hwℓ_int : Integrable (fun x => w x * ℓ x) μ :=
      Integrable.mono' (hw_int.const_mul M) (hw_meas.mul hℓ_meas)
        (by filter_upwards [hℓ_bd] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn x)]
            have := mul_le_mul_of_nonneg_left hx (hw_nn x)
            linarith)
    have hwCℓ_int : Integrable (fun x => wC x * ℓ x) μ :=
      Integrable.mono' (hwC_int.const_mul M) (hwC_meas.mul hℓ_meas)
        (by filter_upwards [hℓ_bd] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwC_nn x)]
            have := mul_le_mul_of_nonneg_left hx (hwC_nn x)
            linarith)
    refine ⟨hwC_var, ?_⟩
    have hdiff : ∫ x, wC x * ℓ x ∂μ - ∫ x, ℓ x ∂ν = ∫ x, (wC x - w x) * ℓ x ∂μ := by
      rw [← integral_rnDeriv_mul' hνμ]
      change ∫ x, wC x * ℓ x ∂μ - ∫ x, w x * ℓ x ∂μ = ∫ x, (wC x - w x) * ℓ x ∂μ
      rw [← integral_sub hwCℓ_int hwℓ_int]
      congr 1; ext x; ring
    rw [hdiff]
    calc |∫ x, (wC x - w x) * ℓ x ∂μ|
        ≤ ∫ x, |(wC x - w x) * ℓ x| ∂μ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => (wC x - w x) * ℓ x)
      _ ≤ ∫ x, M * (w x - wC x) ∂μ := by
          have hint_sub : Integrable (fun x => (wC x - w x) * ℓ x) μ :=
            (hwCℓ_int.sub hwℓ_int).congr (Eventually.of_forall fun x => by change wC x * ℓ x - w x * ℓ x = _; ring)
          apply integral_mono_ae hint_sub.abs
            ((hw_int.sub hwC_int).const_mul M)
          filter_upwards [hℓ_bd] with x hx
          rw [abs_mul, show |wC x - w x| = w x - wC x by
            rw [abs_of_nonpos (by linarith [hwC_le_w x])]; ring, mul_comm M]
          exact mul_le_mul_of_nonneg_left hx (show 0 ≤ w x - wC x by linarith [hwC_le_w x])
      _ = M * ∫ x, (w x - wC x) ∂μ := integral_const_mul _ _

/-! ### Part 4: Concrete Witnesses (`D43`) -/

/-- **Theorem 4 (`D-7` Witnesses)**:
- Spurious logistic (`p = 3/4`): `b*(0) = log 3`, `bAsym = ½ log 3`, `a_flip = ½ log 5`,
  `b*(½ log 5) = ½ log 5`, `b*(1) > ½ log 3`, and Group-DRO `0` strictly beats `b*(1)`.
- `K = 3, N = 1` temperature scaling (`z = [2, 0, 0]`, `y = [3/4, 1/8, 1/8]`): overconfident at
  `T = 1` (`tempNLLGrad 1 > 0` since `e² > 6`), unique exact optimum `β* = ½ log 6 ∈ (0, 1)`,
  so softening `T* = 2 / log 6 > 1` strictly beats `T = 1`.
- `Bool` Radon–Nikodym probability measures (`μ = (½, ½)`, `ν = (¾, ¼)`): exact `D_{χ²} = 1/4`,
  `ESS(100) = 80`, and density ratio bound `B = 3/2` (`100 / (3/2) ≤ 80 ≤ 100`). -/
theorem shift_calibration_d43_witness :
    -- Spurious logistic witness (p = 3/4)
    bStar (3 / 4) 0 = Real.log 3 ∧
    bAsym (3 / 4) = (1 / 2) * Real.log 3 ∧
    aFlip (3 / 4) = (1 / 2) * Real.log 5 ∧
    bStar (3 / 4) ((1 / 2) * Real.log 5) = (1 / 2) * Real.log 5 ∧
    (1 / 2) * Real.log 3 < bStar (3 / 4) 1 ∧
    droLogLoss 1 0 < droLogLoss 1 (bStar (3 / 4) 1) ∧
    -- Temperature scaling witness (K = 3, N = 1, z = [2,0,0], y = [3/4,1/8,1/8])
    (let z : Fin 1 → Fin 3 → ℝ := ![![2, 0, 0]]
     let y : Fin 1 → Fin 3 → ℝ := ![![3 / 4, 1 / 8, 1 / 8]]
     let βStar : ℝ := (1 / 2) * Real.log 6
     0 < βStar ∧ βStar < 1 ∧ 0 < tempNLLGrad 1 z y ∧
     tempNLLGrad βStar z y = 0 ∧ tempNLL βStar z y < tempNLL 1 z y) ∧
    -- Radon-Nikodym / ESS witness (μ = (½,½), ν = (¾,¼) on Bool)
    (let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
     let ν : Measure Bool := μ.withDensity (fun b => if b then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2))
     chiSqDiv ν μ = 1 / 4 ∧ contESS 100 (chiSqDiv ν μ) = 80) := by
  have h1 := spurious_logistic_shortcut_phase_and_dro (p := 3 / 4) (by norm_num) (by norm_num)
  have hb0 : bStar (3 / 4) 0 = Real.log 3 := by
    rw [h1.2.2.1]; unfold bInit; norm_num
  have hba : bAsym (3 / 4) = (1 / 2) * Real.log 3 := by unfold bAsym; norm_num
  have haf : aFlip (3 / 4) = (1 / 2) * Real.log 5 := by unfold aFlip; norm_num
  have hflip : bStar (3 / 4) ((1 / 2) * Real.log 5) = (1 / 2) * Real.log 5 := by
    rw [← haf]; exact h1.2.2.2.2.2.2.2.2.2.1.2.1
  have hlt1 : (1 / 2) * Real.log 3 < bStar (3 / 4) 1 := by
    rw [← hba]; exact h1.2.2.2.1 1
  have hdro : droLogLoss 1 0 < droLogLoss 1 (bStar (3 / 4) 1) :=
    (h1.2.2.2.2.2.2.2.2.2.2 1 (bStar (3 / 4) 1)).2
      (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)])
  refine ⟨hb0, hba, haf, hflip, hlt1, hdro, ?_, ?_⟩
  · dsimp only
    let z : Fin 1 → Fin 3 → ℝ := ![![2, 0, 0]]
    let y : Fin 1 → Fin 3 → ℝ := ![![3 / 4, 1 / 8, 1 / 8]]
    let βStar : ℝ := (1 / 2) * Real.log 6
    have hy_sum : ∀ i : Fin 1, ∑ k : Fin 3, y i k = 1 := fun i => by
      fin_cases i; simp [y, Fin.sum_univ_three]; norm_num
    have he2_gt6 : 6 < Real.exp 2 := by
      have hsum : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) ≤ Real.exp 1 :=
        Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      have he : (2.7 : ℝ) < Real.exp 1 := by
        have hval : (∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 65 / 24 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        linarith
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hgrad1_pos : 0 < tempNLLGrad 1 z y := by
      unfold tempNLLGrad pMeanK tempSoftmax
      simp [z, y, Fin.sum_univ_three]
      rw [lt_div_iff₀ (by positivity : 0 < Real.exp 2 + 1 + 1)]
      linarith
    have hgrad_star : tempNLLGrad βStar z y = 0 := by
      unfold tempNLLGrad pMeanK tempSoftmax
      simp [z, y, Fin.sum_univ_three]
      have he2b : Real.exp (βStar * 2) = 6 := by
        dsimp only [βStar]
        rw [show (1 / 2) * Real.log 6 * 2 = Real.log 6 by ring, Real.exp_log (by norm_num)]
      rw [he2b]; norm_num
    have hβ_pos : 0 < βStar := by
      dsimp only [βStar]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 6)]
    have hβ_lt1 : βStar < 1 := by
      dsimp only [βStar]
      have hlog : Real.log 6 < 2 := by
        rw [← Real.log_exp 2]
        exact Real.log_lt_log (by norm_num) he2_gt6
      linarith
    have hnc : ∃ i : Fin 1, ∃ k₁ k₂ : Fin 3, z i k₁ ≠ z i k₂ :=
      ⟨0, 0, 1, by simp [z]⟩
    have htemp := temperature_scaling_multiclass_calibration (by norm_num) (by norm_num) z y hy_sum
    have hopt := (htemp.2.2.2.2.2.2.2.1 hnc).2.1 βStar hgrad_star 1 (ne_of_gt hβ_lt1)
    exact ⟨hβ_pos, hβ_lt1, hgrad1_pos, hgrad_star, hopt⟩
  · dsimp only
    let μ : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
    let f : Bool → ENNReal := fun b => if b then ENNReal.ofReal (1 / 2) else ENNReal.ofReal (3 / 2)
    let ν : Measure Bool := μ.withDensity f
    have hμ_prob : IsProbabilityMeasure μ := by
      constructor
      simp [μ, one_div]
      exact ENNReal.inv_two_add_inv_two
    have hf_meas : AEMeasurable f μ := (measurable_of_countable f).aemeasurable
    have hchi_eq : chiSqDiv ν μ = 1 / 4 := by
      unfold chiSqDiv iwDensity
      have hrn : ν.rnDeriv μ =ᵐ[μ] f := by
        have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous
          (μ := μ) (ν := μ) (f := f) Measure.AbsolutelyContinuous.rfl hf_meas
        have hself : μ.rnDeriv μ =ᵐ[μ] 1 :=
          (Measure.rnDeriv_eq_one_iff_eq Measure.AbsolutelyContinuous.rfl).mpr rfl
        filter_upwards [h1, hself] with x hx hs
        change (μ.withDensity f).rnDeriv μ x = f x
        rw [hx, hs]; simp
      have hcongr : (fun x : Bool => ((ν.rnDeriv μ x).toReal - 1) ^ 2) =ᵐ[μ]
          fun x : Bool => ((f x).toReal - 1) ^ 2 := by
        filter_upwards [hrn] with x hx; rw [hx]
      rw [integral_congr_ae hcongr]
      have hdir_int : ∀ b : Bool,
          Integrable (fun x : Bool => ((f x).toReal - 1) ^ 2) ((1 / 2 : ENNReal) • Measure.dirac b) := by
        intro b
        haveI : IsFiniteMeasure ((1 / 2 : ENNReal) • Measure.dirac b) := by
          constructor
          simp [Measure.smul_apply]
        exact Integrable.of_finite
      rw [integral_add_measure (hdir_int false) (hdir_int true)]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul, f, Bool.false_eq_true, ite_true, ite_false]
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num [ENNReal.toReal_div]
    refine ⟨hchi_eq, ?_⟩
    rw [hchi_eq]; unfold contESS; norm_num

end

end TheoryLab.NNSubRiemannian.D43
