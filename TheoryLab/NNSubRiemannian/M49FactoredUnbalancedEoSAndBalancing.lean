import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TheoryLab.NNSubRiemannian.M46FactoredInductionDynamicsAndAsymEoS
import TheoryLab.NNSubRiemannian.M47FactoredDupPeriod2EoS
import TheoryLab.NNSubRiemannian.M48FactoredDupChaosAndDecay

/-!
# M49 (`M-5` | `M46 × M47 × M48 × C01 × E12 × O-2`):
# Exact 2D Unbalanced Factored Induction-Head Dynamics: 45° `(u, v)` Decoupling,
# Universal Period-2 Balancing, Hyperbola EoS Lowering `η_c(c) < η_c(0)`,
# 2D Banach-Attracting Period-2 Cycle (`p = 3, r = 1, η = 11/2`),
# and Transverse Symmetry-Breaking Saddle (`p = 10, r = 1, η = 8`)

Closes the unconstrained unbalanced 2D discrete-GD and period-2 stability gaps left open by
`M46`, `M47`, and `M48` (`FRAMEWORK.md` **`M-5`**):

1. **Exact 45° `(u, v) = (α + w, α - w)` Diagonal Decoupling & Anti-Balanced Trap
   (`factoredDup_uv_decoupling`, `factoredDup_antibalanced_trap`)**:
   - `u' = (1 - η g) u`, `v' = (1 + η g) v`, `α w = (u² - v²) / 4`, `α² - w² = u v`.
   - For ALL `0 < r < p` and `0 < η < 2 / π`, the entire anti-balanced line `α₀ = -w₀`
     remains anti-balanced, converges globally to `(0, 0)`, and stays strictly suboptimal
     `dupLogitCE p r (α_t w_t) ≥ dupLogitCE p r 0 > binEntropy π` forever.

2. **Universal Forced Balancing of Periodic Orbits
   (`factoredDup_no_unbalanced_period2_all_eta`, `factoredDup_periodic_must_be_balanced`)**:
   - **Zero unbalanced period-2 orbits at ANY step size `η ≠ 0`**: elementary symmetric
     equations `(1 - η g₁)(1 - η g₂) = 1` and `(1 + η g₁)(1 + η g₂) = 1` force `g₁ = g₂ = 0`.
   - For ANY period `k ≥ 1`, any non-stationary `k`-periodic orbit with `∀ t < k, (η g_t)² < 2`
     must satisfy `α_t² = w_t²` (`α_t = ±w_t`) for all `t`.

3. **Exact Unbalanced Hyperbola EoS Threshold & `E12` Arcsinh Penalty
   (`factoredDup_hyperbola_eos_threshold`)**:
   - At ANY Bayes-optimal equilibrium `(α*, w*)` with `α* w* = δ* = log(p / r) > 0` and
     `c = α*² - w*²`: exact tangent eigenvector `(α*, -w*)` (`λ_∥ = 1`) and normal eigenvector
     `(w*, α*)` (`λ_⊥ = 1 - η √(c² + 4 δ*²) π (1 - π)`).
   - Sharp `iff`: `|λ_⊥| < 1 ↔ η < η_c(c) = 2 / (√(c² + 4 δ*²) π (1 - π))`; nonzero `C01`
     imbalance strictly lowers the EoS threshold (`c ≠ 0 ⇒ η_c(c) < η_c(0)`), and
     `η_c(c) → 0` as `|c| → ∞`.

4. **Exact Transverse Multiplier Along Balanced Period-2 Orbits
   (`factoredDup_period2_transverse_multiplier`)**:
   - Exact Fréchet derivative of `T_uv^[2]` at `(2 x₁, 0)` is diagonal
     `diag(f'(x₁) f'(x₂), (1 + η g₁)(1 + η g₂))` with exact identity
     **`λ_v = (1 + η g₁)(1 + η g₂) = (1 - (η g₁)²)(1 - (η g₂)²) = 1 + 2 η² g₁ g₂`**.
   - Hence `|η² g₁ g₂| < 1` (with `g₁ g₂ < 0`) gives transverse imbalance attraction (`|λ_v| < 1`),
     while `η² g₁ g₂ < -1` forces transverse symmetry-breaking (`λ_v < -1`).

5. **2D Attracting Period-2 EoS Cycle vs. Transverse Symmetry-Breaking Saddle**:
   - `m49_factored_2d_period2_attractor` (`p = 3, r = 1, η = 11/2`, inside `M47`'s window):
     Banach contraction (`ρ = 7/10`) on the `ℓ_∞` `(u, v)` box `closedBall (155873/100000, 0) (1/100)`
     yields a unique **balanced** period-2 point `(α*, α*)` attracting ALL nearby **unbalanced**
     initializations `(α₀, w₀)` exponentially (`|α_t - w_t| → 0`).
   - `m49_factored_transverse_symmetry_breaking_witness` (`p = 10, r = 1, η = 8`):
     exhibits a balanced period-2 EoS cycle with **`|λ_u| < 1/2`** (1D super-attracting) yet
     **`λ_v < -3/2 < -1`** (2D imbalance-creating saddle!), plus concrete hyperbola EoS lowering
     (`p = 3, r = 1, η = 4`) and anti-balanced trap (`p = 3, r = 1, η = 1, (1, -1)`).
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M46FactoredInd
open TheoryLab.NNSubRiemannian.M47FactoredPeriod2
open TheoryLab.NNSubRiemannian.M48FactoredChaos

namespace TheoryLab.NNSubRiemannian.M49FactoredUnbalanced

/-! ### 0. Local Helpers (`selSigmoid`, `exp(-d)` enclosure via `Real.exp_bound`) -/

private lemma selSigmoid_strictMono' : StrictMono selSigmoid := fun a b hab => by
  unfold selSigmoid
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  exact inv_strictAnti₀ hb (by linarith [Real.exp_lt_exp.mpr (show -b < -a by linarith)])

private lemma selSigmoid_at_log {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    selSigmoid (Real.log (p / r)) = p / (p + r) := by
  have hpr : 0 < p + r := by linarith
  unfold selSigmoid
  rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
  field_simp [hp.ne', hr.ne', hpr.ne']

private lemma selSigmoid_zero_eq : selSigmoid 0 = 1 / 2 := by
  unfold selSigmoid; norm_num

private lemma dupLogitCE_gt_entropy_of_ne {p r δ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hne : δ ≠ Real.log (p / r)) :
    binEntropy (p / (p + r)) < dupLogitCE p r δ := by
  have hkl := dupLogitCE_eq_entropy_add_kl hp hr δ
  exact lt_of_le_of_ne hkl.1 (fun heq => hne (hkl.2.mp heq.symm))

private lemma dupLogitCE_ge_zero_of_nonpos_asym {p r δ : ℝ} (hr : 0 < r) (hrp : r < p)
    (hδ : δ ≤ 0) :
    dupLogitCE p r 0 ≤ dupLogitCE p r δ := by
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have h1 : dupLogitCE p r 0 = Real.log 2 := by
    rw [dupLogitCE_eq_lse hp hr 0]; norm_num
  have h2 : dupLogitCE p r δ = Real.log (1 + Real.exp δ) - (p / (p + r)) * δ :=
    dupLogitCE_eq_lse hp hr δ
  have hconv : Real.log 2 + (1 / 2 : ℝ) * δ ≤ Real.log (1 + Real.exp δ) := by
    have hpos : 0 < Real.exp (δ / 2) + Real.exp (-δ / 2) := by positivity
    have ham : 2 ≤ Real.exp (δ / 2) + Real.exp (-δ / 2) := by
      have hm : Real.exp (δ / 2) * Real.exp (-δ / 2) = 1 := by
        rw [← Real.exp_add, show δ / 2 + -δ / 2 = 0 by ring, Real.exp_zero]
      nlinarith [sq_nonneg (Real.exp (δ / 2) - Real.exp (-δ / 2))]
    have hfac : 1 + Real.exp δ = Real.exp (δ / 2) * (Real.exp (δ / 2) + Real.exp (-δ / 2)) := by
      rw [mul_add, ← Real.exp_add, ← Real.exp_add,
        show δ / 2 + δ / 2 = δ by ring, show δ / 2 + -δ / 2 = 0 by ring, Real.exp_zero, add_comm]
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) ham]
  have hπ_gt : (1 / 2 : ℝ) < p / (p + r) := by
    rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  nlinarith

/-- Two-sided `n = 6` Taylor enclosure of `exp (-d)` around integer `k : ℕ`
(valid for all `|k - d| ≤ 1`). -/
private lemma exp_neg_enclosure {d lo hi : ℝ} (k : ℕ) (hlo : lo ≤ d) (hhi : d ≤ hi)
    (hxl : -1 ≤ (k : ℝ) - hi) (hxh : (k : ℝ) - lo ≤ 1) :
    let xl := (k : ℝ) - hi
    let xh := (k : ℝ) - lo
    let p := fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
    let e := fun x : ℝ => |x| ^ 6 * (7 / 4320)
    (p xl - e xl) / (2.7182818286 : ℝ) ^ k ≤ Real.exp (-d) ∧
    Real.exp (-d) ≤ (p xh + e xh) / (2.7182818283 : ℝ) ^ k := by
  intro xl xh p e
  have hsplit : ∀ u : ℝ, Real.exp (-u) = Real.exp ((k : ℝ) - u) / Real.exp 1 ^ k := fun u => by
    rw [← Real.exp_nat_mul, mul_one, ← Real.exp_sub]; congr 1; ring
  have hbd : ∀ x : ℝ, |x| ≤ 1 → p x - e x ≤ Real.exp x ∧ Real.exp x ≤ p x + e x := fun x hx => by
    have h := Real.exp_bound hx (n := 6) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
    norm_num at h
    have hsum : (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) = p x := rfl
    have hrew : |Real.exp x - p x| ≤ e x := by
      dsimp only [p, e]; linarith [h]
    exact ⟨by linarith [(abs_le.mp hrew).1], by linarith [(abs_le.mp hrew).2]⟩
  have he_lo : (2.7182818283 : ℝ) ^ k ≤ Real.exp 1 ^ k :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have he_hi : Real.exp 1 ^ k ≤ (2.7182818286 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k
  have hxl_abs : |xl| ≤ 1 := abs_le.mpr ⟨hxl, by linarith⟩
  have hxh_abs : |xh| ≤ 1 := abs_le.mpr ⟨by linarith, hxh⟩
  have hlo_e : p xl - e xl ≤ Real.exp ((k : ℝ) - d) :=
    le_trans (hbd xl hxl_abs).1 (Real.exp_le_exp.mpr (by dsimp only [xl]; linarith))
  have hhi_e : Real.exp ((k : ℝ) - d) ≤ p xh + e xh :=
    le_trans (Real.exp_le_exp.mpr (by dsimp only [xh]; linarith)) (hbd xh hxh_abs).2
  rw [hsplit d]
  constructor
  · rcases le_or_gt 0 (p xl - e xl) with hnn | hneg
    · calc (p xl - e xl) / (2.7182818286 : ℝ) ^ k
          ≤ (p xl - e xl) / Real.exp 1 ^ k := div_le_div_of_nonneg_left hnn (by positivity) he_hi
        _ ≤ Real.exp ((k : ℝ) - d) / Real.exp 1 ^ k :=
            div_le_div_of_nonneg_right hlo_e (by positivity)
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)) (by positivity)
  · calc Real.exp ((k : ℝ) - d) / Real.exp 1 ^ k
        ≤ (p xh + e xh) / Real.exp 1 ^ k := div_le_div_of_nonneg_right hhi_e (by positivity)
      _ ≤ (p xh + e xh) / (2.7182818283 : ℝ) ^ k :=
          div_le_div_of_nonneg_left (le_trans (Real.exp_pos _).le hhi_e) (by positivity) he_lo

private lemma selSigmoid_enclosure_of_exp {d el eh sLo sHi : ℝ}
    (he0 : el ≤ Real.exp (-d)) (he1 : Real.exp (-d) ≤ eh) (hel : 0 ≤ el)
    (hs0 : sLo ≤ (1 + eh)⁻¹) (hs1 : (1 + el)⁻¹ ≤ sHi) :
    sLo ≤ selSigmoid d ∧ selSigmoid d ≤ sHi := by
  unfold selSigmoid
  exact ⟨le_trans hs0 (inv_anti₀ (by linarith [Real.exp_pos (-d)]) (by linarith)),
    le_trans (inv_anti₀ (by linarith) (by linarith)) hs1⟩

private lemma selSigmoid_deriv_Icc_of_ge_half {s sLo sHi : ℝ}
    (h0 : 1 / 2 ≤ sLo) (hl : sLo ≤ s) (hr : s ≤ sHi) :
    sHi * (1 - sHi) ≤ s * (1 - s) ∧ s * (1 - s) ≤ sLo * (1 - sLo) := by
  constructor <;> nlinarith

/-! ### 1. Exact 45° `(u, v)` Diagonal Decoupling & Anti-Balanced Trap -/

/-- Exact 45° rotated coordinates `u = α + w`, `v = α - w` diagonalizing `factoredDupGDStep`. -/
noncomputable def factoredUVStep (p r η : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  let g := selSigmoid ((uv.1 ^ 2 - uv.2 ^ 2) / 4) - p / (p + r)
  ((1 - η * g) * uv.1, (1 + η * g) * uv.2)

/-- Change-of-coordinates map `(α, w) ↦ (α + w, α - w)`. -/
def toUV (st : ℝ × ℝ) : ℝ × ℝ := (st.1 + st.2, st.1 - st.2)

/-- Inverse change-of-coordinates map `(u, v) ↦ ((u + v)/2, (u - v)/2)`. -/
noncomputable def fromUV (uv : ℝ × ℝ) : ℝ × ℝ := ((uv.1 + uv.2) / 2, (uv.1 - uv.2) / 2)

lemma fromUV_toUV (st : ℝ × ℝ) : fromUV (toUV st) = st := by
  ext <;> dsimp only [fromUV, toUV] <;> ring

lemma toUV_fromUV (uv : ℝ × ℝ) : toUV (fromUV uv) = uv := by
  ext <;> dsimp only [fromUV, toUV] <;> ring

/-- **Exact 45° `(u, v)` Diagonal Decoupling Identity (`IDENTITY`)**:
In `(u, v) = (α + w, α - w)` coordinates, `factoredDupGDStep` acts as two diagonally scaled
factors `(1 - η g) u` and `(1 + η g) v`, while `α w = (u² - v²)/4` and `α² - w² = u v`. -/
theorem factoredDup_uv_decoupling (p r η : ℝ) (st : ℝ × ℝ) :
    let uv := toUV st
    toUV (factoredDupGDStep p r η st) = factoredUVStep p r η uv ∧
    st.1 * st.2 = (uv.1 ^ 2 - uv.2 ^ 2) / 4 ∧
    st.1 ^ 2 - st.2 ^ 2 = uv.1 * uv.2 ∧
    st.1 ^ 2 + st.2 ^ 2 = (uv.1 ^ 2 + uv.2 ^ 2) / 2 := by
  intro uv
  refine ⟨?_, by dsimp only [uv, toUV]; ring, by dsimp only [uv, toUV]; ring,
    by dsimp only [uv, toUV]; ring⟩
  ext <;> dsimp only [uv, toUV, factoredDupGDStep, factoredUVStep] <;>
    rw [show ((st.1 + st.2) ^ 2 - (st.1 - st.2) ^ 2) / 4 = st.1 * st.2 by ring] <;> ring

lemma toUV_iterate (p r η : ℝ) (t : ℕ) (st : ℝ × ℝ) :
    toUV ((factoredDupGDStep p r η)^[t] st) = (factoredUVStep p r η)^[t] (toUV st) := by
  induction t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        (factoredDup_uv_decoupling p r η _).1, ih]

/-- **Global Anti-Balanced Wrong-Sign Trap (`α₀ = -w₀`, `0 < η < 2 / π`)**:
For ALL `0 < r < p` (`π = p / (p + r)`) and ALL `0 < η < 2 / π`, every initialization on the
anti-balanced line `α₀ = -w₀` stays on `α_t = -w_t`, converges globally to `(0, 0)`, and suffers
loss `≥ dupLogitCE p r 0 > binEntropy π` forever. -/
theorem factoredDup_antibalanced_trap {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η < 2 / (p / (p + r))) (α₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
    (∀ t : ℕ, (st t).1 = -(st t).2) ∧
    Tendsto st atTop (𝓝 (0, 0)) ∧
    (∀ t : ℕ, dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
    binEntropy π < dupLogitCE p r 0 := by
  intro π st
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : 1 / 2 < π := by rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  have hηπ_lt : η * π < 2 := (lt_div_iff₀ hπ0).mp hη_hi
  let ρ : ℝ := max (|1 - η * π|) (1 - η * (π - 1 / 2))
  have hρ_lt : ρ < 1 := max_lt
    (abs_lt.mpr ⟨by linarith, by nlinarith⟩)
    (by nlinarith)
  have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hanti : ∀ t : ℕ, (st t).1 = -(st t).2 := fun t => by
    induction t with
    | zero => dsimp only [st]; simp
    | succ k ih =>
        dsimp only [st] at ih ⊢
        rw [Function.iterate_succ_apply']
        dsimp only [factoredDupGDStep]
        rw [ih]; ring
  have hshrink : ∀ t : ℕ, |(st t).1| ≤ ρ ^ t * |α₀| := fun t => by
    induction t with
    | zero => simp [st]
    | succ k ih =>
        have hstep : (st (k + 1)).1 =
            (1 + η * (selSigmoid ((st k).1 * (st k).2) - π)) * (st k).1 := by
          dsimp only [st]; rw [Function.iterate_succ_apply']
          dsimp only [factoredDupGDStep]
          have : (st k).2 = -(st k).1 := by linarith [hanti k]
          rw [this]; ring
        have hprod_np : (st k).1 * (st k).2 ≤ 0 := by
          rw [show (st k).2 = -(st k).1 by linarith [hanti k]]; nlinarith [sq_nonneg (st k).1]
        have hsig_lo : 0 < selSigmoid ((st k).1 * (st k).2) := (selSigmoid_bounds _).1
        have hsig_hi : selSigmoid ((st k).1 * (st k).2) ≤ 1 / 2 := by
          rw [← selSigmoid_zero_eq]; exact selSigmoid_strictMono'.monotone hprod_np
        have hfac_lo : 1 - η * π ≤ 1 + η * (selSigmoid ((st k).1 * (st k).2) - π) := by nlinarith
        have hfac_hi : 1 + η * (selSigmoid ((st k).1 * (st k).2) - π) ≤ 1 - η * (π - 1 / 2) := by
          nlinarith
        have hfac_abs : |1 + η * (selSigmoid ((st k).1 * (st k).2) - π)| ≤ ρ :=
          abs_le.mpr ⟨by linarith [neg_abs_le (1 - η * π), le_max_left (|1 - η * π|) (1 - η * (π - 1 / 2))],
            le_trans hfac_hi (le_max_right _ _)⟩
        calc |(st (k + 1)).1|
            = |1 + η * (selSigmoid ((st k).1 * (st k).2) - π)| * |(st k).1| := by rw [hstep, abs_mul]
          _ ≤ ρ * (ρ ^ k * |α₀|) := mul_le_mul hfac_abs ih (abs_nonneg _) hρ_nn
          _ = ρ ^ (k + 1) * |α₀| := by rw [pow_succ']; ring
  have hlim1 : Tendsto (fun t => (st t).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hshrink t)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const |α₀|)
  have hlim2 : Tendsto (fun t => (st t).2) atTop (𝓝 0) := by
    have : (fun t => (st t).2) = fun t => -(st t).1 := funext fun t => by linarith [hanti t]
    rw [this]; simpa using hlim1.neg
  have hloss : ∀ t : ℕ, dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2) := fun t =>
    dupLogitCE_ge_zero_of_nonpos_asym hr hrp (by
      rw [show (st t).2 = -(st t).1 by linarith [hanti t]]; nlinarith [sq_nonneg (st t).1])
  have hstrict : binEntropy π < dupLogitCE p r 0 :=
    dupLogitCE_gt_entropy_of_ne hp hr (Real.log_pos ((one_lt_div hr).mpr hrp)).ne
  exact ⟨hanti, hlim1.prodMk_nhds hlim2, hloss, hstrict⟩

/-! ### 2. Universal Forced Balancing of Periodic Orbits -/

/-- **All-`η` Impossibility of Unbalanced Period-2 Orbits**:
For ALL `p, r ∈ ℝ`, ALL `η ≠ 0`, and ALL `(α₀, w₀) ∈ ℝ²`, `factoredDupGDStep p r η` admits
NO non-stationary period-2 orbit with `α₀² ≠ w₀²` (elementary symmetric polynomials force
`g₁ = g₂ = 0`). -/
theorem factoredDup_no_unbalanced_period2_all_eta {p r η : ℝ} (hη : η ≠ 0) (st₀ : ℝ × ℝ)
    (hper : (factoredDupGDStep p r η)^[2] st₀ = st₀) (hunbal : st₀.1 ^ 2 ≠ st₀.2 ^ 2) :
    factoredDupGDStep p r η st₀ = st₀ := by
  let uv₀ := toUV st₀
  let uv₁ := factoredUVStep p r η uv₀
  have hprod_ne : uv₀.1 * uv₀.2 ≠ 0 := by
    rw [← (factoredDup_uv_decoupling p r η st₀).2.2.1]; exact sub_ne_zero.mpr hunbal
  have hu0 : uv₀.1 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hv0 : uv₀.2 ≠ 0 := right_ne_zero_of_mul hprod_ne
  have hper_uv : factoredUVStep p r η uv₁ = uv₀ := by
    have h := toUV_iterate p r η 2 st₀
    rw [hper] at h
    exact h.symm
  let g₀ := selSigmoid ((uv₀.1 ^ 2 - uv₀.2 ^ 2) / 4) - p / (p + r)
  let g₁ := selSigmoid ((uv₁.1 ^ 2 - uv₁.2 ^ 2) / 4) - p / (p + r)
  have heq_u : (1 - η * g₁) * (1 - η * g₀) = 1 := by
    have h := congr_arg Prod.fst hper_uv
    change (1 - η * g₁) * ((1 - η * g₀) * uv₀.1) = uv₀.1 at h
    exact mul_right_cancel₀ hu0 (by linarith)
  have heq_v : (1 + η * g₁) * (1 + η * g₀) = 1 := by
    have h := congr_arg Prod.snd hper_uv
    change (1 + η * g₁) * ((1 + η * g₀) * uv₀.2) = uv₀.2 at h
    exact mul_right_cancel₀ hv0 (by linarith)
  have hsum : g₀ + g₁ = 0 := by
    have : 2 * η * (g₀ + g₁) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hη)
  have hprod_g : g₀ * g₁ = 0 := by
    have : 2 * η ^ 2 * (g₀ * g₁) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hη))
  have hg₀ : g₀ = 0 := by
    rw [show g₁ = -g₀ by linarith] at hprod_g; nlinarith
  have hg_st : selSigmoid (st₀.1 * st₀.2) - p / (p + r) = 0 := by
    rw [(factoredDup_uv_decoupling p r η st₀).2.1]; exact hg₀
  ext <;> dsimp only [factoredDupGDStep] <;> rw [hg_st] <;> ring

/-- **Forced Balancing of All Moderate-Step `k`-Periodic Orbits**:
For ANY `k ≥ 1`, any `k`-periodic orbit of `factoredDupGDStep p r η` with `∀ t < k, (η g_t)² < 2`
that visits at least one non-stationary point (`∃ t < k, g_t ≠ 0`) must satisfy `α_t² = w_t²`
(`α_t = ±w_t`) for ALL `t : ℕ`. -/
theorem factoredDup_periodic_must_be_balanced {p r η : ℝ} {k : ℕ} (hk : 0 < k) (st₀ : ℝ × ℝ)
    (hper : (factoredDupGDStep p r η)^[k] st₀ = st₀)
    (hbd : ∀ t < k,
      let st := (factoredDupGDStep p r η)^[t] st₀
      (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2 < 2)
    (hnonstat : ∃ t < k,
      let st := (factoredDupGDStep p r η)^[t] st₀
      η * (selSigmoid (st.1 * st.2) - p / (p + r)) ≠ 0) :
    ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      st.1 ^ 2 = st.2 ^ 2 := by
  let imb : ℕ → ℝ := fun t =>
    ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 - ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
  let fac : ℕ → ℝ := fun t =>
    let st := (factoredDupGDStep p r η)^[t] st₀
    1 - (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2
  have hstep : ∀ t : ℕ, imb (t + 1) = fac t * imb t := fun t => by
    dsimp only [imb, fac]; rw [Function.iterate_succ_apply']
    exact (factoredDup_discrete_imbalance_step p r η _ _).1
  have hiter : ∀ m : ℕ, imb m = (∏ t ∈ Finset.range m, fac t) * imb 0 := fun m => by
    induction m with
    | zero => simp
    | succ j ih => rw [hstep j, ih, Finset.prod_range_succ]; ring
  have hfac_lt : ∀ t ∈ Finset.range k, |fac t| ≤ 1 := fun t ht => by
    have hlt := hbd t (Finset.mem_range.mp ht)
    exact abs_le.mpr ⟨by dsimp only [fac]; linarith,
      by dsimp only [fac]; nlinarith [sq_nonneg (η * (selSigmoid (((factoredDupGDStep p r η)^[t] st₀).1 *
        ((factoredDupGDStep p r η)^[t] st₀).2) - p / (p + r)))]⟩
  obtain ⟨t₀, ht₀, hne₀⟩ := hnonstat
  have hfac_strict : |fac t₀| < 1 := by
    have hlt := hbd t₀ ht₀
    have hsq_pos : 0 < (η * (selSigmoid (((factoredDupGDStep p r η)^[t₀] st₀).1 *
        ((factoredDupGDStep p r η)^[t₀] st₀).2) - p / (p + r))) ^ 2 := sq_pos_of_ne_zero hne₀
    exact abs_lt.mpr ⟨by dsimp only [fac]; linarith, by dsimp only [fac]; linarith⟩
  have hprod_lt : |∏ t ∈ Finset.range k, fac t| < 1 := by
    rw [Finset.abs_prod]
    have ht₀_mem : t₀ ∈ Finset.range k := Finset.mem_range.mpr ht₀
    have hrest : ∏ t ∈ (Finset.range k).erase t₀, |fac t| ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _)
        (fun t ht => hfac_lt t (Finset.mem_of_mem_erase ht))
    rw [← Finset.mul_prod_erase (Finset.range k) (fun t => |fac t|) ht₀_mem]
    have hnn : 0 ≤ ∏ t ∈ (Finset.range k).erase t₀, |fac t| :=
      Finset.prod_nonneg fun _ _ => abs_nonneg _
    nlinarith [abs_nonneg (fac t₀)]
  have himb0 : imb 0 = 0 := by
    have hper_imb : imb k = imb 0 := by dsimp only [imb]; rw [hper, Function.iterate_zero_apply]
    have heq := hiter k; rw [hper_imb] at heq
    by_contra hne
    have hpos : 0 < |imb 0| := abs_pos.mpr hne
    have : |imb 0| = |∏ t ∈ Finset.range k, fac t| * |imb 0| := by
      conv_lhs => rw [heq]; exact abs_mul _ _
    nlinarith
  intro t
  have : imb t = 0 := by rw [hiter t, himb0, mul_zero]
  dsimp only [imb] at this; linarith

/-! ### 3. Exact Unbalanced Hyperbola EoS Threshold & `E12` Arcsinh Penalty -/

/-- Exact Fréchet derivative of `factoredDupGDStep p r η` at any `(α, w) ∈ ℝ²`. -/
lemma hasFDerivAt_factoredDupGDStep (p r η : ℝ) (st : ℝ × ℝ) :
    let g := selSigmoid (st.1 * st.2) - p / (p + r)
    let sd := selSigmoid (st.1 * st.2) * (1 - selSigmoid (st.1 * st.2))
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((1 - η * sd * st.2 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-η * g - η * sd * st.1 * st.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-η * g - η * sd * st.1 * st.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (1 - η * sd * st.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (factoredDupGDStep p r η) L st := by
  intro g sd L
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) st :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) st :=
    hasFDerivAt_snd
  have hg := ((hasDerivAt_selSigmoid (st.1 * st.2)).comp_hasFDerivAt st (hfst.mul hsnd)).sub_const
    (p / (p + r))
  have hf1 := hfst.sub ((hsnd.mul hg).const_mul η)
  have hf2 := hsnd.sub ((hfst.mul hg).const_mul η)
  refine ((hf1.prodMk hf2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by
      ext <;> dsimp only [factoredDupGDStep, Pi.sub_apply, Pi.mul_apply, Function.comp_apply] <;> ring)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨u, v⟩ => ?_)
  simp only [L, g, sd, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  ext <;> ring

/-- **Exact Unbalanced Hyperbola EoS Threshold (`E12` Arcsinh Geometry)**:
At ANY Bayes-optimal equilibrium `(α*, w*)` with `α* w* = δ* = log(p / r) > 0` and `C01` imbalance
`c = α*² - w*²`, the Jacobian of `factoredDupGDStep p r η` has:
- tangent eigenvector `(α*, -w*)` with eigenvalue `1` (neutral fiber direction),
- normal eigenvector `(w*, α*)` with eigenvalue `λ_⊥ = 1 - η √(c² + 4 δ*²) π (1 - π)`.
Its sharp stability threshold is **`η_c(c) = 2 / (√(c² + 4 δ*²) π (1 - π))`**, which is strictly
lowered by any nonzero imbalance (`c ≠ 0 ⇒ η_c(c) < η_c(0)`) and vanishes as `|c| → ∞`. -/
theorem factoredDup_hyperbola_eos_threshold {p r η α w : ℝ} (hr : 0 < r) (hrp : r < p)
    (heq : α * w = Real.log (p / r)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α ^ 2 - w ^ 2
    let normFactor := Real.sqrt (c ^ 2 + 4 * δs ^ 2)
    let ηc := fun imb : ℝ => 2 / (Real.sqrt (imb ^ 2 + 4 * δs ^ 2) * (π * (1 - π)))
    let lamPerp := 1 - η * normFactor * (π * (1 - π))
    factoredDupGDStep p r η (α, w) = (α, w) ∧
    (∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      HasFDerivAt (factoredDupGDStep p r η) L (α, w) ∧
      L (α, -w) = (α, -w) ∧
      L (w, α) = lamPerp • (w, α)) ∧
    (|lamPerp| < 1 ↔ 0 < η ∧ η < ηc c) ∧
    (c ≠ 0 → ηc c < ηc 0) ∧
    Tendsto ηc atTop (𝓝 0) := by
  intro π δs c normFactor ηc lamPerp
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hnf_eq : normFactor = α ^ 2 + w ^ 2 := by
    dsimp only [normFactor, c, δs]
    rw [show (α ^ 2 - w ^ 2) ^ 2 + 4 * Real.log (p / r) ^ 2 = (α ^ 2 + w ^ 2) ^ 2 by
      rw [← heq]; ring]
    exact Real.sqrt_sq (by positivity)
  have hnf_pos : 0 < normFactor := by
    rw [hnf_eq]; nlinarith [sq_pos_of_ne_zero (left_ne_zero_of_mul (by linarith : α * w ≠ 0))]
  have hsig : selSigmoid (α * w) = π := by rw [heq]; exact selSigmoid_at_log hp hr
  have hfix : factoredDupGDStep p r η (α, w) = (α, w) := by
    dsimp only [factoredDupGDStep]; rw [hsig]; ext <;> simp [π]
  have hfd := hasFDerivAt_factoredDupGDStep p r η (α, w)
  have htan : (let sd := π * (1 - π)
      (((1 - η * sd * w ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-η * sd * α * w) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((-η * sd * α * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - η * sd * α ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (α, -w) = (α, -w)) := by
    ext <;> simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] <;> ring
  have hnorm_eig : (let sd := π * (1 - π)
      (((1 - η * sd * w ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-η * sd * α * w) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((-η * sd * α * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - η * sd * α ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (w, α) = lamPerp • (w, α)) := by
    dsimp only [lamPerp]; rw [hnf_eq]
    ext <;> simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  have hL_match :
      ((1 - η * (selSigmoid (α * w) * (1 - selSigmoid (α * w))) * w ^ 2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-η * (selSigmoid (α * w) - p / (p + r)) -
        η * (selSigmoid (α * w) * (1 - selSigmoid (α * w))) * α * w) •
        ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-η * (selSigmoid (α * w) - p / (p + r)) -
        η * (selSigmoid (α * w) * (1 - selSigmoid (α * w))) * α * w) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (1 - η * (selSigmoid (α * w) * (1 - selSigmoid (α * w))) * α ^ 2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (((1 - η * (π * (1 - π)) * w ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-η * (π * (1 - π)) * α * w) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((-η * (π * (1 - π)) * α * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - η * (π * (1 - π)) * α ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ => by
      simp only [hsig, π, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      ext <;> ring
  have hiff : |lamPerp| < 1 ↔ 0 < η ∧ η < ηc c := by
    dsimp only [lamPerp, ηc]
    have hden : 0 < normFactor * (π * (1 - π)) := mul_pos hnf_pos hπp
    rw [abs_lt, lt_div_iff₀ hden]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by nlinarith⟩
  have hlower : c ≠ 0 → ηc c < ηc 0 := fun hc => by
    dsimp only [ηc]
    have hlt : Real.sqrt (0 ^ 2 + 4 * δs ^ 2) < Real.sqrt (c ^ 2 + 4 * δs ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_ne_zero hc])
    exact div_lt_div_of_pos_left (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by positivity)) hπp)
      (mul_lt_mul_of_pos_right hlt hπp)
  have htend : Tendsto ηc atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun imb => 2 / (imb * (π * (1 - π)))) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with imb himb
      have hpos : 0 < ηc imb := div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by positivity)) hπp)
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      dsimp only [ηc]
      have hle : imb ≤ Real.sqrt (imb ^ 2 + 4 * δs ^ 2) :=
        calc imb = Real.sqrt (imb ^ 2) := (Real.sqrt_sq himb.le).symm
          _ ≤ Real.sqrt (imb ^ 2 + 4 * δs ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg δs)))
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos himb hπp)
        (mul_le_mul_of_nonneg_right hle hπp.le)
    · have : (fun imb : ℝ => 2 / (imb * (π * (1 - π)))) =
          fun imb => (2 / (π * (1 - π))) * imb⁻¹ := funext fun imb => by
        rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]; ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (2 / (π * (1 - π)))
  exact ⟨hfix, ⟨_, hfd.congr_fderiv hL_match, htan, hnorm_eig⟩, hiff, hlower, htend⟩

/-! ### 4. Exact Transverse Multiplier Along Balanced Period-2 Orbits -/

/-- Exact Fréchet derivative of `factoredUVStep p r η` at any `(u, v) ∈ ℝ²`. -/
lemma hasFDerivAt_factoredUVStep (p r η : ℝ) (uv : ℝ × ℝ) :
    let d := (uv.1 ^ 2 - uv.2 ^ 2) / 4
    let g := selSigmoid d - p / (p + r)
    let sd := selSigmoid d * (1 - selSigmoid d)
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((1 - η * g - η * sd * uv.1 ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (η * sd * uv.1 * uv.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((η * sd * uv.1 * uv.2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (1 + η * g - η * sd * uv.2 ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (factoredUVStep p r η) L uv := by
  intro d g sd L
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) uv :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) uv :=
    hasFDerivAt_snd
  have hd_fd : HasFDerivAt (fun z : ℝ × ℝ => (z.1 ^ 2 - z.2 ^ 2) / 4)
      (((uv.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) - ((uv.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) uv := by
    have h1 := ((hfst.pow 2).sub (hsnd.pow 2)).mul_const (1 / 4 : ℝ)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      dsimp only [Pi.sub_apply, Pi.pow_apply]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hg_fd : HasFDerivAt (fun z : ℝ × ℝ => selSigmoid ((z.1 ^ 2 - z.2 ^ 2) / 4) - p / (p + r))
      (sd • (((uv.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) - ((uv.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) uv :=
    ((hasDerivAt_selSigmoid d).comp_hasFDerivAt uv hd_fd).sub_const (p / (p + r))
  have hf1 : HasFDerivAt (fun z : ℝ × ℝ => (1 - η * (selSigmoid ((z.1 ^ 2 - z.2 ^ 2) / 4) - p / (p + r))) * z.1)
      (((1 - η * g) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
       uv.1 • (-(η • (sd • (((uv.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
         ((uv.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)))))) uv :=
    (((hasFDerivAt_const (1 : ℝ) uv).sub (hg_fd.const_mul η)).mul hfst).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
        simp only [g, sd, d, Pi.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring_nf
        try rw [show selSigmoid (uv.1 ^ 2 * (1 / 4 : ℝ) + uv.2 ^ 2 * (-1 / 4 : ℝ)) =
          selSigmoid ((uv.1 ^ 2 - uv.2 ^ 2) / 4) from congr_arg selSigmoid (by ring)])
  have hf2 : HasFDerivAt (fun z : ℝ × ℝ => (1 + η * (selSigmoid ((z.1 ^ 2 - z.2 ^ 2) / 4) - p / (p + r))) * z.2)
      (((1 + η * g) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
       uv.2 • (η • (sd • (((uv.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
         ((uv.2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))))) uv :=
    (((hasFDerivAt_const (1 : ℝ) uv).add (hg_fd.const_mul η)).mul hsnd).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨a, b⟩ => by
        simp only [g, sd, d, Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
          ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring_nf
        try rw [show selSigmoid (uv.1 ^ 2 * (1 / 4 : ℝ) + uv.2 ^ 2 * (-1 / 4 : ℝ)) =
          selSigmoid ((uv.1 ^ 2 - uv.2 ^ 2) / 4) from congr_arg selSigmoid (by ring)])
  refine (hf1.prodMk hf2).congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => Prod.ext ?_ ?_) <;>
  · simp only [L, g, sd, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring

/-- **Exact Diagonal Jacobian & Transverse Multiplier Identity on Balanced Period-2 Orbits**:
Along ANY nonzero balanced period-2 orbit `x₁, x₂ ≠ 0` of `factoredBalStep p r η`, the 2D Jacobian
of `factoredUVStep^[2]` at `(2 x₁, 0)` is strictly diagonal `diag(λ_u, λ_v)` where:
- `λ_u = f'(x₁) * f'(x₂)` (balanced 1D stability multiplier),
- `λ_v = (1 + η g₁)(1 + η g₂) = (1 - (η g₁)²)(1 - (η g₂)²) = 1 + 2 η² g₁ g₂`!
Hence `|η² g₁ g₂| < 1` with `g₁ g₂ < 0` yields strict transverse imbalance attraction (`|λ_v| < 1`),
whereas `η² g₁ g₂ < -1` forces transverse symmetry-breaking (`λ_v < -1`). -/
theorem factoredDup_period2_transverse_multiplier {p r η x₁ x₂ : ℝ}
    (hx₁ : x₁ ≠ 0) (hf1 : factoredBalStep p r η x₁ = x₂)
    (hf2 : factoredBalStep p r η x₂ = x₁) :
    let g₁ := selSigmoid (x₁ ^ 2) - p / (p + r)
    let g₂ := selSigmoid (x₂ ^ 2) - p / (p + r)
    let df := fun x : ℝ => 1 - η * (selSigmoid (x ^ 2) - p / (p + r)) -
      2 * η * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))
    let lamU := df x₁ * df x₂
    let lamV := (1 + η * g₁) * (1 + η * g₂)
    lamV = (1 - (η * g₁) ^ 2) * (1 - (η * g₂) ^ 2) ∧
    lamV = 1 + 2 * η ^ 2 * (g₁ * g₂) ∧
    HasFDerivAt ((factoredUVStep p r η)^[2])
      ((lamU • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lamV • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (2 * x₁, 0) ∧
    (g₁ * g₂ < 0 → -1 < η ^ 2 * (g₁ * g₂) → |lamV| < 1) ∧
    (η ^ 2 * (g₁ * g₂) < -1 → lamV < -1) := by
  intro g₁ g₂ df lamU lamV
  have hprod1 : (1 - η * g₁) * (1 - η * g₂) = 1 := by
    have h1 : (1 - η * g₁) * x₁ = x₂ := by dsimp only [g₁, factoredBalStep] at hf1 ⊢; linarith
    have h2 : (1 - η * g₂) * x₂ = x₁ := by dsimp only [g₂, factoredBalStep] at hf2 ⊢; linarith
    refine mul_right_cancel₀ hx₁ ?_
    calc (1 - η * g₁) * (1 - η * g₂) * x₁
        = (1 - η * g₂) * ((1 - η * g₁) * x₁) := by ring
      _ = (1 - η * g₂) * x₂ := by rw [h1]
      _ = x₁ := h2
      _ = 1 * x₁ := (one_mul _).symm
  have hlamV_eq1 : lamV = (1 - (η * g₁) ^ 2) * (1 - (η * g₂) ^ 2) := by
    dsimp only [lamV]
    calc (1 + η * g₁) * (1 + η * g₂)
        = 1 * ((1 + η * g₁) * (1 + η * g₂)) := (one_mul _).symm
      _ = ((1 - η * g₁) * (1 - η * g₂)) * ((1 + η * g₁) * (1 + η * g₂)) := by rw [hprod1]
      _ = (1 - (η * g₁) ^ 2) * (1 - (η * g₂) ^ 2) := by ring
  have hsum_eq : η * g₁ + η * g₂ = η ^ 2 * (g₁ * g₂) := by linarith
  have hlamV_eq2 : lamV = 1 + 2 * η ^ 2 * (g₁ * g₂) := by
    dsimp only [lamV]; nlinarith
  have hstep1 : factoredUVStep p r η (2 * x₁, 0) = (2 * x₂, 0) := by
    dsimp only [factoredUVStep, factoredBalStep] at hf1 ⊢
    ext <;> simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_zero,
      show (2 * x₁) ^ 2 / 4 = x₁ ^ 2 by ring] <;> linarith
  have hfd0 := hasFDerivAt_factoredUVStep p r η (2 * x₁, 0)
  have hfd1 := hasFDerivAt_factoredUVStep p r η (2 * x₂, 0)
  have hcomp := (by rwa [hstep1] : HasFDerivAt (factoredUVStep p r η) _ (factoredUVStep p r η (2 * x₁, 0))).comp
    (2 * x₁, 0) hfd0
  have hfd2 : HasFDerivAt ((factoredUVStep p r η)^[2])
      ((lamU • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lamV • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (2 * x₁, 0) := by
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, mul_zero, zero_div, zero_mul,
      show (2 * x₁) ^ 2 / 4 = x₁ ^ 2 by ring, show (2 * x₂) ^ 2 / 4 = x₂ ^ 2 by ring,
      lamU, lamV, df, g₁, g₂]
    ext <;> ring
  refine ⟨hlamV_eq1, hlamV_eq2, hfd2, fun hneg hgt => ?_, fun hlt => by linarith⟩
  rw [hlamV_eq2, abs_lt]
  have hη_ne : η ≠ 0 := by
    intro h0; subst h0
    have hx_eq : x₁ = x₂ := by dsimp only [factoredBalStep] at hf1; linarith
    dsimp only [g₁, g₂] at hneg; rw [← hx_eq] at hneg
    nlinarith [sq_nonneg (selSigmoid (x₁ ^ 2) - p / (p + r))]
  exact ⟨by linarith, by nlinarith [sq_pos_of_ne_zero hη_ne]⟩

/-! ### 5. Unconditional 2D Attracting Period-2 Cycle (`p = 3, r = 1, η = 11/2`) -/

private lemma p3_uv_center_disp :
    let uc : ℝ := 155873 / 100000
    dist ((factoredUVStep 3 1 (11 / 2))^[2] (uc, 0)) (uc, 0) ≤ 2 / 1000 := by
  intro uc
  have hd0_eq : (uc ^ 2 - (0 : ℝ) ^ 2) / 4 = (155873 / 100000 : ℝ) ^ 2 / 4 := by
    dsimp only [uc]; ring
  have he0 := exp_neg_enclosure (d := uc ^ 2 / 4) (lo := uc ^ 2 / 4) (hi := uc ^ 2 / 4) 1
    le_rfl le_rfl (by dsimp only [uc]; norm_num) (by dsimp only [uc]; norm_num)
  norm_num at he0
  have hs0 := selSigmoid_enclosure_of_exp (d := uc ^ 2 / 4)
    (el := 54475 / 100000) (eh := 54477 / 100000)
    (sLo := 64734 / 100000) (sHi := 64736 / 100000)
    (by linarith [he0.1]) (by linarith [he0.2]) (by norm_num) (by norm_num) (by norm_num)
  have hu1_lo : (243866 / 100000 : ℝ) ≤ (factoredUVStep 3 1 (11 / 2) (uc, 0)).1 := by
    dsimp only [factoredUVStep]; rw [hd0_eq]; dsimp only [uc] at hs0 ⊢; norm_num; linarith [hs0.2]
  have hu1_hi : (factoredUVStep 3 1 (11 / 2) (uc, 0)).1 ≤ 243884 / 100000 := by
    dsimp only [factoredUVStep]; rw [hd0_eq]; dsimp only [uc] at hs0 ⊢; norm_num; linarith [hs0.1]
  have hv1_eq : (factoredUVStep 3 1 (11 / 2) (uc, 0)).2 = 0 := by
    dsimp only [factoredUVStep]; ring
  set uv1 := factoredUVStep 3 1 (11 / 2) (uc, 0)
  have hd1_lo : (243866 / 100000 : ℝ) ^ 2 / 4 ≤ (uv1.1 ^ 2 - uv1.2 ^ 2) / 4 := by
    rw [hv1_eq]; norm_num; nlinarith [hu1_lo]
  have hd1_hi : (uv1.1 ^ 2 - uv1.2 ^ 2) / 4 ≤ (243884 / 100000 : ℝ) ^ 2 / 4 := by
    rw [hv1_eq]; norm_num; nlinarith [hu1_lo, hu1_hi]
  have he1 := exp_neg_enclosure (d := (uv1.1 ^ 2 - uv1.2 ^ 2) / 4)
    (lo := (243866 / 100000 : ℝ) ^ 2 / 4) (hi := (243884 / 100000 : ℝ) ^ 2 / 4) 1
    hd1_lo hd1_hi (by norm_num) (by norm_num)
  norm_num at he1
  have hs1 := selSigmoid_enclosure_of_exp (d := (uv1.1 ^ 2 - uv1.2 ^ 2) / 4)
    (el := 22603 / 100000) (eh := 22611 / 100000)
    (sLo := 8155 / 10000) (sHi := 8157 / 10000)
    (by linarith [he1.1]) (by linarith [he1.2]) (by norm_num) (by norm_num) (by norm_num)
  have hu2_lo : (15574 / 10000 : ℝ) ≤ (factoredUVStep 3 1 (11 / 2) uv1).1 := by
    dsimp only [factoredUVStep]; norm_num; nlinarith [hu1_lo, hs1.2]
  have hu2_hi : (factoredUVStep 3 1 (11 / 2) uv1).1 ≤ 15603 / 10000 := by
    dsimp only [factoredUVStep]; norm_num; nlinarith [hu1_hi, hs1.1]
  have hv2_eq : (factoredUVStep 3 1 (11 / 2) uv1).2 = 0 := by
    dsimp only [factoredUVStep]; rw [hv1_eq]; ring
  change dist (factoredUVStep 3 1 (11 / 2) uv1) (uc, 0) ≤ 2 / 1000
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, hv2_eq, sub_zero, abs_zero]
  exact ⟨abs_le.mpr ⟨by dsimp only [uc]; linarith, by dsimp only [uc]; linarith⟩, by norm_num⟩

set_option maxHeartbeats 800000 in
private lemma p3_uv_box_jac_bound {z : ℝ × ℝ}
    (hz : z ∈ Metric.closedBall ((155873 / 100000 : ℝ), (0 : ℝ)) (1 / 100)) :
    let T := factoredUVStep 3 1 (11 / 2)
    let z1 := T z
    let d0 := (z.1 ^ 2 - z.2 ^ 2) / 4
    let g0 := selSigmoid d0 - 3 / 4
    let sd0 := selSigmoid d0 * (1 - selSigmoid d0)
    let d1 := (z1.1 ^ 2 - z1.2 ^ 2) / 4
    let g1 := selSigmoid d1 - 3 / 4
    let sd1 := selSigmoid d1 * (1 - selSigmoid d1)
    let a0 := 1 - (11 / 2 : ℝ) * g0 - (11 / 2 : ℝ) * sd0 * z.1 ^ 2 / 2
    let b0 := (11 / 2 : ℝ) * sd0 * z.1 * z.2 / 2
    let c0 := 1 + (11 / 2 : ℝ) * g0 - (11 / 2 : ℝ) * sd0 * z.2 ^ 2 / 2
    let a1 := 1 - (11 / 2 : ℝ) * g1 - (11 / 2 : ℝ) * sd1 * z1.1 ^ 2 / 2
    let b1 := (11 / 2 : ℝ) * sd1 * z1.1 * z1.2 / 2
    let c1 := 1 + (11 / 2 : ℝ) * g1 - (11 / 2 : ℝ) * sd1 * z1.2 ^ 2 / 2
    |a1 * a0 + b1 * b0| + |a1 * b0 + b1 * c0| ≤ 7 / 10 ∧
    |b1 * a0 + c1 * b0| + |b1 * b0 + c1 * c0| ≤ 7 / 10 := by
  intro T z1 d0 g0 sd0 d1 g1 sd1 a0 b0 c0 a1 b1 c1
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hz
  have hu0_lo : (154873 / 100000 : ℝ) ≤ z.1 := by linarith [(abs_le.mp hz.1).1]
  have hu0_hi : z.1 ≤ 156873 / 100000 := by linarith [(abs_le.mp hz.1).2]
  have hv0_abs : |z.2| ≤ 1 / 100 := hz.2
  have hv0_sq : z.2 ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.2]
  have hd0_lo : ((154873 / 100000 : ℝ) ^ 2 - (1 / 100) ^ 2) / 4 ≤ d0 := by
    dsimp only [d0]; nlinarith [sq_nonneg z.2]
  have hd0_hi : d0 ≤ (156873 / 100000 : ℝ) ^ 2 / 4 := by
    dsimp only [d0]; nlinarith [sq_nonneg z.2]
  have he0 := exp_neg_enclosure 1 hd0_lo hd0_hi (by norm_num) (by norm_num)
  norm_num at he0
  have hs0 := selSigmoid_enclosure_of_exp (d := d0)
    (el := 54051 / 100000) (eh := 54903 / 100000) (sLo := 6455 / 10000) (sHi := 6492 / 10000)
    (by linarith [he0.1]) (by linarith [he0.2]) (by norm_num) (by norm_num) (by norm_num)
  clear he0
  have hsd0 := selSigmoid_deriv_Icc_of_ge_half (by norm_num) hs0.1 hs0.2
  have h34 : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num
  have hu1_lo : (2407 / 1000 : ℝ) ≤ z1.1 := by
    dsimp only [z1, T, factoredUVStep]; rw [h34]
    change (2407 / 1000 : ℝ) ≤ (1 - 11 / 2 * (selSigmoid d0 - 3 / 4)) * z.1
    nlinarith [hu0_lo, hs0.2]
  have hu1_hi : z1.1 ≤ 2471 / 1000 := by
    dsimp only [z1, T, factoredUVStep]; rw [h34]
    change (1 - 11 / 2 * (selSigmoid d0 - 3 / 4)) * z.1 ≤ 2471 / 1000
    nlinarith [hu0_hi, hs0.1]
  have hv1_abs : |z1.2| ≤ 45 / 10000 := by
    dsimp only [z1, T, factoredUVStep]; rw [h34]
    change |(1 + 11 / 2 * (selSigmoid d0 - 3 / 4)) * z.2| ≤ 45 / 10000
    rw [abs_mul]
    have hfac_nn : 0 ≤ 1 + (11 / 2 : ℝ) * (selSigmoid d0 - 3 / 4) := by linarith [hs0.1]
    rw [abs_of_nonneg hfac_nn]
    nlinarith [hs0.2, hv0_abs, abs_nonneg z.2]
  have hv1_sq : z1.2 ^ 2 ≤ (45 / 10000 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z1.2]
  have hd1_lo : ((2407 / 1000 : ℝ) ^ 2 - (45 / 10000) ^ 2) / 4 ≤ d1 := by
    dsimp only [d1]; nlinarith [sq_nonneg z1.2]
  have hd1_hi : d1 ≤ (2471 / 1000 : ℝ) ^ 2 / 4 := by
    dsimp only [d1]; nlinarith [sq_nonneg z1.2]
  have he1 := exp_neg_enclosure 1 hd1_lo hd1_hi (by norm_num) (by norm_num)
  norm_num at he1
  have hs1 := selSigmoid_enclosure_of_exp (d := d1)
    (el := 21728 / 100000) (eh := 23495 / 100000) (sLo := 8097 / 10000) (sHi := 8216 / 10000)
    (by linarith [he1.1]) (by linarith [he1.2]) (by norm_num) (by norm_num) (by norm_num)
  clear he1
  have hsd1 := selSigmoid_deriv_Icc_of_ge_half (by norm_num) hs1.1 hs1.2
  have ha0_lo : (0 : ℝ) ≤ a0 := by
    dsimp only [a0, g0, sd0]
    have h1 : selSigmoid d0 * (1 - selSigmoid d0) * z.1 ^ 2 ≤ (6455 / 10000 * (1 - 6455 / 10000)) * (156873 / 100000) ^ 2 :=
      mul_le_mul hsd0.2 (pow_le_pow_left₀ (by linarith) hu0_hi 2) (sq_nonneg _) (by norm_num)
    linarith [hs0.2]
  have ha0_hi : a0 ≤ 8 / 100 := by
    dsimp only [a0, g0, sd0]
    have h1 : (6492 / 10000 * (1 - 6492 / 10000)) * (154873 / 100000) ^ 2 ≤ selSigmoid d0 * (1 - selSigmoid d0) * z.1 ^ 2 :=
      mul_le_mul hsd0.1 (pow_le_pow_left₀ (by norm_num) hu0_lo 2) (by norm_num) (by nlinarith [hs0.1, hs0.2])
    linarith [hs0.1]
  have hb0_abs : |b0| ≤ 1 / 100 := by
    dsimp only [b0, sd0]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 11 / 2),
      abs_of_nonneg (show 0 ≤ selSigmoid d0 * (1 - selSigmoid d0) by nlinarith [hs0.1, hs0.2]),
      abs_of_nonneg (by linarith : 0 ≤ z.1)]
    have h1 : selSigmoid d0 * (1 - selSigmoid d0) * z.1 ≤ (6455 / 10000 * (1 - 6455 / 10000)) * (156873 / 100000) :=
      mul_le_mul hsd0.2 hu0_hi (by linarith) (by norm_num)
    nlinarith [hv0_abs, abs_nonneg z.2]
  have hc0_lo : (42 / 100 : ℝ) ≤ c0 := by
    dsimp only [c0, g0, sd0]
    have h1 : selSigmoid d0 * (1 - selSigmoid d0) * z.2 ^ 2 ≤ (6455 / 10000 * (1 - 6455 / 10000)) * (1 / 100) ^ 2 :=
      mul_le_mul hsd0.2 hv0_sq (sq_nonneg _) (by norm_num)
    linarith [hs0.1]
  have hc0_hi : c0 ≤ 45 / 100 := by
    dsimp only [c0, g0, sd0]
    have hnn : 0 ≤ (11 / 2 : ℝ) * (selSigmoid d0 * (1 - selSigmoid d0)) * z.2 ^ 2 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith [hs0.1, hs0.2])) (sq_nonneg _)) (by norm_num)
    linarith [hs0.2]
  have ha1_lo : (-2 : ℝ) ≤ a1 := by
    dsimp only [a1, g1, sd1]
    have h1 : selSigmoid d1 * (1 - selSigmoid d1) * z1.1 ^ 2 ≤ (8097 / 10000 * (1 - 8097 / 10000)) * (2471 / 1000) ^ 2 :=
      mul_le_mul hsd1.2 (pow_le_pow_left₀ (by linarith) hu1_hi 2) (sq_nonneg _) (by norm_num)
    linarith [hs1.2]
  have ha1_hi : a1 ≤ -165 / 100 := by
    dsimp only [a1, g1, sd1]
    have h1 : (8216 / 10000 * (1 - 8216 / 10000)) * (2407 / 1000) ^ 2 ≤ selSigmoid d1 * (1 - selSigmoid d1) * z1.1 ^ 2 :=
      mul_le_mul hsd1.1 (pow_le_pow_left₀ (by norm_num) hu1_lo 2) (by norm_num) (by nlinarith [hs1.1, hs1.2])
    linarith [hs1.1]
  have hb1_abs : |b1| ≤ 5 / 1000 := by
    dsimp only [b1, sd1]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 11 / 2),
      abs_of_nonneg (show 0 ≤ selSigmoid d1 * (1 - selSigmoid d1) by nlinarith [hs1.1, hs1.2]),
      abs_of_nonneg (by linarith : 0 ≤ z1.1)]
    have h1 : selSigmoid d1 * (1 - selSigmoid d1) * z1.1 ≤ (8097 / 10000 * (1 - 8097 / 10000)) * (2471 / 1000) :=
      mul_le_mul hsd1.2 hu1_hi (by linarith) (by norm_num)
    nlinarith [hv1_abs, abs_nonneg z1.2]
  have hc1_lo : (132 / 100 : ℝ) ≤ c1 := by
    dsimp only [c1, g1, sd1]
    have h1 : selSigmoid d1 * (1 - selSigmoid d1) * z1.2 ^ 2 ≤ (8097 / 10000 * (1 - 8097 / 10000)) * (45 / 10000) ^ 2 :=
      mul_le_mul hsd1.2 hv1_sq (sq_nonneg _) (by norm_num)
    linarith [hs1.1]
  have hc1_hi : c1 ≤ 140 / 100 := by
    dsimp only [c1, g1, sd1]
    have hnn : 0 ≤ (11 / 2 : ℝ) * (selSigmoid d1 * (1 - selSigmoid d1)) * z1.2 ^ 2 / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith [hs1.1, hs1.2])) (sq_nonneg _)) (by norm_num)
    linarith [hs1.2]
  have h1 : |a1 * a0 + b1 * b0| ≤ |a1| * |a0| + |b1| * |b0| := by
    calc |a1 * a0 + b1 * b0| ≤ |a1 * a0| + |b1 * b0| := abs_add_le _ _
      _ = |a1| * |a0| + |b1| * |b0| := by rw [abs_mul, abs_mul]
  have h2 : |a1 * b0 + b1 * c0| ≤ |a1| * |b0| + |b1| * |c0| := by
    calc |a1 * b0 + b1 * c0| ≤ |a1 * b0| + |b1 * c0| := abs_add_le _ _
      _ = |a1| * |b0| + |b1| * |c0| := by rw [abs_mul, abs_mul]
  have h3 : |b1 * a0 + c1 * b0| ≤ |b1| * |a0| + |c1| * |b0| := by
    calc |b1 * a0 + c1 * b0| ≤ |b1 * a0| + |c1 * b0| := abs_add_le _ _
      _ = |b1| * |a0| + |c1| * |b0| := by rw [abs_mul, abs_mul]
  have h4 : |b1 * b0 + c1 * c0| ≤ |b1| * |b0| + |c1| * |c0| := by
    calc |b1 * b0 + c1 * c0| ≤ |b1 * b0| + |c1 * c0| := abs_add_le _ _
      _ = |b1| * |b0| + |c1| * |c0| := by rw [abs_mul, abs_mul]
  have hab_a0 : |a0| ≤ 8 / 100 := abs_le.mpr ⟨by linarith only [ha0_lo], ha0_hi⟩
  have hab_c0 : |c0| ≤ 45 / 100 := abs_le.mpr ⟨by linarith only [hc0_lo], hc0_hi⟩
  have hab_a1 : |a1| ≤ 2 := abs_le.mpr ⟨ha1_lo, by linarith only [ha1_hi]⟩
  have hab_c1 : |c1| ≤ 140 / 100 := abs_le.mpr ⟨by linarith only [hc1_lo], hc1_hi⟩
  have hm1 : |a1| * |a0| ≤ 2 * (8 / 100) := mul_le_mul hab_a1 hab_a0 (abs_nonneg _) (by norm_num)
  have hm2 : |b1| * |b0| ≤ (5 / 1000) * (1 / 100) := mul_le_mul hb1_abs hb0_abs (abs_nonneg _) (by norm_num)
  have hm3 : |a1| * |b0| ≤ 2 * (1 / 100) := mul_le_mul hab_a1 hb0_abs (abs_nonneg _) (by norm_num)
  have hm4 : |b1| * |c0| ≤ (5 / 1000) * (45 / 100) := mul_le_mul hb1_abs hab_c0 (abs_nonneg _) (by norm_num)
  have hm5 : |b1| * |a0| ≤ (5 / 1000) * (8 / 100) := mul_le_mul hb1_abs hab_a0 (abs_nonneg _) (by norm_num)
  have hm6 : |c1| * |b0| ≤ (140 / 100) * (1 / 100) := mul_le_mul hab_c1 hb0_abs (abs_nonneg _) (by norm_num)
  have hm7 : |c1| * |c0| ≤ (140 / 100) * (45 / 100) := mul_le_mul hab_c1 hab_c0 (abs_nonneg _) (by norm_num)
  exact ⟨by linarith only [h1, h2, hm1, hm2, hm3, hm4],
    by linarith only [h3, h4, hm5, hm6, hm2, hm7]⟩

set_option maxHeartbeats 800000 in
/-- **2D Banach-Attracting Balanced Period-2 EoS Limit Cycle (`p = 3, r = 1, η = 11/2`)**:
Strictly inside `M47`'s factored-vs-unfactored EoS separation window (`1 / (log 3 · 3/16) < 11/2 ≤ 32/3`),
on the explicit 2D `(u, v)` box `B₀ = closedBall (155873/100000, 0) (1/100)`:
- There exists a **unique** period-2 point `uv* ∈ B₀`, and it is **strictly balanced (`uv*.2 = 0`)**,
  so `st* = fromUV uv* = (α*, α*)` with `α* ≠ α₁`;
- Both points have strictly suboptimal loss `> binEntropy (3/4)`;
- **Every unbalanced initialization `st₀` with `toUV st₀ ∈ B₀`** converges exponentially to the
  balanced period-2 EoS cycle (`dist (T_uv^[2k] (toUV st₀)) uv* ≤ (7/10)^k dist ... → 0`,
  `T^[2k] st₀ → (α*, α*)`, `T^[2k+1] st₀ → (α₁, α₁)`, and **`|α_t - w_t| → 0`**)! -/
theorem m49_factored_2d_period2_attractor :
    let T := factoredDupGDStep 3 1 (11 / 2)
    let Tuv := factoredUVStep 3 1 (11 / 2)
    let B₀ : Set (ℝ × ℝ) := Metric.closedBall ((155873 / 100000 : ℝ), (0 : ℝ)) (1 / 100)
    ∃ αs α₁ : ℝ,
      toUV (αs, αs) ∈ B₀ ∧
      αs < α₁ ∧
      T^[2] (αs, αs) = (αs, αs) ∧
      T (αs, αs) = (α₁, α₁) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (αs * αs) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (α₁ * α₁) ∧
      (∀ st₀ : ℝ × ℝ, toUV st₀ ∈ B₀ →
        (∀ k : ℕ, dist (Tuv^[2 * k] (toUV st₀)) (toUV (αs, αs)) ≤
          (7 / 10 : ℝ) ^ k * dist (toUV st₀) (toUV (αs, αs))) ∧
        Tendsto (fun k => T^[2 * k] st₀) atTop (𝓝 (αs, αs)) ∧
        Tendsto (fun k => T^[2 * k + 1] st₀) atTop (𝓝 (α₁, α₁)) ∧
        Tendsto (fun t => (T^[t] st₀).1 - (T^[t] st₀).2) atTop (𝓝 0)) := by
  intro T Tuv B₀
  let F : ℝ × ℝ → ℝ × ℝ := Tuv^[2]
  let uvc : ℝ × ℝ := (155873 / 100000, 0)
  have hF_lip : ∀ p ∈ B₀, ∀ q ∈ B₀, dist (F p) (F q) ≤ (7 / 10 : ℝ) * dist p q := by
    intro p hp q hq
    let γ : ℝ → ℝ × ℝ := fun t => (q.1 + t * (p.1 - q.1), q.2 + t * (p.2 - q.2))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ B₀ := fun t ht => by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hp hq ⊢
      have h1 : γ t = ((1 - t) * q.1 + t * p.1, (1 - t) * q.2 + t * p.2) := by
        dsimp only [γ]; ext <;> ring
      rw [h1]; constructor
      · rw [show (1 - t) * q.1 + t * p.1 - uvc.1 = (1 - t) * (q.1 - uvc.1) + t * (p.1 - uvc.1) by ring]
        calc |(1 - t) * (q.1 - uvc.1) + t * (p.1 - uvc.1)|
            ≤ (1 - t) * |q.1 - uvc.1| + t * |p.1 - uvc.1| := by
                refine le_trans (abs_add_le _ _) ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ 1 / 100 := by nlinarith [ht.1, ht.2, hq.1, hp.1]
      · rw [show (1 - t) * q.2 + t * p.2 - uvc.2 = (1 - t) * (q.2 - uvc.2) + t * (p.2 - uvc.2) by ring]
        calc |(1 - t) * (q.2 - uvc.2) + t * (p.2 - uvc.2)|
            ≤ (1 - t) * |q.2 - uvc.2| + t * |p.2 - uvc.2| := by
                refine le_trans (abs_add_le _ _) ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ 1 / 100 := by nlinarith [ht.1, ht.2, hq.2, hp.2]
    have hγ_d : ∀ t, HasDerivAt γ (p - q) t := fun t =>
      (((hasDerivAt_id t).mul_const (p.1 - q.1)).const_add q.1).prodMk
        (((hasDerivAt_id t).mul_const (p.2 - q.2)).const_add q.2) |>.congr_deriv (by ext <;> simp)
    have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ d1 d2 : ℝ,
          HasDerivAt (fun u => (F (γ u)).1) d1 t ∧
          HasDerivAt (fun u => (F (γ u)).2) d2 t ∧
          |d1| ≤ (7 / 10 : ℝ) * dist p q ∧
          |d2| ≤ (7 / 10 : ℝ) * dist p q := fun t ht => by
      have h0 := hasFDerivAt_factoredUVStep 3 1 (11 / 2) (γ t)
      have h1 := hasFDerivAt_factoredUVStep 3 1 (11 / 2) (Tuv (γ t))
      have hF_d := (h1.comp (γ t) h0).comp_hasDerivAt t (hγ_d t)
      have hjb := p3_uv_box_jac_bound (hγ_mem t ht)
      let d0 := ((γ t).1 ^ 2 - (γ t).2 ^ 2) / 4
      let g0 := selSigmoid d0 - 3 / 4
      let sd0 := selSigmoid d0 * (1 - selSigmoid d0)
      let d1' := ((Tuv (γ t)).1 ^ 2 - (Tuv (γ t)).2 ^ 2) / 4
      let g1 := selSigmoid d1' - 3 / 4
      let sd1 := selSigmoid d1' * (1 - selSigmoid d1')
      let a0 := 1 - (11 / 2 : ℝ) * g0 - (11 / 2 : ℝ) * sd0 * (γ t).1 ^ 2 / 2
      let b0 := (11 / 2 : ℝ) * sd0 * (γ t).1 * (γ t).2 / 2
      let c0 := 1 + (11 / 2 : ℝ) * g0 - (11 / 2 : ℝ) * sd0 * (γ t).2 ^ 2 / 2
      let a1 := 1 - (11 / 2 : ℝ) * g1 - (11 / 2 : ℝ) * sd1 * (Tuv (γ t)).1 ^ 2 / 2
      let b1 := (11 / 2 : ℝ) * sd1 * (Tuv (γ t)).1 * (Tuv (γ t)).2 / 2
      let c1 := 1 + (11 / 2 : ℝ) * g1 - (11 / 2 : ℝ) * sd1 * (Tuv (γ t)).2 ^ 2 / 2
      let D1 := (a1 * a0 + b1 * b0) * (p.1 - q.1) + (a1 * b0 + b1 * c0) * (p.2 - q.2)
      let D2 := (b1 * a0 + c1 * b0) * (p.1 - q.1) + (b1 * b0 + c1 * c0) * (p.2 - q.2)
      have hF_eq : HasDerivAt (fun u => F (γ u)) (D1, D2) t :=
        hF_d.congr_deriv (by
          refine Prod.ext ?_ ?_ <;>
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
              Prod.fst_sub, Prod.snd_sub, D1, D2, a0, b0, c0, a1, b1, c1, d0, g0, sd0, d1', g1, sd1]
            norm_num; ring)
      have hdx1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdx2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      refine ⟨D1, D2, hF_eq.fst, hF_eq.snd, ?_, ?_⟩
      · calc |D1| ≤ |a1 * a0 + b1 * b0| * |p.1 - q.1| + |a1 * b0 + b1 * c0| * |p.2 - q.2| := by
                refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul]
          _ ≤ (|a1 * a0 + b1 * b0| + |a1 * b0 + b1 * c0|) * dist p q := by
                nlinarith [abs_nonneg (a1 * a0 + b1 * b0), abs_nonneg (a1 * b0 + b1 * c0)]
          _ ≤ (7 / 10 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hjb.1 dist_nonneg
      · calc |D2| ≤ |b1 * a0 + c1 * b0| * |p.1 - q.1| + |b1 * b0 + c1 * c0| * |p.2 - q.2| := by
                refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_mul]
          _ ≤ (|b1 * a0 + c1 * b0| + |b1 * b0 + c1 * c0|) * dist p q := by
                nlinarith [abs_nonneg (b1 * a0 + c1 * b0), abs_nonneg (b1 * b0 + c1 * c0)]
          _ ≤ (7 / 10 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hjb.2 dist_nonneg
    have hmv1 : |(F p).1 - (F q).1| ≤ (7 / 10 : ℝ) * dist p q := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (F (γ u)).1)
        (f' := fun u => deriv (fun v => (F (γ v)).1) u) (s := Set.Icc 0 1)
        (C := (7 / 10 : ℝ) * dist p q)
        (fun t ht => by obtain ⟨d1, _, hd1, _, _, _⟩ := hcoord t ht; dsimp only; rw [hd1.deriv]; exact hd1.hasDerivWithinAt)
        (fun t ht => by obtain ⟨d1, _, hd1, _, hb1, _⟩ := hcoord t ht; dsimp only; rw [hd1.deriv, Real.norm_eq_abs]; exact hb1)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa [show γ 0 = q by ext <;> simp [γ], show γ 1 = p by ext <;> simp [γ], Real.norm_eq_abs] using h
    have hmv2 : |(F p).2 - (F q).2| ≤ (7 / 10 : ℝ) * dist p q := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => (F (γ u)).2)
        (f' := fun u => deriv (fun v => (F (γ v)).2) u) (s := Set.Icc 0 1)
        (C := (7 / 10 : ℝ) * dist p q)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, _⟩ := hcoord t ht; dsimp only; rw [hd2.deriv]; exact hd2.hasDerivWithinAt)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, hb2⟩ := hcoord t ht; dsimp only; rw [hd2.deriv, Real.norm_eq_abs]; exact hb2)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa [show γ 0 = q by ext <;> simp [γ], show γ 1 = p by ext <;> simp [γ], Real.norm_eq_abs] using h
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]; exact ⟨hmv1, hmv2⟩
  have huc_mem : uvc ∈ B₀ := Metric.mem_closedBall_self (by norm_num)
  have hmaps : Set.MapsTo F B₀ B₀ := fun p hp => by
    rw [Metric.mem_closedBall]
    calc dist (F p) uvc ≤ dist (F p) (F uvc) + dist (F uvc) uvc := dist_triangle _ _ _
      _ ≤ (7 / 10 : ℝ) * dist p uvc + 2 / 1000 := add_le_add (hF_lip p hp uvc huc_mem) p3_uv_center_disp
      _ ≤ (7 / 10 : ℝ) * (1 / 100) + 2 / 1000 := by linarith [Metric.mem_closedBall.mp hp]
      _ ≤ 1 / 100 := by norm_num
  haveI : CompleteSpace B₀ := (Metric.isClosed_closedBall (x := uvc) (ε := (1 / 100 : ℝ))).completeSpace_coe
  haveI : Nonempty B₀ := ⟨⟨uvc, huc_mem⟩⟩
  let Fsub : B₀ → B₀ := fun x => ⟨F x.1, hmaps x.2⟩
  let K : NNReal := ⟨7 / 10, by norm_num⟩
  have hcontr : ContractingWith K Fsub :=
    ⟨by change (7 / 10 : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun x y => by
        change dist (F x.1) (F y.1) ≤ (7 / 10 : ℝ) * dist x.1 y.1
        exact hF_lip x.1 x.2 y.1 y.2⟩
  let xStar : B₀ := hcontr.fixedPoint Fsub
  let uvStar : ℝ × ℝ := xStar.1
  have huv_mem : uvStar ∈ B₀ := xStar.2
  have huv_fix : F uvStar = uvStar := congr_arg Subtype.val hcontr.fixedPoint_isFixedPt
  -- Symmetry `flip (u, v) = (u, -v)` commutes with `F` and fixes `B₀`, proving `uvStar.2 = 0`!
  have hflip_comm : ∀ z : ℝ × ℝ, Tuv (z.1, -z.2) = ((Tuv z).1, -(Tuv z).2) := fun z => by
    ext <;> dsimp only [Tuv, factoredUVStep] <;> simp only [neg_sq] <;> ring
  have hflip_mem : (uvStar.1, -uvStar.2) ∈ B₀ := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at huv_mem ⊢
    exact ⟨huv_mem.1, by simpa [uvc, abs_neg] using huv_mem.2⟩
  have hflip_fix : F (uvStar.1, -uvStar.2) = (uvStar.1, -uvStar.2) := by
    change Tuv (Tuv (uvStar.1, -uvStar.2)) = _
    rw [hflip_comm, hflip_comm]
    change ((F uvStar).1, -(F uvStar).2) = _
    rw [huv_fix]
  have hbal_uv : uvStar.2 = 0 := by
    have heq : (uvStar.1, -uvStar.2) = uvStar :=
      congr_arg Subtype.val (hcontr.fixedPoint_unique (x := ⟨_, hflip_mem⟩) (Subtype.ext hflip_fix))
    linarith [congr_arg Prod.snd heq]
  let αs : ℝ := uvStar.1 / 2
  have huv_eq : toUV (αs, αs) = uvStar := by
    ext <;> dsimp only [toUV, αs] <;> linarith
  let α₁ : ℝ := (Tuv uvStar).1 / 2
  have huv1_eq : (Tuv uvStar).2 = 0 := by dsimp only [Tuv, factoredUVStep]; rw [hbal_uv]; ring
  have hT_step : T (αs, αs) = (α₁, α₁) := by
    have h := (factoredDup_uv_decoupling 3 1 (11 / 2) (αs, αs)).1
    rw [huv_eq] at h
    have := congr_arg fromUV h
    rw [fromUV_toUV] at this
    dsimp only [T]; rw [this]; ext <;> dsimp only [fromUV, α₁] <;> linarith
  have hT2_fix : T^[2] (αs, αs) = (αs, αs) := by
    have h := toUV_iterate 3 1 (11 / 2) 2 (αs, αs)
    rw [huv_eq] at h
    have := congr_arg fromUV h
    rw [fromUV_toUV, show Tuv^[2] uvStar = uvStar from huv_fix, ← huv_eq, fromUV_toUV] at this
    exact this
  have hαs_bd : (154873 / 100000 : ℝ) ≤ uvStar.1 ∧ uvStar.1 ≤ 156873 / 100000 := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at huv_mem
    exact ⟨by linarith [(abs_le.mp huv_mem.1).1], by linarith [(abs_le.mp huv_mem.1).2]⟩
  have hα1_lo : (240 / 100 : ℝ) ≤ (Tuv uvStar).1 := by
    have hd : ((154873 / 100000 : ℝ) ^ 2) / 4 ≤ (uvStar.1 ^ 2 - uvStar.2 ^ 2) / 4 := by
      rw [hbal_uv]; nlinarith
    have hd' : (uvStar.1 ^ 2 - uvStar.2 ^ 2) / 4 ≤ (156873 / 100000 : ℝ) ^ 2 / 4 := by
      rw [hbal_uv]; nlinarith
    have he := exp_neg_enclosure 1 hd hd' (by norm_num) (by norm_num)
    norm_num at he
    have hs := selSigmoid_enclosure_of_exp (d := (uvStar.1 ^ 2 - uvStar.2 ^ 2) / 4)
      (el := 54051 / 100000) (eh := 54903 / 100000)
      (sLo := 6455 / 10000) (sHi := 6492 / 10000)
      (by linarith [he.1]) (by linarith [he.2]) (by norm_num) (by norm_num) (by norm_num)
    clear he
    dsimp only [Tuv, factoredUVStep]; norm_num; nlinarith [hs.2, hαs_bd.1]
  have hlog3_lo : (109 / 100 : ℝ) < Real.log 3 := by
    have h1 : Real.exp (109 / 100 : ℝ) < 3 := by
      have : Real.exp (109 / 100 : ℝ) = Real.exp 1 * Real.exp (9 / 100 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [this]
      have h2 := Real.exp_bound (x := (9 / 100 : ℝ)) (by norm_num) (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
      norm_num at h2
      have h_e1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h_e2 : Real.exp (9 / 100 : ℝ) < 110 / 100 := by linarith [(abs_le.mp h2).2]
      calc Real.exp 1 * Real.exp (9 / 100 : ℝ)
          < (272 / 100) * (110 / 100) := mul_lt_mul'' h_e1 h_e2 (Real.exp_pos _).le (Real.exp_pos _).le
        _ < 3 := by norm_num
    have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlog3_hi : Real.log 3 < (110 / 100 : ℝ) := by
    have h1 : (3 : ℝ) < Real.exp (110 / 100 : ℝ) := by
      have : Real.exp (110 / 100 : ℝ) = Real.exp 1 * Real.exp (10 / 100 : ℝ) := by
        rw [← Real.exp_add]; norm_num
      rw [this]
      have h2 := Real.exp_bound (x := (10 / 100 : ℝ)) (by norm_num) (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
      norm_num at h2
      have h_e1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h_e2 : (1105 / 1000 : ℝ) < Real.exp (10 / 100 : ℝ) := by linarith [(abs_le.mp h2).1]
      calc (3 : ℝ) < (2718 / 1000) * (1105 / 1000) := by norm_num
        _ < Real.exp 1 * Real.exp (10 / 100 : ℝ) := mul_lt_mul'' h_e1 h_e2 (by norm_num) (by norm_num)
    have := Real.log_lt_log (by norm_num) h1; rwa [Real.log_exp] at this
  have hL0 : binEntropy (3 / 4) < dupLogitCE 3 1 (αs * αs) := by
    have := dupLogitCE_gt_entropy_of_ne (p := 3) (r := 1) (δ := αs * αs) (by norm_num) (by norm_num)
      (by rw [div_one]; dsimp only [αs]; nlinarith [hαs_bd.2, hlog3_lo])
    simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using this
  have hL1 : binEntropy (3 / 4) < dupLogitCE 3 1 (α₁ * α₁) := by
    have := dupLogitCE_gt_entropy_of_ne (p := 3) (r := 1) (δ := α₁ * α₁) (by norm_num) (by norm_num)
      (by rw [div_one]; dsimp only [α₁]; nlinarith [hα1_lo, hlog3_hi])
    simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using this
  have hcont_uv : Continuous Tuv := by
    have hsig : Continuous selSigmoid := by
      unfold selSigmoid
      exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
        (fun x => (add_pos one_pos (Real.exp_pos (-x))).ne')
    have hg : Continuous (fun z : ℝ × ℝ => selSigmoid ((z.1 ^ 2 - z.2 ^ 2) / 4) - (3 : ℝ) / (3 + 1)) :=
      (hsig.comp (((continuous_fst.pow 2).sub (continuous_snd.pow 2)).div_const 4)).sub continuous_const
    exact ((continuous_const.sub (continuous_const.mul hg)).mul continuous_fst).prodMk
      ((continuous_const.add (continuous_const.mul hg)).mul continuous_snd)
  have hcont_from : Continuous fromUV :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)
  refine ⟨αs, α₁, by rwa [huv_eq], by dsimp only [αs, α₁]; linarith [hαs_bd.2, hα1_lo],
    hT2_fix, hT_step, hL0, hL1, fun st₀ hst₀ => ?_⟩
  let uv₀ := toUV st₀
  have hdist : ∀ k : ℕ, dist (Tuv^[2 * k] uv₀) uvStar ≤ (7 / 10 : ℝ) ^ k * dist uv₀ uvStar := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
        have hmem_m : Tuv^[2 * m] uv₀ ∈ B₀ := by
          clear ih; induction m with
          | zero => simpa using hst₀
          | succ j ihj =>
              rw [show 2 * (j + 1) = 2 + 2 * j by omega, Function.iterate_add_apply]
              exact hmaps ihj
        calc dist (Tuv^[2 * (m + 1)] uv₀) uvStar
            = dist (F (Tuv^[2 * m] uv₀)) (F uvStar) := by
                rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply,
                  show F uvStar = uvStar from huv_fix]
          _ ≤ (7 / 10 : ℝ) * dist (Tuv^[2 * m] uv₀) uvStar := hF_lip _ hmem_m uvStar huv_mem
          _ ≤ (7 / 10 : ℝ) * ((7 / 10 : ℝ) ^ m * dist uv₀ uvStar) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (7 / 10 : ℝ) ^ (m + 1) * dist uv₀ uvStar := by rw [pow_succ']; ring
  have hlim_uv_even : Tendsto (fun k => Tuv^[2 * k] uv₀) atTop (𝓝 uvStar) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hdist
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 10)
        (by norm_num)).mul_const (dist uv₀ uvStar)))
  have hlim_uv_odd : Tendsto (fun k => Tuv^[2 * k + 1] uv₀) atTop (𝓝 (Tuv uvStar)) := by
    have heq : (fun k => Tuv^[2 * k + 1] uv₀) = fun k => Tuv (Tuv^[2 * k] uv₀) :=
      funext fun k => by rw [show 2 * k + 1 = 1 + 2 * k by omega, Function.iterate_add_apply, Function.iterate_one]
    rw [heq]; exact hcont_uv.continuousAt.tendsto.comp hlim_uv_even
  have hlim_even : Tendsto (fun k => T^[2 * k] st₀) atTop (𝓝 (αs, αs)) := by
    have heq : (fun k => T^[2 * k] st₀) = fun k => fromUV (Tuv^[2 * k] uv₀) :=
      funext fun k => by rw [← toUV_iterate, fromUV_toUV]
    rw [heq, show (αs, αs) = fromUV uvStar by rw [← huv_eq, fromUV_toUV]]
    exact hcont_from.continuousAt.tendsto.comp hlim_uv_even
  have hlim_odd : Tendsto (fun k => T^[2 * k + 1] st₀) atTop (𝓝 (α₁, α₁)) := by
    have heq : (fun k => T^[2 * k + 1] st₀) = fun k => fromUV (Tuv^[2 * k + 1] uv₀) :=
      funext fun k => by rw [← toUV_iterate, fromUV_toUV]
    rw [heq, show (α₁, α₁) = fromUV (Tuv uvStar) by ext <;> dsimp only [fromUV, α₁] <;> linarith]
    exact hcont_from.continuousAt.tendsto.comp hlim_uv_odd
  have hlim_imb : Tendsto (fun t => (T^[t] st₀).1 - (T^[t] st₀).2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    have hE := Metric.tendsto_atTop.mp ((continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hlim_even)
    have hO := Metric.tendsto_atTop.mp ((continuous_fst.sub continuous_snd).continuousAt.tendsto.comp hlim_odd)
    intro ε hε
    obtain ⟨Ne, hNe⟩ := hE ε hε
    obtain ⟨No, hNo⟩ := hO ε hε
    refine ⟨2 * max Ne No + 1, fun t ht => ?_⟩
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simpa [two_mul] using hNe k (by omega)
    · simpa using hNo k (by omega)
  exact ⟨by rwa [huv_eq], hlim_even, hlim_odd, hlim_imb⟩

/-! ### 6. Transverse Symmetry-Breaking Saddle & Unified Witness -/

set_option maxHeartbeats 800000 in
/-- **Transverse Symmetry-Breaking Counterexample (`p = 10, r = 1, η = 8`, `COUNTEREXAMPLE`)**:
Refutes the naive claim that 1D balanced period-2 stability (`|f'(x₁) f'(x₂)| < 1`) implies 2D
parameter-space stability: exhibits an exact balanced period-2 EoS cycle `(x₁, x₂)` with
`x₁ ∈ (7/10, 73/100)` where `|λ_u| < 1/2` (1D super-attracting!) yet `λ_v < -3/2 < -1`
(2D transverse imbalance-creating saddle!). -/
theorem m49_factored_transverse_symmetry_breaking_witness :
    let f := factoredBalStep 10 1 8
    let g := fun x : ℝ => selSigmoid (x ^ 2) - 10 / 11
    let df := fun x : ℝ => 1 - 8 * (selSigmoid (x ^ 2) - 10 / 11) -
      16 * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))
    ∃ x₁ x₂ : ℝ,
      7 / 10 < x₁ ∧ x₁ < 73 / 100 ∧
      f x₁ = x₂ ∧ f x₂ = x₁ ∧
      |df x₁ * df x₂| < 1 / 2 ∧
      (1 + 8 * g x₁) * (1 + 8 * g x₂) < -3 / 2 := by
  intro f g df
  have hpi : (10 : ℝ) / (10 + 1) = 10 / 11 := by norm_num
  have hstep_bd : ∀ x : ℝ, (7 / 10 : ℝ) ≤ x → x ≤ 73 / 100 →
      let y := f x
      (226 / 100 : ℝ) ≤ y ∧ y ≤ 242 / 100 ∧
      (6200 / 10000 : ℝ) ≤ selSigmoid (x ^ 2) ∧ selSigmoid (x ^ 2) ≤ 6311 / 10000 ∧
      (9939 / 10000 : ℝ) ≤ selSigmoid (y ^ 2) ∧ selSigmoid (y ^ 2) ≤ 9972 / 10000 := by
    intro x hx0 hx1 y
    have hx2_lo : (49 / 100 : ℝ) ≤ x ^ 2 := by nlinarith
    have hx2_hi : x ^ 2 ≤ 5329 / 10000 := by nlinarith
    have hex := exp_neg_enclosure 1 hx2_lo hx2_hi (by norm_num) (by norm_num)
    norm_num at hex
    have hsx := selSigmoid_enclosure_of_exp (d := x ^ 2) (el := 58688 / 100000) (eh := 61263 / 100000)
      (sLo := 6200 / 10000) (sHi := 6302 / 10000)
      (by linarith [hex.1]) (by linarith [hex.2]) (by norm_num) (by norm_num) (by norm_num)
    clear hex
    have hy_lo : (226 / 100 : ℝ) ≤ y := by
      dsimp only [y, f, factoredBalStep]; rw [hpi]
      calc (226 / 100 : ℝ) ≤ (1 - 8 * (6302 / 10000 - 10 / 11)) * (7 / 10) := by norm_num
        _ ≤ (1 - 8 * (selSigmoid (x ^ 2) - 10 / 11)) * x :=
            mul_le_mul (by linarith [hsx.2]) hx0 (by norm_num) (by linarith [hsx.2])
        _ = x - 8 * x * (selSigmoid (x ^ 2) - 10 / 11) := by ring
    have hy_hi : y ≤ 242 / 100 := by
      dsimp only [y, f, factoredBalStep]; rw [hpi]
      calc x - 8 * x * (selSigmoid (x ^ 2) - 10 / 11)
          = (1 - 8 * (selSigmoid (x ^ 2) - 10 / 11)) * x := by ring
        _ ≤ (1 - 8 * (6200 / 10000 - 10 / 11)) * (73 / 100) :=
            mul_le_mul (by linarith [hsx.1]) hx1 (by linarith) (by norm_num)
        _ ≤ 242 / 100 := by norm_num
    have hy2_lo : (510 / 100 : ℝ) ≤ y ^ 2 := by nlinarith
    have hy2_hi : y ^ 2 ≤ 586 / 100 := by nlinarith
    have hey := exp_neg_enclosure 5 hy2_lo hy2_hi (by norm_num) (by norm_num)
    norm_num at hey
    have hsy := selSigmoid_enclosure_of_exp (d := y ^ 2) (el := 284 / 100000) (eh := 610 / 100000)
      (sLo := 9939 / 10000) (sHi := 9972 / 10000)
      (by linarith [hey.1]) (by linarith [hey.2]) (by norm_num) (by norm_num) (by norm_num)
    clear hey
    exact ⟨hy_lo, hy_hi, hsx.1, le_trans hsx.2 (by norm_num), hsy.1, hsy.2⟩
  -- Endpoint 0.70: f(f(0.70)) > 0.70
  have hF_lo : (0 : ℝ) < f (f (7 / 10)) - 7 / 10 := by
    have he0 := exp_neg_enclosure (d := (7 / 10 : ℝ) ^ 2) (lo := 49 / 100) (hi := 49 / 100) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at he0
    have hs0 := selSigmoid_enclosure_of_exp (d := (7 / 10 : ℝ) ^ 2)
      (el := 61260 / 100000) (eh := 61263 / 100000) (sLo := 6200 / 10000) (sHi := 6202 / 10000)
      (by linarith [he0.1]) (by linarith [he0.2]) (by norm_num) (by norm_num) (by norm_num)
    clear he0
    have hy_lo : (2317 / 1000 : ℝ) ≤ f (7 / 10) := by
      dsimp only [f, factoredBalStep]; rw [hpi]; norm_num; linarith [hs0.2]
    have hy_hi : f (7 / 10) ≤ 2319 / 1000 := by
      dsimp only [f, factoredBalStep]; rw [hpi]; norm_num; linarith [hs0.1]
    have hy2_lo : (2317 / 1000 : ℝ) ^ 2 ≤ (f (7 / 10)) ^ 2 := by nlinarith
    have hy2_hi : (f (7 / 10)) ^ 2 ≤ (2319 / 1000 : ℝ) ^ 2 := by nlinarith
    have hey := exp_neg_enclosure 5 hy2_lo hy2_hi (by norm_num) (by norm_num)
    norm_num at hey
    have hsy := selSigmoid_enclosure_of_exp (d := (f (7 / 10)) ^ 2) (el := 461 / 100000) (eh := 467 / 100000)
      (sLo := 9953 / 10000) (sHi := 9955 / 10000)
      (by linarith [hey.1]) (by linarith [hey.2]) (by norm_num) (by norm_num) (by norm_num)
    clear hey
    have hff_lo : (7 / 10 : ℝ) < f (f (7 / 10)) := by
      set y0 := f (7 / 10)
      dsimp only [f, factoredBalStep]; rw [hpi]
      calc (7 / 10 : ℝ) < (1 - 8 * (9955 / 10000 - 10 / 11)) * (2317 / 1000) := by norm_num
        _ ≤ (1 - 8 * (selSigmoid (y0 ^ 2) - 10 / 11)) * y0 :=
            mul_le_mul (by linarith [hsy.2]) hy_lo (by norm_num) (by linarith [hsy.2])
        _ = y0 - 8 * y0 * (selSigmoid (y0 ^ 2) - 10 / 11) := by ring
    linarith
  -- Endpoint 0.73: f(f(0.73)) < 0.73
  have hF_hi : f (f (73 / 100)) - 73 / 100 < 0 := by
    have he0 := exp_neg_enclosure (d := (73 / 100 : ℝ) ^ 2) (lo := 5329 / 10000) (hi := 5329 / 10000) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at he0
    have hs0 := selSigmoid_enclosure_of_exp (d := (73 / 100 : ℝ) ^ 2)
      (el := 58688 / 100000) (eh := 58691 / 100000) (sLo := 6300 / 10000) (sHi := 6303 / 10000)
      (by linarith [he0.1]) (by linarith [he0.2]) (by norm_num) (by norm_num) (by norm_num)
    clear he0
    have hy_lo : (2357 / 1000 : ℝ) ≤ f (73 / 100) := by
      dsimp only [f, factoredBalStep]; rw [hpi]; norm_num; linarith [hs0.2]
    have hy_hi : f (73 / 100) ≤ 2360 / 1000 := by
      dsimp only [f, factoredBalStep]; rw [hpi]; norm_num; linarith [hs0.1]
    have hy2_lo : (2357 / 1000 : ℝ) ^ 2 ≤ (f (73 / 100)) ^ 2 := by nlinarith
    have hy2_hi : (f (73 / 100)) ^ 2 ≤ (2360 / 1000 : ℝ) ^ 2 := by nlinarith
    have hey := exp_neg_enclosure 5 hy2_lo hy2_hi (by norm_num) (by norm_num)
    norm_num at hey
    have hsy := selSigmoid_enclosure_of_exp (d := (f (73 / 100)) ^ 2) (el := 381 / 100000) (eh := 387 / 100000)
      (sLo := 9961 / 10000) (sHi := 9963 / 10000)
      (by linarith [hey.1]) (by linarith [hey.2]) (by norm_num) (by norm_num) (by norm_num)
    clear hey
    have hff_hi : f (f (73 / 100)) < 73 / 100 := by
      set y0 := f (73 / 100)
      dsimp only [f, factoredBalStep]; rw [hpi]
      calc y0 - 8 * y0 * (selSigmoid (y0 ^ 2) - 10 / 11)
          = (1 - 8 * (selSigmoid (y0 ^ 2) - 10 / 11)) * y0 := by ring
        _ ≤ (1 - 8 * (9961 / 10000 - 10 / 11)) * (2360 / 1000) :=
            mul_le_mul (by linarith [hsy.1]) hy_hi (by linarith) (by norm_num)
        _ < 73 / 100 := by norm_num
    linarith
  have hcontF : ContinuousOn (fun x => f (f x) - x) (Set.Icc (7 / 10) (73 / 100)) :=
    (((continuous_factoredBal 10 1 8).comp (continuous_factoredBal 10 1 8)).sub continuous_id).continuousOn
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' (by norm_num : (7 / 10 : ℝ) ≤ 73 / 100)
    hcontF ⟨hF_hi.le, hF_lo.le⟩
  have hff : f (f x₁) = x₁ := sub_eq_zero.mp hx₁_eq
  have hx₁_gt : 7 / 10 < x₁ := lt_of_le_of_ne hx₁_mem.1 (fun h => by rw [← h] at hx₁_eq; linarith)
  have hx₁_lt : x₁ < 73 / 100 := lt_of_le_of_ne hx₁_mem.2 (fun h => by rw [h] at hx₁_eq; linarith)
  obtain ⟨hy_lo, hy_hi, hsx_lo, hsx_hi, hsy_lo, hsy_hi⟩ := hstep_bd x₁ hx₁_mem.1 hx₁_mem.2
  set x₂ := f x₁
  have hsdx := selSigmoid_deriv_Icc_of_ge_half (by norm_num) hsx_lo hsx_hi
  have hsdy := selSigmoid_deriv_Icc_of_ge_half (by norm_num) hsy_lo hsy_hi
  have hdx_lo : (120 / 100 : ℝ) ≤ df x₁ := by
    dsimp only [df]
    have h1 : selSigmoid (x₁ ^ 2) * (1 - selSigmoid (x₁ ^ 2)) * x₁ ^ 2 ≤
        (6200 / 10000 * (1 - 6200 / 10000)) * (73 / 100) ^ 2 :=
      mul_le_mul hsdx.2 (pow_le_pow_left₀ (by linarith) hx₁_mem.2 2) (sq_nonneg _) (by norm_num)
    linarith
  have hdx_hi : df x₁ ≤ 150 / 100 := by
    dsimp only [df]
    have h1 : (6311 / 10000 * (1 - 6311 / 10000)) * (7 / 10) ^ 2 ≤
        selSigmoid (x₁ ^ 2) * (1 - selSigmoid (x₁ ^ 2)) * x₁ ^ 2 :=
      mul_le_mul hsdx.1 (pow_le_pow_left₀ (by norm_num) hx₁_mem.1 2) (by norm_num)
        (by nlinarith [hsx_lo, hsx_hi])
    linarith
  have hdy_lo : (-30 / 100 : ℝ) ≤ df x₂ := by
    dsimp only [df]
    have h1 : selSigmoid (x₂ ^ 2) * (1 - selSigmoid (x₂ ^ 2)) * x₂ ^ 2 ≤
        (9939 / 10000 * (1 - 9939 / 10000)) * (242 / 100) ^ 2 :=
      mul_le_mul hsdy.2 (pow_le_pow_left₀ (by linarith) hy_hi 2) (sq_nonneg _) (by norm_num)
    linarith
  have hdy_hi : df x₂ ≤ 15 / 100 := by
    dsimp only [df]
    have h1 : (9972 / 10000 * (1 - 9972 / 10000)) * (226 / 100) ^ 2 ≤
        selSigmoid (x₂ ^ 2) * (1 - selSigmoid (x₂ ^ 2)) * x₂ ^ 2 :=
      mul_le_mul hsdy.1 (pow_le_pow_left₀ (by norm_num) hy_lo 2) (by norm_num)
        (by nlinarith [hsy_lo, hsy_hi])
    linarith
  have hlu : |df x₁ * df x₂| < 1 / 2 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hlv : (1 + 8 * g x₁) * (1 + 8 * g x₂) < -3 / 2 := by
    dsimp only [g]; nlinarith
  exact ⟨x₁, x₂, hx₁_gt, hx₁_lt, rfl, hff, hlu, hlv⟩

/-- **Unified `M49` Concrete Witness (`CONCRETE_INSTANCE`)**:
Bundles the 2D balanced-attracting period-2 cycle (`p = 3, r = 1, η = 11/2`), the 2D transverse
symmetry-breaking saddle (`p = 10, r = 1, η = 8`), unbalanced hyperbola EoS lowering
(`p = 3, r = 1, η = 4`: balanced stable, unbalanced `α* = 2, w* = log 3 / 2` unstable!), and the
anti-balanced trap (`p = 3, r = 1, η = 1, (1, -1) → (0, 0)`). -/
theorem m49_factored_unbalanced_eos_witness :
    (∃ αs α₁ : ℝ, αs < α₁ ∧ (factoredDupGDStep 3 1 (11 / 2))^[2] (αs, αs) = (αs, αs) ∧
      factoredDupGDStep 3 1 (11 / 2) (αs, αs) = (α₁, α₁)) ∧
    (∃ x₁ x₂ : ℝ, 7 / 10 < x₁ ∧ x₁ < 73 / 100 ∧
      factoredBalStep 10 1 8 x₁ = x₂ ∧ factoredBalStep 10 1 8 x₂ = x₁ ∧
      (1 + 8 * (selSigmoid (x₁ ^ 2) - 10 / 11)) *
        (1 + 8 * (selSigmoid (x₂ ^ 2) - 10 / 11)) < -3 / 2) ∧
    (let ηc := fun c : ℝ =>
      2 / (Real.sqrt (c ^ 2 + 4 * Real.log 3 ^ 2) * ((3 / 4 : ℝ) * (1 - 3 / 4)))
     (4 : ℝ) < ηc 0 ∧ ηc (4 - Real.log 3 ^ 2 / 4) < 4) ∧
    (Tendsto (fun t => (factoredDupGDStep 3 1 1)^[t] (1, -1)) atTop (𝓝 (0, 0)) ∧
     ∀ t, dupLogitCE 3 1 0 ≤
       dupLogitCE 3 1 (((factoredDupGDStep 3 1 1)^[t] (1, -1)).1 *
         ((factoredDupGDStep 3 1 1)^[t] (1, -1)).2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨αs, α₁, _, hlt, h2, h1, _, _, _⟩ := m49_factored_2d_period2_attractor
    exact ⟨αs, α₁, hlt, h2, h1⟩
  · obtain ⟨x₁, x₂, hlo, hhi, hf1, hf2, _, hlv⟩ := m49_factored_transverse_symmetry_breaking_witness
    exact ⟨x₁, x₂, hlo, hhi, hf1, hf2, hlv⟩
  · have hlog3_lo : (109 / 100 : ℝ) < Real.log 3 := by
      have h1 : Real.exp (109 / 100 : ℝ) < 3 := by
        have : Real.exp (109 / 100 : ℝ) = Real.exp 1 * Real.exp (9 / 100 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [this]
        have h2 := Real.exp_bound (x := (9 / 100 : ℝ)) (by norm_num) (n := 4) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
        norm_num at h2
        have h_e1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h_e2 : Real.exp (9 / 100 : ℝ) < 110 / 100 := by linarith [(abs_le.mp h2).2]
        calc Real.exp 1 * Real.exp (9 / 100 : ℝ)
            < (272 / 100) * (110 / 100) := mul_lt_mul'' h_e1 h_e2 (Real.exp_pos _).le (Real.exp_pos _).le
          _ < 3 := by norm_num
      have := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have hlog3_hi : Real.log 3 < (110 / 100 : ℝ) := by
      have h1 : (3 : ℝ) < Real.exp (110 / 100 : ℝ) := by
        have : Real.exp (110 / 100 : ℝ) = Real.exp 1 * Real.exp (10 / 100 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [this]
        have h2 := Real.exp_bound (x := (10 / 100 : ℝ)) (by norm_num) (n := 4) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h2
        norm_num at h2
        have h_e1 : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h_e2 : (1105 / 1000 : ℝ) < Real.exp (10 / 100 : ℝ) := by linarith [(abs_le.mp h2).1]
        calc (3 : ℝ) < (2718 / 1000) * (1105 / 1000) := by norm_num
          _ < Real.exp 1 * Real.exp (10 / 100 : ℝ) := mul_lt_mul'' h_e1 h_e2 (by norm_num) (by norm_num)
      have := Real.log_lt_log (by norm_num) h1; rwa [Real.log_exp] at this
    dsimp only
    constructor
    · rw [show Real.sqrt (0 ^ 2 + 4 * Real.log 3 ^ 2) = 2 * Real.log 3 by
        rw [show 0 ^ 2 + 4 * Real.log 3 ^ 2 = (2 * Real.log 3) ^ 2 by ring]
        exact Real.sqrt_sq (by linarith)]
      rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [show (4 - Real.log 3 ^ 2 / 4) ^ 2 + 4 * Real.log 3 ^ 2 =
          (4 + Real.log 3 ^ 2 / 4) ^ 2 by ring,
        Real.sqrt_sq (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
  · have h := factoredDup_antibalanced_trap (p := 3) (r := 1) (η := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) 1
    exact ⟨h.2.1, h.2.2.1⟩

end TheoryLab.NNSubRiemannian.M49FactoredUnbalanced
