import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# O43 (`O-6` | Level-2 Deepening): Euler–Maruyama OU Variance Bias, Double-Well Kramers/Metropolis
# Detailed-Balance Barrier Bounds & Heavy-Tailed Gradient Clipping Stabilization

Deepens the **Level-2 SDE / Fokker–Planck & Continuous-vs-Discrete Stochastic Dynamics (`O-6`)**
frontier (**202nd Lean file in `TheoryLab`!**), building three genuinely distinct quantitative
bridges between continuous-time stochastic differential equations and discrete optimization:

1. **`euler_maruyama_ou_exact_moments_and_bias`**:
   - Exact discrete Euler–Maruyama moments for the Ornstein–Uhlenbeck SDE
     `dX_t = -λ X_t dt + σ dW_t`: `m_{k+1} = (1 - η λ) m_k` and
     `v_{k+1} = (1 - η λ)² v_k + η σ²`, alongside the continuous OU variance ODE
     `v_OU'(t) = -2 λ v_OU(t) + σ²` verified via `HasDerivAt`.
   - Complete stability characterization (`∀ w₀, v_k → v_∞ ↔ η λ < 2`), exact steady-state
     variance `v_∞ = σ² / (λ (2 - η λ))`, boundary linear divergence at `η λ = 2`, and
     supercritical blow-up for `η λ > 2`.
   - Exact discretization excess `σ² η / (2 (2 - η λ))`, exact relative bias
     `η λ / (2 - η λ)` (`→ 0` as `η → 0⁺`, `≥ 1 ↔ η λ ≥ 1`, `→ +∞` as `η λ → 2⁻`).
   - Uniform finite-time `O(η)` weak discretization error for both mean and variance over all
     `k : ℕ` whenever `0 < η λ ≤ 1`.

2. **`kramers_double_well_gibbs_and_detailed_balance`**:
   - Exact 1D double-well `V(x) = (x² - 1)² / 4` (`HasDerivAt` 1st & 2nd derivatives, global
     minima `±1` with `V = 0, V'' = 2`, saddle `0` with `V = 1/4, V'' = -1`, barrier `ΔV = 1/4`,
     and Boltzmann–Gibbs ratio `p(±1) / p(0) = exp(1 / (4 T))`).
   - General finite-state Metropolis–Hastings kernel `mhStep π Q` (arbitrary proposal `Q`,
     not restricted to symmetric): exact nonnegativity, row-stochasticity, detailed balance
     `π(x) P(x, y) = π(y) P(y, x)`, stationarity `∑_x π(x) P(x, y) = π(y)`, and symmetric-proposal
     Boltzmann specialization `min 1 (exp(-(E y - E x) / T))`.
   - Exact reversible bottleneck conductance `Φ(S) = Q_flow(S, Sᶜ) / π(S)` Arrhenius bound
     `Φ(S) ≤ Q_cross · exp(-ΔV / T)`, quasi-stationary sub-Markov escape probability bound
     `P(τ_{Sᶜ} ≤ t) = 1 - p_stay(t) ≤ t · Φ(S)`, quantile escape-time lower bound
     `t ≥ (η / Q_cross) · exp(ΔV / T)`, and truncated expected hitting-time lower bound
     `∑_{t < ⌊1/Φ⌋} p_stay(t) ≥ 1 / (2 Φ) ≥ exp(ΔV / T) / (2 Q_cross)`.

3. **`heavy_tail_clipping_bias_variance_stabilization`**:
   - General finite-support discrete clipping `scalarClip C x = max (-C) (min C x)` giving
     `Var(clip_C g) ≤ C²` and `|𝔼[clip_C g] - 𝔼[g]| ≤ 𝔼[|g| · 1_{|g| > C}]`.
   - Exact continuous Pareto(`α`) density `α x^{-(α+1)}` on `[1, ∞)` via FTC on `[1, R]` and
     `R → ∞` limits: normalization `→ 1`, exact truncated `q`-th moments (`α log R` at `q = α`),
     sharp `iff` (`∃ L, M_q(R) → L ↔ q < α`), and infinite-variance regime `1 < α ≤ 2`
     (finite mean `α / (α - 1)`, diverging variance `→ +∞`).
   - Exact clipped Pareto mean, bias `C^{1-α}/(α-1) ≤ 𝔼[X 1_{X > C}]`, clipped 2nd moment
     (finite for ALL `α > 1` incl. `1 < α ≤ 2`, with `Var_C ≤ M2_C ≤ C²` and tight `O(C^{2-α})`),
     unique global `N = 1` MSE minimizer `C = μ = α/(α-1)`, and unique global `N`-batch proxy
     minimizer `C*(N) = (N / (α - 1))^{1/α}` (`∝ N^{1/α}` batch-scaling law!).

4. **`sde_kramers_heavytail_o43_witness`**:
   - Concrete OU `η λ = 1` exact `2×` variance doubling (`1 → 2`) vs `η λ = 1/2` (`4/3`) and
     `η λ = 2` divergence; double-well `T = 1/8` ratio `e² > 7` & 3-state symmetric Metropolis
     chain with `Φ({0}) = ½ e⁻²` and Arrhenius expected escape `> 7`; Pareto `α = 3/2` clipped
     at `C = 4` (`μ_C = 2, bias = 1 ≤ 3/2, M2_C = 5 ≤ 16`) with `C*(1) = 2^{2/3}` strictly beating
     `C = 1` and `C = 4`, and `C*(8) = 4 C*(1)`.
-/

open BigOperators Filter MeasureTheory intervalIntegral
open scoped Topology

namespace TheoryLab.NNSubRiemannian.O43

noncomputable section

/-! ### Part 1: Euler–Maruyama OU Exact Moments, Stability, Bias & `O(η)` Weak Error -/

def emMean (lam η m0 : ℝ) (k : ℕ) : ℝ :=
  (1 - η * lam) ^ k * m0

def emVar (lam σ η v0 : ℝ) : ℕ → ℝ
  | 0 => v0
  | k + 1 => (1 - η * lam) ^ 2 * emVar lam σ η v0 k + η * σ ^ 2

def vInfEM (lam σ η : ℝ) : ℝ :=
  σ ^ 2 / (lam * (2 - η * lam))

def vGibbs (lam σ : ℝ) : ℝ :=
  σ ^ 2 / (2 * lam)

def emRelBias (lam η : ℝ) : ℝ :=
  (η * lam) / (2 - η * lam)

def ouMean (lam m0 t : ℝ) : ℝ :=
  Real.exp (-lam * t) * m0

def ouVar (lam σ v0 t : ℝ) : ℝ :=
  vGibbs lam σ + Real.exp (-2 * lam * t) * (v0 - vGibbs lam σ)

private lemma emVar_fixed_point {lam σ η : ℝ} (hlam : lam ≠ 0) (h2 : 2 - η * lam ≠ 0) :
    (1 - η * lam) ^ 2 * vInfEM lam σ η + η * σ ^ 2 = vInfEM lam σ η := by
  unfold vInfEM
  field_simp [hlam, h2]
  ring

private lemma emVar_closed_form {lam σ η v0 : ℝ} (hlam : lam ≠ 0) (h2 : 2 - η * lam ≠ 0) (k : ℕ) :
    emVar lam σ η v0 k = vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (v0 - vInfEM lam σ η) := by
  induction k with
  | zero => simp [emVar]
  | succ k ih =>
    simp only [emVar, ih, pow_succ]
    have hfp := emVar_fixed_point (σ := σ) hlam h2
    linarith

private lemma exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · let g : ℝ → ℝ := fun u => u ^ 2 / 2 + 1 - u - Real.exp (-u)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (u - 1 + Real.exp (-u)) u := by
      intro u
      have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) u u := by
        have := (hasDerivAt_pow 2 u).div_const 2
        convert this using 1; ring
      have h2 : HasDerivAt (fun u : ℝ => u) 1 u := hasDerivAt_id u
      have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
        have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
        convert this using 1; ring
      have h4 := ((h1.add_const 1).sub h2).sub h3
      convert h4 using 1; ring
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
        fun u _ => ?_
      rw [(hg_deriv u).deriv]
      linarith [Real.add_one_le_exp (-u)]
    have h0 : g 0 ≤ g x := hg_mono (Set.left_mem_Ici) hx hx
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add,
      sub_zero, neg_zero, Real.exp_zero, sub_self] at h0
    linarith

private lemma pow_sub_pow_le {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (hx : x ≤ 1) (k : ℕ) :
    0 ≤ x ^ k - y ^ k ∧ x ^ k - y ^ k ≤ (k : ℝ) * (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx_nn : 0 ≤ x := le_trans hy hxy
    have hyk_le : y ^ k ≤ 1 := pow_le_one₀ hy (le_trans hxy hx)
    have hdecomp : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [hdecomp]
    constructor
    · nlinarith [ih.1, pow_nonneg hy k]
    · push_cast
      nlinarith [ih.2, ih.1, hyk_le, hx, hx_nn]

private lemma tendsto_rpow_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ => x ^ y) atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M => ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Real.exp (M / y)))] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxe : Real.exp (M / y) ≤ x := le_trans (le_max_right _ _) hx
  have hlog : M / y ≤ Real.log x := by
    calc M / y = Real.log (Real.exp (M / y)) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hxe
  have hmul : M ≤ y * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlog hy.le
    rwa [mul_div_cancel₀ M hy.ne'] at this
  calc M ≤ M + 1 := by linarith
    _ ≤ Real.exp M := Real.add_one_le_exp M
    _ ≤ Real.exp (y * Real.log x) := Real.exp_le_exp.mpr hmul
    _ = x ^ y := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]

private lemma tendsto_rpow_neg_atTop_local {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ => x ^ (-y)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_local hy)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_neg hx y).symm

private lemma tendsto_log_atTop_local :
    Tendsto Real.log atTop atTop := by
  refine Filter.tendsto_atTop.mpr fun M => ?_
  filter_upwards [Filter.eventually_ge_atTop (Real.exp M)] with x hx
  calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos M) hx

private lemma tendsto_geom_zero_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1

/-- **Theorem 1 (`O-6`)**: Exact Euler–Maruyama OU moments, continuous OU ODEs, stability `iff`,
steady-state discretization bias & limits, and uniform finite-time `O(η)` weak error. -/
theorem euler_maruyama_ou_exact_moments_and_bias
    {lam σ v0 m0 : ℝ} (hlam : 0 < lam) (hσ : 0 < σ) :
    (∀ η, emMean lam η m0 0 = m0 ∧
        ∀ k, emMean lam η m0 (k + 1) = (1 - η * lam) * emMean lam η m0 k) ∧
    (∀ t, HasDerivAt (ouMean lam m0) (-lam * ouMean lam m0 t) t) ∧
    (∀ t, HasDerivAt (ouVar lam σ v0) (-2 * lam * ouVar lam σ v0 t + σ ^ 2) t) ∧
    (∀ η, η * lam ≠ 2 →
        (1 - η * lam) ^ 2 * vInfEM lam σ η + η * σ ^ 2 = vInfEM lam σ η ∧
        ∀ k, emVar lam σ η v0 k =
          vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (v0 - vInfEM lam σ η)) ∧
    (∀ η, 0 < η →
        (|(1 - η * lam) ^ 2| < 1 ↔ η * lam < 2) ∧
        ((∀ w0, Tendsto (emVar lam σ η w0) atTop (𝓝 (vInfEM lam σ η))) ↔ η * lam < 2)) ∧
    (∀ η, 0 < η → η * lam = 2 →
        (∀ k, emVar lam σ η v0 k = v0 + (k : ℝ) * (η * σ ^ 2)) ∧
        Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 2 < η * lam → 0 ≤ v0 → Tendsto (emVar lam σ η v0) atTop atTop) ∧
    (∀ η, 0 < η → η * lam < 2 →
        vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) ∧
        0 < vInfEM lam σ η - vGibbs lam σ ∧
        (vInfEM lam σ η - vGibbs lam σ) / vGibbs lam σ = emRelBias lam η ∧
        (1 ≤ emRelBias lam η ↔ 1 ≤ η * lam)) ∧
    Tendsto (emRelBias lam) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (vInfEM lam σ) (𝓝[>] 0) (𝓝 (vGibbs lam σ)) ∧
    Tendsto (emRelBias lam) (𝓝[<] (2 / lam)) atTop ∧
    Tendsto (vInfEM lam σ) (𝓝[<] (2 / lam)) atTop ∧
    (∀ η, 0 < η → η * lam ≤ 1 →
        emRelBias lam η ≤ η * lam ∧
        vInfEM lam σ η - vGibbs lam σ ≤ (σ ^ 2 / 2) * η ∧
        ∀ k : ℕ,
          |emMean lam η m0 k - ouMean lam m0 (k * η)| ≤
            |m0| * (lam ^ 2 * (k * η) / 2) * η ∧
          |emVar lam σ η v0 k - ouVar lam σ v0 (k * η)| ≤
            (σ ^ 2 / 2 + |v0 - vGibbs lam σ| * lam ^ 2 * (k * η)) * η) := by
  have hlam_ne : lam ≠ 0 := hlam.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro η
    refine ⟨by simp [emMean], fun k => by simp [emMean, pow_succ]; ring⟩
  · intro t
    have hlin : HasDerivAt (fun u : ℝ => -lam * u) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have hexp := (Real.hasDerivAt_exp (-lam * t)).comp t hlin
    convert hexp.mul_const m0 using 1
    simp only [ouMean]; ring
  · intro t
    have hlin : HasDerivAt (fun u : ℝ => -2 * lam * u) (-2 * lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 * lam)
    have hexp := (Real.hasDerivAt_exp (-2 * lam * t)).comp t hlin
    have h := (hexp.mul_const (v0 - vGibbs lam σ)).const_add (vGibbs lam σ)
    convert h using 1
    simp only [ouVar, vGibbs]
    field_simp [hlam_ne]; ring
  · intro η hne
    have h2 : 2 - η * lam ≠ 0 := sub_ne_zero.mpr hne.symm
    exact ⟨emVar_fixed_point hlam_ne h2, emVar_closed_form hlam_ne h2⟩
  · intro η hη
    have hprod_pos : 0 < η * lam := mul_pos hη hlam
    have hsq_iff : |(1 - η * lam) ^ 2| < 1 ↔ η * lam < 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    refine ⟨hsq_iff, ?_⟩
    constructor
    · intro hconv
      by_contra hge
      push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hval : ∀ k, emVar lam σ η 0 k = (k : ℝ) * (η * σ ^ 2) := by
          intro k
          induction k with
          | zero => simp [emVar]
          | succ k ih =>
            simp only [emVar, ih, heq.symm]
            push_cast; ring
        have htend_inf : Tendsto (emVar lam σ η 0) atTop atTop := by
          have hc : 0 < η * σ ^ 2 := mul_pos hη (sq_pos_of_pos hσ)
          have hnat : Tendsto (fun k : ℕ => (k : ℝ) * (η * σ ^ 2)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_const hc
          exact hnat.congr fun k => (hval k).symm
        exact not_tendsto_nhds_of_tendsto_atTop htend_inf _ (hconv 0)
      · have h2 : 2 - η * lam ≠ 0 := by linarith
        have hvneg : vInfEM lam σ η < 0 := by
          unfold vInfEM
          exact div_neg_of_pos_of_neg (sq_pos_of_pos hσ) (mul_neg_of_pos_of_neg hlam (by linarith))
        have hbase : 1 < (1 - η * lam) ^ 2 := by nlinarith
        have hdiff : 0 < 0 - vInfEM lam σ η := by linarith
        have htend_inf : Tendsto (emVar lam σ η 0) atTop atTop := by
          have hcf : ∀ k, emVar lam σ η 0 k =
              vInfEM lam σ η + ((1 - η * lam) ^ 2) ^ k * (0 - vInfEM lam σ η) :=
            emVar_closed_form hlam_ne h2
          have hpow := (tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const hdiff
          have hadd := Filter.tendsto_atTop_add_const_left atTop (vInfEM lam σ η) hpow
          exact hadd.congr fun k => (hcf k).symm
        exact not_tendsto_nhds_of_tendsto_atTop htend_inf _ (hconv 0)
    · intro hlt w0
      have h2 : 2 - η * lam ≠ 0 := by linarith
      have hr0 : 0 ≤ (1 - η * lam) ^ 2 := sq_nonneg _
      have hr1 : (1 - η * lam) ^ 2 < 1 := by nlinarith
      have hpow : Tendsto (fun k : ℕ => ((1 - η * lam) ^ 2) ^ k) atTop (𝓝 0) :=
        tendsto_geom_zero_of_lt_one hr0 hr1
      have hlim := (hpow.mul_const (w0 - vInfEM lam σ η)).const_add (vInfEM lam σ η)
      simp only [zero_mul, add_zero] at hlim
      exact hlim.congr fun k => (emVar_closed_form hlam_ne h2 k).symm
  · intro η hη heq
    have hval : ∀ k, emVar lam σ η v0 k = v0 + (k : ℝ) * (η * σ ^ 2) := by
      intro k
      induction k with
      | zero => simp [emVar]
      | succ k ih =>
        simp only [emVar, ih, heq]
        push_cast; ring
    refine ⟨hval, ?_⟩
    have hc : 0 < η * σ ^ 2 := mul_pos hη (sq_pos_of_pos hσ)
    have hnat : Tendsto (fun k : ℕ => v0 + (k : ℝ) * (η * σ ^ 2)) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop v0
        (tendsto_natCast_atTop_atTop.atTop_mul_const hc)
    exact hnat.congr fun k => (hval k).symm
  · intro η hgt hv0
    have h2 : 2 - η * lam ≠ 0 := by linarith
    have hvneg : vInfEM lam σ η < 0 := by
      unfold vInfEM
      exact div_neg_of_pos_of_neg (sq_pos_of_pos hσ) (mul_neg_of_pos_of_neg hlam (by linarith))
    have hbase : 1 < (1 - η * lam) ^ 2 := by nlinarith
    have hdiff : 0 < v0 - vInfEM lam σ η := by linarith
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt hbase).atTop_mul_const hdiff
    have hadd := Filter.tendsto_atTop_add_const_left atTop (vInfEM lam σ η) hpow
    exact hadd.congr fun k => (emVar_closed_form hlam_ne h2 k).symm
  · intro η hη hlt
    have h2_pos : 0 < 2 - η * lam := by linarith
    have hdiff : vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) := by
      unfold vInfEM vGibbs
      have h2' : 2 - lam * η ≠ 0 := by linarith
      field_simp [hlam_ne, h2_pos.ne', h2']
      ring
    refine ⟨hdiff, ?_, ?_, ?_⟩
    · rw [hdiff]; positivity
    · rw [hdiff]; unfold vGibbs emRelBias
      field_simp [hlam_ne, h2_pos.ne', hσ.ne']
    · unfold emRelBias
      rw [one_le_div h2_pos]
      constructor <;> intro h <;> linarith
  · have hc : ContinuousAt (emRelBias lam) 0 := by
      unfold emRelBias
      exact (continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by norm_num)
    simpa [emRelBias] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hc : ContinuousAt (vInfEM lam σ) 0 := by
      unfold vInfEM
      exact continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
        (by norm_num; exact hlam_ne)
    have hval : vInfEM lam σ 0 = vGibbs lam σ := by
      unfold vInfEM vGibbs; ring
    rw [← hval]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · refine Filter.tendsto_atTop.mpr fun M => ?_
    let M' : ℝ := max M 0
    have hM' : 0 ≤ M' := le_max_right M 0
    have hδ : 0 < 2 / (lam * (M' + 1)) := by positivity
    have hev : ∀ᶠ η in 𝓝[<] (2 / lam), η ∈ Set.Ioo (2 / lam - 2 / (lam * (M' + 1))) (2 / lam) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith : 2 / lam - 2 / (lam * (M' + 1)) < 2 / lam)]
        with η hη
      exact hη
    filter_upwards [hev] with η ⟨hlo, hhi⟩
    have h2_pos : 0 < 2 - η * lam := by
      have := mul_lt_mul_of_pos_right hhi hlam
      rw [div_mul_cancel₀ 2 hlam_ne] at this; linarith
    have h2_lt : 2 - η * lam < 2 / (M' + 1) := by
      have := mul_lt_mul_of_pos_right hlo hlam
      have hcalc : (2 / lam - 2 / (lam * (M' + 1))) * lam = 2 - 2 / (M' + 1) := by
        field_simp [hlam_ne, (by linarith : M' + 1 ≠ 0)]
      linarith
    have hquot : M' + 1 < 2 / (2 - η * lam) := by
      rw [lt_div_iff₀ h2_pos]
      have := (lt_div_iff₀ (by linarith : 0 < M' + 1)).mp h2_lt
      linarith
    have heq : emRelBias lam η = 2 / (2 - η * lam) - 1 := by
      unfold emRelBias; field_simp [h2_pos.ne']; ring
    linarith [le_max_left M 0]
  · refine Filter.tendsto_atTop.mpr fun M => ?_
    let M' : ℝ := max M 0
    have hM' : 0 ≤ M' := le_max_right M 0
    have hden_pos : 0 < lam * (M' + 1) := by positivity
    have hδ : 0 < σ ^ 2 / (lam ^ 2 * (M' + 1)) := by positivity
    have hev : ∀ᶠ η in 𝓝[<] (2 / lam), η ∈ Set.Ioo (2 / lam - σ ^ 2 / (lam ^ 2 * (M' + 1))) (2 / lam) := by
      filter_upwards [Ioo_mem_nhdsLT (by linarith : 2 / lam - σ ^ 2 / (lam ^ 2 * (M' + 1)) < 2 / lam)]
        with η hη
      exact hη
    filter_upwards [hev] with η ⟨hlo, hhi⟩
    have h2_pos : 0 < 2 - η * lam := by
      have := mul_lt_mul_of_pos_right hhi hlam
      rw [div_mul_cancel₀ 2 hlam_ne] at this; linarith
    have h2_lt : 2 - η * lam < σ ^ 2 / (lam * (M' + 1)) := by
      have := mul_lt_mul_of_pos_right hlo hlam
      have hcalc : (2 / lam - σ ^ 2 / (lam ^ 2 * (M' + 1))) * lam =
          2 - σ ^ 2 / (lam * (M' + 1)) := by
        field_simp [hlam_ne, (by linarith : M' + 1 ≠ 0)]
      linarith
    have hlt : M' + 1 < vInfEM lam σ η := by
      unfold vInfEM
      rw [lt_div_iff₀ (mul_pos hlam h2_pos)]
      have := (lt_div_iff₀ hden_pos).mp h2_lt
      nlinarith
    linarith [le_max_left M 0]
  · intro η hη hle1
    have hprod_pos : 0 < η * lam := mul_pos hη hlam
    have h2_ge1 : 1 ≤ 2 - η * lam := by linarith
    have h2_pos : 0 < 2 - η * lam := by linarith
    have hrel_le : emRelBias lam η ≤ η * lam := by
      unfold emRelBias
      exact div_le_self hprod_pos.le h2_ge1
    have hdiff_le : vInfEM lam σ η - vGibbs lam σ ≤ (σ ^ 2 / 2) * η := by
      have hdiff : vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) := by
        unfold vInfEM vGibbs; have h2' : 2 - lam * η ≠ 0 := by linarith
        field_simp [hlam_ne, h2_pos.ne', h2']; ring
      rw [hdiff]
      have hden : 2 ≤ 2 * (2 - η * lam) := by linarith
      calc σ ^ 2 * η / (2 * (2 - η * lam)) ≤ σ ^ 2 * η / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = (σ ^ 2 / 2) * η := by ring
    refine ⟨hrel_le, hdiff_le, fun k => ?_⟩
    have hr_nn : 0 ≤ 1 - η * lam := by linarith
    have ha_le1 : Real.exp (-(η * lam)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hstep := exp_neg_sub_one_sub_le hprod_pos.le
    have hpow1 := pow_sub_pow_le hr_nn (by linarith [hstep.1]) ha_le1 k
    have hexp_k : (Real.exp (-(η * lam))) ^ k = Real.exp (-lam * ((k : ℝ) * η)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    constructor
    · have hmeq : emMean lam η m0 k - ouMean lam m0 ((k : ℝ) * η) =
          ((1 - η * lam) ^ k - Real.exp (-lam * ((k : ℝ) * η))) * m0 := by
        unfold emMean ouMean; ring
      rw [hmeq, abs_mul, abs_sub_comm, hexp_k.symm, abs_of_nonneg hpow1.1]
      have hbd : (Real.exp (-(η * lam))) ^ k - (1 - η * lam) ^ k ≤
          (lam ^ 2 * ((k : ℝ) * η) / 2) * η := by
        calc (Real.exp (-(η * lam))) ^ k - (1 - η * lam) ^ k
            ≤ (k : ℝ) * (Real.exp (-(η * lam)) - (1 - η * lam)) := hpow1.2
          _ ≤ (k : ℝ) * ((η * lam) ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hstep.2 (Nat.cast_nonneg k)
          _ = (lam ^ 2 * ((k : ℝ) * η) / 2) * η := by ring
      nlinarith [abs_nonneg m0]
    · have hr2_nn : 0 ≤ (1 - η * lam) ^ 2 := sq_nonneg _
      have ha2_le1 : (Real.exp (-(η * lam))) ^ 2 ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le ha_le1
      have hstep2_le : (Real.exp (-(η * lam))) ^ 2 - (1 - η * lam) ^ 2 ≤ (η * lam) ^ 2 := by
        have hfac : (Real.exp (-(η * lam))) ^ 2 - (1 - η * lam) ^ 2 =
            (Real.exp (-(η * lam)) + (1 - η * lam)) *
              (Real.exp (-(η * lam)) - (1 - η * lam)) := by ring
        rw [hfac]
        nlinarith [hstep.1, hstep.2, ha_le1, hprod_pos]
      have hpow2 := pow_sub_pow_le hr2_nn (by nlinarith [hstep.1, hr_nn]) ha2_le1 k
      have hexp_2k : ((Real.exp (-(η * lam))) ^ 2) ^ k = Real.exp (-2 * lam * ((k : ℝ) * η)) := by
        rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hv_eq : emVar lam σ η v0 k - ouVar lam σ v0 ((k : ℝ) * η) =
          (vInfEM lam σ η - vGibbs lam σ) * (1 - ((1 - η * lam) ^ 2) ^ k) +
          (v0 - vGibbs lam σ) * (((1 - η * lam) ^ 2) ^ k - Real.exp (-2 * lam * ((k : ℝ) * η))) := by
        rw [emVar_closed_form hlam_ne h2_pos.ne' k]; unfold ouVar; ring
      have hdiff_nn : 0 ≤ vInfEM lam σ η - vGibbs lam σ := by
        have hdiff : vInfEM lam σ η - vGibbs lam σ = σ ^ 2 * η / (2 * (2 - η * lam)) := by
          unfold vInfEM vGibbs
          have h2' : 2 - lam * η ≠ 0 := by linarith
          field_simp [hlam_ne, h2_pos.ne', h2']; ring
        rw [hdiff]; positivity
      have hr2k_le1 : ((1 - η * lam) ^ 2) ^ k ≤ 1 :=
        pow_le_one₀ hr2_nn (by nlinarith)
      have hterm1 : |(vInfEM lam σ η - vGibbs lam σ) * (1 - ((1 - η * lam) ^ 2) ^ k)| ≤
          (σ ^ 2 / 2) * η := by
        rw [abs_of_nonneg (mul_nonneg hdiff_nn (by linarith))]
        calc (vInfEM lam σ η - vGibbs lam σ) * (1 - ((1 - η * lam) ^ 2) ^ k)
            ≤ (vInfEM lam σ η - vGibbs lam σ) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hr2_nn k]) hdiff_nn
          _ = vInfEM lam σ η - vGibbs lam σ := mul_one _
          _ ≤ (σ ^ 2 / 2) * η := hdiff_le
      have hterm2 : |(v0 - vGibbs lam σ) *
          (((1 - η * lam) ^ 2) ^ k - Real.exp (-2 * lam * ((k : ℝ) * η)))| ≤
          |v0 - vGibbs lam σ| * (lam ^ 2 * ((k : ℝ) * η) * η) := by
        rw [abs_mul, abs_sub_comm (((1 - η * lam) ^ 2) ^ k), hexp_2k.symm, abs_of_nonneg hpow2.1]
        have hbd : ((Real.exp (-(η * lam))) ^ 2) ^ k - ((1 - η * lam) ^ 2) ^ k ≤
            lam ^ 2 * ((k : ℝ) * η) * η := by
          calc ((Real.exp (-(η * lam))) ^ 2) ^ k - ((1 - η * lam) ^ 2) ^ k
              ≤ (k : ℝ) * ((Real.exp (-(η * lam))) ^ 2 - (1 - η * lam) ^ 2) := hpow2.2
            _ ≤ (k : ℝ) * (η * lam) ^ 2 := mul_le_mul_of_nonneg_left hstep2_le (Nat.cast_nonneg k)
            _ = lam ^ 2 * ((k : ℝ) * η) * η := by ring
        exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      calc |emVar lam σ η v0 k - ouVar lam σ v0 ((k : ℝ) * η)|
          ≤ |(vInfEM lam σ η - vGibbs lam σ) * (1 - ((1 - η * lam) ^ 2) ^ k)| +
            |(v0 - vGibbs lam σ) *
              (((1 - η * lam) ^ 2) ^ k - Real.exp (-2 * lam * ((k : ℝ) * η)))| := by
            rw [hv_eq]; exact abs_add_le _ _
        _ ≤ (σ ^ 2 / 2) * η + |v0 - vGibbs lam σ| * (lam ^ 2 * ((k : ℝ) * η) * η) :=
            add_le_add hterm1 hterm2
        _ = (σ ^ 2 / 2 + |v0 - vGibbs lam σ| * lam ^ 2 * ((k : ℝ) * η)) * η := by ring

/-! ### Part 2: Double-Well Kramers Gibbs Ratio, Metropolis–Hastings & Arrhenius Escape Bound -/

def doubleWell (x : ℝ) : ℝ :=
  (x ^ 2 - 1) ^ 2 / 4

def gibbsUnnorm (V : ℝ → ℝ) (T x : ℝ) : ℝ :=
  Real.exp (-V x / T)

def boltzmannDist {n : ℕ} (E : Fin n → ℝ) (T : ℝ) (x : Fin n) : ℝ :=
  Real.exp (-E x / T) / ∑ y : Fin n, Real.exp (-E y / T)

def mhOff {n : ℕ} (π : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n) : ℝ :=
  if Q x y = 0 then 0 else Q x y * min 1 ((π y * Q y x) / (π x * Q x y))

def mhStep {n : ℕ} (π : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n) : ℝ :=
  if x = y then 1 - ∑ z ∈ Finset.univ.erase x, mhOff π Q x z else mhOff π Q x y

def cutFlux {n : ℕ} (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ Sᶜ, π x * P x y

def setMass {n : ℕ} (π : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x ∈ S, π x

def conductance {n : ℕ} (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) : ℝ :=
  cutFlux π P S / setMass π S

def killedWalk {n : ℕ} (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    ℕ → Fin n → ℝ
  | 0 => fun x => if x ∈ S then π x / setMass π S else 0
  | t + 1 => fun y => if y ∈ S then ∑ x ∈ S, killedWalk π P S t x * P x y else 0

def stayProb {n : ℕ} (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (t : ℕ) : ℝ :=
  ∑ x ∈ S, killedWalk π P S t x

private lemma mhOff_detailed_balance {n : ℕ} {π : Fin n → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hπ : ∀ x, 0 < π x) (hQ_nn : ∀ x y, 0 ≤ Q x y) (x y : Fin n) :
    π x * mhOff π Q x y = min (π x * Q x y) (π y * Q y x) := by
  unfold mhOff
  by_cases h0 : Q x y = 0
  · simp only [h0, ↓reduceIte, mul_zero]
    exact (min_eq_left (mul_nonneg (hπ y).le (hQ_nn y x))).symm
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < π x * Q x y :=
      mul_pos (hπ x) (lt_of_le_of_ne (hQ_nn x y) (Ne.symm h0))
    calc π x * (Q x y * min 1 ((π y * Q y x) / (π x * Q x y)))
        = (π x * Q x y) * min 1 ((π y * Q y x) / (π x * Q x y)) := by ring
      _ = min ((π x * Q x y) * 1) ((π x * Q x y) * ((π y * Q y x) / (π x * Q x y))) :=
          mul_min_of_nonneg _ _ hpos.le
      _ = min (π x * Q x y) (π y * Q y x) := by
          rw [mul_one, mul_div_cancel₀ _ hpos.ne']

private lemma sum_range_cast_two (K : ℕ) :
    2 * ∑ t ∈ Finset.range K, (t : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma arrhenius_sum_lb {Φ : ℝ} (hΦ0 : 0 < Φ) (hΦ1 : Φ ≤ 1) :
    let K := Nat.floor Φ⁻¹
    1 / (2 * Φ) ≤ ∑ t ∈ Finset.range K, (1 - (t : ℝ) * Φ) := by
  intro K
  have hinv_ge1 : 1 ≤ Φ⁻¹ := by
    rw [one_le_inv₀ hΦ0]; exact hΦ1
  have hK_ge1_nat : 1 ≤ K := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hinv_ge1)
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1_nat
  have hK_le : (K : ℝ) ≤ Φ⁻¹ := Nat.floor_le (inv_nonneg.mpr hΦ0.le)
  have hK_gt : Φ⁻¹ < (K : ℝ) + 1 := Nat.lt_floor_add_one Φ⁻¹
  have hu_le1 : (K : ℝ) * Φ ≤ 1 := by
    calc (K : ℝ) * Φ ≤ Φ⁻¹ * Φ := mul_le_mul_of_nonneg_right hK_le hΦ0.le
      _ = 1 := inv_mul_cancel₀ hΦ0.ne'
  have hu_gt : 1 < (K : ℝ) * Φ + Φ := by
    have := mul_lt_mul_of_pos_right hK_gt hΦ0
    rw [inv_mul_cancel₀ hΦ0.ne'] at this; linarith
  have hsum : ∑ t ∈ Finset.range K, (1 - (t : ℝ) * Φ) =
      (K : ℝ) - Φ * ((K : ℝ) * ((K : ℝ) - 1) / 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul]
    have hs : ∑ t ∈ Finset.range K, (t : ℝ) = (K : ℝ) * ((K : ℝ) - 1) / 2 := by
      linarith [sum_range_cast_two K]
    rw [hs]; ring
  rw [hsum, div_le_iff₀ (by positivity)]
  set u := (K : ℝ) * Φ
  set δ := 1 - u
  have hδ_nn : 0 ≤ δ := by linarith
  have hδ_lt_Φ : δ < Φ := by linarith
  have hu_ge_Φ : Φ ≤ u := by nlinarith
  have hδ_le_half : δ ≤ 1 / 2 := by linarith
  have halg : ((K : ℝ) - Φ * ((K : ℝ) * ((K : ℝ) - 1) / 2)) * (2 * Φ) =
      1 + Φ * (1 - δ) - δ ^ 2 := by
    have : 2 * Φ * (K : ℝ) = 2 * u := by ring
    nlinarith
  rw [halg]
  nlinarith

/-- **Theorem 2 (`O-6`)**: 1D double-well potential & Gibbs ratio, general finite-state
Metropolis–Hastings detailed balance & stationarity, Arrhenius bottleneck conductance bound,
and quasi-stationary escape-probability / expected hitting-time lower bounds. -/
theorem kramers_double_well_gibbs_and_detailed_balance
    {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T)
    (hQ_nn : ∀ x y, 0 ≤ Q x y)
    (hQ_row : ∀ x, ∑ y : Fin n, Q x y = 1)
    (S : Finset (Fin n)) (x0 : Fin n) (hx0 : x0 ∈ S)
    {Emin Eb : ℝ} (hEmin : E x0 ≤ Emin) :
    -- (1) 1D double-well calculus & Boltzmann–Gibbs ratio
    (∀ x : ℝ, HasDerivAt doubleWell (x ^ 3 - x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun u : ℝ => u ^ 3 - u) (3 * x ^ 2 - 1) x) ∧
    (∀ x : ℝ, x ^ 3 - x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ x, 0 ≤ doubleWell x ∧ (doubleWell x = 0 ↔ x = 1 ∨ x = -1)) ∧
    doubleWell 0 = 1 / 4 ∧
    (3 * (1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (-1 : ℝ) ^ 2 - 1 = 2 ∧ 3 * (0 : ℝ) ^ 2 - 1 = -1) ∧
    gibbsUnnorm doubleWell T 1 / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    gibbsUnnorm doubleWell T (-1) / gibbsUnnorm doubleWell T 0 = Real.exp (1 / (4 * T)) ∧
    -- (2) General finite-state Metropolis–Hastings detailed balance & stationarity
    (let π := boltzmannDist E T
     let P := mhStep π Q
     (∀ x, 0 < π x) ∧
     ∑ x : Fin n, π x = 1 ∧
     (∀ x y, 0 ≤ P x y) ∧
     (∀ x, ∑ y : Fin n, P x y = 1) ∧
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin n, π x * P x y = π y) ∧
     -- (3) Symmetric-proposal Metropolis rule & Arrhenius bottleneck/escape-time bounds
     (∀ (hQ_sym : ∀ x y, Q x y = Q y x),
       (∀ x y, x ≠ y → Q x y ≠ 0 →
         P x y = Q x y * min 1 (Real.exp (-(E y - E x) / T))) ∧
       (∀ (hBar : ∀ x ∈ S, ∀ y ∈ Sᶜ, 0 < Q x y → Eb ≤ max (E x) (E y)),
         let Qcross := ∑ x ∈ S, ∑ y ∈ Sᶜ, Q x y
         cutFlux π P S = cutFlux π P Sᶜ ∧
         0 ≤ conductance π P S ∧
         conductance π P S ≤ 1 ∧
         conductance π P S ≤ Qcross * Real.exp (-(Eb - Emin) / T) ∧
         stayProb π P S 0 = 1 ∧
         (∀ t : ℕ, 1 - (t : ℝ) * conductance π P S ≤ stayProb π P S t) ∧
         (∀ t η, η ≤ 1 - stayProb π P S t → 0 < Qcross →
           η * Real.exp ((Eb - Emin) / T) / Qcross ≤ (t : ℝ)) ∧
         (0 < conductance π P S → 0 < Qcross →
           let K := Nat.floor (conductance π P S)⁻¹
           Real.exp ((Eb - Emin) / T) / (2 * Qcross) ≤
             ∑ t ∈ Finset.range K, stayProb π P S t)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const 1
    have h2 := (h1.pow 2).div_const 4
    convert h2 using 1; ring
  · intro x
    have h := (hasDerivAt_pow 3 x).sub (hasDerivAt_id x)
    convert h using 1
  · intro x
    constructor
    · intro h
      have hfac : x * (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | h1'
        · exact Or.inl h0
        · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> ring
  · intro x
    unfold doubleWell
    refine ⟨by positivity, ?_⟩
    constructor
    · intro h
      have h1 : x ^ 2 - 1 = 0 := by nlinarith
      have hfac : (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ha | hb
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> ring
  · unfold doubleWell; ring
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · unfold gibbsUnnorm doubleWell
    rw [← Real.exp_sub]; congr 1; field_simp [hT.ne']; ring
  · unfold gibbsUnnorm doubleWell
    rw [← Real.exp_sub]; congr 1; field_simp [hT.ne']; ring
  · dsimp only
    set Z : ℝ := ∑ y : Fin n, Real.exp (-E y / T)
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun y _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let π := boltzmannDist E T
    let P := mhStep π Q
    have hπ_pos : ∀ x, 0 < π x := fun x => div_pos (Real.exp_pos _) hZ_pos
    have hπ_sum : ∑ x : Fin n, π x = 1 := by
      simp only [π, boltzmannDist, ← Finset.sum_div]
      exact div_self hZ_pos.ne'
    have hmhOff_bounds : ∀ x y, 0 ≤ mhOff π Q x y ∧ mhOff π Q x y ≤ Q x y := by
      intro x y
      unfold mhOff
      by_cases h0 : Q x y = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hqpos : 0 < Q x y := lt_of_le_of_ne (hQ_nn x y) (Ne.symm h0)
        have hmin_nn : 0 ≤ min 1 ((π y * Q y x) / (π x * Q x y)) :=
          le_min zero_le_one (div_nonneg (mul_nonneg (hπ_pos y).le (hQ_nn y x))
            (mul_nonneg (hπ_pos x).le hqpos.le))
        exact ⟨mul_nonneg hqpos.le hmin_nn,
          by simpa [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) ((π y * Q y x) / (π x * Q x y))) hqpos.le⟩
    have hP_nn : ∀ x y, 0 ≤ P x y := by
      intro x y
      change 0 ≤ mhStep π Q x y
      unfold mhStep
      split_ifs with hxy
      · have hsum_le : ∑ z ∈ Finset.univ.erase x, mhOff π Q x z ≤ 1 := by
          calc ∑ z ∈ Finset.univ.erase x, mhOff π Q x z
              ≤ ∑ z ∈ Finset.univ.erase x, Q x z :=
                Finset.sum_le_sum fun z _ => (hmhOff_bounds x z).2
            _ ≤ ∑ z : Fin n, Q x z :=
                Finset.sum_le_univ_sum_of_nonneg fun z => hQ_nn x z
            _ = 1 := hQ_row x
        linarith
      · exact (hmhOff_bounds x y).1
    have hP_row : ∀ x, ∑ y : Fin n, P x y = 1 := by
      intro x
      change ∑ y : Fin n, mhStep π Q x y = 1
      rw [← Finset.add_sum_erase Finset.univ (mhStep π Q x) (Finset.mem_univ x)]
      have hdiag : mhStep π Q x x = 1 - ∑ z ∈ Finset.univ.erase x, mhOff π Q x z := by
        simp [mhStep]
      have hrest : ∑ y ∈ Finset.univ.erase x, mhStep π Q x y =
          ∑ y ∈ Finset.univ.erase x, mhOff π Q x y :=
        Finset.sum_congr rfl fun y hy => by simp [mhStep, (Finset.mem_erase.mp hy).1.symm]
      rw [hdiag, hrest]; ring
    have hDB : ∀ x y, π x * P x y = π y * P y x := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rfl
      · change π x * mhStep π Q x y = π y * mhStep π Q y x
        simp only [mhStep, hxy, Ne.symm hxy, ↓reduceIte]
        rw [mhOff_detailed_balance hπ_pos hQ_nn x y,
          mhOff_detailed_balance hπ_pos hQ_nn y x, min_comm]
    have hstat : ∀ y, ∑ x : Fin n, π x * P x y = π y := by
      intro y
      calc ∑ x : Fin n, π x * P x y
          = ∑ x : Fin n, π y * P y x := Finset.sum_congr rfl fun x _ => hDB x y
        _ = π y * ∑ x : Fin n, P y x := (Finset.mul_sum ..).symm
        _ = π y := by rw [hP_row y, mul_one]
    refine ⟨hπ_pos, hπ_sum, hP_nn, hP_row, hDB, hstat, ?_⟩
    intro hQ_sym
    refine ⟨?_, ?_⟩
    · intro x y hxy hq0
      change mhStep π Q x y = _
      simp only [mhStep, mhOff, hxy, hq0, ↓reduceIte]
      have hqpos : 0 < Q x y := lt_of_le_of_ne (hQ_nn x y) (Ne.symm hq0)
      have hratio : (π y * Q y x) / (π x * Q x y) = Real.exp (-(E y - E x) / T) := by
        rw [hQ_sym y x]
        simp only [π, boltzmannDist]
        have heq : (Real.exp (-E y / T) / Z * Q x y) / (Real.exp (-E x / T) / Z * Q x y) =
            Real.exp (-E y / T) / Real.exp (-E x / T) := by
          field_simp [hZ_pos.ne', hqpos.ne']
        rw [heq, ← Real.exp_sub]; congr 1; ring
      rw [hratio]
    · intro hBar
      set Qcross := ∑ x ∈ S, ∑ y ∈ Sᶜ, Q x y
      have hmass_pos : 0 < setMass π S :=
        Finset.sum_pos (fun x _ => hπ_pos x) ⟨x0, hx0⟩
      have hflux_sym : cutFlux π P S = cutFlux π P Sᶜ := by
        unfold cutFlux
        rw [compl_compl, Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hDB x y
      have hflux_nn : 0 ≤ cutFlux π P S :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (hπ_pos x).le (hP_nn x y)
      have hflux_le_mass : cutFlux π P S ≤ setMass π S := by
        unfold cutFlux setMass
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.mul_sum]
        calc π x * ∑ y ∈ Sᶜ, P x y ≤ π x * ∑ y : Fin n, P x y :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun y => hP_nn x y) (hπ_pos x).le
          _ = π x := by rw [hP_row x, mul_one]
      have hΦ_nn : 0 ≤ conductance π P S := div_nonneg hflux_nn hmass_pos.le
      have hΦ_le1 : conductance π P S ≤ 1 := (div_le_one hmass_pos).mpr hflux_le_mass
      have hflux_ub : cutFlux π P S ≤ (Real.exp (-Eb / T) / Z) * Qcross := by
        unfold cutFlux
        have hstep : ∀ x ∈ S, ∀ y ∈ Sᶜ,
            π x * P x y ≤ (Real.exp (-Eb / T) / Z) * Q x y := by
          intro x hx y hy
          have hxy : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
          change π x * mhStep π Q x y ≤ _
          simp only [mhStep, hxy, ↓reduceIte]
          rw [mhOff_detailed_balance hπ_pos hQ_nn x y, hQ_sym y x,
            ← min_mul_of_nonneg _ _ (hQ_nn x y)]
          by_cases hq0 : Q x y = 0
          · simp [hq0]
          · have hqpos : 0 < Q x y := lt_of_le_of_ne (hQ_nn x y) (Ne.symm hq0)
            have hmax := hBar x hx y hy hqpos
            have hmin_le : min (π x) (π y) ≤ Real.exp (-Eb / T) / Z := by
              rcases le_max_iff.mp hmax with hEx | hEy
              · calc min (π x) (π y) ≤ π x := min_le_left _ _
                  _ = Real.exp (-E x / T) / Z := rfl
                  _ ≤ Real.exp (-Eb / T) / Z :=
                      div_le_div_of_nonneg_right
                        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hT.le))
                        hZ_pos.le
              · calc min (π x) (π y) ≤ π y := min_le_right _ _
                  _ = Real.exp (-E y / T) / Z := rfl
                  _ ≤ Real.exp (-Eb / T) / Z :=
                      div_le_div_of_nonneg_right
                        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hT.le))
                        hZ_pos.le
            exact mul_le_mul_of_nonneg_right hmin_le hqpos.le
        calc ∑ x ∈ S, ∑ y ∈ Sᶜ, π x * P x y
            ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (Real.exp (-Eb / T) / Z) * Q x y :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hstep x hx y hy
          _ = (Real.exp (-Eb / T) / Z) * Qcross := by
              simp only [Qcross, Finset.mul_sum]
      have hmass_lb : Real.exp (-Emin / T) / Z ≤ setMass π S := by
        calc Real.exp (-Emin / T) / Z ≤ Real.exp (-E x0 / T) / Z :=
              div_le_div_of_nonneg_right
                (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hT.le)) hZ_pos.le
          _ = π x0 := rfl
          _ ≤ setMass π S :=
              Finset.single_le_sum (fun x _ => (hπ_pos x).le) hx0
      have hΦ_ub : conductance π P S ≤ Qcross * Real.exp (-(Eb - Emin) / T) := by
        have hden_pos : 0 < Real.exp (-Emin / T) / Z := div_pos (Real.exp_pos _) hZ_pos
        calc cutFlux π P S / setMass π S
            ≤ ((Real.exp (-Eb / T) / Z) * Qcross) / (Real.exp (-Emin / T) / Z) := by
              rw [div_le_div_iff₀ hmass_pos hden_pos]
              have h1 := mul_le_mul_of_nonneg_right hflux_ub hden_pos.le
              have hQc_nn : 0 ≤ Qcross := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hQ_nn x y
              have h2 := mul_le_mul_of_nonneg_left hmass_lb (mul_nonneg (div_nonneg (Real.exp_pos (-Eb / T)).le hZ_pos.le) hQc_nn)
              linarith
          _ = Qcross * (Real.exp (-Eb / T) / Real.exp (-Emin / T)) := by
              field_simp [hZ_pos.ne', (Real.exp_pos _).ne']
          _ = Qcross * Real.exp (-(Eb - Emin) / T) := by
              rw [← Real.exp_sub]; congr 2; ring
      have hkilled_bd : ∀ t x,
          0 ≤ killedWalk π P S t x ∧
          killedWalk π P S t x ≤ (if x ∈ S then π x / setMass π S else 0) := by
        intro t
        induction t with
        | zero =>
          intro x; simp only [killedWalk]
          split_ifs with hx
          · exact ⟨div_nonneg (hπ_pos x).le hmass_pos.le, le_rfl⟩
          · exact ⟨le_rfl, le_rfl⟩
        | succ t ih =>
          intro y; simp only [killedWalk]
          split_ifs with hy
          · constructor
            · exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x).1 (hP_nn x y)
            · calc ∑ x ∈ S, killedWalk π P S t x * P x y
                  ≤ ∑ x ∈ S, (π x / setMass π S) * P x y :=
                    Finset.sum_le_sum fun x hx =>
                      mul_le_mul_of_nonneg_right (by simpa [hx] using (ih x).2) (hP_nn x y)
                _ = (∑ x ∈ S, π x * P x y) / setMass π S := by
                    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
                _ ≤ (∑ x : Fin n, π x * P x y) / setMass π S :=
                    div_le_div_of_nonneg_right
                      (Finset.sum_le_univ_sum_of_nonneg fun x =>
                        mul_nonneg (hπ_pos x).le (hP_nn x y)) hmass_pos.le
                _ = π y / setMass π S := by rw [hstat y]
          · exact ⟨le_rfl, le_rfl⟩
      have hstay0 : stayProb π P S 0 = 1 := by
        unfold stayProb killedWalk
        calc ∑ x ∈ S, (if x ∈ S then π x / setMass π S else 0)
            = ∑ x ∈ S, π x / setMass π S := Finset.sum_congr rfl fun x hx => by simp [hx]
          _ = setMass π S / setMass π S := by rw [← Finset.sum_div]; rfl
          _ = 1 := div_self hmass_pos.ne'
      have hdrop : ∀ t, stayProb π P S t - stayProb π P S (t + 1) ≤ conductance π P S := by
        intro t
        have hsucc : stayProb π P S (t + 1) =
            ∑ x ∈ S, killedWalk π P S t x * ∑ y ∈ S, P x y := by
          unfold stayProb
          calc ∑ y ∈ S, killedWalk π P S (t + 1) y
              = ∑ y ∈ S, ∑ x ∈ S, killedWalk π P S t x * P x y :=
                Finset.sum_congr rfl fun y hy => by simp [killedWalk, hy]
            _ = ∑ x ∈ S, ∑ y ∈ S, killedWalk π P S t x * P x y := Finset.sum_comm
            _ = ∑ x ∈ S, killedWalk π P S t x * ∑ y ∈ S, P x y :=
                Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
        have hsub : stayProb π P S t - stayProb π P S (t + 1) =
            ∑ x ∈ S, ∑ y ∈ Sᶜ, killedWalk π P S t x * P x y := by
          rw [hsucc]; unfold stayProb
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hpart : ∑ y ∈ S, P x y + ∑ y ∈ Sᶜ, P x y = 1 := by
            rw [Finset.sum_add_sum_compl]; exact hP_row x
          rw [← Finset.mul_sum]
          have hmul := congrArg (killedWalk π P S t x * ·) hpart
          linarith
        rw [hsub]
        calc ∑ x ∈ S, ∑ y ∈ Sᶜ, killedWalk π P S t x * P x y
            ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, (π x / setMass π S) * P x y :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (by simpa [hx] using (hkilled_bd t x).2) (hP_nn x y)
          _ = conductance π P S := by
              unfold conductance cutFlux
              simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      have hstay_lb : ∀ t : ℕ, 1 - (t : ℝ) * conductance π P S ≤ stayProb π P S t := by
        intro t
        induction t with
        | zero => simp [hstay0]
        | succ t ih => push_cast; linarith [hdrop t]
      refine ⟨hflux_sym, hΦ_nn, hΦ_le1, hΦ_ub, hstay0, hstay_lb, ?_, ?_⟩
      · intro t η hη hQc
        have hη_le : η ≤ (t : ℝ) * conductance π P S := by linarith [hstay_lb t]
        have h1 : η ≤ (t : ℝ) * (Qcross * Real.exp (-(Eb - Emin) / T)) :=
          le_trans hη_le (mul_le_mul_of_nonneg_left hΦ_ub (Nat.cast_nonneg t))
        rw [div_le_iff₀ hQc]
        have hneg : Real.exp (-(Eb - Emin) / T) = (Real.exp ((Eb - Emin) / T))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        rw [hneg] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((Eb - Emin) / T)).le
        have hsimp : (t : ℝ) * (Qcross * (Real.exp ((Eb - Emin) / T))⁻¹) *
            Real.exp ((Eb - Emin) / T) = (t : ℝ) * Qcross := by
          field_simp [(Real.exp_pos _).ne']
        linarith
      · intro hΦ_pos hQc
        have h1 := arrhenius_sum_lb hΦ_pos hΦ_le1
        have h2 : ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹),
            (1 - (t : ℝ) * conductance π P S) ≤
            ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹), stayProb π P S t :=
          Finset.sum_le_sum fun t _ => hstay_lb t
        have hneg : Real.exp (-(Eb - Emin) / T) = (Real.exp ((Eb - Emin) / T))⁻¹ := by
          rw [neg_div, Real.exp_neg]
        have h3 : Real.exp ((Eb - Emin) / T) / (2 * Qcross) ≤ 1 / (2 * conductance π P S) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hΦ_ub (Real.exp_pos ((Eb - Emin) / T)).le
          rw [hneg] at hmul
          have : Qcross * (Real.exp ((Eb - Emin) / T))⁻¹ * Real.exp ((Eb - Emin) / T) = Qcross := by
            field_simp [(Real.exp_pos _).ne']
          linarith
        exact le_trans h3 (le_trans h1 h2)

/-! ### Part 3: Heavy-Tail Fractional Moments, Pareto Clipping & Optimal Batch-Scaling Law -/

def paretoPdf (α x : ℝ) : ℝ :=
  α * x ^ (-(α + 1))

def paretoTruncMom (α q R : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..R, x ^ q * paretoPdf α x

def paretoMean (α : ℝ) : ℝ :=
  α / (α - 1)

def paretoClipMean (α C : ℝ) : ℝ :=
  (α - C ^ (1 - α)) / (α - 1)

def paretoBias (α C : ℝ) : ℝ :=
  C ^ (1 - α) / (α - 1)

def paretoClipM2 (α C : ℝ) : ℝ :=
  if α = 2 then 2 * Real.log C + 1 else (2 * C ^ (2 - α) - α) / (2 - α)

def paretoBatchMSEProxy (α N C : ℝ) : ℝ :=
  (paretoBias α C) ^ 2 + paretoClipM2 α C / N

def paretoOptClip (α N : ℝ) : ℝ :=
  (N / (α - 1)) ^ (1 / α)

def scalarClip (C x : ℝ) : ℝ :=
  max (-C) (min C x)

private lemma paretoTruncMom_eq {α q R : ℝ} (hR : 1 ≤ R) :
    paretoTruncMom α q R =
      if q = α then α * Real.log R else (α / (α - q)) * (1 - R ^ (q - α)) := by
  unfold paretoTruncMom paretoPdf
  have heq : Set.EqOn (fun x : ℝ => x ^ q * (α * x ^ (-(α + 1))))
      (fun x : ℝ => α * x ^ (q - α - 1)) (Set.uIcc 1 R) := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    calc x ^ q * (α * x ^ (-(α + 1)))
        = α * (x ^ q * x ^ (-(α + 1))) := by ring
      _ = α * x ^ (q + -(α + 1)) := by rw [← Real.rpow_add hx_pos]
      _ = α * x ^ (q - α - 1) := by congr 2; ring
  rw [intervalIntegral.integral_congr heq]
  have hcont : ContinuousOn (fun x : ℝ => α * x ^ (q - α - 1)) (Set.uIcc 1 R) := by
    refine continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => ?_)
    rw [Set.uIcc_of_le hR] at hx
    exact Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
  by_cases hqa : q = α
  · subst hqa
    simp only [↓reduceIte, sub_self, zero_sub] at hcont ⊢
    have hF : ∀ x ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun u : ℝ => q * Real.log u) (q * x ^ (-1 : ℝ)) x := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have h := (Real.hasDerivAt_log hx_pos.ne').const_mul q
      convert h using 1
      rw [Real.rpow_neg_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
    simp [Real.log_one]
  · simp only [hqa, ↓reduceIte]
    have hne : q - α ≠ 0 := sub_ne_zero.mpr hqa
    have hne' : α - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hqa)
    have hF : ∀ x ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun u : ℝ => (α / (q - α)) * u ^ (q - α)) (α * x ^ (q - α - 1)) x := by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have h := ((hasDerivAt_id x).rpow_const (p := q - α) (Or.inl hx_pos.ne')).const_mul
        (α / (q - α))
      convert h using 1
      field_simp [hne]; dsimp only [id]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)]
    rw [Real.one_rpow]
    field_simp [hne, hne']; ring

private lemma unique_min_of_deriv_sign {f f' : ℝ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hneg : ∀ x : ℝ, 1 ≤ x → x < c → f' x < 0)
    (hpos : ∀ x : ℝ, c < x → 0 < f' x) :
    ∀ x : ℝ, 1 ≤ x → x ≠ c → f c < f x := by
  have hanti : StrictAntiOn f (Set.Icc 1 c) := by
    have hmono_neg : StrictMonoOn (fun x => -f x) (Set.Icc 1 c) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 1 c)
        (fun x hx => ((hderiv x (lt_of_lt_of_le zero_lt_one hx.1)).neg).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Icc] at hx
      have hdn : HasDerivAt (fun u => -f u) (-f' x) x := (hderiv x (lt_of_lt_of_le zero_lt_one hx.1.le)).neg
      rw [hdn.deriv]
      linarith [hneg x hx.1.le hx.2]
    intro a ha b hb hab
    linarith [hmono_neg ha hb hab]
  have hmono : StrictMonoOn f (Set.Ici c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici c)
      (fun x hx => (hderiv x (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hc) hx)).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hderiv x (lt_trans (lt_of_lt_of_le zero_lt_one hc) hx)).deriv]
    exact hpos x hx
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hx, hlt.le⟩ ⟨hc, le_rfl⟩ hlt
  · exact hmono Set.left_mem_Ici hgt.le hgt

/-- **Theorem 3 (`O-6`)**: General discrete clipping bounds, exact continuous Pareto(`α`)
fractional-moment separation (`iff q < α`), infinite-variance regime `1 < α ≤ 2`, exact clipped
moments/bias/tail bound, unique `N = 1` MSE minimizer `C = μ`, and `N`-batch optimal clipping
scaling law `C*(N) = (N / (α - 1))^{1/α}`. -/
theorem heavy_tail_clipping_bias_variance_stabilization
    {n : ℕ} (p g : Fin n → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1)
    {C0 : ℝ} (hC0 : 0 ≤ C0)
    {α : ℝ} (hα : 0 < α) :
    -- (1) General finite-support discrete clipping variance & bias bounds
    (∀ x : ℝ, |scalarClip C0 x| ≤ min |x| C0 ∧
        |scalarClip C0 x - x| ≤ if C0 < |x| then |x| else 0) ∧
    (∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2) -
        (∑ i : Fin n, p i * scalarClip C0 (g i)) ^ 2 ≤ C0 ^ 2 ∧
    |(∑ i : Fin n, p i * scalarClip C0 (g i)) - (∑ i : Fin n, p i * g i)| ≤
        (∑ i : Fin n, if C0 < |g i| then p i * |g i| else 0) ∧
    -- (2) Continuous Pareto(α) normalization & sharp q < α moment separation
    (∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, paretoPdf α x = 1 - R ^ (-α)) ∧
    Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, paretoPdf α x) atTop (𝓝 1) ∧
    (∀ q R : ℝ, 1 ≤ R →
        paretoTruncMom α q R =
          if q = α then α * Real.log R else (α / (α - q)) * (1 - R ^ (q - α))) ∧
    (∀ q : ℝ, (∃ L : ℝ, Tendsto (paretoTruncMom α q) atTop (𝓝 L)) ↔ q < α) ∧
    (∀ q : ℝ, q < α → Tendsto (paretoTruncMom α q) atTop (𝓝 (α / (α - q)))) ∧
    (∀ q : ℝ, α ≤ q → Tendsto (paretoTruncMom α q) atTop atTop) ∧
    -- (3) Infinite-variance regime 1 < α ≤ 2
    (1 < α → α ≤ 2 →
        Tendsto (paretoTruncMom α 1) atTop (𝓝 (paretoMean α)) ∧
        Tendsto (fun R : ℝ => paretoTruncMom α 2 R - (paretoTruncMom α 1 R) ^ 2) atTop atTop) ∧
    -- (4) Exact Pareto clipping stabilization, bias bound & optimal threshold scaling law
    (1 < α →
        (∀ C : ℝ, 1 ≤ C →
          (∫ x in (1 : ℝ)..C, x * paretoPdf α x) + C * C ^ (-α) = paretoClipMean α C ∧
          paretoMean α - paretoClipMean α C = paretoBias α C ∧
          0 < paretoBias α C ∧
          paretoBias α C ≤ paretoMean α * C ^ (1 - α) ∧
          (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) + C ^ 2 * C ^ (-α) = paretoClipM2 α C ∧
          paretoClipM2 α C ≤ C ^ 2 ∧
          paretoClipM2 α C - (paretoClipMean α C) ^ 2 ≤ C ^ 2) ∧
        (1 < paretoMean α ∧
          ∀ C : ℝ, 1 ≤ C → C ≠ paretoMean α →
            (paretoClipM2 α (paretoMean α) - 2 * paretoMean α * paretoClipMean α (paretoMean α) +
              (paretoMean α) ^ 2) <
            (paretoClipM2 α C - 2 * paretoMean α * paretoClipMean α C + (paretoMean α) ^ 2)) ∧
        (α < 2 → ∀ N : ℝ, 1 ≤ N →
          (∀ C : ℝ, 1 ≤ C → paretoClipM2 α C ≤ (2 / (2 - α)) * C ^ (2 - α)) ∧
          (∀ C : ℝ, 0 < C →
            HasDerivAt (paretoBatchMSEProxy α N)
              (2 * C ^ (1 - 2 * α) * (C ^ α / N - 1 / (α - 1))) C) ∧
          1 < paretoOptClip α N ∧
          (∀ C : ℝ, 1 ≤ C → C ≠ paretoOptClip α N →
            paretoBatchMSEProxy α N (paretoOptClip α N) < paretoBatchMSEProxy α N C) ∧
          (∀ c : ℝ, 0 < c → paretoOptClip α (c * N) = c ^ (1 / α) * paretoOptClip α N) ∧
          Tendsto (paretoBatchMSEProxy α N) atTop atTop)) := by
  have hclip_pt : ∀ x : ℝ, |scalarClip C0 x| ≤ min |x| C0 ∧
      |scalarClip C0 x - x| ≤ if C0 < |x| then |x| else 0 := by
    intro x
    unfold scalarClip
    constructor
    · refine le_min ?_ ?_
      · rw [abs_le]
        constructor
        · by_cases hx : 0 ≤ x
          · have : -C0 ≤ min C0 x := le_min (by linarith) (by linarith)
            rw [max_eq_right this, abs_of_nonneg hx]
            exact le_min (by linarith) (by linarith)
          · push_neg at hx
            rw [abs_of_neg hx, neg_neg, min_eq_right (by linarith)]
            exact le_max_right _ _
        · by_cases hx : 0 ≤ x
          · rw [abs_of_nonneg hx]
            exact max_le (by linarith) (min_le_right C0 x)
          · push_neg at hx
            rw [abs_of_neg hx]
            exact max_le (by linarith) (by linarith [min_le_right C0 x])
      · rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · split_ifs with hgt
      · rcases lt_abs.mp hgt with hx | hxn
        · rw [min_eq_left hx.le, max_eq_right (by linarith), abs_of_nonpos (by linarith),
            abs_of_pos (by linarith)]; linarith
        · have hx' : x < -C0 := by linarith
          rw [min_eq_right (by linarith), max_eq_left hx'.le, abs_of_nonneg (by linarith),
            abs_of_neg (by linarith)]; linarith
      · push_neg at hgt
        rcases abs_le.mp hgt with ⟨hlo, hhi⟩
        rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero]
  have hnorm : ∀ R : ℝ, 1 ≤ R → ∫ x in (1 : ℝ)..R, paretoPdf α x = 1 - R ^ (-α) := by
    intro R hR
    have h0 := paretoTruncMom_eq (α := α) (q := 0) hR
    have hsimp : paretoTruncMom α 0 R = ∫ x in (1 : ℝ)..R, paretoPdf α x := by
      unfold paretoTruncMom; simp
    rw [hsimp] at h0
    rw [h0, if_neg hα.ne'.symm, sub_zero, zero_sub, div_self hα.ne', one_mul]
  have hnorm_lim : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, paretoPdf α x) atTop (𝓝 1) := by
    have h := (tendsto_rpow_neg_atTop_local hα).const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hnorm R hR).symm
  have hmom_lt : ∀ q : ℝ, q < α → Tendsto (paretoTruncMom α q) atTop (𝓝 (α / (α - q))) := by
    intro q hq
    have hpos : 0 < α - q := by linarith
    have h := ((tendsto_rpow_neg_atTop_local hpos).const_sub 1).const_mul (α / (α - q))
    rw [sub_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have heq := paretoTruncMom_eq (α := α) (q := q) hR
    simp only [hq.ne, ↓reduceIte] at heq
    rw [heq, show -(α - q) = q - α by ring]
  have hmom_ge : ∀ q : ℝ, α ≤ q → Tendsto (paretoTruncMom α q) atTop atTop := by
    intro q hq
    rcases eq_or_lt_of_le hq with rfl | hgt
    · have h := tendsto_log_atTop_local.const_mul_atTop hα
      refine h.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      simpa using (paretoTruncMom_eq (α := α) (q := α) hR).symm
    · have hpos : 0 < q - α := by linarith
      have hc_pos : 0 < α / (q - α) := div_pos hα hpos
      have h1 := Filter.tendsto_atTop_add_const_left atTop (-1) (tendsto_rpow_atTop_local hpos)
      have h2 := h1.const_mul_atTop hc_pos
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
      have heq := paretoTruncMom_eq (α := α) (q := q) hR
      simp only [hgt.ne', ↓reduceIte] at heq
      rw [heq]
      have hne1 : q - α ≠ 0 := hpos.ne'
      have hne2 : α - q ≠ 0 := by linarith
      field_simp [hne1, hne2]; ring
  refine ⟨hclip_pt, ?_, ?_, hnorm, hnorm_lim, fun q R hR => paretoTruncMom_eq hR, ?_, hmom_lt,
    hmom_ge, ?_, ?_⟩
  · have h2 : ∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2 ≤ C0 ^ 2 := by
      calc ∑ i : Fin n, p i * (scalarClip C0 (g i)) ^ 2
          ≤ ∑ i : Fin n, p i * C0 ^ 2 := Finset.sum_le_sum fun i _ => by
            apply mul_le_mul_of_nonneg_left _ (hp_nn i)
            have hab : |scalarClip C0 (g i)| ≤ C0 := le_trans (hclip_pt (g i)).1 (min_le_right _ _)
            nlinarith [sq_abs (scalarClip C0 (g i)), abs_nonneg (scalarClip C0 (g i))]
        _ = (∑ i : Fin n, p i) * C0 ^ 2 := (Finset.sum_mul ..).symm
        _ = C0 ^ 2 := by rw [hp_sum, one_mul]
    nlinarith [sq_nonneg (∑ i : Fin n, p i * scalarClip C0 (g i))]
  · calc |(∑ i : Fin n, p i * scalarClip C0 (g i)) - (∑ i : Fin n, p i * g i)|
        = |∑ i : Fin n, p i * (scalarClip C0 (g i) - g i)| := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : Fin n, |p i * (scalarClip C0 (g i) - g i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, if C0 < |g i| then p i * |g i| else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn i)]
          have hb := (hclip_pt (g i)).2
          split_ifs with hgt
          · simp only [hgt, ↓reduceIte] at hb
            exact mul_le_mul_of_nonneg_left hb (hp_nn i)
          · simp only [hgt, ↓reduceIte] at hb
            have h0 : |scalarClip C0 (g i) - g i| = 0 := le_antisymm hb (abs_nonneg _)
            simp [h0]
  · intro q
    constructor
    · rintro ⟨L, hL⟩
      by_contra hge
      push_neg at hge
      exact not_tendsto_nhds_of_tendsto_atTop (hmom_ge q hge) L hL
    · intro hlt
      exact ⟨α / (α - q), hmom_lt q hlt⟩
  · intro hα1 hα2
    refine ⟨hmom_lt 1 hα1, ?_⟩
    refine Filter.tendsto_atTop.mpr fun M => ?_
    have h2 := Filter.tendsto_atTop.mp (hmom_ge 2 hα2) (M + (paretoMean α) ^ 2)
    filter_upwards [h2, Filter.eventually_ge_atTop (1 : ℝ)] with R hR2 hR1
    have h1_le : paretoTruncMom α 1 R ≤ paretoMean α := by
      have heq := paretoTruncMom_eq (α := α) (q := 1) hR1
      simp only [hα1.ne, ↓reduceIte] at heq
      rw [heq]; unfold paretoMean
      have hr_nn : 0 ≤ R ^ (1 - α) := Real.rpow_nonneg (by linarith) _
      have hm_pos : 0 < α / (α - 1) := div_pos hα (by linarith)
      nlinarith
    have h1_nn : 0 ≤ paretoTruncMom α 1 R := by
      have heq := paretoTruncMom_eq (α := α) (q := 1) hR1
      simp only [hα1.ne, ↓reduceIte] at heq
      rw [heq]
      have hr_le : R ^ (1 - α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
      exact mul_nonneg (div_nonneg hα.le (by linarith)) (by linarith)
    nlinarith
  · intro hα1
    have hα1_pos : 0 < α - 1 := by linarith
    have hclip_m1 : ∀ C : ℝ, 1 ≤ C →
        (∫ x in (1 : ℝ)..C, x * paretoPdf α x) + C * C ^ (-α) = paretoClipMean α C := by
      intro C hC
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
      have hpow1 : (∫ x in (1 : ℝ)..C, x * paretoPdf α x) =
          (α / (α - 1)) * (1 - C ^ (1 - α)) := by
        have h0 := paretoTruncMom_eq (α := α) (q := 1) hC
        simp only [hα1.ne, ↓reduceIte] at h0
        simpa [paretoTruncMom] using h0
      have hCC : C * C ^ (-α) = C ^ (1 - α) := by
        calc C * C ^ (-α) = C ^ (1 : ℝ) * C ^ (-α) := by rw [Real.rpow_one]
          _ = C ^ (1 + -α) := (Real.rpow_add hC_pos _ _).symm
          _ = C ^ (1 - α) := by congr 1
      rw [hpow1, hCC]; unfold paretoClipMean
      field_simp [hα1_pos.ne']; ring
    have hclip_m2 : ∀ C : ℝ, 1 ≤ C →
        (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) + C ^ 2 * C ^ (-α) = paretoClipM2 α C := by
      intro C hC
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
      have hCC : C ^ 2 * C ^ (-α) = C ^ (2 - α) := by
        calc C ^ 2 * C ^ (-α) = C ^ ((2 : ℕ) : ℝ) * C ^ (-α) := by rw [Real.rpow_natCast]
          _ = C ^ (((2 : ℕ) : ℝ) + -α) := (Real.rpow_add hC_pos _ _).symm
          _ = C ^ (2 - α) := by rw [show (((2 : ℕ) : ℝ) + -α) = 2 - α by push_cast; ring]
      have hpow2 : (∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x) = paretoTruncMom α 2 C := by
        unfold paretoTruncMom
        refine intervalIntegral.integral_congr fun x _ => by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow2, paretoTruncMom_eq hC, hCC]
      unfold paretoClipM2
      by_cases h2 : α = 2
      · subst h2; simp [Real.rpow_zero]
      · have h2' : (2 : ℝ) ≠ α := Ne.symm h2
        simp only [h2', h2, ↓reduceIte]
        have hne : α - 2 ≠ 0 := sub_ne_zero.mpr h2
        have hne' : 2 - α ≠ 0 := sub_ne_zero.mpr h2'
        field_simp [hne, hne']; ring
    have hclip_m2_le : ∀ C : ℝ, 1 ≤ C → paretoClipM2 α C ≤ C ^ 2 := by
      intro C hC
      rw [← hclip_m2 C hC]
      have hcont1 : ContinuousOn (fun x : ℝ => x ^ 2 * paretoPdf α x) (Set.uIcc 1 C) := by
        unfold paretoPdf
        refine (continuousOn_id.pow 2).mul (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => ?_))
        rw [Set.uIcc_of_le hC] at hx
        exact Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
      have hcont2 : ContinuousOn (fun x : ℝ => C ^ 2 * paretoPdf α x) (Set.uIcc 1 C) := by
        unfold paretoPdf
        refine continuousOn_const.mul (continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => ?_))
        rw [Set.uIcc_of_le hC] at hx
        exact Or.inl (lt_of_lt_of_le zero_lt_one hx.1).ne'
      have hint_le : ∫ x in (1 : ℝ)..C, x ^ 2 * paretoPdf α x ≤
          ∫ x in (1 : ℝ)..C, C ^ 2 * paretoPdf α x := by
        refine intervalIntegral.integral_mono_on hC hcont1.intervalIntegrable hcont2.intervalIntegrable
          fun x hx => ?_
        have hpdf_nn : 0 ≤ paretoPdf α x := by
          unfold paretoPdf
          exact mul_nonneg hα.le (Real.rpow_nonneg (by linarith [hx.1]) _)
        apply mul_le_mul_of_nonneg_right _ hpdf_nn
        nlinarith [hx.1, hx.2]
      rw [intervalIntegral.integral_const_mul, hnorm C hC] at hint_le
      linarith
    have hderiv_m2 : ∀ C : ℝ, 0 < C →
        HasDerivAt (paretoClipM2 α) (2 * C ^ (1 - α)) C := by
      intro C hC
      unfold paretoClipM2
      by_cases h2 : α = 2
      · subst h2
        simp only [↓reduceIte, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
        have h := ((Real.hasDerivAt_log hC.ne').const_mul 2).add_const 1
        convert h using 1
      · simp only [h2, ↓reduceIte]
        have hne : 2 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
        have h := ((((hasDerivAt_id C).rpow_const (p := 2 - α) (Or.inl hC.ne')).const_mul 2).sub_const α).div_const (2 - α)
        convert h using 1
        rw [show (2 : ℝ) - α - 1 = 1 - α by ring]
        dsimp only [id]; field_simp [hne]
    have hderiv_m1 : ∀ C : ℝ, 0 < C →
        HasDerivAt (paretoClipMean α) (C ^ (-α)) C := by
      intro C hC
      unfold paretoClipMean
      have h := (((hasDerivAt_id C).rpow_const (p := 1 - α) (Or.inl hC.ne')).const_sub α).div_const (α - 1)
      convert h using 1
      rw [show (1 : ℝ) - α - 1 = -α by ring]
      dsimp only [id]; field_simp [hα1_pos.ne']; ring
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
      have hbias : paretoMean α - paretoClipMean α C = paretoBias α C := by
        unfold paretoMean paretoClipMean paretoBias
        field_simp [hα1_pos.ne']; ring
      have hbias_pos : 0 < paretoBias α C := by
        unfold paretoBias
        exact div_pos (Real.rpow_pos_of_pos hC_pos _) hα1_pos
      have hbias_le : paretoBias α C ≤ paretoMean α * C ^ (1 - α) := by
        unfold paretoBias paretoMean
        have hr_pos : 0 ≤ C ^ (1 - α) := Real.rpow_nonneg hC_pos.le _
        have : C ^ (1 - α) / (α - 1) = (1 / (α - 1)) * C ^ (1 - α) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hα1_pos.le) hr_pos
      refine ⟨hclip_m1 C hC, hbias, hbias_pos, hbias_le, hclip_m2 C hC, hclip_m2_le C hC, ?_⟩
      nlinarith [sq_nonneg (paretoClipMean α C), hclip_m2_le C hC]
    · have hμ_gt1 : 1 < paretoMean α := by
        unfold paretoMean; rw [one_lt_div hα1_pos]; linarith
      refine ⟨hμ_gt1, ?_⟩
      let mse := fun C => paretoClipM2 α C - 2 * paretoMean α * paretoClipMean α C +
        (paretoMean α) ^ 2
      have hmse_d : ∀ C : ℝ, 0 < C →
          HasDerivAt mse (2 * C ^ (-α) * (C - paretoMean α)) C := by
        intro C hC
        have h := ((hderiv_m2 C hC).sub ((hderiv_m1 C hC).const_mul (2 * paretoMean α))).add_const
          ((paretoMean α) ^ 2)
        convert h using 1
        have hpow : C ^ (1 - α) = C ^ (-α) * C := by
          calc C ^ (1 - α) = C ^ (-α + 1) := by congr 1; ring
            _ = C ^ (-α) * C ^ (1 : ℝ) := Real.rpow_add hC _ _
            _ = C ^ (-α) * C := by rw [Real.rpow_one]
        rw [hpow]; ring
      exact unique_min_of_deriv_sign hμ_gt1.le hmse_d
        (fun x hx hlt => by
          have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
          have : 0 < 2 * x ^ (-α) := by positivity
          nlinarith)
        (fun x hgt => by
          have hx_pos : 0 < x := lt_trans (lt_trans zero_lt_one hμ_gt1) hgt
          have : 0 < 2 * x ^ (-α) := by positivity
          nlinarith)
    · intro hα2 N hN
      have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
      have h2α_pos : 0 < 2 - α := by linarith
      have hderiv_proxy : ∀ C : ℝ, 0 < C →
          HasDerivAt (paretoBatchMSEProxy α N)
            (2 * C ^ (1 - 2 * α) * (C ^ α / N - 1 / (α - 1))) C := by
        intro C hC
        unfold paretoBatchMSEProxy
        have hb_d : HasDerivAt (paretoBias α) (-C ^ (-α)) C := by
          unfold paretoBias
          have h := ((hasDerivAt_id C).rpow_const (p := 1 - α) (Or.inl hC.ne')).div_const (α - 1)
          convert h using 1
          rw [show (1 : ℝ) - α - 1 = -α by ring]
          dsimp only [id]; field_simp [hα1_pos.ne']; ring
        have h := (hb_d.pow 2).add ((hderiv_m2 C hC).div_const N)
        convert h using 1
        unfold paretoBias
        have hp1 : C ^ (1 - α) * C ^ (-α) = C ^ (1 - 2 * α) := by
          rw [← Real.rpow_add hC]; congr 1; ring
        have hp2 : C ^ (1 - 2 * α) * C ^ α = C ^ (1 - α) := by
          rw [← Real.rpow_add hC]; congr 1; ring
        have hcalc : (2 : ℝ) * (C ^ (1 - α) / (α - 1)) ^ 1 * -C ^ (-α) =
            -(2 * C ^ (1 - 2 * α) / (α - 1)) := by
          rw [pow_one]
          have : (C ^ (1 - α) / (α - 1)) * -C ^ (-α) = -(C ^ (1 - α) * C ^ (-α)) / (α - 1) := by
            ring
          rw [mul_assoc, this, hp1]; ring
        rw [show ((2 - 1 : ℕ)) = 1 from rfl, Nat.cast_ofNat, hcalc]
        field_simp [hα1_pos.ne', hN_pos.ne']
        calc C ^ (1 - 2 * α) * (C ^ α * (α - 1) - N)
            = (C ^ (1 - 2 * α) * C ^ α) * (α - 1) - C ^ (1 - 2 * α) * N := by ring
          _ = C ^ (1 - α) * (α - 1) - C ^ (1 - 2 * α) * N := by rw [hp2]
          _ = -(C ^ (1 - 2 * α) * N) + (α - 1) * C ^ (1 - α) := by ring
      have hratio_gt1 : 1 < N / (α - 1) := by
        rw [one_lt_div hα1_pos]; linarith
      have hCstar_gt1 : 1 < paretoOptClip α N := by
        unfold paretoOptClip
        exact Real.one_lt_rpow hratio_gt1 (div_pos zero_lt_one hα)
      have hCstar_pow : (paretoOptClip α N) ^ α = N / (α - 1) := by
        unfold paretoOptClip
        rw [← Real.rpow_mul (by positivity : 0 ≤ N / (α - 1)), one_div_mul_cancel hα.ne',
          Real.rpow_one]
      refine ⟨?_, hderiv_proxy, hCstar_gt1, ?_, ?_, ?_⟩
      · intro C _
        unfold paretoClipM2
        simp only [hα2.ne, ↓reduceIte]
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) h2α_pos.le
      · exact unique_min_of_deriv_sign hCstar_gt1.le hderiv_proxy
          (fun x hx hlt => by
            have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
            have hxa : x ^ α < N / (α - 1) := by
              rw [← hCstar_pow]; exact Real.rpow_lt_rpow hx_pos.le hlt hα
            have hsub : x ^ α / N - 1 / (α - 1) < 0 := by
              have h1 : x ^ α / N < (N / (α - 1)) / N :=
                div_lt_div_of_pos_right hxa hN_pos
              have h2 : (N / (α - 1)) / N = 1 / (α - 1) := by field_simp [hN_pos.ne']
              linarith
            have hfac_pos : 0 < 2 * x ^ (1 - 2 * α) := by positivity
            exact mul_neg_of_pos_of_neg hfac_pos hsub)
          (fun x hgt => by
            have hx_pos : 0 < x := lt_trans (lt_trans zero_lt_one hCstar_gt1) hgt
            have hxa : N / (α - 1) < x ^ α := by
              rw [← hCstar_pow]
              exact Real.rpow_lt_rpow (lt_trans zero_lt_one hCstar_gt1).le hgt hα
            have hsub : 0 < x ^ α / N - 1 / (α - 1) := by
              have h1 : (N / (α - 1)) / N < x ^ α / N :=
                div_lt_div_of_pos_right hxa hN_pos
              have h2 : (N / (α - 1)) / N = 1 / (α - 1) := by field_simp [hN_pos.ne']
              linarith
            have hfac_pos : 0 < 2 * x ^ (1 - 2 * α) := by positivity
            exact mul_pos hfac_pos hsub)
      · intro c hc
        unfold paretoOptClip
        have : c * N / (α - 1) = c * (N / (α - 1)) := by ring
        rw [this, Real.mul_rpow hc.le (by positivity)]
      · refine Filter.tendsto_atTop.mpr fun M => ?_
        have hpos_coeff : 0 < 2 / ((2 - α) * N) := by positivity
        have hpow := (tendsto_rpow_atTop_local h2α_pos).atTop_mul_const hpos_coeff
        have hadd := Filter.tendsto_atTop_add_const_left atTop (-(α / ((2 - α) * N))) hpow
        filter_upwards [Filter.tendsto_atTop.mp hadd M] with C hC
        have hlow : -(α / ((2 - α) * N)) + C ^ (2 - α) * (2 / ((2 - α) * N)) ≤
            paretoBatchMSEProxy α N C := by
          unfold paretoBatchMSEProxy paretoClipM2
          simp only [hα2.ne, ↓reduceIte]
          have hsq : 0 ≤ (paretoBias α C) ^ 2 := sq_nonneg _
          have heq : (2 * C ^ (2 - α) - α) / (2 - α) / N =
              -(α / ((2 - α) * N)) + C ^ (2 - α) * (2 / ((2 - α) * N)) := by
            field_simp [h2α_pos.ne', hN_pos.ne']; ring
          linarith
        exact le_trans hC hlow

/-! ### Part 4: Concrete Witnesses (`O43`) -/

/-- **Theorem 4 (`O-6` Witnesses)**:
- OU `λ = 2, σ = 2`: Gibbs variance `1`, `η = 1/2` (`η λ = 1`) gives exact `2×` variance
  doubling (`v_∞ = 2, bias = 1`), `η = 1/4` gives `4/3`, and `η = 1` (`η λ = 2`) diverges.
- Double-well at `T = 1/8`: Gibbs ratio `e² > 7`; 3-state symmetric Metropolis chain
  `E = ![0, 1/4, 0]` has exact detailed balance, `Φ({0}) = ½ e⁻² < 1/14`, and Arrhenius
  truncated expected escape time `> 7`.
- Pareto `α = 3/2` clipped at `C = 4`: `μ = 3`, `μ_C = 2`, `bias = 1 ≤ 3/2`,
  `M2_C = 5 ≤ 16`, `C*(1) = 2^{2/3}` strictly beats `C = 1` (`5`) and `C = 4` (`6`), and
  `C*(8) = 4 · C*(1)`. -/
theorem sde_kramers_heavytail_o43_witness :
    -- OU witnesses
    vGibbs 2 2 = 1 ∧
    vInfEM 2 2 (1 / 2) = 2 ∧
    emRelBias 2 (1 / 2) = 1 ∧
    vInfEM 2 2 (1 / 4) = 4 / 3 ∧
    emVar 2 2 (1 / 2) 0 1 = 2 ∧
    Tendsto (emVar 2 2 1 0) atTop atTop ∧
    -- Double-well + 3-state Metropolis witnesses
    gibbsUnnorm doubleWell (1 / 8) 1 / gibbsUnnorm doubleWell (1 / 8) 0 = Real.exp 2 ∧
    (7 : ℝ) < Real.exp 2 ∧
    (let E : Fin 3 → ℝ := ![0, 1 / 4, 0]
     let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
     let π := boltzmannDist E (1 / 8)
     let P := mhStep π Q
     let S : Finset (Fin 3) := {0}
     (∀ x y, π x * P x y = π y * P y x) ∧
     (∀ y, ∑ x : Fin 3, π x * P x y = π y) ∧
     conductance π P S = (1 / 2) * Real.exp (-2) ∧
     (7 : ℝ) < ∑ t ∈ Finset.range (Nat.floor (conductance π P S)⁻¹), stayProb π P S t) ∧
    -- Pareto α = 3/2 clipping witnesses
    paretoMean (3 / 2) = 3 ∧
    paretoClipMean (3 / 2) 4 = 2 ∧
    paretoBias (3 / 2) 4 = 1 ∧
    paretoClipM2 (3 / 2) 4 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 1 = 5 ∧
    paretoBatchMSEProxy (3 / 2) 1 4 = 6 ∧
    paretoBatchMSEProxy (3 / 2) 1 (paretoOptClip (3 / 2) 1) < 5 ∧
    paretoOptClip (3 / 2) 8 = 4 * paretoOptClip (3 / 2) 1 := by
  have he2 : (7 : ℝ) < Real.exp 2 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith
  have hou := euler_maruyama_ou_exact_moments_and_bias (lam := 2) (σ := 2) (v0 := 0) (m0 := 1)
    (by norm_num) (by norm_num)
  have h4_neg_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have h4_half : (4 : ℝ) ^ ((1 / 2 : ℝ)) = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h8_two_thirds : (8 : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ)) = 4 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (3 : ℝ) * ((1 : ℝ) / (3 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpar := heavy_tail_clipping_bias_variance_stabilization (n := 1) ![1] ![0]
    (by intro i; fin_cases i; norm_num) (by simp) (by norm_num : (0 : ℝ) ≤ 4)
    (α := 3 / 2) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, he2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold vGibbs; norm_num
  · unfold vInfEM; norm_num
  · unfold emRelBias; norm_num
  · unfold vInfEM; norm_num
  · simp [emVar]; norm_num
  · exact (hou.2.2.2.2.2.1 1 (by norm_num) (by norm_num)).2
  · unfold gibbsUnnorm doubleWell; rw [← Real.exp_sub]; congr 1; norm_num
  · dsimp only
    let E : Fin 3 → ℝ := ![0, 1 / 4, 0]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
    have hQ_nn : ∀ x y : Fin 3, 0 ≤ Q x y := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [Q]
    have hQ_row : ∀ x : Fin 3, ∑ y : Fin 3, Q x y = 1 := by
      intro x; fin_cases x <;> simp [Fin.sum_univ_three, Q] <;> norm_num
    have hQ_sym : ∀ x y : Fin 3, Q x y = Q y x := by
      intro x y; fin_cases x <;> fin_cases y <;> simp [Q]
    have hBar : ∀ x ∈ ({0} : Finset (Fin 3)), ∀ y ∈ ({0} : Finset (Fin 3))ᶜ,
        0 < Q x y → (1 / 4 : ℝ) ≤ max (E x) (E y) := by
      intro x hx y hy hq
      have hx0 : x = 0 := Finset.mem_singleton.mp hx
      subst hx0
      fin_cases y
      · exfalso; exact (Finset.mem_compl.mp hy) (Finset.mem_singleton_self 0)
      · simp [E]
      · simp [Q] at hq
    have hkr := kramers_double_well_gibbs_and_detailed_balance (n := 3) (by norm_num) E Q (1 / 8)
      (by norm_num) hQ_nn hQ_row {0} 0 (Finset.mem_singleton_self 0) (Emin := 0) (Eb := 1 / 4)
      (by simp [E])
    rcases hkr.2.2.2.2.2.2.2.2 with ⟨_, _, _, _, hDB, hstat, hsym⟩
    rcases hsym hQ_sym with ⟨hrule, hbar_res⟩
    have hcond : conductance (boltzmannDist E (1 / 8)) (mhStep (boltzmannDist E (1 / 8)) Q) {0} =
        (1 / 2) * Real.exp (-2) := by
      unfold conductance cutFlux setMass
      simp only [Finset.sum_singleton]
      have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
      rw [hcompl, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      have hP01 := hrule 0 1 (by decide) (by simp [Q])
      have hP02 : mhStep (boltzmannDist E (1 / 8)) Q 0 2 = 0 := by
        simp [mhStep, mhOff, Q]
      rw [hP01, hP02, mul_zero, add_zero]
      have hE01 : -(E 1 - E 0) / (1 / 8) = -2 := by simp [E]; norm_num
      have hmin : min (1 : ℝ) (Real.exp (-2)) = Real.exp (-2) :=
        min_eq_right (Real.exp_le_one_iff.mpr (by norm_num))
      have hQ01 : Q 0 1 = 1 / 2 := by simp [Q]
      rw [hE01, hmin, hQ01]
      have hπ0_ne : boltzmannDist E (1 / 8) 0 ≠ 0 := by
        exact (div_pos (Real.exp_pos _)
          (Finset.sum_pos (fun y _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩)).ne'
      field_simp [hπ0_ne]
    refine ⟨hDB, hstat, hcond, ?_⟩
    have hQcross : ∑ x ∈ ({0} : Finset (Fin 3)), ∑ y ∈ ({0} : Finset (Fin 3))ᶜ, Q x y = 1 / 2 := by
      simp only [Finset.sum_singleton]
      have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
      rw [hcompl, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      simp [Q]
    have hΦ_pos : 0 < conductance (boltzmannDist E (1 / 8))
        (mhStep (boltzmannDist E (1 / 8)) Q) {0} := by
      rw [hcond]; positivity
    have harr := (hbar_res hBar).2.2.2.2.2.2.2 hΦ_pos (by rw [hQcross]; norm_num)
    rw [hQcross] at harr
    have heq : Real.exp ((1 / 4 - 0) / (1 / 8)) / (2 * (1 / 2)) = Real.exp 2 := by norm_num
    rw [heq] at harr
    exact lt_of_lt_of_le he2 harr
  · unfold paretoMean; norm_num
  · unfold paretoClipMean
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, h4_neg_half]; norm_num
  · unfold paretoBias
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num, h4_neg_half]; norm_num
  · unfold paretoClipM2
    norm_num [show (2 : ℝ) - 3 / 2 = (1 / 2 : ℝ) by norm_num, h4_half]
  · unfold paretoBatchMSEProxy paretoBias paretoClipM2
    norm_num
  · unfold paretoBatchMSEProxy paretoBias paretoClipM2
    rw [show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num,
      show (2 : ℝ) - 3 / 2 = (1 / 2 : ℝ) by norm_num, h4_neg_half, h4_half]
    norm_num
  · have hopt := (hpar.2.2.2.2.2.2.2.2.2.2 (by norm_num)).2.2 (by norm_num) 1 (by norm_num)
    have hne : (1 : ℝ) ≠ paretoOptClip (3 / 2) 1 := hopt.2.2.1.ne
    have hlt := hopt.2.2.2.1 1 le_rfl hne
    have h5 : paretoBatchMSEProxy (3 / 2) 1 1 = 5 := by
      unfold paretoBatchMSEProxy paretoBias paretoClipM2; norm_num
    linarith
  · have hscale := ((hpar.2.2.2.2.2.2.2.2.2.2 (by norm_num)).2.2 (by norm_num) 1 (by norm_num)).2.2.2.2.1
      8 (by norm_num)
    have h8_23 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [show (2 / 3 : ℝ) = (1 : ℝ) / (3 / 2 : ℝ) by norm_num]; exact h8_two_thirds
    simpa [h8_23] using hscale

end

end TheoryLab.NNSubRiemannian.O43
