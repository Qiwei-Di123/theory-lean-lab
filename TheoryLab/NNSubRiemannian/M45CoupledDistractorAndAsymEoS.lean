import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M44DynamicDuplicateTokenAndEoS

/-!
# M45 (`M-5` | `M44 × M40 × O03`):
# Coupled 2-Variable `(a₁, a₂)` Asymmetric (`p ≠ r`) Distractor-Bearing Duplicate-Token GD,
# Exact `O(1/t)` Excess-Risk Decay (`O(1/t²)` Margin KL + `Θ(1/t)` Distractor),
# General `η_c = 2 / (π(1 - π))` EoS Instability & `factoredDup_zero_init_saddle`

Closes the open gaps in `FRAMEWORK.md` **`M-5`** left by `M44.dupDistractorCE_common_mode_inv_t`
(*"coupled `p ≠ r` 2-var distractor GD"*, general `p ≠ r` EoS threshold, and omitted
`factoredDup_zero_init_saddle`):

1. **Exact 2D Gradients, Global Convexity & `(1/2)`-Smoothness of `dupDistractorCE`**:
   With `π = p / (p + r)`, `Z = e^{a₁} + e^{a₂} + M`, `q_i = e^{a_i} / Z`, `q_M = M / Z`:
   - `hasDerivAt_dupDistractorCE`: exact `∂L/∂a₁ = q₁ - π`, `∂L/∂a₂ = q₂ - (1 - π)`.
   - `dupDistractorCE_smooth_step`: via exact 1D directional 2nd derivative
     `q₁ v₁² + q₂ v₂² - (q₁ v₁ + q₂ v₂)² ∈ [0, (1/2)(v₁² + v₂²)]`, proves unconditional
     descent `L(a_{t+1}) ≤ L(a_t) - (η / 2) ‖∇L(a_t)‖²` for ALL `p, r > 0, M ≥ 0, 0 < η ≤ 2`!

2. **Global Coupled 2-Variable `(a₁, a₂)` GD Convergence (`dupDistractor2D_gd_global_conv`)**:
   - For ALL `p, r, M > 0`, ALL `0 < η ≤ 2`, and ALL `(a₁⁰, a₂⁰) ∈ ℝ²` (NO symmetry `a₁ = a₂`!):
     * Exact monotone descent `L_{t+1} ≤ L_t`;
     * Uniform relative-margin confinement `∃ D > 0, ∀ t, |a₁(t) - a₂(t)| ≤ D`;
     * Strict common-mode growth `a₁(t) + a₂(t) → +∞`, `e^{a₁(t)} + e^{a₂(t)} → +∞`, `q_M(t) → 0`;
     * Exact Bayes convergence `δ_t = a₁(t) - a₂(t) → log(p / r)`, `q₁(t) → π`, `q₂(t) → 1 - π`,
       `L_t → binEntropy π`, and finite-time Top-1 flip `a₁(t) > a₂(t)` whenever `p > r`!

3. **Exact `O(1/t)` Coupled 2-Variable Excess-Risk Rate (`dupDistractor2D_gd_inv_t_rate`)**:
   - For ALL `p, r, M > 0`, ALL `0 < η ≤ 1`, and ALL `(a₁⁰, a₂⁰) ∈ ℝ²`:
     * Distractor penalty `log(1 + M / (e^{a₁(t)} + e^{a₂(t)})) = O(1 / (t + 1))`;
     * Margin error `|δ_t - log(p / r)| = O(1 / (t + 1))` and `KL = O(1 / (t + 1)²)`;
     * Total excess risk **`∃ C > 0, ∀ t, dupDistractorCE p r M (a₁ t) (a₂ t) - binEntropy π ≤ C / (t + 1)`**!

4. **General `p ≠ r` EoS Instability (`η_c = 2 / (π(1 - π))`) & `factoredDup_zero_init_saddle`**:
   - For ALL `p, r > 0` (`π = p / (p + r)`) and ALL `η > 2 / (π(1 - π))`:
     exact derivative of `dupLogitGDStep p r η` at `δ* = log(p / r)` is `1 - η π (1 - π) < -1`
     (strict linear instability, reducing to `M44`'s `η = 8` at `p = r`!).
   - `factoredDup_zero_init_saddle`: `(0, 0)` stays fixed forever at `log 2` for all `η, p, r`.

5. **Concrete Witness (`m45_coupled_distractor_witness`)**:
   - `p = 3, r = 1, M = 2, η = 1`, wrong-majority asymmetric init `(-2, 0)` (`δ₀ = -2 < 0`):
     `a₁(t) + a₂(t) → +∞`, `δ_t → log 3`, finite-time Top-1 flip `a₁(t) > a₂(t)`,
     `L_t → binEntropy (3/4)`, and `O(1 / (t + 1))` excess-risk decay;
   - Asymmetric EoS instability at `p = 3, r = 1` (`η_c = 32/3 < 11`, slope `-17/16 < -1`).
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken

namespace TheoryLab.NNSubRiemannian.M45CoupledDistractor

/-! ### 1. Exact 2D Gradients, Global Convexity & `(1/2)`-Smoothness -/

/-- Exact softmax probabilities `(q₁, q₂, q_M)` for duplicate-token + distractor mass `M`. -/
noncomputable def distQ1 (M a₁ a₂ : ℝ) : ℝ :=
  Real.exp a₁ / (Real.exp a₁ + Real.exp a₂ + M)

noncomputable def distQ2 (M a₁ a₂ : ℝ) : ℝ :=
  Real.exp a₂ / (Real.exp a₁ + Real.exp a₂ + M)

noncomputable def distQM (M a₁ a₂ : ℝ) : ℝ :=
  M / (Real.exp a₁ + Real.exp a₂ + M)

lemma distQ_props {M : ℝ} (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    0 < distQ1 M a₁ a₂ ∧ 0 < distQ2 M a₁ a₂ ∧ 0 ≤ distQM M a₁ a₂ ∧
    distQ1 M a₁ a₂ + distQ2 M a₁ a₂ + distQM M a₁ a₂ = 1 := by
  have hZ : 0 < Real.exp a₁ + Real.exp a₂ + M := by positivity
  unfold distQ1 distQ2 distQM
  refine ⟨div_pos (Real.exp_pos _) hZ, div_pos (Real.exp_pos _) hZ, div_nonneg hM hZ.le, ?_⟩
  field_simp [hZ.ne']

/-- Log-sum-exp closed form of `dupDistractorCE`. -/
lemma dupDistractorCE_eq_lse {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    let π := p / (p + r)
    dupDistractorCE p r M a₁ a₂ =
      Real.log (Real.exp a₁ + Real.exp a₂ + M) - π * a₁ - (1 - π) * a₂ := by
  intro π
  have hpr : 0 < p + r := by linarith
  have hZ : 0 < Real.exp a₁ + Real.exp a₂ + M := by positivity
  have h1mπ : 1 - π = r / (p + r) := by dsimp only [π]; field_simp [hpr.ne']; ring
  unfold dupDistractorCE dupCE; dsimp only
  rw [Real.log_div (Real.exp_pos a₁).ne' hZ.ne', Real.log_exp,
    Real.log_div (Real.exp_pos a₂).ne' hZ.ne', Real.log_exp, ← h1mπ]
  change π * -(a₁ - Real.log (Real.exp a₁ + Real.exp a₂ + M)) +
    (1 - π) * -(a₂ - Real.log (Real.exp a₁ + Real.exp a₂ + M)) = _
  ring

/-- Exact 2D partial derivatives `∂L/∂a₁ = q₁ - π`, `∂L/∂a₂ = q₂ - (1 - π)`. -/
theorem hasDerivAt_dupDistractorCE {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    let π := p / (p + r)
    HasDerivAt (fun x => dupDistractorCE p r M x a₂) (distQ1 M a₁ a₂ - π) a₁ ∧
    HasDerivAt (fun y => dupDistractorCE p r M a₁ y) (distQ2 M a₁ a₂ - (1 - π)) a₂ := by
  intro π
  have hZ : 0 < Real.exp a₁ + Real.exp a₂ + M := by positivity
  constructor
  · have hfn : (fun x => dupDistractorCE p r M x a₂) = fun x =>
        Real.log (Real.exp x + Real.exp a₂ + M) - π * x - (1 - π) * a₂ :=
      funext fun x => dupDistractorCE_eq_lse hp hr hM x a₂
    rw [hfn]
    have hlog := (((Real.hasDerivAt_exp a₁).add_const (Real.exp a₂)).add_const M).log hZ.ne'
    have hlin : HasDerivAt (fun x : ℝ => π * x) π a₁ := by simpa using (hasDerivAt_id a₁).const_mul π
    exact ((hlog.sub hlin).sub_const _).congr_deriv (by unfold distQ1; ring)
  · have hfn : (fun y => dupDistractorCE p r M a₁ y) = fun y =>
        Real.log (Real.exp a₁ + Real.exp y + M) - π * a₁ - (1 - π) * y :=
      funext fun y => dupDistractorCE_eq_lse hp hr hM a₁ y
    rw [hfn]
    have hlog := (((Real.hasDerivAt_exp a₂).const_add (Real.exp a₁)).add_const M).log hZ.ne'
    have hlin : HasDerivAt (fun y : ℝ => (1 - π) * y) (1 - π) a₂ := by
      simpa using (hasDerivAt_id a₂).const_mul (1 - π)
    exact ((hlog.sub_const _).sub hlin).congr_deriv (by unfold distQ2; ring)

/-- Exact 1D directional slice `1st`/`2nd` derivatives along `t ↦ (a₁ + t v₁, a₂ + t v₂)`
and sharp `(1/2)`-smoothness descent inequality for ALL `0 < η ≤ 2`! -/
theorem dupDistractorCE_smooth_step {p r M η : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M)
    (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁ a₂ : ℝ) :
    let π := p / (p + r)
    let g₁ := distQ1 M a₁ a₂ - π
    let g₂ := distQ2 M a₁ a₂ - (1 - π)
    dupDistractorCE p r M (a₁ - η * g₁) (a₂ - η * g₂) ≤
      dupDistractorCE p r M a₁ a₂ - (η / 2) * (g₁ ^ 2 + g₂ ^ 2) := by
  intro π g₁ g₂
  have hslice_ub : ∀ v₁ v₂ : ℝ,
      dupDistractorCE p r M (a₁ + v₁) (a₂ + v₂) ≤
        dupDistractorCE p r M a₁ a₂ + (g₁ * v₁ + g₂ * v₂) + (1 / 4 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) := by
    intro v₁ v₂
    let φ : ℝ → ℝ := fun t => dupDistractorCE p r M (a₁ + t * v₁) (a₂ + t * v₂)
    let q1t : ℝ → ℝ := fun t => distQ1 M (a₁ + t * v₁) (a₂ + t * v₂)
    let q2t : ℝ → ℝ := fun t => distQ2 M (a₁ + t * v₁) (a₂ + t * v₂)
    let φ' : ℝ → ℝ := fun t => (q1t t - π) * v₁ + (q2t t - (1 - π)) * v₂
    let φ'' : ℝ → ℝ := fun t => q1t t * v₁ ^ 2 + q2t t * v₂ ^ 2 - (q1t t * v₁ + q2t t * v₂) ^ 2
    have hZ : ∀ t, 0 < Real.exp (a₁ + t * v₁) + Real.exp (a₂ + t * v₂) + M := fun t => by positivity
    have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t => by
      have hfn : φ = fun s => Real.log (Real.exp (a₁ + s * v₁) + Real.exp (a₂ + s * v₂) + M) -
          π * (a₁ + s * v₁) - (1 - π) * (a₂ + s * v₂) :=
        funext fun s => dupDistractorCE_eq_lse hp hr hM _ _
      rw [hfn]
      have hl1 : HasDerivAt (fun s : ℝ => a₁ + s * v₁) v₁ t := by
        simpa using ((hasDerivAt_id t).mul_const v₁).const_add a₁
      have hl2 : HasDerivAt (fun s : ℝ => a₂ + s * v₂) v₂ t := by
        simpa using ((hasDerivAt_id t).mul_const v₂).const_add a₂
      have he1 : HasDerivAt (fun s : ℝ => Real.exp (a₁ + s * v₁)) (Real.exp (a₁ + t * v₁) * v₁) t :=
        (Real.hasDerivAt_exp (a₁ + t * v₁)).comp t hl1
      have he2 : HasDerivAt (fun s : ℝ => Real.exp (a₂ + s * v₂)) (Real.exp (a₂ + t * v₂) * v₂) t :=
        (Real.hasDerivAt_exp (a₂ + t * v₂)).comp t hl2
      have hlog := ((he1.add he2).add_const M).log (hZ t).ne'
      refine ((hlog.sub (hl1.const_mul π)).sub (hl2.const_mul (1 - π))).congr_deriv ?_
      dsimp only [φ', q1t, q2t, distQ1, distQ2]
      have halg : ∀ e1 e2 : ℝ, e1 + e2 + M ≠ 0 →
          (e1 * v₁ + e2 * v₂) / (e1 + e2 + M) - π * v₁ - (1 - π) * v₂ =
          (e1 / (e1 + e2 + M) - π) * v₁ + (e2 / (e1 + e2 + M) - (1 - π)) * v₂ :=
        fun e1 e2 h => by field_simp [h]; ring
      exact halg _ _ (hZ t).ne'
    have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := fun t => by
      have hl1 : HasDerivAt (fun s : ℝ => a₁ + s * v₁) v₁ t := by
        simpa using ((hasDerivAt_id t).mul_const v₁).const_add a₁
      have hl2 : HasDerivAt (fun s : ℝ => a₂ + s * v₂) v₂ t := by
        simpa using ((hasDerivAt_id t).mul_const v₂).const_add a₂
      have he1 : HasDerivAt (fun s : ℝ => Real.exp (a₁ + s * v₁)) (Real.exp (a₁ + t * v₁) * v₁) t :=
        (Real.hasDerivAt_exp (a₁ + t * v₁)).comp t hl1
      have he2 : HasDerivAt (fun s : ℝ => Real.exp (a₂ + s * v₂)) (Real.exp (a₂ + t * v₂) * v₂) t :=
        (Real.hasDerivAt_exp (a₂ + t * v₂)).comp t hl2
      have hdZ := (he1.add he2).add_const M
      have hq1 : HasDerivAt q1t (q1t t * v₁ - q1t t * (q1t t * v₁ + q2t t * v₂)) t :=
        (he1.div hdZ (hZ t).ne').congr_deriv (by
          dsimp only [q1t, q2t, distQ1, distQ2]
          have halg : ∀ e1 e2 : ℝ, e1 + e2 + M ≠ 0 →
              (e1 * v₁ * (e1 + e2 + M) - e1 * (e1 * v₁ + e2 * v₂)) / (e1 + e2 + M) ^ 2 =
              e1 / (e1 + e2 + M) * v₁ - e1 / (e1 + e2 + M) * (e1 / (e1 + e2 + M) * v₁ + e2 / (e1 + e2 + M) * v₂) :=
            fun e1 e2 h => by field_simp [h]; ring
          exact halg _ _ (hZ t).ne')
      have hq2 : HasDerivAt q2t (q2t t * v₂ - q2t t * (q1t t * v₁ + q2t t * v₂)) t :=
        (he2.div hdZ (hZ t).ne').congr_deriv (by
          dsimp only [q1t, q2t, distQ1, distQ2]
          have halg : ∀ e1 e2 : ℝ, e1 + e2 + M ≠ 0 →
              (e2 * v₂ * (e1 + e2 + M) - e2 * (e1 * v₁ + e2 * v₂)) / (e1 + e2 + M) ^ 2 =
              e2 / (e1 + e2 + M) * v₂ - e2 / (e1 + e2 + M) * (e1 / (e1 + e2 + M) * v₁ + e2 / (e1 + e2 + M) * v₂) :=
            fun e1 e2 h => by field_simp [h]; ring
          exact halg _ _ (hZ t).ne')
      exact (((hq1.sub_const π).mul_const v₁).add ((hq2.sub_const (1 - π)).mul_const v₂)).congr_deriv
        (by dsimp only [φ'']; ring)
    have hφ''_le : ∀ t, φ'' t ≤ (1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) := fun t => by
      obtain ⟨hq1, hq2, hqM, hsum⟩ := distQ_props hM (a₁ + t * v₁) (a₂ + t * v₂)
      dsimp only [φ'', q1t, q2t]
      have hcross : -2 * distQ1 M (a₁ + t * v₁) (a₂ + t * v₂) * distQ2 M (a₁ + t * v₁) (a₂ + t * v₂) *
          v₁ * v₂ ≤ distQ1 M (a₁ + t * v₁) (a₂ + t * v₂) * distQ2 M (a₁ + t * v₁) (a₂ + t * v₂) *
          (v₁ ^ 2 + v₂ ^ 2) := by
        nlinarith [mul_nonneg hq1.le hq2.le, sq_nonneg (v₁ + v₂)]
      have hc1 : distQ1 M (a₁ + t * v₁) (a₂ + t * v₂) *
          (1 - distQ1 M (a₁ + t * v₁) (a₂ + t * v₂) + distQ2 M (a₁ + t * v₁) (a₂ + t * v₂)) ≤ 1 / 2 := by
        nlinarith [sq_nonneg (distQ1 M (a₁ + t * v₁) (a₂ + t * v₂) - 1 / 2)]
      have hc2 : distQ2 M (a₁ + t * v₁) (a₂ + t * v₂) *
          (1 - distQ2 M (a₁ + t * v₁) (a₂ + t * v₂) + distQ1 M (a₁ + t * v₁) (a₂ + t * v₂)) ≤ 1 / 2 := by
        nlinarith [sq_nonneg (distQ2 M (a₁ + t * v₁) (a₂ + t * v₂) - 1 / 2)]
      nlinarith [sq_nonneg v₁, sq_nonneg v₂]
    let ψ : ℝ → ℝ := fun t => φ t - φ 0 - φ' 0 * t - (1 / 4 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) * t ^ 2
    have hψ : ∀ t, HasDerivAt ψ (φ' t - φ' 0 - (1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) * t) t := fun t => by
      have h1 := ((hφ t).sub_const (φ 0)).sub (by simpa using (hasDerivAt_id t).const_mul (φ' 0))
      have h2 := ((hasDerivAt_pow 2 t).const_mul ((1 / 4 : ℝ) * (v₁ ^ 2 + v₂ ^ 2)))
      exact (h1.sub h2).congr_deriv (by ring)
    have hφ'_lip : ∀ t : ℝ, 0 ≤ t → φ' t - φ' 0 ≤ (1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) * t := fun t ht => by
      let u : ℝ → ℝ := fun s => φ' s - (1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2) * s
      have hu : ∀ s, HasDerivAt u (φ'' s - (1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2)) s := fun s =>
        (hφ' s).sub (by simpa using (hasDerivAt_id s).const_mul ((1 / 2 : ℝ) * (v₁ ^ 2 + v₂ ^ 2)))
      have hanti := antitone_of_deriv_nonpos (fun s => (hu s).differentiableAt)
        (fun s => by rw [(hu s).deriv]; linarith [hφ''_le s]) ht
      dsimp only [u] at hanti; linarith
    have hanti_ψ : AntitoneOn ψ (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hψ s).continuousAt.continuousWithinAt)
      (fun s _ => (hψ s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(hψ s).deriv]; linarith [hφ'_lip s (interior_subset hs)])
    have h1 := hanti_ψ Set.left_mem_Ici (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    dsimp only [ψ, φ, φ', q1t, q2t] at h1
    simp only [zero_mul, add_zero, one_mul, mul_zero, sub_zero, one_pow] at h1
    linarith
  have h := hslice_ub (-η * g₁) (-η * g₂)
  rw [show a₁ + -η * g₁ = a₁ - η * g₁ by ring, show a₂ + -η * g₂ = a₂ - η * g₂ by ring] at h
  have hcoeff : g₁ * (-η * g₁) + g₂ * (-η * g₂) + (1 / 4 : ℝ) * ((-η * g₁) ^ 2 + (-η * g₂) ^ 2) =
      -(η * (1 - η / 4)) * (g₁ ^ 2 + g₂ ^ 2) := by ring
  rw [add_assoc, hcoeff] at h
  have hpos : 0 ≤ g₁ ^ 2 + g₂ ^ 2 := by positivity
  nlinarith

/-! ### 2. Coupled 2-Variable `(a₁, a₂)` Discrete GD: Global Convergence & `O(1/t)` Rate -/

/-- One coupled 2-variable GD step on `dupDistractorCE p r M`. -/
noncomputable def dupDist2DStep (p r M η : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  let π := p / (p + r)
  (st.1 - η * (distQ1 M st.1 st.2 - π),
   st.2 - η * (distQ2 M st.1 st.2 - (1 - π)))

/-- Exact sum/difference update equations for `s = a₁ + a₂` and `δ = a₁ - a₂`. -/
lemma dupDist2DStep_sd {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (η a₁ a₂ : ℝ) :
    let π := p / (p + r)
    let st' := dupDist2DStep p r M η (a₁, a₂)
    let qM := distQM M a₁ a₂
    let δ := a₁ - a₂
    st'.1 + st'.2 = (a₁ + a₂) + η * qM ∧
    st'.1 - st'.2 = δ - η * (2 * (1 - qM) * (selSigmoid δ - π) - qM * (2 * π - 1)) := by
  intro π st' qM δ
  have hS : 0 < Real.exp a₁ + Real.exp a₂ := by positivity
  have hZ : 0 < Real.exp a₁ + Real.exp a₂ + M := by linarith
  have hqsum : distQ1 M a₁ a₂ + distQ2 M a₁ a₂ = 1 - qM := by
    have h := (distQ_props hM a₁ a₂).2.2.2; dsimp only [qM]; linarith
  have hq1_eq : distQ1 M a₁ a₂ = (1 - qM) * selSigmoid δ := by
    have hsig : selSigmoid δ = Real.exp a₁ / (Real.exp a₁ + Real.exp a₂) := by
      unfold selSigmoid; dsimp only [δ]
      rw [show -(a₁ - a₂) = a₂ - a₁ by ring, Real.exp_sub]
      field_simp [(Real.exp_pos a₁).ne', (Real.exp_pos a₂).ne', hS.ne']
    have h1qM : 1 - qM = (Real.exp a₁ + Real.exp a₂) / (Real.exp a₁ + Real.exp a₂ + M) := by
      dsimp only [qM, distQM]; field_simp [hZ.ne']; ring
    rw [h1qM, hsig]; unfold distQ1; field_simp [hS.ne', hZ.ne']
  have hq2_eq : distQ2 M a₁ a₂ = (1 - qM) * (1 - selSigmoid δ) := by linarith
  constructor
  · change (a₁ - η * (distQ1 M a₁ a₂ - π)) + (a₂ - η * (distQ2 M a₁ a₂ - (1 - π))) = (a₁ + a₂) + η * qM
    have h1 : 1 - (distQ1 M a₁ a₂ + distQ2 M a₁ a₂) = qM := by linarith [hqsum]
    rw [← h1]; ring
  · change (a₁ - η * (distQ1 M a₁ a₂ - π)) - (a₂ - η * (distQ2 M a₁ a₂ - (1 - π))) =
      δ - η * (2 * (1 - qM) * (selSigmoid δ - π) - qM * (2 * π - 1))
    rw [hq1_eq, hq2_eq]; dsimp only [δ]; ring

/-- Coercivity of `dupLogitCE`: `min(π, 1 - π) * |δ| ≤ dupLogitCE p r δ`. -/
lemma dupLogitCE_coercive {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    min π (1 - π) * |δ| ≤ dupLogitCE p r δ := by
  intro π
  rw [dupLogitCE_eq_lse hp hr δ]
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  rcases le_total 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ]
    have hl : δ ≤ Real.log (1 + Real.exp δ) := by
      calc δ = Real.log (Real.exp δ) := (Real.log_exp δ).symm
        _ ≤ Real.log (1 + Real.exp δ) := Real.log_le_log (Real.exp_pos δ) (by linarith)
    nlinarith [min_le_right π (1 - π)]
  · rw [abs_of_nonpos hδ]
    have hl : 0 ≤ Real.log (1 + Real.exp δ) := Real.log_nonneg (by linarith [Real.exp_pos δ])
    nlinarith [min_le_left π (1 - π)]

/-- Elementary `O(1/t)` recursion lemma: if `0 ≤ a k ≤ B` and
`a (k+1) ≤ (1 - q) a k + C / (k + 1)` for `k ≥ K0` with `0 < q ≤ 1, 0 < C`, then `a k = O(1/(k+1))`. -/
lemma affine_inv_t_general {a : ℕ → ℝ} {q C B : ℝ} {K0 : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hC : 0 < C) (hB : 0 < B)
    (ha_hi : ∀ k, a k ≤ B)
    (hstep : ∀ k, K0 ≤ k → a (k + 1) ≤ (1 - q) * a k + C / ((k : ℝ) + 1)) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ k : ℕ, a k ≤ Ca / ((k : ℝ) + 1) := by
  let K1 : ℕ := max K0 ⌈2 / q⌉₊
  let Ca : ℝ := max (2 * C / q) (B * ((K1 : ℝ) + 1))
  have hCa_pos : 0 < Ca := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Ca, hCa_pos, fun k => ?_⟩
  induction k with
  | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      have h1 : B ≤ B * ((K1 : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) K1]
      exact (ha_hi 0).trans (h1.trans (le_max_right _ _))
  | succ k ih =>
      by_cases hlt : k + 1 ≤ K1
      · have hk1 : ((k + 1 : ℕ) : ℝ) + 1 ≤ (K1 : ℝ) + 1 := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hlt
          linarith
        have hle : B * (((k + 1 : ℕ) : ℝ) + 1) ≤ Ca :=
          (mul_le_mul_of_nonneg_left hk1 hB.le).trans (le_max_right _ _)
        exact (ha_hi (k + 1)).trans ((le_div_iff₀ (by positivity)).mpr hle)
      · push_neg at hlt
        have hk_ge : K1 ≤ k := Nat.le_of_lt_succ hlt
        have hk_K0 : K0 ≤ k := le_trans (le_max_left _ _) hk_ge
        have hk_ceil : 2 / q ≤ (k : ℝ) :=
          (Nat.le_ceil (2 / q)).trans (by exact_mod_cast le_trans (le_max_right _ _) hk_ge)
        have hqC : C ≤ (q / 2) * Ca := by
          have h1 : 2 * C / q ≤ Ca := le_max_left _ _
          have h2 : 2 * C ≤ Ca * q := (div_le_iff₀ hq0).mp h1
          linarith
        have hcomb : a (k + 1) ≤ (1 - q / 2) * (Ca / ((k : ℝ) + 1)) := by
          have h1 := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - q by linarith)
          have h2 : C / ((k : ℝ) + 1) ≤ ((q / 2) * Ca) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right hqC (by positivity)
          linarith [hstep k hk_K0, show ((q / 2) * Ca) / ((k : ℝ) + 1) = (q / 2) * (Ca / ((k : ℝ) + 1)) by ring]
        refine hcomb.trans ?_
        push_cast
        have hp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hp2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num,
          show (1 - q / 2) * (Ca / ((k : ℝ) + 1)) = ((1 - q / 2) * Ca) / ((k : ℝ) + 1) by ring,
          div_le_div_iff₀ hp1 hp2]
        have hqk : 2 ≤ q * (k : ℝ) := ((div_le_iff₀ hq0).mp hk_ceil).trans_eq (mul_comm _ _)
        nlinarith [hCa_pos, hq0]

set_option maxHeartbeats 800000 in
/-- **Global Coupled 2-Variable `(a₁, a₂)` Distractor GD Convergence & Exact `O(1/t)` Excess Risk**:
For ALL `p, r, M > 0`, ALL **`0 < η ≤ 2`**, and ALL asymmetric initializations **`(a₁⁰, a₂⁰) ∈ ℝ²`**:
1. Monotone loss descent `L_{t+1} ≤ L_t`;
2. Strict common-mode growth `a₁(t) + a₂(t) → +∞`, `e^{a₁(t)} + e^{a₂(t)} → +∞`, `q_M(t) → 0`;
3. Exact `O(1 / (t + 1))` margin error `|δ_t - log(p / r)| ≤ C_δ / (t + 1)` and exact
   `O(1 / (t + 1))` total excess risk `L_t - binEntropy π ≤ C_L / (t + 1)`;
4. Global convergence `δ_t → log(p / r)`, `q₁(t) → π`, `q₂(t) → 1 - π`, `L_t → binEntropy π`,
   and finite-time Top-1 sign flip `a₁(t) > a₂(t)` whenever `p > r`! -/
theorem dupDistractor2D_gd_global_conv_and_rate {p r M η : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁₀ a₂₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (dupDist2DStep p r M η)^[t] (a₁₀, a₂₀)
    let s := fun t => (st t).1 + (st t).2
    let δ := fun t => (st t).1 - (st t).2
    let L := fun t => dupDistractorCE p r M (st t).1 (st t).2
    (∀ t : ℕ, L (t + 1) ≤ L t) ∧
    (∀ t : ℕ, s t < s (t + 1)) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => distQM M (st t).1 (st t).2) atTop (𝓝 0) ∧
    Tendsto δ atTop (𝓝 (Real.log (p / r))) ∧
    Tendsto (fun t => distQ1 M (st t).1 (st t).2) atTop (𝓝 π) ∧
    Tendsto (fun t => distQ2 M (st t).1 (st t).2) atTop (𝓝 (1 - π)) ∧
    Tendsto L atTop (𝓝 (binEntropy π)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      |δ t - Real.log (p / r)| ≤ C / ((t : ℝ) + 1) ∧ L t - binEntropy π ≤ C / ((t : ℝ) + 1)) ∧
    (r < p → ∃ T : ℕ, ∀ t ≥ T, (st t).2 < (st t).1) := by
  intro π st s δ L
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hmin_pos : 0 < min π (1 - π) := lt_min hπ0 (by linarith)
  have hst_succ : ∀ t, st (t + 1) = dupDist2DStep p r M η (st t) := fun t =>
    Function.iterate_succ_apply' (dupDist2DStep p r M η) t (a₁₀, a₂₀)
  -- (1) Monotone loss descent
  have hdesc : ∀ t : ℕ, L (t + 1) ≤ L t := fun t => by
    dsimp only [L]; rw [hst_succ t]
    have hsm := dupDistractorCE_smooth_step hp hr hM.le hη0 hη2 (st t).1 (st t).2
    have hnn : 0 ≤ (η / 2) * ((distQ1 M (st t).1 (st t).2 - π) ^ 2 +
        (distQ2 M (st t).1 (st t).2 - (1 - π)) ^ 2) := by positivity
    dsimp only [dupDist2DStep]; linarith
  have hL_le0 : ∀ t : ℕ, L t ≤ L 0 := antitone_nat_of_succ_le hdesc |> fun h t => h (Nat.zero_le t)
  have hL0_pos : 0 < L 0 := by
    have h1 : 0 ≤ binEntropy π := by
      unfold binEntropy
      have h1m : 0 < 1 - π := by linarith
      nlinarith [Real.log_nonpos hπ0.le hπ1.le, Real.log_nonpos h1m.le (by linarith : 1 - π ≤ 1)]
    exact lt_of_le_of_lt h1 (dupDistractorCE_no_finite_min hp hr hM (st 0).1 (st 0).2)
  -- (2) Uniform relative-margin confinement `|δ t| ≤ D`
  set D : ℝ := L 0 / min π (1 - π)
  have hD_pos : 0 < D := div_pos hL0_pos hmin_pos
  have hδ_bdd : ∀ t : ℕ, |δ t| ≤ D := fun t => by
    have hdecomp := dupDistractorCE_decomp hp hr hM.le (st t).1 (st t).2
    have hpen_nn : 0 ≤ Real.log (1 + M / (Real.exp (st t).1 + Real.exp (st t).2)) :=
      Real.log_nonneg (by linarith [div_nonneg hM.le (by positivity : 0 ≤ Real.exp (st t).1 + Real.exp (st t).2)])
    have hco := dupLogitCE_coercive hp hr (δ t)
    have hbd : min π (1 - π) * |δ t| ≤ L 0 := by dsimp only [L] at hL_le0; linarith [hL_le0 t]
    exact (le_div_iff₀' hmin_pos).mpr hbd
  -- (3) Strict monotone common-mode growth `s t → +∞`
  have hs_step : ∀ t : ℕ, s (t + 1) = s t + η * distQM M (st t).1 (st t).2 := fun t => by
    dsimp only [s]; rw [hst_succ t]; exact (dupDist2DStep_sd hp hr hM.le η (st t).1 (st t).2).1
  have hs_strict : ∀ t : ℕ, s t < s (t + 1) := fun t => by
    rw [hs_step t]
    have hq : 0 < distQM M (st t).1 (st t).2 := div_pos hM (by positivity)
    linarith [mul_pos hη0 hq]
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun t => (hs_strict t).le
  have hs_top : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    by_contra hno; push_neg at hno
    have hbdd : ∀ t, s t < B := fun t => by
      obtain ⟨m, hm, hlt⟩ := hno t; exact lt_of_le_of_lt (hs_mono hm) hlt
    set Zmax : ℝ := 2 * Real.exp ((B + D) / 2) + M
    set c : ℝ := η * (M / Zmax)
    have hZmax_pos : 0 < Zmax := by positivity
    have hc_pos : 0 < c := by positivity
    have hstep_lb : ∀ t, c ≤ s (t + 1) - s t := fun t => by
      rw [hs_step t]
      have ha1 : (st t).1 ≤ (B + D) / 2 := by
        have := (abs_le.mp (hδ_bdd t)).2; linarith [hbdd t]
      have ha2 : (st t).2 ≤ (B + D) / 2 := by
        have := (abs_le.mp (hδ_bdd t)).1; linarith [hbdd t]
      have hZ_le : Real.exp (st t).1 + Real.exp (st t).2 + M ≤ Zmax := by
        dsimp only [Zmax]; linarith [Real.exp_le_exp.mpr ha1, Real.exp_le_exp.mpr ha2]
      have hq_ge : M / Zmax ≤ distQM M (st t).1 (st t).2 :=
        div_le_div_of_nonneg_left hM.le (by positivity) hZ_le
      dsimp only [c]; linarith [mul_le_mul_of_nonneg_left hq_ge hη0.le]
    have hlin : ∀ t : ℕ, s 0 + (t : ℝ) * c ≤ s t := fun t => by
      induction t with
      | zero => simp
      | succ t ih => push_cast; linarith [hstep_lb t]
    obtain ⟨t, ht⟩ := exists_nat_gt ((B - s 0) / c)
    have : B - s 0 < (t : ℝ) * c := (div_lt_iff₀ hc_pos).mp ht
    linarith [hlin t, hbdd t]
  -- (4) Exact linear growth of `e^{s t / 2} = Ω(t + 1)` → `qM t = O(1 / (t + 1))`!
  have hsum_exp_bounds : ∀ t : ℕ,
      2 * Real.exp (s t / 2) ≤ Real.exp (st t).1 + Real.exp (st t).2 ∧
      Real.exp (st t).1 + Real.exp (st t).2 ≤ 2 * Real.exp (D / 2) * Real.exp (s t / 2) := fun t => by
    have h1 : (st t).1 = s t / 2 + δ t / 2 := by dsimp only [s, δ]; ring
    have h2 : (st t).2 = s t / 2 - δ t / 2 := by dsimp only [s, δ]; ring
    constructor
    · have hprod : Real.exp (st t).1 * Real.exp (st t).2 = Real.exp (s t / 2) ^ 2 := by
        rw [← Real.exp_add, sq, ← Real.exp_add]; congr 1; dsimp only [s]; ring
      nlinarith [sq_nonneg (Real.exp (st t).1 - Real.exp (st t).2),
        Real.exp_pos (st t).1, Real.exp_pos (st t).2, Real.exp_pos (s t / 2)]
    · have hd := abs_le.mp (hδ_bdd t)
      have he1 : Real.exp (st t).1 ≤ Real.exp (D / 2) * Real.exp (s t / 2) := by
        rw [h1, Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hd.2])) (Real.exp_pos _).le
      have he2 : Real.exp (st t).2 ≤ Real.exp (D / 2) * Real.exp (s t / 2) := by
        rw [h2, show s t / 2 - δ t / 2 = s t / 2 + (-δ t / 2) by ring, Real.exp_add, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [hd.1])) (Real.exp_pos _).le
      linarith
  have hev_M : ∀ᶠ t in atTop, M ≤ 2 * Real.exp (D / 2) * Real.exp (s t / 2) ∧ 0 ≤ s t := by
    have h1 : Tendsto (fun t => Real.exp (s t / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (hs_top.atTop_div_const (by norm_num))
    exact (h1.eventually_ge_atTop (M / (2 * Real.exp (D / 2)))).and (hs_top.eventually_ge_atTop 0) |>.mono
      fun t ⟨ht1, ht2⟩ => ⟨by
        have hpos : 0 < 2 * Real.exp (D / 2) := by positivity
        linarith [(div_le_iff₀' hpos).mp ht1], ht2⟩
  obtain ⟨T0, hT0⟩ := hev_M.exists_forall_of_atTop
  set αs : ℝ := η * M / (8 * Real.exp (D / 2))
  have hαs_pos : 0 < αs := by positivity
  have hexp_s_lin : ∀ j : ℕ, 1 + αs * (j : ℝ) ≤ Real.exp (s (T0 + j) / 2) := by
    intro j; induction j with
    | zero =>
        simp only [Nat.add_zero, Nat.cast_zero, mul_zero, add_zero]
        exact Real.one_le_exp (by linarith [(hT0 T0 le_rfl).2])
    | succ j ih =>
        have hinfo := hT0 (T0 + j) (Nat.le_add_right T0 j)
        have hZ_le : Real.exp (st (T0 + j)).1 + Real.exp (st (T0 + j)).2 + M ≤
            4 * Real.exp (D / 2) * Real.exp (s (T0 + j) / 2) := by
          linarith [(hsum_exp_bounds (T0 + j)).2, hinfo.1]
        have hΔ_ge : η * M / (4 * Real.exp (D / 2) * Real.exp (s (T0 + j) / 2)) ≤
            s (T0 + j + 1) - s (T0 + j) := by
          rw [hs_step (T0 + j)]
          have := div_le_div_of_nonneg_left hM.le (by positivity) hZ_le
          have := mul_le_mul_of_nonneg_left this hη0.le
          dsimp only [distQM]; linarith [show η * (M / (4 * Real.exp (D / 2) * Real.exp (s (T0 + j) / 2))) = η * M / (4 * Real.exp (D / 2) * Real.exp (s (T0 + j) / 2)) by ring]
        have hstep : Real.exp (s (T0 + j) / 2) + αs ≤ Real.exp (s (T0 + j + 1) / 2) := by
          have hm : Real.exp (s (T0 + j + 1) / 2) =
              Real.exp (s (T0 + j) / 2) * Real.exp ((s (T0 + j + 1) - s (T0 + j)) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have he : 1 + (s (T0 + j + 1) - s (T0 + j)) / 2 ≤
              Real.exp ((s (T0 + j + 1) - s (T0 + j)) / 2) := by
            linarith [Real.add_one_le_exp ((s (T0 + j + 1) - s (T0 + j)) / 2)]
          have hpos : 0 < Real.exp (s (T0 + j) / 2) := Real.exp_pos _
          have hmul : Real.exp (s (T0 + j) / 2) *
              (η * M / (4 * Real.exp (D / 2) * Real.exp (s (T0 + j) / 2)) / 2) = αs := by
            dsimp only [αs]; field_simp [hpos.ne', (Real.exp_pos (D / 2)).ne']; ring
          rw [hm]; nlinarith
        rw [show T0 + (j + 1) = T0 + j + 1 by omega]; push_cast; linarith
  -- Deduce `M / (e^{a1} + e^{a2}) ≤ Cq / (t + 1)` and `qM t ≤ Cq / (t + 1)` for ALL `t`!
  set Cq : ℝ := max (M / (2 * Real.exp (s 0 / 2)) * ((T0 : ℝ) + 1)) (max (M * ((T0 : ℝ) + 1) / 2) (M / (2 * αs)))
  have hCq_pos : 0 < Cq := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  have hratio_ub : ∀ t : ℕ, M / (Real.exp (st t).1 + Real.exp (st t).2) ≤ Cq / ((t : ℝ) + 1) := fun t => by
    by_cases ht : t ≤ T0
    · have h1 : M / (Real.exp (st t).1 + Real.exp (st t).2) ≤ M / (2 * Real.exp (s 0 / 2)) :=
        div_le_div_of_nonneg_left hM.le (by positivity)
          ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs_mono (Nat.zero_le t)]))
            (by norm_num)).trans (hsum_exp_bounds t).1)
      have h2 : (t : ℝ) + 1 ≤ (T0 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right ht 1
      have h3 : M / (2 * Real.exp (s 0 / 2)) ≤ Cq / ((t : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_max_left _ _)
      exact h1.trans h3
    · push_neg at ht
      set j := t - T0
      have htj : t = T0 + j := (Nat.add_sub_of_le ht.le).symm
      rw [htj]
      have hl : 1 + αs * (j : ℝ) ≤ Real.exp (s (T0 + j) / 2) := hexp_s_lin j
      have hlo : 2 * (1 + αs * (j : ℝ)) ≤ Real.exp (st (T0 + j)).1 + Real.exp (st (T0 + j)).2 :=
        (mul_le_mul_of_nonneg_left hl (by norm_num)).trans (hsum_exp_bounds (T0 + j)).1
      refine (div_le_div_of_nonneg_left hM.le (by positivity) hlo).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : M ≤ 2 * αs * Cq :=
        ((div_le_iff₀ (by positivity : 0 < 2 * αs)).mp ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (by ring)
      have h3 : M * ((T0 : ℝ) + 1) ≤ 2 * Cq := by
        linarith [(le_max_left (M * ((T0 : ℝ) + 1) / 2) (M / (2 * αs))).trans (le_max_right _ _)]
      push_cast; nlinarith
  have hqM_ub : ∀ t : ℕ, distQM M (st t).1 (st t).2 ≤ Cq / ((t : ℝ) + 1) := fun t =>
    (div_le_div_of_nonneg_left hM.le (by positivity) (by linarith : Real.exp (st t).1 + Real.exp (st t).2 ≤
      Real.exp (st t).1 + Real.exp (st t).2 + M)).trans (hratio_ub t)
  have hqM_lim : Tendsto (fun t => distQM M (st t).1 (st t).2) atTop (𝓝 0) :=
    squeeze_zero (fun t => (distQ_props hM.le _ _).2.2.1) hqM_ub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  -- (5) Margin error contraction `|δ t - δ*| = O(1 / (t + 1))`
  set δs : ℝ := Real.log (p / r)
  have hsig_δs : selSigmoid δs = π := by
    unfold selSigmoid; dsimp only [δs, π]
    rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
    field_simp [hp.ne', hr.ne', hpr.ne']
  set D' : ℝ := max D |δs|
  have hsig_lb : ∃ cD : ℝ, 0 < cD ∧ cD ≤ 1 / 4 ∧
      ∀ z : ℝ, |z| ≤ D' → cD ≤ selSigmoid z * (1 - selSigmoid z) := by
    set cD : ℝ := min (1 / 4 : ℝ) (selSigmoid (-D') * (1 - selSigmoid D'))
    have hs1 : 0 < selSigmoid (-D') := (selSigmoid_bounds (-D')).1
    have hs2 : 0 < 1 - selSigmoid D' := by linarith [(selSigmoid_bounds D').2]
    refine ⟨cD, lt_min (by norm_num) (mul_pos hs1 hs2), min_le_left _ _, fun z hz => ?_⟩
    have hlo : -D' ≤ z := (abs_le.mp hz).1
    have hhi : z ≤ D' := (abs_le.mp hz).2
    have hm1 : selSigmoid (-D') ≤ selSigmoid z :=
      (monotone_of_deriv_nonneg
        (fun x => (hasDerivAt_selSigmoid x).differentiableAt)
        (fun x => by rw [(hasDerivAt_selSigmoid x).deriv]; have := selSigmoid_bounds x; nlinarith)) hlo
    have hm2 : selSigmoid z ≤ selSigmoid D' :=
      (monotone_of_deriv_nonneg
        (fun x => (hasDerivAt_selSigmoid x).differentiableAt)
        (fun x => by rw [(hasDerivAt_selSigmoid x).deriv]; have := selSigmoid_bounds x; nlinarith)) hhi
    exact (min_le_right _ _).trans (mul_le_mul hm1 (by linarith) hs2.le (selSigmoid_bounds z).1.le)
  obtain ⟨cD, hcD_pos, hcD_hi, hcD_lb⟩ := hsig_lb
  have hqM_half : ∀ᶠ t in atTop, distQM M (st t).1 (st t).2 ≤ 1 / 2 :=
    hqM_lim.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨T1, hT1⟩ := hqM_half.exists_forall_of_atTop
  have hδ_step_bd : ∀ t : ℕ, T1 ≤ t →
      |δ (t + 1) - δs| ≤ (1 - η * cD) * |δ t - δs| + η * (Cq / ((t : ℝ) + 1)) := fun t ht => by
    have hd_eq : δ (t + 1) = δ t - η * (2 * (1 - distQM M (st t).1 (st t).2) * (selSigmoid (δ t) - π) -
        distQM M (st t).1 (st t).2 * (2 * π - 1)) := by
      dsimp only [δ]; rw [hst_succ t]; exact (dupDist2DStep_sd hp hr hM.le η (st t).1 (st t).2).2
    have hq_le : distQM M (st t).1 (st t).2 ≤ 1 / 2 := hT1 t ht
    have hq_nn : 0 ≤ distQM M (st t).1 (st t).2 := (distQ_props hM.le _ _).2.2.1
    have hm_band : ∃ m : ℝ, cD ≤ m ∧ m ≤ 1 / 4 ∧ selSigmoid (δ t) - π = m * (δ t - δs) := by
      rw [← hsig_δs]
      rcases lt_trichotomy (δ t) δs with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope selSigmoid
          (fun x => selSigmoid x * (1 - selSigmoid x)) hlt
          (fun x _ => (hasDerivAt_selSigmoid x).continuousAt.continuousWithinAt)
          (fun x _ => hasDerivAt_selSigmoid x)
        have hξ_bd : |ξ| ≤ D' := abs_le.mpr ⟨by linarith [(abs_le.mp (hδ_bdd t)).1, le_max_left D |δs|, hξ.1],
          by linarith [le_abs_self δs, le_max_right D |δs|, hξ.2]⟩
        refine ⟨selSigmoid ξ * (1 - selSigmoid ξ), hcD_lb ξ hξ_bd,
          by nlinarith [sq_nonneg (selSigmoid ξ - 1 / 2)], ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hm
        linarith
      · exact ⟨cD, le_rfl, hcD_hi, by rw [heq]; ring⟩
      · obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope selSigmoid
          (fun x => selSigmoid x * (1 - selSigmoid x)) hgt
          (fun x _ => (hasDerivAt_selSigmoid x).continuousAt.continuousWithinAt)
          (fun x _ => hasDerivAt_selSigmoid x)
        have hξ_bd : |ξ| ≤ D' := abs_le.mpr ⟨by linarith [neg_abs_le δs, le_max_right D |δs|, hξ.1],
          by linarith [(abs_le.mp (hδ_bdd t)).2, le_max_left D |δs|, hξ.2]⟩
        refine ⟨selSigmoid ξ * (1 - selSigmoid ξ), hcD_lb ξ hξ_bd,
          by nlinarith [sq_nonneg (selSigmoid ξ - 1 / 2)], ?_⟩
        have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hm
        linarith
    obtain ⟨m, hm_lo, hm_hi, hm_eq⟩ := hm_band
    have hcoeff_nn : 0 ≤ 1 - 2 * η * (1 - distQM M (st t).1 (st t).2) * m := by
      have h1 : (1 - distQM M (st t).1 (st t).2) * m ≤ 1 * (1 / 4) :=
        mul_le_mul (by linarith) hm_hi (by linarith [hcD_pos]) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * η)
      linarith
    have hcoeff_ub : 1 - 2 * η * (1 - distQM M (st t).1 (st t).2) * m ≤ 1 - η * cD := by
      have h1 : (1 / 2 : ℝ) * cD ≤ (1 - distQM M (st t).1 (st t).2) * m :=
        mul_le_mul (by linarith [hT1 t ht]) hm_lo hcD_pos.le (by linarith [hT1 t ht])
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * η)
      linarith
    have hrew : δ (t + 1) - δs =
        (1 - 2 * η * (1 - distQM M (st t).1 (st t).2) * m) * (δ t - δs) +
          η * distQM M (st t).1 (st t).2 * (2 * π - 1) := by
      rw [hd_eq, hm_eq]; ring
    have h2π : |2 * π - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |δ (t + 1) - δs|
        ≤ |(1 - 2 * η * (1 - distQM M (st t).1 (st t).2) * m) * (δ t - δs)| +
            |η * distQM M (st t).1 (st t).2 * (2 * π - 1)| := by rw [hrew]; exact abs_add_le _ _
      _ = (1 - 2 * η * (1 - distQM M (st t).1 (st t).2) * m) * |δ t - δs| +
            η * distQM M (st t).1 (st t).2 * |2 * π - 1| := by
            rw [abs_mul, abs_of_nonneg hcoeff_nn, abs_mul, abs_of_nonneg (mul_nonneg hη0.le hq_nn)]
      _ ≤ (1 - η * cD) * |δ t - δs| + η * distQM M (st t).1 (st t).2 * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hcoeff_ub (abs_nonneg _))
              (mul_le_mul_of_nonneg_left h2π (mul_nonneg hη0.le hq_nn))
      _ ≤ (1 - η * cD) * |δ t - δs| + η * (Cq / ((t : ℝ) + 1)) := by
            rw [mul_one]; linarith [mul_le_mul_of_nonneg_left (hqM_ub t) hη0.le]
  have hδ_hi : ∀ t, |δ t - δs| ≤ 2 * D' := fun t => by
    have h1 : |δ t| ≤ D' := (hδ_bdd t).trans (le_max_left _ _)
    have h2 : |δs| ≤ D' := le_max_right _ _
    have := abs_sub (δ t) δs; linarith
  have hD'_pos : 0 < 2 * D' := by linarith [le_max_left D |δs|]
  obtain ⟨Cδ, hCδ_pos, hδ_ub⟩ := affine_inv_t_general (a := fun t => |δ t - δs|)
    (q := η * cD) (C := η * Cq) (B := 2 * D') (K0 := T1)
    (mul_pos hη0 hcD_pos) (by nlinarith) (mul_pos hη0 hCq_pos) hD'_pos hδ_hi
    (fun t ht => by simpa [mul_div_assoc] using hδ_step_bd t ht)
  -- (6) `KL = O(1/(t+1)²)` and total excess risk `L t - binEntropy π ≤ C / (t + 1)`!
  have hkl_ub : ∀ t : ℕ, dupLogitCE p r (δ t) - binEntropy π ≤ (1 / 8 : ℝ) * (δ t - δs) ^ 2 := fun t => by
    have hmin_eq : dupLogitCE p r δs = binEntropy π := by
      rw [dupLogitCE_eq_lse hp hr δs]; unfold binEntropy
      have h1m : 1 - π = r / (p + r) := by dsimp only [π]; field_simp [hpr.ne']; ring
      have he : Real.exp δs = p / r := Real.exp_log (div_pos hp hr)
      have h1e : 1 + Real.exp δs = (p + r) / r := by rw [he]; field_simp [hr.ne']; ring
      rw [h1e, Real.log_div hpr.ne' hr.ne',
        show δs = Real.log p - Real.log r from Real.log_div hp.ne' hr.ne', h1m]
      dsimp only [π]
      rw [Real.log_div hp.ne' hpr.ne', Real.log_div hr.ne' hpr.ne']
      field_simp [hpr.ne']; ring
    let φ : ℝ → ℝ := fun x => dupLogitCE p r x - binEntropy π - (1 / 8 : ℝ) * (x - δs) ^ 2
    have hφ : ∀ x, HasDerivAt φ (selSigmoid x - π - (1 / 4 : ℝ) * (x - δs)) x := fun x => by
      have h1 := ((hasDerivAt_dupLogitCE hp hr x).1).sub_const (binEntropy π)
      have h2 := (((hasDerivAt_id x).sub_const δs).pow 2).const_mul (1 / 8 : ℝ)
      exact (h1.sub h2).congr_deriv (by simp only [Nat.cast_ofNat, mul_one, id_eq]; ring)
    have hsig_lip : ∀ x : ℝ, (δs ≤ x → selSigmoid x - π ≤ (1 / 4 : ℝ) * (x - δs)) ∧
        (x ≤ δs → (1 / 4 : ℝ) * (x - δs) ≤ selSigmoid x - π) := fun x => by
      rw [← hsig_δs]
      let u : ℝ → ℝ := fun s => selSigmoid s - (1 / 4 : ℝ) * s
      have hu : ∀ s, HasDerivAt u (selSigmoid s * (1 - selSigmoid s) - 1 / 4) s := fun s =>
        (hasDerivAt_selSigmoid s).sub (by simpa using (hasDerivAt_id s).const_mul (1 / 4 : ℝ))
      have hanti : Antitone u := antitone_of_deriv_nonpos (fun s => (hu s).differentiableAt)
        (fun s => by rw [(hu s).deriv]; nlinarith [sq_nonneg (selSigmoid s - 1 / 2)])
      exact ⟨fun h => by have := hanti h; dsimp only [u] at this; linarith,
             fun h => by have := hanti h; dsimp only [u] at this; linarith⟩
    have hφ_le : φ (δ t) ≤ φ δs := by
      rcases le_total δs (δ t) with hle | hge
      · exact antitoneOn_of_deriv_nonpos (convex_Ici δs)
          (fun s _ => (hφ s).continuousAt.continuousWithinAt)
          (fun s _ => (hφ s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hφ s).deriv]; linarith [(hsig_lip s).1 (interior_subset hs)])
          Set.left_mem_Ici hle hle
      · exact monotoneOn_of_deriv_nonneg (convex_Iic δs)
          (fun s _ => (hφ s).continuousAt.continuousWithinAt)
          (fun s _ => (hφ s).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [(hφ s).deriv]; linarith [(hsig_lip s).2 (le_of_lt (by simpa [interior_Iic] using hs))])
          hge Set.right_mem_Iic hge
    have hφ0 : φ δs = 0 := by simp [φ, hmin_eq]
    dsimp only [φ] at hφ_le; linarith
  set Ctot : ℝ := max Cδ (Cq + Cδ ^ 2 / 8)
  have hCtot_pos : 0 < Ctot := lt_of_lt_of_le hCδ_pos (le_max_left _ _)
  have hrate : ∀ t : ℕ, |δ t - δs| ≤ Ctot / ((t : ℝ) + 1) ∧ L t - binEntropy π ≤ Ctot / ((t : ℝ) + 1) := fun t => by
    have hd := hδ_ub t
    refine ⟨hd.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)), ?_⟩
    have hdecomp := dupDistractorCE_decomp hp hr hM.le (st t).1 (st t).2
    have hlog_le : Real.log (1 + M / (Real.exp (st t).1 + Real.exp (st t).2)) ≤
        M / (Real.exp (st t).1 + Real.exp (st t).2) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + M / (Real.exp (st t).1 + Real.exp (st t).2))
      linarith
    have hkl : dupLogitCE p r (δ t) - binEntropy π ≤ (Cδ ^ 2 / 8) / ((t : ℝ) + 1) := by
      have hsq : (δ t - δs) ^ 2 ≤ (Cδ / ((t : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs (δ t - δs)]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      have hdiv : (Cδ / ((t : ℝ) + 1)) ^ 2 ≤ Cδ ^ 2 / ((t : ℝ) + 1) := by
        rw [div_pow]; refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
        have : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
        nlinarith
      linarith [hkl_ub t, show (1 / 8 : ℝ) * (Cδ ^ 2 / ((t : ℝ) + 1)) = (Cδ ^ 2 / 8) / ((t : ℝ) + 1) by ring]
    have hsum : L t - binEntropy π ≤ (Cq + Cδ ^ 2 / 8) / ((t : ℝ) + 1) := by
      dsimp only [L]; rw [hdecomp]; linarith [hratio_ub t,
        show (Cq + Cδ ^ 2 / 8) / ((t : ℝ) + 1) = Cq / ((t : ℝ) + 1) + (Cδ ^ 2 / 8) / ((t : ℝ) + 1) by ring]
    exact hsum.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  -- (7) Convergence limits & finite-time Top-1 sign flip
  have hδ_lim : Tendsto δ atTop (𝓝 δs) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => by simpa [Real.norm_eq_abs] using (hrate t).1)
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hsig_lim : Tendsto (fun t => selSigmoid (δ t)) atTop (𝓝 π) := by
    have hc : Continuous selSigmoid := continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_selSigmoid x).continuousAt
    exact hsig_δs ▸ hc.tendsto δs |>.comp hδ_lim
  have hq1_lim : Tendsto (fun t => distQ1 M (st t).1 (st t).2) atTop (𝓝 π) := by
    have heq : (fun t => distQ1 M (st t).1 (st t).2) =
        fun t => (1 - distQM M (st t).1 (st t).2) * selSigmoid (δ t) := funext fun t => by
      have hS : 0 < Real.exp (st t).1 + Real.exp (st t).2 := by positivity
      have hZ : 0 < Real.exp (st t).1 + Real.exp (st t).2 + M := by linarith
      have hsig : selSigmoid (δ t) = Real.exp (st t).1 / (Real.exp (st t).1 + Real.exp (st t).2) := by
        unfold selSigmoid; dsimp only [δ]
        rw [show -((st t).1 - (st t).2) = (st t).2 - (st t).1 by ring, Real.exp_sub]
        field_simp [(Real.exp_pos _).ne', (Real.exp_pos _).ne', hS.ne']
      rw [hsig]; unfold distQ1 distQM; field_simp [hS.ne', hZ.ne']; ring
    rw [heq]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hqM_lim).mul hsig_lim
  have hq2_lim : Tendsto (fun t => distQ2 M (st t).1 (st t).2) atTop (𝓝 (1 - π)) := by
    have heq : (fun t => distQ2 M (st t).1 (st t).2) =
        fun t => 1 - distQM M (st t).1 (st t).2 - distQ1 M (st t).1 (st t).2 := funext fun t => by
      linarith [(distQ_props hM.le (st t).1 (st t).2).2.2.2]
    rw [heq]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hqM_lim).sub hq1_lim
  have hL_lim : Tendsto L atTop (𝓝 (binEntropy π)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := binEntropy π)).add
        ((tendsto_const_nhds (x := Ctot)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun t => (dupDistractorCE_no_finite_min hp hr hM (st t).1 (st t).2).le)
      (fun t => by linarith [(hrate t).2])
  have hflip : r < p → ∃ T : ℕ, ∀ t ≥ T, (st t).2 < (st t).1 := fun hlt => by
    have hpos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hlt)
    obtain ⟨T, hT⟩ := (hδ_lim.eventually (Ioi_mem_nhds hpos)).exists_forall_of_atTop
    exact ⟨T, fun t ht => by linarith [hT t ht]⟩
  exact ⟨hdesc, hs_strict, hs_top, hqM_lim, hδ_lim, hq1_lim, hq2_lim, hL_lim, ⟨Ctot, hCtot_pos, hrate⟩, hflip⟩

/-! ### 3. General `p ≠ r` EoS Instability (`η_c = 2 / (π(1 - π))`) & Factored Saddle -/

/-- **General Asymmetric `p ≠ r` Hessian-Edge Instability**:
for ALL `p, r > 0` (`π = p / (p + r)`) and ALL `η > 2 / (π (1 - π))`,
the GD map `g(δ) = δ - η (σ(δ) - π)` fixes `δ* = log(p / r)` with multiplier
`g'(δ*) = 1 - η π (1 - π) < -1` (strict linear instability, recovering `η = 8` at `p = r`!). -/
theorem dupLogitCE_asym_eos_instability {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη : 2 / ((p / (p + r)) * (1 - p / (p + r))) < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let g := fun δ => δ - η * (selSigmoid δ - π)
    g δs = δs ∧
    HasDerivAt g (1 - η * (π * (1 - π))) δs ∧
    1 - η * (π * (1 - π)) < -1 := by
  intro π δs g
  have hpr : 0 < p + r := by linarith
  have hπ_pos : 0 < π * (1 - π) := mul_pos (div_pos hp hpr)
    (by dsimp only [π]; linarith [(div_lt_one hpr).mpr (by linarith : p < p + r)])
  have hsig : selSigmoid δs = π := by
    unfold selSigmoid; dsimp only [δs, π]
    rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
    field_simp [hp.ne', hr.ne', hpr.ne']
  refine ⟨by dsimp only [g]; rw [hsig]; ring, ?_, ?_⟩
  · have hd := (hasDerivAt_id δs).sub (((hasDerivAt_selSigmoid δs).sub_const π).const_mul η)
    exact hd.congr_deriv (by rw [hsig])
  · have hmul : 2 < η * (π * (1 - π)) := (div_lt_iff₀ hπ_pos).mp hη
    linarith

/-- **Exact Factored Zero-Init Saddle** (closing `M44` Role 3 note):
`(0, 0)` is a stationary fixed point of factored `(α, w)` GD at loss `log 2` for ALL `p, r, η`. -/
theorem factoredDup_zero_init_saddle {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (η : ℝ) :
    let gα := fun α w => w * (selSigmoid (w * α) - p / (p + r))
    let gw := fun α w => α * (selSigmoid (w * α) - p / (p + r))
    (0 - η * gα 0 0, 0 - η * gw 0 0) = (0, 0) ∧
    dupLogitCE p r (0 * 0) = Real.log 2 := by
  refine ⟨by simp, ?_⟩
  rw [zero_mul, dupLogitCE_eq_lse hp hr 0]; simp; norm_num

/-! ### 4. Concrete Witnesses -/

/-- **M45 Concrete Witnesses**:
1. Coupled asymmetric distractor-bearing duplicate-token GD: `p = 3, r = 1, M = 2, η = 1`,
   wrong-majority asymmetric init `(-2, 0)` (`δ₀ = -2 < 0`): proves `a₁ + a₂ → +∞`, `δ_t → log 3`,
   finite-time Top-1 flip `a₁(t) > a₂(t)`, `L_t → binEntropy (3/4)`, and `O(1 / (t + 1))` excess risk!
2. Asymmetric `p = 3, r = 1` EoS instability (`π = 3/4, η_c = 32/3 < 11`, slope `-17/16 < -1`).
3. Factored zero-init saddle `(0, 0)` at loss `log 2`. -/
theorem m45_coupled_distractor_witness :
    (let st := fun t : ℕ => (dupDist2DStep 3 1 2 1)^[t] (-2, 0)
     let L := fun t => dupDistractorCE 3 1 2 (st t).1 (st t).2
     Tendsto (fun t => (st t).1 + (st t).2) atTop atTop ∧
     Tendsto (fun t => (st t).1 - (st t).2) atTop (𝓝 (Real.log 3)) ∧
     Tendsto L atTop (𝓝 (binEntropy (3 / 4))) ∧
     (∃ T : ℕ, ∀ t ≥ T, (st t).2 < (st t).1) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, L t - binEntropy (3 / 4) ≤ C / ((t : ℝ) + 1))) ∧
    (let g := fun δ => δ - 11 * (selSigmoid δ - 3 / 4)
     g (Real.log 3) = Real.log 3 ∧
     HasDerivAt g (-(17 / 16 : ℝ)) (Real.log 3) ∧
     -(17 / 16 : ℝ) < -1) ∧
    dupLogitCE 3 1 (0 * 0) = Real.log 2 := by
  have hc := dupDistractor2D_gd_global_conv_and_rate (p := 3) (r := 1) (M := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-2) 0
  have h34 : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num
  have h31 : (3 : ℝ) / 1 = 3 := by norm_num
  have heos := dupLogitCE_asym_eos_instability (p := 3) (r := 1) (η := 11)
    (by norm_num) (by norm_num) (by norm_num)
  have hsad := (factoredDup_zero_init_saddle (p := 3) (r := 1) (by norm_num) (by norm_num) 1).2
  obtain ⟨C, hC, hbd⟩ := hc.2.2.2.2.2.2.2.2.1
  refine ⟨⟨hc.2.2.1, by simpa [h31] using hc.2.2.2.2.1, by simpa [h34] using hc.2.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.2.2 (by norm_num), ⟨C, hC, fun t => by simpa [h34] using (hbd t).2⟩⟩,
    ?_, hsad⟩
  dsimp only at heos
  rw [h34, h31] at heos
  exact ⟨heos.1, heos.2.1.congr_deriv (by norm_num), by norm_num⟩

end TheoryLab.NNSubRiemannian.M45CoupledDistractor
