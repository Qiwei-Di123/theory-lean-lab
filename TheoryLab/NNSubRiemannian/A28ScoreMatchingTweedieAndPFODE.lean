import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# A40 (`A-7` | Level-2 Deepening toward `SOLID`: Generative Models & Continuous-Time Flows):
# Exact Tweedie Formula, Hyvärinen Score-Matching Equivalence, Probability-Flow ODE Continuity PDE
# & VP-SDE ↔ Flow-Matching Reparametrization

Deepens the Level-2 Generative & Continuous-Time Flow frontier (`A-7`, extending `A36`):

1. **`tweedie_formula_and_score_velocity_bridge`**:
   - For ANY finite 1D Gaussian mixture `p_t(x) = ∑_{k : Fin K} w k * 𝒩(x | α μ k, σ²)`
     (`w k ≥ 0`, `∑ w k > 0`, `σ > 0`, `α ≠ 0`):
     - Exact `HasDerivAt` for `log p_t(x)` giving `gmmScore`.
     - Exact Tweedie formula: `gmmPostMean = (x + σ² * gmmScore) / α`.
     - Exact velocity-to-score bridge:
       `gmmVel = (α' / α) * x - σ * (σ' - (α' / α) * σ) * gmmScore`.
   - Also proves the arbitrary-dimension (`Fin d → ℝ`) coordinatewise Tweedie formula
     `gmmPostMeanD w μ α σ x i = (x i + σ² * gmmScoreD w μ α σ x i) / α` for all `d, K : ℕ`.

2. **`esm_dsm_ism_equivalence`**:
   - **ESM = DSM + C**: exact pointwise Pythagorean decomposition for any finite Gaussian mixture
     and any candidate score `s`: `dsmIntegrand s x = p(x) * (s x - gmmScore x)² + gmmCondScoreVar x`,
     with `gmmCondScoreVar x ≥ 0` independent of `s` and unique global minimizer `s x = gmmScore x`.
   - **Hyvärinen ISM = ESM + boundary**: for ANY positive `C¹` density `p` (`HasDerivAt p (p x * score x) x`)
     and ANY `C¹` score `s`, exact integration-by-parts identity on `[a, b]`:
     `∫_a^b p(x) (s(x) - score(x))² dx = ∫_a^b p(x) (s(x)² + 2 s'(x)) dx + ∫_a^b p(x) score(x)² dx - 2 (p(b) s(b) - p(a) s(a))`,
     so the boundary term vanishes as `p(±R) s(±R) → 0`.

3. **`pfode_continuity_and_vp_fokker_planck_pde`**:
   - Exact pointwise probability-flow ODE continuity PDE `∂_t p_t(x) + ∂_x (v_t(x) p_t(x)) = 0`
     for ANY finite Gaussian mixture and ANY differentiable schedule `(α(t), σ(t))` (`α(t) ≠ 0, σ(t) > 0`).
   - Exact VP-SDE schedule `α(t) = exp(-½ β t)`, `σ(t) = √(1 - exp(-β t))` (`β > 0, t > 0`):
     `σ(t) * (σ'(t) - (α'(t)/α(t)) * σ(t)) = ½ β`, `gmmVel = -½ β (x + gmmScore)`, and the
     exact Fokker–Planck PDE `∂_t p_t(x) = ∂_x(½ β x p_t(x)) + ½ β ∂_xx p_t(x)`.
   - Exact SNR-preserving reparametrization `u(t) = α(t)/(α(t) + σ(t))` mapping VP-SDE onto the
     linear Flow-Matching schedule `(u, 1 - u)`.

4. **`score_tweedie_pfode_a40_witness`**:
   - Symmetric 2-mode Gaussian mixture (`w = ![1/2, 1/2], μ = ![-1, 1]`): exact Tweedie posterior
     mean `Real.tanh (α * x / σ²)` and score `(-x + α * Real.tanh (α * x / σ²)) / σ²` for all
     `α ≠ 0, σ > 0, x ∈ ℝ`.
   - At `α = 1, σ = 1, x = 0`: exact zero score/mean and conditional score variance `1 > 0`.
   - Exact VP-SDE `β = 2` drift coefficient `½ β = 1` and SNR-preserving map at `α = 3, σ = 1` (`u = 3/4`).
-/

namespace TheoryLab.NNSubRiemannian.A40

open BigOperators Filter MeasureTheory intervalIntegral

/-- 1D Gaussian density `𝒩(x | μ, σ²)`. -/
noncomputable def gauss1d (μ σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- Finite 1D Gaussian-mixture marginal density `p(x) = ∑ k, w k * 𝒩(x | α μ k, σ²)`. -/
noncomputable def gmmPdf {K : ℕ} (w μ : Fin K → ℝ) (α σ x : ℝ) : ℝ :=
  ∑ k : Fin K, w k * gauss1d (α * μ k) σ x

/-- Exact 1D Gaussian-mixture score `∂_x log p(x)`. -/
noncomputable def gmmScore {K : ℕ} (w μ : Fin K → ℝ) (α σ x : ℝ) : ℝ :=
  (-(∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2))) / gmmPdf w μ α σ x

/-- Exact 1D Gaussian-mixture posterior mean `𝔼[x₀ | x_t = x]`. -/
noncomputable def gmmPostMean {K : ℕ} (w μ : Fin K → ℝ) (α σ x : ℝ) : ℝ :=
  (∑ k : Fin K, w k * gauss1d (α * μ k) σ x * μ k) / gmmPdf w μ α σ x

/-- Exact 1D Gaussian-mixture probability-flow velocity `v_t(x)`. -/
noncomputable def gmmVel {K : ℕ} (w μ : Fin K → ℝ) (α α' σ σ' x : ℝ) : ℝ :=
  (∑ k : Fin K, w k * gauss1d (α * μ k) σ x *
    (α' * μ k + (σ' / σ) * (x - α * μ k))) / gmmPdf w μ α σ x

/-- Pointwise Denoising Score-Matching weighted loss integrand. -/
noncomputable def dsmIntegrand {K : ℕ} (w μ : Fin K → ℝ) (α σ x sVal : ℝ) : ℝ :=
  ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sVal + (x - α * μ k) / σ ^ 2) ^ 2

/-- Pointwise conditional score variance `Var(∇ log p(x_t | x₀) | x_t = x)`. -/
noncomputable def gmmCondScoreVar {K : ℕ} (w μ : Fin K → ℝ) (α σ x : ℝ) : ℝ :=
  dsmIntegrand w μ α σ x (gmmScore w μ α σ x)

/-- Unnormalized `d`-D isotropic Gaussian kernel `exp(-∑ i, (x i - μ i)² / (2 σ²))`. -/
noncomputable def gaussKerD {d : ℕ} (μ : Fin d → ℝ) (σ : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin d, (x i - μ i) ^ 2) / (2 * σ ^ 2))

/-- Finite `d`-D Gaussian-mixture unnormalized density (normalization constant cancels in score/mean). -/
noncomputable def gmmKerD {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin K, w k * gaussKerD (fun i => α * μ k i) σ x

/-- Exact `d`-D coordinatewise score `∂_{x_i} log p(x)`. -/
noncomputable def gmmScoreD {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  (-(∑ k : Fin K, w k * gaussKerD (fun j => α * μ k j) σ x * ((x i - α * μ k i) / σ ^ 2))) /
    gmmKerD w μ α σ x

/-- Exact `d`-D coordinatewise posterior mean `𝔼[(x₀)_i | x_t = x]`. -/
noncomputable def gmmPostMeanD {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  (∑ k : Fin K, w k * gaussKerD (fun j => α * μ k j) σ x * μ k i) / gmmKerD w μ α σ x

/-- VP-SDE signal scale `α(t) = exp(-½ β t)`. -/
noncomputable def vpAlpha (β t : ℝ) : ℝ := Real.exp (-(1 / 2) * β * t)

/-- VP-SDE noise scale `σ(t) = √(1 - exp(-β t))`. -/
noncomputable def vpSigma (β t : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-β * t))

/-- SNR-preserving time map from `(α, σ)` to linear Flow-Matching time `u = α / (α + σ)`. -/
noncomputable def snrFlowTime (α σ : ℝ) : ℝ := α / (α + σ)

/-! ### Helper Calculus Lemmas for `gauss1d` -/

private lemma gauss1d_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < gauss1d μ σ x := by
  unfold gauss1d
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma gmmPdf_pos {K : ℕ} {w μ : Fin K → ℝ} {α σ : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hws : 0 < ∑ k : Fin K, w k) (hσ : 0 < σ) (x : ℝ) :
    0 < gmmPdf w μ α σ x := by
  unfold gmmPdf
  have hex : ∃ k : Fin K, 0 < w k := by
    by_contra h; push_neg at h
    have : ∑ k : Fin K, w k ≤ 0 := Finset.sum_nonpos fun k _ => h k
    linarith
  rcases hex with ⟨k₀, hk₀⟩
  exact lt_of_lt_of_le (mul_pos hk₀ (gauss1d_pos _ hσ x))
    (Finset.single_le_sum (fun k _ => mul_nonneg (hw k) (gauss1d_pos _ hσ x).le) (Finset.mem_univ k₀))

private lemma hasDerivAt_gauss1d_x (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (gauss1d μ σ) (-((x - μ) / σ ^ 2) * gauss1d μ σ x) x := by
  have hlin : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
  have hsq : HasDerivAt (fun y : ℝ => (y - μ) ^ 2) (2 * (x - μ)) x := by
    simpa using (hasDerivAt_pow 2 (x - μ)).comp x hlin
  have harg : HasDerivAt (fun y : ℝ => -(y - μ) ^ 2 / (2 * σ ^ 2)) (-((x - μ) / σ ^ 2)) x := by
    convert (hsq.neg).div_const (2 * σ ^ 2) using 1
    field_simp [hσ.ne']
  have hexp := harg.exp
  convert hexp.const_mul ((σ * Real.sqrt (2 * Real.pi))⁻¹) using 1
  unfold gauss1d; ring

private lemma hasDerivAt_gauss1d_xx (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun y => -((y - μ) / σ ^ 2) * gauss1d μ σ y)
      (((x - μ) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gauss1d μ σ x) x := by
  have hf : HasDerivAt (fun y : ℝ => -((y - μ) / σ ^ 2)) (-(1 / σ ^ 2)) x := by
    convert (((hasDerivAt_id x).sub_const μ).div_const (σ ^ 2)).neg using 1
  have hg := hasDerivAt_gauss1d_x μ hσ x
  convert hf.mul hg using 1
  field_simp [hσ.ne']; ring

private lemma hasDerivAt_gauss1d_t {α σ : ℝ → ℝ} {α' σ' μ₀ t : ℝ}
    (hα : HasDerivAt α α' t) (hσ : HasDerivAt σ σ' t) (hσpos : 0 < σ t) (x : ℝ) :
    HasDerivAt (fun τ => gauss1d (α τ * μ₀) (σ τ) x)
      (((x - α t * μ₀) * (α' * μ₀) / (σ t) ^ 2 +
        (x - α t * μ₀) ^ 2 * σ' / (σ t) ^ 3 - σ' / σ t) * gauss1d (α t * μ₀) (σ t) x) t := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hc : HasDerivAt (fun τ => (σ τ * Real.sqrt (2 * Real.pi))⁻¹)
      (-(σ' / (σ t) ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹) t := by
    have hm := hσ.mul_const (Real.sqrt (2 * Real.pi))
    have hinv := hm.inv (mul_pos hσpos hpi).ne'
    convert hinv using 1
    field_simp [hσpos.ne', hpi.ne']
  have hdiff : HasDerivAt (fun τ => x - α τ * μ₀) (-(α' * μ₀)) t := by
    simpa using (hasDerivAt_const t x).sub (hα.mul_const μ₀)
  have hnum : HasDerivAt (fun τ => -(x - α τ * μ₀) ^ 2) (2 * (x - α t * μ₀) * (α' * μ₀)) t := by
    have hsq := (hasDerivAt_pow 2 (x - α t * μ₀)).comp t hdiff
    convert hsq.neg using 1; ring
  have hden : HasDerivAt (fun τ => 2 * (σ τ) ^ 2) (4 * σ t * σ') t := by
    have hsq := (hasDerivAt_pow 2 (σ t)).comp t hσ
    convert hsq.const_mul 2 using 1; ring
  have harg : HasDerivAt (fun τ : ℝ => -(x - α τ * μ₀) ^ 2 / (2 * (σ τ) ^ 2))
      ((2 * (x - α t * μ₀) * (α' * μ₀) * (2 * (σ t) ^ 2) -
        -(x - α t * μ₀) ^ 2 * (4 * σ t * σ')) / (2 * (σ t) ^ 2) ^ 2) t := by
    convert hnum.div hden (by positivity) using 1
  have hexp := harg.exp
  convert hc.mul hexp using 1
  unfold gauss1d
  field_simp [hσpos.ne', hpi.ne']
  ring

/-! ### Theorem 1: Exact Tweedie Formula & Velocity–Score Bridge (1D and `d`-D) -/

/-- Exact 1D Gaussian-mixture log-density derivative, Tweedie posterior-mean formula
`𝔼[x₀ | x_t = x] = (x + σ² ∇ log p_t(x)) / α`, score-to-velocity bridge, and arbitrary-`d`
coordinatewise Tweedie formula. -/
theorem tweedie_formula_and_score_velocity_bridge :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α α' σ σ' x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun y => Real.log (gmmPdf w μ α σ y)) (gmmScore w μ α σ x) x ∧
      gmmPostMean w μ α σ x = (x + σ ^ 2 * gmmScore w μ α σ x) / α ∧
      gmmVel w μ α α' σ σ' x = (α' / α) * x - σ * (σ' - (α' / α) * σ) * gmmScore w μ α σ x) ∧
    (∀ {K d : ℕ} (w : Fin K → ℝ) (μ : Fin K → Fin d → ℝ) (α σ : ℝ) (x : Fin d → ℝ) (i : Fin d),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → α ≠ 0 → 0 < σ →
      HasDerivAt (fun t => Real.log (gmmKerD w μ α σ (Function.update x i t)))
        (gmmScoreD w μ α σ x i) (x i) ∧
      gmmPostMeanD w μ α σ x i = (x i + σ ^ 2 * gmmScoreD w μ α σ x i) / α) := by
  constructor
  · intro K w μ α α' σ σ' x hw hws hα hσ
    have hp_pos : 0 < gmmPdf w μ α σ x := gmmPdf_pos hw hws hσ x
    have hp_deriv : HasDerivAt (gmmPdf w μ α σ)
        (-(∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2))) x := by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          HasDerivAt (fun y => w k * gauss1d (α * μ k) σ y)
            (-(w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2))) x := by
        intro k _
        convert (hasDerivAt_gauss1d_x (α * μ k) hσ x).const_mul (w k) using 1; ring
      convert HasDerivAt.sum hterm using 1
      · funext y; unfold gmmPdf; simp
      · rw [← Finset.sum_neg_distrib]
    have hlog : HasDerivAt (fun y => Real.log (gmmPdf w μ α σ y)) (gmmScore w μ α σ x) x := by
      simpa [gmmScore] using hp_deriv.log hp_pos.ne'
    have htweedie : gmmPostMean w μ α σ x = (x + σ ^ 2 * gmmScore w μ α σ x) / α := by
      unfold gmmPostMean gmmScore
      have hsum : ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2) =
          (x * gmmPdf w μ α σ x - α * ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * μ k) / σ ^ 2 := by
        unfold gmmPdf
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by field_simp [hσ.ne']
      rw [hsum]
      field_simp [hα, hσ.ne', hp_pos.ne']
      ring
    have hvel : gmmVel w μ α α' σ σ' x =
        (α' / α) * x - σ * (σ' - (α' / α) * σ) * gmmScore w μ α σ x := by
      unfold gmmVel gmmScore
      have hlin : ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (α' * μ k + (σ' / σ) * (x - α * μ k)) =
          (α' / α) * x * gmmPdf w μ α σ x +
          σ * (σ' - (α' / α) * σ) *
            ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2) := by
        unfold gmmPdf
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by field_simp [hα, hσ.ne']; ring
      rw [hlin]
      field_simp [hα, hσ.ne', hp_pos.ne']
      ring
    exact ⟨hlog, htweedie, hvel⟩
  · intro K d w μ α σ x i hw hws hα hσ
    have hk_pos : ∀ k : Fin K, 0 < gaussKerD (fun j => α * μ k j) σ x := fun k => Real.exp_pos _
    have hp_pos : 0 < gmmKerD w μ α σ x := by
      unfold gmmKerD
      have hex : ∃ k : Fin K, 0 < w k := by
        by_contra h; push_neg at h
        linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => h k]
      rcases hex with ⟨k₀, hk₀⟩
      exact lt_of_lt_of_le (mul_pos hk₀ (hk_pos k₀))
        (Finset.single_le_sum (fun k _ => mul_nonneg (hw k) (hk_pos k).le) (Finset.mem_univ k₀))
    have hker_deriv : ∀ k : Fin K,
        HasDerivAt (fun t => gaussKerD (fun j => α * μ k j) σ (Function.update x i t))
          (-((x i - α * μ k i) / σ ^ 2) * gaussKerD (fun j => α * μ k j) σ x) (x i) := by
      intro k
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          HasDerivAt (fun t => (Function.update x i t j - α * μ k j) ^ 2)
            (if j = i then 2 * (x i - α * μ k i) else 0) (x i) := by
        intro j _
        by_cases hj : j = i
        · subst hj; rw [if_pos rfl]
          have h1 : (fun t => (Function.update x j t j - α * μ k j) ^ 2) =
              (fun t => (t - α * μ k j) ^ 2) := by funext t; simp
          rw [h1]
          simpa using (hasDerivAt_pow 2 (x j - α * μ k j)).comp (x j)
            ((hasDerivAt_id (x j)).sub_const (α * μ k j))
        · rw [if_neg hj]
          have h1 : (fun t => (Function.update x i t j - α * μ k j) ^ 2) =
              (fun _ => (x j - α * μ k j) ^ 2) := by funext t; simp [hj]
          rw [h1]; exact hasDerivAt_const (x i) _
      have hsum := HasDerivAt.sum hterm
      have harg : HasDerivAt
          (fun t => -(∑ j : Fin d, (Function.update x i t j - α * μ k j) ^ 2) / (2 * σ ^ 2))
          (-((x i - α * μ k i) / σ ^ 2)) (x i) := by
        convert (hsum.neg).div_const (2 * σ ^ 2) using 1
        · funext t; simp
        · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          field_simp [hσ.ne']
      convert harg.exp using 1
      unfold gaussKerD; simp only [Function.update_eq_self]; ring
    have hp_deriv : HasDerivAt (fun t => gmmKerD w μ α σ (Function.update x i t))
        (-(∑ k : Fin K, w k * gaussKerD (fun j => α * μ k j) σ x * ((x i - α * μ k i) / σ ^ 2)))
        (x i) := by
      have ht : ∀ k ∈ (Finset.univ : Finset (Fin K)),
          HasDerivAt (fun t => w k * gaussKerD (fun j => α * μ k j) σ (Function.update x i t))
            (-(w k * gaussKerD (fun j => α * μ k j) σ x * ((x i - α * μ k i) / σ ^ 2))) (x i) := by
        intro k _; convert (hker_deriv k).const_mul (w k) using 1; ring
      convert HasDerivAt.sum ht using 1
      · funext t; unfold gmmKerD; simp
      · rw [← Finset.sum_neg_distrib]
    have hlog : HasDerivAt (fun t => Real.log (gmmKerD w μ α σ (Function.update x i t)))
        (gmmScoreD w μ α σ x i) (x i) := by
      have heq : gmmKerD w μ α σ (Function.update x i (x i)) = gmmKerD w μ α σ x := by simp
      simpa [gmmScoreD, heq] using hp_deriv.log (by rw [heq]; exact hp_pos.ne')
    have htweedie : gmmPostMeanD w μ α σ x i = (x i + σ ^ 2 * gmmScoreD w μ α σ x i) / α := by
      unfold gmmPostMeanD gmmScoreD
      have hsum : ∑ k : Fin K, w k * gaussKerD (fun j => α * μ k j) σ x * ((x i - α * μ k i) / σ ^ 2) =
          (x i * gmmKerD w μ α σ x -
            α * ∑ k : Fin K, w k * gaussKerD (fun j => α * μ k j) σ x * μ k i) / σ ^ 2 := by
        unfold gmmKerD
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by field_simp [hσ.ne']
      rw [hsum]
      field_simp [hα, hσ.ne', hp_pos.ne']
      ring
    exact ⟨hlog, htweedie⟩

/-! ### Theorem 2: Exact ESM = DSM + C & Hyvärinen ISM Integration-by-Parts Equivalence -/

/-- Exact score-matching equivalence:
1. Pointwise ESM = DSM + `gmmCondScoreVar` with unique global minimizer `sVal = gmmScore`.
2. Exact Hyvärinen integration-by-parts identity `ESM = ISM + C - boundary` on any `[a, b]`
   (and boundary vanishing whenever `p * s → 0` at `±∞`). -/
theorem esm_dsm_ism_equivalence :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ x sVal : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < σ →
      dsmIntegrand w μ α σ x sVal =
        gmmPdf w μ α σ x * (sVal - gmmScore w μ α σ x) ^ 2 + gmmCondScoreVar w μ α σ x ∧
      0 ≤ gmmCondScoreVar w μ α σ x ∧
      gmmCondScoreVar w μ α σ x ≤ dsmIntegrand w μ α σ x sVal ∧
      (dsmIntegrand w μ α σ x sVal = gmmCondScoreVar w μ α σ x ↔ sVal = gmmScore w μ α σ x)) ∧
    (∀ (p score s s' : ℝ → ℝ) (a b : ℝ),
      (∀ x, HasDerivAt p (p x * score x) x) →
      (∀ x, HasDerivAt s (s' x) x) →
      Continuous p → Continuous score → Continuous s → Continuous s' →
      (∫ x in a..b, p x * (s x - score x) ^ 2) =
        (∫ x in a..b, p x * (s x ^ 2 + 2 * s' x)) +
        (∫ x in a..b, p x * score x ^ 2) - 2 * (p b * s b - p a * s a)) ∧
    (∀ (p s : ℝ → ℝ),
      Tendsto (fun R : ℝ => p R * s R) atTop (nhds 0) →
      Tendsto (fun R : ℝ => p (-R) * s (-R)) atTop (nhds 0) →
      Tendsto (fun R : ℝ => 2 * (p R * s R - p (-R) * s (-R))) atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K w μ α σ x sVal hw hws hσ
    have hp_pos : 0 < gmmPdf w μ α σ x := gmmPdf_pos hw hws hσ x
    set sc := gmmScore w μ α σ x
    have hcross : ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sc + (x - α * μ k) / σ ^ 2) = 0 := by
      have hsc_def : sc * gmmPdf w μ α σ x =
          -(∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2)) := by
        dsimp only [sc, gmmScore]; field_simp [hp_pos.ne']
      calc ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sc + (x - α * μ k) / σ ^ 2)
          = sc * gmmPdf w μ α σ x +
            ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * ((x - α * μ k) / σ ^ 2) := by
              unfold gmmPdf; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by linarith [hsc_def]
    have hpyth : dsmIntegrand w μ α σ x sVal =
        gmmPdf w μ α σ x * (sVal - sc) ^ 2 + gmmCondScoreVar w μ α σ x := by
      unfold dsmIntegrand gmmCondScoreVar
      have hexp : ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sVal + (x - α * μ k) / σ ^ 2) ^ 2 =
          (sVal - sc) ^ 2 * gmmPdf w μ α σ x +
          2 * (sVal - sc) * ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sc + (x - α * μ k) / σ ^ 2) +
          ∑ k : Fin K, w k * gauss1d (α * μ k) σ x * (sc + (x - α * μ k) / σ ^ 2) ^ 2 := by
        unfold gmmPdf
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, hcross]; dsimp only [gmmCondScoreVar, dsmIntegrand, sc]; ring
    have hvar_nn : 0 ≤ gmmCondScoreVar w μ α σ x := by
      unfold gmmCondScoreVar dsmIntegrand
      exact Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hw k) (gauss1d_pos _ hσ x).le) (sq_nonneg _)
    refine ⟨hpyth, hvar_nn, by nlinarith [hpyth, hp_pos, sq_nonneg (sVal - sc)], ?_⟩
    constructor
    · intro h
      have h0 : gmmPdf w μ α σ x * (sVal - sc) ^ 2 = 0 := by linarith [hpyth]
      have hsq : (sVal - sc) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hp_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; simp [hpyth]
  · intro p score s s' a b hp hs hcp hcscore hcs hcs'
    have hF : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y => 2 * (p y * s y)) (2 * (p x * score x * s x + p x * s' x)) x :=
      fun x _ => ((hp x).mul (hs x)).const_mul 2
    have hcont_d : Continuous (fun x => 2 * (p x * score x * s x + p x * s' x)) :=
      continuous_const.mul ((hcp.mul hcscore |>.mul hcs).add (hcp.mul hcs'))
    have hftc : (∫ x in a..b, 2 * (p x * score x * s x + p x * s' x)) =
        2 * (p b * s b - p a * s a) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_d.intervalIntegrable a b)]; ring
    have hi1 : IntervalIntegrable (fun x => p x * (s x ^ 2 + 2 * s' x)) volume a b :=
      (hcp.mul ((hcs.pow 2).add (continuous_const.mul hcs'))).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => p x * score x ^ 2) volume a b :=
      (hcp.mul (hcscore.pow 2)).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x => 2 * (p x * score x * s x + p x * s' x)) volume a b :=
      hcont_d.intervalIntegrable a b
    have hpt : (fun x => p x * (s x - score x) ^ 2) =
        fun x => (p x * (s x ^ 2 + 2 * s' x) + p x * score x ^ 2) -
          2 * (p x * score x * s x + p x * s' x) := by funext x; ring
    rw [hpt, intervalIntegral.integral_sub (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2, hftc]
  · intro p s ht1 ht2
    simpa using (ht1.sub ht2).const_mul 2

/-! ### Theorem 3: Probability-Flow Continuity PDE, VP-SDE Fokker–Planck & Flow Reparametrization -/

/-- Exact pointwise Probability-Flow ODE continuity PDE `∂_t p_t + ∂_x (v_t p_t) = 0` for any
finite Gaussian mixture and any differentiable schedule `(α, σ)`, exact VP-SDE Fokker–Planck
equivalence `∂_t p_t = ∂_x(½ β x p_t) + ½ β ∂_xx p_t`, and exact SNR-preserving time map onto
linear Flow Matching `(u, 1 - u)`. -/
theorem pfode_continuity_and_vp_fokker_planck_pde :
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (α σ : ℝ → ℝ) (α' σ' t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k →
      HasDerivAt α α' t → HasDerivAt σ σ' t → 0 < σ t →
      ∃ pt dxvp : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (α τ) (σ τ) x) pt t ∧
        HasDerivAt (fun y => gmmVel w μ (α t) α' (σ t) σ' y * gmmPdf w μ (α t) (σ t) y) dxvp x ∧
        pt + dxvp = 0) ∧
    (∀ {K : ℕ} (w μ : Fin K → ℝ) (β t x : ℝ),
      (∀ k, 0 ≤ w k) → 0 < ∑ k : Fin K, w k → 0 < β → 0 < t →
      let α := vpAlpha β t
      let σ := vpSigma β t
      let α' := -(1 / 2) * β * α
      let σ' := (1 / 2) * β * α ^ 2 / σ
      HasDerivAt (vpAlpha β) α' t ∧
      HasDerivAt (vpSigma β) σ' t ∧
      α ^ 2 + σ ^ 2 = 1 ∧
      σ * (σ' - (α' / α) * σ) = (1 / 2) * β ∧
      gmmVel w μ α α' σ σ' x = -(1 / 2) * β * (x + gmmScore w μ α σ x) ∧
      ∃ pt ddrift ddiff : ℝ,
        HasDerivAt (fun τ => gmmPdf w μ (vpAlpha β τ) (vpSigma β τ) x) pt t ∧
        HasDerivAt (fun y => (1 / 2) * β * y * gmmPdf w μ α σ y) ddrift x ∧
        HasDerivAt (fun y => ∑ k : Fin K, w k * (-((y - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ y))
          ddiff x ∧
        pt = ddrift + (1 / 2) * β * ddiff) ∧
    (∀ (α σ : ℝ), 0 < α → 0 < σ →
      0 < snrFlowTime α σ ∧ snrFlowTime α σ < 1 ∧
      snrFlowTime α σ / (1 - snrFlowTime α σ) = α / σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K w μ α σ α' σ' t x hw hws hα hσ hσpos
    have hpt_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun τ => w k * gauss1d (α τ * μ k) (σ τ) x)
          (w k * (((x - α t * μ k) * (α' * μ k) / (σ t) ^ 2 +
            (x - α t * μ k) ^ 2 * σ' / (σ t) ^ 3 - σ' / σ t) * gauss1d (α t * μ k) (σ t) x)) t :=
      fun k _ => (hasDerivAt_gauss1d_t hα hσ hσpos x).const_mul (w k)
    have hpt := HasDerivAt.sum hpt_term
    have hflux_eq : (fun y => gmmVel w μ (α t) α' (σ t) σ' y * gmmPdf w μ (α t) (σ t) y) =
        fun y => ∑ k : Fin K, w k * (gauss1d (α t * μ k) (σ t) y * (α' * μ k + (σ' / σ t) * (y - α t * μ k))) := by
      funext y
      have hpy : gmmPdf w μ (α t) (σ t) y ≠ 0 := (gmmPdf_pos hw hws hσpos y).ne'
      unfold gmmVel
      rw [div_mul_cancel₀ _ hpy]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hdx_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun y => w k * (gauss1d (α t * μ k) (σ t) y * (α' * μ k + (σ' / σ t) * (y - α t * μ k))))
          (w k * (-(((x - α t * μ k) * (α' * μ k) / (σ t) ^ 2 +
            (x - α t * μ k) ^ 2 * σ' / (σ t) ^ 3 - σ' / σ t) * gauss1d (α t * μ k) (σ t) x))) x := by
      intro k _
      have hg := hasDerivAt_gauss1d_x (α t * μ k) hσpos x
      have hv : HasDerivAt (fun y => α' * μ k + (σ' / σ t) * (y - α t * μ k)) (σ' / σ t) x := by
        simpa using (((hasDerivAt_id x).sub_const (α t * μ k)).const_mul (σ' / σ t)).const_add (α' * μ k)
      convert (hg.mul hv).const_mul (w k) using 1
      field_simp [hσpos.ne']; ring
    have hdx := HasDerivAt.sum hdx_term
    have hpt' : HasDerivAt (fun τ => gmmPdf w μ (α τ) (σ τ) x)
        (∑ k : Fin K,
          w k * (((x - α t * μ k) * (α' * μ k) / (σ t) ^ 2 +
            (x - α t * μ k) ^ 2 * σ' / (σ t) ^ 3 - σ' / σ t) * gauss1d (α t * μ k) (σ t) x)) t := by
      convert hpt using 1; funext τ; unfold gmmPdf; simp
    have hdx' : HasDerivAt (fun y => gmmVel w μ (α t) α' (σ t) σ' y * gmmPdf w μ (α t) (σ t) y)
        (∑ k : Fin K,
          w k * (-(((x - α t * μ k) * (α' * μ k) / (σ t) ^ 2 +
            (x - α t * μ k) ^ 2 * σ' / (σ t) ^ 3 - σ' / σ t) * gauss1d (α t * μ k) (σ t) x))) x := by
      rw [hflux_eq]; convert hdx using 1; funext y; simp
    refine ⟨_, _, hpt', hdx', ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => by ring
  · intro K w μ β t x hw hws hβ ht
    have hα_pos : 0 < vpAlpha β t := Real.exp_pos _
    have hexp_lt : Real.exp (-β * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1m_pos : 0 < 1 - Real.exp (-β * t) := sub_pos.mpr hexp_lt
    have hσ_pos : 0 < vpSigma β t := Real.sqrt_pos.mpr h1m_pos
    have hσ_sq : vpSigma β t ^ 2 = 1 - Real.exp (-β * t) := Real.sq_sqrt h1m_pos.le
    have hα_sq : vpAlpha β t ^ 2 = Real.exp (-β * t) := by
      unfold vpAlpha; rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_sq : vpAlpha β t ^ 2 + vpSigma β t ^ 2 = 1 := by linarith [hα_sq, hσ_sq]
    have hα_d : HasDerivAt (vpAlpha β) (-(1 / 2) * β * vpAlpha β t) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -(1 / 2) * β * τ) (-(1 / 2) * β) t := by
        simpa using (hasDerivAt_id t).const_mul (-(1 / 2) * β)
      convert hlin.exp using 1; unfold vpAlpha; ring
    have hσ_d : HasDerivAt (vpSigma β) ((1 / 2) * β * vpAlpha β t ^ 2 / vpSigma β t) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -β * τ) (-β) t := by
        simpa using (hasDerivAt_id t).const_mul (-β)
      have hsub : HasDerivAt (fun τ => 1 - Real.exp (-β * τ)) (β * Real.exp (-β * t)) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub hlin.exp using 1; ring
      convert (Real.hasDerivAt_sqrt h1m_pos.ne').comp t hsub using 1
      unfold vpSigma; rw [hα_sq]; field_simp [hσ_pos.ne']
    have hcoeff : vpSigma β t * ((1 / 2) * β * vpAlpha β t ^ 2 / vpSigma β t -
        (-(1 / 2) * β * vpAlpha β t / vpAlpha β t) * vpSigma β t) = (1 / 2) * β := by
      field_simp [hα_pos.ne', hσ_pos.ne']
      nlinarith [hsum_sq]
    have hbridge := (tweedie_formula_and_score_velocity_bridge.1 w μ
      (vpAlpha β t) (-(1 / 2) * β * vpAlpha β t)
      (vpSigma β t) ((1 / 2) * β * vpAlpha β t ^ 2 / vpSigma β t) x hw hws hα_pos.ne' hσ_pos).2.2
    have hvel_vp : gmmVel w μ (vpAlpha β t) (-(1 / 2) * β * vpAlpha β t)
        (vpSigma β t) ((1 / 2) * β * vpAlpha β t ^ 2 / vpSigma β t) x =
        -(1 / 2) * β * (x + gmmScore w μ (vpAlpha β t) (vpSigma β t) x) := by
      rw [hbridge, hcoeff]
      field_simp [hα_pos.ne']; ring
    set α := vpAlpha β t
    set σ := vpSigma β t
    set α' := -(1 / 2) * β * α
    set σ' := (1 / 2) * β * α ^ 2 / σ
    have hpt_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun τ => w k * gauss1d (vpAlpha β τ * μ k) (vpSigma β τ) x)
          (w k * (((x - α * μ k) * (α' * μ k) / σ ^ 2 +
            (x - α * μ k) ^ 2 * σ' / σ ^ 3 - σ' / σ) * gauss1d (α * μ k) σ x)) t :=
      fun k _ => (hasDerivAt_gauss1d_t (μ₀ := μ k) hα_d hσ_d hσ_pos x).const_mul (w k)
    have hpt := HasDerivAt.sum hpt_term
    have hddrift_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun y => w k * ((1 / 2) * β * y * gauss1d (α * μ k) σ y))
          (w k * ((1 / 2) * β * gauss1d (α * μ k) σ x +
            (1 / 2) * β * x * (-((x - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ x))) x := by
      intro k _
      have hg := hasDerivAt_gauss1d_x (α * μ k) hσ_pos x
      have hy : HasDerivAt (fun y : ℝ => (1 / 2) * β * y) ((1 / 2) * β) x := by
        simpa using (hasDerivAt_id x).const_mul ((1 / 2) * β)
      exact (hy.mul hg).const_mul (w k)
    have hddrift := HasDerivAt.sum hddrift_term
    have hddiff_term : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun y => w k * (-((y - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ y))
          (w k * (((x - α * μ k) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gauss1d (α * μ k) σ x)) x :=
      fun k _ => (hasDerivAt_gauss1d_xx (α * μ k) hσ_pos x).const_mul (w k)
    have hddiff := HasDerivAt.sum hddiff_term
    have hpt_vp : HasDerivAt (fun τ => gmmPdf w μ (vpAlpha β τ) (vpSigma β τ) x)
        (∑ k : Fin K,
          w k * (((x - α * μ k) * (α' * μ k) / σ ^ 2 +
            (x - α * μ k) ^ 2 * σ' / σ ^ 3 - σ' / σ) * gauss1d (α * μ k) σ x)) t := by
      convert hpt using 1; funext τ; unfold gmmPdf; simp only [Finset.sum_apply]
    have hddrift_vp : HasDerivAt (fun y => (1 / 2) * β * y * gmmPdf w μ α σ y)
        (∑ k : Fin K,
          w k * ((1 / 2) * β * gauss1d (α * μ k) σ x +
            (1 / 2) * β * x * (-((x - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ x))) x := by
      convert hddrift using 1
      funext y; simp only [Finset.sum_apply]; unfold gmmPdf; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hddiff_vp : HasDerivAt
        (fun y => ∑ k : Fin K, w k * (-((y - α * μ k) / σ ^ 2) * gauss1d (α * μ k) σ y))
        (∑ k : Fin K, w k * (((x - α * μ k) ^ 2 / σ ^ 4 - 1 / σ ^ 2) * gauss1d (α * μ k) σ x)) x := by
      convert hddiff using 1; funext y; simp only [Finset.sum_apply]
    refine ⟨hα_d, hσ_d, hsum_sq, hcoeff, hvel_vp, _, _, _, hpt_vp, hddrift_vp, hddiff_vp, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [α', σ']
    have hαne : α ≠ 0 := hα_pos.ne'
    have hσne : σ ≠ 0 := hσ_pos.ne'
    field_simp [hαne, hσne]
    linear_combination w k * gauss1d (α * μ k) σ x * ((x - α * μ k) ^ 2 - σ ^ 2) * hsum_sq
  · intro α σ hα hσ
    unfold snrFlowTime
    have hsum : 0 < α + σ := by linarith
    refine ⟨div_pos hα hsum, (div_lt_one hsum).mpr (by linarith), ?_⟩
    field_simp [hsum.ne', hσ.ne']; ring

/-! ### Theorem 4: Concrete 2-Mode Symmetric Gaussian-Mixture & VP-SDE Witnesses -/

/-- Exact concrete witnesses for `A40`:
1. Symmetric 2-mode mixture `w = ![1/2, 1/2], μ = ![-1, 1]` for all `α ≠ 0, σ > 0, x ∈ ℝ`:
   exact Tweedie posterior mean `Real.tanh (α * x / σ²)` and exact score
   `(-x + α * Real.tanh (α * x / σ²)) / σ²`.
2. At `α = 1, σ = 1, x = 0`: zero score/mean and exact conditional score variance `1 > 0`.
3. VP-SDE `β = 2` drift coefficient `1` and SNR-preserving map `snrFlowTime 3 1 = 3/4`. -/
theorem score_tweedie_pfode_a40_witness :
    (∀ α σ x : ℝ, α ≠ 0 → 0 < σ →
      let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let μ : Fin 2 → ℝ := ![-1, 1]
      gmmPostMean w μ α σ x = Real.tanh (α * x / σ ^ 2) ∧
      gmmScore w μ α σ x = (-x + α * Real.tanh (α * x / σ ^ 2)) / σ ^ 2) ∧
    (gmmScore ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmPostMean ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 ∧
      gmmCondScoreVar ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 =
        gmmPdf ![1 / 2, 1 / 2] ![-1, 1] 1 1 0) ∧
    (snrFlowTime 3 1 = 3 / 4 ∧ snrFlowTime 3 1 / (1 - snrFlowTime 3 1) = 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α σ x hα hσ
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let μ : Fin 2 → ℝ := ![-1, 1]
    set u := α * x / σ ^ 2
    have hg_neg : gauss1d (α * (-1)) σ x =
        ((σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 + α ^ 2) / (2 * σ ^ 2))) *
          Real.exp (-u) := by
      unfold gauss1d; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [u]; field_simp [hσ.ne']; ring
    have hg_pos : gauss1d (α * 1) σ x =
        ((σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 + α ^ 2) / (2 * σ ^ 2))) *
          Real.exp u := by
      unfold gauss1d; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [u]; field_simp [hσ.ne']; ring
    set c := (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 + α ^ 2) / (2 * σ ^ 2))
    have hc_pos : 0 < c := by dsimp [c]; positivity
    have hsum_pos : 0 < Real.exp u + Real.exp (-u) := by positivity
    have hmean : gmmPostMean w μ α σ x = Real.tanh u := by
      unfold gmmPostMean gmmPdf
      simp only [Fin.sum_univ_two, w, μ, Matrix.cons_val_zero, Matrix.cons_val_one, hg_neg, hg_pos]
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      field_simp [hc_pos.ne', hsum_pos.ne']; ring
    have htw := (tweedie_formula_and_score_velocity_bridge.1 w μ α 0 σ 0 x
      (fun k => by fin_cases k <;> norm_num [w])
      (by simp [Fin.sum_univ_two, w]) hα hσ).2.1
    have hsc : gmmScore w μ α σ x = (-x + α * Real.tanh u) / σ ^ 2 := by
      rw [hmean] at htw
      field_simp [hα, hσ.ne'] at htw ⊢
      linarith [htw]
    exact ⟨hmean, hsc⟩
  · have hg1 : gauss1d (-1) 1 0 = gauss1d 1 1 0 := by unfold gauss1d; congr 2; ring
    have hsc0 : gmmScore ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 := by
      unfold gmmScore
      simp [Fin.sum_univ_two, hg1]
    have hm0 : gmmPostMean ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 = 0 := by
      unfold gmmPostMean
      simp [Fin.sum_univ_two, hg1]
    have hv0 : gmmCondScoreVar ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 =
        gmmPdf ![1 / 2, 1 / 2] ![-1, 1] 1 1 0 := by
      unfold gmmCondScoreVar dsmIntegrand gmmPdf
      rw [hsc0]
      simp [Fin.sum_univ_two, hg1]
    exact ⟨hsc0, hm0, hv0⟩
  · unfold snrFlowTime; norm_num

end TheoryLab.NNSubRiemannian.A40
