import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D09SWARidgeDoubleDescent
import TheoryLab.NNSubRiemannian.M16SpikedRMTAndBBP

/-!
# D39 (`D-4` | `D05 × D09 × M16` | High-Dimensional Isotropic Ridge & Ridgeless Double Descent)

Advances `FRAMEWORK.md` **`D-4`** (*"Generalization, Train-vs-Test Risk, Benign Overfitting & Double
Descent — open: general benign overfitting, double descent & moderate-`d` bounds"*), bridging
`M16` (`M36.mpEdgePlus`, `M36.mpEdgeMinus`, `M36.mpZ`) and `D09` (`modeRidgeRisk`, `ridgeRisk`).

Uses namespace `TheoryLab.NNSubRiemannian.D39DoubleDescent` to avoid collision with compacted `D27`.

## Individually Named Reusable Primitives
1. **Companion & Primal Stieltjes Transforms on the Negative Real Axis (`z = -λ < 0`)**:
   - `mpCompNeg`, `mpStieltjesNeg`, `mpDenom`
   - `mpCompNeg_pos`, `mpCompNeg_quad`, `mpCompNeg_inv_eq`, `mpCompNeg_eq_unique`
   - `mpCompNeg_bridge_mpZ` (`M36.mpZ γ (-v) = -λ`)
   - `mpDenom_pos`, `mpStieltjesNeg_relation` (`γ m = v - (1-γ)/λ`)
2. **Exact Calculus Derivatives & Monotonicity**:
   - `mpCompNeg_hasDerivAt` (`v' = -v²(1+v)² / ((1+v)² - γ v²)`)
   - `mpStieltjesNeg_hasDerivAt` (`m' = -1 / (λ² D)` — wait: `λ²(-m') = 1/D` and `m + λ m' = v²/D`!)
   - `mpCompNeg_strictAnti_lam`, `mpCompNeg_strictAnti_gamma`
3. **Exact Finite-Sample Bridge to `D09.ridgeRisk`**:
   - `finite_empirical_ridge_eq_stieltjes_deriv` (for any empirical spectrum `s : Fin p → ℝ` with
     `s_k ≥ 0`, `D09.ridgeRisk` equals `r² λ² (-m_emp'(λ)) + σ² γ (m_emp(λ) + λ m_emp'(λ))`)
4. **High-Dimensional Risk, Global Optimal Ridge & Pole Elimination**:
   - `hdRidgeBias`, `hdRidgeVar`, `hdRidgeRisk`, `hdRidgeRisk_eq_stieltjes_deriv`
   - `hdRidgeRisk_opt_gap` (exact algebraic identity:
     `R_γ(λ) - r²/(1 + v*) = r² (v - v*)² / (v*(1 + v*) D)`)
   - `hdRidgeRisk_unique_opt` (`λ* = γ σ² / r²` is the unique global minimizer over `λ > 0`)
   - `hdRidgeOptRisk_strictMono_gamma`, `hdRidgeOptRisk_lt_null` (optimal ridge completely eliminates
     double descent: strictly increasing in `γ` and strictly below null risk `r²` everywhere)
5. **Rigorous Ridgeless Limits (`λ → 0⁺`), Pole at `γ = 1` & Overparameterized Phase Transition**:
   - `ridgelessRisk`
   - `hdRidgeRisk_tendsto_under` (`γ < 1`: `B → 0`, `V → σ² γ / (1 - γ)`)
   - `hdRidgeRisk_tendsto_over` (`γ > 1`: `B → r² (1 - 1/γ)`, `V → σ² / (γ - 1)`)
   - `hdRidgeVar_tendsto_atTop_one` (`γ = 1`: `V → +∞`, `B → 0`)
   - `ridgelessRisk_over_min_and_null_iff` (`SNR > 1`: unique U-shaped minimum at `γ* = r/(r - σ)`
     and beats null risk `r²` iff `γ > r²/(r² - σ²)`; `SNR ≤ 1`: strictly `> r²` for all `γ > 1`)
   - `hdRidgeOpt_beats_ridgeless_under`, `hdRidgeOpt_beats_ridgeless_over`
6. **Quantitative Witness (`d39_double_descent_witness`)**:
   - `r = 2, σ = 1` (`SNR = 4`): `R(1/5) = 1/4`, `R(9/10) = 9`, `R(10/9) = 47/5`, `R(2) = 3 < 4`,
     and optimal ridge at `γ = 1` achieves `(√17 - 1)/2 < 2 < 3 < 9 < 47/5` while ridgeless explodes!
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian.D39DoubleDescent

/-! ### 1. Marchenko–Pastur Companion & Primal Stieltjes Transforms at `z = -λ < 0` -/

/-- Companion Stieltjes transform `v_γ(λ) = m̲_γ(-λ) > 0` for `γ > 0, λ > 0`,
solving `λ v² + (λ + γ - 1) v - 1 = 0`. -/
noncomputable def mpCompNeg (γ lam : ℝ) : ℝ :=
  ((1 - γ - lam) +
    Real.sqrt ((lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ))) / (2 * lam)

/-- Primal Stieltjes transform `m_γ(λ) = ∫ (x + λ)⁻¹ dμ_MP(x) = (λ(1 + v_γ(λ)))⁻¹`. -/
noncomputable def mpStieltjesNeg (γ lam : ℝ) : ℝ :=
  (lam * (1 + mpCompNeg γ lam))⁻¹

/-- Core denominator `D = (1 + v)² - γ v²`, strictly positive for all `γ > 0, λ > 0`. -/
def mpDenom (γ v : ℝ) : ℝ :=
  (1 + v) ^ 2 - γ * v ^ 2

/-- Discriminant identity:
`(λ + λ_+)(λ + λ_-) = (λ + γ - 1)² + 4λ` for every `γ ≥ 0`. -/
lemma disc_eq {γ lam : ℝ} (hγ : 0 ≤ γ) :
    (lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ) =
      (lam + γ - 1) ^ 2 + 4 * lam := by
  unfold M36.mpEdgePlus M36.mpEdgeMinus
  have hs : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ
  have hpoly : (lam + (1 + Real.sqrt γ) ^ 2) * (lam + (1 - Real.sqrt γ) ^ 2) =
      (lam + Real.sqrt γ ^ 2 - 1) ^ 2 + 4 * lam := by ring
  rw [hpoly, hs]

/-- Positivity of the discriminant `(λ + λ_+)(λ + λ_-)` for `γ ≥ 0, λ > 0`. -/
lemma disc_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < (lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ) := by
  rw [disc_eq hγ]
  nlinarith [sq_nonneg (lam + γ - 1)]

/-- Positivity of `mpCompNeg γ lam` for `γ ≥ 0, λ > 0`. -/
theorem mpCompNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpCompNeg γ lam := by
  unfold mpCompNeg
  apply div_pos _ (by linarith)
  have hd := disc_eq (lam := lam) hγ
  have hsq : (1 - γ - lam) ^ 2 < (lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ) := by
    rw [hd]; nlinarith
  have hlt : |1 - γ - lam| <
      Real.sqrt ((lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith [neg_abs_le (1 - γ - lam)]

/-- Exact quadratic equation `λ v² + (λ + γ - 1) v - 1 = 0`. -/
theorem mpCompNeg_quad {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := by
  intro v
  have hd : Real.sqrt ((lam + M36.mpEdgePlus γ) * (lam + M36.mpEdgeMinus γ)) ^ 2 =
      (lam + γ - 1) ^ 2 + 4 * lam := by
    rw [Real.sq_sqrt (disc_pos hγ hlam).le, disc_eq hγ]
  have hne : lam ≠ 0 := hlam.ne'
  dsimp only [v, mpCompNeg]
  field_simp [hne]
  nlinarith [hd]

/-- Exact Silverstein fixed-point identity `1/v - γ/(1+v) = λ`. -/
theorem mpCompNeg_inv_eq {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    1 / v - γ / (1 + v) = lam := by
  intro v
  have hv : 0 < v := mpCompNeg_pos hγ hlam
  have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ hlam
  have hvne : v ≠ 0 := hv.ne'
  have h1vne : 1 + v ≠ 0 := by linarith
  field_simp [hvne, h1vne]
  linarith

/-- Uniqueness of the positive root of `λ v² + (λ + γ - 1) v - 1 = 0`. -/
theorem mpCompNeg_eq_unique {γ lam v : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam)
    (hv : 0 < v) (hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0) :
    v = mpCompNeg γ lam := by
  have hq0 : lam * (mpCompNeg γ lam) ^ 2 + (lam + γ - 1) * (mpCompNeg γ lam) - 1 = 0 :=
    mpCompNeg_quad hγ hlam
  have hv0 : 0 < mpCompNeg γ lam := mpCompNeg_pos hγ hlam
  have hdiff : (v - mpCompNeg γ lam) * (lam * v * mpCompNeg γ lam + 1) = 0 := by
    have h1 : lam * (v - mpCompNeg γ lam) * (v + mpCompNeg γ lam) +
        (lam + γ - 1) * (v - mpCompNeg γ lam) = 0 := by linarith
    have h2 : (v - mpCompNeg γ lam) * (lam * v + lam * mpCompNeg γ lam + (lam + γ - 1)) = 0 := by
      linarith
    have h3 : lam * v + (lam + γ - 1) = 1 / v := by
      have hvne : v ≠ 0 := hv.ne'
      field_simp [hvne]; linarith
    have h4 : (v - mpCompNeg γ lam) * (1 / v + lam * mpCompNeg γ lam) = 0 := by
      calc (v - mpCompNeg γ lam) * (1 / v + lam * mpCompNeg γ lam)
          = (v - mpCompNeg γ lam) * (lam * v + lam * mpCompNeg γ lam + (lam + γ - 1)) := by
              rw [← h3]; ring
        _ = 0 := h2
    have h5 : 1 / v + lam * mpCompNeg γ lam = (lam * v * mpCompNeg γ lam + 1) / v := by
      field_simp [hv.ne']; ring
    rw [h5] at h4
    rcases mul_eq_zero.mp h4 with h | h
    · rw [h, zero_mul]
    · have : lam * v * mpCompNeg γ lam + 1 = 0 := (div_eq_zero_iff.mp h).resolve_right hv.ne'
      rw [this, mul_zero]
  have hpos : 0 < lam * v * mpCompNeg γ lam + 1 := by positivity
  linarith [(mul_eq_zero.mp hdiff).resolve_right hpos.ne']

/-- Exact algebraic bridge to `M16`'s companion inverse map `M36.mpZ`:
`M36.mpZ γ (-v_γ(λ)) = -λ`. -/
theorem mpCompNeg_bridge_mpZ {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    M36.mpZ γ (-(mpCompNeg γ lam)) = -lam := by
  unfold M36.mpZ
  have h := mpCompNeg_inv_eq hγ hlam
  dsimp only at h
  have hv : mpCompNeg γ lam ≠ 0 := (mpCompNeg_pos hγ hlam).ne'
  have h1v : 1 + mpCompNeg γ lam ≠ 0 := by linarith [mpCompNeg_pos hγ hlam]
  have hsub : 1 - -(mpCompNeg γ lam) = 1 + mpCompNeg γ lam := by ring
  rw [hsub]
  field_simp [hv, h1v] at h ⊢
  linarith

/-- Strict positivity of `mpDenom γ v = (1 + v)² - γ v²` along `v = mpCompNeg γ lam`. -/
theorem mpDenom_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpDenom γ (mpCompNeg γ lam) := by
  unfold mpDenom
  set v := mpCompNeg γ lam
  have hv : 0 < v := mpCompNeg_pos hγ hlam
  have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ hlam
  have hgt : γ * v < 1 + v := by nlinarith [hv, hlam]
  nlinarith [hv, hγ, hgt]

/-- Exact relation between primal and companion Stieltjes transforms:
`γ * mpStieltjesNeg γ lam = mpCompNeg γ lam - (1 - γ) / lam`. -/
theorem mpStieltjesNeg_relation {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    γ * mpStieltjesNeg γ lam = mpCompNeg γ lam - (1 - γ) / lam := by
  unfold mpStieltjesNeg
  set v := mpCompNeg γ lam
  have hv : 0 < v := mpCompNeg_pos hγ hlam
  have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ hlam
  have h1v : 1 + v ≠ 0 := by linarith
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [h1v, hlam_ne]
  nlinarith [hq]

/-- Positivity of `mpStieltjesNeg γ lam`. -/
theorem mpStieltjesNeg_pos {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    0 < mpStieltjesNeg γ lam := by
  unfold mpStieltjesNeg
  exact inv_pos.mpr (mul_pos hlam (by linarith [mpCompNeg_pos hγ hlam]))

/-! ### 2. Exact Calculus Derivatives & Monotonicity -/

/-- Exact derivative of the companion Stieltjes transform:
`v'(λ) = -v²(1+v)² / ((1+v)² - γ v²) < 0`. -/
theorem mpCompNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    HasDerivAt (mpCompNeg γ) (-(v ^ 2 * (1 + v) ^ 2) / mpDenom γ v) lam := by
  intro v
  set Δ : ℝ → ℝ := fun t => (t + M36.mpEdgePlus γ) * (t + M36.mpEdgeMinus γ)
  have hΔ_eq : Δ = fun t => (t + γ - 1) ^ 2 + 4 * t := funext fun t => disc_eq hγ
  have hΔ_pos : 0 < Δ lam := disc_pos hγ hlam
  have hΔ_deriv : HasDerivAt Δ (2 * (lam + γ + 1)) lam := by
    rw [hΔ_eq]
    have h1 : HasDerivAt (fun t : ℝ => (t + γ - 1) ^ 2) (2 * (lam + γ - 1)) lam := by
      have hlin : HasDerivAt (fun t : ℝ => t + γ - 1) 1 lam :=
        ((hasDerivAt_id lam).add_const γ).sub_const 1
      exact (hlin.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => 4 * t) 4 lam :=
      ((hasDerivAt_id lam).const_mul 4).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hsqrt_d : HasDerivAt (fun t => Real.sqrt (Δ t))
      (2 * (lam + γ + 1) / (2 * Real.sqrt (Δ lam))) lam := by
    have := (Real.hasDerivAt_sqrt hΔ_pos.ne').comp lam hΔ_deriv
    exact this.congr_deriv (by ring)
  have hnum_d : HasDerivAt (fun t => (1 - γ - t) + Real.sqrt (Δ t))
      (-1 + (lam + γ + 1) / Real.sqrt (Δ lam)) lam := by
    have hlin : HasDerivAt (fun t : ℝ => 1 - γ - t) (-1) lam :=
      ((hasDerivAt_const lam (1 - γ)).sub (hasDerivAt_id lam)).congr_deriv (by ring)
    refine (hlin.add hsqrt_d).congr_deriv ?_
    have hsne : Real.sqrt (Δ lam) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
    field_simp [hsne]
  have hden_d : HasDerivAt (fun t : ℝ => 2 * t) 2 lam :=
    ((hasDerivAt_id lam).const_mul 2).congr_deriv (by ring)
  have hq := hnum_d.div hden_d (by linarith)
  change HasDerivAt (mpCompNeg γ) _ lam at hq
  refine hq.congr_deriv ?_
  -- Use exact algebraic identity: √Δ = 2λv + (λ+γ-1) and v²(1+v)² = ...
  set s := Real.sqrt (Δ lam)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_sq : s ^ 2 = (lam + γ - 1) ^ 2 + 4 * lam := by
    dsimp only [s]; rw [Real.sq_sqrt hΔ_pos.le]; exact congrFun hΔ_eq lam
  have hv_eq : v = ((1 - γ - lam) + s) / (2 * lam) := rfl
  have hs_rel : s = 2 * lam * v + (lam + γ - 1) := by
    have hne : lam ≠ 0 := hlam.ne'
    field_simp [hne] at hv_eq
    linarith
  have hD_pos : 0 < mpDenom γ v := mpDenom_pos hγ hlam
  have hq_v : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ hlam
  have hD_rel : mpDenom γ v = v * (1 + v) * s := by
    -- Wait check: v*(1+v)*s = v*(1+v)*(2λv + λ + γ - 1) = 2λv²(1+v) + (λ+γ-1)v(1+v)
    -- Use λv² = 1 - (λ+γ-1)v: 2(1-(λ+γ-1)v)(1+v) + (λ+γ-1)v(1+v) = (1+v)(2 - (λ+γ-1)v)
    -- = (1+v)(1 + λv²) = 1 + v + λv² + λv³; and λv(1+v) = 1 + (1-γ)v so
    -- (1+v) + v(1 + (1-γ)v) = 1 + 2v + v² - γv² = (1+v)² - γv² = mpDenom γ v!
    unfold mpDenom
    rw [hs_rel]
    nlinarith [hq_v]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hD_ne : mpDenom γ v ≠ 0 := hD_pos.ne'
  -- Differentiating λv²+(λ+γ-1)v-1=0 gives v' * s = -(v² + v), i.e., v' = -v(1+v)/s = -v²(1+v)²/D
  have hstep1 : ((-1 + (lam + γ + 1) / s) * (2 * lam) - ((1 - γ - lam) + s) * 2) / (2 * lam) ^ 2 =
      -(v * (1 + v)) / s := by
    have hnum_eq : (-1 + (lam + γ + 1) / s) * (2 * lam) - ((1 - γ - lam) + s) * 2 =
        -(4 * lam ^ 2 * v * (1 + v)) / s := by
      field_simp [hs_ne]
      have hlam_v : 2 * lam * v = (1 - γ - lam) + s := by field_simp [hlam_ne] at hv_eq; linarith
      nlinarith [hs_sq, hs_rel, hq_v, hlam_v]
    rw [hnum_eq]
    field_simp [hs_ne, hlam_ne]
    ring
  rw [hstep1, hD_rel]
  have hv_ne : v ≠ 0 := (mpCompNeg_pos hγ hlam).ne'
  have h1v_ne : 1 + v ≠ 0 := by linarith [mpCompNeg_pos hγ hlam]
  field_simp [hs_ne, hv_ne, h1v_ne]

/-- Exact derivative of the primal Stieltjes transform, plus the two exact bias/variance forms:
`λ² (-m'(λ)) = 1 / D` and `m(λ) + λ m'(λ) = v² / D`. -/
theorem mpStieltjesNeg_hasDerivAt {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    let v := mpCompNeg γ lam
    let m := mpStieltjesNeg γ lam
    let D := mpDenom γ v
    HasDerivAt (mpStieltjesNeg γ) (-(1 / (lam ^ 2 * D))) lam ∧
    lam ^ 2 * (1 / (lam ^ 2 * D)) = 1 / D ∧
    m + lam * (-(1 / (lam ^ 2 * D))) = v ^ 2 / D := by
  intro v m D
  have hv_pos : 0 < v := mpCompNeg_pos hγ hlam
  have hD_pos : 0 < D := mpDenom_pos hγ hlam
  have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ hlam
  have hvd : HasDerivAt (mpCompNeg γ) (-(v ^ 2 * (1 + v) ^ 2) / D) lam :=
    mpCompNeg_hasDerivAt hγ hlam
  have hprod : HasDerivAt (fun t => t * (1 + mpCompNeg γ t))
      (1 * (1 + v) + lam * (-(v ^ 2 * (1 + v) ^ 2) / D)) lam :=
    (hasDerivAt_id lam).mul (hvd.const_add 1)
  have hne : lam * (1 + v) ≠ 0 := mul_ne_zero hlam.ne' (by linarith)
  have hinv := hprod.inv hne
  change HasDerivAt (mpStieltjesNeg γ) _ lam at hinv
  have hkey : D = (1 + v) * (1 + lam * v ^ 2) := by
    dsimp only [D, mpDenom]; linear_combination -v * hq
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have h1v_ne : 1 + v ≠ 0 := by linarith
  have hlv_ne : 1 + lam * v ^ 2 ≠ 0 := by positivity
  have hderiv : HasDerivAt (mpStieltjesNeg γ) (-(1 / (lam ^ 2 * D))) lam := by
    refine hinv.congr_deriv ?_
    change -(1 * (1 + v) + lam * (-(v ^ 2 * (1 + v) ^ 2) / D)) / (lam * (1 + v)) ^ 2 =
      -(1 / (lam ^ 2 * D))
    rw [hkey]
    field_simp [hlam_ne, h1v_ne, hlv_ne]
    ring
  refine ⟨hderiv, ?_, ?_⟩
  · have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp [hlam_ne, hD_ne]
  · change (lam * (1 + v))⁻¹ + lam * -(1 / (lam ^ 2 * D)) = v ^ 2 / D
    rw [hkey]
    field_simp [hlam_ne, h1v_ne, hlv_ne]
    ring

/-- `mpCompNeg γ lam` is strictly decreasing in `λ > 0`. -/
theorem mpCompNeg_strictAnti_lam {γ lam₁ lam₂ : ℝ} (hγ : 0 ≤ γ)
    (h1 : 0 < lam₁) (h2 : 0 < lam₂) (hlt : lam₁ < lam₂) :
    mpCompNeg γ lam₂ < mpCompNeg γ lam₁ := by
  set v₁ := mpCompNeg γ lam₁
  set v₂ := mpCompNeg γ lam₂
  have hv₁ : 0 < v₁ := mpCompNeg_pos hγ h1
  have hv₂ : 0 < v₂ := mpCompNeg_pos hγ h2
  have heq₁ : 1 / v₁ - γ / (1 + v₁) = lam₁ := mpCompNeg_inv_eq hγ h1
  have heq₂ : 1 / v₂ - γ / (1 + v₂) = lam₂ := mpCompNeg_inv_eq hγ h2
  have hγv₂ : γ * v₂ < 1 + v₂ := by
    have := mpCompNeg_quad hγ h2; nlinarith [hv₂, h2]
  by_contra hle
  push_neg at hle
  have hdiff : (v₂ - v₁) * ((1 + v₁) * (1 + v₂) - γ * v₁ * v₂) =
      (lam₁ - lam₂) * (v₁ * v₂ * (1 + v₁) * (1 + v₂)) := by
    have h1v₁ : 1 + v₁ ≠ 0 := by linarith
    have h1v₂ : 1 + v₂ ≠ 0 := by linarith
    field_simp [hv₁.ne', hv₂.ne', h1v₁, h1v₂] at heq₁ heq₂
    linear_combination v₂ * (1 + v₂) * heq₁ - v₁ * (1 + v₁) * heq₂
  have hpos_br : 0 < (1 + v₁) * (1 + v₂) - γ * v₁ * v₂ := by
    have hm := mul_lt_mul_of_pos_left hγv₂ hv₁
    nlinarith [hv₁, hv₂, hm]
  have hnn_lhs : 0 ≤ (v₂ - v₁) * ((1 + v₁) * (1 + v₂) - γ * v₁ * v₂) :=
    mul_nonneg (sub_nonneg.mpr hle) hpos_br.le
  have hneg_rhs : (lam₁ - lam₂) * (v₁ * v₂ * (1 + v₁) * (1 + v₂)) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (by positivity)
  linarith

/-- `mpCompNeg γ lam` is strictly decreasing in `γ > 0`. -/
theorem mpCompNeg_strictAnti_gamma {γ₁ γ₂ lam : ℝ} (h1 : 0 ≤ γ₁) (h2 : 0 ≤ γ₂)
    (hlam : 0 < lam) (hlt : γ₁ < γ₂) :
    mpCompNeg γ₂ lam < mpCompNeg γ₁ lam := by
  set v₁ := mpCompNeg γ₁ lam
  set v₂ := mpCompNeg γ₂ lam
  have hv₁ : 0 < v₁ := mpCompNeg_pos h1 hlam
  have hv₂ : 0 < v₂ := mpCompNeg_pos h2 hlam
  have hγ₁ : γ₁ = 1 / v₁ + 1 - lam - lam * v₁ := by
    have hq := mpCompNeg_quad h1 hlam
    field_simp [hv₁.ne']; linarith
  have hγ₂ : γ₂ = 1 / v₂ + 1 - lam - lam * v₂ := by
    have hq := mpCompNeg_quad h2 hlam
    field_simp [hv₂.ne']; linarith
  by_contra hle
  push_neg at hle
  have hinv_le : 1 / v₂ ≤ 1 / v₁ := one_div_le_one_div_of_le hv₁ hle
  nlinarith [hγ₁, hγ₂, hinv_le, hlam, hle]

/-! ### 3. Exact Finite-Sample Bridge to `D09.ridgeRisk` -/

/-- Empirical resolvent Stieltjes transform `m_emp(λ) = (1/p) ∑_k (s_k + λ)⁻¹`. -/
noncomputable def empStieltjes {p : ℕ} (s : Fin p → ℝ) (lam : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹

/-- **Exact Bridge to `D09.ridgeRisk`**:
For ANY finite empirical spectrum `s : Fin p → ℝ` (`p > 0, s_k ≥ 0`) and `λ > 0`,
`D09.ridgeRisk s (fun _ => r²/p) (σ² * γ / p) λ` equals
`r² λ² (-m_emp'(λ)) + σ² γ (m_emp(λ) + λ m_emp'(λ))`, establishing that the high-dimensional
Stieltjes bias/variance formulas are the exact population limit of `D09.ridgeRisk`. -/
theorem finite_empirical_ridge_eq_stieltjes_deriv {p : ℕ} (hp : 0 < p)
    (s : Fin p → ℝ) (r σ γ lam : ℝ)
    (hs : ∀ k : Fin p, 0 ≤ s k) (hlam : 0 < lam) :
    let m' := -((p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ ^ 2)
    HasDerivAt (empStieltjes s) m' lam ∧
    TheoryLab.NNSubRiemannian.ridgeRisk s (fun _ => r ^ 2 / (p : ℝ)) (σ ^ 2 * γ / (p : ℝ)) lam =
      r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (empStieltjes s lam + lam * m') := by
  intro m'
  have hden : ∀ k : Fin p, s k + lam ≠ 0 := fun k => by linarith [hs k]
  have hderiv : HasDerivAt (empStieltjes s) m' lam := by
    unfold empStieltjes
    have hsum : HasDerivAt (fun t : ℝ => ∑ k : Fin p, (s k + t)⁻¹)
        (∑ k : Fin p, -((s k + lam) ^ 2)⁻¹) lam := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => s k + t) 1 lam := (hasDerivAt_id lam).const_add (s k)
      exact (hlin.inv (hden k)).congr_deriv (by ring)
    refine (hsum.const_mul (p : ℝ)⁻¹).congr_deriv ?_
    dsimp only [m']
    rw [Finset.sum_neg_distrib, mul_neg]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by rw [inv_pow]
  refine ⟨hderiv, ?_⟩
  unfold TheoryLab.NNSubRiemannian.ridgeRisk TheoryLab.NNSubRiemannian.modeRidgeRisk empStieltjes
  dsimp only [m']
  have hsplit : ∑ k : Fin p, (lam ^ 2 * (r ^ 2 / (p : ℝ)) + σ ^ 2 * γ / (p : ℝ) * s k) /
      (s k + lam) ^ 2 =
      r ^ 2 * lam ^ 2 * ((p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ ^ 2) +
      σ ^ 2 * γ * ((p : ℝ)⁻¹ * ∑ k : Fin p, s k / (s k + lam) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : s k + lam ≠ 0 := hden k
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp [hk, hp_ne]
  rw [hsplit]
  have hvar : (p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ +
      lam * -((p : ℝ)⁻¹ * ∑ k : Fin p, (s k + lam)⁻¹ ^ 2) =
      (p : ℝ)⁻¹ * ∑ k : Fin p, s k / (s k + lam) ^ 2 := by
    rw [mul_neg, ← sub_eq_add_neg, mul_left_comm lam, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : s k + lam ≠ 0 := hden k
    field_simp [hk]
    ring
  rw [neg_neg, hvar]

/-! ### 4. High-Dimensional Isotropic Ridge Risk & Exact Global Optimal Regularization -/

/-- Exact asymptotic isotropic Ridge bias `r² / ((1 + v)² - γ v²)`. -/
noncomputable def hdRidgeBias (γ lam r : ℝ) : ℝ :=
  r ^ 2 / mpDenom γ (mpCompNeg γ lam)

/-- Exact asymptotic isotropic Ridge variance `σ² γ v² / ((1 + v)² - γ v²)`. -/
noncomputable def hdRidgeVar (γ lam σ : ℝ) : ℝ :=
  σ ^ 2 * γ * (mpCompNeg γ lam) ^ 2 / mpDenom γ (mpCompNeg γ lam)

/-- Exact asymptotic isotropic Ridge excess risk `B_γ(λ) + V_γ(λ)`. -/
noncomputable def hdRidgeRisk (γ lam r σ : ℝ) : ℝ :=
  hdRidgeBias γ lam r + hdRidgeVar γ lam σ

/-- Optimal isotropic Ridge risk `R_γ(λ*) = r² / (1 + v_γ(γ σ² / r²))`. -/
noncomputable def hdRidgeOptRisk (γ r σ : ℝ) : ℝ :=
  r ^ 2 / (1 + mpCompNeg γ (γ * σ ^ 2 / r ^ 2))

/-- Exact Stieltjes-derivative representation:
`hdRidgeRisk γ lam r σ = r² λ² (-m'(λ)) + σ² γ (m(λ) + λ m'(λ))`. -/
theorem hdRidgeRisk_eq_stieltjes_deriv {γ lam r σ : ℝ} (hγ : 0 ≤ γ) (hlam : 0 < lam) :
    ∃ m' : ℝ, HasDerivAt (mpStieltjesNeg γ) m' lam ∧
      hdRidgeBias γ lam r = r ^ 2 * lam ^ 2 * (-m') ∧
      hdRidgeVar γ lam σ = σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m') ∧
      hdRidgeRisk γ lam r σ =
        r ^ 2 * lam ^ 2 * (-m') + σ ^ 2 * γ * (mpStieltjesNeg γ lam + lam * m') := by
  obtain ⟨hd, hb, hv⟩ := mpStieltjesNeg_hasDerivAt hγ hlam
  refine ⟨-(1 / (lam ^ 2 * mpDenom γ (mpCompNeg γ lam))), hd, ?_, ?_, ?_⟩
  · unfold hdRidgeBias; rw [neg_neg, mul_assoc, hb]; ring
  · unfold hdRidgeVar; rw [hv]; ring
  · unfold hdRidgeRisk hdRidgeBias hdRidgeVar; rw [neg_neg, hv, mul_assoc (r ^ 2), hb]; ring

/-- **D39 Crown-Jewel Exact Optimality Gap**:
For ALL `γ > 0, r > 0, σ > 0, λ > 0`, letting `λ* = γ σ² / r²`, `v = v_γ(λ)`, `v* = v_γ(λ*)`:
`R_γ(λ) - r² / (1 + v*) = r² (v - v*)² / (v* (1 + v*) ((1 + v)² - γ v²))`. -/
theorem hdRidgeRisk_opt_gap {γ lam r σ : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    let v := mpCompNeg γ lam
    let vStar := mpCompNeg γ lamStar
    hdRidgeRisk γ lam r σ - hdRidgeOptRisk γ r σ =
      r ^ 2 * (v - vStar) ^ 2 / (vStar * (1 + vStar) * mpDenom γ v) := by
  intro lamStar v vStar
  have hlamS : 0 < lamStar := by dsimp only [lamStar]; positivity
  have hvS : 0 < vStar := mpCompNeg_pos hγ.le hlamS
  have hD : 0 < mpDenom γ v := mpDenom_pos hγ.le hlam
  have hinvS : 1 / vStar - γ / (1 + vStar) = lamStar := mpCompNeg_inv_eq hγ.le hlamS
  have hσγ : σ ^ 2 * γ = r ^ 2 * (1 + vStar - γ * vStar) / (vStar * (1 + vStar)) := by
    have h1 : lamStar = (1 + vStar - γ * vStar) / (vStar * (1 + vStar)) := by
      have h1vS : 1 + vStar ≠ 0 := by linarith
      field_simp [hvS.ne', h1vS] at hinvS ⊢
      linarith
    have h2 : σ ^ 2 * γ = r ^ 2 * lamStar := by
      dsimp only [lamStar]; field_simp [hr.ne']
    rw [h2, h1]; ring
  have h1vS : 1 + vStar ≠ 0 := by linarith
  have hvS_ne : vStar ≠ 0 := hvS.ne'
  have hD_ne : mpDenom γ v ≠ 0 := hD.ne'
  change (r ^ 2 / mpDenom γ v + σ ^ 2 * γ * v ^ 2 / mpDenom γ v) - r ^ 2 / (1 + vStar) =
    r ^ 2 * (v - vStar) ^ 2 / (vStar * (1 + vStar) * mpDenom γ v)
  rw [← add_div, hσγ]
  have hD_eq : mpDenom γ v = (1 + v) ^ 2 - γ * v ^ 2 := rfl
  rw [hD_eq] at hD_ne ⊢
  field_simp [hvS_ne, h1vS, hD_ne]
  ring

/-- **Unique Global Optimal Ridge Regularization**:
`λ* = γ σ² / r²` achieves `hdRidgeOptRisk γ r σ` and strictly beats every other `λ > 0`. -/
theorem hdRidgeRisk_unique_opt {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    let lamStar := γ * σ ^ 2 / r ^ 2
    hdRidgeRisk γ lamStar r σ = hdRidgeOptRisk γ r σ ∧
    ∀ lam : ℝ, 0 < lam →
      hdRidgeOptRisk γ r σ ≤ hdRidgeRisk γ lam r σ ∧
      (lam ≠ lamStar → hdRidgeOptRisk γ r σ < hdRidgeRisk γ lam r σ) := by
  intro lamStar
  have hlamS : 0 < lamStar := by dsimp only [lamStar]; positivity
  refine ⟨?_, ?_⟩
  · have hg := hdRidgeRisk_opt_gap hγ hlamS hr hσ
    dsimp only at hg
    have hz : mpCompNeg γ lamStar - mpCompNeg γ lamStar = 0 := sub_self _
    rw [hz] at hg
    norm_num at hg
    linarith
  · intro lam hlam
    have hg := hdRidgeRisk_opt_gap hγ hlam hr hσ
    dsimp only at hg
    have hvS : 0 < mpCompNeg γ lamStar := mpCompNeg_pos hγ.le hlamS
    have hD : 0 < mpDenom γ (mpCompNeg γ lam) := mpDenom_pos hγ.le hlam
    have hden_pos : 0 < mpCompNeg γ lamStar * (1 + mpCompNeg γ lamStar) *
        mpDenom γ (mpCompNeg γ lam) := by positivity
    refine ⟨?_, fun hne => ?_⟩
    · have hnn : 0 ≤ r ^ 2 * (mpCompNeg γ lam - mpCompNeg γ lamStar) ^ 2 /
          (mpCompNeg γ lamStar * (1 + mpCompNeg γ lamStar) * mpDenom γ (mpCompNeg γ lam)) :=
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden_pos.le
      linarith
    · have hv_ne : mpCompNeg γ lam ≠ mpCompNeg γ lamStar := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (mpCompNeg_strictAnti_lam hγ.le hlam hlamS hlt).ne'
        · exact (mpCompNeg_strictAnti_lam hγ.le hlamS hlam hgt).ne
      have hpos : 0 < r ^ 2 * (mpCompNeg γ lam - mpCompNeg γ lamStar) ^ 2 /
          (mpCompNeg γ lamStar * (1 + mpCompNeg γ lamStar) * mpDenom γ (mpCompNeg γ lam)) :=
        div_pos (mul_pos (sq_pos_of_pos hr) (sq_pos_of_ne_zero (sub_ne_zero.mpr hv_ne))) hden_pos
      linarith

/-- **Optimal Ridge Completely Eliminates Double Descent**:
`γ ↦ hdRidgeOptRisk γ r σ` is strictly increasing on `(0, ∞)` (zero peak at `γ = 1`!)
and strictly below the null risk `r²` for every `γ > 0`. -/
theorem hdRidgeOptRisk_strictMono_gamma {γ₁ γ₂ r σ : ℝ}
    (h1 : 0 < γ₁) (h2 : 0 < γ₂) (hlt : γ₁ < γ₂) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ₁ r σ < hdRidgeOptRisk γ₂ r σ ∧
    hdRidgeOptRisk γ₂ r σ < r ^ 2 := by
  set c := σ ^ 2 / r ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  set v₁ := mpCompNeg γ₁ (γ₁ * c)
  set v₂ := mpCompNeg γ₂ (γ₂ * c)
  have h1lam : 0 < γ₁ * c := mul_pos h1 hc
  have h2lam : 0 < γ₂ * c := mul_pos h2 hc
  have hv₁ : 0 < v₁ := mpCompNeg_pos h1.le h1lam
  have hv₂ : 0 < v₂ := mpCompNeg_pos h2.le h2lam
  have hinv₁ : γ₁⁻¹ = c * v₁ + v₁ / (1 + v₁) := by
    have hq : γ₁ * c * v₁ ^ 2 + (γ₁ * c + γ₁ - 1) * v₁ - 1 = 0 := mpCompNeg_quad h1.le h1lam
    have h1v : 1 + v₁ ≠ 0 := by linarith
    field_simp [h1.ne', h1v]
    nlinarith [hq]
  have hinv₂ : γ₂⁻¹ = c * v₂ + v₂ / (1 + v₂) := by
    have hq : γ₂ * c * v₂ ^ 2 + (γ₂ * c + γ₂ - 1) * v₂ - 1 = 0 := mpCompNeg_quad h2.le h2lam
    have h1v : 1 + v₂ ≠ 0 := by linarith
    field_simp [h2.ne', h1v]
    nlinarith [hq]
  have hv_lt : v₂ < v₁ := by
    by_contra hle
    push_neg at hle
    have hfrac : v₁ / (1 + v₁) ≤ v₂ / (1 + v₂) := by
      have h1v₁ : 0 < 1 + v₁ := by linarith
      have h1v₂ : 0 < 1 + v₂ := by linarith
      rw [div_le_div_iff₀ h1v₁ h1v₂]; nlinarith
    have hinv_le : γ₁⁻¹ ≤ γ₂⁻¹ := by nlinarith [hinv₁, hinv₂, hc, hle, hfrac]
    have hinv_lt : γ₂⁻¹ < γ₁⁻¹ := inv_strictAnti₀ h1 hlt
    linarith
  have hopt_eq₁ : hdRidgeOptRisk γ₁ r σ = r ^ 2 / (1 + v₁) := by
    unfold hdRidgeOptRisk; congr 3; dsimp only [v₁, c]; ring_nf
  have hopt_eq₂ : hdRidgeOptRisk γ₂ r σ = r ^ 2 / (1 + v₂) := by
    unfold hdRidgeOptRisk; congr 3; dsimp only [v₂, c]; ring_nf
  rw [hopt_eq₁, hopt_eq₂]
  constructor
  · exact div_lt_div_of_pos_left (sq_pos_of_pos hr) (by linarith) (by linarith)
  · rw [div_lt_iff₀ (show 0 < 1 + v₂ by linarith)]; nlinarith [sq_pos_of_pos hr, hv₂]

/-- Universal finite-risk upper bound `hdRidgeOptRisk γ r σ < r²` for every `γ > 0`
(including the critical interpolation threshold `γ = 1` where ridgeless diverges to `+∞`!). -/
theorem hdRidgeOptRisk_lt_null {γ r σ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < r ^ 2 :=
  (hdRidgeOptRisk_strictMono_gamma (show 0 < γ / 2 by linarith) hγ (by linarith) hr hσ).2

/-! ### 5. Ridgeless Limits (`λ → 0⁺`), Double-Descent Singularity & Phase Transition -/

/-- Exact asymptotic ridgeless minimum-norm interpolation excess risk (`γ ≠ 1`):
- `γ < 1`: `σ² γ / (1 - γ)` (zero bias, classical OLS variance);
- `γ > 1`: `r² (1 - 1/γ) + σ² / (γ - 1)` (nonzero bias + overparameterized variance shrinkage). -/
noncomputable def ridgelessRisk (γ r σ : ℝ) : ℝ :=
  if γ < 1 then σ ^ 2 * γ / (1 - γ)
  else r ^ 2 * (1 - 1 / γ) + σ ^ 2 / (γ - 1)

/-- Underparameterized (`0 < γ < 1`) ridgeless limit as `λ → 0⁺`:
`v_γ(λ) → +∞`, `B_γ(λ) → 0`, `V_γ(λ) → σ² γ / (1 - γ)`, `R_γ(λ) → ridgelessRisk γ r σ`. -/
theorem hdRidgeRisk_tendsto_under {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 * γ / (1 - γ))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ)) := by
  have hv_top : Tendsto (mpCompNeg γ) (𝓝[>] 0) atTop := by
    refine Filter.tendsto_atTop.mpr fun M => ?_
    have hδ : 0 < (1 - γ) / (max M 0 + 2) := div_pos (by linarith) (by positivity)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun lam hlam => ?_
    have hl0 : 0 < lam := hlam.1
    have hq := mpCompNeg_quad hγ0.le hl0
    have hv0 : 0 < mpCompNeg γ lam := mpCompNeg_pos hγ0.le hl0
    set v := mpCompNeg γ lam
    have h1 : 1 - γ < lam * (1 + v) := by nlinarith [hq, hv0]
    have h2 : (1 - γ) / lam < 1 + v := (div_lt_iff₀ hl0).mpr (by linarith)
    have h3 : max M 0 + 2 < (1 - γ) / lam := by
      have hlam_lt : lam < (1 - γ) / (max M 0 + 2) := hlam.2
      rw [lt_div_iff₀ hl0]
      have := (lt_div_iff₀ (by positivity : 0 < max M 0 + 2)).mp hlam_lt
      linarith
    change M ≤ v
    linarith [le_max_left M 0]
  have hinv_zero : Tendsto (fun lam => (mpCompNeg γ lam)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hv_top
  have hD_inv_zero : Tendsto (fun lam => (mpDenom γ (mpCompNeg γ lam))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hD_top : Tendsto (fun lam => mpDenom γ (mpCompNeg γ lam)) (𝓝[>] 0) atTop := by
      refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hv_top |>.const_mul_atTop (r := 1 - γ) (by linarith))
      refine Filter.mem_of_superset self_mem_nhdsWithin fun lam hl => ?_
      have hv0 : 0 < mpCompNeg γ lam := mpCompNeg_pos hγ0.le hl
      change (1 - γ) * (mpCompNeg γ lam) ^ 2 ≤ mpDenom γ (mpCompNeg γ lam)
      unfold mpDenom; nlinarith [hv0]
    exact tendsto_inv_atTop_zero.comp hD_top
  have hb_lim : Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 0) := by
    have heq : (fun lam => hdRidgeBias γ lam r) =
        fun lam => r ^ 2 * (mpDenom γ (mpCompNeg γ lam))⁻¹ := by
      ext lam; unfold hdRidgeBias; rw [div_eq_mul_inv]
    rw [heq]
    simpa using hD_inv_zero.const_mul (r ^ 2)
  have hv_lim : Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 * γ / (1 - γ))) := by
    have hden_lim : Tendsto (fun lam =>
        (1 - γ) + 2 * (mpCompNeg γ lam)⁻¹ + ((mpCompNeg γ lam)⁻¹) ^ 2)
        (𝓝[>] 0) (𝓝 (1 - γ)) := by
      have := ((tendsto_const_nhds (x := 1 - γ)).add (hinv_zero.const_mul 2)).add (hinv_zero.pow 2)
      simpa using this
    have hquot := (tendsto_const_nhds (x := σ ^ 2 * γ)).div hden_lim (by linarith)
    refine hquot.congr' ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin fun lam hl => ?_
    have hv0 : 0 < mpCompNeg γ lam := mpCompNeg_pos hγ0.le hl
    change σ ^ 2 * γ / (1 - γ + 2 * (mpCompNeg γ lam)⁻¹ + (mpCompNeg γ lam)⁻¹ ^ 2) =
      σ ^ 2 * γ * (mpCompNeg γ lam) ^ 2 / mpDenom γ (mpCompNeg γ lam)
    set v := mpCompNeg γ lam
    unfold mpDenom
    have hD_ne : (1 + v) ^ 2 - γ * v ^ 2 ≠ 0 := (mpDenom_pos hγ0.le hl).ne'
    have hden_eq : 1 - γ + 2 * v⁻¹ + (v⁻¹) ^ 2 = ((1 + v) ^ 2 - γ * v ^ 2) / v ^ 2 := by
      field_simp [hv0.ne']; ring
    rw [hden_eq]
    field_simp [hv0.ne', hD_ne]
  have hr_lim : Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ)) := by
    unfold hdRidgeRisk ridgelessRisk
    rw [if_pos hγ1]
    simpa using hb_lim.add hv_lim
  exact ⟨hv_top, hb_lim, hv_lim, hr_lim⟩

/-- Overparameterized (`γ > 1`) ridgeless limit as `λ → 0⁺`:
`v_γ(λ) → (γ - 1)⁻¹`, `B_γ(λ) → r² (1 - 1/γ)`, `V_γ(λ) → σ² / (γ - 1)`,
`R_γ(λ) → ridgelessRisk γ r σ`. -/
theorem hdRidgeRisk_tendsto_over {γ r σ : ℝ} (hγ1 : 1 < γ) :
    Tendsto (mpCompNeg γ) (𝓝[>] 0) (𝓝 (γ - 1)⁻¹) ∧
    Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 (r ^ 2 * (1 - 1 / γ))) ∧
    Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 / (γ - 1))) ∧
    Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ)) := by
  have hgm : 0 < γ - 1 := by linarith
  have hgm_ne : γ - 1 ≠ 0 := hgm.ne'
  have hγ0 : 0 < γ := by linarith
  have hlo : Tendsto (fun lam : ℝ => (γ - 1)⁻¹ - lam * γ / (γ - 1) ^ 3) (𝓝[>] 0) (𝓝 (γ - 1)⁻¹) := by
    have hcont : Continuous (fun lam : ℝ => (γ - 1)⁻¹ - lam * γ / (γ - 1) ^ 3) := by fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hv_lim : Tendsto (mpCompNeg γ) (𝓝[>] 0) (𝓝 (γ - 1)⁻¹) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · refine Filter.mem_of_superset self_mem_nhdsWithin fun lam hl => ?_
      have hl' : 0 < lam := hl
      set v := mpCompNeg γ lam
      have hv0 : 0 < v := mpCompNeg_pos hγ0.le hl'
      have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ0.le hl'
      have hlin : (γ - 1) * v = 1 - lam * v * (1 + v) := by linarith [hq]
      have hpos_t : 0 < lam * v * (1 + v) := by positivity
      have hup : v < (γ - 1)⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ hgm]; linarith [hlin, hpos_t]
      have h1v : 1 + v < γ / (γ - 1) := by
        have hrew1 : 1 + (γ - 1)⁻¹ = γ / (γ - 1) := by field_simp [hgm_ne]; ring
        linarith
      have hprod : lam * v * (1 + v) < lam * γ / (γ - 1) ^ 2 := by
        have hmul : v * (1 + v) < (γ - 1)⁻¹ * (γ / (γ - 1)) :=
          mul_lt_mul'' hup h1v hv0.le (by linarith)
        have hmul' := mul_lt_mul_of_pos_left hmul hl'
        have heq_p : lam * ((γ - 1)⁻¹ * (γ / (γ - 1))) = lam * γ / (γ - 1) ^ 2 := by
          field_simp [hgm_ne]
        linarith [hmul', heq_p]
      have hdiv := (div_lt_iff₀ hgm).mpr (by linarith : 1 - lam * γ / (γ - 1) ^ 2 < v * (γ - 1))
      have hrew : (1 - lam * γ / (γ - 1) ^ 2) / (γ - 1) = (γ - 1)⁻¹ - lam * γ / (γ - 1) ^ 3 := by
        field_simp [hgm_ne]
      exact le_of_lt (by linarith : (γ - 1)⁻¹ - lam * γ / (γ - 1) ^ 3 < v)
    · refine Filter.mem_of_superset self_mem_nhdsWithin fun lam hl => ?_
      have hl' : 0 < lam := hl
      set v := mpCompNeg γ lam
      have hv0 : 0 < v := mpCompNeg_pos hγ0.le hl'
      have hq : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := mpCompNeg_quad hγ0.le hl'
      have hlin : (γ - 1) * v = 1 - lam * v * (1 + v) := by linarith [hq]
      have hpos_t : 0 < lam * v * (1 + v) := by positivity
      show v ≤ (γ - 1)⁻¹
      rw [inv_eq_one_div, le_div_iff₀ hgm]; linarith [hlin, hpos_t]
  have hD_val : mpDenom γ (γ - 1)⁻¹ = γ / (γ - 1) := by
    unfold mpDenom; field_simp [hgm_ne]; ring
  have hD_lim : Tendsto (fun lam => mpDenom γ (mpCompNeg γ lam)) (𝓝[>] 0) (𝓝 (γ / (γ - 1))) := by
    rw [← hD_val]
    have hcont : Continuous (mpDenom γ) := by unfold mpDenom; fun_prop
    exact hcont.continuousAt.tendsto.comp hv_lim
  have hD_ne : γ / (γ - 1) ≠ 0 := (div_pos hγ0 hgm).ne'
  have hb_lim : Tendsto (fun lam => hdRidgeBias γ lam r) (𝓝[>] 0) (𝓝 (r ^ 2 * (1 - 1 / γ))) := by
    have h := (tendsto_const_nhds (x := r ^ 2)).div hD_lim hD_ne
    have hval : r ^ 2 / (γ / (γ - 1)) = r ^ 2 * (1 - 1 / γ) := by
      field_simp [hγ0.ne', hgm_ne]
    rw [hval] at h
    exact h
  have hv_risk_lim : Tendsto (fun lam => hdRidgeVar γ lam σ) (𝓝[>] 0) (𝓝 (σ ^ 2 / (γ - 1))) := by
    have hnum := ((hv_lim.pow 2).const_mul (σ ^ 2 * γ))
    have h := hnum.div hD_lim hD_ne
    have hval : σ ^ 2 * γ * ((γ - 1)⁻¹) ^ 2 / (γ / (γ - 1)) = σ ^ 2 / (γ - 1) := by
      field_simp [hγ0.ne', hgm_ne]
    rw [hval] at h
    exact h
  have hr_lim : Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ)) := by
    unfold hdRidgeRisk ridgelessRisk
    rw [if_neg (not_lt.mpr hγ1.le)]
    exact hb_lim.add hv_risk_lim
  exact ⟨hv_lim, hb_lim, hv_risk_lim, hr_lim⟩

/-- **Double-Descent Singularity at `γ = 1`**:
For any `σ > 0`, as `λ → 0⁺`, `v_1(λ) → +∞`, `B_1(λ) → 0`, and **`V_1(λ) → +∞`** (exact pole!). -/
theorem hdRidgeVar_tendsto_atTop_one {r σ : ℝ} (hσ : 0 < σ) :
    Tendsto (mpCompNeg 1) (𝓝[>] 0) atTop ∧
    Tendsto (fun lam => hdRidgeBias 1 lam r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun lam => hdRidgeVar 1 lam σ) (𝓝[>] 0) atTop := by
  have hv_top : Tendsto (mpCompNeg 1) (𝓝[>] 0) atTop := by
    refine Filter.tendsto_atTop.mpr fun M => ?_
    set K := max M 0 + 1
    have hK : 0 < K := by positivity
    have hKK : 0 < K * (K + 1) := by positivity
    have hδ : 0 < (K * (K + 1))⁻¹ := inv_pos.mpr hKK
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun lam hl => ?_
    have hv0 : 0 < mpCompNeg 1 lam := mpCompNeg_pos zero_le_one hl.1
    have hq : lam * (mpCompNeg 1 lam * (mpCompNeg 1 lam + 1)) = 1 := by
      have := mpCompNeg_quad (γ := 1) zero_le_one hl.1; linarith
    have hgt : K < mpCompNeg 1 lam := by
      by_contra hle; push_neg at hle
      have hp1 : mpCompNeg 1 lam * (mpCompNeg 1 lam + 1) ≤ K * (K + 1) := by nlinarith [hv0]
      have hp2 : lam * (K * (K + 1)) < 1 := by
        have h := mul_lt_mul_of_pos_right hl.2 hKK
        rw [inv_mul_cancel₀ hKK.ne'] at h
        exact h
      nlinarith [hl.1, hp1, hp2, hq]
    change M ≤ mpCompNeg 1 lam
    linarith [le_max_left M 0]
  have hb_lim : Tendsto (fun lam => hdRidgeBias 1 lam r) (𝓝[>] 0) (𝓝 0) := by
    have hD_top : Tendsto (fun lam => mpDenom 1 (mpCompNeg 1 lam)) (𝓝[>] 0) atTop := by
      have hrew : (fun lam => mpDenom 1 (mpCompNeg 1 lam)) = fun lam => 1 + 2 * mpCompNeg 1 lam := by
        ext lam; unfold mpDenom; ring
      rw [hrew]
      exact tendsto_atTop_add_const_left _ 1 (hv_top.const_mul_atTop (by norm_num))
    have heq : (fun lam => hdRidgeBias 1 lam r) =
        fun lam => r ^ 2 * (mpDenom 1 (mpCompNeg 1 lam))⁻¹ := by
      ext lam; unfold hdRidgeBias; rw [div_eq_mul_inv]
    rw [heq]
    simpa using (tendsto_inv_atTop_zero.comp hD_top).const_mul (r ^ 2)
  have hvar_top : Tendsto (fun lam => hdRidgeVar 1 lam σ) (𝓝[>] 0) atTop := by
    refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_
      (hv_top.const_mul_atTop (show 0 < σ ^ 2 / 3 by positivity))
    refine Filter.mem_of_superset (hv_top.eventually_ge_atTop 1) fun lam hge => ?_
    change σ ^ 2 / 3 * mpCompNeg 1 lam ≤
      σ ^ 2 * 1 * mpCompNeg 1 lam ^ 2 / ((1 + mpCompNeg 1 lam) ^ 2 - 1 * mpCompNeg 1 lam ^ 2)
    have hge' : 1 ≤ mpCompNeg 1 lam := hge
    have hden : (1 + mpCompNeg 1 lam) ^ 2 - 1 * mpCompNeg 1 lam ^ 2 = 1 + 2 * mpCompNeg 1 lam := by
      ring
    rw [hden, mul_one, le_div_iff₀ (show 0 < 1 + 2 * mpCompNeg 1 lam by linarith)]
    have hv2 : mpCompNeg 1 lam * (1 + 2 * mpCompNeg 1 lam) ≤ 3 * mpCompNeg 1 lam ^ 2 := by nlinarith [hge']
    have hm := mul_le_mul_of_nonneg_left hv2 (show 0 ≤ σ ^ 2 / 3 by positivity)
    linarith [hm]
  exact ⟨hv_top, hb_lim, hvar_top⟩

/-- **Overparameterized Ridgeless Phase Transition (`SNR > 1` vs `SNR ≤ 1`)**:
1. When `σ < r` (`SNR = r²/σ² > 1`): `γ* = r / (r - σ) > 1` is the **unique global minimizer**
   on `(1, ∞)`, achieving `2 r σ - σ² < r²`, and `ridgelessRisk γ r σ < r² ↔ r² / (r² - σ²) < γ`.
2. When `r ≤ σ` (`SNR ≤ 1`): `ridgelessRisk γ r σ > r²` for ALL `γ > 1` (never beats null predictor). -/
theorem ridgelessRisk_over_phase_transition {r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ) :
    (σ < r →
      let γStar := r / (r - σ)
      1 < γStar ∧
      ridgelessRisk γStar r σ = 2 * r * σ - σ ^ 2 ∧
      2 * r * σ - σ ^ 2 < r ^ 2 ∧
      (∀ γ : ℝ, 1 < γ →
        ridgelessRisk γStar r σ ≤ ridgelessRisk γ r σ ∧
        (γ ≠ γStar → ridgelessRisk γStar r σ < ridgelessRisk γ r σ)) ∧
      (∀ γ : ℝ, 1 < γ →
        (ridgelessRisk γ r σ < r ^ 2 ↔ r ^ 2 / (r ^ 2 - σ ^ 2) < γ))) ∧
    (r ≤ σ → ∀ γ : ℝ, 1 < γ → r ^ 2 < ridgelessRisk γ r σ) := by
  constructor
  · intro hsr γStar
    have hrm : 0 < r - σ := by linarith
    have hγS_gt : 1 < γStar := by
      dsimp only [γStar]; rw [one_lt_div hrm]; linarith
    have hval : ridgelessRisk γStar r σ = 2 * r * σ - σ ^ 2 := by
      unfold ridgelessRisk
      rw [if_neg (not_lt.mpr hγS_gt.le)]
      dsimp only [γStar]
      field_simp [hrm.ne', hr.ne', hσ.ne']
      ring
    have hlt_null : 2 * r * σ - σ ^ 2 < r ^ 2 := by nlinarith [sq_pos_of_pos hrm]
    have hmin : ∀ γ : ℝ, 1 < γ →
        ridgelessRisk γStar r σ ≤ ridgelessRisk γ r σ ∧
        (γ ≠ γStar → ridgelessRisk γStar r σ < ridgelessRisk γ r σ) := by
      intro γ hγ
      have hgm : 0 < γ - 1 := by linarith
      have hgap : ridgelessRisk γ r σ - (2 * r * σ - σ ^ 2) =
          (γ * (r - σ) - r) ^ 2 / (γ * (γ - 1)) := by
        unfold ridgelessRisk
        rw [if_neg (not_lt.mpr hγ.le)]
        field_simp [show γ ≠ 0 by linarith, hgm.ne']
        ring
      rw [hval]
      refine ⟨by linarith [div_nonneg (sq_nonneg (γ * (r - σ) - r)) (show 0 ≤ γ * (γ - 1) by positivity)],
        fun hne => ?_⟩
      have hz : γ * (r - σ) - r ≠ 0 := fun h0 =>
        hne (by dsimp only [γStar]; field_simp [hrm.ne']; linarith)
      have hpos := div_pos (sq_pos_of_ne_zero hz) (show 0 < γ * (γ - 1) by positivity)
      linarith
    have hnull_iff : ∀ γ : ℝ, 1 < γ →
        (ridgelessRisk γ r σ < r ^ 2 ↔ r ^ 2 / (r ^ 2 - σ ^ 2) < γ) := by
      intro γ hγ
      have hgm : 0 < γ - 1 := by linarith
      have hdiff : 0 < r ^ 2 - σ ^ 2 := by nlinarith
      unfold ridgelessRisk
      rw [if_neg (not_lt.mpr hγ.le), div_lt_iff₀ hdiff]
      have heq : r ^ 2 - (r ^ 2 * (1 - 1 / γ) + σ ^ 2 / (γ - 1)) =
          (γ * (r ^ 2 - σ ^ 2) - r ^ 2) / (γ * (γ - 1)) := by
        field_simp [show γ ≠ 0 by linarith, hgm.ne']; ring
      constructor <;> intro h
      · have hpos : 0 < (γ * (r ^ 2 - σ ^ 2) - r ^ 2) / (γ * (γ - 1)) := by linarith
        have := (div_pos_iff_of_pos_right (show 0 < γ * (γ - 1) by positivity)).mp hpos
        linarith
      · have hpos : 0 < (γ * (r ^ 2 - σ ^ 2) - r ^ 2) / (γ * (γ - 1)) :=
          div_pos (by linarith) (by positivity)
        linarith
    exact ⟨hγS_gt, hval, hlt_null, hmin, hnull_iff⟩
  · intro hrs γ hγ
    have hgm : 0 < γ - 1 := by linarith
    unfold ridgelessRisk
    rw [if_neg (not_lt.mpr hγ.le)]
    have heq : r ^ 2 * (1 - 1 / γ) + σ ^ 2 / (γ - 1) - r ^ 2 =
        (γ * (σ ^ 2 - r ^ 2) + r ^ 2) / (γ * (γ - 1)) := by
      field_simp [show γ ≠ 0 by linarith, hgm.ne']; ring
    have hσr : 0 ≤ σ ^ 2 - r ^ 2 := by nlinarith [hr, hσ, hrs]
    have hpos : 0 < (γ * (σ ^ 2 - r ^ 2) + r ^ 2) / (γ * (γ - 1)) :=
      div_pos (by nlinarith [sq_pos_of_pos hr, hγ, hσr]) (by positivity)
    linarith

/-- Helper: `R_γ(lam₁) ≤ R_γ(lam)` whenever `0 < lam < lam₁ < λ* = γ σ² / r²`. -/
lemma hdRidgeRisk_le_of_lt_half_opt {γ lam lam₁ r σ : ℝ} (hγ0 : 0 < γ)
    (hr : 0 < r) (hσ : 0 < σ) (hl : 0 < lam) (hll₁ : lam < lam₁)
    (hl₁S : lam₁ < γ * σ ^ 2 / r ^ 2) :
    hdRidgeRisk γ lam₁ r σ ≤ hdRidgeRisk γ lam r σ := by
  have hlam₁_pos : 0 < lam₁ := hl.trans hll₁
  have hlamS : 0 < γ * σ ^ 2 / r ^ 2 := hlam₁_pos.trans hl₁S
  have hv_lt : mpCompNeg γ lam₁ < mpCompNeg γ lam :=
    mpCompNeg_strictAnti_lam hγ0.le hl hlam₁_pos hll₁
  have hvS_lt : mpCompNeg γ (γ * σ ^ 2 / r ^ 2) < mpCompNeg γ lam₁ :=
    mpCompNeg_strictAnti_lam hγ0.le hlam₁_pos hlamS hl₁S
  have hgap₁ := hdRidgeRisk_opt_gap hγ0 hlam₁_pos hr hσ
  have hgap₂ := hdRidgeRisk_opt_gap hγ0 hl hr hσ
  dsimp only at hgap₁ hgap₂
  set v₁ := mpCompNeg γ lam₁
  set v₂ := mpCompNeg γ lam
  set vS := mpCompNeg γ (γ * σ ^ 2 / r ^ 2)
  have hD₁ : 0 < mpDenom γ v₁ := mpDenom_pos hγ0.le hlam₁_pos
  have hD₂ : 0 < mpDenom γ v₂ := mpDenom_pos hγ0.le hl
  have hvS_pos : 0 < vS := mpCompNeg_pos hγ0.le hlamS
  have h1 : 0 < (1 + vS) - γ * vS := by
    have := mpCompNeg_quad hγ0.le hlamS; nlinarith [hvS_pos, hlamS]
  have hDS : 0 < (1 + vS) ^ 2 - γ * vS ^ 2 := mpDenom_pos hγ0.le hlamS
  have hident : (v₂ - vS) ^ 2 * ((1 + v₁) ^ 2 - γ * v₁ ^ 2) -
      (v₁ - vS) ^ 2 * ((1 + v₂) ^ 2 - γ * v₂ ^ 2) =
      (v₂ - v₁) * ((v₁ - vS) * (v₂ - vS) * (2 * (1 + vS - γ * vS)) +
        ((1 + vS) ^ 2 - γ * vS ^ 2) * (v₁ + v₂ - 2 * vS)) := by ring
  have hcomp : (v₁ - vS) ^ 2 * mpDenom γ v₂ ≤ (v₂ - vS) ^ 2 * mpDenom γ v₁ := by
    unfold mpDenom
    have hpos_rhs : 0 < (v₂ - v₁) * ((v₁ - vS) * (v₂ - vS) * (2 * (1 + vS - γ * vS)) +
        ((1 + vS) ^ 2 - γ * vS ^ 2) * (v₁ + v₂ - 2 * vS)) := by
      apply mul_pos (sub_pos.mpr hv_lt)
      apply add_pos
      · exact mul_pos (mul_pos (sub_pos.mpr hvS_lt) (sub_pos.mpr (hvS_lt.trans hv_lt))) (by linarith)
      · exact mul_pos hDS (by linarith)
    linarith [hident, hpos_rhs]
  have hdiv : (v₁ - vS) ^ 2 / mpDenom γ v₁ ≤ (v₂ - vS) ^ 2 / mpDenom γ v₂ :=
    (div_le_div_iff₀ hD₁ hD₂).mpr hcomp
  have hscaled : r ^ 2 * (v₁ - vS) ^ 2 / (vS * (1 + vS) * mpDenom γ v₁) ≤
      r ^ 2 * (v₂ - vS) ^ 2 / (vS * (1 + vS) * mpDenom γ v₂) := by
    have hcoef : 0 ≤ r ^ 2 / (vS * (1 + vS)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdiv hcoef
    have h1vS : 1 + vS ≠ 0 := by linarith
    have he1 : r ^ 2 * (v₁ - vS) ^ 2 / (vS * (1 + vS) * mpDenom γ v₁) =
        r ^ 2 / (vS * (1 + vS)) * ((v₁ - vS) ^ 2 / mpDenom γ v₁) := by
      field_simp [hvS_pos.ne', h1vS, hD₁.ne']
    have he2 : r ^ 2 * (v₂ - vS) ^ 2 / (vS * (1 + vS) * mpDenom γ v₂) =
        r ^ 2 / (vS * (1 + vS)) * ((v₂ - vS) ^ 2 / mpDenom γ v₂) := by
      field_simp [hvS_pos.ne', h1vS, hD₂.ne']
    rw [he1, he2]; exact h1
  linarith

/-- **Optimal Ridge Strictly Beats Ridgeless Interpolation** for EVERY `γ ≠ 1` (`r > 0, σ > 0`)
and stays strictly below `r²` even at `γ = 1` where ridgeless blows up! -/
theorem hdRidgeOpt_beats_ridgeless {γ r σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    (hr : 0 < r) (hσ : 0 < σ) :
    hdRidgeOptRisk γ r σ < ridgelessRisk γ r σ := by
  set lam₁ := γ * σ ^ 2 / (2 * r ^ 2)
  have hlam₁_pos : 0 < lam₁ := by dsimp only [lam₁]; positivity
  have hl₁_lt : lam₁ < γ * σ ^ 2 / r ^ 2 := by
    have he : lam₁ = (γ * σ ^ 2 / r ^ 2) / 2 := by dsimp only [lam₁]; ring
    have hp : 0 < γ * σ ^ 2 / r ^ 2 := by positivity
    linarith
  have hopt_lt_lam₁ : hdRidgeOptRisk γ r σ < hdRidgeRisk γ lam₁ r σ :=
    ((hdRidgeRisk_unique_opt hγ0 hr hσ).2 lam₁ hlam₁_pos).2 hl₁_lt.ne
  have hlim : Tendsto (fun lam => hdRidgeRisk γ lam r σ) (𝓝[>] 0) (𝓝 (ridgelessRisk γ r σ)) := by
    rcases lt_or_gt_of_ne hγ1 with hlt | hgt
    · exact (hdRidgeRisk_tendsto_under hγ0 hlt).2.2.2
    · exact (hdRidgeRisk_tendsto_over hgt).2.2.2
  have hle_lam₁ : hdRidgeRisk γ lam₁ r σ ≤ ridgelessRisk γ r σ :=
    ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hlam₁_pos) fun lam hl =>
      hdRidgeRisk_le_of_lt_half_opt hγ0 hr hσ hl.1 hl.2 hl₁_lt)
  linarith

/-! ### 6. Concrete Quantitative Witness (`r = 2, σ = 1, SNR = 4`) -/

/-- **D39 Quantitative Double-Descent Witness (`r = 2, σ = 1`, `SNR = 4`)**:
1. Underparameterized climb: `ridgelessRisk (1/5) 2 1 = 1/4`, `ridgelessRisk (9/10) 2 1 = 9`;
2. Interpolation peak: `ridgelessRisk (10/9) 2 1 = 47/5 = 9.4`, and `V_1(λ) → +∞` as `λ → 0⁺`;
3. Overparameterized second descent: unique minimum at `γ* = 2` with
   `ridgelessRisk 2 2 1 = 3 < 4 = r²` (strictly below both null risk and peak `9.4`!);
4. Optimal ridge pole elimination at `γ = 1, λ* = 1/4`:
   `hdRidgeOptRisk 1 2 1 = (√17 - 1) / 2 < 2 < 3 < 9 < 47/5`. -/
theorem d39_double_descent_witness :
    ridgelessRisk (1 / 5) 2 1 = 1 / 4 ∧
    ridgelessRisk (9 / 10) 2 1 = 9 ∧
    ridgelessRisk (10 / 9) 2 1 = 47 / 5 ∧
    ridgelessRisk 2 2 1 = 3 ∧
    (3 : ℝ) < 2 ^ 2 ∧
    hdRidgeOptRisk 1 2 1 = (Real.sqrt 17 - 1) / 2 ∧
    hdRidgeOptRisk 1 2 1 < 2 := by
  have hv_opt : mpCompNeg 1 (1 / 4) = (Real.sqrt 17 - 1) / 2 := by
    symm
    apply mpCompNeg_eq_unique zero_le_one (by norm_num)
    · have h4 : (4 : ℝ) < Real.sqrt 17 := by
        rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      nlinarith [hsq]
  have hopt_eq : hdRidgeOptRisk 1 2 1 = (Real.sqrt 17 - 1) / 2 := by
    unfold hdRidgeOptRisk
    have hlam : (1 : ℝ) * 1 ^ 2 / 2 ^ 2 = 1 / 4 := by norm_num
    rw [hlam, hv_opt]
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < 1 + (Real.sqrt 17 - 1) / 2 := by linarith [Real.sqrt_nonneg 17]
    rw [div_eq_iff hpos.ne']
    nlinarith [hsq]
  have hopt_lt : hdRidgeOptRisk 1 2 1 < 2 := by
    rw [hopt_eq]
    have h5 : Real.sqrt 17 < 5 := by
      rw [show (5 : ℝ) = Real.sqrt 25 by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_, ?_, by norm_num, hopt_eq, hopt_lt⟩ <;>
    (unfold ridgelessRisk; norm_num)

end TheoryLab.NNSubRiemannian.D39DoubleDescent
