import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic
import TheoryLab.Support.BooleanFourierHypercontractivityAndArrow
import TheoryLab.Support.RKHSZaslavskyTropicalAndJL
import TheoryLab.Support.CoveringDudleyFlowRSAndShamir

/-!
# Support: Rademacher Quadratic Matrix Concentration & `1/4`-Net Operator-Norm Bounds

Reusable pure-mathematics concentration helpers supporting Flagship **D35 Stage 2**
(`D35NonlinearXORSeparation.lean`):

1. `sgnB_subgaussian_mgf`: bridges `A51.sgnB` to `A52.rademacher_subgaussian_mgf`.
2. `rademacher_linear_tail`: exact Hoeffding two-sided tail for linear Rademacher sums.
3. `rademacher_exp_sq_le`: Hubbard–Stratonovich bound `𝔼_x[exp(t (vᵀ x)²)] ≤ (1 - 2t)^{-1/2}`
   for all `∑ v_j² ≤ 1` and `0 ≤ t < 1/2`.
4. `exp_le_one_add_add_half_sq_exp_abs`: elementary `exp r ≤ 1 + r + (r² / 2) exp |r|`.
5. `rademacher_quad_subexp_mgf`: `𝔼_x[exp(s (χ(x)(vᵀ x)² - μ))] ≤ exp(1024 s²)` for `|s| ≤ 1/8`.
6. `exists_ball_quarter_net`: extracts an internal `1/4`-cover of `closedBall 0 1` with
   `card ≤ 9^d` directly from `M54.covering_packing_dudley_and_gumbel_max`.
7. `symm_mat_opNorm_le_two_net`: `‖A‖_op ≤ 2 max_{v ∈ N} |vᵀ A v|` for symmetric `A`.
8. `sample_quad_matrix_opNorm_tail`: finite-sample operator-norm tail for
   `A_χ(S) = (1/n) ∑_l χ(x_l) x_l x_lᵀ` around `𝔼[A_χ]`, giving failure probability
   `≤ 2 * 9^d * exp(-n ε² / 16384)` for all `0 < ε ≤ 256` and `n ≥ 1`.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian.A51

namespace TheoryLab.Support

/-- Sub-Gaussian MGF for `A51.sgnB` coordinates (reusing `A52.rademacher_subgaussian_mgf`). -/
theorem sgnB_subgaussian_mgf {d : ℕ} (v : Fin d → ℝ) (s : ℝ) :
    bExp (fun x => Real.exp (s * ∑ j : Fin d, v j * sgnB (x j))) ≤
      Real.exp (s ^ 2 * (∑ j : Fin d, v j ^ 2) / 2) := by
  let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun r j => !(r j)
      invFun := fun r j => !(r j)
      left_inv := fun r => by ext j; simp
      right_inv := fun r => by ext j; simp }
  have hsum : bExp (fun x => Real.exp (s * ∑ j : Fin d, v j * sgnB (x j))) =
      ((1 : ℝ) / (2 : ℝ) ^ d) *
        ∑ r : Fin d → Bool,
          Real.exp (s * ∑ j : Fin d, TheoryLab.NNSubRiemannian.A52.rSign (r j) * v j) := by
    unfold bExp
    rw [one_div, ← Equiv.sum_comp e]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, Equiv.coe_fn_mk, sgnB, TheoryLab.NNSubRiemannian.A52.rSign]
    by_cases h : r j = true <;> simp [h]
  rw [hsum]
  have hm := TheoryLab.NNSubRiemannian.A52.rademacher_subgaussian_mgf v s
  exact hm.1.le.trans hm.2

/-- Two-sided Hoeffding tail for a linear Rademacher sum `∑ j, v j * sgnB (x j)`. -/
theorem rademacher_linear_tail {d : ℕ} (v : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun x : Fin d → Bool => t < |∑ j : Fin d, v j * sgnB (x j)|)).card : ℝ) /
      (2 : ℝ) ^ d ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ j : Fin d, v j ^ 2)) := by
  set V : ℝ := ∑ j : Fin d, v j ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hV0 : V = 0
  · have hv0 : ∀ j : Fin d, v j = 0 := fun j => by
      have hle : v j ^ 2 ≤ V :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have : v j ^ 2 = 0 := le_antisymm (hle.trans_eq hV0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    have hempty : (Finset.univ.filter (fun x : Fin d → Bool =>
        t < |∑ j : Fin d, v j * sgnB (x j)|)) = ∅ := by
      ext x; simp [hv0, not_lt.mpr ht]
    rw [hempty]; simp [hV0]
  have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
  have hone : ∀ (w : Fin d → ℝ), (∑ j : Fin d, w j ^ 2) = V →
      ((Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, w j * sgnB (x j))).card : ℝ) /
        (2 : ℝ) ^ d ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
    intro w hw
    set s : ℝ := t / V
    have hs_nn : 0 ≤ s := div_nonneg ht hV_pos.le
    let A := Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, w j * sgnB (x j))
    have hmark : ((A.card : ℝ) / (2 : ℝ) ^ d) * Real.exp (s * t) ≤
        bExp (fun x => Real.exp (s * ∑ j : Fin d, w j * sgnB (x j))) := by
      unfold bExp
      have hsum_le : ∑ x ∈ A, Real.exp (s * t) ≤
          ∑ x : Fin d → Bool, Real.exp (s * ∑ j : Fin d, w j * sgnB (x j)) := by
        calc ∑ x ∈ A, Real.exp (s * t)
            ≤ ∑ x ∈ A, Real.exp (s * ∑ j : Fin d, w j * sgnB (x j)) := by
              refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
              have hlt : t < ∑ j : Fin d, w j * sgnB (x j) := (Finset.mem_filter.mp hx).2
              exact mul_le_mul_of_nonneg_left hlt.le hs_nn
          _ ≤ ∑ x : Fin d → Bool, Real.exp (s * ∑ j : Fin d, w j * sgnB (x j)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹)
      calc ((A.card : ℝ) / (2 : ℝ) ^ d) * Real.exp (s * t)
          = ((2 : ℝ) ^ d)⁻¹ * ((A.card : ℝ) * Real.exp (s * t)) := by ring
        _ ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, Real.exp (s * ∑ j : Fin d, w j * sgnB (x j)) :=
            hmul
    have hmgf := sgnB_subgaussian_mgf w s
    rw [hw] at hmgf
    have hcomb := hmark.trans hmgf
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(s * t))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    refine hmul.trans_eq ?_
    congr 1; simp only [s]; field_simp [hV_pos.ne']; ring
  have hsub : (Finset.univ.filter (fun x : Fin d → Bool =>
      t < |∑ j : Fin d, v j * sgnB (x j)|)) ⊆
      (Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, v j * sgnB (x j))) ∪
      (Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, (-v j) * sgnB (x j))) := by
    intro x hx
    have hlt := (Finset.mem_filter.mp hx).2
    rw [lt_abs] at hlt
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hlt with h | h
    · exact Or.inl h
    · right; simpa [neg_mul, Finset.sum_neg_distrib] using h
  have hcard : ((Finset.univ.filter (fun x : Fin d → Bool =>
      t < |∑ j : Fin d, v j * sgnB (x j)|)).card : ℝ) ≤
      ((Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, v j * sgnB (x j))).card : ℝ) +
      ((Finset.univ.filter (fun x : Fin d → Bool => t < ∑ j : Fin d, (-v j) * sgnB (x j))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := hone v rfl
  have h2 := hone (fun j => -v j) (by simp [V])
  have hdiv := div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d)
  rw [add_div] at hdiv
  linarith

/-- Elementary bound `exp r ≤ 1 + r + (r² / 2) * exp |r|` for all `r : ℝ`. -/
lemma exp_le_one_add_add_half_sq_exp_abs (r : ℝ) :
    Real.exp r ≤ 1 + r + (r ^ 2 / 2) * Real.exp |r| := by
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]
    let g : ℝ → ℝ := fun x => 1 + x + (x ^ 2 / 2) * Real.exp x - Real.exp x
    let g' : ℝ → ℝ := fun x => 1 + (x + x ^ 2 / 2 - 1) * Real.exp x
    have hg_d : ∀ x, HasDerivAt g (g' x) x := fun x => by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := by simpa using (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
      have h2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      convert (h1.add (h2.mul (Real.hasDerivAt_exp x))).sub (Real.hasDerivAt_exp x) using 1
      simp only [g']; ring
    have hg'_d : ∀ x, HasDerivAt g' ((2 * x + x ^ 2 / 2) * Real.exp x) x := fun x => by
      have h1 : HasDerivAt (fun u : ℝ => u + u ^ 2 / 2 - 1) (1 + x) x := by
        have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
          convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
        convert ((hasDerivAt_id x).add hsq).sub (hasDerivAt_const x 1) using 1; ring
      convert (hasDerivAt_const x 1).add (h1.mul (Real.hasDerivAt_exp x)) using 1; ring
    have hg'_mono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hg'_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hg'_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [(hg'_d x).deriv]
          exact mul_nonneg (by positivity) (Real.exp_pos x).le)
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
          rw [(hg_d x).deriv]
          have h0 : g' 0 = 0 := by simp [g']
          have := hg'_mono Set.left_mem_Ici hx0 hx0
          linarith)
    have h0 : g 0 = 0 := by simp [g]
    have hle := hg_mono Set.left_mem_Ici hr hr
    simp only [g, h0] at hle
    linarith
  · rw [abs_of_neg hr]
    let h : ℝ → ℝ := fun x => 1 + x + x ^ 2 / 2 - Real.exp x
    have hh_d : ∀ x, HasDerivAt h (1 + x - Real.exp x) x := fun x => by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      convert (((hasDerivAt_const x 1).add (hasDerivAt_id x)).add hsq).sub (Real.hasDerivAt_exp x)
        using 1; ring
    have hh_anti : AntitoneOn h (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hh_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_d x).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [(hh_d x).deriv]
          have := Real.add_one_le_exp x
          linarith)
    have hh0 : h 0 = 0 := by simp [h]
    have hge : 0 ≤ h r := by
      have := hh_anti hr.le Set.right_mem_Iic hr.le
      linarith
    have hexp1 : 1 ≤ Real.exp (-r) := by
      have := Real.add_one_le_exp (-r)
      linarith
    have hterm : r ^ 2 / 2 ≤ (r ^ 2 / 2) * Real.exp (-r) :=
      le_mul_of_one_le_right (by positivity) hexp1
    simp only [h] at hge
    linarith

/-- Hubbard–Stratonovich Gaussian linearization bound:
`𝔼_x[exp(t (∑ v_j x_j)²)] ≤ (√(1 - 2 t))⁻¹` for all `∑ v_j² ≤ 1` and `0 ≤ t < 1/2`. -/
theorem rademacher_exp_sq_le {d : ℕ} (v : Fin d → ℝ) (hv : ∑ j : Fin d, v j ^ 2 ≤ 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    bExp (fun x => Real.exp (t * (∑ j : Fin d, v j * sgnB (x j)) ^ 2)) ≤
      (Real.sqrt (1 - 2 * t))⁻¹ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [bExp_const]
  have h1m : 0 < 1 - 2 * t := by linarith
  have hb : 0 < (1 - 2 * t) / 2 := by linarith
  set c : ℝ := Real.sqrt (2 * t)
  have hc_sq : c ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hlin : ∀ u : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ g : ℝ, Real.exp (c * u * g - g ^ 2 / 2) =
        Real.exp (t * u ^ 2) := by
    intro u
    have hcomp : ∀ g : ℝ, Real.exp (c * u * g - g ^ 2 / 2) =
        Real.exp (t * u ^ 2) * Real.exp (-(1 / 2 : ℝ) * (g - c * u) ^ 2) := fun g => by
      rw [← Real.exp_add]; congr 1
      have : (c * u) ^ 2 = 2 * t * u ^ 2 := by rw [mul_pow, hc_sq]
      nlinarith
    simp_rw [hcomp, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_sub_right_eq_self (fun g : ℝ => Real.exp (-(1 / 2 : ℝ) * g ^ 2)) (c * u)]
    rw [integral_gaussian (1 / 2 : ℝ)]
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [hpi]
    have hsne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [Real.pi_pos])).ne'
    field_simp [hsne]
  have hint_x : ∀ x : Fin d → Bool,
      MeasureTheory.Integrable (fun g : ℝ =>
        Real.exp (c * (∑ j : Fin d, v j * sgnB (x j)) * g - g ^ 2 / 2)) := by
    intro x
    set u := ∑ j : Fin d, v j * sgnB (x j)
    have heq : (fun g : ℝ => Real.exp (c * u * g - g ^ 2 / 2)) =
        fun g => Real.exp (t * u ^ 2) * Real.exp (-(1 / 2 : ℝ) * (g - c * u) ^ 2) := by
      funext g; rw [← Real.exp_add]; congr 1
      have : (c * u) ^ 2 = 2 * t * u ^ 2 := by rw [mul_pow, hc_sq]
      nlinarith
    rw [heq]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
      (c * u)).const_mul _
  have hlhs : bExp (fun x => Real.exp (t * (∑ j : Fin d, v j * sgnB (x j)) ^ 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ g : ℝ, Real.exp (-(g ^ 2 / 2)) *
          bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j))) := by
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hpull : (fun g : ℝ => ∑ x : Fin d → Bool,
          Real.exp (c * (∑ j : Fin d, v j * sgnB (x j)) * g - g ^ 2 / 2)) =
        fun g => (2 : ℝ) ^ d * (Real.exp (-(g ^ 2 / 2)) *
          bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)))) := by
      funext g
      calc ∑ x : Fin d → Bool, Real.exp (c * (∑ j : Fin d, v j * sgnB (x j)) * g - g ^ 2 / 2)
          = ∑ x : Fin d → Bool, Real.exp (-(g ^ 2 / 2)) *
              Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)) :=
            Finset.sum_congr rfl fun x _ => by rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp (-(g ^ 2 / 2)) *
              ∑ x : Fin d → Bool, Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)) :=
            (Finset.mul_sum _ _ _).symm
        _ = _ := by unfold bExp; field_simp [h2ne]
    change ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, Real.exp (t * (∑ j : Fin d, v j * sgnB (x j)) ^ 2) = _
    simp_rw [← hlin]
    rw [← Finset.mul_sum, ← MeasureTheory.integral_finset_sum Finset.univ (fun x _ => hint_x x),
      hpull, MeasureTheory.integral_const_mul]
    rw [mul_left_comm ((2 : ℝ) ^ d)⁻¹, ← mul_assoc ((2 : ℝ) ^ d)⁻¹, inv_mul_cancel₀ h2ne, one_mul]
  rw [hlhs]
  have hint_lhs : MeasureTheory.Integrable (fun g : ℝ =>
      Real.exp (-(g ^ 2 / 2)) *
        bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)))) := by
    have heq : (fun g : ℝ => Real.exp (-(g ^ 2 / 2)) *
        bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)))) =
        fun g => ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool,
          Real.exp (c * (∑ j : Fin d, v j * sgnB (x j)) * g - g ^ 2 / 2) := by
      funext g; unfold bExp
      rw [← mul_assoc, mul_comm (Real.exp (-(g ^ 2 / 2))) ((2 : ℝ) ^ d)⁻¹, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => by rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (MeasureTheory.integrable_finset_sum Finset.univ fun x _ => hint_x x).const_mul _
  have hint_rhs : MeasureTheory.Integrable (fun g : ℝ => Real.exp (-((1 - 2 * t) / 2) * g ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hpt : ∀ g : ℝ,
      Real.exp (-(g ^ 2 / 2)) *
        bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j))) ≤
      Real.exp (-((1 - 2 * t) / 2) * g ^ 2) := fun g => by
    have hm := sgnB_subgaussian_mgf v (c * g)
    have hsq_le : (c * g) ^ 2 * (∑ j : Fin d, v j ^ 2) / 2 ≤ t * g ^ 2 := by
      have : (c * g) ^ 2 = 2 * t * g ^ 2 := by rw [mul_pow, hc_sq]
      nlinarith [sq_nonneg g]
    calc Real.exp (-(g ^ 2 / 2)) *
          bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)))
        ≤ Real.exp (-(g ^ 2 / 2)) * Real.exp (t * g ^ 2) :=
          mul_le_mul_of_nonneg_left (hm.trans (Real.exp_le_exp.mpr hsq_le)) (Real.exp_pos _).le
      _ = Real.exp (-((1 - 2 * t) / 2) * g ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_le := MeasureTheory.integral_mono hint_lhs hint_rhs hpt
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ g : ℝ, Real.exp (-(g ^ 2 / 2)) *
          bExp (fun x => Real.exp ((c * g) * ∑ j : Fin d, v j * sgnB (x j)))
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ∫ g : ℝ, Real.exp (-((1 - 2 * t) / 2) * g ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * t) / 2)) := by
        rw [integral_gaussian ((1 - 2 * t) / 2)]
    _ = (Real.sqrt (1 - 2 * t))⁻¹ := by
        have hdiv : Real.pi / ((1 - 2 * t) / 2) = 2 * Real.pi / (1 - 2 * t) := by
          field_simp [h1m.ne']
        rw [hdiv, Real.sqrt_div (by linarith [Real.pi_pos])]
        field_simp [(Real.sqrt_pos.mpr (by linarith [Real.pi_pos] : 0 < 2 * Real.pi)).ne',
          (Real.sqrt_pos.mpr h1m).ne']

/-- Sub-exponential MGF bound for centered sign-weighted quadratic Rademacher forms:
`𝔼_x[exp(s (χ(x) (vᵀ x)² - μ))] ≤ exp(1024 s²)` for all `∑ v_j² ≤ 1`, `|χ| = 1`, `|s| ≤ 1/8`. -/
theorem rademacher_quad_subexp_mgf {d : ℕ} (v : Fin d → ℝ) (hv : ∑ j : Fin d, v j ^ 2 ≤ 1)
    (χ : (Fin d → Bool) → ℝ) (hχ : ∀ x, |χ x| = 1) {s : ℝ} (hs : |s| ≤ 1 / 8) :
    let μ := bExp (fun x => χ x * (∑ j : Fin d, v j * sgnB (x j)) ^ 2)
    bExp (fun x => Real.exp (s * (χ x * (∑ j : Fin d, v j * sgnB (x j)) ^ 2 - μ))) ≤
      Real.exp (1024 * s ^ 2) := by
  intro μ
  let u : (Fin d → Bool) → ℝ := fun x => ∑ j : Fin d, v j * sgnB (x j)
  let Z : (Fin d → Bool) → ℝ := fun x => χ x * u x ^ 2 - μ
  have hu2_exp : bExp (fun x => u x ^ 2) = ∑ j : Fin d, v j ^ 2 := by
    have h1 : ∀ x : Fin d → Bool, u x = ∑ k : Fin d, v k * walsh {k} x := by
      intro x; simp [u, walsh]
    calc bExp (fun x => u x ^ 2)
        = bExp (fun x => ∑ k : Fin d, ∑ l : Fin d, (v k * v l) * (walsh {k} x * walsh {l} x)) := by
            congr 1; funext x; rw [h1 x, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ k : Fin d, ∑ l : Fin d, (v k * v l) * bInner (walsh {k}) (walsh {l}) := by
            simp_rw [bExp_sum, bExp_smul]; rfl
      _ = ∑ k : Fin d, v k ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => by simp [bInner_walsh, sq]
  have hμ_abs : |μ| ≤ 1 := by
    calc |μ| ≤ bExp (fun x => |χ x * u x ^ 2|) := by
            change |((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, χ x * u x ^ 2| ≤ ((2 : ℝ) ^ d)⁻¹ * ∑ x : Fin d → Bool, |χ x * u x ^ 2|
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = bExp (fun x => u x ^ 2) := by
            unfold bExp; congr 1; exact Finset.sum_congr rfl fun x _ => by dsimp only; rw [abs_mul, hχ x, one_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 := by rw [hu2_exp]; exact hv
  have hZ_mean : bExp Z = 0 := by
    change bExp (fun x => χ x * u x ^ 2 - μ) = 0
    unfold bExp
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_sub]
    have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    change μ - ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d * μ) = 0
    field_simp [h2ne]; ring
  have hZ_pt : ∀ x, Z x ^ 2 / 2 * Real.exp (|s| * |Z x|) ≤
      1024 / Real.sqrt 2 * Real.exp ((1 / 4 : ℝ) * u x ^ 2) := by
    intro x
    have hZ_abs : |Z x| ≤ u x ^ 2 + 1 := by
      calc |χ x * u x ^ 2 - μ| ≤ |χ x * u x ^ 2| + |μ| := abs_sub _ _
        _ = u x ^ 2 + |μ| := by rw [abs_mul, hχ x, one_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ u x ^ 2 + 1 := by linarith
    have hZ_sq : Z x ^ 2 / 2 ≤ u x ^ 4 + 1 := by
      have hsq : Z x ^ 2 ≤ (u x ^ 2 + 1) ^ 2 := by
        nlinarith [sq_abs (Z x), abs_nonneg (Z x)]
      nlinarith [sq_nonneg (u x ^ 2 - 1)]
    have hu4 : u x ^ 4 ≤ 256 * Real.exp ((1 / 8 : ℝ) * u x ^ 2) := by
      have h1 : u x ^ 2 / 16 ≤ Real.exp (u x ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (u x ^ 2 / 16)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul] at h2
      have : (u x ^ 2 / 16) ^ 2 = u x ^ 4 / 256 := by ring
      rw [this, show (2 : ℕ) * (u x ^ 2 / 16) = (1 / 8 : ℝ) * u x ^ 2 by ring] at h2
      linarith
    have hexp_sZ : Real.exp (|s| * |Z x|) ≤
        Real.exp (1 / 8) * Real.exp ((1 / 8 : ℝ) * u x ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : |s| * |Z x| ≤ (1 / 8 : ℝ) * (u x ^ 2 + 1) :=
        mul_le_mul hs hZ_abs (abs_nonneg _) (by norm_num)
      linarith
    have he18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      have h := Real.exp_bound (show |(1 / 8 : ℝ)| ≤ 1 by norm_num) (n := 2) (by norm_num)
      have hb := (abs_le.mp h).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at hb
      linarith
    have hsqrt2 : (1 : ℝ) ≤ 1024 / (514 * Real.sqrt 2) := by
      have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt this
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc Z x ^ 2 / 2 * Real.exp (|s| * |Z x|)
        ≤ (u x ^ 4 + 1) * (Real.exp (1 / 8) * Real.exp ((1 / 8 : ℝ) * u x ^ 2)) :=
          mul_le_mul hZ_sq hexp_sZ (Real.exp_pos _).le (by positivity)
      _ ≤ (256 * Real.exp ((1 / 8 : ℝ) * u x ^ 2) + Real.exp ((1 / 8 : ℝ) * u x ^ 2)) *
            (2 * Real.exp ((1 / 8 : ℝ) * u x ^ 2)) := by
          have he1 : 1 ≤ Real.exp ((1 / 8 : ℝ) * u x ^ 2) :=
            Real.one_le_exp (by positivity)
          refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right he18 (Real.exp_pos _).le
      _ = 514 * Real.exp ((1 / 4 : ℝ) * u x ^ 2) := by
          have he : Real.exp ((1 / 8 : ℝ) * u x ^ 2) * Real.exp ((1 / 8 : ℝ) * u x ^ 2) =
              Real.exp ((1 / 4 : ℝ) * u x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
          calc (256 * Real.exp ((1 / 8 : ℝ) * u x ^ 2) + Real.exp ((1 / 8 : ℝ) * u x ^ 2)) *
                (2 * Real.exp ((1 / 8 : ℝ) * u x ^ 2))
              = 514 * (Real.exp ((1 / 8 : ℝ) * u x ^ 2) * Real.exp ((1 / 8 : ℝ) * u x ^ 2)) := by
                ring
            _ = 514 * Real.exp ((1 / 4 : ℝ) * u x ^ 2) := by rw [he]
      _ ≤ (1024 / Real.sqrt 2) * Real.exp ((1 / 4 : ℝ) * u x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
          have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
            calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
              _ = 3 / 2 := Real.sqrt_sq (by norm_num)
          linarith
  have h14 := rademacher_exp_sq_le v hv (t := 1 / 4) (by norm_num) (by norm_num)
  have hinv_eq : (Real.sqrt (1 - 2 * (1 / 4 : ℝ)))⁻¹ = Real.sqrt 2 := by
    rw [show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv, inv_inv]
  rw [hinv_eq] at h14
  have hstep1 : bExp (fun x => Real.exp (s * Z x)) ≤ 1 + 1024 * s ^ 2 := by
    calc bExp (fun x => Real.exp (s * Z x))
        ≤ bExp (fun x => 1 + s * Z x + s ^ 2 * (Z x ^ 2 / 2 * Real.exp (|s| * |Z x|))) := by
          refine bExp_mono fun x => ?_
          have h := exp_le_one_add_add_half_sq_exp_abs (s * Z x)
          rw [abs_mul] at h
          linarith [show (s * Z x) ^ 2 / 2 = s ^ 2 * (Z x ^ 2 / 2) by ring]
      _ = 1 + s * bExp Z + s ^ 2 * bExp (fun x => Z x ^ 2 / 2 * Real.exp (|s| * |Z x|)) := by
          rw [bExp_add, bExp_add, bExp_const, bExp_smul, bExp_smul]
      _ = 1 + s ^ 2 * bExp (fun x => Z x ^ 2 / 2 * Real.exp (|s| * |Z x|)) := by
          rw [hZ_mean, mul_zero, add_zero]
      _ ≤ 1 + s ^ 2 * ((1024 / Real.sqrt 2) * bExp (fun x => Real.exp ((1 / 4 : ℝ) * u x ^ 2))) := by
          have hb1 : bExp (fun x => Z x ^ 2 / 2 * Real.exp (|s| * |Z x|)) ≤
              bExp (fun x => (1024 / Real.sqrt 2) * Real.exp ((1 / 4 : ℝ) * u x ^ 2)) :=
            bExp_mono hZ_pt
          rw [bExp_smul] at hb1
          nlinarith [sq_nonneg s]
      _ ≤ 1 + s ^ 2 * ((1024 / Real.sqrt 2) * Real.sqrt 2) := by
          have : (1024 / Real.sqrt 2) * bExp (fun x => Real.exp ((1 / 4 : ℝ) * u x ^ 2)) ≤
              (1024 / Real.sqrt 2) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left h14 (by positivity)
          nlinarith [sq_nonneg s]
      _ = 1 + 1024 * s ^ 2 := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  exact hstep1.trans (by linarith [Real.add_one_le_exp (1024 * s ^ 2)])

/-- Existence of an internal `1/4`-cover of the closed unit ball in `ℝ^d` with `card ≤ 9^d`,
reusing `M54.covering_packing_dudley_and_gumbel_max`. -/
theorem exists_ball_quarter_net (d : ℕ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      TheoryLab.NNSubRiemannian.M54.IsInternalEpsCover
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N (1 / 4) ∧
      N.card ≤ 9 ^ d := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hcov_le :=
    (TheoryLab.NNSubRiemannian.M54.covering_packing_dudley_and_gumbel_max.{0, 0, 0, 0, 0}.2.1 d (1 / 4)
      (by norm_num)).2
  have hnorm : (1 + 2 / (1 / 4 : ℝ)) ^ d = ((9 ^ d : ℕ) : ℝ) := by norm_num
  rw [hnorm] at hcov_le
  have hne : {k : ℕ | ∃ T : Finset (EuclideanSpace ℝ (Fin d)),
      TheoryLab.NNSubRiemannian.M54.IsInternalEpsCover B T (1 / 4) ∧ T.card = k}.Nonempty := by
    classical
    have htb : TotallyBounded B := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded
    rcases Metric.totallyBounded_iff.mp htb (1 / 8) (by norm_num) with ⟨T, hTfin, hTcov⟩
    let pick : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun t =>
      if h : (B ∩ Metric.ball t (1 / 8)).Nonempty then h.choose else 0
    let Tint : Finset (EuclideanSpace ℝ (Fin d)) := hTfin.toFinset.image pick
    refine ⟨Tint.card, Tint, ⟨?_, ?_⟩, rfl⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
      dsimp only [pick]
      split_ifs with h
      · exact h.choose_spec.1
      · exact Metric.mem_closedBall_self (by norm_num)
    · intro x hx
      rcases Set.mem_iUnion₂.mp (hTcov hx) with ⟨t, ht, hxt⟩
      have hne : (B ∩ Metric.ball t (1 / 8)).Nonempty := ⟨x, hx, hxt⟩
      refine ⟨pick t, Finset.mem_image_of_mem pick (hTfin.mem_toFinset.mpr ht), ?_⟩
      have hp : pick t ∈ B ∩ Metric.ball t (1 / 8) := by simp only [pick, dif_pos hne]; exact hne.choose_spec
      have d1 : dist x t < 1 / 8 := Metric.mem_ball.mp hxt
      have d2 : dist (pick t) t < 1 / 8 := Metric.mem_ball.mp hp.2
      calc dist x (pick t) ≤ dist x t + dist t (pick t) := dist_triangle _ _ _
        _ = dist x t + dist (pick t) t := by rw [dist_comm t (pick t)]
        _ ≤ 1 / 4 := by linarith
  obtain ⟨T, hTcov, hTcard⟩ := Nat.sInf_mem hne
  refine ⟨T, hTcov, ?_⟩
  have hnat : TheoryLab.NNSubRiemannian.M54.intCovNum B (1 / 4) ≤ 9 ^ d := by
    exact_mod_cast hcov_le
  rw [hTcard]; exact hnat

/-- For any real symmetric matrix `A` and any internal `1/4`-cover `N` of the closed unit ball,
`|vᵀ A v| ≤ ε` on `N` implies `|uᵀ A u| ≤ 2 ε ‖u‖₂²` and `‖A u‖₂² ≤ (2 ε)² ‖u‖₂²` for all `u`. -/
theorem symm_mat_opNorm_le_two_net {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsHermitian)
    {N : Finset (EuclideanSpace ℝ (Fin d))}
    (hN : TheoryLab.NNSubRiemannian.M54.IsInternalEpsCover
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) N (1 / 4))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbd : ∀ v ∈ N, |dotProduct v.ofLp (A.mulVec v.ofLp)| ≤ ε) :
    (∀ u : Fin d → ℝ, |dotProduct u (A.mulVec u)| ≤ 2 * ε * ∑ j : Fin d, u j ^ 2) ∧
    (∀ u : Fin d → ℝ, ∑ j : Fin d, (A.mulVec u) j ^ 2 ≤ (2 * ε) ^ 2 * ∑ j : Fin d, u j ^ 2) := by
  let S : Set ℝ := (fun u : EuclideanSpace ℝ (Fin d) =>
    |dotProduct u.ofLp (A.mulVec u.ofLp)|) '' Metric.closedBall 0 1
  have hS_ne : S.Nonempty := ⟨0, 0, Metric.mem_closedBall_self (by norm_num), by simp⟩
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) =>
      |dotProduct u.ofLp (A.mulVec u.ofLp)|) := by
    refine continuous_abs.comp ?_
    unfold dotProduct Matrix.mulVec
    refine continuous_finset_sum _ fun i _ => ?_
    refine ((EuclideanSpace.proj i).continuous).mul ?_
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (EuclideanSpace.proj j).continuous
  have hS_bdd : BddAbove S := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image hcont |>.bddAbove
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
  set M : ℝ := |dotProduct u₀.ofLp (A.mulVec u₀.ofLp)|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hM_ge : ∀ w : EuclideanSpace ℝ (Fin d),
      |dotProduct w.ofLp (A.mulVec w.ofLp)| ≤ M * ‖w‖ ^ 2 := by
    intro w
    by_cases hw : ‖w‖ = 0
    · have : w = 0 := norm_eq_zero.mp hw
      subst this; simp
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    let w' : EuclideanSpace ℝ (Fin d) := (‖w‖)⁻¹ • w
    have hw'_mem : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    have hle : |dotProduct w'.ofLp (A.mulVec w'.ofLp)| ≤ M := hu₀_max hw'_mem
    have hscale : dotProduct w'.ofLp (A.mulVec w'.ofLp) =
        (‖w‖ ^ 2)⁻¹ * dotProduct w.ofLp (A.mulVec w.ofLp) := by
      have : w'.ofLp = (‖w‖)⁻¹ • w.ofLp := rfl
      rw [this, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (by positivity)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
    rw [mul_comm _ (‖w‖ ^ 2), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hw_pos.ne'), one_mul] at hmul
    exact hmul
  -- Polarization bound for symmetric A: `|xᵀ A y| ≤ M ‖x‖ ‖y‖`
  have hpol : ∀ x y : EuclideanSpace ℝ (Fin d),
      |dotProduct x.ofLp (A.mulVec y.ofLp)| ≤ M * ‖x‖ * ‖y‖ := by
    intro x y
    have hsym_xy : dotProduct y.ofLp (A.mulVec x.ofLp) = dotProduct x.ofLp (A.mulVec y.ofLp) := by
      have hAT : A.transpose = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hSymm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
    have hunit : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ‖b‖ = 1 →
        |dotProduct a.ofLp (A.mulVec b.ofLp)| ≤ M := by
      intro a b ha hb
      have hid : 4 * dotProduct a.ofLp (A.mulVec b.ofLp) =
          dotProduct (a + b).ofLp (A.mulVec (a + b).ofLp) -
          dotProduct (a - b).ofLp (A.mulVec (a - b).ofLp) := by
        have hba : dotProduct b.ofLp (A.mulVec a.ofLp) = dotProduct a.ofLp (A.mulVec b.ofLp) := by
          have hAT : A.transpose = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hSymm
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
        change 4 * _ = dotProduct (a.ofLp + b.ofLp) (A.mulVec (a.ofLp + b.ofLp)) -
          dotProduct (a.ofLp - b.ofLp) (A.mulVec (a.ofLp - b.ofLp))
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
          dotProduct_sub, sub_dotProduct, hba]
        ring
      have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
        have h := parallelogram_law_with_norm ℝ a b
        rw [ha, hb] at h; linarith
      have h4 : 4 * |dotProduct a.ofLp (A.mulVec b.ofLp)| ≤ 4 * M := by
        calc 4 * |dotProduct a.ofLp (A.mulVec b.ofLp)|
            = |4 * dotProduct a.ofLp (A.mulVec b.ofLp)| := by
              rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
          _ = |dotProduct (a + b).ofLp (A.mulVec (a + b).ofLp) -
                dotProduct (a - b).ofLp (A.mulVec (a - b).ofLp)| := by rw [hid]
          _ ≤ |dotProduct (a + b).ofLp (A.mulVec (a + b).ofLp)| +
                |dotProduct (a - b).ofLp (A.mulVec (a - b).ofLp)| := abs_sub _ _
          _ ≤ M * ‖a + b‖ ^ 2 + M * ‖a - b‖ ^ 2 := add_le_add (hM_ge (a + b)) (hM_ge (a - b))
          _ = M * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by ring
          _ = 4 * M := by rw [hpar]; ring
      linarith
    by_cases hx : ‖x‖ = 0
    · have : x = 0 := norm_eq_zero.mp hx; subst this; simp
    by_cases hy : ‖y‖ = 0
    · have : y = 0 := norm_eq_zero.mp hy; subst this; simp
    have hxp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hyp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
    have hu := hunit ((‖x‖)⁻¹ • x) ((‖y‖)⁻¹ • y)
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le), inv_mul_cancel₀ hxp.ne'])
      (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyp.le), inv_mul_cancel₀ hyp.ne'])
    have hsc : dotProduct ((‖x‖)⁻¹ • x).ofLp (A.mulVec ((‖y‖)⁻¹ • y).ofLp) =
        ((‖x‖ * ‖y‖)⁻¹) * dotProduct x.ofLp (A.mulVec y.ofLp) := by
      change dotProduct ((‖x‖)⁻¹ • x.ofLp) (A.mulVec ((‖y‖)⁻¹ • y.ofLp)) = _
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [hsc, abs_mul, abs_of_nonneg (by positivity)] at hu
    have hmul := mul_le_mul_of_nonneg_right hu (mul_nonneg hxp.le hyp.le)
    rw [mul_comm _ (‖x‖ * ‖y‖), ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hxp.ne' hyp.ne'),
      one_mul] at hmul
    linarith
  -- Bound M ≤ 2 ε via the 1/4-net
  have hM_le : M ≤ 2 * ε := by
    obtain ⟨v, hvN, hdist⟩ := hN.2 u₀ hu₀_mem
    have hv_norm : ‖v‖ ≤ 1 := by
      have := hN.1 v hvN; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hu_norm : ‖u₀‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hu₀_mem
    have hdu : ‖u₀ - v‖ ≤ 1 / 4 := by rwa [dist_eq_norm] at hdist
    have hsym_uv : dotProduct v.ofLp (A.mulVec (u₀ - v).ofLp) =
        dotProduct (u₀ - v).ofLp (A.mulVec v.ofLp) := by
      have hAT : A.transpose = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hSymm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT, dotProduct_comm]
    have hdiff : dotProduct u₀.ofLp (A.mulVec u₀.ofLp) - dotProduct v.ofLp (A.mulVec v.ofLp) =
        dotProduct (u₀ - v).ofLp (A.mulVec u₀.ofLp) + dotProduct v.ofLp (A.mulVec (u₀ - v).ofLp) := by
      change dotProduct u₀.ofLp (A.mulVec u₀.ofLp) - dotProduct v.ofLp (A.mulVec v.ofLp) =
        dotProduct (u₀.ofLp - v.ofLp) (A.mulVec u₀.ofLp) + dotProduct v.ofLp (A.mulVec (u₀.ofLp - v.ofLp))
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; ring
    have h1 := hpol (u₀ - v) u₀
    have h2 := hpol v (u₀ - v)
    have hM_bound : M ≤ ε + (1 / 2 : ℝ) * M := by
      calc M = |dotProduct u₀.ofLp (A.mulVec u₀.ofLp)| := rfl
        _ = |(dotProduct u₀.ofLp (A.mulVec u₀.ofLp) - dotProduct v.ofLp (A.mulVec v.ofLp)) +
                dotProduct v.ofLp (A.mulVec v.ofLp)| := by congr 1; ring
        _ ≤ |dotProduct u₀.ofLp (A.mulVec u₀.ofLp) - dotProduct v.ofLp (A.mulVec v.ofLp)| +
              |dotProduct v.ofLp (A.mulVec v.ofLp)| := abs_add_le _ _
        _ ≤ |dotProduct (u₀ - v).ofLp (A.mulVec u₀.ofLp)| +
              |dotProduct v.ofLp (A.mulVec (u₀ - v).ofLp)| + ε := by
            rw [hdiff]; linarith [abs_add_le (dotProduct (u₀ - v).ofLp (A.mulVec u₀.ofLp))
              (dotProduct v.ofLp (A.mulVec (u₀ - v).ofLp)), hbd v hvN]
        _ ≤ M * ‖u₀ - v‖ * ‖u₀‖ + M * ‖v‖ * ‖u₀ - v‖ + ε := by linarith
        _ ≤ M * (1 / 4) * 1 + M * 1 * (1 / 4) + ε := by
            have ha : M * ‖u₀ - v‖ * ‖u₀‖ ≤ M * (1 / 4) * 1 := by
              have h := mul_le_mul_of_nonneg_left hdu hM_nn
              exact mul_le_mul h hu_norm (norm_nonneg _) (by positivity)
            have hb : M * ‖v‖ * ‖u₀ - v‖ ≤ M * 1 * (1 / 4) := by
              have h := mul_le_mul_of_nonneg_left hv_norm hM_nn
              exact mul_le_mul h hdu (norm_nonneg _) (by positivity)
            linarith
        _ = ε + (1 / 2 : ℝ) * M := by ring
    linarith
  have hnorm_sq : ∀ u : Fin d → ℝ, ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j, u j ^ 2 := by
    intro u; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro u
    have h := hM_ge (WithLp.toLp 2 u)
    rw [hnorm_sq] at h
    exact h.trans (mul_le_mul_of_nonneg_right hM_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · intro u
    let Au : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (A.mulVec u)
    have hsq := hpol (WithLp.toLp 2 u) Au
    have hlhs : dotProduct u (A.mulVec (A.mulVec u)) = ∑ j : Fin d, (A.mulVec u) j ^ 2 := by
      have hAT : A.transpose = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hSymm
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT]
      simp [dotProduct, sq]
    change |dotProduct u (A.mulVec (A.mulVec u))| ≤ _ at hsq
    rw [hlhs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    have hAu_sq : ‖Au‖ ^ 2 = ∑ j : Fin d, (A.mulVec u) j ^ 2 := hnorm_sq (A.mulVec u)
    have hu_sq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j : Fin d, u j ^ 2 := hnorm_sq u
    by_cases hAu0 : ‖Au‖ = 0
    · rw [← hAu_sq, hAu0, zero_pow (by norm_num : 2 ≠ 0)]; positivity
    have hAu_pos : 0 < ‖Au‖ := lt_of_le_of_ne (norm_nonneg Au) (Ne.symm hAu0)
    rw [← hAu_sq] at hsq
    have hlin : ‖Au‖ ≤ M * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ := by
      nlinarith
    have hlin2 : ‖Au‖ ≤ (2 * ε) * ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ :=
      hlin.trans (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))
    have hsq2 := pow_le_pow_left₀ (norm_nonneg Au) hlin2 2
    rw [mul_pow, hAu_sq, hu_sq] at hsq2
    exact hsq2

/-- Empirical sign-weighted outer-product matrix `(1/n) ∑_l χ(x_l) x_l x_lᵀ`. -/
noncomputable def empQuadMat {d n : ℕ} (χ : (Fin d → Bool) → ℝ)
    (S : Fin n → Fin d → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => ((n : ℝ)⁻¹) * ∑ l : Fin n, χ (S l) * sgnB (S l i) * sgnB (S l j)

/-- Expected sign-weighted outer-product matrix `𝔼_x[χ(x) x xᵀ]`. -/
noncomputable def expQuadMat {d : ℕ} (χ : (Fin d → Bool) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => bExp (fun x => χ x * sgnB (x i) * sgnB (x j))

/-- Factorization of a product-space expectation over `Fin n → Fin d → Bool`. -/
private lemma prod_bool_sum_pow {d n : ℕ} (f : (Fin d → Bool) → ℝ) :
    ∑ S : Fin n → Fin d → Bool, ∏ l : Fin n, f (S l) = (∑ x : Fin d → Bool, f x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : ((Fin d → Bool) × (Fin n → Fin d → Bool)) ≃ (Fin (n + 1) → Fin d → Bool) :=
      { toFun := fun ⟨x, S⟩ => Fin.cons x S
        invFun := fun S => (S 0, Fin.tail S)
        left_inv := fun ⟨x, S⟩ => by ext <;> simp [Fin.tail]
        right_inv := fun S => Fin.cons_self_tail S }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum,
      ih, ← Finset.sum_mul]
    ring

open Classical in
/-- **Main Concentration Theorem (`sample_quad_matrix_opNorm_tail`)**:
For any `d`, any `n ≥ 1`, any `χ : (Fin d → Bool) → ℝ` with `∀ x, |χ x| = 1`, and any
`0 < ε ≤ 256`, the fraction of samples `S ∈ ({±1}^d)^n` where `‖empQuadMat χ S - expQuadMat χ‖_op > ε`
is at most `2 * 9^d * exp(-n ε² / 16384)`. -/
theorem sample_quad_matrix_opNorm_tail {d n : ℕ} (hn : 1 ≤ n)
    (χ : (Fin d → Bool) → ℝ) (hχ : ∀ x, |χ x| = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 256) :
    ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
      ∃ u : Fin d → ℝ,
        ε ^ 2 * ∑ j : Fin d, u j ^ 2 <
          ∑ j : Fin d, ((empQuadMat χ S - expQuadMat χ).mulVec u) j ^ 2)).card : ℝ) /
      ((2 : ℝ) ^ d) ^ n ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) := by
  obtain ⟨N, hNcov, hNcard⟩ := exists_ball_quarter_net d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Single-vector two-sided tail via sub-exponential MGF
  have hv_tail : ∀ v : EuclideanSpace ℝ (Fin d),
      v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
      ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)).card : ℝ) /
        ((2 : ℝ) ^ d) ^ n ≤
        2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) := by
    intro v hv
    have hvn : ∑ j : Fin d, v.ofLp j ^ 2 ≤ 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs])) hsq
    set μ := bExp (fun x => χ x * (∑ j : Fin d, v.ofLp j * sgnB (x j)) ^ 2)
    have hquad_eq : ∀ S : Fin n → Fin d → Bool,
        dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp) =
          (n : ℝ)⁻¹ * ∑ l : Fin n, (χ (S l) * (∑ j : Fin d, v.ofLp j * sgnB (S l j)) ^ 2 - μ) := by
      intro S
      have h1 : dotProduct v.ofLp ((empQuadMat χ S).mulVec v.ofLp) =
          (n : ℝ)⁻¹ * ∑ l : Fin n, χ (S l) * (∑ j : Fin d, v.ofLp j * sgnB (S l j)) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, empQuadMat, Finset.mul_sum, Finset.sum_mul]
        calc ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin n,
              v.ofLp i * ((n : ℝ)⁻¹ * (χ (S l) * sgnB (S l i) * sgnB (S l j)) * v.ofLp j)
            = ∑ l : Fin n, (n : ℝ)⁻¹ * (χ (S l) *
                ∑ i : Fin d, ∑ j : Fin d, (v.ofLp i * sgnB (S l i)) * (v.ofLp j * sgnB (S l j))) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun l _ => ?_
              congr 2; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have h2 : dotProduct v.ofLp ((expQuadMat χ).mulVec v.ofLp) = μ := by
        simp only [μ, dotProduct, Matrix.mulVec, expQuadMat, bExp, Finset.mul_sum, Finset.sum_mul]
        calc ∑ i : Fin d, ∑ j : Fin d, ∑ x : Fin d → Bool,
              v.ofLp i * (((2 : ℝ) ^ d)⁻¹ * (χ x * sgnB (x i) * sgnB (x j)) * v.ofLp j)
            = ∑ x : Fin d → Bool, ((2 : ℝ) ^ d)⁻¹ * (χ x *
                ∑ i : Fin d, ∑ j : Fin d, (v.ofLp i * sgnB (x i)) * (v.ofLp j * sgnB (x j))) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              congr 2; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub]
      field_simp [hn_pos.ne']
    have hone : ∀ s : ℝ, |s| ≤ 1 / 8 → 0 ≤ s →
        ∀ sign : ℝ, sign = 1 ∨ sign = -1 →
        ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < sign * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))).card : ℝ) /
          ((2 : ℝ) ^ d) ^ n ≤
          Real.exp ((n : ℝ) * (1024 * s ^ 2 - s * (ε / 2))) := by
      intro s hs hs_nn sign hsign
      let B := Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < sign * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))
      let Z : (Fin d → Bool) → ℝ := fun x =>
        χ x * (∑ j : Fin d, v.ofLp j * sgnB (x j)) ^ 2 - μ
      have hss : |s * sign| ≤ 1 / 8 := by
        rw [abs_mul]; rcases hsign with rfl | rfl <;> simpa using hs
      have hmgf1 : bExp (fun x => Real.exp ((s * sign) * Z x)) ≤ Real.exp (1024 * s ^ 2) := by
        have hm := rademacher_quad_subexp_mgf v.ofLp hvn χ hχ hss
        have : (s * sign) ^ 2 = s ^ 2 := by rcases hsign with rfl | rfl <;> simp
        rwa [this] at hm
      have hprod : (((2 : ℝ) ^ d) ^ n)⁻¹ *
            ∑ S : Fin n → Fin d → Bool, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) ≤
          Real.exp ((n : ℝ) * (1024 * s ^ 2)) := by
        have hfac : ∑ S : Fin n → Fin d → Bool, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) =
            (∑ x : Fin d → Bool, Real.exp ((s * sign) * Z x)) ^ n := by
          rw [← prod_bool_sum_pow]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, Real.exp_sum]
        rw [hfac, ← inv_pow, ← mul_pow]
        calc (bExp (fun x => Real.exp ((s * sign) * Z x))) ^ n
            ≤ (Real.exp (1024 * s ^ 2)) ^ n :=
              pow_le_pow_left₀ (bExp_nonneg fun _ => (Real.exp_pos _).le) hmgf1 n
          _ = Real.exp ((n : ℝ) * (1024 * s ^ 2)) := (Real.exp_nat_mul _ n).symm
      have hmark : ((B.card : ℝ) / ((2 : ℝ) ^ d) ^ n) * Real.exp ((n : ℝ) * (s * (ε / 2))) ≤
          (((2 : ℝ) ^ d) ^ n)⁻¹ *
            ∑ S : Fin n → Fin d → Bool, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) := by
        have hsum_le : ∑ _S ∈ B, Real.exp ((n : ℝ) * (s * (ε / 2))) ≤
            ∑ S : Fin n → Fin d → Bool, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) := by
          calc ∑ _S ∈ B, Real.exp ((n : ℝ) * (s * (ε / 2)))
              ≤ ∑ S ∈ B, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) := by
                refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
                have hlt : ε / 2 < sign * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp) :=
                  (Finset.mem_filter.mp hS).2
                rw [hquad_eq S] at hlt
                have hmul_n := mul_le_mul_of_nonneg_left hlt.le hn_pos.le
                have hsimp : (n : ℝ) * (sign * ((n : ℝ)⁻¹ * ∑ l : Fin n, Z (S l))) =
                    sign * ∑ l : Fin n, Z (S l) := by field_simp [hn_pos.ne']
                rw [hsimp] at hmul_n
                have hmul_s := mul_le_mul_of_nonneg_left hmul_n hs_nn
                linarith
            _ ≤ ∑ S : Fin n → Fin d → Bool, Real.exp ((s * sign) * ∑ l : Fin n, Z (S l)) :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
        have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (((2 : ℝ) ^ d) ^ n)⁻¹)
        calc ((B.card : ℝ) / ((2 : ℝ) ^ d) ^ n) * Real.exp ((n : ℝ) * (s * (ε / 2)))
            = (((2 : ℝ) ^ d) ^ n)⁻¹ * ((B.card : ℝ) * Real.exp ((n : ℝ) * (s * (ε / 2)))) := by ring
          _ ≤ _ := hm
      have hcomb := hmark.trans hprod
      have hm := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-((n : ℝ) * (s * (ε / 2))))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hm
      exact hm.trans_eq (by congr 1; ring)
    set s : ℝ := ε / 4096
    have hs_nn : 0 ≤ s := by positivity
    have hs_abs : |s| ≤ 1 / 8 := by rw [abs_of_nonneg hs_nn]; simp only [s]; linarith
    have hp := hone s hs_abs hs_nn 1 (Or.inl rfl)
    have hn1 := hone s hs_abs hs_nn (-1) (Or.inr rfl)
    have hexp_eq : (n : ℝ) * (1024 * s ^ 2 - s * (ε / 2)) = -(n : ℝ) * ε ^ 2 / 16384 := by
      simp only [s]; ring
    rw [hexp_eq] at hp hn1
    have hsub : (Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)) ⊆
        (Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < 1 * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))) ∪
        (Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < (-1) * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))) := by
      intro S hS
      have hlt := (Finset.mem_filter.mp hS).2
      rw [lt_abs] at hlt
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, one_mul, neg_one_mul]
      exact hlt
    have hcard : ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)).card : ℝ) ≤
        ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < 1 * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))).card : ℝ) +
        ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < (-1) * dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hdiv := div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d) ^ n)
    rw [add_div] at hdiv
    linarith
  -- Union bound over the 1/4-net N
  have hsymm : ∀ S : Fin n → Fin d → Bool, (empQuadMat χ S - expQuadMat χ).IsHermitian := by
    intro S; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial, empQuadMat, expQuadMat]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    · congr 1; funext x; ring
  have hsubN : (Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
      ∃ u : Fin d → ℝ, ε ^ 2 * ∑ j, u j ^ 2 <
        ∑ j, ((empQuadMat χ S - expQuadMat χ).mulVec u) j ^ 2)) ⊆
      N.biUnion (fun v => Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)) := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨u, hu⟩
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_lt] at hnot
    have hbd := (symm_mat_opNorm_le_two_net (hsymm S) hNcov (ε := ε / 2) (by linarith) hnot).2 u
    rw [show 2 * (ε / 2) = ε by ring] at hbd
    linarith
  have hcard_le : ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
      ∃ u : Fin d → ℝ, ε ^ 2 * ∑ j, u j ^ 2 <
        ∑ j, ((empQuadMat χ S - expQuadMat χ).mulVec u) j ^ 2)).card : ℝ) ≤
      ∑ v ∈ N, ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
        ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsubN).trans Finset.card_biUnion_le
  have hdiv := div_le_div_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d) ^ n)
  rw [Finset.sum_div] at hdiv
  calc _ ≤ ∑ v ∈ N, ((Finset.univ.filter (fun S : Fin n → Fin d → Bool =>
          ε / 2 < |dotProduct v.ofLp ((empQuadMat χ S - expQuadMat χ).mulVec v.ofLp)|)).card : ℝ) /
          ((2 : ℝ) ^ d) ^ n := hdiv
    _ ≤ ∑ _v ∈ N, 2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) :=
        Finset.sum_le_sum fun v hv => hv_tail v (hNcov.1 v hv)
    _ = (N.card : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16384)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((9 ^ d : ℕ) : ℝ) * (2 * Real.exp (-(n : ℝ) * ε ^ 2 / 16384)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hNcard) (by positivity)
    _ = 2 * (9 : ℝ) ^ d * Real.exp (-(n : ℝ) * ε ^ 2 / 16384) := by push_cast; ring

end TheoryLab.Support
