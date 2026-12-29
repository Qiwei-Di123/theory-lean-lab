import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Support: Product-Measure Self-Normalized Azuma–Hoeffding & Discrete Grönwall

Reusable pure-mathematics probability & ODE helper supporting Flagship **O37 Stage 2**
(`O37AnisotropicFiberDrift.lean`) and **D35 Stage 2** (`D35NonlinearXORSeparation.lean`):

1. `cosh_le_exp_half_sq`: `∀ t : ℝ, (exp t + exp (-t)) / 2 ≤ exp (t² / 2)` (elementary calculus).
2. `hoeffding_cgf_symmetric`: On ANY probability space `(Ω₀, ν)` (discrete or continuous!),
   if `f : Ω₀ → ℝ` is measurable, `∀ y, |f y| ≤ c`, and `∫ y, f y ∂ν = 0`, then
   `∫ y, exp (λ * f y) ∂ν ≤ exp (λ² * c² / 2)` for all `λ : ℝ`.
3. `martingaleSum` & `predictVarSum`: recursion-defined `Fin n → Ω₀` adapted sums avoiding
   all `Fin.cast` boilerplate via `Fin.init` / `Fin.snoc`.
4. `product_self_norm_supermartingale_le`:
   `∫⁻ ω, ofReal (exp (λ * M K ω - (λ² / 2) * V K ω)) ∂(Measure.pi fun _ : Fin K => ν) ≤ 1`
   for any bounded adapted predictable step bounds `|d k p y| ≤ α k p` and zero conditional mean.
5. `product_self_norm_tail_bound`:
   `μ {ω | M K ω > t ∧ V K ω ≤ v} ≤ ofReal (exp (-t² / (2 * v)))` (and `product_self_norm_abs_tail_bound`,
   `product_self_norm_energy_bound`, `product_azuma_hoeffding_bound`).
6. `discrete_gronwall_exp`:
   `e m ≤ ε + ∑_{j<m} a j * e j → e m ≤ ε * exp (∑_{j<m} a j)` (6-line proof via `1 + x ≤ exp x`).
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace TheoryLab.Support

/-- Elementary inequality `cosh t ≤ exp (t² / 2)` for all `t : ℝ`. -/
lemma cosh_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  suffices hpos : ∀ s : ℝ, 0 ≤ s → (Real.exp s + Real.exp (-s)) / 2 ≤ Real.exp (s ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hpos t ht
    · have := hpos (-t) (by linarith)
      simpa [neg_sq, add_comm] using this
  intro s hs
  -- Step 1: h(x) = (exp x - exp(-x))/2 - x * (exp x + exp(-x))/2 ≤ 0 for x ≥ 0
  let h : ℝ → ℝ := fun x =>
    (Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-x * ((Real.exp x - Real.exp (-x)) / 2)) x := by
    intro x
    have he1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have hsub : HasDerivAt (fun u => (Real.exp u - Real.exp (-u)) / 2)
        ((Real.exp x - Real.exp (-x) * (-1)) / 2) x := (he1.sub he2).div_const 2
    have hadd : HasDerivAt (fun u => (Real.exp u + Real.exp (-u)) / 2)
        ((Real.exp x + Real.exp (-x) * (-1)) / 2) x := (he1.add he2).div_const 2
    have hmul : HasDerivAt (fun u => u * ((Real.exp u + Real.exp (-u)) / 2))
        (1 * ((Real.exp x + Real.exp (-x)) / 2) + x * ((Real.exp x + Real.exp (-x) * (-1)) / 2)) x :=
      (hasDerivAt_id x).mul hadd
    convert hsub.sub hmul using 1
    ring
  have hh_le : ∀ x : ℝ, 0 ≤ x → h x ≤ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [h]
    · have hcont : ContinuousOn h (Set.Icc 0 x) :=
        fun u _ => (hh_deriv u).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope h _ hx_pos hcont (fun u _ => hh_deriv u) with
        ⟨c, hc, hslope⟩
      have hsinh_nn : 0 ≤ Real.exp c - Real.exp (-c) := by
        have := Real.exp_le_exp.mpr (show -c ≤ c by linarith [hc.1])
        linarith
      have hd_np : -c * ((Real.exp c - Real.exp (-c)) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.1]) (by linarith)
      have hh0 : h 0 = 0 := by simp [h]
      rw [hh0, sub_zero, sub_zero] at hslope
      have hdiv : h x / x ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg hdiv hx_pos.le
      rwa [div_mul_cancel₀ _ hx_pos.ne'] at this
  -- Step 2: g(x) = exp(-x²/2) * (exp x + exp(-x))/2 ≤ g(0) = 1 for x ≥ 0
  let g : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp (-(x ^ 2 / 2)) * h x) x := by
    intro x
    have hsq : HasDerivAt (fun u => -(u ^ 2 / 2)) (-x) x := by
      have := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert this using 1; ring
    have hexp := hsq.exp
    have he1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have he2 : HasDerivAt (fun u => Real.exp (-u)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have hcosh : HasDerivAt (fun u => (Real.exp u + Real.exp (-u)) / 2)
        ((Real.exp x + Real.exp (-x) * (-1)) / 2) x := (he1.add he2).div_const 2
    convert hexp.mul hcosh using 1
    simp only [h]; ring
  have hg_le : g s ≤ 1 := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [g]
    · have hcont : ContinuousOn g (Set.Icc 0 s) :=
        fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope g _ hs_pos hcont (fun u _ => hg_deriv u) with
        ⟨c, hc, hslope⟩
      have hd_np : Real.exp (-(c ^ 2 / 2)) * h c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hh_le c hc.1.le)
      have hg0 : g 0 = 1 := by simp [g]
      rw [hg0, sub_zero] at hslope
      have hdiv : (g s - 1) / s ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg hdiv hs_pos.le
      rw [div_mul_cancel₀ _ hs_pos.ne'] at this
      linarith
  have hmul := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (s ^ 2 / 2)).le
  simp only [g, mul_one] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Symmetric Hoeffding MGF lemma on ANY probability space `(Ω₀, ν)` (discrete or continuous). -/
theorem hoeffding_cgf_symmetric
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    {f : Ω₀ → ℝ} (hf_meas : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ y, |f y| ≤ c) (hmean : ∫ y, f y ∂ν = 0) (lam : ℝ) :
    ∫ y, Real.exp (lam * f y) ∂ν ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hf0 : ∀ y, f y = 0 := fun y => abs_nonpos_iff.mp (hbound y)
    simp [hf0]
  · have hpt : ∀ y, Real.exp (lam * f y) ≤
        (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 +
        (Real.exp (lam * c) - Real.exp (-(lam * c))) / (2 * c) * f y := by
      intro y
      have hfy := abs_le.mp (hbound y)
      let a : ℝ := (c + f y) / (2 * c)
      let b : ℝ := (c - f y) / (2 * c)
      have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
      have hab : a + b = 1 := by
        simp only [a, b]; field_simp; ring
      have hx : a * (lam * c) + b * (-(lam * c)) = lam * f y := by
        simp only [a, b]; field_simp; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (lam * c)) (Set.mem_univ (-(lam * c))) ha hb hab
      simp only [smul_eq_mul] at hconv
      rw [hx] at hconv
      have hlin : a * Real.exp (lam * c) + b * Real.exp (-(lam * c)) =
          (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 +
          (Real.exp (lam * c) - Real.exp (-(lam * c))) / (2 * c) * f y := by
        simp only [a, b]; field_simp; ring
      linarith
    have hint_lhs : Integrable (fun y => Real.exp (lam * f y)) ν := by
      refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp hf_meas).aestronglyMeasurable
        (Real.exp (|lam| * c)) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc lam * f y ≤ |lam * f y| := le_abs_self _
        _ = |lam| * |f y| := abs_mul _ _
        _ ≤ |lam| * c := mul_le_mul_of_nonneg_left (hbound y) (abs_nonneg _)
    have hint_f : Integrable f ν :=
      Integrable.of_bound hf_meas.aestronglyMeasurable c
        (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hbound y)
    have hint_rhs : Integrable (fun y =>
        (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 +
        (Real.exp (lam * c) - Real.exp (-(lam * c))) / (2 * c) * f y) ν :=
      (integrable_const _).add (hint_f.const_mul _)
    calc ∫ y, Real.exp (lam * f y) ∂ν
        ≤ ∫ y, ((Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 +
            (Real.exp (lam * c) - Real.exp (-(lam * c))) / (2 * c) * f y) ∂ν :=
          integral_mono hint_lhs hint_rhs hpt
      _ = (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 +
          (Real.exp (lam * c) - Real.exp (-(lam * c))) / (2 * c) * ∫ y, f y ∂ν := by
          rw [integral_add (integrable_const _) (hint_f.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ = (Real.exp (lam * c) + Real.exp (-(lam * c))) / 2 := by rw [hmean, mul_zero, add_zero]
      _ ≤ Real.exp ((lam * c) ^ 2 / 2) := cosh_le_exp_half_sq (lam * c)
      _ = Real.exp (lam ^ 2 * c ^ 2 / 2) := by congr 1; ring

/-- `lintegral` form of symmetric Hoeffding MGF lemma. -/
lemma lintegral_hoeffding_cgf_symmetric
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    {f : Ω₀ → ℝ} (hf_meas : Measurable f) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ y, |f y| ≤ c) (hmean : ∫ y, f y ∂ν = 0) (lam : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (lam * f y)) ∂ν ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * c ^ 2 / 2)) := by
  have hint_lhs : Integrable (fun y => Real.exp (lam * f y)) ν := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp hf_meas).aestronglyMeasurable
      (Real.exp (|lam| * c)) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc lam * f y ≤ |lam * f y| := le_abs_self _
      _ = |lam| * |f y| := abs_mul _ _
      _ ≤ |lam| * c := mul_le_mul_of_nonneg_left (hbound y) (abs_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
    (Filter.Eventually.of_forall fun y => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (hoeffding_cgf_symmetric ν hf_meas hc hbound hmean lam)

/-- Adapted partial sum `M_n = ∑_{j < n} d_j(ω_0..ω_{j-1}, ω_j)` defined recursively via `Fin.init`. -/
def martingaleSum {Ω₀ : Type*} (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ) :
    ∀ n : ℕ, (Fin n → Ω₀) → ℝ
  | 0, _ => 0
  | n + 1, ω => martingaleSum d n (Fin.init ω) + d n (Fin.init ω) (ω (Fin.last n))

/-- Predictable squared-bound sum `V_n = ∑_{j < n} (α_j(ω_0..ω_{j-1}))²` defined recursively. -/
def predictVarSum {Ω₀ : Type*} (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ) :
    ∀ n : ℕ, (Fin n → Ω₀) → ℝ
  | 0, _ => 0
  | n + 1, ω => predictVarSum α n (Fin.init ω) + (α n (Fin.init ω)) ^ 2

lemma martingaleSum_snoc {Ω₀ : Type*} (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (n : ℕ) (p : Fin n → Ω₀) (y : Ω₀) :
    martingaleSum d (n + 1) (Fin.snoc p y) = martingaleSum d n p + d n p y := by
  simp [martingaleSum, Fin.init_snoc, Fin.snoc_last]

lemma predictVarSum_snoc {Ω₀ : Type*} (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (n : ℕ) (p : Fin n → Ω₀) (y : Ω₀) :
    predictVarSum α (n + 1) (Fin.snoc p y) = predictVarSum α n p + (α n p) ^ 2 := by
  simp [predictVarSum, Fin.init_snoc]

lemma predictVarSum_nonneg {Ω₀ : Type*} (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ) :
    ∀ n (ω : Fin n → Ω₀), 0 ≤ predictVarSum α n ω
  | 0, _ => le_rfl
  | n + 1, ω => add_nonneg (predictVarSum_nonneg α n (Fin.init ω)) (sq_nonneg _)

lemma measurable_finInit {Ω₀ : Type*} [MeasurableSpace Ω₀] (n : ℕ) :
    Measurable (Fin.init : (Fin (n + 1) → Ω₀) → (Fin n → Ω₀)) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc

lemma measurable_martingaleSum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2)) :
    ∀ n, Measurable (martingaleSum d n)
  | 0 => measurable_const
  | n + 1 =>
    ((measurable_martingaleSum d hd_meas n).comp (measurable_finInit n)).add
      ((hd_meas n).comp ((measurable_finInit n).prodMk (measurable_pi_apply (Fin.last n))))

lemma measurable_predictVarSum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (hα_meas : ∀ k, Measurable (α k)) :
    ∀ n, Measurable (predictVarSum α n)
  | 0 => measurable_const
  | n + 1 =>
    ((measurable_predictVarSum α hα_meas n).comp (measurable_finInit n)).add
      (((hα_meas n).comp (measurable_finInit n)).pow_const 2)

/-- Product-measure peeling identity for `lintegral` via `piFinSuccAbove (Fin.last n)`. -/
lemma lintegral_pi_succ_snoc {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [SigmaFinite ν]
    (n : ℕ) {F : (Fin (n + 1) → Ω₀) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      ∫⁻ p, (∫⁻ y, F (Fin.snoc p y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have hsymm := hmp.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω₀) (Fin.last n))
  have hmap : Measure.map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω₀) (Fin.last n)).symm
      (ν.prod (Measure.pi fun _ : Fin n => ν)) = Measure.pi fun _ : Fin (n + 1) => ν :=
    hsymm.map_eq
  rw [← hmap, lintegral_map hF (MeasurableEquiv.measurable _)]
  have heq : ∀ q : Ω₀ × (Fin n → Ω₀),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω₀) (Fin.last n)).symm q =
        Fin.snoc q.2 q.1 := by
    intro ⟨y, p⟩
    funext i
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp_rw [heq]
  have hF_prod : Measurable (fun q : Ω₀ × (Fin n → Ω₀) => F (Fin.snoc q.2 q.1)) := by
    have := hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω₀) (Fin.last n)).symm.measurable
    simpa only [Function.comp_def, heq] using this
  exact lintegral_prod_symm _ hF_prod.aemeasurable

/-- **Core Self-Normalized Supermartingale Bound on Product Probability Spaces**:
For ANY probability space `(Ω₀, ν)`, adapted martingale differences `d k p y` with zero conditional
mean `∫ y, d k p y ∂ν = 0` and predictable bounds `|d k p y| ≤ α k p` (`0 ≤ α k p`),
and ANY `lam : ℝ`:
`∫⁻ ω, ofReal (exp (lam * M_K(ω) - (lam² / 2) * V_K(ω))) ∂ν^{⊗K} ≤ 1`. -/
theorem product_self_norm_supermartingale_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2))
    (hα_meas : ∀ k, Measurable (α k))
    (hα_nn : ∀ k p, 0 ≤ α k p)
    (hbound : ∀ k p y, |d k p y| ≤ α k p)
    (hmean : ∀ k p, ∫ y, d k p y ∂ν = 0)
    (lam : ℝ) :
    ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal
          (Real.exp (lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω))
        ∂(Measure.pi fun _ : Fin K => ν) ≤ 1
  | 0 => by
    simp [martingaleSum, predictVarSum]
  | n + 1 => by
    let F : (Fin (n + 1) → Ω₀) → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (Real.exp (lam * martingaleSum d (n + 1) ω -
        (lam ^ 2 / 2) * predictVarSum α (n + 1) ω))
    have hF_meas : Measurable F :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (measurable_martingaleSum d hd_meas (n + 1))).sub
            (measurable_const.mul (measurable_predictVarSum α hα_meas (n + 1)))))
    change ∫⁻ ω, F ω ∂(Measure.pi fun _ : Fin (n + 1) => ν) ≤ 1
    rw [lintegral_pi_succ_snoc ν n hF_meas]
    have hinner : ∀ p : Fin n → Ω₀,
        ∫⁻ y, F (Fin.snoc p y) ∂ν ≤
          ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
            (lam ^ 2 / 2) * predictVarSum α n p)) := by
      intro p
      have hfactor : ∀ y : Ω₀,
          F (Fin.snoc p y) =
            ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
              (lam ^ 2 / 2) * predictVarSum α n p - (lam ^ 2 / 2) * (α n p) ^ 2)) *
            ENNReal.ofReal (Real.exp (lam * d n p y)) := by
        intro y
        simp only [F, martingaleSum_snoc, predictVarSum_snoc]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      have hg_meas : Measurable (fun y : Ω₀ => ENNReal.ofReal (Real.exp (lam * d n p y))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((hd_meas n).comp (measurable_const.prodMk measurable_id))))
      simp_rw [hfactor]
      rw [lintegral_const_mul _ hg_meas]
      have hh := lintegral_hoeffding_cgf_symmetric ν
        ((hd_meas n).comp (measurable_const.prodMk measurable_id))
        (hα_nn n p) (hbound n p) (hmean n p) lam
      calc ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
              (lam ^ 2 / 2) * predictVarSum α n p - (lam ^ 2 / 2) * (α n p) ^ 2)) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (lam * d n p y)) ∂ν
          ≤ ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
              (lam ^ 2 / 2) * predictVarSum α n p - (lam ^ 2 / 2) * (α n p) ^ 2)) *
            ENNReal.ofReal (Real.exp (lam ^ 2 * (α n p) ^ 2 / 2)) :=
            mul_le_mul_left' hh _
        _ = ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
              (lam ^ 2 / 2) * predictVarSum α n p)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
    calc ∫⁻ p, (∫⁻ y, F (Fin.snoc p y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν)
        ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (lam * martingaleSum d n p -
            (lam ^ 2 / 2) * predictVarSum α n p)) ∂(Measure.pi fun _ : Fin n => ν) :=
          lintegral_mono hinner
      _ ≤ 1 := product_self_norm_supermartingale_le ν d α hd_meas hα_meas hα_nn hbound hmean lam n

/-- **Self-Normalized One-Sided Tail Bound**:
`ν^{⊗K} {ω | M_K(ω) ≥ t ∧ V_K(ω) ≤ v} ≤ exp (-t² / (2 v))` for `t ≥ 0, v > 0`. -/
theorem product_self_norm_tail_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2))
    (hα_meas : ∀ k, Measurable (α k))
    (hα_nn : ∀ k p, 0 ≤ α k p)
    (hbound : ∀ k p y, |d k p y| ≤ α k p)
    (hmean : ∀ k p, ∫ y, d k p y ∂ν = 0)
    (K : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    (Measure.pi fun _ : Fin K => ν) {ω | t ≤ martingaleSum d K ω ∧ predictVarSum α K ω ≤ v} ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
  let μ := Measure.pi fun _ : Fin K => ν
  let lam : ℝ := t / v
  have hlam : 0 ≤ lam := div_nonneg ht hv.le
  let Z : (Fin K → Ω₀) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω))
  have hZ_meas : Measurable Z :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_martingaleSum d hd_meas K)).sub
          (measurable_const.mul (measurable_predictVarSum α hα_meas K))))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t ^ 2 / (2 * v)))
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_neTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ω | t ≤ martingaleSum d K ω ∧ predictVarSum α K ω ≤ v} ⊆ {ω | c ≤ Z ω} := by
    intro ω ⟨hM, hV⟩
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h1 : t * lam ≤ lam * martingaleSum d K ω := by
      have := mul_le_mul_of_nonneg_left hM hlam; linarith
    have h2 : (lam ^ 2 / 2) * predictVarSum α K ω ≤ (lam ^ 2 / 2) * v :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have h3 : t * lam - (lam ^ 2 / 2) * v = t ^ 2 / (2 * v) := by
      simp only [lam]; field_simp; ring
    linarith
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hZ_meas.aemeasurable c
  have hsup : ∫⁻ ω, Z ω ∂μ ≤ 1 :=
    product_self_norm_supermartingale_le ν d α hd_meas hα_meas hα_nn hbound hmean lam K
  calc μ {ω | t ≤ martingaleSum d K ω ∧ predictVarSum α K ω ≤ v}
      ≤ μ {ω | c ≤ Z ω} := measure_mono hsub
    _ = c⁻¹ * (c * μ {ω | c ≤ Z ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_neTop, one_mul]
    _ ≤ c⁻¹ * 1 := mul_le_mul_left' (hmarkov.trans hsup) _
    _ = c⁻¹ := mul_one _
    _ = ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := by
        simp only [c, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]

lemma martingaleSum_neg {Ω₀ : Type*} (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ) :
    ∀ n (ω : Fin n → Ω₀), martingaleSum (fun k p y => -d k p y) n ω = -martingaleSum d n ω
  | 0, _ => by simp [martingaleSum]
  | n + 1, ω => by
    simp only [martingaleSum, martingaleSum_neg d n (Fin.init ω)]
    ring

/-- **Self-Normalized Two-Sided Tail Bound**. -/
theorem product_self_norm_abs_tail_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2))
    (hα_meas : ∀ k, Measurable (α k))
    (hα_nn : ∀ k p, 0 ≤ α k p)
    (hbound : ∀ k p y, |d k p y| ≤ α k p)
    (hmean : ∀ k p, ∫ y, d k p y ∂ν = 0)
    (K : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) :
    (Measure.pi fun _ : Fin K => ν) {ω | t ≤ |martingaleSum d K ω| ∧ predictVarSum α K ω ≤ v} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
  have hsub : {ω | t ≤ |martingaleSum d K ω| ∧ predictVarSum α K ω ≤ v} ⊆
      {ω | t ≤ martingaleSum d K ω ∧ predictVarSum α K ω ≤ v} ∪
      {ω | t ≤ martingaleSum (fun k p y => -d k p y) K ω ∧ predictVarSum α K ω ≤ v} := by
    intro ω ⟨hab, hV⟩
    rcases le_abs.mp hab with h | h
    · exact Or.inl ⟨h, hV⟩
    · refine Or.inr ⟨?_, hV⟩
      rw [martingaleSum_neg]; exact h
  have hpos := product_self_norm_tail_bound ν d α hd_meas hα_meas hα_nn hbound hmean K ht hv
  have hneg := product_self_norm_tail_bound ν (fun k p y => -d k p y) α
    (fun k => (hd_meas k).neg) hα_meas hα_nn
    (fun k p y => by simpa [abs_neg] using hbound k p y)
    (fun k p => by simp [integral_neg, hmean k p]) K ht hv
  calc (Measure.pi fun _ : Fin K => ν) {ω | t ≤ |martingaleSum d K ω| ∧ predictVarSum α K ω ≤ v}
      ≤ (Measure.pi fun _ : Fin K => ν) {ω | t ≤ martingaleSum d K ω ∧ predictVarSum α K ω ≤ v} +
        (Measure.pi fun _ : Fin K => ν) {ω | t ≤ martingaleSum (fun k p y => -d k p y) K ω ∧ predictVarSum α K ω ≤ v} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) +
        ENNReal.ofReal (Real.exp (-(t ^ 2 / (2 * v)))) := add_le_add hpos hneg
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        congr 1; ring

/-- **Supermartingale Energy-Absorption Bound**:
`ν^{⊗K} {ω | lam * M_K(ω) - (lam² / 2) * V_K(ω) ≥ s} ≤ exp (-s)` for all `lam, s : ℝ`. -/
theorem product_self_norm_energy_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (α : ∀ k : ℕ, (Fin k → Ω₀) → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2))
    (hα_meas : ∀ k, Measurable (α k))
    (hα_nn : ∀ k p, 0 ≤ α k p)
    (hbound : ∀ k p y, |d k p y| ≤ α k p)
    (hmean : ∀ k p, ∫ y, d k p y ∂ν = 0)
    (K : ℕ) (lam s : ℝ) :
    (Measure.pi fun _ : Fin K => ν)
      {ω | s ≤ lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  let μ := Measure.pi fun _ : Fin K => ν
  let Z : (Fin K → Ω₀) → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω))
  have hZ_meas : Measurable Z :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_martingaleSum d hd_meas K)).sub
          (measurable_const.mul (measurable_predictVarSum α hα_meas K))))
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp s)
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc_neTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {ω | s ≤ lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω} ⊆
      {ω | c ≤ Z ω} := fun ω h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hZ_meas.aemeasurable c
  have hsup : ∫⁻ ω, Z ω ∂μ ≤ 1 :=
    product_self_norm_supermartingale_le ν d α hd_meas hα_meas hα_nn hbound hmean lam K
  calc μ {ω | s ≤ lam * martingaleSum d K ω - (lam ^ 2 / 2) * predictVarSum α K ω}
      ≤ μ {ω | c ≤ Z ω} := measure_mono hsub
    _ = c⁻¹ * (c * μ {ω | c ≤ Z ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_neTop, one_mul]
    _ ≤ c⁻¹ * 1 := mul_le_mul_left' (hmarkov.trans hsup) _
    _ = ENNReal.ofReal (Real.exp (-s)) := by
        rw [mul_one, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), Real.exp_neg]

/-- **Azuma–Hoeffding Two-Sided Tail Bound** (constant deterministic step bounds `c k`). -/
theorem product_azuma_hoeffding_bound
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (d : ∀ k : ℕ, (Fin k → Ω₀) → Ω₀ → ℝ)
    (c : ℕ → ℝ)
    (hd_meas : ∀ k, Measurable (fun q : (Fin k → Ω₀) × Ω₀ => d k q.1 q.2))
    (hc_nn : ∀ k, 0 ≤ c k)
    (hbound : ∀ k p y, |d k p y| ≤ c k)
    (hmean : ∀ k p, ∫ y, d k p y ∂ν = 0)
    (K : ℕ) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 < v)
    (hsum : ∑ k ∈ Finset.range K, (c k) ^ 2 ≤ v) :
    (Measure.pi fun _ : Fin K => ν) {ω | t ≤ |martingaleSum d K ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * v)))) := by
  have hV_eq : ∀ n (ω : Fin n → Ω₀),
      predictVarSum (fun k _ => c k) n ω = ∑ k ∈ Finset.range n, (c k) ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp [predictVarSum]
    | succ m ih =>
      intro ω
      simp [predictVarSum, ih (Fin.init ω), Finset.sum_range_succ]
  have hset : {ω : Fin K → Ω₀ | t ≤ |martingaleSum d K ω|} =
      {ω : Fin K → Ω₀ | t ≤ |martingaleSum d K ω| ∧ predictVarSum (fun k _ => c k) K ω ≤ v} := by
    ext ω
    simp [hV_eq K ω, hsum]
  rw [hset]
  exact product_self_norm_abs_tail_bound ν d (fun k _ => c k) hd_meas
    (fun _ => measurable_const) (fun k _ => hc_nn k) hbound hmean K ht hv

/-- Prefix projection `Fin K → Ω₀` to `Fin n → Ω₀` for `n ≤ K`. -/
def pref {Ω₀ : Type*} {K : ℕ} (n : ℕ) (hn : n ≤ K) (ω : Fin K → Ω₀) : Fin n → Ω₀ :=
  fun i => ω ⟨i.1, lt_of_lt_of_le i.2 hn⟩

lemma pref_init {Ω₀ : Type*} {K : ℕ} (n : ℕ) (hn : n + 1 ≤ K) (ω : Fin K → Ω₀) :
    Fin.init (pref (n + 1) hn ω) = pref n (by omega) ω := rfl

lemma pref_last {Ω₀ : Type*} {K : ℕ} (n : ℕ) (hn : n + 1 ≤ K) (ω : Fin K → Ω₀) :
    pref (n + 1) hn ω (Fin.last n) = ω ⟨n, hn⟩ := rfl

lemma measurePreserving_finInit {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (Fin.init : (Fin (n + 1) → Ω₀) → (Fin n → Ω₀))
      (Measure.pi fun _ : Fin (n + 1) => ν) (Measure.pi fun _ : Fin n => ν) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) (Fin.last n)
  have h2 := measurePreserving_snd (μ := ν) (ν := Measure.pi fun _ : Fin n => ν)
  have hcomp := h2.comp h1
  convert hcomp using 1
  funext ω i
  simp [Fin.init, Fin.succAbove_last]

lemma measurePreserving_pref {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    [IsProbabilityMeasure ν] :
    ∀ {K n : ℕ} (hn : n ≤ K),
      MeasurePreserving (pref n hn : (Fin K → Ω₀) → (Fin n → Ω₀))
        (Measure.pi fun _ : Fin K => ν) (Measure.pi fun _ : Fin n => ν)
  | 0, 0, _ => MeasurePreserving.id _
  | K + 1, n, hn => by
    by_cases h : n = K + 1
    · subst h
      have heq : (pref (K + 1) hn : (Fin (K + 1) → Ω₀) → (Fin (K + 1) → Ω₀)) = id := rfl
      rw [heq]; exact MeasurePreserving.id _
    · have hn' : n ≤ K := by omega
      have hcomp := (measurePreserving_pref ν hn').comp (measurePreserving_finInit ν K)
      exact hcomp

/-- **Discrete Grönwall Inequality**:
If `0 ≤ ε`, `0 ≤ a j`, and `e m ≤ ε + ∑_{j<m} a j * e j` for all `m ≤ K`,
then `e m ≤ ε * exp (∑_{j<m} a j)` for all `m ≤ K`. -/
theorem discrete_gronwall_exp {K : ℕ} {e a : ℕ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (ha : ∀ j < K, 0 ≤ a j)
    (hrec : ∀ m ≤ K, e m ≤ ε + ∑ j ∈ Finset.range m, a j * e j) :
    ∀ m ≤ K, e m ≤ ε * Real.exp (∑ j ∈ Finset.range m, a j) := by
  have hprod_bound : ∀ r ≤ K,
      ε + ∑ j ∈ Finset.range r, a j * (ε * Real.exp (∑ i ∈ Finset.range j, a i)) ≤
        ε * Real.exp (∑ j ∈ Finset.range r, a j) := by
    intro r hr
    induction r with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 := ihk (by omega)
      have hlin : 1 + a k ≤ Real.exp (a k) := by linarith [Real.add_one_le_exp (a k)]
      calc ε + (∑ j ∈ Finset.range k, a j * (ε * Real.exp (∑ i ∈ Finset.range j, a i)) +
            a k * (ε * Real.exp (∑ i ∈ Finset.range k, a i)))
          = (ε + ∑ j ∈ Finset.range k, a j * (ε * Real.exp (∑ i ∈ Finset.range j, a i))) +
            a k * (ε * Real.exp (∑ i ∈ Finset.range k, a i)) := by ring
        _ ≤ ε * Real.exp (∑ i ∈ Finset.range k, a i) +
            a k * (ε * Real.exp (∑ i ∈ Finset.range k, a i)) := by linarith
        _ = (ε * Real.exp (∑ i ∈ Finset.range k, a i)) * (1 + a k) := by ring
        _ ≤ (ε * Real.exp (∑ i ∈ Finset.range k, a i)) * Real.exp (a k) :=
            mul_le_mul_of_nonneg_left hlin (mul_nonneg hε (Real.exp_pos _).le)
        _ = ε * Real.exp ((∑ i ∈ Finset.range k, a i) + a k) := by
            rw [mul_assoc, ← Real.exp_add]
  intro m hm
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hstep : ∀ j ∈ Finset.range m,
        a j * e j ≤ a j * (ε * Real.exp (∑ i ∈ Finset.range j, a i)) := by
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left (ih j hjm (by omega)) (ha j (by omega))
    calc e m
        ≤ ε + ∑ j ∈ Finset.range m, a j * e j := hrec m hm
      _ ≤ ε + ∑ j ∈ Finset.range m, a j * (ε * Real.exp (∑ i ∈ Finset.range j, a i)) := by
          linarith [Finset.sum_le_sum hstep]
      _ ≤ ε * Real.exp (∑ j ∈ Finset.range m, a j) := hprod_bound m hm

/-- Geometric sum bound `∑_{j<k} (1 - r)^(k - 1 - j) ≤ r⁻¹` for `0 < r ≤ 1`. -/
lemma geom_rev_sum_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 - r) ^ (k - 1 - j) ≤ r⁻¹ := by
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r_lt : 1 - r < 1 := by linarith
  have hrev : ∑ j ∈ Finset.range k, (1 - r) ^ (k - 1 - j) =
      ∑ j ∈ Finset.range k, (1 - r) ^ j :=
    Finset.sum_range_reflect (fun j => (1 - r) ^ j) k
  rw [hrev, geom_sum_eq h1r_lt.ne]
  have hden : 1 - r - 1 = -r := by ring
  rw [hden, show ((1 - r) ^ k - 1) / -r = (1 - (1 - r) ^ k) / r by field_simp; ring]
  have : (1 - (1 - r) ^ k) / r ≤ 1 / r := by
    apply div_le_div_of_nonneg_right _ hr0.le
    linarith [pow_nonneg h1r k]
  simpa [one_div] using this

/-- Squared geometric sum bound `∑_{j<k} (1 - r)^(2*(k - 1 - j)) ≤ r⁻¹` for `0 < r ≤ 1`. -/
lemma geom_rev_sq_sum_le_inv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((1 - r) ^ (k - 1 - j)) ^ 2 ≤ r⁻¹ := by
  refine (Finset.sum_le_sum fun j _ => ?_).trans (geom_rev_sum_le_inv hr0 hr1 k)
  have h1r : 0 ≤ 1 - r := by linarith
  have h1r_le : 1 - r ≤ 1 := by linarith
  have hpow : (1 - r) ^ (k - 1 - j) ≤ 1 := pow_le_one₀ h1r h1r_le
  nlinarith [pow_nonneg h1r (k - 1 - j)]

end TheoryLab.Support
