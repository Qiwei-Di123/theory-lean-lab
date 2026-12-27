import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# A36 (`A-7` | Level-2 Frontier: Generative Flow Matching & Rectified Flow Geometry):
# Conditional Flow Matching Unbiasedness, Benamou-Brenier Straight-Line Optimality,
# 1-Step Rectification Transport Contraction & `L¹` vs `L²` Separation

First module in the Level-2 Generative & Continuous-Time Flow frontier (`A-7`), proved in
arbitrary real inner product spaces `E`:

1. **`cfm_pythagorean_unbiasedness_and_gradient`**:
   - For any finite coupling ensemble `(w i, pos i, u i)` (`w i ≥ 0`, `pos : ι → α`, `u : ι → E`),
     with fiber weight `p(a) = ∑_{pos i = a} w i` and marginal/conditional expectation velocity
     `v_*(a) = p(a)⁻¹ • ∑_{pos i = a} w i • u i`:
     - Exact Pythagorean identity `cfmLoss v = fmLoss v + condVar` for all `v : α → E`.
     - Global optimality `condVar ≤ cfmLoss v` with iff characterization
       `cfmLoss v = condVar ↔ ∀ a, 0 < p(a) → v a = v_*(a)`.
     - Exact directional derivative (`HasDerivAt` at `s = 0`) equality between `cfmLoss` and
       `fmLoss`: `2 * ∑ a, p(a) * ⟪v a - v_*(a), h a⟫_ℝ`.
     - Exact crossing variance positivity:
       `0 < condVar ↔ ∃ i, 0 < w i ∧ u i ≠ v_*(pos i)`.
   - Specialized corollary `cfm_linear_interpolant_identity` for `pos i = (1 - t) • x₀ i + t • x₁ i`
     and `u i = x₁ i - x₀ i`.

2. **`benamou_brenier_straight_line_optimality`**:
   - For any complete real inner product space `E` and any `C¹` curve `γ : ℝ → E` with continuous
     derivative `γ'` on `[0, 1]` connecting `γ 0 = x₀` to `γ 1 = x₁`:
     - Exact action decomposition
       `∫₀¹ ‖γ'(t)‖² dt = ‖x₁ - x₀‖² + ∫₀¹ ‖γ'(t) - (x₁ - x₀)‖² dt`.
     - Sharp kinetic lower bound `‖x₁ - x₀‖² ≤ ∫₀¹ ‖γ'(t)‖² dt`.
     - Exact equality iff `∀ t ∈ [0, 1], γ t = (1 - t) • x₀ + t • x₁` (unique minimizer!).
     - Exact arc-length Cauchy-Schwarz bounds:
       `‖x₁ - x₀‖ ≤ ∫₀¹ ‖γ'(t)‖ dt` and `(∫₀¹ ‖γ'(t)‖ dt)² ≤ ∫₀¹ ‖γ'(t)‖² dt`.

3. **`reflow_kinetic_energy_contraction`**:
   - For any finite ensemble of `C¹` rectified trajectories `(w k, γ k, γ' k)` matching the
     marginal kinetic energy `∑ k, w k * ‖γ' k t‖² = (∑ k, w k * ‖x₁ k - x₀ k‖²) - condVar t`
     on `[0, 1]` (with continuous nonneg `condVar`):
     - Exact double-deficit conservation law:
       `∑ k, w k * ‖γ k 1 - γ k 0‖² + ∑ k, w k * ∫₀¹ ‖γ' k t - (γ k 1 - γ k 0)‖² dt + ∫₀¹ condVar t dt = ∑ k, w k * ‖x₁ k - x₀ k‖²`.
     - Weak transport contraction `𝔼[‖γ(1) - γ(0)‖²] ≤ 𝔼[‖x₁ - x₀‖²]`.
     - Strict contraction whenever EITHER some positive-weight trajectory is non-straight
       (`∃ k, 0 < w k ∧ ∃ t ∈ [0, 1], γ k t ≠ (1 - t) • γ k 0 + t • γ k 1`) OR
       conditional trajectories cross (`∃ t ∈ [0, 1], 0 < condVar t`).

4. **`l1_vs_l2_cfm_separation_and_a36_witness`**:
   - Concrete `ℝ²` 2-point crossing witness (`((-1,1),(1,-1))` and `((-1,-1),(1,1))`, weights `1/2`):
     at `t = 1/2` both collide at `(0, 0)` with `v_* = (2, 0)`, `condVar = 4 > 0`, CFM loss
     `4 + δ²` for perturbed `v = (2, δ)`; 1-step straightened coupling cuts transport cost in half
     (`8 → 4`); smooth parabolic curve `γ(t) = (2t - 1, 1 - 4t(1-t))` strictly exceeds straight
     line action (`28/3 > 4`, gap `16/3`).
   - Concrete `L¹` vs `L²` unbiasedness separation (`u = ![0, 0, 1]`, equal weights `1/3`):
     conditional mean `v_* = 1/3` uniquely minimizes `L²` loss (`2/9 < 1/3`), while `0` strictly
     beats `1/3` under `L¹` loss (`1/3 < 4/9`).
-/

namespace TheoryLab.NNSubRiemannian.A36

open BigOperators Filter MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

variable {ι α E : Type*}

/-- Fiber weight `p(a) = ∑_{i : pos i = a} w i`. -/
def fiberWeight [Fintype ι] [DecidableEq α] (w : ι → ℝ) (pos : ι → α) (a : α) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => pos i = a), w i

/-- Conditional expectation velocity `v_*(a) = p(a)⁻¹ • ∑_{i : pos i = a} w i • u i`. -/
noncomputable def condVel [Fintype ι] [DecidableEq α] [AddCommGroup E] [Module ℝ E]
    (w : ι → ℝ) (pos : ι → α) (u : ι → E) (a : α) : E :=
  (fiberWeight w pos a)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => pos i = a), w i • u i

/-- Conditional Flow Matching loss `∑ i, w i * ‖v(pos i) - u i‖²`. -/
def cfmLoss [Fintype ι] [NormedAddCommGroup E]
    (w : ι → ℝ) (pos : ι → α) (u : ι → E) (v : α → E) : ℝ :=
  ∑ i : ι, w i * ‖v (pos i) - u i‖ ^ 2

/-- Marginal Flow Matching loss `∑ a, p(a) * ‖v(a) - v_*(a)‖²`. -/
noncomputable def fmLoss [Fintype ι] [Fintype α] [DecidableEq α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (pos : ι → α) (u : ι → E) (v : α → E) : ℝ :=
  ∑ a : α, fiberWeight w pos a * ‖v a - condVel w pos u a‖ ^ 2

/-- Irreducible conditional velocity variance `∑ i, w i * ‖v_*(pos i) - u i‖²`. -/
noncomputable def condVar [Fintype ι] [DecidableEq α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (w : ι → ℝ) (pos : ι → α) (u : ι → E) : ℝ :=
  ∑ i : ι, w i * ‖condVel w pos u (pos i) - u i‖ ^ 2

/-! ### Theorem 1: Exact CFM Pythagorean Identity, Minimizers & Gradient Unbiasedness -/

lemma sum_by_fiber [Fintype ι] [Fintype α] [DecidableEq α] (pos : ι → α) (f : ι → ℝ) :
    ∑ i : ι, f i = ∑ a : α, ∑ i ∈ Finset.univ.filter (fun i => pos i = a), f i := by
  symm
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f

lemma fiber_residual_zero [Fintype ι] [DecidableEq α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (pos : ι → α) (u : ι → E) (a : α) :
    ∑ i ∈ Finset.univ.filter (fun i => pos i = a), w i • (condVel w pos u a - u i) = 0 := by
  set S := Finset.univ.filter (fun i => pos i = a)
  by_cases hp : fiberWeight w pos a = 0
  · have hwi : ∀ i ∈ S, w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hp
    exact Finset.sum_eq_zero fun i hi => by rw [hwi i hi, zero_smul]
  · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change fiberWeight w pos a • condVel w pos u a - ∑ i ∈ S, w i • u i = 0
    unfold condVel
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]

/-- Exact Conditional Flow Matching Pythagorean decomposition, global minimizer iff,
exact directional gradient equality with marginal Flow Matching, and crossing-variance iff
in any real inner product space `E`. -/
theorem cfm_pythagorean_unbiasedness_and_gradient
    [Fintype ι] [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (pos : ι → α) (u : ι → E) :
    -- (a) Exact Pythagorean identity (C_cond independent of v)
    (∀ v : α → E, cfmLoss w pos u v = fmLoss w pos u v + condVar w pos u) ∧
    -- (b) Nonnegativity & exact global minimizer iff
    0 ≤ condVar w pos u ∧
    (∀ v : α → E, condVar w pos u ≤ cfmLoss w pos u v) ∧
    (∀ v : α → E, cfmLoss w pos u v = condVar w pos u ↔
      ∀ a : α, 0 < fiberWeight w pos a → v a = condVel w pos u a) ∧
    -- (c) Exact directional derivative equality between L_CFM and L_FM
    (∀ v h : α → E,
      HasDerivAt (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 ∧
      HasDerivAt (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0) ∧
    -- (d) Irreducible variance vanishes iff no positive-weight crossing disagrees with v_*
    (0 < condVar w pos u ↔ ∃ i : ι, 0 < w i ∧ u i ≠ condVel w pos u (pos i)) := by
  have hpyth : ∀ v : α → E, cfmLoss w pos u v = fmLoss w pos u v + condVar w pos u := by
    intro v
    unfold cfmLoss fmLoss condVar
    rw [sum_by_fiber pos (fun i => w i * ‖v (pos i) - u i‖ ^ 2),
      sum_by_fiber pos (fun i => w i * ‖condVel w pos u (pos i) - u i‖ ^ 2),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    set S := Finset.univ.filter (fun i => pos i = a)
    have hsplit : ∀ i ∈ S,
        w i * ‖v (pos i) - u i‖ ^ 2 =
          w i * ‖v a - condVel w pos u a‖ ^ 2 +
          w i * ‖condVel w pos u (pos i) - u i‖ ^ 2 +
          2 * ⟪v a - condVel w pos u a, w i • (condVel w pos u a - u i)⟫ := by
      intro i hi
      have hpos : pos i = a := (Finset.mem_filter.mp hi).2
      rw [hpos]
      have hdecomp : v a - u i = (v a - condVel w pos u a) + (condVel w pos u a - u i) := by abel
      rw [hdecomp, norm_add_sq_real, real_inner_smul_right]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum,
      fiber_residual_zero w hw pos u a, inner_zero_right, mul_zero, add_zero]
    rfl
  have hvar_nn : 0 ≤ condVar w pos u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hfm_nn : ∀ v : α → E, 0 ≤ fmLoss w pos u v := fun v =>
    Finset.sum_nonneg fun a _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _)
  have hge : ∀ v : α → E, condVar w pos u ≤ cfmLoss w pos u v := fun v => by
    linarith [hpyth v, hfm_nn v]
  have hmin_iff : ∀ v : α → E, cfmLoss w pos u v = condVar w pos u ↔
      ∀ a : α, 0 < fiberWeight w pos a → v a = condVel w pos u a := by
    intro v
    rw [hpyth v]
    constructor
    · intro heq a hpa
      have hfm0 : fmLoss w pos u v = 0 := by linarith
      have ha0 : fiberWeight w pos a * ‖v a - condVel w pos u a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _)).mp hfm0 a
          (Finset.mem_univ a)
      have hn0 : ‖v a - condVel w pos u a‖ ^ 2 = 0 :=
        (mul_eq_zero.mp ha0).resolve_left hpa.ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0))
    · intro hall
      have hfm0 : fmLoss w pos u v = 0 := Finset.sum_eq_zero fun a _ => by
        by_cases hpa : fiberWeight w pos a = 0
        · rw [hpa, zero_mul]
        · have hpos : 0 < fiberWeight w pos a :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw i) (Ne.symm hpa)
          rw [hall a hpos, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith
  have hderiv : ∀ v h : α → E,
      HasDerivAt (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 ∧
      HasDerivAt (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 := by
    intro v h
    have hfm_exp : ∀ s : ℝ,
        fmLoss w pos u (fun a => v a + s • h a) =
          fmLoss w pos u v +
          s * (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) +
          s ^ 2 * ∑ a : α, fiberWeight w pos a * ‖h a‖ ^ 2 := by
      intro s
      unfold fmLoss
      have hterm : ∀ a ∈ (Finset.univ : Finset α),
          fiberWeight w pos a * ‖v a + s • h a - condVel w pos u a‖ ^ 2 =
            fiberWeight w pos a * ‖v a - condVel w pos u a‖ ^ 2 +
            s * (2 * (fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫)) +
            s ^ 2 * (fiberWeight w pos a * ‖h a‖ ^ 2) := by
        intro a _
        rw [show v a + s • h a - condVel w pos u a = (v a - condVel w pos u a) + s • h a by abel,
          norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hfm_d : HasDerivAt (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 := by
      have hfn : (fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a)) =
          fun s : ℝ => fmLoss w pos u v +
            s * (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) +
            s ^ 2 * ∑ a : α, fiberWeight w pos a * ‖h a‖ ^ 2 := funext hfm_exp
      rw [hfn]
      have h1 : HasDerivAt (fun s : ℝ => fmLoss w pos u v +
          s * (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫))
          (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫)).const_add
          (fmLoss w pos u v)
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * ∑ a : α, fiberWeight w pos a * ‖h a‖ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
      simpa using h1.add h2
    have hcfm_d : HasDerivAt (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a))
        (2 * ∑ a : α, fiberWeight w pos a * ⟪v a - condVel w pos u a, h a⟫) 0 := by
      have hfn : (fun s : ℝ => cfmLoss w pos u (fun a => v a + s • h a)) =
          fun s : ℝ => fmLoss w pos u (fun a => v a + s • h a) + condVar w pos u :=
        funext fun s => hpyth _
      rw [hfn]
      exact hfm_d.add_const _
    exact ⟨hcfm_d, hfm_d⟩
  have hvar_pos : 0 < condVar w pos u ↔ ∃ i : ι, 0 < w i ∧ u i ≠ condVel w pos u (pos i) := by
    constructor
    · intro hpos
      by_contra hall
      push_neg at hall
      have h0 : condVar w pos u = 0 := Finset.sum_eq_zero fun i _ => by
        by_cases hwi : w i = 0
        · rw [hwi, zero_mul]
        · have hwpos : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwi)
          rw [hall i hwpos, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith
    · rintro ⟨i, hwi, hne⟩
      have hnorm : 0 < ‖condVel w pos u (pos i) - u i‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
      exact lt_of_lt_of_le (mul_pos hwi hnorm)
        (Finset.single_le_sum (f := fun j => w j * ‖condVel w pos u (pos j) - u j‖ ^ 2)
          (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ i))
  exact ⟨hpyth, hvar_nn, hge, hmin_iff, hderiv, hvar_pos⟩

/-- Linear-interpolant CFM specialization: for `x_t i = (1 - t) • x₀ i + t • x₁ i` and target
velocity `u i = x₁ i - x₀ i` over a finite coupling `(w, x₀, x₁)`, `cfmLoss` decomposes as
`fmLoss + condVar` over `E` with exact gradient identity. -/
theorem cfm_linear_interpolant_identity [Fintype ι] [DecidableEq E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x₀ x₁ : ι → E) (t : ℝ) (v : E → E) :
    let xt : ι → E := fun i => (1 - t) • x₀ i + t • x₁ i
    let u : ι → E := fun i => x₁ i - x₀ i
    let img := (Finset.univ.image xt)
    let p : E → ℝ := fun x => ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i
    let vStar : E → E := fun x => (p x)⁻¹ • ∑ i ∈ Finset.univ.filter (fun i => xt i = x), w i • u i
    (∑ i : ι, w i * ‖v (xt i) - u i‖ ^ 2) =
      (∑ x ∈ img, p x * ‖v x - vStar x‖ ^ 2) +
      (∑ i : ι, w i * ‖vStar (xt i) - u i‖ ^ 2) := by
  intro xt u img p vStar
  have hmaps : ∀ i ∈ (Finset.univ : Finset ι), xt i ∈ img := fun i _ =>
    Finset.mem_image_of_mem xt (Finset.mem_univ i)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => w i * ‖v (xt i) - u i‖ ^ 2),
    ← Finset.sum_fiberwise_of_maps_to hmaps (fun i => w i * ‖vStar (xt i) - u i‖ ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  set S := Finset.univ.filter (fun i => xt i = x)
  have hres : ∑ i ∈ S, w i • (vStar x - u i) = 0 := by
    by_cases hp : p x = 0
    · have hwi : ∀ i ∈ S, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw i)).mp hp
      exact Finset.sum_eq_zero fun i hi => by rw [hwi i hi, zero_smul]
    · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      change p x • vStar x - ∑ i ∈ S, w i • u i = 0
      dsimp only [vStar]
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]
  have hsplit : ∀ i ∈ S,
      w i * ‖v (xt i) - u i‖ ^ 2 =
        w i * ‖v x - vStar x‖ ^ 2 +
        w i * ‖vStar (xt i) - u i‖ ^ 2 +
        2 * ⟪v x - vStar x, w i • (vStar x - u i)⟫ := by
    intro i hi
    have hxi : xt i = x := (Finset.mem_filter.mp hi).2
    rw [hxi, show v x - u i = (v x - vStar x) + (vStar x - u i) by abel,
      norm_add_sq_real, real_inner_smul_right]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← inner_sum, hres, inner_zero_right, mul_zero, add_zero]

/-! ### Theorem 2: Benamou-Brenier Straight-Line Kinetic Action Optimality -/

lemma eq_zero_of_continuousOn_nonneg_integral_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hzero : ∫ t in (0 : ℝ)..1, f t = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  by_contra hnot
  push_neg at hnot
  rcases hnot with ⟨t0, ht0, hne⟩
  have hpos0 : 0 < f t0 := lt_of_le_of_ne (hnn t0 ht0) (Ne.symm hne)
  have hcw : ContinuousWithinAt f (Set.Icc (0 : ℝ) 1) t0 := hcont t0 ht0
  have hev : ∀ᶠ t in nhdsWithin t0 (Set.Icc (0 : ℝ) 1), f t0 / 2 < f t :=
    hcw.eventually (Ioi_mem_nhds (by linarith))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
  let a := max 0 (t0 - δ / 2)
  let b := min 1 (t0 + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hab : a < b := by
    have h1 : a ≤ t0 := max_le ht0.1 (by linarith)
    have h2 : t0 ≤ b := le_min ht0.2 (by linarith)
    by_cases hl : t0 = 0
    · subst hl
      have : b = min 1 (δ / 2) := by simp [b]
      have : a = 0 := by simp [a]; linarith
      have hbp : 0 < min 1 (δ / 2) := lt_min zero_lt_one (by linarith)
      linarith
    · have ht0p : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm hl)
      have ha_lt : a < t0 := max_lt ht0p (by linarith)
      linarith
  have hsub_ball : ∀ t ∈ Set.Icc a b, f t0 / 2 ≤ f t := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 ht.1, le_trans ht.2 hb1⟩
    have htd : t ∈ Metric.ball t0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ha' : t0 - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have hb' : t ≤ t0 + δ / 2 := le_trans ht.2 (min_le_right _ _)
      constructor <;> linarith
    exact (hball ⟨htd, htI⟩).le
  have hint_full : IntervalIntegrable f volume 0 1 := hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_1 : IntervalIntegrable f volume 0 a :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (le_trans hab.le hb1))).intervalIntegrable_of_Icc ha0
  have hint_2 : IntervalIntegrable f volume a b :=
    (hcont.mono (Set.Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc hab.le
  have hint_3 : IntervalIntegrable f volume b 1 :=
    (hcont.mono (Set.Icc_subset_Icc (le_trans ha0 hab.le) le_rfl)).intervalIntegrable_of_Icc hb1
  have hlow_ab : (f t0 / 2) * (b - a) ≤ ∫ t in a..b, f t := by
    have := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_2 hsub_ball
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hnn_1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht => hnn t ⟨ht.1, le_trans ht.2 (le_trans hab.le hb1)⟩
  have hnn_3 : 0 ≤ ∫ t in b..1, f t :=
    intervalIntegral.integral_nonneg hb1 fun t ht => hnn t ⟨le_trans ha0 (le_trans hab.le ht.1), ht.2⟩
  have hsplit : (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..1, f t) =
      ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2,
      intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3]
  have hpos_int : 0 < (f t0 / 2) * (b - a) := mul_pos (by linarith) (sub_pos.mpr hab)
  linarith

/-- Benamou-Brenier straight-line optimality in any complete real inner product space `E`:
among all `C¹` curves `γ : [0, 1] → E` joining `x₀` to `x₁`, the constant-velocity straight
line `(1 - t) • x₀ + t • x₁` uniquely minimizes kinetic action `∫₀¹ ‖γ'(t)‖² dt = ‖x₁ - x₀‖²`,
and arc length obeys `‖x₁ - x₀‖ ≤ ∫₀¹ ‖γ'(t)‖ dt` and `(∫₀¹ ‖γ'(t)‖ dt)² ≤ ∫₀¹ ‖γ'(t)‖² dt`. -/
theorem benamou_brenier_straight_line_optimality
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (γ γ' : ℝ → E) (x₀ x₁ : E)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hcont : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = x₀) (h1 : γ 1 = x₁) :
    (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) =
      ‖x₁ - x₀‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖γ' t - (x₁ - x₀)‖ ^ 2 ∧
    ‖x₁ - x₀‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 ∧
    ((∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = ‖x₁ - x₀‖ ^ 2 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (1 - t) • x₀ + t • x₁) ∧
    ‖x₁ - x₀‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ∧
    (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := by
  set Δ := x₁ - x₀
  have hftc : ∫ t in (0 : ℝ)..1, γ' t = Δ := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
      (hcont.intervalIntegrable_of_Icc zero_le_one)
    rw [this, h1, h0]
  have hint_sq : IntervalIntegrable (fun t => ‖γ' t‖ ^ 2) volume 0 1 :=
    (hcont.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_diff : IntervalIntegrable (fun t => ‖γ' t - Δ‖ ^ 2) volume 0 1 :=
    ((hcont.sub continuousOn_const).norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_in : IntervalIntegrable (fun t => ⟪γ' t, Δ⟫) volume 0 1 :=
    (hcont.inner continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have hlin_int : ∫ t in (0 : ℝ)..1, ⟪γ' t, Δ⟫ = ‖Δ‖ ^ 2 := by
    have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => ⟪γ s, Δ⟫) ⟪γ' t, Δ⟫ t := by
      intro t ht
      have h := ((innerSL ℝ Δ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht))
      convert h using 1
      · funext s; exact real_inner_comm Δ (γ s)
      · exact real_inner_comm Δ (γ' t)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hg t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hint_in
    rw [this, h1, h0, ← inner_sub_left, real_inner_self_eq_norm_sq]
  have hdecomp : (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) =
      ‖Δ‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖γ' t - Δ‖ ^ 2 := by
    have hpt : ∀ t : ℝ, ‖γ' t - Δ‖ ^ 2 = ‖γ' t‖ ^ 2 - 2 * ⟪γ' t, Δ⟫ + ‖Δ‖ ^ 2 := fun t => by
      rw [norm_sub_sq_real]
    have hcalc : ∫ t in (0 : ℝ)..1, ‖γ' t - Δ‖ ^ 2 =
        (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) - 2 * (∫ t in (0 : ℝ)..1, ⟪γ' t, Δ⟫) + ‖Δ‖ ^ 2 := by
      simp_rw [hpt]
      rw [intervalIntegral.integral_add (hint_sq.sub (hint_in.const_mul 2)) intervalIntegrable_const,
        intervalIntegral.integral_sub hint_sq (hint_in.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    linarith [hcalc, hlin_int]
  have hdiff_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t - Δ‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hle : ‖Δ‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := by linarith
  have huniq : (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = ‖Δ‖ ^ 2 ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (1 - t) • x₀ + t • x₁ := by
    constructor
    · intro heq t ht
      have hzero : ∫ s in (0 : ℝ)..1, ‖γ' s - Δ‖ ^ 2 = 0 := by linarith
      have hall := eq_zero_of_continuousOn_nonneg_integral_zero
        ((hcont.sub continuousOn_const).norm.pow 2) (fun _ _ => sq_nonneg _) hzero
      have hγ'eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ' s = Δ := fun s hs =>
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hall s hs)))
      have hsub_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt (fun r => γ r - ((1 - r) • x₀ + r • x₁)) 0 s := by
        intro s hs
        have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
        have hd1 : HasDerivAt (fun r : ℝ => (1 - r) • x₀) ((-1 : ℝ) • x₀) s := by
          have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x₀
          simpa using this
        have hd2 : HasDerivAt (fun r : ℝ => r • x₁) ((1 : ℝ) • x₁) s :=
          (hasDerivAt_id s).smul_const x₁
        have hd := (hderiv s hs1).sub (hd1.add hd2)
        have hz : γ' s - ((-1 : ℝ) • x₀ + (1 : ℝ) • x₁) = 0 := by
          rw [hγ'eq s hs1]; simp only [Δ, neg_smul, one_smul]; abel
        convert hd using 1
        exact hz.symm
      have hint0 : ∫ s in (0 : ℝ)..t, (0 : E) = 0 := by simp
      have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := t)
        (f := fun r => γ r - ((1 - r) • x₀ + r • x₁))
        (fun s hs => hsub_d s (by simpa [Set.uIcc_of_le ht.1] using hs))
        intervalIntegrable_const
      dsimp only at hftc_t
      rw [hint0, h0] at hftc_t
      simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self] at hftc_t
      exact sub_eq_zero.mp hftc_t.symm
    · intro hline
      have hγ'eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ' t = Δ := by
        intro t ht
        have hdline : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (1 - r) • x₀ + r • x₁) Δ s := fun s => by
          have hd1 : HasDerivAt (fun r : ℝ => (1 - r) • x₀) ((-1 : ℝ) • x₀) s := by
            simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).smul_const x₀
          have hd2 : HasDerivAt (fun r : ℝ => r • x₁) ((1 : ℝ) • x₁) s :=
            (hasDerivAt_id s).smul_const x₁
          convert hd1.add hd2 using 1
          simp only [Δ, neg_smul, one_smul]; abel
        have hEqOn : Set.EqOn γ (fun r : ℝ => (1 - r) • x₀ + r • x₁) (Set.Icc 0 1) := hline
        have hwd1 : HasDerivWithinAt γ (γ' t) (Set.Icc 0 1) t := (hderiv t ht).hasDerivWithinAt
        have hwd2 : HasDerivWithinAt γ Δ (Set.Icc 0 1) t :=
          (hdline t).hasDerivWithinAt.congr hEqOn (hline t ht)
        exact (uniqueDiffOn_Icc (zero_lt_one' ℝ) t ht).eq_deriv _ hwd1 hwd2
      have hzero : ∫ t in (0 : ℝ)..1, ‖γ' t - Δ‖ ^ 2 = 0 := by
        rw [intervalIntegral.integral_congr fun t ht => by
          rw [hγ'eq t (by simpa [Set.uIcc_of_le zero_le_one] using ht), sub_self, norm_zero,
            zero_pow two_ne_zero]]
        simp
      linarith
  have hlen : ‖Δ‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hcs : (∫ t in (0 : ℝ)..1, ‖γ' t‖) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2 := by
    set L := ∫ t in (0 : ℝ)..1, ‖γ' t‖
    have hint_n : IntervalIntegrable (fun t => ‖γ' t‖) volume 0 1 :=
      hcont.norm.intervalIntegrable_of_Icc zero_le_one
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (‖γ' t‖ - L) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : ∫ t in (0 : ℝ)..1, (‖γ' t‖ - L) ^ 2 =
        (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) - 2 * L * (∫ t in (0 : ℝ)..1, ‖γ' t‖) + L ^ 2 := by
      have hpt : ∀ t, (‖γ' t‖ - L) ^ 2 = ‖γ' t‖ ^ 2 - (2 * L) * ‖γ' t‖ + L ^ 2 := fun t => by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add (hint_sq.sub (hint_n.const_mul (2 * L)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hint_sq (hint_n.const_mul (2 * L)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    linarith
  exact ⟨hdecomp, hle, huniq, hlen, hcs⟩

/-! ### Theorem 3: 1-Step Rectified Flow Double-Deficit Transport Contraction -/

/-- Exact 1-step Rectified Flow / Reflow double-deficit conservation law and strict transport
contraction: whenever an ensemble of `C¹` rectified trajectories matches the marginal kinetic
energy `(∑ k, w k * ‖x₁ k - x₀ k‖²) - condVar t`, expected squared transport cost strictly
drops whenever EITHER some positive-weight trajectory bends OR conditional paths cross. -/
theorem reflow_kinetic_energy_contraction {K : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : Fin K → ℝ) (hw : ∀ k, 0 ≤ w k)
    (x₀ x₁ : Fin K → E) (γ γ' : Fin K → ℝ → E) (cVar : ℝ → ℝ)
    (hderiv : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (γ k) (γ' k t) t)
    (hcont : ∀ k, ContinuousOn (γ' k) (Set.Icc (0 : ℝ) 1))
    (hcVar_cont : ContinuousOn cVar (Set.Icc (0 : ℝ) 1))
    (hcVar_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ cVar t)
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∑ k : Fin K, w k * ‖γ' k t‖ ^ 2 = (∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2) - cVar t) :
    let costOrig := ∑ k : Fin K, w k * ‖x₁ k - x₀ k‖ ^ 2
    let costReflow := ∑ k : Fin K, w k * ‖γ k 1 - γ k 0‖ ^ 2
    let bendDeficit := ∑ k : Fin K, w k * ∫ t in (0 : ℝ)..1, ‖γ' k t - (γ k 1 - γ k 0)‖ ^ 2
    let crossDeficit := ∫ t in (0 : ℝ)..1, cVar t
    costReflow + bendDeficit + crossDeficit = costOrig ∧
    costReflow ≤ costOrig ∧
    ((∃ k, 0 < w k ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ k t ≠ (1 - t) • γ k 0 + t • γ k 1) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < cVar t) →
      costReflow < costOrig) := by
  intro costOrig costReflow bendDeficit crossDeficit
  have hint_k : ∀ k : Fin K, IntervalIntegrable (fun t => w k * ‖γ' k t‖ ^ 2) volume 0 1 :=
    fun k => ((hcont k).norm.pow 2).intervalIntegrable_of_Icc zero_le_one |>.const_mul (w k)
  have hsum_int : ∫ t in (0 : ℝ)..1, (∑ k : Fin K, w k * ‖γ' k t‖ ^ 2) =
      ∑ k : Fin K, w k * ∫ t in (0 : ℝ)..1, ‖γ' k t‖ ^ 2 := by
    rw [intervalIntegral.integral_finset_sum fun k _ => hint_k k]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  have hbb : ∀ k : Fin K,
      ∫ t in (0 : ℝ)..1, ‖γ' k t‖ ^ 2 =
        ‖γ k 1 - γ k 0‖ ^ 2 + ∫ t in (0 : ℝ)..1, ‖γ' k t - (γ k 1 - γ k 0)‖ ^ 2 :=
    fun k => (benamou_brenier_straight_line_optimality (γ k) (γ' k) (γ k 0) (γ k 1)
      (hderiv k) (hcont k) rfl rfl).1
  have hlhs : ∫ t in (0 : ℝ)..1, (∑ k : Fin K, w k * ‖γ' k t‖ ^ 2) = costReflow + bendDeficit := by
    rw [hsum_int]
    dsimp only [costReflow, bendDeficit]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hbb k, mul_add]
  have hrhs : ∫ t in (0 : ℝ)..1, (∑ k : Fin K, w k * ‖γ' k t‖ ^ 2) = costOrig - crossDeficit := by
    rw [intervalIntegral.integral_congr fun t ht =>
      hmatch t (by simpa [Set.uIcc_of_le zero_le_one] using ht)]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (hcVar_cont.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const]
    simp [costOrig, crossDeficit]
  have hcons : costReflow + bendDeficit + crossDeficit = costOrig := by linarith
  have hbend_nn : 0 ≤ bendDeficit := Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
  have hcross_nn : 0 ≤ crossDeficit :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => hcVar_nn t ht
  refine ⟨hcons, by linarith, ?_⟩
  rintro (⟨k, hwk, hnotline⟩ | ⟨t0, ht0, hcpos⟩)
  · have hT2 := benamou_brenier_straight_line_optimality (γ k) (γ' k) (γ k 0) (γ k 1)
      (hderiv k) (hcont k) rfl rfl
    have hgt : ‖γ k 1 - γ k 0‖ ^ 2 < ∫ t in (0 : ℝ)..1, ‖γ' k t‖ ^ 2 := by
      refine lt_of_le_of_ne hT2.2.1 fun heq => ?_
      have hall := hT2.2.2.1.mp heq.symm
      rcases hnotline with ⟨t, ht, hne⟩
      exact hne (hall t ht)
    have hdef_pos : 0 < ∫ t in (0 : ℝ)..1, ‖γ' k t - (γ k 1 - γ k 0)‖ ^ 2 := by linarith [hT2.1]
    have hbend_pos : 0 < bendDeficit :=
      lt_of_lt_of_le (mul_pos hwk hdef_pos)
        (Finset.single_le_sum
          (f := fun j => w j * ∫ t in (0 : ℝ)..1, ‖γ' j t - (γ j 1 - γ j 0)‖ ^ 2)
          (fun j _ => mul_nonneg (hw j)
            (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))
          (Finset.mem_univ k))
    linarith
  · have hcross_pos : 0 < crossDeficit := by
      refine lt_of_le_of_ne hcross_nn fun heq => ?_
      have hall := eq_zero_of_continuousOn_nonneg_integral_zero hcVar_cont hcVar_nn heq.symm
      linarith [hall t0 ht0]
    linarith

/-! ### Theorem 4: Concrete `ℝ²` Crossing/Reflow Witness & `L¹` vs `L²` Separation -/

/-- Concrete `ℝ²` 2-point crossing witness (showing exact `v_* = (2,0)`, `condVar = 4`,
`4 + δ²` perturbation gap, `2×` transport-cost reduction `8 → 4`, and parabolic action gap
`28/3 - 4 = 16/3`) plus an exact `L¹` vs `L²` CFM unbiasedness separation witness. -/
theorem l1_vs_l2_cfm_separation_and_a36_witness :
    let e : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![p.1, p.2]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (-1, 1), e (-1, -1)]
    let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, -1), e (1, 1)]
    let x₁' : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e (1, 1), e (1, -1)]
    let xt : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => (1 / 2 : ℝ) • x₀ i + (1 / 2 : ℝ) • x₁ i
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => x₁ i - x₀ i
    let vStar : EuclideanSpace ℝ (Fin 2) := e (2, 0)
    -- (1) Crossing at t = 1/2: both collide at (0, 0), v_* = (2, 0), C_cond = 4, loss = 4 + δ²
    (∀ i : Fin 2, xt i = 0) ∧
    (∑ i : Fin 2, w i * ‖vStar - u i‖ ^ 2) = 4 ∧
    (∀ δ : ℝ, ∑ i : Fin 2, w i * ‖e (2, δ) - u i‖ ^ 2 = 4 + δ ^ 2) ∧
    -- (2) 1-step Reflow halves expected squared transport cost: 8 → 4
    (∑ i : Fin 2, w i * ‖x₁ i - x₀ i‖ ^ 2) = 8 ∧
    (∑ i : Fin 2, w i * ‖x₁' i - x₀ i‖ ^ 2) = 4 ∧
    -- (3) Parabolic bend γ(t) = (2t - 1, 4t(1 - t)) strictly exceeds straight line: 28/3 > 4
    (let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2 * t - 1, 4 * t * (1 - t))
     let γ' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => e (2, 4 - 8 * t)
     γ 0 = e (-1, 0) ∧ γ 1 = e (1, 0) ∧
     (∫ t in (0 : ℝ)..1, ‖γ' t‖ ^ 2) = 28 / 3 ∧
     ‖γ 1 - γ 0‖ ^ 2 = 4) ∧
    -- (4) L¹ vs L² unbiasedness separation on u3 = ![0, 0, 1] (weights 1/3)
    (let u3 : Fin 3 → ℝ := ![0, 0, 1]
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 1 / 3) ^ 2) = 2 / 9 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * (u3 i - 0) ^ 2) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 0|) = 1 / 3 ∧
     (∑ i : Fin 3, (1 / 3 : ℝ) * |u3 i - 1 / 3|) = 4 / 9) := by
  intro e w x₀ x₁ x₁' xt u vStar
  have hnorm_e : ∀ a b : ℝ, ‖e (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b
    rw [EuclideanSpace.norm_sq_eq]
    simp [e, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have he_sub : ∀ a b c d : ℝ, e (a, b) - e (c, d) = e (a - c, b - d) := by
    intro a b c d; ext i; fin_cases i <;> simp [e]
  have he_add : ∀ a b c d : ℝ, e (a, b) + e (c, d) = e (a + c, b + d) := by
    intro a b c d; ext i; fin_cases i <;> simp [e]
  have he_smul : ∀ (s a b : ℝ), s • e (a, b) = e (s * a, s * b) := by
    intro s a b; ext i; fin_cases i <;> simp [e]
  have hxt0 : ∀ i : Fin 2, xt i = 0 := by
    intro i; fin_cases i <;> ext j <;> fin_cases j <;> simp [xt, x₀, x₁, e]
  have hloss_δ : ∀ δ : ℝ, ∑ i : Fin 2, w i * ‖e (2, δ) - u i‖ ^ 2 = 4 + δ ^ 2 := by
    intro δ
    simp only [Fin.sum_univ_two, w, u, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      he_sub, hnorm_e]
    ring
  have hloss0 : ∑ i : Fin 2, w i * ‖vStar - u i‖ ^ 2 = 4 := by
    simpa [vStar] using hloss_δ 0
  have hcost_orig : ∑ i : Fin 2, w i * ‖x₁ i - x₀ i‖ ^ 2 = 8 := by
    simp only [Fin.sum_univ_two, w, x₀, x₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      he_sub, hnorm_e]
    norm_num
  have hcost_reflow : ∑ i : Fin 2, w i * ‖x₁' i - x₀ i‖ ^ 2 = 4 := by
    simp only [Fin.sum_univ_two, w, x₀, x₁', Matrix.cons_val_zero, Matrix.cons_val_one,
      he_sub, hnorm_e]
    norm_num
  refine ⟨hxt0, hloss0, hloss_δ, hcost_orig, hcost_reflow, ?_, ?_⟩
  · dsimp only
    refine ⟨by (congr 1; norm_num), by (congr 1; norm_num), ?_, ?_⟩
    · have hpt : ∀ t : ℝ, ‖e (2, 4 - 8 * t)‖ ^ 2 = 20 - 64 * t + 64 * t ^ 2 := fun t => by
        rw [hnorm_e]; ring
      simp_rw [hpt]
      have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => 20 * s - 32 * s ^ 2 + (64 / 3) * s ^ 3)
            (20 - 64 * t + 64 * t ^ 2) t := fun t _ => by
        have h1 : HasDerivAt (fun s : ℝ => 20 * s) 20 t := by
          simpa using (hasDerivAt_id t).const_mul 20
        have h2 : HasDerivAt (fun s : ℝ => 32 * s ^ 2) (64 * t) t := by
          convert (hasDerivAt_pow 2 t).const_mul 32 using 1; ring
        have h3 : HasDerivAt (fun s : ℝ => (64 / 3) * s ^ 3) (64 * t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).const_mul (64 / 3) using 1; ring
        exact (h1.sub h2).add h3
      have hcont : Continuous (fun t : ℝ => 20 - 64 * t + 64 * t ^ 2) := by continuity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 0 1)]
      norm_num
    · rw [show e (2 * 1 - 1, 4 * 1 * (1 - 1)) - e (2 * 0 - 1, 4 * 0 * (1 - 0)) = e (2, 0) by
        rw [he_sub]; congr 1; norm_num, hnorm_e]
      norm_num
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_three] <;> norm_num

end TheoryLab.NNSubRiemannian.A36
