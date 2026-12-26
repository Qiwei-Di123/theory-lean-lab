import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TheoryLab.NNSubRiemannian.A01SoftmaxGeometry

/-!
# D03 (Pillar 5.3): Spherical Feature Alignment (Rayleigh-Oja) & Attention Rank Collapse

Establishes the two canonical global-in-time (`t → ∞`) convergence laws on normalized spheres
and token representations, connecting directly to **`C03`** (RMSNorm radial fiber) and **`A01`**
(QK-Norm positive attention floor):

1. **Exact Global Rayleigh-Oja Spherical Alignment (`oja_spherical_flow_exact_solution` &
   `oja_global_exponential_alignment`)**:
   On the unit sphere `S^{n-1}` (the exact `C03` RMSNorm sphere), the continuous spherical
   gradient flow of the Rayleigh quotient `R(w) = ∑_i λ_i w_i²` is:
   `ẇ_i = (λ_i - R(w)) w_i`.
   - Exact closed-form global solution `w_i(t) = w_i(0) e^{λ_i t} / √(∑_j w_j(0)² e^{2 λ_j t})`;
   - Exact unit-sphere invariance `∑_i w_i(t)² = 1` for all `t : ℝ`;
   - Exact monotonic Rayleigh ascent `d/dt R(w(t)) = 2 ∑_i (λ_i - R(w(t)))² w_i(t)² ≥ 0`
     (twice the spectral variance — zero iff exact eigenvector);
   - **Global Exponential Top-Eigenvector Capture**: whenever `w_{i₀}(0) ≠ 0` and strict spectral
     gap `Δ > 0` (`∀ i ≠ i₀, λ_i + Δ ≤ λ_{i₀}`), for ALL `t ≥ 0`:
     `1 - w_{i₀}(t)² ≤ ((1 - w_{i₀}(0)²) / w_{i₀}(0)²) * e^{-2 Δ t} → 0` as `t → ∞`!

2. **Global Multi-Token Pure-Attention Rank Collapse (`token_consensus_mean_and_variance_ode` &
   `attention_rank_collapse_exponential_bound`)**:
   For `T ≥ 1` token representations `x_1(t), ..., x_T(t)` in ANY real inner product space `E`
   evolving under symmetric value-averaging attention flow `ẋ_i = ∑_j A_{ij}(t) (x_j - x_i)`
   (`A_{ij} = A_{ji} ≥ 0`):
   - **Exact Mean Conservation**: `d/dt tokenMean(x(t)) = 0`;
   - **Exact Dirichlet Energy Dissipation**:
     `d/dt tokenVar(x(t)) = -(1/2) ∑_{i,j} A_{ij}(t) ‖x_i(t) - x_j(t)‖² ≤ 0`;
   - **Exact Pairwise-Variance Identity**: `∑_{i,j} ‖x_i - x_j‖² = 4 T * tokenVar(x)`;
   - **Global Exponential Rank Collapse (Flip Side of `A01` QK-Norm!)**:
     Whenever all off-diagonal attention weights obey a uniform floor `A_{ij}(t) ≥ m > 0`
     (precisely the QK-Norm lower bound proved in **`A01`**!), for ALL `t ≥ 0`:
     `tokenVar(x(t)) ≤ tokenVar(x(0)) * e^{-2 T m t} → 0` as `t → ∞`!
     This rigorously proves why pure attention without residual/MLP repulsion (`A02`/`A03`)
     suffers exponential rank collapse!

3. **Concrete Quantitative Witnesses (`spherical_collapse_d03_witnesses`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Global Rayleigh-Oja Spherical Feature Alignment on `S^{n-1}` -/

/-- Rayleigh quotient `R(w) = ∑_i λ_i w_i²` on `ℝ^n`. -/
def rayleighQ {n : ℕ} (lam w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, lam i * (w i) ^ 2

/-- Normalization denominator `Z(t) = ∑_j w₀(j)² e^{2 λ_j t}` of the exact Rayleigh-Oja flow. -/
noncomputable def ojaZ {n : ℕ} (lam w₀ : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, (w₀ j) ^ 2 * Real.exp (2 * lam j * t)

/-- Exact closed-form global Rayleigh-Oja spherical gradient flow `w_i(t)`. -/
noncomputable def ojaFlow {n : ℕ} (lam w₀ : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  w₀ i * Real.exp (lam i * t) / Real.sqrt (ojaZ lam w₀ t)

lemma ojaZ_pos {n : ℕ} (lam w₀ : Fin n → ℝ) (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) (t : ℝ) :
    0 < ojaZ lam w₀ t := by
  have hne : ∃ j : Fin n, (w₀ j) ^ 2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : ∑ j : Fin n, (w₀ j) ^ 2 = 0 := Finset.sum_eq_zero fun j _ => hall j
    linarith
  rcases hne with ⟨j₀, hj₀⟩
  have hj₀_pos : 0 < (w₀ j₀) ^ 2 * Real.exp (2 * lam j₀ * t) :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj₀)) (Real.exp_pos _)
  have hle : (w₀ j₀) ^ 2 * Real.exp (2 * lam j₀ * t) ≤ ojaZ lam w₀ t :=
    Finset.single_le_sum (f := fun j => (w₀ j) ^ 2 * Real.exp (2 * lam j * t))
      (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ j₀)
  linarith

/-- **D03 Theorem 1a (Exact Global Rayleigh-Oja Spherical Flow & Monotonic Variance Ascent)**:
For any eigenvalues `lam : Fin n → ℝ` and any unit initial vector `∑ j, (w₀ j)² = 1`:
1. `ojaFlow lam w₀ 0 = w₀` and `∑ i, (ojaFlow lam w₀ t i)² = 1` for ALL `t : ℝ`;
2. `HasDerivAt (fun s => ojaFlow lam w₀ s i) ((lam i - R(w(t))) * w_i(t)) t` for ALL `t : ℝ`;
3. `HasDerivAt (fun s => R(w(s))) (2 * ∑ i, (lam i - R(w(t)))² * w_i(t)²) t` (strictly
   nonnegative Rayleigh ascent equal to twice the spectral variance)! -/
theorem oja_spherical_flow_exact_solution {n : ℕ} (lam w₀ : Fin n → ℝ)
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) :
    (∀ i : Fin n, ojaFlow lam w₀ 0 i = w₀ i) ∧
    (∀ t : ℝ, ∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2 = 1) ∧
    (∀ t : ℝ, ∀ i : Fin n,
      HasDerivAt (fun s => ojaFlow lam w₀ s i)
        ((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => rayleighQ lam (ojaFlow lam w₀ s))
        (2 * ∑ i : Fin n,
          (lam i - rayleighQ lam (ojaFlow lam w₀ t)) ^ 2 * (ojaFlow lam w₀ t i) ^ 2) t) := by
  have hZpos : ∀ t : ℝ, 0 < ojaZ lam w₀ t := ojaZ_pos lam w₀ hw
  have hZ0 : ojaZ lam w₀ 0 = 1 := by
    unfold ojaZ
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact hw
  have hunit : ∀ t : ℝ, ∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2 = 1 := fun t => by
    have hZ := hZpos t
    unfold ojaFlow
    have hterm : ∀ i : Fin n,
        (w₀ i * Real.exp (lam i * t) / Real.sqrt (ojaZ lam w₀ t)) ^ 2 =
          ((w₀ i) ^ 2 * Real.exp (2 * lam i * t)) / ojaZ lam w₀ t := fun i => by
      rw [div_pow, mul_pow, Real.sq_sqrt hZ.le, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (lam i * t) = 2 * lam i * t by push_cast; ring]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hZderiv : ∀ t : ℝ, HasDerivAt (ojaZ lam w₀)
      (2 * ojaZ lam w₀ t * rayleighQ lam (ojaFlow lam w₀ t)) t := fun t => by
    have hZ := hZpos t
    have hsum : HasDerivAt (ojaZ lam w₀)
        (∑ j : Fin n, (w₀ j) ^ 2 * (Real.exp (2 * lam j * t) * (2 * lam j))) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => by
        have hlin : HasDerivAt (fun s => 2 * lam j * s) (2 * lam j) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * lam j)
        exact hlin.exp.const_mul ((w₀ j) ^ 2)
    convert hsum using 1
    unfold rayleighQ ojaFlow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : (w₀ j * Real.exp (lam j * t) / Real.sqrt (ojaZ lam w₀ t)) ^ 2 =
        (w₀ j) ^ 2 * Real.exp (2 * lam j * t) / ojaZ lam w₀ t := by
      rw [div_pow, mul_pow, Real.sq_sqrt hZ.le, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (lam j * t) = 2 * lam j * t by push_cast; ring]
    rw [hsq]
    field_simp [hZ.ne']
  have hode : ∀ t : ℝ, ∀ i : Fin n,
      HasDerivAt (fun s => ojaFlow lam w₀ s i)
        ((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i) t := fun t i => by
    have hZ := hZpos t
    have hsqZ : 0 < Real.sqrt (ojaZ lam w₀ t) := Real.sqrt_pos.mpr hZ
    have hnum : HasDerivAt (fun s => w₀ i * Real.exp (lam i * s))
        (w₀ i * (Real.exp (lam i * t) * lam i)) t := by
      have hlin : HasDerivAt (fun s => lam i * s) (lam i) t := by
        simpa using (hasDerivAt_id t).const_mul (lam i)
      exact hlin.exp.const_mul (w₀ i)
    have hden : HasDerivAt (fun s => Real.sqrt (ojaZ lam w₀ s))
        (2 * ojaZ lam w₀ t * rayleighQ lam (ojaFlow lam w₀ t) / (2 * Real.sqrt (ojaZ lam w₀ t))) t :=
      (hZderiv t).sqrt hZ.ne'
    have hq := hnum.div hden hsqZ.ne'
    convert hq using 1
    set R := rayleighQ lam (ojaFlow lam w₀ t)
    unfold ojaFlow
    have hsq : Real.sqrt (ojaZ lam w₀ t) ^ 2 = ojaZ lam w₀ t := Real.sq_sqrt hZ.le
    field_simp [hsqZ.ne', hZ.ne']
    rw [hsq]
    ring
  refine ⟨fun i => ?_, hunit, hode, fun t => ?_⟩
  · unfold ojaFlow; rw [hZ0]; simp
  · have hR : HasDerivAt (fun s => rayleighQ lam (ojaFlow lam w₀ s))
        (∑ i : Fin n, lam i *
          (((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i) * ojaFlow lam w₀ t i +
            ojaFlow lam w₀ t i * ((lam i - rayleighQ lam (ojaFlow lam w₀ t)) * ojaFlow lam w₀ t i))) t := by
      unfold rayleighQ
      exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
        have hsq : (fun s => lam i * (ojaFlow lam w₀ s i) ^ 2) =
            (fun s => lam i * (ojaFlow lam w₀ s i * ojaFlow lam w₀ s i)) := by
          ext s; ring
        rw [hsq]
        exact ((hode t i).mul (hode t i)).const_mul (lam i)
    convert hR using 1
    set R := rayleighQ lam (ojaFlow lam w₀ t)
    have hsum1 : ∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2 = 1 := hunit t
    have hsum2 : ∑ i : Fin n, lam i * (ojaFlow lam w₀ t i) ^ 2 = R := rfl
    have hexp : ∑ i : Fin n, (lam i - R) ^ 2 * (ojaFlow lam w₀ t i) ^ 2 =
        (∑ i : Fin n, lam i ^ 2 * (ojaFlow lam w₀ t i) ^ 2) -
        2 * R * (∑ i : Fin n, lam i * (ojaFlow lam w₀ t i) ^ 2) +
        R ^ 2 * (∑ i : Fin n, (ojaFlow lam w₀ t i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrhs : ∑ i : Fin n, lam i *
        (((lam i - R) * ojaFlow lam w₀ t i) * ojaFlow lam w₀ t i +
          ojaFlow lam w₀ t i * ((lam i - R) * ojaFlow lam w₀ t i)) =
        2 * (∑ i : Fin n, lam i ^ 2 * (ojaFlow lam w₀ t i) ^ 2) -
        2 * R * (∑ i : Fin n, lam i * (ojaFlow lam w₀ t i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hrhs, hsum1, hsum2]
    ring

/-- **D03 Theorem 1b (Global Exponential Top-Eigenvector Capture)**:
If `w₀` is a unit vector with nonzero top-mode overlap `w₀ i₀ ≠ 0` and strict spectral gap
`Δ > 0` (`∀ i ≠ i₀, lam i + Δ ≤ lam i₀`), then along the global Rayleigh-Oja spherical flow:
1. For ALL `t ≥ 0`:
   `1 - (ojaFlow lam w₀ t i₀)² ≤ ((1 - (w₀ i₀)²) / (w₀ i₀)²) * e^{-2 Δ t}`;
2. `Tendsto (fun t => (ojaFlow lam w₀ t i₀)²) atTop (𝓝 1)`! -/
theorem oja_global_exponential_alignment {n : ℕ} {lam w₀ : Fin n → ℝ}
    (hw : ∑ j : Fin n, (w₀ j) ^ 2 = 1) {i₀ : Fin n} (hi₀ : w₀ i₀ ≠ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ i : Fin n, i ≠ i₀ → lam i + Δ ≤ lam i₀) :
    (∀ t : ℝ, 0 ≤ t →
      1 - (ojaFlow lam w₀ t i₀) ^ 2 ≤
        ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t)) ∧
    Tendsto (fun t => (ojaFlow lam w₀ t i₀) ^ 2) atTop (𝓝 1) := by
  have hbound : ∀ t : ℝ, 0 ≤ t →
      1 - (ojaFlow lam w₀ t i₀) ^ 2 ≤
        ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t) := by
    intro t ht
    have hZ := ojaZ_pos lam w₀ hw t
    have hwi0_sq : (ojaFlow lam w₀ t i₀) ^ 2 =
        (w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t) / ojaZ lam w₀ t := by
      unfold ojaFlow
      rw [div_pow, mul_pow, Real.sq_sqrt hZ.le, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (lam i₀ * t) = 2 * lam i₀ * t by push_cast; ring]
    let rest : ℝ := ∑ i ∈ Finset.univ.erase i₀, (w₀ i) ^ 2 * Real.exp (2 * lam i * t)
    have hZ_split : ojaZ lam w₀ t = (w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t) + rest := by
      unfold ojaZ
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hrest_nn : 0 ≤ rest :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hD0_pos : 0 < (w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t) :=
      mul_pos (sq_pos_of_ne_zero hi₀) (Real.exp_pos _)
    have h1m : 1 - (ojaFlow lam w₀ t i₀) ^ 2 = rest / ojaZ lam w₀ t := by
      rw [hwi0_sq, one_sub_div hZ.ne', hZ_split]; ring
    have hle_div : rest / ojaZ lam w₀ t ≤ rest / ((w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t)) := by
      exact div_le_div_of_nonneg_left hrest_nn hD0_pos (by linarith)
    have hrest_le : rest ≤ (1 - (w₀ i₀) ^ 2) * Real.exp (2 * (lam i₀ - Δ) * t) := by
      have hsum_w : ∑ i ∈ Finset.univ.erase i₀, (w₀ i) ^ 2 = 1 - (w₀ i₀) ^ 2 := by
        have := Finset.add_sum_erase Finset.univ (fun i => (w₀ i) ^ 2) (Finset.mem_univ i₀)
        linarith
      rw [← hsum_w, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hexp_le : Real.exp (2 * lam i * t) ≤ Real.exp (2 * (lam i₀ - Δ) * t) :=
        Real.exp_le_exp.mpr (by nlinarith [hgap i hne])
      exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have hexp_ratio : Real.exp (2 * (lam i₀ - Δ) * t) / Real.exp (2 * lam i₀ * t) =
        Real.exp (-(2 * Δ) * t) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1m]
    calc rest / ojaZ lam w₀ t
        ≤ rest / ((w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t)) := hle_div
      _ ≤ ((1 - (w₀ i₀) ^ 2) * Real.exp (2 * (lam i₀ - Δ) * t)) /
            ((w₀ i₀) ^ 2 * Real.exp (2 * lam i₀ * t)) :=
          div_le_div_of_nonneg_right hrest_le hD0_pos.le
      _ = ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) *
            (Real.exp (2 * (lam i₀ - Δ) * t) / Real.exp (2 * lam i₀ * t)) := by ring
      _ = ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t) := by rw [hexp_ratio]
  refine ⟨hbound, ?_⟩
  have hunit := (oja_spherical_flow_exact_solution lam w₀ hw).2.1
  have hle1 : ∀ t : ℝ, (ojaFlow lam w₀ t i₀) ^ 2 ≤ 1 := fun t => by
    have hle := Finset.single_le_sum (f := fun i => (ojaFlow lam w₀ t i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith [hunit t]
  have hneg_inf : Tendsto (fun t : ℝ => -(2 * Δ) * t) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => (2 * Δ) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have h2 := tendsto_neg_atTop_atBot.comp h1
    exact h2.congr fun t => by dsimp only [Function.comp_apply]; ring
  have hupper0 : Tendsto (fun t : ℝ =>
      ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2) * Real.exp (-(2 * Δ) * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg_inf).const_mul ((1 - (w₀ i₀) ^ 2) / (w₀ i₀) ^ 2)
  have hdiff0 : Tendsto (fun t : ℝ => 1 - (ojaFlow lam w₀ t i₀) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
    · exact Eventually.of_forall fun t => by linarith [hle1 t]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hbound t ht
  have hfinal := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff0
  simpa using hfinal

/-! ### 2. Global Multi-Token Pure-Attention Rank Collapse (Flip Side of `A01` QK-Norm!) -/

/-- Mean token representation `x̄ = (1 / T) ∑_i x_i`. -/
noncomputable def tokenMean {T : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : Fin T → E) : E :=
  ((T : ℝ)⁻¹) • ∑ i : Fin T, x i

/-- Token representation diversity (Dirichlet / variance energy) `V(x) = ½ ∑_i ‖x_i - x̄‖²`. -/
noncomputable def tokenVar {T : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : Fin T → E) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin T, ‖x i - tokenMean x‖ ^ 2

/-- Exact algebraic identity: `∑_{i,j} ‖x_i - x_j‖² = 4 T * tokenVar(x)` for ANY `T ≥ 1`
and ANY real inner product space `E`! -/
theorem pairwise_sq_norm_sum_eq_four_T_var {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin T → E) :
    ∑ i : Fin T, ∑ j : Fin T, ‖x i - x j‖ ^ 2 = 4 * (T : ℝ) * tokenVar x := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  set μ := tokenMean x
  have hsum_centered : ∑ i : Fin T, (x i - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ, tokenMean]
    rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul, sub_self]
  have hexpand : ∀ i j : Fin T, ‖x i - x j‖ ^ 2 =
      ‖x i - μ‖ ^ 2 - 2 * inner ℝ (x i - μ) (x j - μ) + ‖x j - μ‖ ^ 2 := fun i j => by
    have hsub : x i - x j = (x i - μ) - (x j - μ) := by abel
    rw [hsub, norm_sub_sq_real]
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcross : ∑ i : Fin T, ∑ j : Fin T, 2 * inner ℝ (x i - μ) (x j - μ) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, ← inner_sum, hsum_centered, inner_zero_right, mul_zero]
  rw [hcross, sub_zero]
  have h1 : ∑ i : Fin T, ∑ _j : Fin T, ‖x i - μ‖ ^ 2 = (T : ℝ) * ∑ i : Fin T, ‖x i - μ‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h2 : ∑ _i : Fin T, ∑ j : Fin T, ‖x j - μ‖ ^ 2 = (T : ℝ) * ∑ j : Fin T, ‖x j - μ‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2]
  unfold tokenVar
  ring

/-- **D03 Theorem 2a (Token Consensus / Value-Averaging Attention Mean Conservation & Variance ODE)**:
For `T ≥ 1` tokens in ANY real inner product space `E` following symmetric attention/Laplacian flow
`ẋ_i = ∑_j A_{ij}(t) (x_j - x_i)` (`A_{ij} = A_{ji}`):
1. **Exact Mean Conservation**: `HasDerivAt (fun s => tokenMean (x s)) 0 t`;
2. **Exact Variance Dissipation**:
   `HasDerivAt (fun s => tokenVar (x s)) (-(1 / 2) * ∑_{i,j} A_{ij}(t) * ‖x_i(t) - x_j(t)‖²) t`! -/
theorem token_consensus_mean_and_variance_ode {T : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {t : ℝ}
    (hsym : ∀ i j : Fin T, A t i j = A t j i)
    (hode : ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    HasDerivAt (fun s => tokenMean (x s)) 0 t ∧
    HasDerivAt (fun s => tokenVar (x s))
      (-(1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) t := by
  have hsum_v : ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) = 0 := by
    have hswap : ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) =
        -(∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)) := by
      calc ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)
          = ∑ j : Fin T, ∑ i : Fin T, A t i j • (x t j - x t i) := Finset.sum_comm
        _ = ∑ j : Fin T, ∑ i : Fin T, -(A t j i • (x t i - x t j)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsym i j, ← smul_neg, neg_sub]
        _ = -(∑ j : Fin T, ∑ i : Fin T, A t j i • (x t i - x t j)) := by
            simp only [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • ∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i) = 0 := by
      rw [two_smul]
      nth_rw 2 [hswap]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hmean : HasDerivAt (fun s => tokenMean (x s)) 0 t := by
    unfold tokenMean
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hode i
    have hsmul := hsum.const_smul ((T : ℝ)⁻¹)
    rw [hsum_v, smul_zero] at hsmul
    exact hsmul
  refine ⟨hmean, ?_⟩
  have hvar : HasDerivAt (fun s => tokenVar (x s))
      ((1 / 2 : ℝ) * ∑ i : Fin T,
        (2 * inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)))) t := by
    unfold tokenVar
    have hsum : HasDerivAt (fun s => ∑ i : Fin T, ‖x s i - tokenMean (x s)‖ ^ 2)
        (∑ i : Fin T,
          (inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)) +
            inner ℝ (∑ j : Fin T, A t i j • (x t j - x t i)) (x t i - tokenMean (x t)))) t := by
      refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
      have hdiff : HasDerivAt (fun s => x s i - tokenMean (x s))
          (∑ j : Fin T, A t i j • (x t j - x t i)) t := by
        simpa using (hode i).sub hmean
      have hinner := hdiff.inner ℝ hdiff
      have hfun : (fun s => inner ℝ (x s i - tokenMean (x s)) (x s i - tokenMean (x s))) =
          (fun s => ‖x s i - tokenMean (x s)‖ ^ 2) := by
        ext s; exact real_inner_self_eq_norm_sq _
      rw [hfun] at hinner
      exact hinner
    have hmul := hsum.const_mul (1 / 2 : ℝ)
    convert hmul using 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (∑ j : Fin T, A t i j • (x t j - x t i)) (x t i - tokenMean (x t))]
    ring
  convert hvar using 1
  have hdrop_mean : ∑ i : Fin T,
      inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)) =
      ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i) := by
    have h1 : ∑ i : Fin T,
        inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)) =
        (∑ i : Fin T, inner ℝ (x t i) (∑ j : Fin T, A t i j • (x t j - x t i))) -
        inner ℝ (tokenMean (x t)) (∑ i : Fin T, ∑ j : Fin T, A t i j • (x t j - x t i)) := by
      rw [inner_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => inner_sub_left _ _ _
    rw [h1, hsum_v, inner_zero_right, sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _
  have hsym_id : 2 * (∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i)) =
      -(∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) := by
    have hswap : ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i) =
        ∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t j) (x t i - x t j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
    have hadd : (∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t i) (x t j - x t i)) +
        (∑ i : Fin T, ∑ j : Fin T, A t i j * inner ℝ (x t j) (x t i - x t j)) =
        -(∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ‖x t i - x t j‖ ^ 2 = inner ℝ (x t i - x t j) (x t i - x t j) :=
        (real_inner_self_eq_norm_sq _).symm
      have hneg : inner ℝ (x t i) (x t j - x t i) = -inner ℝ (x t i) (x t i - x t j) := by
        rw [← inner_neg_right, neg_sub]
      rw [hsq, inner_sub_left, hneg]
      ring
    linarith
  have h2sum : (1 / 2 : ℝ) * ∑ i : Fin T,
      2 * inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)) =
      ∑ i : Fin T, inner ℝ (x t i - tokenMean (x t)) (∑ j : Fin T, A t i j • (x t j - x t i)) := by
    rw [← Finset.mul_sum]; ring
  rw [h2sum, hdrop_mean]
  linarith

/-- **D03 Theorem 2b (Global Exponential Pure-Attention Rank Collapse — Flip Side of `A01`)**:
Whenever symmetric value-averaging attention weights satisfy a uniform positive floor
`m ≤ A t i j` for all `i ≠ j` and all `t ≥ 0` (`m > 0`, as guaranteed by `A01`'s QK-Norm
temperature lock!), token representation diversity decays exponentially to zero:
1. For ALL `t ≥ 0`: `tokenVar (x t) ≤ tokenVar (x 0) * e^{-(2 T m) t}`;
2. `Tendsto (fun t => tokenVar (x t)) atTop (𝓝 0)`! -/
theorem attention_rank_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℝ → Fin T → E} {A : ℝ → Fin T → Fin T → ℝ} {m : ℝ} (hm : 0 < m)
    (hsym : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, A t i j = A t j i)
    (hfloor : ∀ t : ℝ, 0 ≤ t → ∀ i j : Fin T, i ≠ j → m ≤ A t i j)
    (hode : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin T,
      HasDerivAt (fun s => x s i) (∑ j : Fin T, A t i j • (x t j - x t i)) t) :
    (∀ t : ℝ, 0 ≤ t → tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (-(2 * (T : ℝ) * m) * t)) ∧
    Tendsto (fun t => tokenVar (x t)) atTop (𝓝 0) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hrate : 0 < 2 * (T : ℝ) * m := by positivity
  let g : ℝ → ℝ := fun s => Real.exp (2 * (T : ℝ) * m * s) * tokenVar (x s)
  have hg_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g
        (Real.exp (2 * (T : ℝ) * m * t) *
          (2 * (T : ℝ) * m * tokenVar (x t) -
            (1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2)) t := by
    intro t ht
    have hV := (token_consensus_mean_and_variance_ode (hsym t ht) (hode t ht)).2
    have hexp : HasDerivAt (fun s => Real.exp (2 * (T : ℝ) * m * s))
        (Real.exp (2 * (T : ℝ) * m * t) * (2 * (T : ℝ) * m)) t := by
      have hlin : HasDerivAt (fun s => 2 * (T : ℝ) * m * s) (2 * (T : ℝ) * m) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * (T : ℝ) * m)
      exact hlin.exp
    have hmul := hexp.mul hV
    convert hmul using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hg_deriv t ht0).deriv]
      have hsum_ge : m * (4 * (T : ℝ) * tokenVar (x t)) ≤
          ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 := by
        rw [← pairwise_sq_norm_sum_eq_four_T_var hT (x t), Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · exact mul_le_mul_of_nonneg_right (hfloor t ht0 i j hij) (sq_nonneg _)
      have hnonpos : 2 * (T : ℝ) * m * tokenVar (x t) -
          (1 / 2 : ℝ) * ∑ i : Fin T, ∑ j : Fin T, A t i j * ‖x t i - x t j‖ ^ 2 ≤ 0 := by
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnonpos
  have hbound : ∀ t : ℝ, 0 ≤ t →
      tokenVar (x t) ≤ tokenVar (x 0) * Real.exp (-(2 * (T : ℝ) * m) * t) := by
    intro t ht
    have hgt : g t ≤ g 0 := hg_anti Set.left_mem_Ici ht ht
    dsimp only [g] at hgt
    rw [mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (2 * (T : ℝ) * m * t) := Real.exp_pos _
    have hinv : Real.exp (-(2 * (T : ℝ) * m) * t) = (Real.exp (2 * (T : ℝ) * m * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hexp_pos]
    linarith
  refine ⟨hbound, ?_⟩
  have hneg_inf : Tendsto (fun t : ℝ => -(2 * (T : ℝ) * m) * t) atTop atBot := by
    have h1 : Tendsto (fun t : ℝ => (2 * (T : ℝ) * m) * t) atTop atTop :=
      tendsto_id.const_mul_atTop hrate
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun t => by
      dsimp only [Function.comp_apply]; ring
  have hupper0 : Tendsto (fun t : ℝ => tokenVar (x 0) * Real.exp (-(2 * (T : ℝ) * m) * t))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hneg_inf).const_mul (tokenVar (x 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper0 ?_ ?_
  · exact Eventually.of_forall fun t =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hbound t ht

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **D03 Concrete Witnesses**:
1. 2D Rayleigh-Oja flow (`λ = (3, 1)`, gap `Δ = 2`, `w₀ = (3/5, 4/5)`): initial misalignment
   `1 - w₀(0)² = 16/25`, exact exponential capture bound `1 - w₀(t)² ≤ (16/9) e^{-4 t}`;
2. 2-token scalar attention collapse (`T = 2`, `x₀ = (1, -1)`): `tokenMean = 0`, `tokenVar = 1`,
   exact pairwise sum `‖1 - (-1)‖² + ‖(-1) - 1‖² = 8 = 4 * 2 * 1`! -/
theorem spherical_collapse_d03_witnesses :
    (let lam : Fin 2 → ℝ := ![3, 1]
     let w₀ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
     (∑ j : Fin 2, (w₀ j) ^ 2 = 1) ∧
     ∀ t : ℝ, 0 ≤ t → 1 - (ojaFlow lam w₀ t 0) ^ 2 ≤ (16 / 9 : ℝ) * Real.exp (-4 * t)) ∧
    (let x₀ : Fin 2 → ℝ := ![1, -1]
     tokenMean x₀ = 0 ∧ tokenVar x₀ = 1 ∧
     ∑ i : Fin 2, ∑ j : Fin 2, ‖x₀ i - x₀ j‖ ^ 2 = 8) := by
  constructor
  · intro lam w₀
    have hw : ∑ j : Fin 2, (w₀ j) ^ 2 = 1 := by
      simp [w₀, Fin.sum_univ_two]; norm_num
    refine ⟨hw, fun t ht => ?_⟩
    have h := (oja_global_exponential_alignment (lam := lam) hw (i₀ := 0) (by simp [w₀])
      (Δ := 2) (by norm_num) (fun i hi => by
        fin_cases i
        · exact absurd rfl hi
        · simp [lam]; norm_num)).1 t ht
    have hcoef : (1 - (w₀ 0) ^ 2) / (w₀ 0) ^ 2 = 16 / 9 := by simp [w₀]; norm_num
    rw [hcoef] at h
    simpa [show -(2 * (2 : ℝ)) = -4 by norm_num] using h
  · intro x₀
    have hm : tokenMean x₀ = 0 := by
      unfold tokenMean; simp [x₀, Fin.sum_univ_two]
    have hv : tokenVar x₀ = 1 := by
      unfold tokenVar; rw [hm]; simp [x₀, Fin.sum_univ_two]; norm_num
    have hpair := pairwise_sq_norm_sum_eq_four_T_var (T := 2) (by norm_num) x₀
    rw [hv] at hpair
    exact ⟨hm, hv, by norm_num at hpair ⊢; exact hpair⟩

end TheoryLab.NNSubRiemannian
