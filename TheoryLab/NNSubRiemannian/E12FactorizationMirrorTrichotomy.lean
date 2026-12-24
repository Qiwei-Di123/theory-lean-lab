import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C06MirrorHessian
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E06PoincareHessian

/-!
# E12: Factorization Mirror-Descent Trichotomy — Diagonal KL / Arcsinh / Tsallis vs. `SPD(2)` Bures-Wasserstein Obstruction

Completes `FRAMEWORK.md` Claims 3 & 4 by applying **C06**, **E05**, and **E06** to the exact
matrix-factorization trichotomy (`L = 2` and arbitrary depth `L ≥ 3`):

1. **General Separable Potential Lemma & Exact Diagonal Mirror Potentials**:
   - `separable_potential_hessian_eq`: for `ψ(z) = ∑ i, φ_i(z_i)` with `C²` components `φ_i`,
     `⟪e_j, D(∇ψ)(z) e_i⟫ = δ_{ij} φ_i''(z_i)` (and `ContDiffAt ℝ 3` when each `φ_i` is `C³`,
     hence Codazzi-flat via `hessian_satisfies_codazzi`).
   - **`L = 2` Balanced KL Potential** (`klScalar x = (1/2) x (log x - 1)`, `x > 0`):
     `ψ_KL''(p_i) = 1 / (2 p_i) = (K_0(p)⁻¹)_{ii}`.
   - **`L = 2` Unbalanced Arcsinh / Kernel-to-Rich Potential**
     (`arcsinhScalar c x = (1/2) x log(2x + √(4x² + c²)) - (1/4) √(4x² + c²)`, `c > 0`):
     globally `C³` and strictly convex on all of `ℝ^d` with `ψ_c''(p_i) = 1 / √(4 p_i² + c_i²)`.
   - **`L ≥ 3` Balanced Tsallis / Power-Law Potential**
     (`tsallisScalar L x = -(L / (2(L - 2))) x^{2/L}`, `x > 0`):
     `ψ_L''(p_i) = 1 / (L p_i^{2 - 2/L}) = (K_L(p)⁻¹)_{ii}`, matching `E05.deep_scalar_balanced_ntk`!
2. **Diagonal Linear Network Geometry & Exact Mirror-Descent ODE**:
   - `diag2Net` on `ℝ^d × ℝ^d → ℝ^d`: exact conservation of `c_i = u_i² - v_i²`, exact NTK
     `K_θ^{(2)}(e_r, e_s) = δ_{rs}(u_r² + v_r²) = δ_{rs} √(4 p_r² + c_r²)`, **identically vanishing
     Lie bracket** `[X_a, X_b] = 0` (even when unbalanced `c_i ≠ 0`!), and exact mirror-descent
     evolution `d/dt (∇ψ(p(t)))_i = a_i(t)` for both balanced KL and unbalanced arcsinh flows
     (plus `L`-layer balanced Tsallis mirror-descent ODE `diagL_balanced_tsallis_mirror_descent`).
3. **`SPD(2)` Bures-Wasserstein Metric, `E05` Bridge & Exact Codazzi Obstruction**:
   - Orthonormal Frobenius isometry `sym2Mat : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℝ`,
     `0 ↔ E₀₀, 1 ↔ E₁₁, 2 ↔ (E₀₁ + E₁₀)/√2`.
   - Exact Bures-Wasserstein NTK `bwK z = ![![2 z₀, 0, z₂], ![0, 2 z₁, z₂], ![z₂, z₂, z₀ + z₁]]`,
     matching `⟨U, P V + V P⟩_F` and `E05.deepNTK2` at balanced `W = ![S, S]` (`Sᵀ = S, S² = P`).
   - Exact closed-form two-sided inverse `bwG z = (bwK z)⁻¹` on the entire open cone `isSPD2`.
   - Exact Codazzi difference at every diagonal `y = (a, b, 0)` (`a > 0, b > 0`):
     `∂₂ g₂₀ - ∂₀ g₂₂ = (a - b) / (2 a (a + b)²)`,
     which vanishes for **all 27 index triples** at every scalar point `a = b` (`bwG_codazzi_scalar_all_zero`),
     and is strictly nonzero for every non-scalar `a ≠ b`!
   - Deduces `bures_wasserstein_no_local_hessian_potential` (no local `C³` potential `ψ` near any
     non-scalar `diag(a, b)`) and `bures_wasserstein_horizProj_lieBracket_ne_zero` (for any closed
     `C²` realization `Φ` with `ntk2 = bwK ∘ Φ`, `P_H[X_{e_j}, X_{e_k}] ≠ 0` by `C06`).
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. General Separable Potential Lemma & KL / Arcsinh / Tsallis Mirror Potentials -/

private def coordProj {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma coordProj_apply {d : ℕ} (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    coordProj i z = z i := rfl

private lemma coordProj_stdE {d : ℕ} (i j : Fin d) :
    coordProj i (stdE j) = if i = j then (1 : ℝ) else 0 := by
  simp [coordProj_apply, stdE]

private lemma contDiffAt_sum_fin {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {x : E} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contDiffAt_const
  | @insert a t ha ih =>
      have heq : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Separable potential `ψ(z) = ∑ i, φ_i(z_i)` is `C³` whenever each 1D component `φ_i` is `C³`. -/
lemma separable_potential_contDiffAt {d : ℕ}
    (φ : Fin d → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (hφ : ∀ i : Fin d, ContDiffAt ℝ 3 (φ i) (z i)) :
    ContDiffAt ℝ 3 (fun y : EuclideanSpace ℝ (Fin d) => ∑ i : Fin d, φ i (y i)) z :=
  contDiffAt_sum_fin Finset.univ fun i _ =>
    (hφ i).comp z (coordProj i).contDiff.contDiffAt

/-- Exact diagonal Hessian of a separable potential `ψ(z) = ∑ i, φ_i(z_i)`:
`⟪e_j, D(∇ψ)(z) e_i⟫ = δ_{ij} φ_i''(z_i)`. -/
theorem separable_potential_hessian_eq {d : ℕ}
    (φ φ' φ'' : Fin d → ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d))
    (hφ : ∀ i : Fin d, ∀ᶠ x in nhds (z i), HasDerivAt (φ i) (φ' i x) x)
    (hφ' : ∀ i : Fin d, HasDerivAt (φ' i) (φ'' i (z i)) (z i))
    (i j : Fin d) :
    inner ℝ (stdE j)
        (fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin d) => ∑ k : Fin d, φ k (y k))) z
          (stdE i)) =
      if i = j then φ'' i (z i) else 0 := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, φ k (y k)
  have hgrad_ev : gradient ψ =ᶠ[nhds z] fun y => ∑ k : Fin d, φ' k (y k) • stdE k := by
    have hall : ∀ᶠ y in nhds z, ∀ k : Fin d, HasDerivAt (φ k) (φ' k (y k)) (y k) :=
      Filter.eventually_all.mpr fun k =>
        (coordProj k).continuous.continuousAt.eventually (hφ k)
    refine hall.mono fun y hy => ?_
    have hf : HasFDerivAt ψ (∑ k : Fin d, φ' k (y k) • coordProj k) y := by
      have hs : HasFDerivAt (∑ k : Fin d, fun w : EuclideanSpace ℝ (Fin d) => φ k (w k))
          (∑ k : Fin d, φ' k (y k) • coordProj k) y :=
        HasFDerivAt.sum (u := Finset.univ) fun k _ =>
          (hy k).comp_hasFDerivAt y (coordProj k).hasFDerivAt
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        simp [ψ, Finset.sum_apply])
    have hg : HasGradientAt ψ (∑ k : Fin d, φ' k (y k) • stdE k) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hf using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, coordProj_apply,
        sum_inner, real_inner_smul_left, inner_stdE_left]
    exact hg.gradient
  have hfd_sum :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ∑ k : Fin d, φ' k (y k) • stdE k)
        (∑ k : Fin d, (φ'' k (z k) • coordProj k).smulRight (stdE k)) z := by
    have hs : HasFDerivAt (∑ k : Fin d, fun y : EuclideanSpace ℝ (Fin d) => φ' k (y k) • stdE k)
        (∑ k : Fin d, (φ'' k (z k) • coordProj k).smulRight (stdE k)) z :=
      HasFDerivAt.sum (u := Finset.univ) fun k _ =>
        ((hφ' k).comp_hasFDerivAt z (coordProj k).hasFDerivAt).smul_const (stdE k)
    exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp [Finset.sum_apply])
  rw [hgrad_ev.fderiv_eq, hfd_sum.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, coordProj_stdE, inner_sum,
    real_inner_smul_right]
  have hinner_e : ∀ k : Fin d, inner ℝ (stdE j) (stdE k) = if j = k then (1 : ℝ) else 0 := by
    intro k
    rw [inner_stdE_left]
    simp [stdE, eq_comm]
  simp_rw [hinner_e]
  rw [Finset.sum_eq_single i]
  · simp [eq_comm]
  · intro k _ hki
    simp [hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **1a. `L = 2` Balanced KL / Negative-Entropy Potential**:
`ψ_KL(z) = ∑_i (1/2) z_i (log z_i - 1)` on `{z | ∀ i, 0 < z_i}` is `C³` and has exact Hessian
`∇² ψ_KL(z) = diag(1 / (2 z_i)) = (diag(2 z_i))⁻¹`, hence satisfies Codazzi flatness everywhere. -/
noncomputable def klScalar (x : ℝ) : ℝ := (1 / 2) * x * (Real.log x - 1)
noncomputable def klScalar' (x : ℝ) : ℝ := (1 / 2) * Real.log x
noncomputable def klScalar'' (x : ℝ) : ℝ := (2 * x)⁻¹

lemma hasDerivAt_klScalar {x : ℝ} (hx : 0 < x) : HasDerivAt klScalar (klScalar' x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * t) (1 / 2) x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.log t - 1) x⁻¹ x := by
    simpa only [sub_zero] using (Real.hasDerivAt_log hx0).sub (hasDerivAt_const x (1 : ℝ))
  have hm := h1.mul h2
  convert hm using 1
  unfold klScalar'
  field_simp [hx0]
  ring

lemma hasDerivAt_klScalar' {x : ℝ} (hx : 0 < x) : HasDerivAt klScalar' (klScalar'' x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have h := (Real.hasDerivAt_log hx0).const_mul (1 / 2 : ℝ)
  convert h using 1
  unfold klScalar''
  field_simp [hx0]

lemma contDiffAt_klScalar {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 3 klScalar x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hlog : ContDiffAt ℝ 3 Real.log x := Real.contDiffAt_log.mpr hx0
  exact (contDiffAt_const.mul contDiffAt_id).mul (hlog.sub contDiffAt_const)

theorem klPotential_hessian_and_codazzi {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i : Fin d, 0 < z i) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, klScalar (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then (2 * z i)⁻¹ else 0) ∧
    (∀ a b c : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c) = fderiv ℝ (fun y => g y a c) z (stdE b)) := by
  intro ψ g
  have hC3 : ContDiffAt ℝ 3 ψ z := separable_potential_contDiffAt (fun _ => klScalar) z fun i =>
    contDiffAt_klScalar (hz i)
  have hH : ∀ i j : Fin d, g z i j = if i = j then (2 * z i)⁻¹ else 0 := fun i j =>
    separable_potential_hessian_eq (fun _ => klScalar) (fun _ => klScalar') (fun _ => klScalar'') z
      (fun k => Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hz k)) fun x hx =>
        hasDerivAt_klScalar hx)
      (fun k => hasDerivAt_klScalar' (hz k)) i j
  exact ⟨hC3, hH, fun a b c => hessian_satisfies_codazzi hC3 a b c⟩

/-- **1b. `L = 2` Unbalanced Arcsinh / Kernel-to-Rich Potential**:
For any imbalance magnitudes `c_i > 0`,
`ψ_c(z) = ∑_i ((1/2) z_i log(2 z_i + √(4 z_i² + c_i²)) - (1/4) √(4 z_i² + c_i²))`
is globally `C³` and strictly convex on **all** of `ℝ^d` with exact Hessian
`∇² ψ_c(z) = diag(1 / √(4 z_i² + c_i²)) = (diag(√(4 z_i² + c_i²)))⁻¹`.
Interpolates smoothly between `L₂` ridge (`|z_i| ≪ c_i`, `ψ_c'' ≈ 1/c_i`) and KL entropy
(`|z_i| ≫ c_i`, `ψ_c'' ≈ 1/(2|z_i|)`). -/
noncomputable def arcsinhScalar (c x : ℝ) : ℝ :=
  (1 / 2) * x * Real.log (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) -
    (1 / 4) * Real.sqrt (4 * x ^ 2 + c ^ 2)

noncomputable def arcsinhScalar' (c x : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2))

noncomputable def arcsinhScalar'' (c x : ℝ) : ℝ :=
  (Real.sqrt (4 * x ^ 2 + c ^ 2))⁻¹

private lemma four_sq_add_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < 4 * x ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg x, sq_pos_of_pos hc]

private lemma two_x_add_sqrt_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < 2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2) := by
  have hsq : (2 * x) ^ 2 < 4 * x ^ 2 + c ^ 2 := by nlinarith [sq_pos_of_pos hc]
  have hlt : |2 * x| < Real.sqrt (4 * x ^ 2 + c ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith [neg_abs_le (2 * x)]

private lemma hasDerivAt_sqrt_quad {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (4 * t ^ 2 + c ^ 2))
      (4 * x / Real.sqrt (4 * x ^ 2 + c ^ 2)) x := by
  have hp : 4 * x ^ 2 + c ^ 2 ≠ 0 := ne_of_gt (four_sq_add_pos hc x)
  have hq : HasDerivAt (fun t : ℝ => 4 * t ^ 2 + c ^ 2) (8 * x) x := by
    have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 x
    have h := (hpow.const_mul (4 : ℝ)).add (hasDerivAt_const x (c ^ 2))
    convert h using 1
    ring
  have hs := hq.sqrt hp
  convert hs using 1
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (four_sq_add_pos hc x))]
  ring

lemma hasDerivAt_arcsinhScalar' {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (arcsinhScalar' c) (arcsinhScalar'' c x) x := by
  have hrad := four_sq_add_pos hc x
  have hsqrt_pos : 0 < Real.sqrt (4 * x ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hrad
  have harg_pos : 0 < 2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2) := two_x_add_sqrt_pos hc x
  have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
  have harg : HasDerivAt (fun t : ℝ => 2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2))
      (2 + 4 * x / Real.sqrt (4 * x ^ 2 + c ^ 2)) x :=
    hlin.add (hasDerivAt_sqrt_quad hc x)
  have hlog := harg.log (ne_of_gt harg_pos)
  refine (hlog.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  unfold arcsinhScalar''
  field_simp [ne_of_gt hsqrt_pos, ne_of_gt harg_pos]
  ring

lemma hasDerivAt_arcsinhScalar {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (arcsinhScalar c) (arcsinhScalar' c x) x := by
  have hrad := four_sq_add_pos hc x
  have hsqrt_pos : 0 < Real.sqrt (4 * x ^ 2 + c ^ 2) := Real.sqrt_pos.mpr hrad
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * t) (1 / 2) x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have hlog : HasDerivAt (fun t : ℝ => Real.log (2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2)))
      (2 * arcsinhScalar'' c x) x := by
    have h := (hasDerivAt_arcsinhScalar' hc x).const_mul (2 : ℝ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      unfold arcsinhScalar'; ring)
  have hprod : HasDerivAt
      (fun t : ℝ => (1 / 2) * t * Real.log (2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2)))
      ((1 / 2) * Real.log (2 * x + Real.sqrt (4 * x ^ 2 + c ^ 2)) +
        (1 / 2) * x * (2 * arcsinhScalar'' c x)) x :=
    h1.mul hlog
  have hsub := hprod.sub ((hasDerivAt_sqrt_quad hc x).const_mul (1 / 4 : ℝ))
  refine hsub.congr_deriv ?_
  unfold arcsinhScalar' arcsinhScalar''
  field_simp [ne_of_gt hsqrt_pos]
  ring

lemma contDiffAt_arcsinhScalar {c : ℝ} (hc : 0 < c) (x : ℝ) :
    ContDiffAt ℝ 3 (arcsinhScalar c) x := by
  have hquad : ContDiffAt ℝ 3 (fun t : ℝ => 4 * t ^ 2 + c ^ 2) x :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).add contDiffAt_const
  have hsqrt : ContDiffAt ℝ 3 (fun t : ℝ => Real.sqrt (4 * t ^ 2 + c ^ 2)) x :=
    hquad.sqrt (ne_of_gt (four_sq_add_pos hc x))
  have harg : ContDiffAt ℝ 3 (fun t : ℝ => 2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2)) x :=
    (contDiffAt_const.mul contDiffAt_id).add hsqrt
  have hlog : ContDiffAt ℝ 3 (fun t : ℝ => Real.log (2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2))) x := by
    exact (Real.contDiffAt_log.mpr (ne_of_gt (two_x_add_sqrt_pos hc x))).comp (f := fun t : ℝ =>
      2 * t + Real.sqrt (4 * t ^ 2 + c ^ 2)) x harg
  exact ((contDiffAt_const.mul contDiffAt_id).mul hlog).sub (contDiffAt_const.mul hsqrt)

theorem arcsinhPotential_hessian_and_codazzi {d : ℕ}
    (c : Fin d → ℝ) (hc : ∀ i : Fin d, 0 < c i) (z : EuclideanSpace ℝ (Fin d)) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, arcsinhScalar (c k) (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then (Real.sqrt (4 * z i ^ 2 + c i ^ 2))⁻¹ else 0) ∧
    (∀ a b c' : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c') = fderiv ℝ (fun y => g y a c') z (stdE b)) := by
  intro ψ g
  have hC3 : ContDiffAt ℝ 3 ψ z :=
    separable_potential_contDiffAt (fun k => arcsinhScalar (c k)) z fun k =>
      contDiffAt_arcsinhScalar (hc k) (z k)
  have hH : ∀ i j : Fin d,
      g z i j = if i = j then (Real.sqrt (4 * z i ^ 2 + c i ^ 2))⁻¹ else 0 := fun i j =>
    separable_potential_hessian_eq
      (fun k => arcsinhScalar (c k)) (fun k => arcsinhScalar' (c k))
      (fun k => arcsinhScalar'' (c k)) z
      (fun k => Filter.Eventually.of_forall fun x => hasDerivAt_arcsinhScalar (hc k) x)
      (fun k => hasDerivAt_arcsinhScalar' (hc k) (z k)) i j
  exact ⟨hC3, hH, fun a b c' => hessian_satisfies_codazzi hC3 a b c'⟩

/-- **1c. `L ≥ 3` Balanced Tsallis / Power-Law Mirror Potential**:
For any integer depth `L ≥ 3`,
`ψ_L(z) = ∑_i -(L / (2(L - 2))) z_i^{2/L}` on `{z | ∀ i, 0 < z_i}` is `C³` and has exact Hessian
`∇² ψ_L(z) = diag((L z_i^{2 - 2/L})⁻¹)`, matching `E05.deep_scalar_balanced_ntk`! -/
noncomputable def tsallisScalar (L : ℕ) (x : ℝ) : ℝ :=
  -((L : ℝ) / (2 * ((L : ℝ) - 2))) * x ^ (2 / (L : ℝ))

noncomputable def tsallisScalar' (L : ℕ) (x : ℝ) : ℝ :=
  -((L : ℝ) - 2)⁻¹ * x ^ (2 / (L : ℝ) - 1)

noncomputable def tsallisScalar'' (L : ℕ) (x : ℝ) : ℝ :=
  ((L : ℝ) * x ^ (2 - 2 / (L : ℝ)))⁻¹

lemma hasDerivAt_tsallisScalar {L : ℕ} (hL : 3 ≤ L) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tsallisScalar L) (tsallisScalar' L x) x := by
  have hL_gt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 2 < 3) hL)
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have hLm2 : (L : ℝ) - 2 ≠ 0 := by linarith
  have hrp : HasDerivAt (fun t : ℝ => t ^ (2 / (L : ℝ)))
      ((2 / (L : ℝ)) * x ^ (2 / (L : ℝ) - 1)) x :=
    Real.hasDerivAt_rpow_const (p := 2 / (L : ℝ)) (Or.inl (ne_of_gt hx))
  have h := hrp.const_mul (-((L : ℝ) / (2 * ((L : ℝ) - 2))))
  refine h.congr_deriv ?_
  unfold tsallisScalar'
  field_simp [hL0, hLm2]

lemma hasDerivAt_tsallisScalar' {L : ℕ} (hL : 3 ≤ L) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (tsallisScalar' L) (tsallisScalar'' L x) x := by
  have hL_gt2 : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 2 < 3) hL)
  have hL0 : (L : ℝ) ≠ 0 := by linarith
  have hLm2 : (L : ℝ) - 2 ≠ 0 := by linarith
  have hrp : HasDerivAt (fun t : ℝ => t ^ (2 / (L : ℝ) - 1))
      ((2 / (L : ℝ) - 1) * x ^ (2 / (L : ℝ) - 1 - 1)) x :=
    Real.hasDerivAt_rpow_const (p := 2 / (L : ℝ) - 1) (Or.inl (ne_of_gt hx))
  have h := hrp.const_mul (-((L : ℝ) - 2)⁻¹)
  refine h.congr_deriv ?_
  unfold tsallisScalar''
  have hexp : 2 / (L : ℝ) - 1 - 1 = -(2 - 2 / (L : ℝ)) := by ring
  rw [hexp, Real.rpow_neg (le_of_lt hx)]
  field_simp [hL0, hLm2, ne_of_gt (Real.rpow_pos_of_pos hx (2 - 2 / (L : ℝ)))]
  ring

lemma contDiffAt_tsallisScalar {L : ℕ} {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ 3 (tsallisScalar L) x := by
  have hev : (fun t : ℝ => t ^ (2 / (L : ℝ))) =ᶠ[nhds x]
      fun t : ℝ => Real.exp (Real.log t * (2 / (L : ℝ))) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht =>
      Real.rpow_def_of_pos ht _
  have hrpow_exp : ContDiffAt ℝ 3 (fun t : ℝ => Real.exp (Real.log t * (2 / (L : ℝ)))) x :=
    Real.contDiff_exp.contDiffAt.comp (f := fun t : ℝ => Real.log t * (2 / (L : ℝ))) x
      ((Real.contDiffAt_log.mpr (ne_of_gt hx)).mul contDiffAt_const)
  exact contDiffAt_const.mul (hrpow_exp.congr_of_eventuallyEq hev)

theorem tsallisPotential_hessian_and_codazzi {d L : ℕ} (hL : 3 ≤ L)
    (z : EuclideanSpace ℝ (Fin d)) (hz : ∀ i : Fin d, 0 < z i) :
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => ∑ k : Fin d, tsallisScalar L (y k)
    let g : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun y i j => inner ℝ (stdE j) (fderiv ℝ (gradient ψ) y (stdE i))
    ContDiffAt ℝ 3 ψ z ∧
    (∀ i j : Fin d, g z i j = if i = j then ((L : ℝ) * z i ^ (2 - 2 / (L : ℝ)))⁻¹ else 0) ∧
    (∀ a b c : Fin d,
      fderiv ℝ (fun y => g y a b) z (stdE c) = fderiv ℝ (fun y => g y a c) z (stdE b)) := by
  intro ψ g
  have hC3 : ContDiffAt ℝ 3 ψ z := separable_potential_contDiffAt (fun _ => tsallisScalar L) z
    fun i => contDiffAt_tsallisScalar (hz i)
  have hH : ∀ i j : Fin d,
      g z i j = if i = j then ((L : ℝ) * z i ^ (2 - 2 / (L : ℝ)))⁻¹ else 0 := fun i j =>
    separable_potential_hessian_eq (fun _ => tsallisScalar L) (fun _ => tsallisScalar' L)
      (fun _ => tsallisScalar'' L) z
      (fun k => Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hz k)) fun x hx =>
        hasDerivAt_tsallisScalar hL hx)
      (fun k => hasDerivAt_tsallisScalar' hL (hz k)) i j
  exact ⟨hC3, hH, fun a b c => hessian_satisfies_codazzi hC3 a b c⟩

/-! ### 2. Diagonal Linear Networks: Abelian Zero-Curvature Distribution & Mirror-Descent ODE -/

/-- 2-layer diagonal linear network `Φ(u, v) = u ⊙ v` on `ℝ^{d + d} → ℝ^d`. -/
def diag2Net {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d => θ (Fin.castAdd d i) * θ (Fin.natAdd d i)

/-- Horizontal gradient-flow vector field `X_a(u, v) = (a ⊙ v, a ⊙ u)` parameterized by costate `a : EuclideanSpace ℝ (Fin d)`. -/
def diag2Field {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin (d + d))) :
    EuclideanSpace ℝ (Fin (d + d)) :=
  WithLp.toLp 2 fun idx : Fin (d + d) =>
    Fin.addCases
      (fun i => a i * θ (Fin.natAdd d i))
      (fun i => a i * θ (Fin.castAdd d i)) idx

private lemma diag2Field_castAdd {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    diag2Field a θ (Fin.castAdd d i) = a i * θ (Fin.natAdd d i) := by
  dsimp only [diag2Field]
  rw [Fin.addCases_left]

private lemma diag2Field_natAdd {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin (d + d))) (i : Fin d) :
    diag2Field a θ (Fin.natAdd d i) = a i * θ (Fin.castAdd d i) := by
  dsimp only [diag2Field]
  rw [Fin.addCases_right]

private lemma diag2Net_hasFDerivAt {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + d))) :
    HasFDerivAt (diag2Net (d := d))
      (LinearMap.toContinuousLinearMap
        { toFun := fun H => WithLp.toLp 2 fun i : Fin d =>
            θ (Fin.natAdd d i) * H (Fin.castAdd d i) + θ (Fin.castAdd d i) * H (Fin.natAdd d i)
          map_add' := fun H₁ H₂ => by
            ext i; simp only [PiLp.add_apply]; ring
          map_smul' := fun (r : ℝ) H => by
            ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }) θ := by
  have hpi : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin (d + d)) =>
        fun i : Fin d => x (Fin.castAdd d i) * x (Fin.natAdd d i))
      (ContinuousLinearMap.pi fun i : Fin d =>
        θ (Fin.natAdd d i) • coordProj (Fin.castAdd d i) +
          θ (Fin.castAdd d i) • coordProj (Fin.natAdd d i)) θ :=
    hasFDerivAt_pi.mpr fun i => by
      have hm := ((coordProj (Fin.castAdd d i)).hasFDerivAt (x := θ)).mul
        ((coordProj (Fin.natAdd d i)).hasFDerivAt (x := θ))
      refine hm.congr_fderiv ?_
      ext H
      simp [coordProj_apply, mul_comm, add_comm]
  let toE : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hcomp := toE.hasFDerivAt.comp θ hpi
  refine hcomp.congr_fderiv ?_
  ext H i
  simp [toE, coordProj_apply]

/-- Exact adjoint verification: `⟪diag2Field a θ, H⟫ = ⟪a, D(diag2Net)(θ) H⟫`. -/
theorem diag2Field_eq_horizField {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin (d + d))) :
    horizField (diag2Net (d := d)) a θ = diag2Field a θ := by
  have hfd := diag2Net_hasFDerivAt θ
  refine ext_inner_right ℝ fun H => ?_
  rw [inner_horizField_eq_inner_fderiv a hfd.differentiableAt]
  rw [hfd.fderiv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  simp only [diag2Field_castAdd, diag2Field_natAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- **Diagonal Linear NTK**: `K_θ^{(2)}(a, b) = ∑_i a_i b_i (u_i² + v_i²) = ∑_i a_i b_i √(4 p_i² + c_i²)`
where `p_i = u_i v_i` and `c_i = u_i² - v_i²`. -/
theorem diag2_ntk2_eq {d : ℕ} (θ : EuclideanSpace ℝ (Fin (d + d)))
    (a b : EuclideanSpace ℝ (Fin d)) :
    ntk2 (diag2Net (d := d)) θ a b =
      ∑ i : Fin d, a i * b i *
        Real.sqrt (4 * (diag2Net θ i) ^ 2 +
          (θ (Fin.castAdd d i) ^ 2 - θ (Fin.natAdd d i) ^ 2) ^ 2) := by
  unfold ntk2
  rw [diag2Field_eq_horizField a θ, diag2Field_eq_horizField b θ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add]
  simp only [diag2Field_castAdd, diag2Field_natAdd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsq :
      4 * (diag2Net θ i) ^ 2 + (θ (Fin.castAdd d i) ^ 2 - θ (Fin.natAdd d i) ^ 2) ^ 2 =
        (θ (Fin.castAdd d i) ^ 2 + θ (Fin.natAdd d i) ^ 2) ^ 2 := by
    simp only [diag2Net]
    ring
  rw [hsq, Real.sqrt_sq (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  ring

/-- **Abelian Horizontal Distribution of Diagonal Linear Networks**:
For ALL `a, b ∈ ℝ^d` and ALL `θ ∈ ℝ^{d+d}` (even unbalanced `c_i ≠ 0`!), the full Lie bracket
`[X_a, X_b](θ)` vanishes identically — both `P_V[X_a, X_b] = 0` AND `P_H[X_a, X_b] = 0`! -/
theorem diag2_lieBracket_eq_zero {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin (d + d))) :
    lieBracket (horizField (diag2Net (d := d)) a) (horizField (diag2Net (d := d)) b) θ = 0 := by
  have heq : ∀ x : EuclideanSpace ℝ (Fin d),
      horizField (diag2Net (d := d)) x = diag2Field x := fun x =>
    funext fun y => diag2Field_eq_horizField x y
  have hlin : ∀ x y : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (diag2Field x) θ (diag2Field y θ) =
        WithLp.toLp 2 fun idx : Fin (d + d) =>
          Fin.addCases
            (fun i => (x i * y i) * θ (Fin.castAdd d i))
            (fun i => (x i * y i) * θ (Fin.natAdd d i)) idx := by
    intro x y
    let L : EuclideanSpace ℝ (Fin (d + d)) →L[ℝ] EuclideanSpace ℝ (Fin (d + d)) :=
      LinearMap.toContinuousLinearMap
        { toFun := diag2Field x
          map_add' := fun u v => by
            ext idx
            refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
            · simp only [PiLp.add_apply, diag2Field_castAdd]; ring
            · simp only [PiLp.add_apply, diag2Field_natAdd]; ring
          map_smul' := fun (r : ℝ) u => by
            ext idx
            refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
            · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, diag2Field_castAdd]; ring
            · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, diag2Field_natAdd]; ring }
    have hL : diag2Field x = ⇑L := rfl
    rw [hL, L.hasFDerivAt.fderiv]
    ext idx
    change diag2Field x (diag2Field y θ) idx = _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
    · rw [diag2Field_castAdd, diag2Field_natAdd]; dsimp only [WithLp.ofLp_toLp]; rw [Fin.addCases_left]; ring
    · rw [diag2Field_natAdd, diag2Field_castAdd]; dsimp only [WithLp.ofLp_toLp]; rw [Fin.addCases_right]; ring
  unfold lieBracket
  rw [heq a, heq b, hlin b a, hlin a b]
  ext idx
  refine Fin.addCases (fun i => ?_) (fun i => ?_) idx <;>
    simp [PiLp.sub_apply, mul_comm]

/-- **Exact Diagonal Mirror-Descent ODE (Balanced KL, Unbalanced Arcsinh, `L ≥ 3` Balanced Tsallis)**:
- (a) Balanced 2-layer `u̇ = v a`, `v̇ = u a` with `u = v > 0` (`p = u v > 0`):
  `d/dt (∇ψ_KL(p)) = a`.
- (b) Unbalanced 2-layer `u̇ = v a`, `v̇ = u a` with `u² - v² = c` (`c > 0`):
  `d/dt (∇ψ_c(p)) = a` (and `u² - v²` is conserved!).
- (c) Balanced `L`-layer (`L ≥ 3`) `p = r^L`, `ṗ = L r^{2L-2} a`:
  `d/dt (∇ψ_L(p)) = a`. -/
theorem diag_mirror_descent_odes
    {u v a p r : ℝ → ℝ} {t : ℝ} :
    (HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      HasDerivAt (fun s => u s ^ 2 - v s ^ 2) 0 t) ∧
    (HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      0 < u t * v t → u t ^ 2 = v t ^ 2 →
      HasDerivAt (fun s => klScalar' (u s * v s)) (a t) t) ∧
    (∀ c : ℝ, 0 < c → HasDerivAt u (v t * a t) t → HasDerivAt v (u t * a t) t →
      (u t ^ 2 - v t ^ 2) ^ 2 = c ^ 2 →
      HasDerivAt (fun s => arcsinhScalar' c (u s * v s)) (a t) t) ∧
    (∀ L : ℕ, 3 ≤ L → 0 < r t → HasDerivAt p ((L : ℝ) * r t ^ (2 * L - 2) * a t) t →
      p t = r t ^ L →
      HasDerivAt (fun s => tsallisScalar' L (p s)) (a t) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hv
    have h1 : HasDerivAt (fun s => u s ^ 2) (2 * u t * (v t * a t)) t := by
      simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat] using hu.pow 2
    have h2 : HasDerivAt (fun s => v s ^ 2) (2 * v t * (u t * a t)) t := by
      simpa only [show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat] using hv.pow 2
    exact (h1.sub h2).congr_deriv (by ring)
  · intro hu hv hp hbal
    have hprod : HasDerivAt (fun s => u s * v s) ((u t ^ 2 + v t ^ 2) * a t) t :=
      (hu.mul hv).congr_deriv (by ring)
    have h := (hasDerivAt_klScalar' hp).comp t hprod
    refine h.congr_deriv ?_
    unfold klScalar''
    have hsum : u t ^ 2 + v t ^ 2 = 2 * (u t * v t) := by
      have hfac : (u t - v t) * (u t + v t) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · have huv : u t = v t := sub_eq_zero.mp h0
        rw [huv]; ring
      · have huv : u t = -v t := eq_neg_of_add_eq_zero_left h0
        rw [huv] at hp; nlinarith [sq_nonneg (v t)]
    have hp0 : u t * v t ≠ 0 := ne_of_gt hp
    rw [hsum]
    exact inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hp0) (a t)
  · intro c hc hu hv hcb
    have hprod : HasDerivAt (fun s => u s * v s) ((u t ^ 2 + v t ^ 2) * a t) t :=
      (hu.mul hv).congr_deriv (by ring)
    have h := (hasDerivAt_arcsinhScalar' hc (u t * v t)).comp t hprod
    refine h.congr_deriv ?_
    unfold arcsinhScalar''
    have hsq : 4 * (u t * v t) ^ 2 + c ^ 2 = (u t ^ 2 + v t ^ 2) ^ 2 := by linarith
    have hpos : 0 < u t ^ 2 + v t ^ 2 := by nlinarith [sq_pos_of_pos hc, sq_nonneg (u t), sq_nonneg (v t)]
    rw [hsq, Real.sqrt_sq (le_of_lt hpos)]
    field_simp [ne_of_gt hpos]
  · intro L hL hr hp hpr
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0 < 3) hL)
    have hp_pos : 0 < p t := by rw [hpr]; exact pow_pos hr L
    have h := (hasDerivAt_tsallisScalar' hL hp_pos).comp t hp
    refine h.congr_deriv ?_
    unfold tsallisScalar''
    have hpow_eq : p t ^ (2 - 2 / (L : ℝ)) = r t ^ (2 * L - 2) := by
      rw [hpr, ← Real.rpow_natCast (r t) L, ← Real.rpow_mul (le_of_lt hr)]
      have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hL_pos
      have hexp : (L : ℝ) * (2 - 2 / (L : ℝ)) = ((2 * L - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * L)]
        push_cast
        field_simp [hL0]
      rw [hexp, Real.rpow_natCast]
    rw [hpow_eq]
    field_simp [ne_of_gt hL_pos, ne_of_gt (pow_pos hr (2 * L - 2))]

/-! ### 3. `SPD(2)` Bures-Wasserstein Metric, `E05` Balanced Bridge & Exact Codazzi Obstruction -/

/-- Orthonormal Frobenius basis embedding `Sym(2) ≃ EuclideanSpace ℝ (Fin 3)`:
`0 ↔ E₀₀`, `1 ↔ E₁₁`, `2 ↔ (E₀₁ + E₁₀) / √2`. -/
noncomputable def sym2Mat (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z 0, z 2 / Real.sqrt 2], ![z 2 / Real.sqrt 2, z 1]]

lemma sym2Mat_transpose (z : EuclideanSpace ℝ (Fin 3)) : (sym2Mat z)ᵀ = sym2Mat z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact isometry: `⟨sym2Mat u, sym2Mat v⟩_F = ⟪u, v⟫`. -/
theorem sym2Mat_frobInner (u v : EuclideanSpace ℝ (Fin 3)) :
    frobInner (sym2Mat u) (sym2Mat v) = inner ℝ u v := by
  unfold frobInner
  rw [sym2Mat_transpose, Matrix.trace_fin_two]
  simp only [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs0]
  rw [hs2]; ring

/-- Exact Bures-Wasserstein / balanced-MF NTK matrix `K(z)` in the `sym2Mat` orthonormal basis:
`K(p, r, q) = ![![2p, 0, q], ![0, 2r, q], ![q, q, p + r]]`. -/
def bwK (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 * z 0, 0, z 2], ![0, 2 * z 1, z 2], ![z 2, z 2, z 0 + z 1]]

/-- Exact identification with the Bures-Wasserstein operator `⟨U, P V + V P⟩_F`. -/
theorem bwK_eq_bures_wasserstein (z u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u ((bwK z).mulVec v) =
      frobInner (sym2Mat u) (sym2Mat z * sym2Mat v + sym2Mat v * sym2Mat z) := by
  unfold frobInner
  rw [sym2Mat_transpose, Matrix.trace_fin_two]
  simp [dotProduct, Matrix.mulVec, bwK, sym2Mat, Matrix.mul_apply, Matrix.add_apply,
    Fin.sum_univ_three, Fin.sum_univ_two]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs0]
  rw [hs2]; ring

/-- **Exact `E05` Balanced Matrix-Factorization Bridge**:
For `L = 2`, balanced symmetric weights `W = ![S, S]` (`Sᵀ = S`, `P = S² = sym2Mat z`),
the exact `E05` NTK `deepNTK2 W (sym2Mat u) (sym2Mat v)` equals the Bures-Wasserstein metric `bwK z`. -/
theorem bwK_eq_deepNTK2_balanced
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S)
    (z u v : EuclideanSpace ℝ (Fin 3)) (hP : S * S = sym2Mat z) :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 2 dims ℝ := ![S, S]
    (∀ j : Fin 1, deepImbalance W j = 0) ∧
    deepNTK2 W (sym2Mat u) (sym2Mat v) = dotProduct u ((bwK z).mulVec v) := by
  intro dims W
  have hbal : ∀ j : Fin 1, deepImbalance W j = 0 := fun j => by
    fin_cases j
    change S * Sᵀ - Sᵀ * S = 0
    rw [hS, sub_self]
  refine ⟨hbal, ?_⟩
  rw [deepNTK2_balanced_eq (m := 1) W hbal (sym2Mat u) (sym2Mat v)]
  rw [Fin.sum_univ_two]
  have hGL : W ⟨1, by decide⟩ * (W ⟨1, by decide⟩)ᵀ = sym2Mat z := by
    change S * Sᵀ = sym2Mat z; rw [hS, hP]
  have hGR : (W ⟨0, by decide⟩)ᵀ * W ⟨0, by decide⟩ = sym2Mat z := by
    change Sᵀ * S = sym2Mat z; rw [hS, hP]
  rw [hGL, hGR]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    Matrix.one_mul, Matrix.mul_one]
  unfold frobInner
  rw [← Matrix.trace_add, ← Matrix.mul_add]
  exact (bwK_eq_bures_wasserstein z u v).symm

/-- Open `SPD(2)` cone in `sym2Mat` coordinates: `p > 0`, `r > 0`, `2 p r - q² > 0`
(equivalently `Tr P > 0` and `det P = (2 p r - q²) / 2 > 0`). -/
def isSPD2 (z : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < z 0 ∧ 0 < z 1 ∧ 0 < 2 * z 0 * z 1 - z 2 ^ 2

lemma isOpen_isSPD2 : IsOpen {z : EuclideanSpace ℝ (Fin 3) | isSPD2 z} := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => z 0) := (coordProj 0).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => z 1) := (coordProj 1).continuous
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => z 2) := (coordProj 2).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt continuous_const h1).inter
      (isOpen_lt continuous_const (((continuous_const.mul h0).mul h1).sub (h2.pow 2))))

/-- Exact closed-form inverse Bures-Wasserstein metric `g(z) = K(z)⁻¹` on `SPD(2)`. -/
noncomputable def bwG (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let T := z 0 + z 1
  let Δ := 2 * z 0 * z 1 - z 2 ^ 2
  let den := 2 * T * Δ
  Matrix.of
    ![![(2 * z 1 * T - z 2 ^ 2) / den, z 2 ^ 2 / den, -(2 * z 1 * z 2) / den],
      ![z 2 ^ 2 / den, (2 * z 0 * T - z 2 ^ 2) / den, -(2 * z 0 * z 2) / den],
      ![-(2 * z 1 * z 2) / den, -(2 * z 0 * z 2) / den, 4 * z 0 * z 1 / den]]

lemma bwK_symm (z : EuclideanSpace ℝ (Fin 3)) : (bwK z)ᵀ = bwK z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma bwG_symm (z : EuclideanSpace ℝ (Fin 3)) : (bwG z)ᵀ = bwG z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma bw_den_ne_zero {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2) ≠ 0 := by
  rcases hz with ⟨h0, h1, hΔ⟩
  exact ne_of_gt (mul_pos (mul_pos (by norm_num) (add_pos h0 h1)) hΔ)

/-- Exact left inverse `bwG z * bwK z = 1` on all of `SPD(2)`. -/
theorem bwG_mul_bwK_eq_one {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    bwG z * bwK z = 1 := by
  have hden : 2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2) ≠ 0 := bw_den_ne_zero hz
  have h1 : ∀ a b c : ℝ, a + b + c = 2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2) →
      a / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) +
        b / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) +
        c / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) = 1 := fun a b c h => by
    rw [← add_div, ← add_div, h, div_self hden]
  have h0 : ∀ a b c : ℝ, a + b + c = 0 →
      a / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) +
        b / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) +
        c / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) = 0 := fun a b c h => by
    rw [← add_div, ← add_div, h, zero_div]
  have hmul : ∀ (num k : ℝ),
      num / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) * k =
        (num * k) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) :=
    fun num k => div_mul_eq_mul_div num _ k
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · change bwG z 0 0 * bwK z 0 0 + bwG z 0 1 * bwK z 1 0 + bwG z 0 2 * bwK z 2 0 = 1
    simp only [show bwG z 0 0 = (2 * z 1 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 1 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 2 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 0 = 2 * z 0 from rfl, show bwK z 1 0 = 0 from rfl, show bwK z 2 0 = z 2 from rfl, hmul]
    exact h1 _ _ _ (by ring)
  · change bwG z 0 0 * bwK z 0 1 + bwG z 0 1 * bwK z 1 1 + bwG z 0 2 * bwK z 2 1 = 0
    simp only [show bwG z 0 0 = (2 * z 1 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 1 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 2 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 1 = 0 from rfl, show bwK z 1 1 = 2 * z 1 from rfl, show bwK z 2 1 = z 2 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 0 0 * bwK z 0 2 + bwG z 0 1 * bwK z 1 2 + bwG z 0 2 * bwK z 2 2 = 0
    simp only [show bwG z 0 0 = (2 * z 1 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 1 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 0 2 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 2 = z 2 from rfl, show bwK z 1 2 = z 2 from rfl, show bwK z 2 2 = z 0 + z 1 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 1 0 * bwK z 0 0 + bwG z 1 1 * bwK z 1 0 + bwG z 1 2 * bwK z 2 0 = 0
    simp only [show bwG z 1 0 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 1 = (2 * z 0 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 2 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 0 = 2 * z 0 from rfl, show bwK z 1 0 = 0 from rfl, show bwK z 2 0 = z 2 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 1 0 * bwK z 0 1 + bwG z 1 1 * bwK z 1 1 + bwG z 1 2 * bwK z 2 1 = 1
    simp only [show bwG z 1 0 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 1 = (2 * z 0 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 2 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 1 = 0 from rfl, show bwK z 1 1 = 2 * z 1 from rfl, show bwK z 2 1 = z 2 from rfl, hmul]
    exact h1 _ _ _ (by ring)
  · change bwG z 1 0 * bwK z 0 2 + bwG z 1 1 * bwK z 1 2 + bwG z 1 2 * bwK z 2 2 = 0
    simp only [show bwG z 1 0 = z 2 ^ 2 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 1 = (2 * z 0 * (z 0 + z 1) - z 2 ^ 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 1 2 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 2 = z 2 from rfl, show bwK z 1 2 = z 2 from rfl, show bwK z 2 2 = z 0 + z 1 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 2 0 * bwK z 0 0 + bwG z 2 1 * bwK z 1 0 + bwG z 2 2 * bwK z 2 0 = 0
    simp only [show bwG z 2 0 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 1 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 2 = 4 * z 0 * z 1 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 0 = 2 * z 0 from rfl, show bwK z 1 0 = 0 from rfl, show bwK z 2 0 = z 2 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 2 0 * bwK z 0 1 + bwG z 2 1 * bwK z 1 1 + bwG z 2 2 * bwK z 2 1 = 0
    simp only [show bwG z 2 0 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 1 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 2 = 4 * z 0 * z 1 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 1 = 0 from rfl, show bwK z 1 1 = 2 * z 1 from rfl, show bwK z 2 1 = z 2 from rfl, hmul]
    exact h0 _ _ _ (by ring)
  · change bwG z 2 0 * bwK z 0 2 + bwG z 2 1 * bwK z 1 2 + bwG z 2 2 * bwK z 2 2 = 1
    simp only [show bwG z 2 0 = -(2 * z 1 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 1 = -(2 * z 0 * z 2) / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwG z 2 2 = 4 * z 0 * z 1 / (2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2)) from rfl,
      show bwK z 0 2 = z 2 from rfl, show bwK z 1 2 = z 2 from rfl, show bwK z 2 2 = z 0 + z 1 from rfl, hmul]
    exact h1 _ _ _ (by ring)

/-- Exact right inverse `bwK z * bwG z = 1` on all of `SPD(2)`. -/
theorem bwK_mul_bwG_eq_one {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    bwK z * bwG z = 1 := by
  have h := congrArg Matrix.transpose (bwG_mul_bwK_eq_one hz)
  rw [Matrix.transpose_mul, bwK_symm, bwG_symm, Matrix.transpose_one] at h
  exact h

private lemma differentiableAt_bwK (z : EuclideanSpace ℝ (Fin 3)) (r s : Fin 3) :
    DifferentiableAt ℝ (fun y => bwK y r s) z := by
  fin_cases r <;> fin_cases s
  · exact (coordProj 0).differentiableAt.const_mul 2
  · exact differentiableAt_const 0
  · exact (coordProj 2).differentiableAt
  · exact differentiableAt_const 0
  · exact (coordProj 1).differentiableAt.const_mul 2
  · exact (coordProj 2).differentiableAt
  · exact (coordProj 2).differentiableAt
  · exact (coordProj 2).differentiableAt
  · exact (coordProj 0).differentiableAt.add (coordProj 1).differentiableAt

private lemma differentiableAt_bwG {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) (r s : Fin 3) :
    DifferentiableAt ℝ (fun y => bwG y r s) z := by
  have hden : 2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2) ≠ 0 := bw_den_ne_zero hz
  have hc0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) z :=
    (coordProj 0).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 1) z :=
    (coordProj 1).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 2) z :=
    (coordProj 2).differentiableAt
  have hT : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0 + y 1) z := hc0.add hc1
  have hΔ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => 2 * y 0 * y 1 - y 2 ^ 2) z :=
    ((hc0.const_mul 2).mul hc1).sub (hc2.pow 2)
  have hD : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => 2 * (y 0 + y 1) * (2 * y 0 * y 1 - y 2 ^ 2)) z :=
    (hT.const_mul 2).mul hΔ
  have hDinv : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (2 * (y 0 + y 1) * (2 * y 0 * y 1 - y 2 ^ 2))⁻¹) z :=
    hD.inv hden
  have hdiv : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ), DifferentiableAt ℝ f z →
      DifferentiableAt ℝ
        (fun y => f y / (2 * (y 0 + y 1) * (2 * y 0 * y 1 - y 2 ^ 2))) z :=
    fun _ hf => (hf.mul hDinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
  fin_cases r <;> fin_cases s
  · exact hdiv (fun y => 2 * y 1 * (y 0 + y 1) - y 2 ^ 2)
      (((hc1.const_mul 2).mul hT).sub (hc2.pow 2))
  · exact hdiv (fun y => y 2 ^ 2) (hc2.pow 2)
  · exact hdiv (fun y => -(2 * y 1 * y 2)) (((hc1.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => y 2 ^ 2) (hc2.pow 2)
  · exact hdiv (fun y => 2 * y 0 * (y 0 + y 1) - y 2 ^ 2)
      (((hc0.const_mul 2).mul hT).sub (hc2.pow 2))
  · exact hdiv (fun y => -(2 * y 0 * y 2)) (((hc0.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => -(2 * y 1 * y 2)) (((hc1.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => -(2 * y 0 * y 2)) (((hc0.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => 4 * y 0 * y 1) ((hc0.const_mul 4).mul hc1)

private lemma fderiv_bwK_apply (y : EuclideanSpace ℝ (Fin 3)) (r s b : Fin 3) :
    fderiv ℝ (fun z => bwK z r s) y (stdE b) = bwK (stdE b) r s := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => bwK z r s
        map_add' := fun u v => by
          fin_cases r <;> fin_cases s <;> simp [bwK, PiLp.add_apply] <;> ring
        map_smul' := fun (t : ℝ) u => by
          fin_cases r <;> fin_cases s <;>
            simp [bwK, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
  have hL : (fun z => bwK z r s) = ⇑L := rfl
  rw [hL, L.hasFDerivAt.fderiv]
  rfl

private lemma bwG_diag_val {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    bwG y 0 0 = (2 * a)⁻¹ ∧ bwG y 1 1 = (2 * b)⁻¹ ∧ bwG y 2 2 = (a + b)⁻¹ ∧
    bwG y 0 1 = 0 ∧ bwG y 0 2 = 0 ∧ bwG y 1 0 = 0 ∧ bwG y 1 2 = 0 ∧
    bwG y 2 0 = 0 ∧ bwG y 2 1 = 0 := by
  intro y
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [bwG, y] <;> field_simp [ha0, hb0, hab] <;> ring

/-- **Exact Diagonal Codazzi Formula for the Bures-Wasserstein Metric on `SPD(2)`**:
At any diagonal `y = (a, b, 0)` with `a > 0, b > 0`:
`∂₂ g₂₀ - ∂₀ g₂₂ = (a - b) / (2 a (a + b)²)`. -/
theorem bwG_codazzi_diag_exact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) - fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) =
      (a - b) / (2 * a * (a + b) ^ 2) := by
  intro y
  have hy : isSPD2 y := by
    refine ⟨ha, hb, ?_⟩
    simp [y]; nlinarith [mul_pos ha hb]
  have hinv_ev : ∀ᶠ z in nhds y, bwG z * bwK z = 1 :=
    Filter.eventually_of_mem (isOpen_isSPD2.mem_nhds hy) fun z hz => bwG_mul_bwK_eq_one hz
  have hd1 := sum_g_deriv_K_g_eq_neg_deriv_g (differentiableAt_bwK y) (differentiableAt_bwG hy)
    hinv_ev (bwK_mul_bwG_eq_one hy) 2 2 0
  have hd2 := sum_g_deriv_K_g_eq_neg_deriv_g (differentiableAt_bwK y) (differentiableAt_bwG hy)
    hinv_ev (bwK_mul_bwG_eq_one hy) 2 0 2
  simp_rw [fderiv_bwK_apply] at hd1 hd2
  have hdiag : bwG y 0 0 = (2 * a)⁻¹ ∧ bwG y 1 1 = (2 * b)⁻¹ ∧ bwG y 2 2 = (a + b)⁻¹ ∧
      bwG y 0 1 = 0 ∧ bwG y 0 2 = 0 ∧ bwG y 1 0 = 0 ∧ bwG y 1 2 = 0 ∧
      bwG y 2 0 = 0 ∧ bwG y 2 1 = 0 := bwG_diag_val ha hb
  rcases hdiag with ⟨hg00, _, hg22, _, _, _, hg12, hg20, hg21⟩
  have hg10 : bwG y 1 0 = 0 := (bwG_diag_val ha hb).2.2.2.2.2.1
  have hK2 : bwK (stdE 2) 2 0 = 1 := by simp [bwK, stdE]
  have hK0 : bwK (stdE 0) 2 2 = 1 := by simp [bwK, stdE]
  have hsum1 : ∑ u : Fin 3, ∑ v : Fin 3, bwG y 2 u * bwK (stdE 2) u v * bwG y v 0 =
      (a + b)⁻¹ * (2 * a)⁻¹ := by
    simp only [Fin.sum_univ_three, hg20, hg21, hg22, hg00, hg10, hK2,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hsum2 : ∑ u : Fin 3, ∑ v : Fin 3, bwG y 2 u * bwK (stdE 0) u v * bwG y v 2 =
      (a + b)⁻¹ * (a + b)⁻¹ := by
    simp only [Fin.sum_univ_three, hg20, hg21, hg22, hg12, hK0,
      show bwG y 0 2 = 0 from (bwG_diag_val ha hb).2.2.2.2.1,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hval1 : fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) = -((a + b)⁻¹ * (2 * a)⁻¹) := by
    linarith [hd1, hsum1]
  have hval2 : fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) = -((a + b)⁻¹ * (a + b)⁻¹) := by
    linarith [hd2, hsum2]
  rw [hval1, hval2]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp [ha0, hab]
  ring

/-- **All 27 Codazzi Differences Vanish at Scalar `P = a I₂` (`a > 0`)**:
The Bures-Wasserstein mirror-descent obstruction turns on strictly off the scalar ray `a ≠ b`. -/
theorem bwG_codazzi_scalar_all_zero {a : ℝ} (ha : 0 < a) (i j k : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, a, 0]
    fderiv ℝ (fun z => bwG z i j) y (stdE k) = fderiv ℝ (fun z => bwG z i k) y (stdE j) := by
  intro y
  have hy : isSPD2 y := by refine ⟨ha, ha, ?_⟩; simp [y]; nlinarith [mul_pos ha ha]
  have hinv_ev : ∀ᶠ z in nhds y, bwG z * bwK z = 1 :=
    Filter.eventually_of_mem (isOpen_isSPD2.mem_nhds hy) fun z hz => bwG_mul_bwK_eq_one hz
  have hdvals : bwG y 0 0 = (2 * a)⁻¹ ∧ bwG y 1 1 = (2 * a)⁻¹ ∧ bwG y 2 2 = (a + a)⁻¹ ∧
      bwG y 0 1 = 0 ∧ bwG y 0 2 = 0 ∧ bwG y 1 0 = 0 ∧ bwG y 1 2 = 0 ∧
      bwG y 2 0 = 0 ∧ bwG y 2 1 = 0 := bwG_diag_val ha ha
  rcases hdvals with ⟨hg00, hg11, hg22, hg01, hg02, hg10, hg12, hg20, hg21⟩
  have hdiag : ∀ p : Fin 3, bwG y p p = (2 * a)⁻¹ := by
    intro p
    fin_cases p
    · exact hg00
    · exact hg11
    · change bwG y 2 2 = (2 * a)⁻¹
      rw [hg22, show a + a = 2 * a by ring]
  have hoff : ∀ p u : Fin 3, p ≠ u → bwG y p u = 0 := by
    intro p u hpu
    fin_cases p <;> fin_cases u
    · exact (hpu rfl).elim
    · exact hg01
    · exact hg02
    · exact hg10
    · exact (hpu rfl).elim
    · exact hg12
    · exact hg20
    · exact hg21
    · exact (hpu rfl).elim
  have hval : ∀ p q r : Fin 3,
      fderiv ℝ (fun z => bwG z p r) y (stdE q) =
        -(bwG y p p * bwK (stdE q) p r * bwG y r r) := by
    intro p q r
    have hd := sum_g_deriv_K_g_eq_neg_deriv_g (differentiableAt_bwK y) (differentiableAt_bwG hy)
      hinv_ev (bwK_mul_bwG_eq_one hy) p q r
    simp_rw [fderiv_bwK_apply] at hd
    have hsum : ∑ u : Fin 3, ∑ v : Fin 3, bwG y p u * bwK (stdE q) u v * bwG y v r =
        bwG y p p * bwK (stdE q) p r * bwG y r r := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single r]
        · intro v _ hvr; rw [hoff v r hvr, mul_zero]
        · intro hr; exact (hr (Finset.mem_univ r)).elim
      · intro u _ hup
        exact Finset.sum_eq_zero fun v _ => by rw [hoff p u hup.symm, zero_mul, zero_mul]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    linarith
  rw [hval i k j, hval i j k, hdiag i, hdiag j, hdiag k]
  have hKsym : bwK (stdE k) i j = bwK (stdE j) i k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [bwK, stdE]
  rw [hKsym]

/-- **No Local `C³` Mirror-Descent Potential for Bures-Wasserstein on `SPD(2)`**:
For ANY non-scalar diagonal `P = diag(a, b)` (`a > 0, b > 0, a ≠ b`), NO `C³` scalar potential `ψ`
satisfies `bwG = ∇² ψ` on any neighborhood of `y = (a, b, 0)`. -/
theorem bures_wasserstein_no_local_hessian_potential {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          bwG z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  intro y ⟨ψ, hψ, heq⟩
  have hcod := hessian_satisfies_codazzi hψ 2 0 2
  dsimp only at hcod
  have h20 : (fun z => bwG z 2 0) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 0) (fderiv ℝ (gradient ψ) z (stdE 2)) :=
    heq.mono fun z hz => hz 2 0
  have h22 : (fun z => bwG z 2 2) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 2) (fderiv ℝ (gradient ψ) z (stdE 2)) :=
    heq.mono fun z hz => hz 2 2
  rw [← h20.fderiv_eq, ← h22.fderiv_eq] at hcod
  have hdiff := bwG_codazzi_diag_exact ha hb
  dsimp only at hdiff
  have hzero : (a - b) / (2 * a * (a + b) ^ 2) = 0 := by linarith
  have hden : 2 * a * (a + b) ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) ha) (sq_pos_of_pos (add_pos ha hb)))
  exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden))

/-- **Non-Vanishing Horizontal Lie Bracket via C06**:
For ANY closed `C²` realization `Φ : E → ℝ³` hitting a non-scalar diagonal `P = diag(a, b) ∈ SPD(2)`
(`a > 0, b > 0, a ≠ b`) whose NTK equals `bwK ∘ Φ` locally, the horizontal distribution is
**strictly non-integrable** (`P_H[X_{e_j}, X_{e_k}] ≠ 0` for some `j, k`). -/
theorem bures_wasserstein_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![a, b, 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = bwK (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  intro hall
  have hy : isSPD2 (Φ θ) := by
    rw [hθ]; refine ⟨ha, hb, ?_⟩; simp; nlinarith [mul_pos ha hb]
  have hinv_ev : ∀ᶠ z in nhds (Φ θ), bwG z * bwK z = 1 :=
    Filter.eventually_of_mem (isOpen_isSPD2.mem_nhds hy) fun z hz => bwG_mul_bwK_eq_one hz
  have hcod := (horizProj_lieBracket_eq_zero_iff_codazzi hΦ
    (differentiableAt_bwK (Φ θ)) (differentiableAt_bwG hy) hclosed
    hinv_ev (bwK_mul_bwG_eq_one hy)).mp hall
  have h202 := hcod 2 0 2
  rw [hθ] at h202
  have hdiff := bwG_codazzi_diag_exact ha hb
  dsimp only at hdiff
  have hzero : (a - b) / (2 * a * (a + b) ^ 2) = 0 := by linarith
  have hden : 2 * a * (a + b) ^ 2 ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) ha) (sq_pos_of_pos (add_pos ha hb)))
  exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden))

/-- **Concrete `2×2` Trichotomy Witness (`P = diag(2, 1)`)**:
At `y = (2, 1, 0) ∈ SPD(2)`, the Bures-Wasserstein Codazzi obstruction equals exactly `1/36 ≠ 0`,
whereas scalar `y = (1, 1, 0)` has all 27 Codazzi differences equal to `0`, and `L = 2, 3` diagonal
potentials have exact Hessians `1/4, 1/2` (KL), `1/√17` (arcsinh `c=1`), and `1/(3·2^{4/3})` (Tsallis). -/
theorem factorization_mirror_trichotomy_witness :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
    let yI : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    (fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) = (1 : ℝ) / 36) ∧
    (∀ i j k : Fin 3,
      fderiv ℝ (fun z => bwG z i j) yI (stdE k) =
        fderiv ℝ (fun z => bwG z i k) yI (stdE j)) ∧
    klScalar'' 2 = (1 : ℝ) / 4 ∧
    klScalar'' 1 = (1 : ℝ) / 2 ∧
    arcsinhScalar'' 1 2 = (Real.sqrt 17)⁻¹ ∧
    tsallisScalar'' 3 2 = ((3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
  intro y yI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := bwG_codazzi_diag_exact (a := 2) (b := 1) (by norm_num) (by norm_num)
    dsimp only at h
    rw [h]; norm_num
  · intro i j k
    exact bwG_codazzi_scalar_all_zero (a := 1) (by norm_num) i j k
  · unfold klScalar''; norm_num
  · unfold klScalar''; norm_num
  · unfold arcsinhScalar''; norm_num
  · unfold tsallisScalar''; norm_num

end TheoryLab.NNSubRiemannian
