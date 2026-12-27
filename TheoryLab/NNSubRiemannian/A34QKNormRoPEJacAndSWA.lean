import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac

/-!
# A34 (`A01 × A05 × A24 × A31 × A32` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **opens Round 26, 168th Lean file!**):
# `QK-Norm` Attention Score Jacobian & Radial Damping, `RoPE` `SO(2)^F` Angular Derivative & Position-Shift Sensitivity, and End-to-End `QK-Norm + RoPE + SWA` Output Jacobian

Opens Round 26 (`A34 → O35 → D34 → M35`) by establishing the exact differential calculus of
the Gemma-2/3 / Qwen-3 / OLMo-2 attention core (`QK-Norm + RoPE + SWA`):

1. **`QK-Norm` Attention Score Exact Jacobian & Radial Damping (`qknorm_logit_exact_jacobian_and_damping`)**:
   - Over ANY real inner-product space `E`, `ε > 0`, `s > 0`:
     for `z(q, k) = ⟨rmsNormEpsVec ε q, rmsNormEpsVec ε k⟩ / s`, proves exact `HasDerivAt`,
     global bound `|z'(0)| ≤ (‖u‖ / r_q + ‖v‖ / r_k) / s ≤ (‖u‖ + ‖v‖) / (s * √ε)`
     (zero dependence on `‖q‖, ‖k‖`!), AND exact radial-scale damping
     `|z'(0)| ≤ (ε * ‖q‖ / r_q^3) / s` when `u = q, v = 0` (and symmetric for `u = 0, v = k`)!

2. **`RoPE` `SO(2)^F` Angular Derivative & Position-Shift Sensitivity (`rope_angular_deriv_and_shift_sensitivity`)**:
   - For `F`-band 2D rotary map `ropeF ω Δ` on `EuclideanSpace ℝ (Fin F × Fin 2)`:
     proves exact norm preservation `‖ropeF ω Δ q‖ = ‖q‖`, exact `HasDerivAt` with skew-symmetric
     generator `ropeGenF ω Δ q` (`⟨ropeF ω Δ q, ropeGenF ω Δ q⟩ = 0`, `‖ropeGenF ω Δ q‖ ≤ ω_max * ‖q‖`),
     vector-level shift Lipschitz `‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ ω_max * |Δ - Δ'| * ‖q‖`,
     AND logit shift Lipschitz `|⟨ropeF ω Δ q, k⟩ - ⟨ropeF ω Δ' q, k⟩| ≤ ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖`!

3. **End-to-End `QK-Norm + RoPE + SWA` Output Jacobian (`qknorm_rope_swa_output_jacobian_bound`)**:
   - Couples (1), (2), and `A31.swa_attn_score_jacobian_and_lipschitz` for window `Win = swaWin W i`
     and values `‖V j‖ ≤ B_v`: proves exact `HasDerivAt` under simultaneous `(q + t u, k j + t v j)`,
     `‖D_out‖ ≤ (B_v / (s * √2)) * √(∑ j ∈ Win, (‖u‖ / r_q + ‖v j‖ / r_k j)^2)`,
     norm-free bound `‖D_out‖ ≤ (B_v / (s * √(2 * ε))) * √(∑ j ∈ Win, (‖u‖ + ‖v j‖)^2)`,
     AND position-shift logit stability `≤ ω_max * |Δ - Δ'| / s` (independent of `‖q‖, ‖k j‖`!)!

4. **Concrete Quantitative Witnesses (`qknorm_rope_swa_a34_witness`)**:
   - `F = 1`, `ℝ²`, `ε = 1, s = √2`, `q = (1, 0), k = (0, 1)`: orthogonal `≤ 1/2` vs radial `≤ 1/4`;
   - `F = 2`, `ℝ⁴`, `ω = ![1, 1/4]`, `ω_max = 1`, `q = (1, 0, 0, 1)`: exact `SO(2)²` norm & generator;
   - `T = 4, W = 1, i = 2, F = 1, ε = 1, s = √2, B_v = 1`: `‖D_out‖ ≤ 1` & shift diff `≤ |Δ - Δ'| / √2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `QK-Norm` Attention Score Exact Jacobian & Radial Damping (`A24 × A32`) -/

section QKNormJac

/-- **A34 Theorem 1 (`QK-Norm` Attention Score Exact Jacobian & Radial Damping)**:
Over ANY real inner-product space `E`, `ε > 0`, `s > 0`, for
`z(q, k) = ⟨rmsNormEpsVec ε q, rmsNormEpsVec ε k⟩ / s`. -/
theorem qknorm_logit_exact_jacobian_and_damping {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) (q k u v : E) :
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : ℝ := Real.sqrt (‖k‖ ^ 2 + ε)
    let qhat : E := rmsNormEpsVec ε q
    let khat : E := rmsNormEpsVec ε k
    let Dq : E := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : E := rk⁻¹ • (v - ((rk ^ 2)⁻¹ * inner ℝ k v) • k)
    let dz : ℝ := (inner ℝ Dq khat + inner ℝ qhat Dk) / s
    HasDerivAt (fun t : ℝ =>
      inner ℝ (rmsNormEpsVec ε (q + t • u)) (rmsNormEpsVec ε (k + t • v)) / s) dz 0 ∧
    |dz| ≤ (‖u‖ / rq + ‖v‖ / rk) / s ∧
    |dz| ≤ (‖u‖ + ‖v‖) / (s * Real.sqrt ε) ∧
    (u = q → v = 0 → |dz| ≤ (ε * ‖q‖ / rq ^ 3) / s) ∧
    (u = 0 → v = k → |dz| ≤ (ε * ‖k‖ / rk ^ 3) / s) := by
  intro rq rk qhat khat Dq Dk dz
  have hq := rmsnorm_eps_jacobian_and_contraction hε q u
  have hk := rmsnorm_eps_jacobian_and_contraction hε k v
  have hq_lt1 : ‖qhat‖ < 1 := (rmsnorm_eps_contraction_and_leakage hε).1 q
  have hk_lt1 : ‖khat‖ < 1 := (rmsnorm_eps_contraction_and_leakage hε).1 k
  have hderiv : HasDerivAt (fun t : ℝ =>
      inner ℝ (rmsNormEpsVec ε (q + t • u)) (rmsNormEpsVec ε (k + t • v)) / s) dz 0 := by
    have hin := hq.1.inner ℝ hk.1
    have hval : inner ℝ qhat Dk + inner ℝ Dq khat = inner ℝ Dq khat + inner ℝ qhat Dk := add_comm _ _
    have hdiv := hin.div_const s
    exact hdiv.congr_deriv (by
      simp only [zero_smul, add_zero]
      change (inner ℝ qhat Dk + inner ℝ Dq khat) / s = (inner ℝ Dq khat + inner ℝ qhat Dk) / s
      rw [hval])
  have hbd_r : |dz| ≤ (‖u‖ / rq + ‖v‖ / rk) / s := by
    dsimp only [dz]
    rw [abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h1 : |inner ℝ Dq khat| ≤ ‖u‖ / rq := by
      calc |inner ℝ Dq khat| ≤ ‖Dq‖ * ‖khat‖ := abs_real_inner_le_norm Dq khat
        _ ≤ (‖u‖ / rq) * 1 := mul_le_mul hq.2.2.2.2.1 hk_lt1.le (norm_nonneg khat) (by positivity)
        _ = ‖u‖ / rq := mul_one _
    have h2 : |inner ℝ qhat Dk| ≤ ‖v‖ / rk := by
      calc |inner ℝ qhat Dk| ≤ ‖qhat‖ * ‖Dk‖ := abs_real_inner_le_norm qhat Dk
        _ ≤ 1 * (‖v‖ / rk) := mul_le_mul hq_lt1.le hk.2.2.2.2.1 (norm_nonneg Dk) (by norm_num)
        _ = ‖v‖ / rk := one_mul _
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hbd_unif : |dz| ≤ (‖u‖ + ‖v‖) / (s * Real.sqrt ε) := by
    have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hu_le : ‖u‖ / rq ≤ ‖u‖ / Real.sqrt ε := hq.2.2.2.2.2
    have hv_le : ‖v‖ / rk ≤ ‖v‖ / Real.sqrt ε := hk.2.2.2.2.2
    calc |dz| ≤ (‖u‖ / rq + ‖v‖ / rk) / s := hbd_r
      _ ≤ (‖u‖ / Real.sqrt ε + ‖v‖ / Real.sqrt ε) / s :=
          div_le_div_of_nonneg_right (add_le_add hu_le hv_le) hs.le
      _ = (‖u‖ + ‖v‖) / (s * Real.sqrt ε) := by field_simp [hs.ne', hsqε.ne']
  have hrad_q : u = q → v = 0 → |dz| ≤ (ε * ‖q‖ / rq ^ 3) / s := by
    intro hu hv
    have hDk0 : Dk = 0 := by simp [Dk, hv]
    have hDq_eq : ‖Dq‖ = ε * ‖q‖ / rq ^ 3 := (hq.2.2.1 hu).2.1
    dsimp only [dz]
    rw [hDk0, inner_zero_right, add_zero, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    calc |inner ℝ Dq khat| ≤ ‖Dq‖ * ‖khat‖ := abs_real_inner_le_norm Dq khat
      _ = (ε * ‖q‖ / rq ^ 3) * ‖khat‖ := by rw [hDq_eq]
      _ ≤ (ε * ‖q‖ / rq ^ 3) * 1 := mul_le_mul_of_nonneg_left hk_lt1.le (by positivity)
      _ = ε * ‖q‖ / rq ^ 3 := mul_one _
  have hrad_k : u = 0 → v = k → |dz| ≤ (ε * ‖k‖ / rk ^ 3) / s := by
    intro hu hv
    have hDq0 : Dq = 0 := by simp [Dq, hu]
    have hDk_eq : ‖Dk‖ = ε * ‖k‖ / rk ^ 3 := (hk.2.2.1 hv).2.1
    dsimp only [dz]
    rw [hDq0, inner_zero_left, zero_add, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    calc |inner ℝ qhat Dk| ≤ ‖qhat‖ * ‖Dk‖ := abs_real_inner_le_norm qhat Dk
      _ = ‖qhat‖ * (ε * ‖k‖ / rk ^ 3) := by rw [hDk_eq]
      _ ≤ 1 * (ε * ‖k‖ / rk ^ 3) := mul_le_mul_of_nonneg_right hq_lt1.le (by positivity)
      _ = ε * ‖k‖ / rk ^ 3 := one_mul _
  exact ⟨hderiv, hbd_r, hbd_unif, hrad_q, hrad_k⟩

end QKNormJac

/-! ### 2. `RoPE` `SO(2)^F` Angular Derivative & Position-Shift Sensitivity (`A05 × A20`) -/

section RoPEAngular

/-- `F`-band 2D rotary position embedding (`SO(2)^F`) on `EuclideanSpace ℝ (Fin F × Fin 2)`. -/
noncomputable def ropeF {F : ℕ} (ω : Fin F → ℝ) (Δ : ℝ)
    (q : EuclideanSpace ℝ (Fin F × Fin 2)) : EuclideanSpace ℝ (Fin F × Fin 2) :=
  (WithLp.equiv 2 (Fin F × Fin 2 → ℝ)).symm fun p =>
    match p.2 with
    | ⟨0, _⟩ => Real.cos (Δ * ω p.1) * q (p.1, 0) - Real.sin (Δ * ω p.1) * q (p.1, 1)
    | ⟨1, _⟩ => Real.sin (Δ * ω p.1) * q (p.1, 0) + Real.cos (Δ * ω p.1) * q (p.1, 1)

/-- Linear-map view of `ropeF ω Δ`. -/
noncomputable def ropeFLin {F : ℕ} (ω : Fin F → ℝ) (Δ : ℝ) :
    EuclideanSpace ℝ (Fin F × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin F × Fin 2) where
  toFun := ropeF ω Δ
  map_add' x y := by
    ext p; rcases p with ⟨f, j⟩; fin_cases j <;> (simp [ropeF]; ring)
  map_smul' r x := by
    ext p; rcases p with ⟨f, j⟩; fin_cases j <;> (simp [ropeF]; ring)

/-- Exact angular derivative generator `∂_Δ (ropeF ω Δ q)` (`skew-symmetric` on each 2D plane). -/
noncomputable def ropeGenF {F : ℕ} (ω : Fin F → ℝ) (Δ : ℝ)
    (q : EuclideanSpace ℝ (Fin F × Fin 2)) : EuclideanSpace ℝ (Fin F × Fin 2) :=
  (WithLp.equiv 2 (Fin F × Fin 2 → ℝ)).symm fun p =>
    match p.2 with
    | ⟨0, _⟩ => ω p.1 * (-Real.sin (Δ * ω p.1) * q (p.1, 0) - Real.cos (Δ * ω p.1) * q (p.1, 1))
    | ⟨1, _⟩ => ω p.1 * (Real.cos (Δ * ω p.1) * q (p.1, 0) - Real.sin (Δ * ω p.1) * q (p.1, 1))

/-- **A34 Theorem 2 (`RoPE` `SO(2)^F` Norm Preservation, Skew Generator & Shift Lipschitz Law)**:
Valid for ALL `F : ℕ`, arbitrary frequencies `ω : Fin F → ℝ` with `|ω f| ≤ ω_max`, and ALL
real position shifts `Δ, Δ' : ℝ`. -/
theorem rope_angular_deriv_and_shift_sensitivity {F : ℕ}
    (ω : Fin F → ℝ) {ω_max : ℝ} (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max) :
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2), ‖ropeF ω Δ q‖ = ‖q‖) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      HasDerivAt (fun t : ℝ => ropeF ω t q) (ropeGenF ω Δ q) Δ) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0) ∧
    (∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeGenF ω Δ q‖ ≤ ω_max * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ ω_max * |Δ - Δ'| * ‖q‖) ∧
    (∀ Δ Δ' : ℝ, ∀ q k : EuclideanSpace ℝ (Fin F × Fin 2),
      |inner ℝ (ropeF ω Δ q) k - inner ℝ (ropeF ω Δ' q) k| ≤
        ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖) := by
  have hnorm : ∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2), ‖ropeF ω Δ q‖ = ‖q‖ := by
    intro Δ q
    have hsq : ‖ropeF ω Δ q‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (Real.cos (Δ * ω f) * q (f, 0) - Real.sin (Δ * ω f) * q (f, 1)) ^ 2 +
          (Real.sin (Δ * ω f) * q (f, 0) + Real.cos (Δ * ω f) * q (f, 1)) ^ 2 =
          q (f, 0) ^ 2 + q (f, 1) ^ 2
      have hcs := Real.sin_sq_add_cos_sq (Δ * ω f)
      nlinarith
    nlinarith [norm_nonneg (ropeF ω Δ q), norm_nonneg q]
  have hderiv : ∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      HasDerivAt (fun t : ℝ => ropeF ω t q) (ropeGenF ω Δ q) Δ := by
    intro Δ q
    have hcoord : ∀ p : Fin F × Fin 2,
        HasDerivAt (fun t : ℝ => (ropeF ω t q) p) ((ropeGenF ω Δ q) p) Δ := by
      intro p
      rcases p with ⟨f, j⟩
      have hang : HasDerivAt (fun t : ℝ => t * ω f) (ω f) Δ := by
        simpa only [one_mul] using (hasDerivAt_id Δ).mul_const (ω f)
      have hcos : HasDerivAt (fun t : ℝ => Real.cos (t * ω f)) (-Real.sin (Δ * ω f) * ω f) Δ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (Δ * ω f)).comp Δ hang
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * ω f)) (Real.cos (Δ * ω f) * ω f) Δ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (Δ * ω f)).comp Δ hang
      fin_cases j
      · have hd := (hcos.mul_const (q (f, 0))).sub (hsin.mul_const (q (f, 1)))
        exact hd.congr_deriv (by simp [ropeGenF]; ring)
      · have hd := (hsin.mul_const (q (f, 0))).add (hcos.mul_const (q (f, 1)))
        exact hd.congr_deriv (by simp [ropeGenF]; ring)
    have hpi := hasDerivAt_pi.mpr hcoord
    let E : (Fin F × Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin F × Fin 2) :=
      LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin F × Fin 2 → ℝ)).symm.toLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt Δ hpi
  have horth : ∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0 := by
    intro Δ q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [Fin.sum_univ_two]
    change (ω f * (-Real.sin (Δ * ω f) * q (f, 0) - Real.cos (Δ * ω f) * q (f, 1))) *
        (Real.cos (Δ * ω f) * q (f, 0) - Real.sin (Δ * ω f) * q (f, 1)) +
      (ω f * (Real.cos (Δ * ω f) * q (f, 0) - Real.sin (Δ * ω f) * q (f, 1))) *
        (Real.sin (Δ * ω f) * q (f, 0) + Real.cos (Δ * ω f) * q (f, 1)) = 0
    ring
  have hgen_bd : ∀ Δ : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeGenF ω Δ q‖ ≤ ω_max * ‖q‖ := by
    intro Δ q
    have hsq : ‖ropeGenF ω Δ q‖ ^ 2 ≤ (ω_max * ‖q‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (ω f * (-Real.sin (Δ * ω f) * q (f, 0) - Real.cos (Δ * ω f) * q (f, 1))) ^ 2 +
          (ω f * (Real.cos (Δ * ω f) * q (f, 0) - Real.sin (Δ * ω f) * q (f, 1))) ^ 2 ≤
          ω_max ^ 2 * (q (f, 0) ^ 2 + q (f, 1) ^ 2)
      have hcs := Real.sin_sq_add_cos_sq (Δ * ω f)
      have hω2 : ω f ^ 2 ≤ ω_max ^ 2 := by
        have := hω f; nlinarith [sq_abs (ω f), abs_nonneg (ω f)]
      have heq : (ω f * (-Real.sin (Δ * ω f) * q (f, 0) - Real.cos (Δ * ω f) * q (f, 1))) ^ 2 +
          (ω f * (Real.cos (Δ * ω f) * q (f, 0) - Real.sin (Δ * ω f) * q (f, 1))) ^ 2 =
          ω f ^ 2 * (q (f, 0) ^ 2 + q (f, 1) ^ 2) := by
        nlinarith
      rw [heq]
      exact mul_le_mul_of_nonneg_right hω2 (by positivity)
    nlinarith [norm_nonneg (ropeGenF ω Δ q), mul_nonneg hωmax (norm_nonneg q)]
  have hshift_vec : ∀ Δ Δ' : ℝ, ∀ q : EuclideanSpace ℝ (Fin F × Fin 2),
      ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ ω_max * |Δ - Δ'| * ‖q‖ := by
    intro Δ Δ' q
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => ropeF ω t q) (f' := fun t : ℝ => ropeGenF ω t q)
      (s := Set.univ) (C := ω_max * ‖q‖)
      (fun t _ => (hderiv t q).hasDerivWithinAt)
      (fun t _ => hgen_bd t q)
      convex_univ (Set.mem_univ Δ') (Set.mem_univ Δ)
    rw [Real.norm_eq_abs] at hmvt
    linarith
  have hshift_in : ∀ Δ Δ' : ℝ, ∀ q k : EuclideanSpace ℝ (Fin F × Fin 2),
      |inner ℝ (ropeF ω Δ q) k - inner ℝ (ropeF ω Δ' q) k| ≤
        ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖ := by
    intro Δ Δ' q k
    rw [← inner_sub_left]
    calc |inner ℝ (ropeF ω Δ q - ropeF ω Δ' q) k|
        ≤ ‖ropeF ω Δ q - ropeF ω Δ' q‖ * ‖k‖ := abs_real_inner_le_norm _ _
      _ ≤ (ω_max * |Δ - Δ'| * ‖q‖) * ‖k‖ :=
          mul_le_mul_of_nonneg_right (hshift_vec Δ Δ' q) (norm_nonneg k)
      _ = ω_max * |Δ - Δ'| * ‖q‖ * ‖k‖ := by ring
  exact ⟨hnorm, hderiv, horth, hgen_bd, hshift_vec, hshift_in⟩

end RoPEAngular

/-! ### 3. End-to-End `QK-Norm + RoPE + SWA` Output Jacobian (`A34 × A31`) -/

section QKNormRoPESWA

/-- **A34 Theorem 3 (End-to-End `QK-Norm + RoPE + SWA` Output Jacobian & Position-Shift Bound)**:
Simultaneously perturbs `q ↦ q + t • u` and `k j ↦ k j + t • v j` inside `swaWin W i`. -/
theorem qknorm_rope_swa_output_jacobian_bound {T F d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s B_v : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (pos : Fin T → ℝ)
    (q u : EuclideanSpace ℝ (Fin F × Fin 2))
    (k v : Fin T → EuclideanSpace ℝ (Fin F × Fin 2))
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let rq : ℝ := Real.sqrt (‖q‖ ^ 2 + ε)
    let rk : Fin T → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + ε)
    let Dq : EuclideanSpace ℝ (Fin F × Fin 2) := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk : Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
    let zt : ℝ → Fin T → ℝ := fun t j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q + t • u)))
        (rmsNormEpsVec ε (k j + t • v j)) / s
    let dz : Fin T → ℝ := fun j =>
      (inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j)) / s
    let p : Fin T → ℝ := swaCausalSmax W (zt 0) i
    let μ : ℝ := ∑ j ∈ Win, p j * dz j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (dz j - μ)) • V j
    HasDerivAt (fun t : ℝ => swaCausalAttnOut W (zt t) V i) Dout 0 ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt 2)) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2)) ∧
    (‖Dout‖ ≤ (B_v / (s * Real.sqrt (2 * ε))) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2)) ∧
    (∀ Δ Δ' : ℝ, ∀ j : Fin T,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s| ≤
        ω_max * |Δ - Δ'| / s) := by
  intro Win rq rk Dq Dk zt dz p μ Dout
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hWin_ne : Win.Nonempty := ⟨i, hi_mem⟩
  have hBv_nn : 0 ≤ B_v := le_trans (norm_nonneg (V i)) (hV i hi_mem)
  have hrope := rope_angular_deriv_and_shift_sensitivity ω hωmax hω
  have hq_rms := rmsnorm_eps_jacobian_and_contraction hε q u
  have hk_rms := fun j => rmsnorm_eps_jacobian_and_contraction hε (k j) (v j)
  have hq_lt1 : ‖rmsNormEpsVec ε q‖ < 1 := (rmsnorm_eps_contraction_and_leakage hε).1 q
  have hk_lt1 : ∀ j, ‖rmsNormEpsVec ε (k j)‖ < 1 :=
    fun j => (rmsnorm_eps_contraction_and_leakage hε).1 (k j)
  have hzt_deriv : ∀ j : Fin T, HasDerivAt (fun t : ℝ => zt t j) (dz j) 0 := by
    intro j
    let R : EuclideanSpace ℝ (Fin F × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin F × Fin 2) :=
      LinearMap.toContinuousLinearMap (ropeFLin ω (pos i - pos j))
    have hRq : HasDerivAt (fun t : ℝ => ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q + t • u)))
        (ropeF ω (pos i - pos j) Dq) 0 := R.hasFDerivAt.comp_hasDerivAt 0 hq_rms.1
    have hin := hRq.inner ℝ (hk_rms j).1
    exact (hin.div_const s).congr_deriv (by
      simp only [zero_smul, add_zero]
      change (inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j) +
          inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j))) / s = dz j
      dsimp only [dz]; rw [add_comm])
  have hderiv_smax : ∀ j ∈ Win,
      HasDerivAt (fun t : ℝ => swaCausalSmax W (zt t) i j) (p j * (dz j - μ)) 0 := by
    intro j hj
    have hj_pred : i.val ≤ j.val + W ∧ j.val ≤ i.val := (Finset.mem_filter.mp hj).2
    set Z : ℝ := ∑ l ∈ Win, Real.exp (zt 0 l)
    have hZpos : 0 < Z := Finset.sum_pos (fun l _ => Real.exp_pos _) hWin_ne
    have hterm : ∀ l : Fin T,
        HasDerivAt (fun t : ℝ => Real.exp (zt t l)) (Real.exp (zt 0 l) * dz l) 0 :=
      fun l => (hzt_deriv l).exp
    have hsum : HasDerivAt (fun t : ℝ => ∑ l ∈ Win, Real.exp (zt t l))
        (∑ l ∈ Win, Real.exp (zt 0 l) * dz l) 0 :=
      HasDerivAt.fun_sum (u := Win) (fun l _ => hterm l)
    have hq := (hterm j).div hsum hZpos.ne'
    have hsm_eq : ∀ l ∈ Win, p l = Real.exp (zt 0 l) / Z := fun l hl => by
      unfold p swaCausalSmax; rw [if_pos (Finset.mem_filter.mp hl).2]; rfl
    have hμ_eq : (∑ l ∈ Win, Real.exp (zt 0 l) * dz l) / Z = μ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hsm_eq l hl]; ring
    have hval : (Real.exp (zt 0 j) * dz j * Z -
        Real.exp (zt 0 j) * ∑ l ∈ Win, Real.exp (zt 0 l) * dz l) / Z ^ 2 = p j * (dz j - μ) := by
      rw [hsm_eq j hj, ← hμ_eq]; field_simp [hZpos.ne']
    have hq' := hq.congr_deriv hval
    have heq : (fun t : ℝ => swaCausalSmax W (zt t) i j) =
        fun t : ℝ => Real.exp (zt t j) / ∑ l ∈ Win, Real.exp (zt t l) := by
      funext t; unfold swaCausalSmax; exact if_pos hj_pred
    rw [heq]; exact hq'
  have hderiv : HasDerivAt (fun t : ℝ => swaCausalAttnOut W (zt t) V i) Dout 0 := by
    have hsum := HasDerivAt.fun_sum (u := Win) fun j hj => (hderiv_smax j hj).smul_const (V j)
    have heq : (fun t : ℝ => swaCausalAttnOut W (zt t) V i) =
        fun t : ℝ => ∑ j ∈ Win, swaCausalSmax W (zt t) i j • V j := by
      funext t; unfold swaCausalAttnOut; symm
      refine Finset.sum_subset (Finset.subset_univ Win) fun j _ hj => ?_
      have h0 : swaCausalSmax W (zt t) i j = 0 := by
        unfold swaCausalSmax
        exact if_neg (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      rw [h0, zero_smul]
    rw [heq]; exact hsum
  have hdz_bd : ∀ j : Fin T, |dz j| ≤ (‖u‖ / rq + ‖v j‖ / rk j) / s := by
    intro j
    dsimp only [dz]
    rw [abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have h1 : |inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j))| ≤ ‖u‖ / rq := by
      calc |inner ℝ (ropeF ω (pos i - pos j) Dq) (rmsNormEpsVec ε (k j))|
          ≤ ‖ropeF ω (pos i - pos j) Dq‖ * ‖rmsNormEpsVec ε (k j)‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖Dq‖ * ‖rmsNormEpsVec ε (k j)‖ := by rw [hrope.1]
        _ ≤ (‖u‖ / rq) * 1 :=
            mul_le_mul hq_rms.2.2.2.2.1 (hk_lt1 j).le (norm_nonneg _) (by positivity)
        _ = ‖u‖ / rq := mul_one _
    have h2 : |inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j)| ≤ ‖v j‖ / rk j := by
      calc |inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)) (Dk j)|
          ≤ ‖ropeF ω (pos i - pos j) (rmsNormEpsVec ε q)‖ * ‖Dk j‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖rmsNormEpsVec ε q‖ * ‖Dk j‖ := by rw [hrope.1]
        _ ≤ 1 * (‖v j‖ / rk j) :=
            mul_le_mul hq_lt1.le (hk_rms j).2.2.2.2.1 (norm_nonneg _) (by norm_num)
        _ = ‖v j‖ / rk j := one_mul _
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hjac := swa_attn_score_jacobian_and_lipschitz W i (zt 0) dz V hV
  have hbase : ‖Dout‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (dz j) ^ 2) :=
    le_trans hjac.2.2.2.2.1 hjac.2.2.2.2.2
  have hbd_r : ‖Dout‖ ≤ (B_v / (s * Real.sqrt 2)) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) := by
    have hsum_le : ∑ j ∈ Win, (dz j) ^ 2 ≤
        (s⁻¹) ^ 2 * ∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have habs := hdz_bd j
      have hsq : (dz j) ^ 2 ≤ ((‖u‖ / rq + ‖v j‖ / rk j) / s) ^ 2 := by
        nlinarith [sq_abs (dz j), abs_nonneg (dz j)]
      exact hsq.trans_eq (by ring)
    have hsqrt : Real.sqrt (∑ j ∈ Win, (dz j) ^ 2) ≤
        s⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) := by
      calc Real.sqrt (∑ j ∈ Win, (dz j) ^ 2)
          ≤ Real.sqrt ((s⁻¹) ^ 2 * ∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) :=
            Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt ((s⁻¹) ^ 2) * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = s⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
    calc ‖Dout‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (dz j) ^ 2) := hbase
      _ ≤ (B_v / Real.sqrt 2) * (s⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (B_v / (s * Real.sqrt 2)) * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) := by
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs.ne', hs2]
  have hbd_unif : ‖Dout‖ ≤ (B_v / (s * Real.sqrt (2 * ε))) *
      Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2) := by
    have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsum_le : ∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2 ≤
        (Real.sqrt ε)⁻¹ ^ 2 * ∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : ‖u‖ / rq + ‖v j‖ / rk j ≤ (‖u‖ + ‖v j‖) / Real.sqrt ε := by
        have := add_le_add hq_rms.2.2.2.2.2 (hk_rms j).2.2.2.2.2
        linarith [show ‖u‖ / Real.sqrt ε + ‖v j‖ / Real.sqrt ε =
          (‖u‖ + ‖v j‖) / Real.sqrt ε by ring]
      have hnn : 0 ≤ ‖u‖ / rq + ‖v j‖ / rk j := by positivity
      have hsq : (‖u‖ / rq + ‖v j‖ / rk j) ^ 2 ≤ ((‖u‖ + ‖v j‖) / Real.sqrt ε) ^ 2 :=
        pow_le_pow_left₀ hnn h1 2
      exact hsq.trans_eq (by ring)
    have hsqrt : Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) ≤
        (Real.sqrt ε)⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2) := by
      calc Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2)
          ≤ Real.sqrt ((Real.sqrt ε)⁻¹ ^ 2 * ∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2) :=
            Real.sqrt_le_sqrt hsum_le
        _ = (Real.sqrt ε)⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc ‖Dout‖
        ≤ (B_v / (s * Real.sqrt 2)) * Real.sqrt (∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2) := hbd_r
      _ ≤ (B_v / (s * Real.sqrt 2)) *
            ((Real.sqrt ε)⁻¹ * Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (B_v / (s * Real.sqrt (2 * ε))) * Real.sqrt (∑ j ∈ Win, (‖u‖ + ‖v j‖) ^ 2) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ε]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hs.ne', hs2, hsqε_pos.ne']
  have hshift : ∀ Δ Δ' : ℝ, ∀ j : Fin T,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) / s| ≤
        ω_max * |Δ - Δ'| / s := by
    intro Δ Δ' j
    rw [← sub_div, abs_div, abs_of_pos hs]
    refine div_le_div_of_nonneg_right ?_ hs.le
    calc |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j)) -
            inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε q)) (rmsNormEpsVec ε (k j))|
        ≤ ω_max * |Δ - Δ'| * ‖rmsNormEpsVec ε q‖ * ‖rmsNormEpsVec ε (k j)‖ :=
          hrope.2.2.2.2.2 Δ Δ' (rmsNormEpsVec ε q) (rmsNormEpsVec ε (k j))
      _ ≤ ω_max * |Δ - Δ'| * 1 * 1 := by
          have h1 : ω_max * |Δ - Δ'| * ‖rmsNormEpsVec ε q‖ ≤ ω_max * |Δ - Δ'| * 1 :=
            mul_le_mul_of_nonneg_left hq_lt1.le (by positivity)
          have h2 : ω_max * |Δ - Δ'| * ‖rmsNormEpsVec ε q‖ * ‖rmsNormEpsVec ε (k j)‖ ≤
              ω_max * |Δ - Δ'| * 1 * 1 :=
            mul_le_mul h1 (hk_lt1 j).le (norm_nonneg _) (by positivity)
          exact h2
      _ = ω_max * |Δ - Δ'| := by ring
  exact ⟨hderiv, hbd_r, hbd_unif, hshift⟩

end QKNormRoPESWA

/-! ### 4. Concrete Quantitative Witnesses (`qknorm_rope_swa_a34_witness`) -/

section Witnesses

/-- **A34 Theorem 4 (Concrete Quantitative Witnesses — Opens Round 26, 168th Lean File!)**:
1. `QK-Norm` on `ℝ²` (`ε = 1, s = √2, q = (1, 0), k = (0, 1)`):
   orthogonal (`u = (0, 1)`) `|dz| ≤ 1/2` vs radial (`u = q = (1, 0)`) `|dz| ≤ 1/4`;
2. `F = 2` distinct-frequency `RoPE` (`ω = ![1, 1/4]`, `ω_max = 1`, `q = (1, 0, 0, 1)`):
   exact `SO(2)²` norm preservation, orthogonality, generator bound, & shift Lipschitz;
3. `T = 4, W = 1, i = 2, F = 1, ε = 1, s = √2, B_v = 1`:
   `‖D_out‖ ≤ 1` and position-shift logit diff `≤ |Δ - Δ'| / √2`! -/
theorem qknorm_rope_swa_a34_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let k : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := Real.sqrt (‖k‖ ^ 2 + 1)
     let Dq_o := rq⁻¹ • (k - ((rq ^ 2)⁻¹ * inner ℝ q k) • q)
     let Dq_r := rq⁻¹ • (q - ((rq ^ 2)⁻¹ * inner ℝ q q) • q)
     |(inner ℝ Dq_o (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 2 ∧
     |(inner ℝ Dq_r (rmsNormEpsVec 1 k) + inner ℝ (rmsNormEpsVec 1 q) (0 : EuclideanSpace ℝ (Fin 2))) /
       Real.sqrt 2| ≤ 1 / 4) ∧
    (let e22 := (WithLp.equiv 2 (Fin 2 × Fin 2 → ℝ)).symm
     let ω : Fin 2 → ℝ := ![1, 1 / 4]
     let q : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
       e22 fun p => if p = (0, 0) ∨ p = (1, 1) then 1 else 0
     ∀ Δ Δ' : ℝ,
       ‖ropeF ω Δ q‖ = ‖q‖ ∧
       inner ℝ (ropeF ω Δ q) (ropeGenF ω Δ q) = 0 ∧
       ‖ropeGenF ω Δ q‖ ≤ ‖q‖ ∧
       ‖ropeF ω Δ q - ropeF ω Δ' q‖ ≤ |Δ - Δ'| * ‖q‖) ∧
    (let e12 := (WithLp.equiv 2 (Fin 1 × Fin 2 → ℝ)).symm
     let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let ω : Fin 1 → ℝ := ![1]
     let q : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 0 then 1 else 0
     let u : EuclideanSpace ℝ (Fin 1 × Fin 2) := e12 fun p => if p.2 = 1 then 1 else 0
     let k : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => u
     let v : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) := fun _ => q
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let Win := swaWin (T := 4) 1 2
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk : Fin 4 → ℝ := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk : Fin 4 → EuclideanSpace ℝ (Fin 1 × Fin 2) :=
       fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 : Fin 4 → ℝ := fun j =>
       inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz : Fin 4 → ℝ := fun j =>
       (inner ℝ (ropeF ω (pos 2 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 2 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 2
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 1 ∧
     ∀ Δ Δ' : ℝ,
       |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2 -
         inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k 1)) / Real.sqrt 2| ≤
         |Δ - Δ'| / Real.sqrt 2) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro e2 q k rq rk Dq_o Dq_r
    have hq_norm : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q, e2]
      nlinarith [norm_nonneg q]
    have hk_norm : ‖k‖ = 1 := by
      have hsq : ‖k‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [k, e2]
      nlinarith [norm_nonneg k]
    have hrq : rq = Real.sqrt 2 := by dsimp only [rq]; rw [hq_norm]; norm_num
    have ho := (qknorm_logit_exact_jacobian_and_damping (ε := 1) (s := Real.sqrt 2)
      (by norm_num) hs2_pos q k k 0).2.1
    have hr := (qknorm_logit_exact_jacobian_and_damping (ε := 1) (s := Real.sqrt 2)
      (by norm_num) hs2_pos q k q 0).2.2.2.1 rfl rfl
    refine ⟨?_, ?_⟩
    · have h0 : (rk⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) -
          ((rk ^ 2)⁻¹ * inner ℝ k 0) • k)) = 0 := by simp
      rw [h0] at ho
      exact ho.trans_eq (by
        rw [hk_norm, hq_norm, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num]
        simp; field_simp [hs2_pos.ne']; linarith)
    · have h0 : (rk⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)) -
          ((rk ^ 2)⁻¹ * inner ℝ k 0) • k)) = 0 := by simp
      rw [h0] at hr
      exact hr.trans_eq (by
        rw [hq_norm, show (1 : ℝ) ^ 2 + 1 = 2 by norm_num, pow_succ, hs2_sq]
        field_simp [hs2_pos.ne']; linarith)
  · intro e22 ω q Δ Δ'
    have hω : ∀ f : Fin 2, |ω f| ≤ (1 : ℝ) := fun f => by fin_cases f <;> norm_num [ω]
    have hr := rope_angular_deriv_and_shift_sensitivity ω (by norm_num : (0 : ℝ) ≤ 1) hω
    exact ⟨hr.1 Δ q, hr.2.2.1 Δ q, by simpa using hr.2.2.2.1 Δ q,
      by simpa using hr.2.2.2.2.1 Δ Δ' q⟩
  · intro e12 e2 ω q u k v V pos Win rq rk Dq Dk z0 dz p μ
    have hω : ∀ f : Fin 1, |ω f| ≤ (1 : ℝ) := fun f => by fin_cases f; norm_num [ω]
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hV : ∀ j ∈ Win, ‖V j‖ ≤ (1 : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · have hsq : ‖V 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e2]
        nlinarith [norm_nonneg (V 1)]
      · have hsq : ‖V 2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e2]
        nlinarith [norm_nonneg (V 2)]
    have hq_norm : ‖q‖ = 1 := by
      have hsq : ‖q‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
        simp [q, e12]
      nlinarith [norm_nonneg q]
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
        simp [u, e12]
      nlinarith [norm_nonneg u]
    have hth := qknorm_rope_swa_output_jacobian_bound (T := 4) (F := 1) (d_v := 2) 1 2 ω
      (by norm_num : (0 : ℝ) ≤ 1) hω (by norm_num : (0 : ℝ) < 1) hs2_pos pos q u k v V hV
    refine ⟨?_, fun Δ Δ' => by simpa using hth.2.2.2 Δ Δ' 1⟩
    have hb := hth.2.1
    have hsum : ∑ j ∈ Win, (‖u‖ / rq + ‖v j‖ / rk j) ^ 2 = 4 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
      simp only [v, k, rk, rq, hu_norm, hq_norm]
      have hval : (1 / Real.sqrt (1 ^ 2 + 1) + 1 / Real.sqrt (1 ^ 2 + 1)) ^ 2 = 2 := by
        have h1 : Real.sqrt (1 ^ 2 + 1) = Real.sqrt 2 := by norm_num
        rw [h1]; field_simp [hs2_pos.ne']; linarith
      linarith
    have hbd_eq : (1 / (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt 4 = 1 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4, show Real.sqrt 2 * Real.sqrt 2 = 2 by nlinarith [hs2_sq]]; norm_num
    rw [hsum] at hb
    simpa only [Win, rq, rk, Dq, Dk, z0, dz, p, μ, zero_smul, add_zero] using hb.trans_eq hbd_eq

end Witnesses

end TheoryLab.NNSubRiemannian
