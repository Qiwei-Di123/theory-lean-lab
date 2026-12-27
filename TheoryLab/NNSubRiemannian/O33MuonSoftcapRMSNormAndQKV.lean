import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# O33 (`O32 × A32 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **161st Lean file!**):
# `Muon`-Trained Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → Linear` Pre-Norm Jacobian Chain & Triple-Ball Soft-Cap `Q/K/V` Sensitivity

Advances Round 24 (`A32 → O33 → D32 → M33`) by coupling `A32`
(`softcap_swa_score_jacobian_and_damping`, `rmsnorm_eps_jacobian_and_contraction`) with
`O25.muon_multistep_spectral_envelope` and `O29.rectMatToEuclLin`:

1. **`Muon`-Trained Soft-Capped `SWA` Score-to-Output Jacobian (`muon_softcap_swa_jacobian_bound`)**:
   - Rectangular `W_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ` inside `1 / λ_v`, values
     `V t j = rectMatToEuclLin (W_V t) (x j)` with `‖x j‖ ≤ R_x` on `Win = swaWin W i`,
     softcap `c > 0`, and `∀ j ∈ Win, 1 / cosh (z j / c) ^ 2 ≤ κ`:
     proves for ALL `t : ℕ` exact `HasDerivAt`,
     `‖D_sc t‖ ≤ (R_x * κ / (√2 * λ_v)) * √(∑ j ∈ Win, (u j)²) ≤ (R_x / (√2 * λ_v)) * √(∑ j ∈ Win, (u j)²)`,
     universal `4 e^{-2|x|}` outlier decay, AND sliding-window softcap anti-collapse cap!

2. **End-to-End `RMSNorm-ε → Muon Linear` Pre-Norm Jacobian Chain (`muon_rmsnorm_linear_jacobian_chain`)**:
   - Rectangular `W : ℕ → Matrix (Fin m) (Fin d) ℝ` inside `1 / λ`, `ε > 0`, `r = √(‖x‖² + ε)`:
     proves exact `HasDerivAt (s ↦ rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (D_lin t) 0`,
     global bound `‖D_lin t‖ ≤ ‖v‖ / (λ * r) ≤ ‖v‖ / (λ * √ε)` for ALL `t : ℕ`, AND
     radial damping `‖D_lin t‖ ≤ ε * ‖x‖ / (λ * r ^ 3)` when `v = x`!

3. **Triple-Ball Rectangular `Muon` Soft-Capped `SWA` `Q/K/V` Sensitivity
   (`muon_softcap_swa_qkv_jacobian_bound`)**:
   - Rectangular `W_Q, W_K ∈ ℝ^{d_k × d}, W_V ∈ ℝ^{d_v × d}` inside `1/λ_q, 1/λ_k, 1/λ_v` with
     outlier damping `1 / cosh (z t j / c) ^ 2 ≤ κ` on `Win`: proves
     `‖D_sc t‖ ≤ (R_x * R_k * κ * √(min T (W + 1))) / (√2 * λ_v * λ_q * λ_k) * δ_q`
     (both context-length-independent once `T ≥ W + 1` AND exponentially damped on outliers!)!

4. **Concrete Quantitative Witnesses (`muon_softcap_rmsnorm_o33_witness`)**:
   - Nonzero rectangular `W_V ∈ ℝ^{3 × 2}` (`T = 4, W = 1, i = 2, c = 1, λ_v = 1/2, R_x = 1, z = ![0, 10, 10, 0]`):
     `κ = 4 e^{-20} → ‖D_sc t‖ ≤ 8 e^{-20} < 1 / 500` for ALL `t : ℕ`;
   - Nonzero rectangular `W ∈ ℝ^{3 × 2}` (`λ = 1/2, ε = 1, x = e ![1, 0]`):
     orthogonal `‖D_lin t‖ ≤ √2`, radial `‖D_lin t‖ ≤ 1 / √2` for ALL `t : ℕ`;
   - Triple-ball nonzero rectangular `W_Q, W_K, W_V ∈ ℝ^{3 × 2}`
     (`T = 5, W = 1, λ_* = 1, R_x = R_k = 1, δ_q = 1/2, z = ![0, 10, 10, 10, 0]`):
     `‖D_sc t‖ ≤ 2 e^{-20} < 1 / 2000` for ALL `t : ℕ`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Muon`-Trained Soft-Capped `SWA` Jacobian (`O25 × O29 × A32`) -/

section MuonSoftcapSWA

/-- **O33 Theorem 1 (`Muon`-Trained Rectangular Soft-Capped `SWA` Score-to-Output Jacobian)**:
For rectangular `W_V ∈ ℝ^{d_v × d}` inside `1 / λ_v` and `‖x j‖ ≤ R_x` on `Win`. -/
theorem muon_softcap_swa_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x0 : ℝ, 1 / Real.cosh x0 ^ 2 ≤ 4 * Real.exp (-2 * |x0|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1))) := by
  intro Win zsc psc w μsc V Dsc
  have hspec : ∀ t : ℕ, SpecLe (W_V t) (1 / lam_v) :=
    (muon_multistep_spectral_envelope W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV).2 hRv0
  have hV_bd : ∀ t : ℕ, ∀ j ∈ Win, ‖V t j‖ ≤ R_x / lam_v := fun t j hj => by
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) (x j)
    have h2 := mul_le_mul_of_nonneg_left (hx j hj) (by positivity : 0 ≤ 1 / lam_v)
    linarith [show (1 / lam_v) * R_x = R_x / lam_v by ring]
  have hth := fun t => softcap_swa_score_jacobian_and_damping W i hc z u (V t) (hV_bd t) hκ
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨hspec, fun t => (hth t).1, fun t => ?_, fun t => ?_,
    fun x0 => (sech_sq_bounds x0).2.2, (hth 0).2.2.2.2⟩
  · have hb := (hth t).2.1
    have heq : R_x / lam_v / Real.sqrt 2 * κ = R_x * κ / (Real.sqrt 2 * lam_v) := by
      field_simp [hlam_v.ne', hs_ne]
    rwa [heq] at hb
  · have hb := (hth t).2.2.1
    have heq : R_x / lam_v / Real.sqrt 2 = R_x / (Real.sqrt 2 * lam_v) := by
      field_simp [hlam_v.ne', hs_ne]
    rwa [heq] at hb

end MuonSoftcapSWA

/-! ### 2. End-to-End `RMSNorm-ε → Muon Linear` Pre-Norm Jacobian Chain (`O25 × O29 × A32`) -/

section MuonRMSNormChain

/-- **O33 Theorem 2 (End-to-End `RMSNorm-ε → Muon Linear` Pre-Norm Jacobian Chain)**:
Couples rectangular `W ∈ ℝ^{m × d}` inside `1 / λ` with `A32.rmsnorm_eps_jacobian_and_contraction`
for ALL `t : ℕ` and ALL `x, v : EuclideanSpace ℝ (Fin d)`. -/
theorem muon_rmsnorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * r)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε)) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ ε * ‖x‖ / (lam * r ^ 3)) := by
  intro r Drms Dlin
  have hspec : ∀ t : ℕ, SpecLe (W t) (1 / lam) :=
    (muon_multistep_spectral_envelope W U hη hlam hηlam hW0 hU hstep).2 hR₀
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  have hlin_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0 := by
    intro t
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearMap.toContinuousLinearMap (rectMatToEuclLin (W t))
    exact L.hasFDerivAt.comp_hasDerivAt 0 hrms.1
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖x‖])
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine ⟨hspec, hlin_deriv, ?_, ?_, ?_⟩
  · intro t
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) Drms
    have h2 := mul_le_mul_of_nonneg_left hrms.2.2.2.2.1 (by positivity : 0 ≤ 1 / lam)
    have heq : (1 / lam) * (‖v‖ / r) = ‖v‖ / (lam * r) := by field_simp [hlam.ne', hr_pos.ne']
    linarith
  · intro t
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) Drms
    have h2 := mul_le_mul_of_nonneg_left (le_trans hrms.2.2.2.2.1 hrms.2.2.2.2.2)
      (by positivity : 0 ≤ 1 / lam)
    have heq : (1 / lam) * (‖v‖ / Real.sqrt ε) = ‖v‖ / (lam * Real.sqrt ε) := by
      field_simp [hlam.ne', hsqrt_pos.ne']
    linarith
  · intro hvx t
    have hrad := (hrms.2.2.1 hvx).2.1
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) Drms
    rw [hrad] at h1
    have heq : (1 / lam) * (ε * ‖x‖ / r ^ 3) = ε * ‖x‖ / (lam * r ^ 3) := by
      field_simp [hlam.ne', hr_pos.ne']
    rwa [heq] at h1

end MuonRMSNormChain

/-! ### 3. Triple-Ball Rectangular `Muon` Soft-Capped `SWA` `Q/K/V` Sensitivity -/

section MuonSoftcapSWAQKV

/-- **O33 Theorem 3 (Triple-Ball Rectangular `Muon` Soft-Capped `SWA` `Q/K/V` Sensitivity)**:
Combines `O32.card_swaWin_le_min` with `A32.softcap_swa_score_jacobian_and_damping` across
rectangular `W_Q, W_K ∈ ℝ^{d_k × d}` and `W_V ∈ ℝ^{d_v × d}` inside `1/λ_q, 1/λ_k, 1/λ_v`. -/
theorem muon_softcap_swa_qkv_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        swaCausalAttnOut W (fun m => logitSoftcap27 c (z t m + s * u t m)) (V t) i) (Dsc t) 0) ∧
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) := by
  intro Win u psc w μsc V Dsc
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hδq_nn : 0 ≤ δ_q := le_trans (norm_nonneg Δq) hΔq
  have hRk_nn : 0 ≤ R_k := le_trans (norm_nonneg (k i)) (hk i hi_mem)
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have hκ_nn : 0 ≤ κ := le_trans (sech_sq_bounds (z 0 i / c)).1.le (hκ 0 i hi_mem)
  have hspecQ := (muon_multistep_spectral_envelope W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ).2 hRq0
  have hspecK := (muon_multistep_spectral_envelope W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK).2 hRk0
  have hmuon := fun t =>
    muon_softcap_swa_jacobian_bound W i W_V U_V hη_v hlam_v hηlam_v hWV0 hRv0 hUV hstepV
      hc (z t) (u t) x hx (hκ t)
  refine ⟨fun t => (hmuon t).2.1 t, fun t => ?_⟩
  have hu_bd : ∀ j ∈ Win, |u t j| ≤ δ_q * R_k / (lam_q * lam_k) := fun j hj => by
    have hqn : ‖rectMatToEuclLin (W_Q t) Δq‖ ≤ δ_q / lam_q := by
      have h1 := specLe_norm_rectMatToEuclLin (hspecQ t) Δq
      have h2 := mul_le_mul_of_nonneg_left hΔq (by positivity : 0 ≤ 1 / lam_q)
      linarith [show (1 / lam_q) * δ_q = δ_q / lam_q by ring]
    have hkn : ‖rectMatToEuclLin (W_K t) (k j)‖ ≤ R_k / lam_k := by
      have h1 := specLe_norm_rectMatToEuclLin (hspecK t) (k j)
      have h2 := mul_le_mul_of_nonneg_left (hk j hj) (by positivity : 0 ≤ 1 / lam_k)
      linarith [show (1 / lam_k) * R_k = R_k / lam_k by ring]
    calc |u t j|
        ≤ ‖rectMatToEuclLin (W_Q t) Δq‖ * ‖rectMatToEuclLin (W_K t) (k j)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (δ_q / lam_q) * (R_k / lam_k) := mul_le_mul hqn hkn (norm_nonneg _) (by positivity)
      _ = δ_q * R_k / (lam_q * lam_k) := by ring
  set Umax : ℝ := δ_q * R_k / (lam_q * lam_k)
  have hUmax_nn : 0 ≤ Umax := by positivity
  have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_swaWin_le_min W i
  have hsum_sq : ∑ j ∈ Win, (u t j) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2 := by
    calc ∑ j ∈ Win, (u t j) ^ 2
        ≤ ∑ _j ∈ Win, Umax ^ 2 := Finset.sum_le_sum fun j hj => by
          have habs := hu_bd j hj
          nlinarith [sq_abs (u t j), abs_nonneg (u t j)]
      _ = (Win.card : ℝ) * Umax ^ 2 := by simp
      _ ≤ ((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg Umax)
  have hsqrt : Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) ≤
      Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax := by
    calc Real.sqrt (∑ j ∈ Win, (u t j) ^ 2)
        ≤ Real.sqrt (((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Real.sqrt (Umax ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax := by rw [Real.sqrt_sq hUmax_nn]
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc ‖Dsc t‖
      ≤ (R_x * κ / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) :=
        (hmuon t).2.2.1 t
    _ ≤ (R_x * κ / (Real.sqrt 2 * lam_v)) * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
          (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q := by
        dsimp only [Umax]
        field_simp [hs_ne, hlam_v.ne', hlam_q.ne', hlam_k.ne']

end MuonSoftcapSWAQKV

/-! ### 4. Concrete Quantitative Witnesses (`muon_softcap_rmsnorm_o33_witness`) -/

section Witnesses

private def rectEmbedO33 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_o33 : SpecLe rectEmbedO33 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedO33]
  norm_num

private lemma specLe_smul_o33 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **O33 Theorem 4 (Concrete Quantitative Witnesses — 161st Lean File!)**:
All 3 witnesses use **nonzero rectangular matrices `ℝ^{3 × 2}`**:
1. Soft-capped `SWA` outlier damping (`T = 4, W = 1, i = 2, c = 1, λ_v = 1/2, z = ![0,10,10,0]`):
   `‖D_sc t‖ ≤ 8 e^{-20} < 1 / 500` for ALL `t : ℕ`!
2. `RMSNorm-ε → Muon Linear` (`λ = 1/2, ε = 1, x = e ![1, 0]`):
   orthogonal `‖D_lin t‖ ≤ √2` and radial `‖D_lin t‖ ≤ 1 / √2` for ALL `t : ℕ`!
3. Triple-ball soft-capped `SWA` `Q/K/V` (`T = 5, W = 1, λ_* = 1, δ_q = 1/2, z = ![0,10,10,10,0]`):
   `‖D_sc t‖ ≤ 2 e^{-20} < 1 / 2000` for ALL `t : ℕ`! -/
theorem muon_softcap_rmsnorm_o33_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V t) (x j)‖ ≤
         8 * Real.exp (-20) ∧ 8 * Real.exp (-20) < (1 : ℝ) / 500) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbedO33
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ∀ t : ℕ,
       ‖rectMatToEuclLin (W t) D_orth‖ ≤ Real.sqrt 2 ∧
       ‖rectMatToEuclLin (W t) D_rad‖ ≤ 1 / Real.sqrt 2) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbedO33
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (psc t j * (w t j - μsc t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤
         2 * Real.exp (-20) ∧ 2 * Real.exp (-20) < (1 : ℝ) / 2000) := by
  have he20 : (4000 : ℝ) < Real.exp 20 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← hpow]
    have h1 : (2 : ℝ) ^ 20 < (Real.exp 1) ^ 20 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h1 ⊢; linarith
  have hsmall8 : 8 * Real.exp (-20) < (1 : ℝ) / 500 := by
    rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.exp_neg]
    calc 8 * (Real.exp 20)⁻¹ = 8 / Real.exp 20 := by ring
      _ < 1 / 500 := by rw [div_lt_div_iff₀ (Real.exp_pos 20) (by norm_num)]; linarith
  have hsmall2 : 2 * Real.exp (-20) < (1 : ℝ) / 2000 := by
    rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.exp_neg]
    calc 2 * (Real.exp 20)⁻¹ = 2 / Real.exp 20 := by ring
      _ < 1 / 2000 := by rw [div_lt_div_iff₀ (Real.exp_pos 20) (by norm_num)]; linarith
  have hW2_spec : SpecLe ((2 : ℝ) • rectEmbedO33) 2 := by
    simpa using specLe_smul_o33 specLe_rectEmbed32_o33 (by norm_num : (0 : ℝ) ≤ 2)
  have hstep2 : ∀ t : ℕ, ((2 : ℝ) • rectEmbedO33) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectEmbedO33) + (1 : ℝ) • rectEmbedO33 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hstep1 : ∀ t : ℕ, rectEmbedO33 =
      (1 - (1 : ℝ) * 1) • rectEmbedO33 + (1 : ℝ) • rectEmbedO33 := by
    intro t; ext r c; simp
  refine ⟨?_, ?_, ?_⟩
  · intro e2 W_V z u x Win psc w μsc
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · have hsq : ‖x 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 1)]
      · have hsq : ‖x 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 2)]
    have hκ : ∀ j ∈ Win, 1 / Real.cosh (z j / 1) ^ 2 ≤ 4 * Real.exp (-20) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · simpa only [z, Matrix.cons_val_one, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
      · simpa only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
    have hth := muon_softcap_swa_jacobian_bound (T := 4) (d := 2) (d_v := 3) 1 2 W_V
      (fun _ => rectEmbedO33) (η_v := 1) (lam_v := 1 / 2) (R_v0 := 2) (c := 1) (R_x := 1)
      (κ := 4 * Real.exp (-20)) (by norm_num) (by norm_num) (by norm_num) hW2_spec (by norm_num)
      (fun _ => specLe_rectEmbed32_o33) hstep2 (by norm_num) z u x hx hκ
    have hu_sq : ∑ j ∈ Win, (u j) ^ 2 = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; simp [u]; norm_num
    intro t
    refine ⟨?_, hsmall8⟩
    have hb := hth.2.2.1 t
    rw [hu_sq] at hb
    have hval : 1 * (4 * Real.exp (-20)) / (Real.sqrt 2 * (1 / 2)) * Real.sqrt 2 =
        8 * Real.exp (-20) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]; ring
    exact hb.trans_eq hval
  · intro e2 W x v_orth r D_orth D_rad
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
      nlinarith [norm_nonneg x]
    have hv_norm : ‖v_orth‖ = 1 := by
      have hsq : ‖v_orth‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_orth, e2]
      nlinarith [norm_nonneg v_orth]
    have hr_eq : r = Real.sqrt 2 := by dsimp only [r]; rw [hx_norm]; norm_num
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have ho := muon_rmsnorm_linear_jacobian_chain W (fun _ => rectEmbedO33)
      (η := 1) (lam := 1 / 2) (R₀ := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW2_spec (by norm_num) (fun _ => specLe_rectEmbed32_o33) hstep2 (by norm_num) x v_orth
    have hr := muon_rmsnorm_linear_jacobian_chain W (fun _ => rectEmbedO33)
      (η := 1) (lam := 1 / 2) (R₀ := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW2_spec (by norm_num) (fun _ => specLe_rectEmbed32_o33) hstep2 (by norm_num) x x
    intro t
    refine ⟨?_, ?_⟩
    · have hb := ho.2.2.1 t
      have hval : ‖v_orth‖ / ((1 / 2) * r) = Real.sqrt 2 := by
        rw [hv_norm, hr_eq]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hs]; linarith
      exact hb.trans_eq hval
    · have hb := hr.2.2.2.2 rfl t
      have hval : 1 * ‖x‖ / ((1 / 2) * r ^ 3) = 1 / Real.sqrt 2 := by
        rw [hx_norm, hr_eq, pow_succ, Real.sq_sqrt (by norm_num)]
        field_simp [hs]
      exact hb.trans_eq hval
  · intro e2 W_Q z Δq k x Win u psc w μsc
    have hWin : Win = ({2, 3} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hΔq : ‖Δq‖ ≤ (1 / 2 : ℝ) := by
      have hsq : ‖Δq‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Δq, e2]
      nlinarith [norm_nonneg Δq]
    have hk : ∀ j ∈ Win, ‖k j‖ ≤ (1 : ℝ) := fun _ _ => by
      have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [norm_nonneg (e2 ![1, 0])]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
      have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [norm_nonneg (e2 ![0, 1])]
    have hκ : ∀ t : ℕ, ∀ j ∈ Win, 1 / Real.cosh (z t j / 1) ^ 2 ≤ 4 * Real.exp (-20) := by
      intro _ j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 2 ∨ j = 3) with rfl | rfl
      · simpa only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
      · simpa only [z, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
    have hth := muon_softcap_swa_qkv_jacobian_bound (T := 5) (d := 2) (d_k := 3) (d_v := 3) 1 3
      W_Q W_Q W_Q W_Q W_Q W_Q
      (η_q := 1) (lam_q := 1) (R_q0 := 1)
      (η_k := 1) (lam_k := 1) (R_k0 := 1)
      (η_v := 1) (lam_v := 1) (R_v0 := 1)
      (c := 1) (R_x := 1) (R_k := 1) (δ_q := 1 / 2) (κ := 4 * Real.exp (-20))
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32_o33 (by norm_num)
      (fun _ => specLe_rectEmbed32_o33) hstep1
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32_o33 (by norm_num)
      (fun _ => specLe_rectEmbed32_o33) hstep1
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32_o33 (by norm_num)
      (fun _ => specLe_rectEmbed32_o33) hstep1
      (by norm_num) z hκ Δq hΔq k x hk hx
    intro t
    refine ⟨?_, hsmall2⟩
    have hb := hth.2 t
    have hval : (1 * 1 * (4 * Real.exp (-20)) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * 1 * 1 * 1) * (1 / 2) = 2 * Real.exp (-20) := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hmin]; field_simp [hs]; ring
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
