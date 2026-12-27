import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A34QKNormRoPEJacAndSWA
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# O35 (`O34 × O25 × O29 × A34 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **169th Lean file!**):
# `Muon`-Trained `QK-Norm` Score Sensitivity, `QK-Norm + RoPE + SWA` Context-Independent `Q/K/V` Output Jacobian & `RoPE` Shift Law

Advances Round 26 (`A34 → O35 → D34 → M35`) by coupling `A34`
(`qknorm_logit_exact_jacobian_and_damping`, `rope_angular_deriv_and_shift_sensitivity`,
`qknorm_rope_swa_output_jacobian_bound`) with `O25.muon_multistep_spectral_envelope`,
`O29.rectMatToEuclLin`, and `O32.card_swaWin_le_min`:

1. **`muon_qknorm_logit_jacobian_bound`**:
   - Rectangular `W_Q, W_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ` inside `1/λ_q, 1/λ_k`,
     `ε > 0, s > 0`: proves exact `HasDerivAt` and **`|dz t| ≤ (‖δ_q‖ / λ_q + ‖δ_k‖ / λ_k) / (s √ε)`**
     (zero `‖x_q‖` or `‖x_k‖` input-norm factor!) for ALL `t : ℕ`!

2. **`muon_qknorm_rope_swa_qkv_jacobian_bound`**:
   - Triple-ball rectangular `W_Q, W_K ∈ ℝ^{(F×2) × d}`, `W_V ∈ ℝ^{d_v × d}` inside
     `1/λ_q, 1/λ_k, 1/λ_v` with `‖x j‖ ≤ R_x` and `‖δ_k j‖ ≤ δ_k_max` on `Win = swaWin W i`:
     proves exact `HasDerivAt` under simultaneous `(x_q + τ δ_q, x_k j + τ δ_k j)` perturbation
     and **`‖D_out t‖ ≤ (R_x * √(min T (W + 1)) / (s * λ_v * √(2 ε))) * (‖δ_q‖ / λ_q + δ_k_max / λ_k)`**
     (zero `R_k` blowup AND context-length-independent once `T ≥ W + 1`!) for ALL `t : ℕ`!

3. **`muon_qknorm_rope_shift_stability`**:
   - For ANY `W_Q, W_K ∈ ℝ^{(F×2) × d}`, ANY `x_q, x_k`, `|ω f| ≤ ω_max`, and ALL `Δ, Δ' : ℝ`:
     **`|z(Δ) - z(Δ')| ≤ ω_max * |Δ - Δ'| / s`** (independent of BOTH weight norms and input norms!).

4. **Concrete Quantitative Witnesses (`muon_qknorm_rope_swa_o35_witness`)**:
   - Distinct nonzero rectangular `W_Q ≠ W_K ∈ ℝ^{(1×2) × 2}` and `W_V ∈ ℝ^{3 × 2}` inside `1/λ_*`,
     `T = 5, W = 1, i = 3, s = √2, ε = 1`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Muon`-Trained `QK-Norm` Attention Score Sensitivity (`O25 × O29 × A34`) -/

section MuonQKNormLogit

/-- **O35 Theorem 1 (`Muon`-Trained Rectangular `QK-Norm` Score Jacobian Bound)**:
Zero `‖x_q‖` or `‖x_k‖` input-norm dependence! -/
theorem muon_qknorm_logit_jacobian_bound {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (1 / lam_q) ∧ SpecLe (W_K t) (1 / lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (‖δ_q‖ / lam_q + ‖δ_k‖ / lam_k) / (s * Real.sqrt ε)) := by
  intro q k u v rq rk Dq Dk dz
  have hsq := (muon_multistep_spectral_envelope W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ).2 hRq0
  have hsk := (muon_multistep_spectral_envelope W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK).2 hRk0
  have hth := fun t => qknorm_logit_exact_jacobian_and_damping hε hs (q t) (k t) (u t) (v t)
  refine ⟨fun t => ⟨hsq t, hsk t⟩, ?_, ?_⟩
  · intro t
    have heq : (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) =
        fun τ : ℝ =>
          inner ℝ (rmsNormEpsVec ε (q t + τ • u t)) (rmsNormEpsVec ε (k t + τ • v t)) / s := by
      funext τ; simp only [q, k, u, v, map_add, map_smul]
    rw [heq]; exact (hth t).1
  · intro t
    have hu_bd : ‖u t‖ ≤ ‖δ_q‖ / lam_q := by
      have h1 := specLe_norm_rectMatToEuclLin (hsq t) δ_q
      linarith [show (1 / lam_q) * ‖δ_q‖ = ‖δ_q‖ / lam_q by ring]
    have hv_bd : ‖v t‖ ≤ ‖δ_k‖ / lam_k := by
      have h1 := specLe_norm_rectMatToEuclLin (hsk t) δ_k
      linarith [show (1 / lam_k) * ‖δ_k‖ = ‖δ_k‖ / lam_k by ring]
    exact le_trans (hth t).2.2.1 (div_le_div_of_nonneg_right (add_le_add hu_bd hv_bd) (by positivity))

end MuonQKNormLogit

/-! ### 2. `Muon` Triple-Ball `QK-Norm + RoPE + SWA` Context-Independent Output Jacobian -/

section MuonQKNormRoPESWA

/-- **O35 Theorem 2 (Triple-Ball `Muon` `QK-Norm + RoPE + SWA` `Q/K/V` Output Jacobian)**:
Eliminates `R_k` input-norm blowup via `QK-Norm` AND context-length blowup via `SWA`! -/
theorem muon_qknorm_rope_swa_qkv_jacobian_bound {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * lam_v * Real.sqrt (2 * ε))) * (‖δ_q‖ / lam_q + δ_k_max / lam_k)) := by
  intro Win q u k v V rq rk Dq Dk zt dz p μ Dout
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have hδk_nn : 0 ≤ δ_k_max := le_trans (norm_nonneg (δ_k i)) (hδk i hi_mem)
  have hsq := (muon_multistep_spectral_envelope W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ).2 hRq0
  have hsk := (muon_multistep_spectral_envelope W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK).2 hRk0
  have hsv := (muon_multistep_spectral_envelope W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV).2 hRv0
  have hV_bd : ∀ t : ℕ, ∀ j ∈ Win, ‖V t j‖ ≤ R_x / lam_v := fun t j hj => by
    have h1 := specLe_norm_rectMatToEuclLin (hsv t) (x j)
    have h2 := mul_le_mul_of_nonneg_left (hx j hj) (by positivity : 0 ≤ 1 / lam_v)
    linarith [show (1 / lam_v) * R_x = R_x / lam_v by ring]
  have ha34 := fun t => qknorm_rope_swa_output_jacobian_bound W i ω hωmax hω hε hs
    pos (q t) (u t) (k t) (v t) (V t) (hV_bd t)
  refine ⟨fun t => (ha34 t).1, fun t => ?_⟩
  set M : ℝ := ‖δ_q‖ / lam_q + δ_k_max / lam_k
  have hM_nn : 0 ≤ M := by positivity
  have hu_bd : ‖u t‖ ≤ ‖δ_q‖ / lam_q := by
    have h1 := specLe_norm_rectMatToEuclLin (hsq t) δ_q
    linarith [show (1 / lam_q) * ‖δ_q‖ = ‖δ_q‖ / lam_q by ring]
  have hv_bd : ∀ j ∈ Win, ‖v t j‖ ≤ δ_k_max / lam_k := fun j hj => by
    have h1 := specLe_norm_rectMatToEuclLin (hsk t) (δ_k j)
    have h2 := mul_le_mul_of_nonneg_left (hδk j hj) (by positivity : 0 ≤ 1 / lam_k)
    linarith [show (1 / lam_k) * δ_k_max = δ_k_max / lam_k by ring]
  have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_swaWin_le_min W i
  have hsum_le : ∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * M ^ 2 := by
    calc ∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2
        ≤ ∑ _j ∈ Win, M ^ 2 := Finset.sum_le_sum fun j hj =>
          pow_le_pow_left₀ (by positivity) (add_le_add hu_bd (hv_bd j hj)) 2
      _ = (Win.card : ℝ) * M ^ 2 := by simp
      _ ≤ ((min T (W + 1) : ℕ) : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
  have hsqrt : Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2) ≤
      Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M := by
    calc Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2)
        ≤ Real.sqrt (((min T (W + 1) : ℕ) : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nn]
  have hs2ε : Real.sqrt (2 * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc ‖Dout t‖
      ≤ (R_x / lam_v / (s * Real.sqrt (2 * ε))) * Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2) :=
        (ha34 t).2.2.1
    _ ≤ (R_x / lam_v / (s * Real.sqrt (2 * ε))) *
          (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / (s * lam_v * Real.sqrt (2 * ε))) * M := by
        field_simp [hlam_v.ne', hs.ne', hs2ε]

end MuonQKNormRoPESWA

/-! ### 3. Weight- & Input-Norm-Independent `QK-Norm + RoPE` Shift Stability (`A34`) -/

section ShiftStability

/-- **O35 Theorem 3 (`QK-Norm + RoPE` Position-Shift Stability)**:
Holds for ALL rectangular `W_Q, W_K` (even unbounded!) and ALL inputs `x_q, x_k`! -/
theorem muon_qknorm_rope_shift_stability {F d : ℕ}
    (ω : Fin F → ℝ) {ω_max ε s : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q W_K : Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (x_q x_k : EuclideanSpace ℝ (Fin d)) (Δ Δ' : ℝ) :
    |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
      inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤
      ω_max * |Δ - Δ'| / s := by
  have hrope := rope_angular_deriv_and_shift_sensitivity ω hωmax hω
  have hq := (rmsnorm_eps_contraction_and_leakage hε).1 (rectMatToEuclLin W_Q x_q)
  have hk := (rmsnorm_eps_contraction_and_leakage hε).1 (rectMatToEuclLin W_K x_k)
  rw [← sub_div, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  calc |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k))|
      ≤ ω_max * |Δ - Δ'| * ‖rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)‖ *
          ‖rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)‖ :=
        hrope.2.2.2.2.2 Δ Δ' _ _
    _ ≤ ω_max * |Δ - Δ'| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hq.le (by positivity)) hk.le (norm_nonneg _)
          (by positivity)
    _ = ω_max * |Δ - Δ'| := by ring

end ShiftStability

/-! ### 4. Concrete Quantitative Witnesses (`muon_qknorm_rope_swa_o35_witness`) -/

section Witnesses

private def matId12O35 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val = c.val then 1 else 0

private def matSwap12O35 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val ≠ c.val then 1 else 0

private def rectEmbed32O35 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_matId12_o35 : SpecLe matId12O35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matId12O35]
  norm_num

private lemma specLe_matSwap12_o35 : SpecLe matSwap12O35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matSwap12O35]
  norm_num; linarith

private lemma specLe_rectEmbed32_o35 : SpecLe rectEmbed32O35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32O35]
  norm_num

private lemma specLe_smul_o35 {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c a : ℝ} (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **O35 Theorem 4 (Concrete Quantitative Witnesses — 169th Lean File!)**:
Distinct nonzero rectangular `W_Q ≠ W_K ∈ ℝ^{(1×2) × 2}`, `W_V ∈ ℝ^{3 × 2}` inside `1/λ_*`,
`T = 5, W = 1, i = 3, s = √2, ε = 1, ω = ![1]`. -/
theorem muon_qknorm_rope_swa_o35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matId12O35
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun _ => matSwap12O35
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O35
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0) ∧
    (∀ t : ℕ,
      let q := rectMatToEuclLin (W_Q t) x_q
      let u := rectMatToEuclLin (W_Q t) δ_q
      let k := fun j => rectMatToEuclLin (W_K t) (x j)
      let v := fun j => rectMatToEuclLin (W_K t) (δ_k j)
      let V := fun j => rectMatToEuclLin (W_V t) (x j)
      let rq := Real.sqrt (‖q‖ ^ 2 + 1)
      let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
      let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
      let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
      let z0 := fun j =>
        inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
      let dz := fun j =>
        (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
          inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
      let p := swaCausalSmax 1 z0 3
      let μ := ∑ j ∈ Win, p j * dz j
      |dz 2| ≤ Real.sqrt 2 ∧
      ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ 2 * Real.sqrt 2) ∧
    (∀ Δ Δ' : ℝ,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2 -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2| ≤
        |Δ - Δ'| / Real.sqrt 2) := by
  intro e2 W_Q W_K W_V ω x_q δ_q x δ_k pos Win
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hω : ∀ f : Fin 1, |ω f| ≤ (1 : ℝ) := fun f => by fin_cases f; norm_num [ω]
  have hne : W_Q 0 ≠ W_K 0 := by
    intro h; have h00 := congrArg (fun M => M (0, 0) 0) h
    simp [W_Q, W_K, matId12O35, matSwap12O35] at h00
  have hstepQ : ∀ t : ℕ, matId12O35 = (1 - (1 : ℝ) * 1) • matId12O35 + (1 : ℝ) • matId12O35 := by
    intro t; ext r c; simp
  have hstepK : ∀ t : ℕ, matSwap12O35 =
      (1 - (1 : ℝ) * 1) • matSwap12O35 + (1 : ℝ) • matSwap12O35 := by
    intro t; ext r c; simp
  have hWV_spec : SpecLe ((2 : ℝ) • rectEmbed32O35) 2 := by
    simpa using specLe_smul_o35 specLe_rectEmbed32_o35 (by norm_num : (0 : ℝ) ≤ 2)
  have hstepV : ∀ t : ℕ, ((2 : ℝ) • rectEmbed32O35) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectEmbed32O35) + (1 : ℝ) • rectEmbed32O35 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hδq : ‖δ_q‖ = 1 := by
    have hsq : ‖δ_q‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [δ_q, e2]
    nlinarith [norm_nonneg δ_q]
  have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![1, 0])]
  have hδk : ∀ j ∈ Win, ‖δ_k j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![0, 1])]
  have hqkv := muon_qknorm_rope_swa_qkv_jacobian_bound (T := 5) (F := 1) (d := 2) (d_v := 3)
    1 3 ω (by norm_num : (0 : ℝ) ≤ 1) hω (by norm_num : (0 : ℝ) < 1) hs2_pos
    W_Q (fun _ => matId12O35) W_K (fun _ => matSwap12O35) W_V (fun _ => rectEmbed32O35)
    (η_q := 1) (lam_q := 1) (R_q0 := 1)
    (η_k := 1) (lam_k := 1) (R_k0 := 1)
    (η_v := 1) (lam_v := 1 / 2) (R_v0 := 2)
    (R_x := 1) (δ_k_max := 1)
    (by norm_num) (by norm_num) (by norm_num) specLe_matId12_o35 (by norm_num)
    (fun _ => specLe_matId12_o35) hstepQ
    (by norm_num) (by norm_num) (by norm_num) specLe_matSwap12_o35 (by norm_num)
    (fun _ => specLe_matSwap12_o35) hstepK
    (by norm_num) (by norm_num) (by norm_num) hWV_spec (by norm_num)
    (fun _ => specLe_rectEmbed32_o35) hstepV
    pos x_q δ_q x δ_k hx hδk
  refine ⟨hne, fun t => ⟨?_, ?_⟩, fun Δ Δ' => by
    simpa using muon_qknorm_rope_shift_stability ω (by norm_num : (0 : ℝ) ≤ 1) hω
      (by norm_num : (0 : ℝ) < 1) hs2_pos (W_Q 0) (W_K 0) x_q (x 0) Δ Δ'⟩
  · let q := rectMatToEuclLin (W_Q t) x_q
    let u := rectMatToEuclLin (W_Q t) δ_q
    let k := fun j => rectMatToEuclLin (W_K t) (x j)
    let v := fun j => rectMatToEuclLin (W_K t) (δ_k j)
    let rq := Real.sqrt (‖q‖ ^ 2 + 1)
    let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
    let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
    let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
    have hu_bd : ‖u‖ ≤ 1 := by
      have h1 := specLe_norm_rectMatToEuclLin specLe_matId12_o35 δ_q; linarith
    have hv_bd : ‖v 2‖ ≤ 1 := by
      have h1 := specLe_norm_rectMatToEuclLin specLe_matSwap12_o35 (δ_k 2)
      have hdk : ‖δ_k 2‖ ≤ 1 := by
        have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
        nlinarith [norm_nonneg (e2 ![0, 1])]
      linarith
    have hrope := rope_angular_deriv_and_shift_sensitivity ω (by norm_num : (0 : ℝ) ≤ 1) hω
    have hqr := (rmsnorm_eps_jacobian_and_contraction (by norm_num : (0 : ℝ) < 1) q u)
    have hkr := (rmsnorm_eps_jacobian_and_contraction (by norm_num : (0 : ℝ) < 1) (k 2) (v 2))
    have hq1 := (rmsnorm_eps_contraction_and_leakage (by norm_num : (0 : ℝ) < 1)).1 q
    have hk1 := (rmsnorm_eps_contraction_and_leakage (by norm_num : (0 : ℝ) < 1)).1 (k 2)
    have h1 : |inner ℝ (ropeF ω (pos 3 - pos 2) Dq) (rmsNormEpsVec 1 (k 2))| ≤ 1 := by
      calc |inner ℝ (ropeF ω (pos 3 - pos 2) Dq) (rmsNormEpsVec 1 (k 2))|
          ≤ ‖ropeF ω (pos 3 - pos 2) Dq‖ * ‖rmsNormEpsVec 1 (k 2)‖ := abs_real_inner_le_norm _ _
        _ = ‖Dq‖ * ‖rmsNormEpsVec 1 (k 2)‖ := by rw [hrope.1]
        _ ≤ 1 * 1 := mul_le_mul (by
              have := le_trans hqr.2.2.2.2.1 hqr.2.2.2.2.2
              rw [Real.sqrt_one, div_one] at this; exact le_trans this hu_bd)
            hk1.le (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    have h2 : |inner ℝ (ropeF ω (pos 3 - pos 2) (rmsNormEpsVec 1 q)) (Dk 2)| ≤ 1 := by
      calc |inner ℝ (ropeF ω (pos 3 - pos 2) (rmsNormEpsVec 1 q)) (Dk 2)|
          ≤ ‖ropeF ω (pos 3 - pos 2) (rmsNormEpsVec 1 q)‖ * ‖Dk 2‖ := abs_real_inner_le_norm _ _
        _ = ‖rmsNormEpsVec 1 q‖ * ‖Dk 2‖ := by rw [hrope.1]
        _ ≤ 1 * 1 := mul_le_mul hq1.le (by
              have := le_trans hkr.2.2.2.2.1 hkr.2.2.2.2.2
              rw [Real.sqrt_one, div_one] at this; exact le_trans this hv_bd)
            (norm_nonneg _) (by norm_num)
        _ = 1 := mul_one 1
    change |(inner ℝ (ropeF ω (pos 3 - pos 2) Dq) (rmsNormEpsVec 1 (k 2)) +
        inner ℝ (ropeF ω (pos 3 - pos 2) (rmsNormEpsVec 1 q)) (Dk 2)) / Real.sqrt 2| ≤ Real.sqrt 2
    rw [abs_div, abs_of_pos hs2_pos]
    calc |inner ℝ (ropeF ω (pos 3 - pos 2) Dq) (rmsNormEpsVec 1 (k 2)) +
            inner ℝ (ropeF ω (pos 3 - pos 2) (rmsNormEpsVec 1 q)) (Dk 2)| / Real.sqrt 2
        ≤ (1 + 1) / Real.sqrt 2 :=
          div_le_div_of_nonneg_right (le_trans (abs_add_le _ _) (add_le_add h1 h2)) hs2_pos.le
      _ = Real.sqrt 2 := by field_simp [hs2_pos.ne']; linarith
  · have hb := hqkv.2 t
    have hval : (1 * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * (1 / 2) * Real.sqrt (2 * 1))) * (‖δ_q‖ / 1 + 1 / 1) = 2 * Real.sqrt 2 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin, hδq, mul_one]; field_simp [hs2_pos.ne']; nlinarith [hs2_sq]
    simpa only [zero_smul, add_zero] using hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
