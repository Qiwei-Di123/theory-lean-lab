import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A34QKNormRoPEJacAndSWA
import TheoryLab.NNSubRiemannian.D34MuonQKNormRoPESWAExp
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV
import TheoryLab.NNSubRiemannian.O35MuonQKNormRoPESWA

/-!
# M35 (`M24 × M34 × A34 × O35 × D34` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 26, 171st Lean file!**):
# Dual- & Triple-Log `QK-Norm + RoPE + SWA` Entry Scaling, `NTK-Aware` `RoPE` Shift-Suppression Law & Unified Round-26 Certificate

Closes Round 26 (`A34 → O35 → D34 → M35`) by uniting exact `QK-Norm` Jacobians & `O(1/α²)`
radial vanishing, `RoPE` `SO(2)^F` shift Lipschitzness & `NTK`/PI frequency-band stretching,
context-independent triple-ball `SWA` `Q/K/V` log-time ball-entry scaling, and finite-class
`PAC` generalization:

1. **`muon_qknorm_logit_dual_log_entry_scaling`**:
   - Rectangular `W_Q, W_K ∈ ℝ^{(F×2)×d}` strictly outside `1/λ_* < R_*0`, `ε_* > 0`: once
     `max (log((R_q0 - 1/λ_q)/ε_q)/(η_q λ_q)) (log((R_k0 - 1/λ_k)/ε_k)/(η_k λ_k)) ≤ t`,
     proves `|dz t| ≤ ((1/λ_q + ε_q)‖δ_q‖ + (1/λ_k + ε_k)‖δ_k‖)/(s √ε)`!

2. **`muon_qknorm_rope_swa_triple_log_entry_scaling`**:
   - All 3 rectangular families strictly outside `1/λ_* < R_*0`: once
     `t ≥ max_k log((R_k0 - 1/λ_k)/ε_k)/(η_k λ_k)`, locks in context-independent
     `‖D_out t‖ ≤ (R_x (1/λ_v + ε_v) √(min T (W+1)) / (s √(2 ε))) * ((1/λ_q + ε_q)‖δ_q‖ + (1/λ_k + ε_k) δ_k_max)`!

3. **`rope_ntk_frequency_scaling_shift_law`**:
   - For ANY stretched spectrum `ω_sc f = ω f / s_f` with `1 ≤ s_min ≤ s_f`:
     proves `|z_sc(Δ) - z_sc(Δ')| ≤ (ω_max / s_min) * |Δ - Δ'| / s` (independent of BOTH weight
     and input norms!), AND exact invariance `|Δ - Δ'| ≤ s_min → |z_sc(Δ) - z_sc(Δ')| ≤ ω_max / s`!

4. **`unified_round26_qknorm_rope_certificate`**:
   - Single end-to-end theorem uniting `A34.qknorm_logit_exact_jacobian_and_damping`,
     `O35.muon_qknorm_rope_swa_qkv_jacobian_bound`, `O35.muon_qknorm_rope_shift_stability`,
     `D34.qknorm_radial_scale_vanishing`, and `M24.pac_finite_class_sample_complexity`!

5. **`qknorm_rope_m35_witness`**:
   - Distinct nonzero rectangular `W_Q ≠ W_K ∈ ℝ^{(1×2)×2}`, `W_V ∈ ℝ^{3×2}` proved strictly
     outside (`¬ SpecLe (W_Q 0) 1`, `¬ SpecLe (W_V 0) 2`), triggering exact `2 log 2 ≤ 2` at
     `t = 2`, plus `NTK`/PI `s_min = 4` shift-invariance witness (`|Δ - Δ'| = 4 → ≤ 1 / √2`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m35 {R lam η ε₀ : ℝ} {t : ℕ}
    (hR : 1 / lam < R) (hη : 0 < η) (hlam : 0 < lam) (hε₀ : 0 < ε₀)
    (hle : Real.log ((R - 1 / lam) / ε₀) / (η * lam) ≤ (t : ℝ)) :
    R - 1 / lam ≤ ε₀ * Real.exp ((t : ℝ) * (η * lam)) := by
  have h1 : Real.log ((R - 1 / lam) / ε₀) ≤ (t : ℝ) * (η * lam) :=
    (div_le_iff₀ (mul_pos hη hlam)).mp hle
  have h2 : (R - 1 / lam) / ε₀ ≤ Real.exp ((t : ℝ) * (η * lam)) := by
    calc (R - 1 / lam) / ε₀
        = Real.exp (Real.log ((R - 1 / lam) / ε₀)) :=
          (Real.exp_log (div_pos (by linarith) hε₀)).symm
      _ ≤ Real.exp ((t : ℝ) * (η * lam)) := Real.exp_le_exp.mpr h1
  have := (div_le_iff₀ hε₀).mp h2; linarith

/-! ### 1. Dual-Log `QK-Norm` Score Entry Scaling (`D34 × M34`) -/

section QKNormDualLog

/-- **M35 Theorem 1 (Dual-Log `Muon` `QK-Norm` Score Entry Scaling)**. -/
theorem muon_qknorm_logit_dual_log_entry_scaling {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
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
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k)) ≤ (t : ℝ) →
      |dz t| ≤ ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * ‖δ_k‖) / (s * Real.sqrt ε) := by
  intro q k u v rq rk Dq Dk dz t ht
  have hth := muon_qknorm_logit_exp_rate W_Q U_Q W_K U_K
    hη_q hlam_q hηlam_q hWQ0 hRq0.le hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0.le hUK hstepK hε hs x_q x_k δ_q δ_k
  exact hth.2.2.2 t ε_q ε_k hε_q hε_k
    (log_entry_aux_m35 hRq0 hη_q hlam_q hε_q (le_trans (le_max_left _ _) ht))
    (log_entry_aux_m35 hRk0 hη_k hlam_k hε_k (le_trans (le_max_right _ _) ht))

end QKNormDualLog

/-! ### 2. Triple-Log `QK-Norm + RoPE + SWA` `Q/K/V` Entry Scaling (`D34 × M34`) -/

section QKNormRoPETripleLog

/-- **M35 Theorem 2 (Triple-Log `Muon` `QK-Norm + RoPE + SWA` `Q/K/V` Entry Scaling)**. -/
theorem muon_qknorm_rope_swa_triple_log_entry_scaling {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q < R_q0) (hε_q : 0 < ε_q)
    (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k < R_k0) (hε_k : 0 < ε_k)
    (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v < R_v0) (hε_v : 0 < ε_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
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
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * δ_k_max) := by
  intro Win q u k v V rq rk Dq Dk zt dz p μ Dout t ht
  have hth := muon_qknorm_rope_swa_qkv_exp_rate W i ω hωmax hω hε hs
    W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0.le hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0.le hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0.le hUV hstepV
    pos x_q δ_q x δ_k hx hδk
  exact hth.2.2 t ε_q ε_k ε_v hε_q hε_k hε_v
    (log_entry_aux_m35 hRq0 hη_q hlam_q hε_q (le_trans (le_max_left _ _) ht))
    (log_entry_aux_m35 hRk0 hη_k hlam_k hε_k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht))
    (log_entry_aux_m35 hRv0 hη_v hlam_v hε_v (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht))

end QKNormRoPETripleLog

/-! ### 3. `NTK-Aware` / PI `RoPE` Frequency-Scaling Shift-Suppression Law (`O35 × A34`) -/

section NTKRoPEShift

/-- **M35 Theorem 3 (`NTK-Aware` / PI `RoPE` Frequency-Scaling Shift-Suppression Law)**:
Stretching every frequency band by `s_f ≥ s_min ≥ 1` reduces position-shift logit sensitivity
by `1 / s_min`, keeping `|Δ - Δ'| ≤ s_min` context extensions invariant! -/
theorem rope_ntk_frequency_scaling_shift_law {F d : ℕ}
    (ω sf : Fin F → ℝ) {ω_max s_min ε s : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hsmin : 1 ≤ s_min) (hsf : ∀ f : Fin F, s_min ≤ sf f)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q W_K : Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (x_q x_k : EuclideanSpace ℝ (Fin d)) (Δ Δ' : ℝ) :
    let ω_sc : Fin F → ℝ := fun f => ω f / sf f
    |inner ℝ (ropeF ω_sc Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
      inner ℝ (ropeF ω_sc Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
        (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤
      (ω_max / s_min) * |Δ - Δ'| / s ∧
    (|Δ - Δ'| ≤ s_min →
      |inner ℝ (ropeF ω_sc Δ (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s -
        inner ℝ (ropeF ω_sc Δ' (rmsNormEpsVec ε (rectMatToEuclLin W_Q x_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin W_K x_k)) / s| ≤ ω_max / s) := by
  intro ω_sc
  have hsmin_pos : 0 < s_min := by linarith
  have hωsc : ∀ f : Fin F, |ω_sc f| ≤ ω_max / s_min := fun f => by
    have hsf_pos : 0 < sf f := lt_of_lt_of_le hsmin_pos (hsf f)
    dsimp only [ω_sc]
    rw [abs_div, abs_of_pos hsf_pos]
    calc |ω f| / sf f ≤ ω_max / sf f := div_le_div_of_nonneg_right (hω f) hsf_pos.le
      _ ≤ ω_max / s_min := div_le_div_of_nonneg_left hωmax hsmin_pos (hsf f)
  have hbase := muon_qknorm_rope_shift_stability ω_sc (div_nonneg hωmax hsmin_pos.le) hωsc
    hε hs W_Q W_K x_q x_k Δ Δ'
  refine ⟨hbase, fun hΔ => ?_⟩
  have hmul : (ω_max / s_min) * |Δ - Δ'| ≤ ω_max := by
    calc (ω_max / s_min) * |Δ - Δ'|
        ≤ (ω_max / s_min) * s_min := mul_le_mul_of_nonneg_left hΔ (div_nonneg hωmax hsmin_pos.le)
      _ = ω_max := by field_simp [hsmin_pos.ne']
  exact le_trans hbase (div_le_div_of_nonneg_right hmul hs.le)

end NTKRoPEShift

/-! ### 4. Unified Round-26 Certificate (`A34 × O35 × D34 × M24`) -/

section UnifiedRound26

/-- **M35 Theorem 4 (Unified Round-26 Certificate — Closes Round 26!)**:
Unites `A34.qknorm_logit_exact_jacobian_and_damping`, `O35.muon_qknorm_rope_swa_qkv_jacobian_bound`,
`O35.muon_qknorm_rope_shift_stability`, `D34.qknorm_radial_scale_vanishing`, and
`M24.pac_finite_class_sample_complexity` into one end-to-end theorem. -/
theorem unified_round26_qknorm_rope_certificate
    {T F d d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max α : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s) (hα : 0 < α)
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
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max)
    (q_rad k_rad : EuclideanSpace ℝ (Fin F × Fin 2)) (hq_ne : q_rad ≠ 0)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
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
    let qα := α • q_rad
    let rα := Real.sqrt (‖qα‖ ^ 2 + ε)
    let Dq_r := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ‖Dout t‖ ≤ (R_x * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
      (s * lam_v * Real.sqrt (2 * ε))) * (‖δ_q‖ / lam_q + δ_k_max / lam_k)) ∧
    (∀ t : ℕ, ∀ Δ Δ' : ℝ,
      |inner ℝ (ropeF ω Δ (rmsNormEpsVec ε (q t))) (rmsNormEpsVec ε (k t i)) / s -
        inner ℝ (ropeF ω Δ' (rmsNormEpsVec ε (q t))) (rmsNormEpsVec ε (k t i)) / s| ≤
        ω_max * |Δ - Δ'| / s) ∧
    (|inner ℝ Dq_r (rmsNormEpsVec ε k_rad) / s| ≤ ε / (s * α ^ 2 * ‖q_rad‖ ^ 2)) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p) := by
  intro Win q u k v V rq rk Dq Dk zt dz p μ Dout qα rα Dq_r μ_p emp w_p
  have hqkv := muon_qknorm_rope_swa_qkv_jacobian_bound W i ω hωmax hω hε hs
    W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0 hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0 hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0 hUV hstepV
    pos x_q δ_q x δ_k hx hδk
  have hshift := fun t Δ Δ' =>
    muon_qknorm_rope_shift_stability ω hωmax hω hε hs (W_Q t) (W_K t) x_q (x i) Δ Δ'
  have hrad := qknorm_radial_scale_vanishing hε hs hα q_rad k_rad hq_ne
  have hpac := pac_finite_class_sample_complexity hHpac hKpac hnpac p_pac ℓ_pac a b ε_p δ_p
    hp_pac hsp_pac hab hℓ_pac hεp hδp0 hδp1 hsamp
  exact ⟨hqkv.2, hshift, le_trans hrad.2.1 hrad.2.2, hpac.2⟩

end UnifiedRound26

/-! ### 5. Concrete Quantitative Witnesses (`qknorm_rope_m35_witness`) -/

section Witnesses

private def matId12M35 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val = c.val then 1 else 0

private def matSwap12M35 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val ≠ c.val then 1 else 0

private def rectEmbed32M35 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_matId12_m35 : SpecLe matId12M35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matId12M35]
  norm_num

private lemma specLe_matSwap12_m35 : SpecLe matSwap12M35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matSwap12M35]
  norm_num; linarith

private lemma specLe_rectEmbed32_m35 : SpecLe rectEmbed32M35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32M35]
  norm_num

private lemma specLe_smul_m35 {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c a : ℝ} (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **M35 Theorem 5 (Concrete Quantitative Witnesses — Closes Round 26, 171st Lean File!)**:
Non-stationary strictly-outside `W_Q ≠ W_K ∈ ℝ^{(1×2)×2}`, `W_V ∈ ℝ^{3×2}` triggering exact
`2 log 2 ≤ 2` at `t = 2`, plus `NTK`/PI `s_min = 4` shift-invariance witness! -/
theorem qknorm_rope_m35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matId12M35
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matSwap12M35
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32M35
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0 ∧ ¬ SpecLe (W_Q 0) 1 ∧ ¬ SpecLe (W_V 0) 2) ∧
    (let q := rectMatToEuclLin (W_Q 2) x_q
     let u := rectMatToEuclLin (W_Q 2) δ_q
     let k := fun j => rectMatToEuclLin (W_K 2) (x j)
     let v := fun j => rectMatToEuclLin (W_K 2) (δ_k j)
     let V := fun j => rectMatToEuclLin (W_V 2) (x j)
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
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ (9 / 2) * Real.sqrt 2) ∧
    (∀ Δ Δ' : ℝ, |Δ - Δ'| ≤ 4 →
      |inner ℝ (ropeF (fun f => ω f / 4) Δ (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2 -
        inner ℝ (ropeF (fun f => ω f / 4) Δ' (rmsNormEpsVec 1 (rectMatToEuclLin (W_Q 0) x_q)))
          (rmsNormEpsVec 1 (rectMatToEuclLin (W_K 0) (x 0))) / Real.sqrt 2| ≤
        1 / Real.sqrt 2) := by
  intro e2 W_Q W_K W_V ω x_q δ_q x δ_k pos Win
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  have htq : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1) ≤ ((2 : ℕ) : ℝ) := by
    norm_num; linarith
  have htv : Real.log ((4 - 1 / (1 / 2 : ℝ)) / 1) / ((1 : ℝ) * (1 / 2)) ≤ ((2 : ℕ) : ℝ) := by
    norm_num; linarith
  have hmax : max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
      (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (Real.log ((4 - 1 / (1 / 2 : ℝ)) / 1) / ((1 : ℝ) * (1 / 2)))) ≤ ((2 : ℕ) : ℝ) :=
    max_le htq (max_le htq htv)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hω : ∀ f : Fin 1, |ω f| ≤ (1 : ℝ) := fun f => by fin_cases f; norm_num [ω]
  have hne : W_Q 0 ≠ W_K 0 := by
    intro h; have h00 := congrArg (fun M => M (0, 0) 0) h
    simp [W_Q, W_K, matId12M35, matSwap12M35] at h00
  have houtQ : ¬ SpecLe (W_Q 0) 1 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [W_Q, matId12M35, dotProduct, Fintype.sum_prod_type, Matrix.mulVec] at h2; norm_num at h2
  have houtV : ¬ SpecLe (W_V 0) 2 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [W_V, rectEmbed32M35, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at h2; norm_num at h2
  have hWQ0 : SpecLe (W_Q 0) 2 := by
    have heq : W_Q 0 = (2 : ℝ) • matId12M35 := by simp [W_Q]; norm_num
    rw [heq]; simpa using specLe_smul_m35 specLe_matId12_m35 (by norm_num : (0 : ℝ) ≤ 2)
  have hWK0 : SpecLe (W_K 0) 2 := by
    have heq : W_K 0 = (2 : ℝ) • matSwap12M35 := by simp [W_K]; norm_num
    rw [heq]; simpa using specLe_smul_m35 specLe_matSwap12_m35 (by norm_num : (0 : ℝ) ≤ 2)
  have hWV0 : SpecLe (W_V 0) 4 := by
    have heq : W_V 0 = (4 : ℝ) • rectEmbed32M35 := by simp [W_V]; norm_num
    rw [heq]; simpa using specLe_smul_m35 specLe_rectEmbed32_m35 (by norm_num : (0 : ℝ) ≤ 4)
  have hstepQ : ∀ t : ℕ, W_Q (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_Q t + (1 / 2 : ℝ) • matId12M35 := by
    intro t; ext r c; simp only [W_Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepK : ∀ t : ℕ, W_K (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_K t + (1 / 2 : ℝ) • matSwap12M35 := by
    intro t; ext r c; simp only [W_K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepV : ∀ t : ℕ, W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • rectEmbed32M35 := by
    intro t; ext r c; simp only [W_V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hδq : ‖δ_q‖ = 1 := by
    have hsq : ‖δ_q‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [δ_q, e2]
    nlinarith [norm_nonneg δ_q]
  have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![1, 0])]
  have hδk : ∀ j ∈ Win, ‖δ_k j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![0, 1])]
  refine ⟨⟨hne, houtQ, houtV⟩, ?_, ?_⟩
  · have hth := muon_qknorm_rope_swa_triple_log_entry_scaling (T := 5) (F := 1) (d := 2) (d_v := 3)
      1 3 ω (by norm_num : (0 : ℝ) ≤ 1) hω (by norm_num : (0 : ℝ) < 1) hs2_pos
      W_Q (fun _ => matId12M35) W_K (fun _ => matSwap12M35) W_V (fun _ => rectEmbed32M35)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2) (ε_q := 1 / 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2) (ε_k := 1 / 2)
      (η_v := 1) (lam_v := 1 / 2) (R_v0 := 4) (ε_v := 1)
      (R_x := 1) (δ_k_max := 1)
      (by norm_num) (by norm_num) (by norm_num) hWQ0 (by norm_num) (by norm_num)
      (fun _ => specLe_matId12_m35) hstepQ
      (by norm_num) (by norm_num) (by norm_num) hWK0 (by norm_num) (by norm_num)
      (fun _ => specLe_matSwap12_m35) hstepK
      (by norm_num) (by norm_num) (by norm_num) hWV0 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m35) hstepV
      pos x_q δ_q x δ_k hx hδk 2 hmax
    have hval : (1 * (1 / (1 / 2) + 1) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * Real.sqrt (2 * 1))) * ((1 / 1 + 1 / 2) * ‖δ_q‖ + (1 / 1 + 1 / 2) * 1) =
        (9 / 2) * Real.sqrt 2 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin, hδq, mul_one]; field_simp [hs2_pos.ne']; nlinarith [hs2_sq]
    simpa only [zero_smul, add_zero] using hth.trans_eq hval
  · intro Δ Δ' hΔ
    exact (rope_ntk_frequency_scaling_shift_law ω (fun _ => 4) (ω_max := 1) (s_min := 4)
      (ε := 1) (s := Real.sqrt 2) (by norm_num) hω (by norm_num) (fun _ => le_rfl)
      (by norm_num) hs2_pos (W_Q 0) (W_K 0) x_q (x 0) Δ Δ').2 hΔ

end Witnesses

end TheoryLab.NNSubRiemannian
