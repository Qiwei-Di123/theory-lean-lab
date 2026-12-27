import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.A33SiLUDerivSwiGLUJacAndPreNorm
import TheoryLab.NNSubRiemannian.D33MuonSwiGLUPreNormExp
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O33MuonSoftcapRMSNormAndQKV
import TheoryLab.NNSubRiemannian.O34MuonSwiGLUJacAndPreNormBlock

/-!
# M34 (`M24 × M33 × A33 × O34 × D33` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 25, 167th Lean file!**):
# Triple-Log `SwiGLU` Jacobian Entry Scaling, `Pre-Norm` `L`-Layer Log Entry Scaling & Unified Round-25 Certificate

Closes Round 25 (`A33 → O34 → D33 → M34`) by uniting `SiLU` exact `5/4`-Lipschitzness,
dimension-free `SwiGLU` directional Jacobians, `Pre-Norm` `L`-layer depth-uniform residual bounds,
rectangular `Muon` log-time ball-entry scaling, curved `RMSNorm-ε → SwiGLU` trajectories, and
finite-class `PAC` generalization:

1. **`muon_swiglu_triple_log_entry_scaling`**:
   - All 3 rectangular `SwiGLU` families (`W_gate, W_up ∈ ℝ^{d_ff × d}`, `W_down ∈ ℝ^{d × d_ff}`)
     starting strictly outside `1/λ_* < R_*0`, `ε_* > 0`: once
     `max_{k ∈ {g,u,d}} log((R_k0 - 1/λ_k) / ε_k) / (η_k * λ_k) ≤ t`, proves
     `‖D_ffn t‖ ≤ (9/4) * (1/λ_d + ε_d) * (1/λ_g + ε_g) * (1/λ_u + ε_u) * ‖u‖ * ‖v‖`
     (zero `√d_ff` factor)!

2. **`muon_prenorm_stack_log_entry_scaling_m34`**:
   - Rectangular `W ∈ ℝ^{m × d}` starting strictly outside `1/λ < R₀`, `ε_w > 0`: once
     `log((R₀ - 1/λ) / ε_w) / (η * λ) ≤ t`, locks in single-block
     `1 + L_F (1/λ + ε_w) / (L √ε)`, depth cap `≤ exp (L_F (1/λ + ε_w) / √ε)`, AND `L`-step
     propagation `‖v_seq L‖ ≤ exp (L_F (1/λ + ε_w) / √ε) * ‖v_seq 0‖`!

3. **`muon_swiglu_prenorm_triple_log_entry_scaling`**:
   - End-to-end curved `RMSNorm-ε → SwiGLU` block with all 3 rectangular families strictly outside
     `1/λ_* < R_*0`: once `t ≥ max_k log((R_k0 - 1/λ_k) / ε_k) / (η_k λ_k)`, locks in sharp `r`,
     uniform `√ε`, AND `1/L` depth exponential cap!

4. **`unified_round25_swiglu_prenorm_certificate`**:
   - Single end-to-end theorem uniting `A33.silu_deriv_and_lipschitz`,
     `O34.muon_swiglu_directional_jacobian_bound`, `O34.muon_prenorm_residual_stack_jacobian`,
     `O34.muon_swiglu_prenorm_block_bound`, and `M24.pac_finite_class_sample_complexity`!

5. **`swiglu_prenorm_m34_witness`**:
   - Distinct nonzero rectangular `W_gate ≠ W_up ∈ ℝ^{3 × 2}`, `W_down ∈ ℝ^{2 × 3}` on non-stationary
     geometric trajectories proved strictly outside (`¬ SpecLe (W_g 0) 1`, `¬ SpecLe (W_d 0) 2`),
     triggering exact `log((R - 1/λ)/ε)/(η λ) = 2 log 2 ≤ 2` at `t = 2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m34 {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Triple-Log `SwiGLU` Jacobian Entry Scaling (`D33 × M33`) -/

section SwiGLUTripleLog

/-- **M34 Theorem 1 (Triple-Log `Muon` `SwiGLU` Jacobian Entry Scaling)**:
Zero `√d_ff` factor! -/
theorem muon_swiglu_triple_log_entry_scaling {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 ε_g η_u lam_u R_u0 ε_u η_d lam_d R_d0 ε_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g < R_g0) (hε_g : 0 < ε_g)
    (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u < R_u0) (hε_u : 0 < ε_u)
    (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d < R_d0) (hε_d : 0 < ε_d)
    (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    ∀ t : ℕ,
      max (Real.log ((R_g0 - 1 / lam_g) / ε_g) / (η_g * lam_g))
        (max (Real.log ((R_u0 - 1 / lam_u) / ε_u) / (η_u * lam_u))
          (Real.log ((R_d0 - 1 / lam_d) / ε_d) / (η_d * lam_d))) ≤ (t : ℝ) →
      ‖Dffn t‖ ≤ (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) * ‖u‖ * ‖v‖ := by
  intro e Wg Wu Wd Dffn t ht
  have hg := le_trans (le_max_left _ _) ht
  have hu := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hd := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hth := muon_swiglu_jacobian_exp_rate W_gate U_gate W_up U_up W_down U_down
    hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    hWg0 hRg0.le hUg hstepG hWu0 hRu0.le hUu hstepU hWd0 hRd0.le hUd hstepD u v
  exact hth.2.2.2 t ε_g ε_u ε_d hε_g hε_u hε_d
    (log_entry_aux_m34 hRg0 hη_g hlam_g hε_g hg)
    (log_entry_aux_m34 hRu0 hη_u hlam_u hε_u hu)
    (log_entry_aux_m34 hRd0 hη_d hlam_d hε_d hd)

end SwiGLUTripleLog

/-! ### 2. Logarithmic `Pre-Norm` `L`-Layer Stack Entry Scaling (`D33 × M33`) -/

section PreNormStackLog

/-- **M34 Theorem 2 (Logarithmic `Muon` `Pre-Norm` `L`-Layer Stack Entry Scaling)**. -/
theorem muon_prenorm_stack_log_entry_scaling_m34 {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε_w ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam < R₀) (hεw : 0 < ε_w)
    (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    let Be : ℝ := 1 / lam + ε_w
    ∀ t : ℕ,
      Real.log ((R₀ - 1 / lam) / ε_w) / (η * lam) ≤ (t : ℝ) →
      ‖Dblock t‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * Be / Real.sqrt ε) ∧
      (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v_seq ℓ‖) →
        ‖v_seq L‖ ≤ Real.exp (L_F * Be / Real.sqrt ε) * ‖v_seq 0‖) := by
  intro α Dblock Be t ht
  have hth := muon_prenorm_stack_exp_rate W U G D_F hη hlam hηlam hW0 hR₀.le hU hstep
    hε hLF hL x v hG_deriv hG_bound
  exact hth.2.2.2.2.2 t ε_w hεw (log_entry_aux_m34 hR₀ hη hlam hεw ht)

end PreNormStackLog

/-! ### 3. Triple-Log End-to-End `RMSNorm-ε → SwiGLU` Block Entry Scaling (`D33 × M33`) -/

section SwiGLUPreNormTripleLog

/-- **M34 Theorem 3 (Triple-Log End-to-End `Muon` `RMSNorm-ε → SwiGLU` Entry Scaling)**:
Curved `rmsNormEpsVec ε (x + s • v)` trajectory with zero `√d_ff` dependence. -/
theorem muon_swiglu_prenorm_triple_log_entry_scaling {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 ε_g η_u lam_u R_u0 ε_u η_d lam_d R_d0 ε_d ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g < R_g0) (hε_g : 0 < ε_g)
    (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u < R_u0) (hε_u : 0 < ε_u)
    (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d < R_d0) (hε_d : 0 < ε_d)
    (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    let Ke : ℝ := (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)
    ∀ t : ℕ,
      max (Real.log ((R_g0 - 1 / lam_g) / ε_g) / (η_g * lam_g))
        (max (Real.log ((R_u0 - 1 / lam_u) / ε_u) / (η_u * lam_u))
          (Real.log ((R_d0 - 1 / lam_d) / ε_d) / (η_d * lam_d))) ≤ (t : ℝ) →
      ‖Dblock t‖ ≤ (1 + |α| * Ke / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * Ke / Real.sqrt ε) * ‖v‖ ∧
      (1 + Ke / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (Ke / Real.sqrt ε) := by
  intro e r u Drms Wg Wu Wd Dffn Dblock Ke t ht
  have hg := le_trans (le_max_left _ _) ht
  have hu := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hd := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hth := muon_swiglu_prenorm_block_exp_rate (ε := ε) (α := α) (L := L)
    W_gate U_gate W_up U_up W_down U_down
    hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    hWg0 hRg0.le hUg hstepG hWu0 hRu0.le hUu hstepU hWd0 hRd0.le hUd hstepD
    hε hL x v
  exact hth.2.2.2.2.2 t ε_g ε_u ε_d hε_g hε_u hε_d
    (log_entry_aux_m34 hRg0 hη_g hlam_g hε_g hg)
    (log_entry_aux_m34 hRu0 hη_u hlam_u hε_u hu)
    (log_entry_aux_m34 hRd0 hη_d hlam_d hε_d hd)

end SwiGLUPreNormTripleLog

/-! ### 4. Unified Round-25 Certificate (`A33 × O34 × D33 × M24`) -/

section UnifiedRound25

/-- **M34 Theorem 4 (Unified Round-25 Certificate — Closes Round 25!)**:
Unites `A33.silu_deriv_and_lipschitz`, `O34.muon_swiglu_directional_jacobian_bound`,
`O34.muon_prenorm_residual_stack_jacobian`, `O34.muon_swiglu_prenorm_block_bound`, and
`M24.pac_finite_class_sample_complexity` into a single end-to-end theorem. -/
theorem unified_round25_swiglu_prenorm_certificate
    {m d d_ff L H_pac K_pac n_pac : ℕ}
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d ε α : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (W_st U_st : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G_st : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η_s lam_s R_s L_F : ℝ}
    (hη_s : 0 < η_s) (hlam_s : 0 < lam_s) (hηlam_s : η_s * lam_s ≤ 1)
    (hWs0 : SpecLe (W_st 0) R_s) (hRs : R_s ≤ 1 / lam_s) (hUs : ∀ t, SpecLe (U_st t) 1)
    (hstepS : ∀ t, W_st (t + 1) = (1 - η_s * lam_s) • W_st t + η_s • U_st t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G_st t (rectMatToEuclLin (W_st t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W_st t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn_dir : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t x k) * (Wg t v k) * (Wu t x k) +
          silu28 (Wg t x k) * (Wu t v k)))
    let Dffn_rms : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let K : ℝ := (9 / 4) / (lam_d * lam_g * lam_u)
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ s₁ s₂ : ℝ, |silu28 s₁ - silu28 s₂| ≤ (5 / 4) * |s₁ - s₂|) ∧
    (∀ t : ℕ, ‖Dffn_dir t‖ ≤ K * ‖x‖ * ‖v‖) ∧
    (∀ t : ℕ, ‖v + (1 / (L : ℝ)) • D_F t‖ ≤ (1 + L_F / ((L : ℝ) * lam_s * Real.sqrt ε)) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * lam_s * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / (lam_s * Real.sqrt ε))) ∧
    (∀ t : ℕ, ‖v + α • Dffn_rms t‖ ≤ (1 + |α| * K / Real.sqrt ε) * ‖v‖) ∧
    ((1 + K / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K / Real.sqrt ε)) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p) := by
  intro e r u Drms Wg Wu Wd Dffn_dir Dffn_rms K μ_p emp w_p
  have hsilu := silu_deriv_and_lipschitz
  have hsw := muon_swiglu_directional_jacobian_bound W_gate U_gate W_up U_up W_down U_down
    hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD x v
  have hst := muon_prenorm_residual_stack_jacobian W_st U_st G_st D_F
    hη_s hlam_s hηlam_s hWs0 hRs hUs hstepS hε hLF hL x v hG_deriv hG_bound
  have hbl := muon_swiglu_prenorm_block_bound (ε := ε) (α := α) (L := L) W_gate U_gate W_up U_up W_down U_down
    hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD hε hL x v
  have hpac := pac_finite_class_sample_complexity hHpac hKpac hnpac p_pac ℓ_pac a b ε_p δ_p
    hp_pac hsp_pac hab hℓ_pac hεp hδp0 hδp1 hsamp
  exact ⟨hsilu.2.2.2.2, hsw.2.2, hst.2.2.2.1, hst.2.2.2.2.1, hbl.2.2.2.1, hbl.2.2.2.2, hpac.2⟩

end UnifiedRound25

/-! ### 5. Concrete Quantitative Witnesses (`swiglu_prenorm_m34_witness`) -/

section Witnesses

private def rectEmbed32M34 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private def rectSwap32M34 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0) then 1 else 0

private def rectProj23M34 : Matrix (Fin 2) (Fin 3) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_m34 : SpecLe rectEmbed32M34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32M34]
  norm_num

private lemma specLe_rectSwap32_m34 : SpecLe rectSwap32M34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectSwap32M34]
  norm_num; linarith

private lemma specLe_rectProj23_m34 : SpecLe rectProj23M34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec, rectProj23M34]
  norm_num; nlinarith [sq_nonneg (v 2)]

private lemma specLe_smul_m34 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **M34 Theorem 5 (Concrete Quantitative Witnesses — Closes Round 25, 167th Lean File!)**:
Distinct nonzero rectangular `W_gate ≠ W_up ∈ ℝ^{3 × 2}`, `W_down ∈ ℝ^{2 × 3}` on non-stationary
geometric trajectories proved strictly outside (`¬ SpecLe (W_g 0) 1`, `¬ SpecLe (W_d 0) 2`),
triggering exact log-entry threshold `2 log 2 ≤ 2` at `t = 2`! -/
theorem swiglu_prenorm_m34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32M34
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectSwap32M34
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23M34
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0 ∧ ¬ SpecLe (Wg 0) 1 ∧ ¬ SpecLe (Wd 0) 2) ∧
    (let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
     ‖Dffn2‖ ≤ 243 / 16) ∧
    (let Wl : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32M34
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23M34 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let D_F2 := G 2 (rectMatToEuclLin (Wl 2) Drms)
     ‖v + (1 / (4 : ℝ)) • D_F2‖ ≤ 7 / 4 ∧ (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
     ‖v + (1 / (4 : ℝ)) • Dffn2‖ ≤ 307 / 64 ∧
     (1 + (243 / 64 : ℝ)) ^ 4 ≤ Real.exp (243 / 16)) := by
  intro e2 e3 Wg Wu Wd x v
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_one_gt_d9]
  have htg : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1) ≤ ((2 : ℕ) : ℝ) := by
    norm_num; linarith
  have htd : Real.log ((4 - 1 / (1 / 2 : ℝ)) / 1) / ((1 : ℝ) * (1 / 2)) ≤ ((2 : ℕ) : ℝ) := by
    norm_num; linarith
  have hne : Wg 0 ≠ Wu 0 := by
    intro h; have h00 := congrArg (fun M => M 0 0) h
    simp [Wg, Wu, rectEmbed32M34, rectSwap32M34] at h00
  have houtG : ¬ SpecLe (Wg 0) 1 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [Wg, rectEmbed32M34, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at h2; norm_num at h2
  have houtD : ¬ SpecLe (Wd 0) 2 := by
    intro h; have h2 := h.2 ![1, 0, 0]
    simp [Wd, rectProj23M34, dotProduct, Fin.sum_univ_three, Matrix.mulVec] at h2; norm_num at h2
  have hWg0 : SpecLe (Wg 0) 2 := by
    have heq : Wg 0 = (2 : ℝ) • rectEmbed32M34 := by simp [Wg]; norm_num
    rw [heq]; simpa using specLe_smul_m34 specLe_rectEmbed32_m34 (by norm_num : (0 : ℝ) ≤ 2)
  have hWu0 : SpecLe (Wu 0) 2 := by
    have heq : Wu 0 = (2 : ℝ) • rectSwap32M34 := by simp [Wu]; norm_num
    rw [heq]; simpa using specLe_smul_m34 specLe_rectSwap32_m34 (by norm_num : (0 : ℝ) ≤ 2)
  have hWd0 : SpecLe (Wd 0) 4 := by
    have heq : Wd 0 = (4 : ℝ) • rectProj23M34 := by simp [Wd]; norm_num
    rw [heq]; simpa using specLe_smul_m34 specLe_rectProj23_m34 (by norm_num : (0 : ℝ) ≤ 4)
  have hstepG : ∀ t : ℕ, Wg (t + 1) = (1 - (1 / 2 : ℝ) * 1) • Wg t + (1 / 2 : ℝ) • rectEmbed32M34 := by
    intro t; ext r c; simp only [Wg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepU : ∀ t : ℕ, Wu (t + 1) = (1 - (1 / 2 : ℝ) * 1) • Wu t + (1 / 2 : ℝ) • rectSwap32M34 := by
    intro t; ext r c; simp only [Wu, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepD : ∀ t : ℕ, Wd (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • Wd t + (1 : ℝ) • rectProj23M34 := by
    intro t; ext r c; simp only [Wd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
    nlinarith [norm_nonneg x]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, e2]
    nlinarith [norm_nonneg v]
  have hmax : max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
      (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (Real.log ((4 - 1 / (1 / 2 : ℝ)) / 1) / ((1 : ℝ) * (1 / 2)))) ≤ ((2 : ℕ) : ℝ) :=
    max_le htg (max_le htg htd)
  refine ⟨⟨hne, houtG, houtD⟩, ?_, ?_, ?_⟩
  · have hsw := muon_swiglu_triple_log_entry_scaling
      Wg (fun _ => rectEmbed32M34) Wu (fun _ => rectSwap32M34) Wd (fun _ => rectProj23M34)
      (η_g := 1 / 2) (lam_g := 1) (R_g0 := 2) (ε_g := 1 / 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u0 := 2) (ε_u := 1 / 2)
      (η_d := 1) (lam_d := 1 / 2) (R_d0 := 4) (ε_d := 1)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hWg0 (by norm_num) (by norm_num) (fun _ => specLe_rectEmbed32_m34) hstepG
      hWu0 (by norm_num) (by norm_num) (fun _ => specLe_rectSwap32_m34) hstepU
      hWd0 (by norm_num) (by norm_num) (fun _ => specLe_rectProj23_m34) hstepD x v 2 hmax
    exact hsw.trans_eq (by rw [hx_norm, hv_norm]; norm_num)
  · intro Wl G r Drms D_F2
    have hWl0 : SpecLe (Wl 0) 4 := by
      have heq : Wl 0 = (4 : ℝ) • rectEmbed32M34 := by simp [Wl]; norm_num
      rw [heq]; simpa using specLe_smul_m34 specLe_rectEmbed32_m34 (by norm_num : (0 : ℝ) ≤ 4)
    have hstepL : ∀ t : ℕ, Wl (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • Wl t + (1 : ℝ) • rectEmbed32M34 := by
      intro t; ext r c; simp only [Wl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
    have hrms := rmsnorm_eps_jacobian_and_contraction (by norm_num : (0 : ℝ) < 1) x v
    have hG_deriv : ∀ t : ℕ,
        HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (Wl t) (rmsNormEpsVec 1 (x + s • v))))
          (G t (rectMatToEuclLin (Wl t) Drms)) 0 := fun t => by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.toContinuousLinearMap ((rectMatToEuclLin rectProj23M34).comp (rectMatToEuclLin (Wl t)))
      exact L.hasFDerivAt.comp_hasDerivAt 0 hrms.1
    have hG_bd : ∀ t : ℕ,
        ‖G t (rectMatToEuclLin (Wl t) Drms)‖ ≤ 1 * ‖rectMatToEuclLin (Wl t) Drms‖ := fun t =>
      specLe_norm_rectMatToEuclLin specLe_rectProj23_m34 _
    have hst := muon_prenorm_stack_log_entry_scaling_m34 (L := 4) Wl (fun _ => rectEmbed32M34) G
      (fun t => G t (rectMatToEuclLin (Wl t) Drms))
      (η := 1) (lam := 1 / 2) (R₀ := 4) (ε_w := 1) (ε := 1) (L_F := 1)
      (by norm_num) (by norm_num) (by norm_num) hWl0 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m34) hstepL (by norm_num) (by norm_num) (by norm_num)
      x v hG_deriv hG_bd 2 htd
    exact ⟨hst.1.trans_eq (by rw [hv_norm, Real.sqrt_one]; norm_num),
      by have h2 := hst.2.1; rw [Real.sqrt_one] at h2; norm_num at h2 ⊢; exact h2⟩
  · intro r u Drms Lwg Lwu Lwd Dffn2
    have hbl := muon_swiglu_prenorm_triple_log_entry_scaling (L := 4)
      Wg (fun _ => rectEmbed32M34) Wu (fun _ => rectSwap32M34) Wd (fun _ => rectProj23M34)
      (η_g := 1 / 2) (lam_g := 1) (R_g0 := 2) (ε_g := 1 / 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u0 := 2) (ε_u := 1 / 2)
      (η_d := 1) (lam_d := 1 / 2) (R_d0 := 4) (ε_d := 1)
      (ε := 1) (α := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hWg0 (by norm_num) (by norm_num) (fun _ => specLe_rectEmbed32_m34) hstepG
      hWu0 (by norm_num) (by norm_num) (fun _ => specLe_rectSwap32_m34) hstepU
      hWd0 (by norm_num) (by norm_num) (fun _ => specLe_rectProj23_m34) hstepD
      (by norm_num) (by norm_num) x v 2 hmax
    exact ⟨hbl.2.1.trans_eq (by rw [hv_norm, Real.sqrt_one]; norm_num),
      by have h2 := hbl.2.2; rw [Real.sqrt_one] at h2; norm_num at h2 ⊢; exact h2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
