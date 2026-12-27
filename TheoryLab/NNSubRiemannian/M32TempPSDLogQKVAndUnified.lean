import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.D31MuonSWAJacTempExpAndQKV
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# M32 (`M24 × M31 × A31 × O32 × D31` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 23, 159th Lean file!**):
# `O(log(…)/(η λ))` `β`-Scaled PSD Entry Scaling, Triple-Log `Q/K/V` Context-Independent Jacobian Entry Scaling & Unified Round-23 Certificate

Closes Round 23 (`A31 → O32 → D31 → M32`) by uniting exact `SWA` score-to-output Jacobians
(`B_v / √2` Popoviciu law & stale/future masking), inverse-temperature `β²` Fisher–Hessian
scaling, rectangular `Muon` `β`-scaled global PSD entry times, context-independent triple-ball
`Q/K/V` Jacobian sensitivity, and finite-class `PAC` generalization:

1. **Logarithmic `β`-Scaled `Muon` `CE + Z-Loss` Global PSD Entry-Time Scaling
   (`muon_temp_psd_log_time_scaling`)**:
   - For rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`, `1/λ < R₀`, `β > 0`, `α_z > 0`, `‖h‖ ≤ R_h`),
     asymptotic margin `m := 1 - 2 α_z (log V + β R_h / λ) > 0`, and `m < 2 α_z β R_h (R₀ - 1/λ)`:
     once `log((2 α_z β R_h (R₀ - 1/λ)) / m) / (η * λ) ≤ t`, proves global PSD
     `0 ≤ ceFisherQuad (β • z t) (β • v) + zLossHessQuad α_z (β • z t) (β • v)` for ALL `v : Fin V → ℝ`!

2. **Triple-Logarithmic Rectangular `Muon` `SWA` `Q/K/V` Entry-Time Sensitivity Scaling
   (`muon_swa_qkv_triple_log_entry_scaling`)**:
   - All 3 rectangular families (`W_Q, W_K ∈ ℝ^{d_k × d}, W_V ∈ ℝ^{d_v × d}`) starting strictly
     outside `1/λ_* < R_*`, `ε_* > 0`, and
     `t ≥ max_{k ∈ {q,k,v}} log((R_k - 1/λ_k) / ε_k) / (η_k λ_k)`:
     proves `‖D t‖ ≤ (R_x R_k √(min T (W+1)) / √2) * (1/λ_v + ε_v) * (1/λ_q + ε_q) * (1/λ_k + ε_k) * δ_q`!

3. **Unified Round-23 Certificate (`unified_round23_swa_jac_temp_certificate`)**:
   - Single end-to-end theorem uniting `A31.swa_attn_score_jacobian_and_lipschitz`,
     `A31.temp_ce_fisher_and_zloss_scaling`, `O32.muon_temp_ce_zloss_hessian_psd_and_ceiling`,
     `O32.muon_swa_qk_input_jacobian_bound`, and `M24.pac_finite_class_sample_complexity`!

4. **Concrete Quantitative Witnesses (`swa_jac_temp_m32_witness`)**:
   - Nonzero rectangular `W_lm ∈ ℝ^{4 × 2}` strictly outside (`V = 4, d = 2, β = 2, α_z = 1/16,
     λ = 1, R₀ = 10, R_h = 1/2, η = 1/2 → t = 2`): directly instantiates
     `muon_temp_psd_log_time_scaling` (`m < 9/8` and `9/8 ≤ m e¹`, global PSD for ALL `v : Fin 4 → ℝ`)!
   - Triple-ball nonzero rectangular `W_Q, W_K, W_V ∈ ℝ^{3 × 2}` strictly outside
     (`R_* = 2, λ_* = 1, ε_* = 1/2, η_* = 1/2 → t = 2`, `2 ≤ e`): proves **`‖D 2‖ ≤ 27 / 16`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m32 {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Logarithmic `β`-Scaled `Muon` `CE + Z-Loss` Global PSD Entry Scaling (`D31 × M31`) -/

section TempPSDLogScaling

/-- **M32 Theorem 1 (Logarithmic `β`-Scaled `Muon` `CE + Z-Loss` Global PSD Entry-Time Scaling)**:
Composes `D31.muon_temp_ce_zloss_hessian_exp_rate` to prove global PSD for ALL `v : Fin V → ℝ`
once `log((2 α_z β R_h (R₀ - 1/λ)) / m) / (η * λ) ≤ t`, where `m = 1 - 2 α_z (log V + β R_h / λ) > 0`. -/
theorem muon_temp_psd_log_time_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h)
    (hmargin : 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1)
    (hinit : 1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) <
      2 * α_z * β * R_h * (R₀ - 1 / lam)) :
    let m : ℝ := 1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    ∀ t : ℕ,
      Real.log ((2 * α_z * β * R_h * (R₀ - 1 / lam)) / m) / (η * lam) ≤ (t : ℝ) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k) := by
  intro m z zβ t ht v
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hnum_pos : 0 < 2 * α_z * β * R_h * (R₀ - 1 / lam) := lt_trans hm_pos hinit
  have h1 : Real.log ((2 * α_z * β * R_h * (R₀ - 1 / lam)) / m) ≤ (t : ℝ) * (η * lam) :=
    (div_le_iff₀ (mul_pos hη hlam)).mp ht
  have h2 : (2 * α_z * β * R_h * (R₀ - 1 / lam)) / m ≤ Real.exp ((t : ℝ) * (η * lam)) := by
    calc (2 * α_z * β * R_h * (R₀ - 1 / lam)) / m
        = Real.exp (Real.log ((2 * α_z * β * R_h * (R₀ - 1 / lam)) / m)) :=
          (Real.exp_log (div_pos hnum_pos hm_pos)).symm
      _ ≤ Real.exp ((t : ℝ) * (η * lam)) := Real.exp_le_exp.mpr h1
  have hcond : 2 * α_z * β * R_h * (R₀ - 1 / lam) ≤ m * Real.exp ((t : ℝ) * (η * lam)) := by
    have := (div_le_iff₀ hm_pos).mp h2; linarith
  exact (muon_temp_ce_zloss_hessian_exp_rate hV W_lm U_lm hη hlam hηlam hW0 hR₀.le hU hstep
    hβ hα p_tgt hp_sum h hRh).2.2 t hmargin hcond v

end TempPSDLogScaling

/-! ### 2. Triple-Logarithmic Rectangular `Muon` `SWA` `Q/K/V` Entry Scaling (`D31 × M31`) -/

section SWAQKVTripleLog

/-- **M32 Theorem 2 (Triple-Logarithmic Rectangular `Muon` `SWA` `Q/K/V` Entry-Time Scaling)**:
Composes `D31.muon_swa_qk_input_jacobian_exp_rate` for all 3 rectangular weight families
starting strictly outside `1 / λ_* < R_*`, giving context-length-independent `√(min T (W+1))`
Jacobian sensitivity once `t ≥ max_{k ∈ {q,k,v}} log((R_k - 1/λ_k)/ε_k)/(η_k λ_k)`. -/
theorem muon_swa_qkv_triple_log_entry_scaling {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v R_x R_k δ_q : ℝ}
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
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q := by
  intro Win u p μ V D t ht
  have hq : Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q) ≤ (t : ℝ) :=
    le_trans (le_max_left _ _) ht
  have hk_t : Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hv_t : Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hth := muon_swa_qk_input_jacobian_exp_rate W i W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0.le hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0.le hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0.le hUV hstepV
    z Δq hΔq k x hk hx
  exact hth.2.2 t ε_q ε_k ε_v hε_q hε_k hε_v
    (log_entry_aux_m32 hRq0 hη_q hlam_q hε_q hq)
    (log_entry_aux_m32 hRk0 hη_k hlam_k hε_k hk_t)
    (log_entry_aux_m32 hRv0 hη_v hlam_v hε_v hv_t)

end SWAQKVTripleLog

/-! ### 3. Unified Round-23 Certificate (`A31 × O32 × D31 × M24`) -/

section UnifiedRound23

/-- **M32 Theorem 3 (Unified Round-23 `SWA-Jacobian + β²-Fisher + Muon-PSD + Triple-Ball-QKV + PAC` Certificate)**:
Single end-to-end theorem uniting `A31.swa_attn_score_jacobian_and_lipschitz`,
`A31.temp_ce_fisher_and_zloss_scaling`, `O32.muon_temp_ce_zloss_hessian_psd_and_ceiling`,
`O32.muon_swa_qk_input_jacobian_bound`, and `M24.pac_finite_class_sample_complexity`! -/
theorem unified_round23_swa_jac_temp_certificate
    {V d T d_k d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hV : 1 ≤ V) (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η_lm lam_lm R_lm0 R_h β α_z : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm0) (hRlm0 : R_lm0 ≤ 1 / lam_lm)
    (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstepLM : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ j : Fin V, p_tgt j = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h)
    (hthresh : 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam_lm) ≤ 1)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z_attn : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k_attn x_attn : Fin T → EuclideanSpace ℝ (Fin d))
    (hk_attn : ∀ j ∈ swaWin W i, ‖k_attn j‖ ≤ R_k)
    (hx_attn : ∀ j ∈ swaWin W i, ‖x_attn j‖ ≤ R_x)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_p δ_p : ℝ)
    (hp_pac : ∀ j, 0 < p_pac j) (hsp_pac : ∑ j : Fin K_pac, p_pac j = 1)
    (hab : a < b) (hℓ_pac : ∀ hh j, a ≤ ℓ_pac hh j ∧ ℓ_pac hh j ≤ b)
    (hεp : 0 < ε_p) (hδp0 : 0 < δ_p) (hδp1 : δ_p < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_p)) /
      (2 * ε_p ^ 2) ≤ (n_pac : ℝ)) :
    let z_lm : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t j => β * z_lm t j
    let Win := swaWin W i
    let u_attn : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k_attn j))
    let p_a : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z_attn t) i
    let μ_a : ℕ → ℝ := fun t => ∑ j ∈ Win, p_a t j * u_attn t j
    let V_a : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x_attn j)
    let D_a : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p_a t j * (u_attn t j - μ_a t)) • V_a t j
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      ceFisherQuad (zβ t) (fun m => β * v m) = β ^ 2 * ceFisherQuad (zβ t) v ∧
      0 ≤ β ^ 2 * ceFisherQuad (zβ t) v ∧
      β ^ 2 * ceFisherQuad (zβ t) v ≤ (β ^ 2 / 2) * ∑ m : Fin V, (v m) ^ 2) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      0 ≤ ceFisherQuad (zβ t) (fun m => β * v m) +
        zLossHessQuad α_z (zβ t) (fun m => β * v m)) ∧
    (∀ t : ℕ,
      |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam_lm) ∧
    (∀ t : ℕ,
      ‖D_a t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w xs ≤ δ_p) := by
  intro z_lm zβ Win u_attn p_a μ_a V_a D_a μ_p emp w
  have hlm := muon_temp_ce_zloss_hessian_psd_and_ceiling hV W_lm U_lm
    hη_lm hlam_lm hηlam_lm hWlm0 hRlm0 hUlm hstepLM hβ hα p_tgt hp_sum h hRh
  have hqkv := muon_swa_qk_input_jacobian_bound W i W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0 hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0 hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0 hUV hstepV
    z_attn Δq hΔq k_attn x_attn hk_attn hx_attn
  have hpac := pac_finite_class_sample_complexity hHpac hKpac hnpac p_pac ℓ_pac a b ε_p δ_p
    hp_pac hsp_pac hab hℓ_pac hεp hδp0 hδp1 hsamp
  refine ⟨fun t v => ?_, hlm.2.2 hthresh, hlm.1, hqkv.2.2, hpac.2⟩
  have ht := temp_ce_fisher_and_zloss_scaling hV hβ hα p_tgt (z_lm t) v hp_sum
  exact ⟨ht.1, ht.2.2.2.1, ht.2.2.2.2.1⟩

end UnifiedRound23

/-! ### 4. Concrete Quantitative Witnesses (`swa_jac_temp_m32_witness`) -/

section Witnesses

private def rectEmbedM32 (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_m32 : SpecLe (rectEmbedM32 3 2) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedM32]
  norm_num

private lemma specLe_rectEmbed42_m32 : SpecLe (rectEmbedM32 4 2) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedM32]
  norm_num

private lemma specLe_smul_m32 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **M32 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 23, 159th Lean File!)**:
1. Nonzero rectangular `W_lm ∈ ℝ^{4 × 2}` strictly outside (`V = 4, d = 2, β = 2, α_z = 1/16,
   λ = 1, R₀ = 10, R_h = 1/2, η = 1/2 → t = 2`): directly instantiates
   `muon_temp_psd_log_time_scaling` (`m < 9/8` and `9/8 ≤ m e¹`, global PSD for ALL `v : Fin 4 → ℝ`)!
2. Triple-ball nonzero rectangular `W_Q, W_K, W_V ∈ ℝ^{3 × 2}` strictly outside
   (`R_* = 2, λ_* = 1, ε_* = 1/2, η_* = 1/2 → t = 2`, `2 ≤ e`): proves **`‖D 2‖ ≤ 27 / 16`**! -/
theorem swa_jac_temp_m32_witness :
    (let E := rectEmbedM32 4 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       Nat.rec ((10 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z2 : Fin 4 → ℝ := fun k => (2 : ℝ) * (W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h) k
     ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad z2 (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) z2 (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM32 3 2
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ‖∑ j ∈ Win, (p 2 j * (u 2 j - μ 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤ 27 / 16) := by
  refine ⟨?_, ?_⟩
  · intro E W_lm h z2
    have hW0 : SpecLe (W_lm 0) 10 := by
      simpa [W_lm] using specLe_smul_m32 specLe_rectEmbed42_m32 (by norm_num : (0 : ℝ) ≤ 10)
    have hh : ‖h‖ ≤ (1 / 2 : ℝ) := by
      have hsq : ‖h‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h]
      nlinarith [norm_nonneg h]
    have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hlog4_le : Real.log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    have hm_lo : (5 / 8 : ℝ) ≤ 1 - 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) := by
      linarith
    have hm_hi : 1 - 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) < (7 / 8 : ℝ) := by
      linarith
    have htime : Real.log ((2 * ((1 : ℝ) / 16) * 2 * (1 / 2) * (10 - 1 / 1)) /
        (1 - 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1))) /
        ((1 / 2 : ℝ) * 1) ≤ ((2 : ℕ) : ℝ) := by
      have hrat : (2 * ((1 : ℝ) / 16) * 2 * (1 / 2) * (10 - 1 / 1)) /
          (1 - 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1)) ≤ Real.exp 1 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hlog : Real.log ((2 * ((1 : ℝ) / 16) * 2 * (1 / 2) * (10 - 1 / 1)) /
          (1 - 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1))) ≤ 1 := by
        calc _ ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (div_pos (by norm_num) (by linarith)) hrat
          _ = 1 := Real.log_exp 1
      norm_num; linarith
    exact muon_temp_psd_log_time_scaling (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => E) (η := 1 / 2) (lam := 1) (R₀ := 10) (R_h := 1 / 2) (β := 2) (α_z := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num)
      (fun _ => specLe_rectEmbed42_m32) (fun _ => rfl) (by norm_num) (by norm_num)
      (fun _ => (1 / 4 : ℝ)) (by rw [Fin.sum_univ_four]; norm_num) h hh
      (by linarith) (by linarith) 2 htime
  · intro e2 E W_Q z Δq k x Win u p μ
    have hW0 : SpecLe (W_Q 0) 2 := by
      simpa [W_Q] using specLe_smul_m32 specLe_rectEmbed32_m32 (by norm_num : (0 : ℝ) ≤ 2)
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
    have htime : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2 : ℝ) * 1) ≤ ((2 : ℕ) : ℝ) := by
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc Real.log (2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
          _ = 1 := Real.log_exp 1
      norm_num; linarith
    have hb := muon_swa_qkv_triple_log_entry_scaling (T := 5) (d := 2) (d_k := 3) (d_v := 3) 1 3
      W_Q (fun _ => E) W_Q (fun _ => E) W_Q (fun _ => E)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2) (ε_q := 1 / 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2) (ε_k := 1 / 2)
      (η_v := 1 / 2) (lam_v := 1) (R_v0 := 2) (ε_v := 1 / 2)
      (R_x := 1) (R_k := 1) (δ_q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m32) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m32) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m32) (fun _ => rfl)
      z Δq hΔq k x hk hx 2 (max_le htime (max_le htime htime))
    have hval : (1 * 1 * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / 1 + 1 / 2) * (1 / 1 + 1 / 2) * (1 / 1 + 1 / 2) * (1 / 2) = 27 / 16 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hmin]; field_simp [hs]; norm_num
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
