import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.D32MuonSoftcapRMSNormExp
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV
import TheoryLab.NNSubRiemannian.O33MuonSoftcapRMSNormAndQKV

/-!
# M33 (`M24 × M32 × A32 × O33 × D32` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 24, 163rd Lean file!**):
# `RMSNorm-ε → Muon` Log Entry Scaling, Triple-Log Soft-Capped `Q/K/V` `sech²`-Damped Entry Scaling & Unified Round-24 Certificate

Closes Round 24 (`A32 → O33 → D32 → M33`) by uniting Gemma-2 soft-capped `SWA` `sech²` outlier
Jacobian damping, exact `RMSNorm-ε` directional Jacobians (`1/r ≤ 1/√ε` + radial damping),
rectangular `Muon` log-time entry scaling, triple-ball context-independent `Q/K/V` bounds, and
finite-class `PAC` generalization:

1. **`muon_rmsnorm_linear_log_entry_scaling`**:
   - Rectangular `W ∈ ℝ^{m × d}` starting strictly outside `1/λ < R₀`, `ε_w > 0`: once
     `log((R₀ - 1/λ) / ε_w) / (η * λ) ≤ t`, proves
     `‖D_lin t‖ ≤ (1/λ + ε_w) * ‖v‖ / r ≤ (1/λ + ε_w) * ‖v‖ / √ε`!
2. **`muon_softcap_swa_qkv_triple_log_entry_scaling`**:
   - All 3 rectangular families starting strictly outside `1/λ_* < R_*`, `ε_* > 0`, and
     `t ≥ max_{k ∈ {q,k,v}} log((R_k - 1/λ_k) / ε_k) / (η_k λ_k)`: proves
     `‖D_sc t‖ ≤ (R_x R_k κ √(min T (W+1)) / √2) * (1/λ_v + ε_v) * (1/λ_q + ε_q) * (1/λ_k + ε_k) * δ_q`!
3. **`unified_round24_softcap_rmsnorm_certificate`**:
   - Single end-to-end theorem uniting `O33.muon_softcap_swa_jacobian_bound`,
     `O33.muon_rmsnorm_linear_jacobian_chain`, `O33.muon_softcap_swa_qkv_jacobian_bound`, and
     `M24.pac_finite_class_sample_complexity`!
4. **`softcap_rmsnorm_m33_witness`**:
   - Both witnesses use nonzero rectangular matrices `ℝ^{3 × 2}` strictly outside their absorbing balls:
     - `RMSNorm-ε → W` (`R₀ = 4, λ = 1/2, ε_w = 1/2, η = 1/2 → t = 6`): `‖D_lin 6‖ ≤ 5 / (2 √2)`!
     - Triple-ball soft-capped `SWA` `Q/K/V` (`R_* = 2, λ_* = 1, ε_* = 1/2, η_* = 1/2 → t = 2`):
       `‖D_sc 2‖ ≤ (27 / 4) e^{-20}`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m33 {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Logarithmic `RMSNorm-ε → Muon Linear` Entry-Time Scaling (`D32 × M32`) -/

section RMSNormLogEntry

theorem muon_rmsnorm_linear_log_entry_scaling {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε_w ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam < R₀) (hεw : 0 < ε_w)
    (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    ∀ t : ℕ,
      Real.log ((R₀ - 1 / lam) / ε_w) / (η * lam) ≤ (t : ℝ) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / r ∧
      (1 / lam + ε_w) * ‖v‖ / r ≤ (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε := by
  intro r Drms Dlin t ht
  have hth := muon_rmsnorm_linear_jacobian_exp_rate W U hη hlam hηlam hW0 hR₀.le hU hstep hε x v
  have hentry := log_entry_aux_m33 hR₀ hη hlam hεw ht
  refine ⟨hth.2.2.2.2.2 t ε_w hεw hentry, ?_⟩
  have hle : Real.sqrt ε ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hε) hle

end RMSNormLogEntry

/-! ### 2. Triple-Log Soft-Capped `SWA` `Q/K/V` Entry Scaling (`D32 × M32`) -/

section SoftcapQKVTripleLog

theorem muon_softcap_swa_qkv_triple_log_entry_scaling {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 ε_q η_k lam_k R_k0 ε_k η_v lam_v R_v0 ε_v c R_x R_k δ_q κ : ℝ}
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
    ∀ t : ℕ,
      max (Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q))
        (max (Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k))
          (Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v))) ≤ (t : ℝ) →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q := by
  intro Win u psc w μsc V Dsc t ht
  have hq : Real.log ((R_q0 - 1 / lam_q) / ε_q) / (η_q * lam_q) ≤ (t : ℝ) :=
    le_trans (le_max_left _ _) ht
  have hk_t : Real.log ((R_k0 - 1 / lam_k) / ε_k) / (η_k * lam_k) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hv_t : Real.log ((R_v0 - 1 / lam_v) / ε_v) / (η_v * lam_v) ≤ (t : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hth := muon_softcap_swa_qkv_exp_rate W i W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0.le hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0.le hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0.le hUV hstepV
    hc z hκ Δq hΔq k x hk hx
  exact hth.2 t ε_q ε_k ε_v hε_q hε_k hε_v
    (log_entry_aux_m33 hRq0 hη_q hlam_q hε_q hq)
    (log_entry_aux_m33 hRk0 hη_k hlam_k hε_k hk_t)
    (log_entry_aux_m33 hRv0 hη_v hlam_v hε_v hv_t)

end SoftcapQKVTripleLog

/-! ### 3. Unified Round-24 Certificate (`A32 × O33 × D32 × M24`) -/

section UnifiedRound24

theorem unified_round24_softcap_rmsnorm_certificate
    {T m d d_k d_v H_pac K_pac n_pac : ℕ} (W : ℕ) (i : Fin T)
    (hHpac : 1 ≤ H_pac) (hKpac : 1 ≤ K_pac) (hnpac : 1 ≤ n_pac)
    (W_rms U_rms : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η_r lam_r R_r0 ε_r : ℝ}
    (hη_r : 0 < η_r) (hlam_r : 0 < lam_r) (hηlam_r : η_r * lam_r ≤ 1)
    (hWr0 : SpecLe (W_rms 0) R_r0) (hRr0 : R_r0 ≤ 1 / lam_r) (hUr : ∀ t, SpecLe (U_rms t) 1)
    (hstepR : ∀ t, W_rms (t + 1) = (1 - η_r * lam_r) • W_rms t + η_r • U_rms t)
    (hεr : 0 < ε_r) (x_r v_r : EuclideanSpace ℝ (Fin d))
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
    (z_attn : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z_attn t j / c) ^ 2 ≤ κ)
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
    let r : ℝ := Real.sqrt (‖x_r‖ ^ 2 + ε_r)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v_r - ((r ^ 2)⁻¹ * inner ℝ x_r v_r) • x_r)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W_rms t) Drms
    let Win := swaWin W i
    let u_a : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k_attn j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun l => logitSoftcap27 c (z_attn t l)) i
    let w_a : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z_attn t j / c) ^ 2) * u_a t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w_a t j
    let V_a : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x_attn j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w_a t j - μsc t)) • V_a t j
    let μ_p : Fin H_pac → ℝ := fun hh => ∑ j : Fin K_pac, p_pac j * ℓ_pac hh j
    let emp : Fin H_pac → (Fin n_pac → Fin K_pac) → ℝ :=
      fun hh xs => (∑ j : Fin n_pac, ℓ_pac hh (xs j)) / (n_pac : ℝ)
    let w_p : (Fin n_pac → Fin K_pac) → ℝ := fun xs => ∏ j : Fin n_pac, p_pac (xs j)
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v_r‖ / (lam_r * r) ∧ ‖Dlin t‖ ≤ ‖v_r‖ / (lam_r * Real.sqrt ε_r)) ∧
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) ∧
    (∀ x0 : ℝ, 1 / Real.cosh x0 ^ 2 ≤ 4 * Real.exp (-2 * |x0|)) ∧
    (∀ t : ℕ, ∀ j : Fin T,
      psc t j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1))) ∧
    (∑ xs ∈ Finset.univ.filter (fun xs : Fin n_pac → Fin K_pac =>
        ∃ hh : Fin H_pac, ε_p ≤ |emp hh xs - μ_p hh|), w_p xs ≤ δ_p) := by
  intro r Drms Dlin Win u_a psc w_a μsc V_a Dsc μ_p emp w_p
  have hrms := muon_rmsnorm_linear_jacobian_chain W_rms U_rms hη_r hlam_r hηlam_r hWr0 hRr0
    hUr hstepR hεr x_r v_r
  have hqkv := muon_softcap_swa_qkv_jacobian_bound W i W_Q U_Q W_K U_K W_V U_V
    hη_q hlam_q hηlam_q hWQ0 hRq0 hUQ hstepQ
    hη_k hlam_k hηlam_k hWK0 hRk0 hUK hstepK
    hη_v hlam_v hηlam_v hWV0 hRv0 hUV hstepV
    hc z_attn hκ Δq hΔq k_attn x_attn hk_attn hx_attn
  have hsw := fun t => muon_softcap_swa_jacobian_bound W i W_V U_V hη_v hlam_v hηlam_v hWV0 hRv0
    hUV hstepV hc (z_attn t) (u_a t) x_attn hx_attn (hκ t)
  have hpac := pac_finite_class_sample_complexity hHpac hKpac hnpac p_pac ℓ_pac a b ε_p δ_p
    hp_pac hsp_pac hab hℓ_pac hεp hδp0 hδp1 hsamp
  exact ⟨fun t => ⟨hrms.2.2.1 t, hrms.2.2.2.1 t⟩, hqkv.2,
    fun x0 => (sech_sq_bounds x0).2.2, fun t j => (hsw t).2.2.2.2.2 j, hpac.2⟩

end UnifiedRound24

/-! ### 4. Concrete Quantitative Witnesses (`softcap_rmsnorm_m33_witness`) -/

section Witnesses

private def rectEmbedM33 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_m33 : SpecLe rectEmbedM33 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedM33]
  norm_num

private lemma specLe_smul_m33 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **M33 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 24, 163rd Lean File!)**:
Both witnesses use nonzero rectangular matrices `ℝ^{3 × 2}` initialized strictly outside their
absorbing balls (`4 • E` / `2 • E`):
1. `RMSNorm-ε → W` (`R₀ = 4, λ = 1/2, ε_w = 1/2, η = 1/2 → t = 6`): `‖D_lin 6‖ ≤ 5 / (2 √2)`!
2. Triple-ball soft-capped `SWA` `Q/K/V` (`R_* = 2, λ_* = 1, ε_* = 1/2, η_* = 1/2 → t = 2`):
   `‖D_sc 2‖ ≤ (27 / 4) e^{-20}`! -/
theorem softcap_rmsnorm_m33_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM33
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     ‖rectMatToEuclLin (W 6) D_orth‖ ≤ 5 / (2 * Real.sqrt 2)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedM33
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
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
     ‖∑ j ∈ Win, (psc 2 j * (w 2 j - μsc 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       (27 / 4) * Real.exp (-20)) := by
  have hW4 : SpecLe ((4 : ℝ) • rectEmbedM33) 4 := by
    simpa using specLe_smul_m33 specLe_rectEmbed32_m33 (by norm_num : (0 : ℝ) ≤ 4)
  have hW2 : SpecLe ((2 : ℝ) • rectEmbedM33) 2 := by
    simpa using specLe_smul_m33 specLe_rectEmbed32_m33 (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_, ?_⟩
  · intro e2 E W x v_orth r D_orth
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
      nlinarith [norm_nonneg x]
    have hv_norm : ‖v_orth‖ = 1 := by
      have hsq : ‖v_orth‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_orth, e2]
      nlinarith [norm_nonneg v_orth]
    have htime : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2 : ℝ) * (1 / 2)) ≤
        ((6 : ℕ) : ℝ) := by
      have h4 : (4 : ℝ) ≤ Real.exp (3 / 2) := by
        have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : (Real.exp (3 / 2)) ^ 2 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have h16 : (16 : ℝ) < (Real.exp 1) ^ 3 := by nlinarith [sq_nonneg (Real.exp 1)]
        nlinarith [Real.exp_pos (3 / 2)]
      have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
        calc Real.log (4 : ℝ) ≤ Real.log (Real.exp (3 / 2)) := Real.log_le_log (by norm_num) h4
          _ = 3 / 2 := Real.log_exp _
      norm_num; linarith
    have hb := (muon_rmsnorm_linear_log_entry_scaling W (fun _ => E)
      (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_w := 1 / 2) (ε := 1)
      (by norm_num) (by norm_num) (by norm_num) hW4 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m33) (fun _ => rfl) (by norm_num) x v_orth 6 htime).1
    exact hb.trans_eq (by rw [hv_norm, hx_norm]; norm_num; ring)
  · intro e2 E W_Q z Δq k x Win u psc w μsc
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
    have htime : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2 : ℝ) * 1) ≤ ((2 : ℕ) : ℝ) := by
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc Real.log (2 : ℝ) ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
          _ = 1 := Real.log_exp 1
      norm_num; linarith
    have hb := muon_softcap_swa_qkv_triple_log_entry_scaling (T := 5) (d := 2) (d_k := 3) (d_v := 3)
      1 3 W_Q (fun _ => E) W_Q (fun _ => E) W_Q (fun _ => E)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2) (ε_q := 1 / 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2) (ε_k := 1 / 2)
      (η_v := 1 / 2) (lam_v := 1) (R_v0 := 2) (ε_v := 1 / 2)
      (c := 1) (R_x := 1) (R_k := 1) (δ_q := 1 / 2) (κ := 4 * Real.exp (-20))
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m33) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m33) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num) (by norm_num)
      (fun _ => specLe_rectEmbed32_m33) (fun _ => rfl)
      (by norm_num) z hκ Δq hΔq k x hk hx 2 (max_le htime (max_le htime htime))
    have hval : (1 * 1 * (4 * Real.exp (-20)) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / 1 + 1 / 2) * (1 / 1 + 1 / 2) * (1 / 1 + 1 / 2) * (1 / 2) =
        (27 / 4) * Real.exp (-20) := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hmin]; field_simp [hs]; ring
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
