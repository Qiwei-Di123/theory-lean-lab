import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.D28MuonLSKLExpAndSwiGLURate
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat

/-!
# M29 (`M24 × M26 × M28 × A28 × O29 × D28` | Deepens `M-1`, `M-4`, `M-5` — closes Round 20, 147th Lean file):
# Quintuple-Logarithmic `Muon` `Concat-MHA + SwiGLU` Entry-Time Scaling, `Label-Smoothing` `KL` LM-Head Log Entry Scaling & Unified Round-20 `Llama-SwiGLU + Gemma2-Softcap + Label-Smoothing` Certificate

Closes Round 20 (`A28 → O29 → D28 → M29`) with fully **rectangular** weight families throughout
(zero square-matrix restriction anywhere!):

1. **Quintuple-Logarithmic `Muon` Rectangular `Concat-MHA + SwiGLU` Entry-Time Scaling (`muon_concat_mha_swiglu_quint_log_entry_scaling`)**:
   - Composes `D28.muon_concat_mha_swiglu_exp_entry_bound` when `1/λ_* < R_*` for all 5 rectangular
     weight families (`W_O_cat`, `W_V`, `W_gate`, `W_up`, `W_down`), ANY `ε_* > 0`, depth `L ≥ 1`
     (`α = β = 1 / L`), and `t ≥ max_{k ∈ {o,v,g,u,d}} (log((R_k - 1/λ_k)/ε_k)/(η_k λ_k))`:
     proves **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + (1/λ_o + ε_o) * √H * (1/λ_v + ε_v) + (1/λ_d + ε_d) * (1/λ_g + ε_g) * (1/λ_u + ε_u)`**!

2. **Logarithmic `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap LM-Head Entry-Time Scaling (`muon_ls_lm_head_log_entry_scaling`)**:
   - Composes `D28.muon_ls_kl_exp_stability` for rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`, `1/λ_lm < R₀`),
     `ε_lm > 0`, `α ∈ [0, 1]`, `c > 0`, and `t ≥ log((R₀ - 1/λ_lm)/ε_lm)/(η λ_lm)`:
     proves vocab-independent **`|Δ ceLoss ps(t)| ≤ 2 ε_h (1/λ_lm + ε_lm)`**,
     **`|Δ klDiv ps(t)| ≤ 2 ε_h (1/λ_lm + ε_lm)`**,
     **`ceLoss ps (softcap c ∘ z t) ≤ log V + 2 c`**, and
     **`|Δ ceLoss_sc ps(t)| ≤ 2 ε_h (1/λ_lm + ε_lm)`**!

3. **Unified Round-20 `Llama-SwiGLU + Gemma2-Softcap + Label-Smoothing` Certificate (`unified_round20_llama_gemma2_ls_certificate`)**:
   - Single end-to-end theorem uniting `A28.label_smoothing_ce_and_stability`,
     `D28.causal_softcap_uniform_anti_collapse`, rectangular `O29.muon_concat_mha_swiglu_stack_bound`,
     `O29.muon_label_smoothing_ce_kl_stability`, and `M24.pac_finite_class_sample_complexity`!

4. **Concrete Quantitative Witnesses (`llama_gemma2_ls_m29_witness`)**:
   - `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, R₀ = 4, ε_lm = 1/2, η = 1/2, ε_h = 1/4 → t = 6`:
     directly instantiates `muon_ls_lm_head_log_entry_scaling` to prove
     **`|Δ ceLoss_smooth(6)| ≤ 5/4`**, **`|Δ klDiv_smooth(6)| ≤ 5/4`**, **`ceLoss_smooth_sc(6) ≤ log 4 + 4`** (`4 ≤ e^{3/2}`)!
   - `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3` (truly rectangular!), `L = 4`, all 5 weight families
     strictly outside their balls (`R_o = 2, R_v = 2√2, R_g = R_u = 2, R_d = 4, ε_* = 1/2, η_* = 1/2 → t = 12`):
     directly instantiates `muon_concat_mha_swiglu_quint_log_entry_scaling` to prove
     **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 69/8 + 3 * √2 / 4`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m29 {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Quintuple-Logarithmic `Muon` Rectangular `Concat-MHA + SwiGLU` Entry-Time Scaling (`D28 × M28`) -/

section MuonSwiGLULogEntry

/-- **M29 Theorem 1 (Quintuple-Logarithmic `Muon` Rectangular `Concat-MHA + SwiGLU` Entry-Time Scaling)**:
Composes `D28.muon_concat_mha_swiglu_exp_entry_bound` across all 5 rectangular weight families
(`W_O_cat`, `W_V`, `W_gate`, `W_up`, `W_down` — zero square-matrix assumption!) uniformly across all depths `L ≥ 1`. -/
theorem muon_concat_mha_swiglu_quint_log_entry_scaling {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o ε_o η_v lam_v R_v ε_v η_g lam_g R_g ε_g
      η_u lam_u R_u ε_u η_d lam_d R_d ε_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o < R_o) (hε_o : 0 < ε_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : 1 / lam_v < R_v) (hε_v : 0 < ε_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g < R_g) (hε_g : 0 < ε_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u < R_u) (hε_u : 0 < ε_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d < R_d) (hε_d : 0 < ε_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let T_o := Real.log ((R_o - 1 / lam_o) / ε_o) / (η_o * lam_o)
    let T_v := Real.log ((R_v - 1 / lam_v) / ε_v) / (η_v * lam_v)
    let T_g := Real.log ((R_g - 1 / lam_g) / ε_g) / (η_g * lam_g)
    let T_u := Real.log ((R_u - 1 / lam_u) / ε_u) / (η_u * lam_u)
    let T_d := Real.log ((R_d - 1 / lam_d) / ε_d) / (η_d * lam_d)
    ∀ t : ℕ, max T_o (max T_v (max T_g (max T_u T_d))) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
            (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) := by
  intro α V_step WO_step mlp_step T_o T_v T_g T_u T_d t ht i
  have hd28 := (muon_concat_mha_swiglu_exp_entry_bound hε hL
    hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo.le hUO hstepO
    W_V U_V hWV0 hRv.le hUV hstepV
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg.le hUg hstepG hWu0 hRu.le hUu hstepU hWd0 hRd.le hUd hstepD
    z hz_causal h₀ h₀).2.1
  have h1 : T_o ≤ (t : ℝ) := le_trans (le_max_left _ _) ht
  have hm1 : max T_v (max T_g (max T_u T_d)) ≤ (t : ℝ) := le_trans (le_max_right _ _) ht
  have h2 : T_v ≤ (t : ℝ) := le_trans (le_max_left _ _) hm1
  have hm2 : max T_g (max T_u T_d) ≤ (t : ℝ) := le_trans (le_max_right _ _) hm1
  have h3 : T_g ≤ (t : ℝ) := le_trans (le_max_left _ _) hm2
  have hm3 : max T_u T_d ≤ (t : ℝ) := le_trans (le_max_right _ _) hm2
  have h4 : T_u ≤ (t : ℝ) := le_trans (le_max_left _ _) hm3
  have h5 : T_d ≤ (t : ℝ) := le_trans (le_max_right _ _) hm3
  exact hd28 t ε_o ε_v ε_g ε_u ε_d hε_o hε_v hε_g hε_u hε_d
    (log_entry_aux_m29 hRo hη_o hlam_o hε_o h1)
    (log_entry_aux_m29 hRv hη_v hlam_v hε_v h2)
    (log_entry_aux_m29 hRg hη_g hlam_g hε_g h3)
    (log_entry_aux_m29 hRu hη_u hlam_u hε_u h4)
    (log_entry_aux_m29 hRd hη_d hlam_d hε_d h5) i

end MuonSwiGLULogEntry

/-! ### 2. Logarithmic `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap LM-Head Entry Scaling (`D28 × M28`) -/

section MuonLSLogEntry

/-- **M29 Theorem 2 (Logarithmic `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap LM-Head Entry Scaling)**:
Composes `D28.muon_ls_kl_exp_stability` for rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`) starting
outside `1 / λ_lm` (`1 / λ_lm < R₀`). -/
theorem muon_ls_lm_head_log_entry_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_lm ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hε_lm : 0 < ε_lm)
    (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_lm) / (η * lam) ≤ (t : ℝ) →
      |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c ∧
      |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
        ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * (1 / lam + ε_lm) := by
  intro ps z z' t ht
  have hd28 := muon_ls_kl_exp_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀.le hU hstep
    hα0 hα1 hc p hp_nn hp_sum h h' hdiff
  have hcond := log_entry_aux_m29 hR₀ hη hlam hε_lm ht
  have hBt : 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam) ≤ 1 / lam + ε_lm := by
    have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (η * lam)))).le
    have hc_eq : Real.exp (-((t : ℝ) * (η * lam))) * (ε_lm * Real.exp ((t : ℝ) * (η * lam))) = ε_lm := by
      calc Real.exp (-((t : ℝ) * (η * lam))) * (ε_lm * Real.exp ((t : ℝ) * (η * lam)))
          = ε_lm * (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = ε_lm * Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
        _ = ε_lm := by simp
    linarith
  have h2εh : 0 ≤ 2 * ε_h := by linarith [norm_nonneg (h - h')]
  have hmul := mul_le_mul_of_nonneg_left hBt h2εh
  exact ⟨le_trans (hd28.2.1 t) hmul,
         le_trans (hd28.2.2.2.1 t) hmul,
         hd28.2.2.2.2.1 t,
         le_trans (hd28.2.2.2.2.2 t) hmul⟩

end MuonLSLogEntry

/-! ### 3. Unified Round-20 `Llama-SwiGLU + Gemma2-Softcap + Label-Smoothing` Certificate (`A28 × O29 × D28 × M24`) -/

section UnifiedRound20

/-- **M29 Theorem 3 (Unified Round-20 `Llama-SwiGLU + Gemma2-Softcap + Label-Smoothing` Certificate)**:
Simultaneously unites `A28.label_smoothing_ce_and_stability`,
`D28.causal_softcap_uniform_anti_collapse`, rectangular `O29.muon_concat_mha_swiglu_stack_bound`,
`O29.muon_label_smoothing_ce_kl_stability`, and `M24.pac_finite_class_sample_complexity`. -/
theorem unified_round20_llama_gemma2_ls_certificate
    {V H T d d_v d_ff L H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (p_ce z_ce w_ce : Fin V → ℝ) {α_ls c_sc δ_ce : ℝ}
    (hα0 : 0 ≤ α_ls) (hα1 : α_ls ≤ 1) (hc_sc : 0 < c_sc)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (z_att : ℕ → Fin T → ℝ) (i_q j_k : Fin T) (hi_q : 1 ≤ i_q.val) (hj_k : j_k ≤ i_q)
    {ε_s η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε_s : 0 < ε_s)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm ε_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm h'_lm : EuclideanSpace ℝ (Fin d)) (hdiff_lm : ‖h_lm - h'_lm‖ ≤ ε_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let ps := smoothLabel α_ls p_ce
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    (ceLoss ps z_ce = finEnt ps + klDiv ps (smaxVec z_ce) ∧
     0 ≤ klDiv ps (smaxVec z_ce) ∧
     |ceLoss ps z_ce - ceLoss ps w_ce| ≤ 2 * δ_ce ∧
     ceLoss ps (fun j => logitSoftcap27 c_sc (z_ce j)) ≤ Real.log (V : ℝ) + 2 * c_sc) ∧
    (∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 c_sc (z_att t k)) i_q j_k ≤
        Real.exp (2 * c_sc) / (Real.exp (2 * c_sc) + (i_q.val : ℝ)) ∧
      (i_q.val : ℝ) / (Real.exp (2 * c_sc) + (i_q.val : ℝ)) ≤
        1 - causalSmax (fun k => logitSoftcap27 c_sc (z_att t k)) i_q j_k) ∧
    ((∀ t i, ‖fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀' L j =
         fullMHACatBlockStack ε_s α α (z_s t) (V_step t) (WO_step t) (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ,
      |ceLoss ps ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)) -
        ceLoss ps ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm))| ≤ 2 * ε_h / lam_lm ∧
      |klDiv ps (smaxVec ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm))) -
        klDiv ps (smaxVec ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm)))| ≤ 2 * ε_h / lam_lm) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac) := by
  intro ps α V_step WO_step mlp_step
  have hls := label_smoothing_ce_and_stability hV hα0 hα1 hc_sc p_ce z_ce w_ce
    hp_ce_nn hp_ce_sum hdiff_ce
  have hatt := fun t => causal_softcap_uniform_anti_collapse hc_sc z_att i_q j_k hi_q hj_k t
  have hst := muon_concat_mha_swiglu_stack_bound hε_s hL
    hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo hUO hstepO
    W_V U_V hWV0 hRv hUV hstepV
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD
    z_s hz_causal h₀ h₀'
  have hlm := muon_label_smoothing_ce_kl_stability hV W_lm U_lm hη_lm hlam_lm hηlam_lm
    hWlm0 hRlm hUlm hstep_lm hα0 hα1 hc_sc p_ce hp_ce_nn hp_ce_sum h_lm h'_lm hdiff_lm
  have hpac := (pac_finite_class_sample_complexity hH_pac hK_pac hn_pac
    p_pac ℓ_pac a b ε_pac δ_pac hp_pac hsp_pac hab hℓ_pac hε_pac hδ0 hδ1 hsamp).2
  exact ⟨⟨hls.2.2.2.1, hls.2.2.2.2.1, hls.2.2.2.2.2.1, hls.2.2.2.2.2.2⟩,
         fun t => ⟨(hatt t).1, (hatt t).2.2⟩,
         ⟨hst.2.1, hst.2.2⟩,
         fun t => ⟨hlm.2.2.1 t, hlm.2.2.2.2.1 t⟩,
         hpac⟩

end UnifiedRound20

/-! ### 4. Concrete Quantitative Witnesses (`llama_gemma2_ls_m29_witness`) -/

section Witnesses

/-- **M29 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 20, 147th Lean File!)**:
1. `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, R₀ = 4, ε_lm = 1/2, η = 1/2, ε_h = 1/4 → t = 6`:
   directly instantiates `muon_ls_lm_head_log_entry_scaling` (`4 ≤ e^{3/2}`) to prove
   `|Δ ceLoss_smooth(6)| ≤ 5/4`, `|Δ klDiv_smooth(6)| ≤ 5/4`, and `ceLoss_smooth_sc(6) ≤ log 4 + 4`!
2. `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular weight families strictly outside
   their balls (`R_o = 2, R_v = 2√2, R_g = R_u = 2, R_d = 4, ε_* = 1/2, η_* = 1/2 → t = 12`):
   directly instantiates `muon_concat_mha_swiglu_quint_log_entry_scaling` (`2^8 = 256 ≤ e^{12}`) to prove
   `‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 69/8 + 3 * √2 / 4`! -/
theorem llama_gemma2_ls_m29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let ps := smoothLabel (1 / 4) (![0, 0, 0, 1] : Fin 4 → ℝ)
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |ceLoss ps (z 6) - ceLoss ps (z' 6)| ≤ 5 / 4 ∧
     |klDiv ps (smaxVec (z 6)) - klDiv ps (smaxVec (z' 6))| ≤ 5 / 4 ∧
     ceLoss ps (fun j => logitSoftcap27 2 (z 6 j)) ≤ Real.log 4 + 4) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let rV : ℝ := 1 - 1 / (2 * Real.sqrt 2)
     let cV : ℕ → ℝ := fun t => rV ^ t * (2 * Real.sqrt 2) + (1 - rV ^ t) * Real.sqrt 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cV t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (WO_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 69 / 8 + 3 * Real.sqrt 2 / 4) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog4 : Real.log 4 ≤ (3 / 2 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have he3 : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      rw [he3]
      have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith [show (4 : ℝ) ^ 2 ≤ (2.718 : ℝ) ^ 3 by norm_num]
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog2 : Real.log 2 ≤ (3 / 4 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow] at hlog4
    norm_num at hlog4; linarith
  refine ⟨?_, ?_⟩
  · intro e W₀ cT W_lm ps h h' z z'
    have hSpecW0 : SpecLe W₀ 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, W₀]
      norm_num
    have hW0 : SpecLe (W_lm 0) 4 := by
      have hs := specLe_smul (4 : ℝ) hSpecW0; norm_num [W_lm, cT] at hs ⊢; exact hs
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm t + (1 / 2 : ℝ) • W₀ := by
      intro t; dsimp only [W_lm, cT]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hdiff : ‖h - h'‖ ≤ 1 / 4 := by
      have hsq : ‖h - h'‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [h, h', e]
      nlinarith [norm_nonneg (h - h')]
    have ht6 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2) * (1 / 2)) ≤ ((6 : ℕ) : ℝ) := by
      norm_num; linarith
    have hm := muon_ls_lm_head_log_entry_scaling (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_lm := 1 / 2)
      (ε_h := 1 / 4) (α := 1 / 4) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (by norm_num)
      (fun _ => hSpecW0) hstep (by norm_num) (by norm_num) (by norm_num)
      ![0, 0, 0, 1] (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_four]; simp)
      h h' hdiff 6 ht6
    exact ⟨(hm.1).trans_eq (by norm_num), (hm.2.1).trans_eq (by norm_num),
           (hm.2.2.1).trans_eq (by norm_num)⟩
  · intro e W_O0 W_gu0 W_d0 c1 cD rV cV W_O_cat W_V W_gate W_up W_down
      V_step WO_step mlp_step z h₀ i
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
    have hsq2_lt2 : Real.sqrt 2 < 2 := by nlinarith
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpecWO0 : SpecLe W_O0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, W_O0]
      norm_num; nlinarith [sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]
    have hSpecWgu0 : SpecLe W_gu0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_gu0]
      norm_num
    have hSpecWd0 : SpecLe W_d0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_d0]
      norm_num; nlinarith [sq_nonneg (v 2)]
    have hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWO0; norm_num [W_O_cat, c1] at hs ⊢; exact hs
    have hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) (2 * Real.sqrt 2) := fun _ _ => by
      have hs := specLe_smul (2 * Real.sqrt 2) hSpecI
      simpa [W_V, cV, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)] using hs
    have hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_gate, c1] at hs ⊢; exact hs
    have hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_up, c1] at hs ⊢; exact hs
    have hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) 4 := fun _ => by
      have hs := specLe_smul (4 : ℝ) hSpecWd0; norm_num [W_down, cD] at hs ⊢; exact hs
    have hηlam_v : (1 / 2 : ℝ) * (1 / Real.sqrt 2) ≤ 1 := by
      rw [show (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) by ring]
      rw [div_le_one (by positivity)]; linarith
    have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 := by
      intro _ t; dsimp only [W_O_cat, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - (1 / 2 : ℝ) * (1 / Real.sqrt 2)) • W_V ℓ hd t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ t; dsimp only [W_V, cV, rV]; rw [smul_smul, ← add_smul]; congr 1
      have h1 : (1 - (1 / 2 : ℝ) * (1 / Real.sqrt 2)) = 1 - 1 / (2 * Real.sqrt 2) := by ring
      have ha : (1 - (1 - 1 / (2 * Real.sqrt 2))) * Real.sqrt 2 = 1 / 2 := by
        field_simp [hsq2_pos.ne']; ring
      have hinv : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hsq2_pos.ne'
      rw [h1, pow_succ]
      linear_combination -ha + hinv
    have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_gate, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_up, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t + (1 / 2 : ℝ) • W_d0 := by
      intro _ t; dsimp only [W_down, cD]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have ht_o : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1) ≤ ((12 : ℕ) : ℝ) := by
      norm_num; linarith
    have ht_d : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2) * (1 / 2)) ≤ ((12 : ℕ) : ℝ) := by
      norm_num; linarith
    have ht_v : Real.log ((2 * Real.sqrt 2 - 1 / (1 / Real.sqrt 2)) / (1 / 2)) /
        ((1 / 2) * (1 / Real.sqrt 2)) ≤ ((12 : ℕ) : ℝ) := by
      have harg : (2 * Real.sqrt 2 - 1 / (1 / Real.sqrt 2)) / (1 / 2) = 2 * Real.sqrt 2 := by
        field_simp [hsq2_pos.ne']; ring
      have hden : (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      rw [harg, hden, div_div_eq_mul_div, div_one]
      have hle4 : Real.log (2 * Real.sqrt 2) ≤ Real.log 4 :=
        Real.log_le_log (by positivity) (by linarith)
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      push_cast; nlinarith
    have hmax : max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (max (Real.log ((2 * Real.sqrt 2 - 1 / (1 / Real.sqrt 2)) / (1 / 2)) / ((1 / 2) * (1 / Real.sqrt 2)))
        (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2) * (1 / 2)))))) ≤ ((12 : ℕ) : ℝ) :=
      max_le ht_o (max_le ht_v (max_le ht_o (max_le ht_o ht_d)))
    have hm := muon_concat_mha_swiglu_quint_log_entry_scaling (H := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (ε := 1 / 4)
      (η_o := 1 / 2) (lam_o := 1) (R_o := 2) (ε_o := 1 / 2)
      (η_v := 1 / 2) (lam_v := 1 / Real.sqrt 2) (R_v := 2 * Real.sqrt 2) (ε_v := 1 / 2)
      (η_g := 1 / 2) (lam_g := 1) (R_g := 2) (ε_g := 1 / 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u := 2) (ε_u := 1 / 2)
      (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 4) (ε_d := 1 / 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) hηlam_v
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_O_cat (fun _ _ => W_O0) hWO0 (by norm_num) (by norm_num) (fun _ _ => hSpecWO0) hstepO
      W_V (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) hWV0
      (by field_simp [hsq2_pos.ne']; linarith) (by norm_num) (fun _ _ _ => hSpecI) hstepV
      W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => W_d0)
      hWg0 (by norm_num) (by norm_num) (fun _ _ => hSpecWgu0) hstepG
      hWu0 (by norm_num) (by norm_num) (fun _ _ => hSpecWgu0) hstepU
      hWd0 (by norm_num) (by norm_num) (fun _ _ => hSpecWd0) hstepD
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ 12 hmax i
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (WO_step 12) (mlp_step 12) h₀ 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 12) (V_step 12)
          (WO_step 12) (mlp_step 12) h₀ 4 :=
      congrArg (fun α => fullMHACatBlockStack (1 / 4) α α (z 12) (V_step 12)
        (WO_step 12) (mlp_step 12) h₀ 4) h14.symm
    have hinv_v : (1 : ℝ) / (1 / Real.sqrt 2) = Real.sqrt 2 := by field_simp [hsq2_pos.ne']
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hst]
    exact le_of_eq_of_le (by congr 1) (hm.trans_eq (by
      rw [hinv_v, hcast]
      linear_combination (3 / 2 : ℝ) * hsq2_sq))

end Witnesses

end TheoryLab.NNSubRiemannian
