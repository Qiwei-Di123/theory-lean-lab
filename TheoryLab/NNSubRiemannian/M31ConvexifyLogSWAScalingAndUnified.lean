import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.D30MuonZLossConvexifyAndSWAEntry
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack

/-!
# M31 (`M24 × M30 × A30 × O31 × D30` | Deepens `M-1`, `M-4`, `M-5` — **closes Round 22, 155th Lean file!**):
# `O(log(2 α_z |lse z|)/(η α_z))` Convexification Scaling, Quintuple-Log `SWA + GQA + SwiGLU` Entry Scaling & Unified Round-22 Certificate

Closes Round 22 (`A30 → O31 → D30 → M31`) by uniting exact softmax `CE` Fisher–Hessian
curvature, `Z-Loss` shift-centering convexification, `Muon` LM-head global PSD thresholds,
rectangular 5-ball `SWA + GQA + SwiGLU` stacks (with exact `(min T (W+1)/T) · (H_kv/H)` KV
compression and multi-layer `K * W` receptive-field isolation), and finite-class `PAC`
generalization:

1. **Logarithmic `CE + Z-Loss` Convexification Time Scaling (`zloss_convexify_log_time_scaling`)**:
   - For `V ≥ 1, α_z > 0, η > 0, 2 η α_z ≤ 1`, `1 < 2 α_z |lseVec z|`, and
     `log(2 α_z |lseVec z|) / (2 η α_z) ≤ t`:
     proves global PSD `0 ≤ ceFisherQuad (z + c t) v + zLossHessQuad α_z (z + c t) v`
     for ALL `v : Fin V → ℝ`!

2. **Quintuple-Logarithmic Rectangular `Muon` `SWA + GQA + SwiGLU` Entry-Time Scaling
   (`muon_swa_gqa_swiglu_quint_log_entry_scaling`)**:
   - Shared `W_V_kv` indexed only by `Fin H_kv` (KV weight ratio `H_kv / H`, KV-cache cap ratio
     `(min T (W + 1) / T) * (H_kv / H) ≤ ((W + 1) / T) * (H_kv / H)`), all 5 rectangular weight
     families starting outside `1 / λ_* < R_*`, `ε_* > 0`, and
     `t ≥ max_{k ∈ {o,v,g,u,d}} log((R_k - 1 / λ_k) / ε_k) / (η_k λ_k)`:
     proves `‖h_L(t, i)‖ ≤ ‖h₀ i‖ + (1/λ_o + ε_o) √H (1/λ_v + ε_v) + (1/λ_d + ε_d)(1/λ_g + ε_g)(1/λ_u + ε_u)`!

3. **Unified Round-22 Certificate (`unified_round22_fisher_swa_gqa_certificate`)**:
   - Single end-to-end theorem uniting `A30.ce_fisher_hessian_and_zloss_shift_curvature`,
     `O31.muon_ce_zloss_hessian_psd_and_ceiling`, `O31.muon_swa_gqa_swiglu_stack_bound`,
     and `M24.pac_finite_class_sample_complexity`!

4. **Concrete Quantitative Witnesses (`fisher_swa_gqa_m31_witness`)**:
   - `V = 2, z = ![-6, -6], α_z = 1/4, η = 1/2 → t = 4` directly instantiating
     `zloss_convexify_log_time_scaling` (global PSD for ALL `v : Fin 2 → ℝ`)!
   - `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families
     strictly outside their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, ε_* = 1/2, η_* = 1/2 → t = 12`):
     KV cache `8 / 40 = 1 / 5` and **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 81 / 8`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux_m31 {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Logarithmic `CE + Z-Loss` Convexification Time Scaling (`D30 × M30`) -/

section ConvexifyLogScaling

/-- **M31 Theorem 1 (Logarithmic `CE + Z-Loss` Convexification Time Scaling)**:
Composes `D30.zloss_shift_convexification_exp_rate` to prove global PSD of `CE + Z-Loss` for ALL
directions `v : Fin V → ℝ` once `t ≥ log(2 α_z |lseVec z|) / (2 η α_z)`. -/
theorem zloss_convexify_log_time_scaling {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (z : Fin V → ℝ) (hinit : 1 < 2 * α_z * |lseVec z|)
    (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    ∀ t : ℕ, Real.log (2 * α_z * |lseVec z|) / (2 * η * α_z) ≤ (t : ℝ) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v := by
  intro t ht v
  have h1 : Real.log (2 * α_z * |lseVec z|) ≤ (t : ℝ) * (2 * η * α_z) :=
    (div_le_iff₀ (by positivity)).mp ht
  have hcond : 2 * α_z * |lseVec z| ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) := by
    calc 2 * α_z * |lseVec z|
        = Real.exp (Real.log (2 * α_z * |lseVec z|)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) := Real.exp_le_exp.mpr h1
  exact (zloss_shift_convexification_exp_rate hV hα hη hηα p_tgt hp_sum z c hc0 hstep).2.2
    t hcond v

end ConvexifyLogScaling

/-! ### 2. Quintuple-Logarithmic Rectangular `Muon` `SWA + GQA + SwiGLU` Entry Scaling (`D30 × M30`) -/

section MuonSWALogEntry

/-- **M31 Theorem 2 (Quintuple-Logarithmic Rectangular `Muon` `SWA + GQA + SwiGLU` Entry-Time Scaling)**:
Shared `W_V_kv` indexed only by `Fin H_kv` (KV weight ratio `H_kv / H`, KV-cache cap ratio
`(min T (W+1) / T) * (H_kv / H) ≤ ((W+1) / T) * (H_kv / H)`), all 5 rectangular weight families
starting outside `1 / λ_* < R_*`. -/
theorem muon_swa_gqa_swiglu_quint_log_entry_scaling {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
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
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v < R_v) (hε_v : 0 < ε_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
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
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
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
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    ∀ t : ℕ, max T_o (max T_v (max T_g (max T_u T_d))) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
            (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) := by
  intro α V_kv_step WO_step mlp_step T_o T_v T_g T_u T_d
  have hd30 := muon_swa_gqa_swiglu_exp_entry_bound W hT hH hdv hd grp hε hL
    hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo.le hUO hstepO
    W_V_kv U_V_kv hWV0 hRv.le hUV hstepV
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg.le hUg hstepG hWu0 hRu.le hUu hstepU hWd0 hRd.le hUd hstepD
    z hz_window h₀ h₀
  refine ⟨hd30.1, hd30.2.1, hd30.2.2.1, fun t ht i => ?_⟩
  have h1 : T_o ≤ (t : ℝ) := le_trans (le_max_left _ _) ht
  have hm1 : max T_v (max T_g (max T_u T_d)) ≤ (t : ℝ) := le_trans (le_max_right _ _) ht
  have h2 : T_v ≤ (t : ℝ) := le_trans (le_max_left _ _) hm1
  have hm2 : max T_g (max T_u T_d) ≤ (t : ℝ) := le_trans (le_max_right _ _) hm1
  have h3 : T_g ≤ (t : ℝ) := le_trans (le_max_left _ _) hm2
  have hm3 : max T_u T_d ≤ (t : ℝ) := le_trans (le_max_right _ _) hm2
  have h4 : T_u ≤ (t : ℝ) := le_trans (le_max_left _ _) hm3
  have h5 : T_d ≤ (t : ℝ) := le_trans (le_max_right _ _) hm3
  exact hd30.2.2.2.2.1 t ε_o ε_v ε_g ε_u ε_d hε_o hε_v hε_g hε_u hε_d
    (log_entry_aux_m31 hRo hη_o hlam_o hε_o h1)
    (log_entry_aux_m31 hRv hη_v hlam_v hε_v h2)
    (log_entry_aux_m31 hRg hη_g hlam_g hε_g h3)
    (log_entry_aux_m31 hRu hη_u hlam_u hε_u h4)
    (log_entry_aux_m31 hRd hη_d hlam_d hε_d h5) i

end MuonSWALogEntry

/-! ### 3. Unified Round-22 Certificate (`A30 × O31 × D30 × M24`) -/

section UnifiedRound22

/-- **M31 Theorem 3 (Unified Round-22 Certificate)**:
Single end-to-end theorem uniting `A30.ce_fisher_hessian_and_zloss_shift_curvature`,
`O31.muon_ce_zloss_hessian_psd_and_ceiling`, `O31.muon_swa_gqa_swiglu_stack_bound`,
and `M24.pac_finite_class_sample_complexity`. -/
theorem unified_round22_fisher_swa_gqa_certificate
    {V H H_kv T d d_v d_ff L H_pac n_pac K_pac : ℕ} (W : ℕ)
    (hV : 1 ≤ V) (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (grp : Fin H → Fin H_kv)
    (p_ce z_ce v_ce : Fin V → ℝ) {α_z : ℝ} (hα_z : 0 < α_z)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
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
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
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
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z_s t ℓ u' i hd j = z_s t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm R_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm : EuclideanSpace ℝ (Fin d)) (hRh : ‖h_lm‖ ≤ R_h)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let z_lm : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)
    (0 ≤ ceFisherQuad z_ce v_ce ∧ ceFisherQuad z_ce v_ce ≤ (1 / 2) * ∑ i : Fin V, (v_ce i) ^ 2 ∧
     ceFisherQuad z_ce (fun _ => 1) = 0) ∧
    ((∀ t : ℕ, ∀ v : Fin V → ℝ,
       |ceFisherQuad (z_lm t) v + zLossHessQuad α_z (z_lm t) v| ≤
         ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam_lm)) * ∑ i : Fin V, (v i) ^ 2) ∧
     (2 * α_z * (Real.log (V : ℝ) + R_h / lam_lm) ≤ 1 →
       ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z_lm t) v + zLossHessQuad α_z (z_lm t) v)) ∧
    ((((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
       ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
     (∀ t i, ‖swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
     (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
       swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K i =
         swaMHACatBlockStack W ε_s α α (z_s t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K i)) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac) := by
  intro α V_kv_step WO_step mlp_step z_lm
  have ha30 := ce_fisher_hessian_and_zloss_shift_curvature hV hα_z p_ce z_ce v_ce hp_ce_sum
  have ho31_h := muon_ce_zloss_hessian_psd_and_ceiling hV W_lm U_lm hη_lm hlam_lm hηlam_lm
    hWlm0 hRlm hUlm hstep_lm hα_z p_ce hp_ce_nn hp_ce_sum h_lm hRh
  have ho31_s := muon_swa_gqa_swiglu_stack_bound W hT hH hdv hd grp hε_s hL
    hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo hUO hstepO
    W_V_kv U_V_kv hWV0 hRv hUV hstepV
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD
    z_s hz_window h₀ h₀'
  have hpac := (pac_finite_class_sample_complexity hH_pac hK_pac hn_pac
    p_pac ℓ_pac a b ε_pac δ_pac hp_pac hsp_pac hab hℓ_pac hε_pac hδ0 hδ1 hsamp).2
  exact ⟨⟨ha30.2.2.2.2.1, ha30.2.2.2.2.2.1, ha30.2.2.2.1 1⟩,
         ⟨ho31_h.2.1, ho31_h.2.2⟩,
         ⟨ho31_s.2.1, ho31_s.2.2.2.2.1, ho31_s.2.2.2.2.2.2⟩,
         hpac⟩

end UnifiedRound22

/-! ### 4. Concrete Quantitative Witnesses (`fisher_swa_gqa_m31_witness`) -/

section Witnesses

/-- **M31 Theorem 4 (Concrete Quantitative Witnesses — closes Round 22, 155th Lean file!)**:
1. `V = 2, z = ![-6, -6], α_z = 1/4, η = 1/2 → t = 4`: directly instantiates
   `zloss_convexify_log_time_scaling` proving global PSD for ALL `v : Fin 2 → ℝ`!
2. `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families
   strictly outside their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, ε_* = 1/2, η_* = 1/2 → t = 12`):
   KV cache `8 / 40 = 1 / 5` and **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 81 / 8`**! -/
theorem fisher_swa_gqa_m31_witness :
    (let z : Fin 2 → ℝ := ![-6, -6]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     ∀ v : Fin 2 → ℝ,
       0 ≤ ceFisherQuad (fun j => z j + c 4) v + zLossHessQuad (1 / 4) (fun j => z j + c 4) v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     ∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 12) (gqaLift grp (V_kv_step 12)) (WO_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 81 / 8) := by
  have he1_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_gt : (20 : ℝ) < Real.exp 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  have he3_lt : Real.exp 3 < (32 : ℝ) := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 ≤ (32 : ℝ) by norm_num]
  have hlog4 : Real.log 4 ≤ (3 / 2 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; linarith
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog2_le : Real.log 2 ≤ (3 / 4 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow] at hlog4
    norm_num at hlog4; linarith
  have hlog2_gt : (3 / 5 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
      have : (Real.exp (3 / 5 : ℝ)) ^ 5 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; norm_num; linarith
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 5
    linarith
  refine ⟨?_, ?_⟩
  · intro z c
    have hlse : lseVec z = Real.log 2 - 6 := by
      unfold lseVec
      have hsum : ∑ j : Fin 2, Real.exp (z j) = 2 * Real.exp (-6) := by
        rw [Fin.sum_univ_two]; simp [z]; ring
      rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos (-6)).ne', Real.log_exp]; ring
    have hinit : 1 < 2 * (1 / 4 : ℝ) * |lseVec z| := by
      rw [hlse, abs_of_neg (by linarith)]; linarith
    have ht4 : Real.log (2 * (1 / 4 : ℝ) * |lseVec z|) / (2 * (1 / 2 : ℝ) * (1 / 4)) ≤ ((4 : ℕ) : ℝ) := by
      rw [hlse, abs_of_neg (by linarith)]
      have harg : 2 * (1 / 4 : ℝ) * -(Real.log 2 - 6) = (6 - Real.log 2) / 2 := by ring
      rw [harg]
      have hlog_le : Real.log ((6 - Real.log 2) / 2) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by linarith)]; linarith
      have hdiv : Real.log ((6 - Real.log 2) / 2) / (2 * (1 / 2 : ℝ) * (1 / 4)) =
          4 * Real.log ((6 - Real.log 2) / 2) := by ring
      rw [hdiv]; norm_num; linarith
    exact zloss_convexify_log_time_scaling (V := 2) (α_z := 1 / 4) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ![0, 1] (by rw [Fin.sum_univ_two]; simp) z hinit c rfl (fun _ => rfl) 4 ht4
  · intro e grp W_O0 W_gu0 W_d0 c1 cD W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpecWO0 : SpecLe W_O0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two, W_O0]
      norm_num
      nlinarith [sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1)), sq_nonneg (v (2, 0)),
        sq_nonneg (v (2, 1)), sq_nonneg (v (3, 0)), sq_nonneg (v (3, 1))]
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
    have hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) 2 := fun _ _ => by
      have hs := specLe_smul (2 : ℝ) hSpecI; norm_num [W_V_kv, c1] at hs ⊢; exact hs
    have hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_gate, c1] at hs ⊢; exact hs
    have hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_up, c1] at hs ⊢; exact hs
    have hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) 4 := fun _ => by
      have hs := specLe_smul (4 : ℝ) hSpecWd0; norm_num [W_down, cD] at hs ⊢; exact hs
    have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 := by
      intro _ t; dsimp only [W_O_cat, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_V_kv ℓ hk t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ t; dsimp only [W_V_kv, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_gate, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_up, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t + (1 / 2 : ℝ) • W_d0 := by
      intro _ t; dsimp only [W_down, cD]; rw [smul_smul, ← add_smul]; congr 1; ring
    have ht1 : Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1) ≤ ((12 : ℕ) : ℝ) := by
      norm_num; linarith
    have htD : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2) * (1 / 2)) ≤ ((12 : ℕ) : ℝ) := by
      norm_num; linarith
    have hmax : max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (max (Real.log ((2 - 1 / (1 : ℝ)) / (1 / 2)) / ((1 / 2) * 1))
        (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2)) / ((1 / 2) * (1 / 2)))))) ≤ ((12 : ℕ) : ℝ) :=
      max_le ht1 (max_le ht1 (max_le ht1 (max_le ht1 htD)))
    have hm := muon_swa_gqa_swiglu_quint_log_entry_scaling (H := 4) (H_kv := 2) (T := 5) (d := 2)
      (d_v := 2) (d_ff := 3) (L := 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) grp
      (ε := 1 / 4)
      (η_o := 1 / 2) (lam_o := 1) (R_o := 2) (ε_o := 1 / 2)
      (η_v := 1 / 2) (lam_v := 1) (R_v := 2) (ε_v := 1 / 2)
      (η_g := 1 / 2) (lam_g := 1) (R_g := 2) (ε_g := 1 / 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u := 2) (ε_u := 1 / 2)
      (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 4) (ε_d := 1 / 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_O_cat (fun _ _ => W_O0) hWO0 (by norm_num) (by norm_num) (fun _ _ => hSpecWO0) hstepO
      W_V_kv (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) hWV0 (by norm_num) (by norm_num)
      (fun _ _ _ => hSpecI) hstepV
      W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => W_d0)
      hWg0 (by norm_num) (by norm_num) (fun _ _ => hSpecWgu0) hstepG
      hWu0 (by norm_num) (by norm_num) (fun _ _ => hSpecWgu0) hstepU
      hWd0 (by norm_num) (by norm_num) (fun _ _ => hSpecWd0) hstepD
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i ⟨by omega, le_rfl⟩, hu j hj])
      h₀
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hcalc : (1 / (1 : ℝ) + 1 / 2) * Real.sqrt ((4 : ℕ) : ℝ) * (1 / 1 + 1 / 2) +
        (1 / (1 / 2 : ℝ) + 1 / 2) * (1 / 1 + 1 / 2) * (1 / 1 + 1 / 2) = 81 / 8 := by norm_num
    have hst : swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 12) (gqaLift grp (V_kv_step 12)) (WO_step 12) (mlp_step 12) h₀ 4 =
        swaMHACatBlockStack 1 (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 12) (gqaLift grp (V_kv_step 12))
          (WO_step 12) (mlp_step 12) h₀ 4 :=
      congrArg (fun α => swaMHACatBlockStack 1 (1 / 4) α α (z 12) (gqaLift grp (V_kv_step 12))
        (WO_step 12) (mlp_step 12) h₀ 4) h14.symm
    refine ⟨by norm_num, fun i => ?_⟩
    rw [hst]
    exact le_of_eq_of_le (by congr 1) ((hm.2.2.2 12 hmax i).trans_eq (by rw [add_assoc, hcalc]))

end Witnesses

end TheoryLab.NNSubRiemannian
