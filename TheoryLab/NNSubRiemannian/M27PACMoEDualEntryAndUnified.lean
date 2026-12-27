import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A26LogSmaxFullBlockAndMoE
import TheoryLab.NNSubRiemannian.D26MoEConcFullStackAndCERate
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE
import TheoryLab.NNSubRiemannian.O27MoEKLProxMuonFullStackAndCE

/-!
# M27 (`M24 × M25 × M26 × A26 × O27 × D26` | Deepens `M-1`, `M-4`, `M-5` — closes Round 18, 139th Lean file):
# `PAC` `MoE` Router Sample Complexity, Dual-Logarithmic `Muon` Full `Attn + MLP` Stack Entry-Time Scaling & Unified Round-18 Full-LLM Stability Certificate

Closes Round 18 (`A26 → O27 → D26 → M27`) by uniting all 4 Round-18 modules:

1. **`PAC` `MoE` Router Noise Sample Complexity (`pac_moe_router_noise_sample_complexity`)**:
   - Composes `D26.moe_iid_router_noise_concentration` with `2 * δ² * log (2 / γ) / ε² ≤ n`
     (`γ ∈ (0, 1)`) to guarantee bad-event probability `≤ γ`, good-event probability `≥ 1 - γ`,
     and **`‖Δ moeOut‖ ≤ 2 * B_e * √(η * (|μ| + ε))`**!

2. **Dual-Logarithmic `Muon` Full `Attn + MLP` Stack Entry-Time Scaling (`muon_full_stack_dual_log_entry_scaling`)**:
   - Composes `D26.muon_full_stack_dual_entry_bound`: when `1 / λ_a < R_a` and `1 / λ_m < R_m`,
     for ANY `ε_a, ε_m > 0`, depth `L ≥ 1` (`α = β = 1 / L`), and step count
     **`max (log ((R_a - 1 / λ_a) / ε_a) / (η_a * λ_a)) (log ((R_m - 1 / λ_m) / ε_m) / (η_m * λ_m)) ≤ t`**,
     proves **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + (1 / λ_a + ε_a) + (1 / λ_m + ε_m)`**!

3. **Unified Round-18 Full-LLM Stability Certificate (`unified_round18_full_llm_certificate`)**:
   - Simultaneously unites:
     - `A26.log_softmax_shift_and_lipschitz` (vocab-independent `2`-Lipschitz `CE` & `-log V` floor);
     - `O27.muon_full_transformer_stack_bound` (dual-ball `Attn + MLP` cap + future isolation);
     - `O27.ce_loss_muon_logit_stability` (vocab-independent `Muon` LM-head `CE` stability);
     - `D26.moe_iid_router_noise_concentration` (high-prob `MoE` router stability);
     - `M24.pac_finite_class_sample_complexity` (finite-class `PAC` generalization guarantee)!

4. **Concrete Quantitative Witnesses (`pac_moe_muon_unified_m27_witness`)**:
   - `δ = 1, ε = 1/2, γ = 1/10 → n = 24` (`20 ≤ exp 3`);
   - 4-layer dual `Muon` full `Attn + MLP` stack (`λ_a = 1/2, R_a = 4, ε_a = 1/2, λ_m = 1/4, R_m = 6, ε_m = 1/2, η_a = η_m = 1/2 → t = 12`):
     directly instantiates `muon_full_stack_dual_log_entry_scaling` to prove **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 7`**!
   - `V = 4` `CE` perturbation `δ = 1/4 → |Δ ceLoss| ≤ 1/2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `PAC` `MoE` Router Noise Sample Complexity (`D26 × M24`) -/

section PACMoE

/-- **M27 Theorem 1 (`PAC` `MoE` Router Noise Sample Complexity)**:
Composes `D26.moe_iid_router_noise_concentration` to yield explicit `O(δ² log(2 / γ) / ε²)`
sample complexity guaranteeing `‖Δ moeOut‖ ≤ 2 B_e √(η (|μ| + ε))` with probability `≥ 1 - γ`. -/
theorem pac_moe_router_noise_sample_complexity {E d n K : ℕ}
    (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (p ξ : Fin K → ℝ) (η δ ε γ B_e : ℝ)
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin E → ℝ, (∀ e, |g e - g' e| ≤ |ξbar x|) →
        ‖(∑ e : Fin E, klProxDist q g η e • f e) -
          (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤
          2 * B_e * Real.sqrt (η * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hd26 := moe_iid_router_noise_concentration hE hn hK q g f p ξ η δ ε B_e
    hq hη hF hp hsp hδ hξ hε
  have hmul : 2 * δ ^ 2 * Real.log (2 / γ) ≤ (n : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hsamp; linarith
  have hexp_arg : -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) ≤ Real.log (γ / 2) := by
    have hlog_eq : Real.log (γ / 2) = -Real.log (2 / γ) := by
      rw [Real.log_div hγ0.ne' (by norm_num), Real.log_div (by norm_num) hγ0.ne']; ring
    rw [hlog_eq]
    have hden : 0 < 2 * δ ^ 2 := by positivity
    have hdiv : Real.log (2 / γ) ≤ (n : ℝ) * ε ^ 2 / (2 * δ ^ 2) :=
      (le_div_iff₀ hden).mpr (by linarith)
    have hrhs : -((n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) = -(n : ℝ) * ε ^ 2 / (2 * δ ^ 2) := by ring
    linarith
  have h2exp : 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2)) ≤ γ := by
    calc 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (2 * δ ^ 2))
        ≤ 2 * Real.exp (Real.log (γ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
      _ = 2 * (γ / 2) := by rw [Real.exp_log (by linarith)]
      _ = γ := by ring
  exact ⟨hd26.1, le_trans hd26.2.1 h2exp, by linarith [hd26.2.2]⟩

end PACMoE

/-! ### 2. Dual-Logarithmic `Muon` Full `Attn + MLP` Stack Entry-Time Scaling (`D26 × M26`) -/

section MuonDualLogEntry

/-- **M27 Theorem 2 (Dual-Logarithmic `Muon` Full `Attn + MLP` Stack Entry-Time Scaling)**:
Composes `D26.muon_full_stack_dual_entry_bound` for arbitrary `R_a > 1 / λ_a`, `R_m > 1 / λ_m`,
and `ε_a, ε_m > 0`, uniformly across all depths `L ≥ 1` (`α = β = 1 / L`). -/
theorem muon_full_stack_dual_log_entry_scaling {T d L : ℕ}
    {ε η_a lam_a R_a ε_a η_m lam_m R_m ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : 1 / lam_a < R_a) (hε_a : 0 < ε_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m < R_m) (hε_m : 0 < ε_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    ∀ t : ℕ,
      max (Real.log ((R_a - 1 / lam_a) / ε_a) / (η_a * lam_a))
        (Real.log ((R_m - 1 / lam_m) / ε_m) / (η_m * lam_m)) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam_a + ε_a) + (1 / lam_m + ε_m) := by
  intro V_step mlp_step t ht i
  have hentry := (muon_full_stack_dual_entry_bound hε hL hη_a hlam_a hηlam_a hη_m hlam_m hηlam_m
    W_V U_V W_M U_M hWV0 hRa.le hUV hstepV hWM0 hRm.le hUM hstepM z hz_causal h₀ h₀).2.1
  have hlog_cond : ∀ (R lam η ε₀ : ℝ), 1 / lam < R → 0 < η → 0 < lam → 0 < ε₀ →
      Real.log ((R - 1 / lam) / ε₀) / (η * lam) ≤ (t : ℝ) →
      R - 1 / lam ≤ ε₀ * Real.exp ((t : ℝ) * (η * lam)) := by
    intro R lam η ε₀ hR hl_η hl_l hε₀ hle
    have h1 : Real.log ((R - 1 / lam) / ε₀) ≤ (t : ℝ) * (η * lam) :=
      (div_le_iff₀ (mul_pos hl_η hl_l)).mp hle
    have h2 : (R - 1 / lam) / ε₀ ≤ Real.exp ((t : ℝ) * (η * lam)) := by
      calc (R - 1 / lam) / ε₀
          = Real.exp (Real.log ((R - 1 / lam) / ε₀)) :=
            (Real.exp_log (div_pos (by linarith) hε₀)).symm
        _ ≤ Real.exp ((t : ℝ) * (η * lam)) := Real.exp_le_exp.mpr h1
    have := (div_le_iff₀ hε₀).mp h2; linarith
  have hca := hlog_cond R_a lam_a η_a ε_a hRa hη_a hlam_a hε_a (le_trans (le_max_left _ _) ht)
  have hcm := hlog_cond R_m lam_m η_m ε_m hRm hη_m hlam_m hε_m (le_trans (le_max_right _ _) ht)
  exact hentry t ε_a ε_m hε_a hε_m hca hcm i

end MuonDualLogEntry

/-! ### 3. Unified Round-18 Full-LLM Stability Certificate (`A26 × O27 × D26 × M24`) -/

section UnifiedRound18

/-- **M27 Theorem 3 (Unified Round-18 Full-LLM Stability Certificate)**:
Unites `A26.log_softmax_shift_and_lipschitz`, `O27.muon_full_transformer_stack_bound`,
`O27.ce_loss_muon_logit_stability`, `D26.moe_iid_router_noise_concentration`, and
`M24.pac_finite_class_sample_complexity` into one end-to-end LLM certificate. -/
theorem unified_round18_full_llm_certificate
    {V T d L E n K H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hE : 1 ≤ E) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_ce w_ce p_ce : Fin V → ℝ) {δ_ce : ℝ}
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε_s : 0 < ε_s)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : R_a ≤ 1 / lam_a) (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m) (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z_s t ℓ u' i j = z_s t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ) {η_lm lam_lm R_lm ε_h : ℝ}
    (hη_lm : 0 < η_lm) (hlam_lm : 0 < lam_lm) (hηlam_lm : η_lm * lam_lm ≤ 1)
    (hWlm0 : SpecLe (W_lm 0) R_lm) (hRlm : R_lm ≤ 1 / lam_lm) (hUlm : ∀ t, SpecLe (U_lm t) 1)
    (hstep_lm : ∀ t, W_lm (t + 1) = (1 - η_lm * lam_lm) • W_lm t + η_lm • U_lm t)
    (h_lm h'_lm : EuclideanSpace ℝ (Fin d)) (hdiff_lm : ‖h_lm - h'_lm‖ ≤ ε_h)
    (q_e g_e : Fin E → ℝ) (f_e : Fin E → EuclideanSpace ℝ (Fin d))
    (p_e ξ_e : Fin K → ℝ) (η_e δ_e ε_e B_e : ℝ)
    (hq_e : ∀ e, 0 < q_e e) (hη_e : 0 < η_e) (hF_e : ∀ e, ‖f_e e‖ ≤ B_e)
    (hp_e : ∀ i, 0 < p_e i) (hsp_e : ∑ i : Fin K, p_e i = 1)
    (hδ_e : 0 < δ_e) (hξ_e : ∀ i : Fin K, -δ_e ≤ ξ_e i ∧ ξ_e i ≤ δ_e) (hε_e : 0 < ε_e)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let μ_e := ∑ i : Fin K, p_e i * ξ_e i
    let ξbar_e : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ_e (x m)) / (n : ℝ)
    |ceLoss p_ce z_ce - ceLoss p_ce w_ce| ≤ 2 * δ_ce ∧
    ((∀ t i, ‖fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + 1 / lam_a + 1 / lam_m) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀' L j =
         fullBlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ, |ceLoss p_ce ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm)) -
        ceLoss p_ce ((W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm))| ≤ 2 * ε_h / lam_lm) ∧
    (∀ x : Fin n → Fin K, |ξbar_e x - μ_e| ≤ ε_e →
      ∀ g' : Fin E → ℝ, (∀ e, |g_e e - g' e| ≤ |ξbar_e x|) →
        ‖(∑ e : Fin E, klProxDist q_e g_e η_e e • f_e e) -
          (∑ e : Fin E, klProxDist q_e g' η_e e • f_e e)‖ ≤
          2 * B_e * Real.sqrt (η_e * (|μ_e| + ε_e))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac) := by
  intro V_step mlp_step μ_e ξbar_e
  have hce := (log_softmax_shift_and_lipschitz hV z_ce w_ce p_ce hdiff_ce hp_ce_nn hp_ce_sum).2.2.2.2.2.2
  have hst := muon_full_transformer_stack_bound hε_s hL hη_a hlam_a hηlam_a hη_m hlam_m hηlam_m
    W_V U_V W_M U_M hWV0 hRa hUV hstepV hWM0 hRm hUM hstepM z_s hz_causal h₀ h₀'
  have hlm := (ce_loss_muon_logit_stability hV W_lm U_lm hη_lm hlam_lm hηlam_lm
    hWlm0 hRlm hUlm hstep_lm p_ce hp_ce_nn hp_ce_sum h_lm h'_lm hdiff_lm).2.2
  have hmoe := (moe_iid_router_noise_concentration hE hn hK q_e g_e f_e p_e ξ_e
    η_e δ_e ε_e B_e hq_e hη_e hF_e hp_e hsp_e hδ_e hξ_e hε_e).1
  have hpac := (pac_finite_class_sample_complexity hH_pac hK_pac hn_pac
    p_pac ℓ_pac a b ε_pac δ_pac hp_pac hsp_pac hab hℓ_pac hε_pac hδ0 hδ1 hsamp).2
  exact ⟨hce, ⟨hst.2.1, hst.2.2⟩, hlm, hmoe, hpac⟩

end UnifiedRound18

/-! ### 4. Concrete Quantitative Witnesses (`pac_moe_muon_unified_m27_witness`) -/

section Witnesses

/-- **M27 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 18, 139th Lean File)**:
1. `δ = 1, ε = 1/2, γ = 1/10 → n = 24` satisfies `PAC` `MoE` sample complexity (`20 ≤ exp 3`);
2. 4-layer dual `Muon` full `Attn + MLP` stack (`λ_a = 1/2, R_a = 4, ε_a = 1/2, λ_m = 1/4, R_m = 6, ε_m = 1/2, η_a = η_m = 1/2 → t = 12`):
   directly instantiates `muon_full_stack_dual_log_entry_scaling` to prove **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 7`**!
3. `V = 4` `CE` perturbation `δ = 1/4 → |Δ ceLoss| ≤ 1/2`! -/
theorem pac_moe_muon_unified_m27_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 7) ∧
    (let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let z : Fin 4 → ℝ := ![0, 1, 2, 3]
     let w : Fin 4 → ℝ := ![1 / 4, 3 / 4, 9 / 4, 11 / 4]
     |ceLoss p z - ceLoss p w| ≤ 1 / 2) := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
  have h4 : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
    calc Real.log (4 : ℝ) ≤ Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_le_log (by norm_num) h4
      _ = 3 / 2 := Real.log_exp _
  refine ⟨?_, ?_, ?_⟩
  · have hlog : Real.log (20 : ℝ) ≤ 3 := by
      calc Real.log (20 : ℝ) ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h20
        _ = 3 := Real.log_exp 3
    have heq : 2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 8 * Real.log 20 := by
      norm_num; ring
    rw [heq]; linarith
  · intro e cA cM W_V W_M V_step mlp_step z h₀ i
    let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hWV0 : SpecLe (W_V 0 0) 4 := by
      have hc0 : cA 0 = 4 := by norm_num [cA]
      dsimp only [W_V]; rw [hc0]; have h := specLe_smul (4 : ℝ) hSpecI; norm_num at h; exact h
    have hWM0 : SpecLe (W_M 0 0) 6 := by
      have hc0 : cM 0 = 6 := by norm_num [cM]
      dsimp only [W_M]; rw [hc0]; have h := specLe_smul (6 : ℝ) hSpecI; norm_num at h; exact h
    have hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_V, U]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cA]; ring
    have hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 4)) • W_M ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_M, U]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cM]; ring
    have hz_causal : ∀ t ℓ u u' j₀, (∀ j : Fin 3, j ≤ j₀ → u' j = u j) →
        ∀ j : Fin 3, j ≤ j₀ → z t ℓ u' j₀ j = z t ℓ u j₀ j := by
      intro _ _ u u' j₀ hu j hj; dsimp only [z]; rw [hu j₀ le_rfl, hu j hj]
    have ht12 : max (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)))
        (Real.log ((6 - 1 / (1 / 4 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 4))) ≤ ((12 : ℕ) : ℝ) := by
      have h1 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) = 4 * Real.log 4 := by
        norm_num; ring
      have h2 : Real.log ((6 - 1 / (1 / 4 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 4)) = 8 * Real.log 4 := by
        norm_num; ring
      rw [h1, h2, show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num]
      exact max_le (by linarith) (by linarith)
    have hm := muon_full_stack_dual_log_entry_scaling (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 4) (ε_a := 1 / 2)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 6) (ε_m := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_V U W_M U (fun _ => hWV0) (by norm_num) (by norm_num) (fun _ _ => hSpecI) hstepV
      (fun _ => hWM0) (by norm_num) (by norm_num) (fun _ _ => hSpecI) hstepM z hz_causal h₀ 12 ht12 i
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hα : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) (mlp_step 12) h₀ 4 i =
        fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 12) (V_step 12) (mlp_step 12) h₀ 4 i :=
      congrArg (fun α => fullBlockStack (1 / 4) α α (z 12) (V_step 12) (mlp_step 12) h₀ 4 i) h14.symm
    rw [hα]
    exact le_of_eq_of_le (by congr 1) (hm.trans_eq (by ring))
  · intro p z w
    have hce := (log_softmax_shift_and_lipschitz (V := 4) (by norm_num) z w p (δ := 1 / 4)
      (fun j => by fin_cases j <;> norm_num [z, w])
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p])).2.2.2.2.2.2
    linarith

end Witnesses

end TheoryLab.NNSubRiemannian
