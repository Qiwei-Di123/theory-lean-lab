import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.D27MuonSoftcapKLExpAndMHARate
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE
import TheoryLab.NNSubRiemannian.O28MuonSoftcapTempKLAndMHAStack

/-!
# M28 (`M24 × M26 × M27 × A27 × O28 × D27` | Deepens `M-1`, `M-4`, `M-5` — closes Round 19, 143rd Lean file):
# Dual-Logarithmic `Muon` Full `MHA + MLP` Entry-Time Scaling, `KL` LM-Head Log Entry Scaling & Unified Round-19 Full-MHA-Gemma2 Certificate

Closes Round 19 (`A27 → O28 → D27 → M28`) by uniting all 4 Round-19 modules:

1. **Dual-Logarithmic `Muon` Full `MHA + MLP` Entry-Time Scaling (`muon_full_mha_mlp_dual_log_entry_scaling`)**:
   - Composes `D27.muon_full_mha_mlp_dual_entry_bound` when `1 / λ_a < R_a`, `1 / λ_m < R_m`, `ε_a, ε_m > 0`,
     depth `L ≥ 1` (`α = β = 1 / L`), `L_tot = ∑ hd, L_head hd`, and
     `max (log((R_a - 1/λ_a)/ε_a)/(η_a λ_a)) (log((R_m - 1/λ_m)/ε_m)/(η_m λ_m)) ≤ t`:
     proves **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + L_tot * (1 / λ_a + ε_a) + (1 / λ_m + ε_m)`**!

2. **Logarithmic `Muon` LM-Head `Soft-Cap CE` & `KL` Entry-Time Scaling (`muon_lm_head_softcap_kl_log_entry_scaling`)**:
   - Composes `D27.muon_softcap_kl_exp_stability` for rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`),
     `1 / λ_lm < R₀`, `ε_lm > 0`, `c > 0`, `β > 0`, and `log((R₀ - 1/λ_lm)/ε_lm)/(η λ_lm) ≤ t`:
     proves vocab-independent **`ceLoss_sc(t) ≤ log V + 2 * c`**,
     **`|Δ ceLoss_sc(t)| ≤ 2 * ε_h * (1 / λ_lm + ε_lm)`**, and
     **`|Δ klDiv_β(t)| ≤ 2 * β * ε_h * (1 / λ_lm + ε_lm)`**!

3. **Unified Round-19 Full-MHA-Gemma2 Certificate (`unified_round19_full_mha_gemma2_certificate`)**:
   - Simultaneously unites:
     - `A27.softcap_ce_bounds_and_lipschitz` (Gemma-2 cap `log V + 2 c` + `2`-Lipschitz);
     - `A27.temp_ce_and_entropy_kl_decomp` (`CE = H + KL` + Gibbs inequality);
     - `O28.muon_full_mha_mlp_stack_bound` (multi-head dual-ball cap + causal isolation);
     - `O28.muon_kl_div_stability` (vocab-independent `KL` bound);
     - `M24.pac_finite_class_sample_complexity` (finite-class `PAC` generalization guarantee)!

4. **Concrete Quantitative Witnesses (`mha_gemma2_unified_m28_witness`)**:
   - `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, R_a = 4, ε_a = 1/2, λ_m = 1/4, R_m = 6, ε_m = 1/2, η = 1/2 → t = 12`:
     directly instantiates `muon_full_mha_mlp_dual_log_entry_scaling` to prove **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 7`**!
   - `V = 4, d = 2, λ_lm = 1/2, R₀ = 4, ε_lm = 1/2, η = 1/2, β = 3, ε_h = 1/4 → t = 6`:
     directly instantiates `muon_lm_head_softcap_kl_log_entry_scaling` to prove **`|Δ klDiv_β(6)| ≤ 15/4`** (`4 ≤ exp (3/2)`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma log_entry_aux {R lam η ε₀ : ℝ} {t : ℕ}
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

/-! ### 1. Dual-Logarithmic `Muon` Full `MHA + MLP` Entry-Time Scaling (`D27 × M27`) -/

section MuonMHALogEntry

/-- **M28 Theorem 1 (Dual-Logarithmic `Muon` Full `MHA + MLP` Entry-Time Scaling)**:
Composes `D27.muon_full_mha_mlp_dual_entry_bound` uniformly across all depths `L ≥ 1` (`α = β = 1 / L`).
*(Note: uses square `d × d` `W_V, W_M` matching `fullMHABlockStack`, identical to `O27`/`O28`/`D27`.)* -/
theorem muon_full_mha_mlp_dual_log_entry_scaling {H T d L : ℕ}
    {ε η_a lam_a R_a ε_a η_m lam_m R_m ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : 1 / lam_a < R_a) (hε_a : 0 < ε_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m < R_m) (hε_m : 0 < ε_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    ∀ t : ℕ,
      max (Real.log ((R_a - 1 / lam_a) / ε_a) / (η_a * lam_a))
        (Real.log ((R_m - 1 / lam_m) / ε_m) / (η_m * lam_m)) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + L_tot * (1 / lam_a + ε_a) + (1 / lam_m + ε_m) := by
  intro L_tot V_step mlp_step t ht i
  have hd27 := (muon_full_mha_mlp_dual_entry_bound hε hL hη_a hlam_a hηlam_a hη_m hlam_m hηlam_m
    W_V U_V hWV0 hRa.le hUV hstepV W_M U_M hWM0 hRm.le hUM hstepM
    W_O L_head hLh_nn hWO z hz_causal h₀ h₀).2.1
  have hca := log_entry_aux hRa hη_a hlam_a hε_a (le_trans (le_max_left _ _) ht)
  have hcm := log_entry_aux hRm hη_m hlam_m hε_m (le_trans (le_max_right _ _) ht)
  exact hd27 t ε_a ε_m hε_a hε_m hca hcm i

end MuonMHALogEntry

/-! ### 2. Logarithmic `Muon` LM-Head `Soft-Cap CE` & `KL` Entry-Time Scaling (`D27 × M26`) -/

section MuonLMHeadLogEntry

/-- **M28 Theorem 2 (Logarithmic `Muon` LM-Head `Soft-Cap CE` & `KL` Entry-Time Scaling)**:
For any rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`) starting outside `1 / λ_lm`, proves
vocab-independent soft-capped `CE` and temperature-scaled `KL` stability after `O(log(1/ε_lm)/(η λ_lm))` steps. -/
theorem muon_lm_head_softcap_kl_log_entry_scaling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_lm ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam < R₀) (hε_lm : 0 < ε_lm)
    (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_lm) / (η * lam) ≤ (t : ℝ) →
      ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c ∧
      |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
        ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * (1 / lam + ε_lm) ∧
      |klDiv p (smaxVec (fun j => β * z t j)) -
        klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h * (1 / lam + ε_lm) := by
  intro z z' t ht
  have hd27 := muon_softcap_kl_exp_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀.le hU hstep
    hc hβ p hp_nn hp_sum h h' hdiff
  have hcond := log_entry_aux hR₀ hη hlam hε_lm ht
  have hBt : 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam) ≤ 1 / lam + ε_lm := by
    have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (η * lam)))).le
    have hc_eq : Real.exp (-((t : ℝ) * (η * lam))) * (ε_lm * Real.exp ((t : ℝ) * (η * lam))) = ε_lm := by
      calc Real.exp (-((t : ℝ) * (η * lam))) * (ε_lm * Real.exp ((t : ℝ) * (η * lam)))
          = ε_lm * (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = ε_lm * Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
        _ = ε_lm := by simp
    linarith
  have hεh_nn : 0 ≤ ε_h := le_trans (norm_nonneg _) hdiff
  refine ⟨hd27.2.1 t, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hBt (show 0 ≤ 2 * ε_h by linarith)
    exact le_trans (hd27.2.2.1 t) hm
  · have hm := mul_le_mul_of_nonneg_left hBt (show 0 ≤ 2 * β * ε_h by positivity)
    exact le_trans (hd27.2.2.2.2 t) hm

end MuonLMHeadLogEntry

/-! ### 3. Unified Round-19 Full-MHA-Gemma2 Certificate (`A27 × O28 × D27 × M24`) -/

section UnifiedRound19

/-- **M28 Theorem 3 (Unified Round-19 Full-MHA-Gemma2 Stability Certificate)**:
Unites `A27.softcap_ce_bounds_and_lipschitz`, `A27.temp_ce_and_entropy_kl_decomp`,
`O28.muon_full_mha_mlp_stack_bound`, `O28.muon_kl_div_stability`, and
`M24.pac_finite_class_sample_complexity` into one end-to-end certificate. -/
theorem unified_round19_full_mha_gemma2_certificate
    {V H T d L H_pac n_pac K_pac : ℕ}
    (hV : 1 ≤ V) (hL : 1 ≤ L) (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_ce w_ce p_ce : Fin V → ℝ) {c_sc δ_ce β_t : ℝ} (hc_sc : 0 < c_sc) (hβ_t : 0 < β_t)
    (hdiff_ce : ∀ j, |z_ce j - w_ce j| ≤ δ_ce)
    (hp_ce_nn : ∀ i, 0 ≤ p_ce i) (hp_ce_sum : ∑ i, p_ce i = 1)
    {ε_s η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε_s : 0 < ε_s)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (W_O : ℕ → Fin H → (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)))
    (L_head : Fin H → ℝ) (hLh_nn : ∀ hd, 0 ≤ L_head hd)
    (hWO : ∀ ℓ hd u, ‖W_O ℓ hd u‖ ≤ L_head hd * ‖u‖)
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
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    (ceLoss p_ce (fun j => logitSoftcap27 c_sc (z_ce j)) ≤ Real.log (V : ℝ) + 2 * c_sc ∧
     |ceLoss p_ce (fun j => logitSoftcap27 c_sc (z_ce j)) -
       ceLoss p_ce (fun j => logitSoftcap27 c_sc (w_ce j))| ≤ 2 * δ_ce) ∧
    (ceLoss p_ce z_ce = finEnt p_ce + klDiv p_ce (smaxVec z_ce) ∧
     0 ≤ klDiv p_ce (smaxVec z_ce)) ∧
    ((∀ t i, ‖fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀ L i‖ ≤
        ‖h₀ i‖ + L_tot / lam_a + 1 / lam_m) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀' L j =
         fullMHABlockStack ε_s (1 / (L : ℝ)) (1 / (L : ℝ)) (z_s t) (V_step t) W_O (mlp_step t) h₀ L j)) ∧
    (∀ t : ℕ, |klDiv p_ce (smaxVec (fun j => β_t * (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h_lm) j)) -
        klDiv p_ce (smaxVec (fun j => β_t * (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h'_lm) j))| ≤
          2 * β_t * ε_h / lam_lm) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac) := by
  intro L_tot V_step mlp_step
  have hsc := softcap_ce_bounds_and_lipschitz hV hc_sc z_ce w_ce p_ce hdiff_ce hp_ce_nn hp_ce_sum
  have hkl_d := temp_ce_and_entropy_kl_decomp hV hβ_t p_ce z_ce w_ce hp_ce_nn hp_ce_sum hdiff_ce
  have hst := muon_full_mha_mlp_stack_bound hε_s hL hη_a hlam_a hηlam_a hη_m hlam_m hηlam_m
    W_V U_V hWV0 hRa hUV hstepV W_M U_M hWM0 hRm hUM hstepM W_O L_head hLh_nn hWO z_s hz_causal h₀ h₀'
  have hkl_m := (muon_kl_div_stability hV W_lm U_lm hη_lm hlam_lm hηlam_lm
    hWlm0 hRlm hUlm hstep_lm hβ_t p_ce hp_ce_nn hp_ce_sum h_lm h'_lm hdiff_lm).2
  have hpac := (pac_finite_class_sample_complexity hH_pac hK_pac hn_pac
    p_pac ℓ_pac a b ε_pac δ_pac hp_pac hsp_pac hab hℓ_pac hε_pac hδ0 hδ1 hsamp).2
  exact ⟨⟨hsc.2.2.2.1, hsc.2.2.2.2.2⟩, ⟨hkl_d.1, hkl_d.2.1⟩, ⟨hst.2.2.1, hst.2.2.2⟩, hkl_m, hpac⟩

end UnifiedRound19

/-! ### 4. Concrete Quantitative Witnesses (`mha_gemma2_unified_m28_witness`) -/

section Witnesses

/-- **M28 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 19, 143rd Lean File!)**:
1. `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, R_a = 4, ε_a = 1/2, λ_m = 1/4, R_m = 6, ε_m = 1/2, η = 1/2 → t = 12`:
   directly instantiates `muon_full_mha_mlp_dual_log_entry_scaling` to prove **`‖h_4(12, i)‖ ≤ ‖h₀ i‖ + 7`**!
2. `V = 4, d = 2, λ_lm = 1/2, R₀ = 4, ε_lm = 1/2, η = 1/2, β = 3, ε_h = 1/4 → t = 6`:
   directly instantiates `muon_lm_head_softcap_kl_log_entry_scaling` to prove **`|Δ klDiv_β(6)| ≤ 15/4`** (`4 ≤ exp (3/2)`)! -/
theorem mha_gemma2_unified_m28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let cA : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let cM : ℕ → ℝ := fun t => (7 / 8 : ℝ) ^ t * 6 + (1 - (7 / 8 : ℝ) ^ t) * 4
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => cA t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ t => cM t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) W_O (mlp_step 12) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 7) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     |klDiv p (smaxVec (fun j => 3 * z 6 j)) -
       klDiv p (smaxVec (fun j => 3 * z' 6 j))| ≤ 15 / 4) := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h4 : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have h3 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h3; norm_num at h3
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
    calc Real.log (4 : ℝ) ≤ Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_le_log (by norm_num) h4
      _ = 3 / 2 := Real.log_exp _
  refine ⟨?_, ?_⟩
  · intro e cA cM W_V W_M W_O V_step mlp_step z h₀ i
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hWV0 : SpecLe (W_V 0 0 0) 4 := by
      have hc0 : cA 0 = 4 := by norm_num [cA]
      dsimp only [W_V]; rw [hc0]; have hs := specLe_smul (4 : ℝ) hSpecI; norm_num at hs; exact hs
    have hWM0 : SpecLe (W_M 0 0) 6 := by
      have hc0 : cM 0 = 6 := by norm_num [cM]
      dsimp only [W_M]; rw [hc0]; have hs := specLe_smul (6 : ℝ) hSpecI; norm_num at hs; exact hs
    have hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ hd t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ t; dsimp only [W_V]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cA]; ring
    have hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 4)) • W_M ℓ t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ t; dsimp only [W_M]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cM]; ring
    have ht12 : max (Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)))
        (Real.log ((6 - 1 / (1 / 4 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 4))) ≤ ((12 : ℕ) : ℝ) := by
      have h1 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) = 4 * Real.log 4 := by
        norm_num; ring
      have h2 : Real.log ((6 - 1 / (1 / 4 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 4)) = 8 * Real.log 4 := by
        norm_num; ring
      rw [h1, h2, show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num]
      exact max_le (by linarith) (by linarith)
    have hm := muon_full_mha_mlp_dual_log_entry_scaling (H := 2) (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 4) (ε_a := 1 / 2)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 6) (ε_m := 1 / 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_V (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ => hWV0) (by norm_num) (by norm_num) (fun _ _ _ => hSpecI) hstepV
      W_M (fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => hWM0) (by norm_num) (by norm_num) (fun _ _ => hSpecI) hstepM
      W_O (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ _ u => by simp [W_O, norm_smul])
      z (fun _ _ u u' j₀ hu _ j hj => by dsimp only [z]; rw [hu j₀ le_rfl, hu j hj])
      h₀ 12 ht12 i
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hα : fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 12) (V_step 12) W_O (mlp_step 12) h₀ 4 i =
        fullMHABlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 12) (V_step 12) W_O (mlp_step 12) h₀ 4 i :=
      congrArg (fun α => fullMHABlockStack (1 / 4) α α (z 12) (V_step 12) W_O (mlp_step 12) h₀ 4 i) h14.symm
    rw [hα]
    have htot : (∑ _hd : Fin 2, (1 / 2 : ℝ)) = 1 := by rw [Fin.sum_univ_two]; norm_num
    exact le_of_eq_of_le (by congr 1) (hm.trans_eq (by rw [htot]; norm_num; ring))
  · intro e W₀ cT W_lm p h h' z z'
    have hSpecW0 : SpecLe W₀ 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, W₀]
      norm_num
    have hW0 : SpecLe (W_lm 0) 4 := by
      have hc0 : cT 0 = 4 := by norm_num [cT]
      dsimp only [W_lm]; rw [hc0]; have hs := specLe_smul (4 : ℝ) hSpecW0; norm_num at hs; exact hs
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm t + (1 / 2 : ℝ) • W₀ := by
      intro t; dsimp only [W_lm]; rw [smul_smul, ← add_smul]; congr 1; dsimp only [cT]; ring
    have hdiff : ‖h - h'‖ ≤ 1 / 4 := by
      have hsq : ‖h - h'‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [h, h', e]
      nlinarith [norm_nonneg (h - h')]
    have ht6 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) ≤ ((6 : ℕ) : ℝ) := by
      have h1 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) = 4 * Real.log 4 := by
        norm_num; ring
      rw [h1, show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num]; linarith
    have hm := (muon_lm_head_softcap_kl_log_entry_scaling (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_lm := 1 / 2)
      (ε_h := 1 / 4) (c := 2) (β := 3)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (by norm_num) (fun _ => hSpecW0) hstep
      (by norm_num) (by norm_num) p
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h h' hdiff 6 ht6).2.2
    exact hm.trans_eq (by norm_num)

end Witnesses

end TheoryLab.NNSubRiemannian
