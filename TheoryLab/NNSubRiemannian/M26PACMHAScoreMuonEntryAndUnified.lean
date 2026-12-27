import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A25MultiHeadPreNormAndRoPECausal
import TheoryLab.NNSubRiemannian.D25MHAConcMuonStackRateAndRoPE
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M24PACSubGaussianBoNAndUnified
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE

/-!
# M26 (`M24 × M25 × A25 × O26 × D25` | Deepens `M-1`, `M-4`, `M-5` — closes Round 17, 135th Lean file):
# `PAC` `Multi-Head` Attention Sample Complexity, Logarithmic `Muon` `Pre-Norm` Stack Entry-Time Scaling & Unified Round-17 Transformer Stability Certificate

Closes Round 17 (`A25 → O26 → D25 → M26`) by coupling all 4 Round-17 modules:

1. **`PAC` `Multi-Head` Attention Score-Noise Sample Complexity (`pac_mha_score_noise_sample_complexity`)**:
   - Composes `D25.mha_iid_score_noise_concentration`: for ANY `H ≥ 1, T ≥ 1, n ≥ 1, K ≥ 1, d_v, d_o : ℕ`,
     positive priors `q h`, `η₀ > 0`, `0 ≤ L h`, `‖W_O h u‖ ≤ L h * ‖u‖`, `‖V h j‖ ≤ B`,
     bounded noise `ξ ∈ [-δ, δ]` (`δ > 0`) with mean `μ`, tolerance `ε > 0`, failure budget `γ ∈ (0, 1)`,
     and **`2 * δ² * log (2 / γ) / ε² ≤ n`**:
     - Good event `|ξ̄(x) - μ| ≤ ε` implies **`‖Δ mhaOut‖ ≤ 2 * B * (∑ h, L h) * √(η₀ * (|μ| + ε))`**;
     - Bad-event probability **`≤ γ`**, good-event probability **`≥ 1 - γ`**!

2. **Logarithmic `Muon` `Pre-Norm` Causal Stack Entry-Time Scaling (`muon_prenorm_stack_log_entry_scaling`)**:
   - Composes `D25.muon_prenorm_stack_entry_bound`: when `W_V ℓ 0` starts outside `1 / lam`
     (`1 / lam < R₀`), for ANY `ε_m > 0`, depth `L ≥ 1` (`α = 1 / L`), and step count `t : ℕ` with
     **`log ((R₀ - 1 / lam) / ε_m) / (η * lam) ≤ t`**, proves **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / lam + ε_m`**!

3. **Unified Round-17 Transformer Stability Certificate (`unified_round17_transformer_certificate`)**:
   - Simultaneously unites `A25.mha_concat_sqrt_hull` (`√H * L_tot * B`),
     `O26.muon_prenorm_causal_stack_bound` (step- & depth-uniform `‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / λ`
     + causal future isolation), `D25.rope_iid_qk_noise_concentration` (position-independent `RoPE`
     high-prob stability at arbitrary global shift `Δ`), and `M24.pac_finite_class_sample_complexity`!

4. **Concrete Quantitative Witnesses (`pac_mha_muon_unified_m26_witness`)**:
   - `δ = 1, ε = 1/2, γ = 1/10 → n = 24` satisfies `2 * δ² * log (2 / γ) / ε² ≤ 24` (`20 ≤ exp 3`);
   - Concrete 4-layer `Muon` `Pre-Norm` stack (`λ = 1/2, η = 1/2, R₀ = 4, ε_m = 1/2 → t = 6`):
     directly instantiates `muon_prenorm_stack_log_entry_scaling` to prove **`‖h_4(6, i)‖ ≤ ‖h₀ i‖ + 5/2`**!
   - Concrete `H = 2, T = 2, d_v = d_o = 2, B = 5, L_tot = 1` concatenated hull:
     **`‖W_O_cat (concatHeads z V)‖ ≤ √2 * 5`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `PAC` `Multi-Head` Attention Score-Noise Sample Complexity (`D25 × M24`) -/

section PACMHA

/-- **M26 Theorem 1 (`PAC` `Multi-Head` Attention Score-Noise Sample Complexity)**:
Composes `D25.mha_iid_score_noise_concentration` to yield explicit `O(δ² log(2 / γ) / ε²)`
sample complexity guaranteeing `‖Δ mhaOut‖ ≤ 2 B (∑ L_h) √(η₀ (|μ| + ε))` with probability `≥ 1 - γ`. -/
theorem pac_mha_score_noise_sample_complexity {H T d_v d_o n K : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K)
    (q g : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (p ξ : Fin K → ℝ) (η₀ δ ε γ B : ℝ)
    (hq : ∀ h j, 0 < q h j) (hη₀ : 0 < η₀) (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖) (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hp : ∀ i, 0 < p i) (hsp : ∑ i : Fin K, p i = 1)
    (hδ : 0 < δ) (hξ : ∀ i : Fin K, -δ ≤ ξ i ∧ ξ i ≤ δ)
    (hε : 0 < ε) (hγ0 : 0 < γ) (_hγ1 : γ < 1)
    (hsamp : 2 * δ ^ 2 * Real.log (2 / γ) / ε ^ 2 ≤ (n : ℝ)) :
    let μ := ∑ i : Fin K, p i * ξ i
    let ξbar : (Fin n → Fin K) → ℝ := fun x => (∑ k : Fin n, ξ (x k)) / (n : ℝ)
    (∀ x : Fin n → Fin K, |ξbar x - μ| ≤ ε →
      ∀ g' : Fin H → Fin T → ℝ, (∀ h j, |g h j - g' h j| ≤ |ξbar x|) →
        ‖(∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g h) η₀ j • V h j)) -
          (∑ h : Fin H, W_O h (∑ j : Fin T, klProxDist (q h) (g' h) η₀ j • V h j))‖ ≤
          2 * B * (∑ h : Fin H, L h) * Real.sqrt (η₀ * (|μ| + ε))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε ≤ |ξbar x - μ|),
        ∏ k : Fin n, p (x k) ≤ γ) ∧
    (1 - γ ≤
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => |ξbar x - μ| < ε),
        ∏ k : Fin n, p (x k)) := by
  intro μ ξbar
  have hd25 := mha_iid_score_noise_concentration hH hT hn hK q g V W_O L p ξ η₀ δ ε B
    hq hη₀ hL_nn hWO hV hp hsp hδ hξ hε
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
  exact ⟨hd25.1, le_trans hd25.2.1 h2exp, by linarith [hd25.2.2]⟩

end PACMHA

/-! ### 2. Logarithmic `Muon` `Pre-Norm` Causal Stack Entry-Time Scaling (`D25 × M25`) -/

section MuonStackLogEntry

/-- **M26 Theorem 2 (Logarithmic `Muon` `Pre-Norm` Causal Stack Entry-Time Scaling)**:
Composes `D25.muon_prenorm_stack_entry_bound`: for any initialization `R₀ > 1 / lam` outside the
absorbing ball and any `ε_m > 0`, `t ≥ log ((R₀ - 1 / lam) / ε_m) / (η * lam)` guarantees
`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / lam + ε_m` uniformly across all depths `L ≥ 1` (`α = 1 / L`). -/
theorem muon_prenorm_stack_log_entry_scaling {T d L : ℕ} {ε η lam R₀ ε_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L) (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : 1 / lam < R₀) (hε_m : 0 < ε_m)
    (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η * lam) • W_V ℓ t + η • U ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    ∀ t : ℕ, Real.log ((R₀ - 1 / lam) / ε_m) / (η * lam) ≤ (t : ℝ) →
      ∀ i : Fin T,
        ‖prenormCausalStack ε (1 / (L : ℝ)) (z t) (V_step t) h₀ L i‖ ≤
          ‖h₀ i‖ + (1 / lam + ε_m) := by
  intro V_step t ht i
  have hentry := (muon_prenorm_stack_entry_bound hε hL hη hlam hηlam W_V U hW0 hR₀.le hU hstep
    z hz_causal h₀ h₀).2.2.1
  have hlog_le : Real.log ((R₀ - 1 / lam) / ε_m) ≤ (t : ℝ) * (η * lam) :=
    (div_le_iff₀ (mul_pos hη hlam)).mp ht
  have hdiv_le : (R₀ - 1 / lam) / ε_m ≤ Real.exp ((t : ℝ) * (η * lam)) := by
    calc (R₀ - 1 / lam) / ε_m
        = Real.exp (Real.log ((R₀ - 1 / lam) / ε_m)) :=
          (Real.exp_log (div_pos (by linarith) hε_m)).symm
      _ ≤ Real.exp ((t : ℝ) * (η * lam)) := Real.exp_le_exp.mpr hlog_le
  have hcond : R₀ - 1 / lam ≤ ε_m * Real.exp ((t : ℝ) * (η * lam)) := by
    have := (div_le_iff₀ hε_m).mp hdiv_le; linarith
  exact hentry t ε_m hε_m hcond i

end MuonStackLogEntry

/-! ### 3. Unified Round-17 Transformer Stability Certificate (`A25 × O26 × D25 × M24`) -/

section UnifiedRound17

/-- **M26 Theorem 3 (Unified Round-17 Transformer Stability Certificate)**:
Directly unites:
1. `A25.mha_concat_sqrt_hull` (`√H * L_tot * B` multi-head convex-hull envelope);
2. `O26.muon_prenorm_causal_stack_bound` (step- & depth-uniform `1/λ` stack cap + future isolation);
3. `D25.rope_iid_qk_noise_concentration` (position-independent `RoPE` `Hoeffding` stability at shift `Δ`);
4. `M24.pac_finite_class_sample_complexity` (finite-class `PAC` generalization guarantee)! -/
theorem unified_round17_transformer_certificate
    {H T d_v d_o d L n K H_pac n_pac K_pac : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hH : 1 ≤ H) (hT : 1 ≤ T) (hn : 1 ≤ n) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hH_pac : 1 ≤ H_pac) (hK_pac : 1 ≤ K_pac) (hn_pac : 1 ≤ n_pac)
    (z_mha : Fin H → Fin T → ℝ)
    (V_mha : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))
    {L_tot B_mha : ℝ} (hL_tot : 0 ≤ L_tot)
    (hWO_cat : ∀ u, ‖W_O_cat u‖ ≤ L_tot * ‖u‖)
    (hV_mha : ∀ h j, ‖V_mha h j‖ ≤ B_mha)
    {ε_s η_m lam R₀ : ℝ}
    (hε_s : 0 < ε_s) (hη_m : 0 < η_m) (hlam : 0 < lam) (hηlam : η_m * lam ≤ 1)
    (W_V U : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hW0 : ∀ ℓ, SpecLe (W_V ℓ 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ ℓ t, SpecLe (U ℓ t) 1)
    (hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_m * lam) • W_V ℓ t + η_m • U ℓ t)
    (z_s : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z_s t ℓ u' i j = z_s t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d))
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (q_pr : Fin T → ℝ) (V_r : Fin T → EuclideanSpace ℝ (Fin d_v))
    (pos : Fin T → ℤ) (q_r : E) (k_r : Fin T → E)
    (p_r ξ_r : Fin K → ℝ) (s_r η_r δ_r ε_r B_r : ℝ)
    (hq_pr : ∀ j, 0 < q_pr j) (hη_r : 0 < η_r) (hV_r : ∀ j, ‖V_r j‖ ≤ B_r)
    (hp_r : ∀ i, 0 < p_r i) (hsp_r : ∑ i : Fin K, p_r i = 1)
    (hδ_r : 0 < δ_r) (hξ_r : ∀ i : Fin K, -δ_r ≤ ξ_r i ∧ ξ_r i ≤ δ_r) (hε_r : 0 < ε_r)
    (p_pac : Fin K_pac → ℝ) (ℓ_pac : Fin H_pac → Fin K_pac → ℝ) (a b ε_pac δ_pac : ℝ)
    (hp_pac : ∀ k, 0 < p_pac k) (hsp_pac : ∑ k : Fin K_pac, p_pac k = 1)
    (hab : a < b) (hℓ_pac : ∀ h k, a ≤ ℓ_pac h k ∧ ℓ_pac h k ≤ b)
    (hε_pac : 0 < ε_pac) (hδ0 : 0 < δ_pac) (hδ1 : δ_pac < 1)
    (hsamp : (b - a) ^ 2 * (Real.log (2 * (H_pac : ℝ)) + Real.log (1 / δ_pac)) /
      (2 * ε_pac ^ 2) ≤ (n_pac : ℝ)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let μ_r := ∑ i : Fin K, p_r i * ξ_r i
    let ξbar_r : (Fin n → Fin K) → ℝ := fun x => (∑ m : Fin n, ξ_r (x m)) / (n : ℝ)
    (‖W_O_cat (concatHeads z_mha V_mha)‖ ≤ L_tot * Real.sqrt (H : ℝ) * B_mha) ∧
    ((∀ t i, ‖prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀ L i‖ ≤ ‖h₀ i‖ + 1 / lam) ∧
     (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i →
       prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀' L j =
         prenormCausalStack ε_s (1 / (L : ℝ)) (z_s t) (V_step t) h₀ L j)) ∧
    ((∀ x : Fin n → Fin K, |ξbar_r x - μ_r| ≤ ε_r →
        ∀ (q' : E) (k' : Fin T → E),
          (∀ j, |s_r| * (‖q_r - q'‖ * ‖k_r j‖ + ‖q'‖ * ‖k_r j - k' j‖) ≤ |ξbar_r x|) →
          ∀ Δ : ℤ,
            let g : Fin T → ℝ := fun j =>
              s_r * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q_r) (R_pos (pos j + Δ) (k_r j))
            let g' : Fin T → ℝ := fun j =>
              s_r * inner ℝ (R_pos (pos ⟨0, by omega⟩ + Δ) q') (R_pos (pos j + Δ) (k' j))
            ‖(∑ j : Fin T, klProxDist q_pr g η_r j • V_r j) -
              (∑ j : Fin T, klProxDist q_pr g' η_r j • V_r j)‖ ≤
              2 * B_r * Real.sqrt (η_r * (|μ_r| + ε_r))) ∧
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin K => ε_r ≤ |ξbar_r x - μ_r|),
          ∏ m : Fin n, p_r (x m) ≤ 2 * Real.exp (-(n : ℝ) * ε_r ^ 2 / (2 * δ_r ^ 2)))) ∧
    (∑ x ∈ Finset.univ.filter (fun x : Fin n_pac → Fin K_pac =>
        ∃ h : Fin H_pac, ε_pac ≤ |(∑ j : Fin n_pac, ℓ_pac h (x j)) / (n_pac : ℝ) -
          ∑ k : Fin K_pac, p_pac k * ℓ_pac h k|),
      ∏ j : Fin n_pac, p_pac (x j) ≤ δ_pac) := by
  intro V_step μ_r ξbar_r
  have hmha := (mha_concat_sqrt_hull hH hT z_mha V_mha W_O_cat hL_tot hWO_cat hV_mha).2
  have hstack := muon_prenorm_causal_stack_bound hε_s hL hη_m hlam hηlam W_V U
    hW0 hR₀ hU hstep z_s hz_causal h₀ h₀'
  have hrope := rope_iid_qk_noise_concentration hT hn hK R_pos hadd hzero
    q_pr V_r pos q_r k_r p_r ξ_r s_r η_r δ_r ε_r B_r
    hq_pr hη_r hV_r hp_r hsp_r hδ_r hξ_r hε_r
  have hpac := (pac_finite_class_sample_complexity hH_pac hK_pac hn_pac
    p_pac ℓ_pac a b ε_pac δ_pac hp_pac hsp_pac hab hℓ_pac hε_pac hδ0 hδ1 hsamp).2
  exact ⟨hmha, ⟨hstack.2.1, hstack.2.2⟩, ⟨hrope.1, hrope.2.1⟩, hpac⟩

end UnifiedRound17

/-! ### 4. Concrete Quantitative Witnesses (`pac_mha_muon_unified_m26_witness`) -/

section Witnesses

/-- **M26 Theorem 4 (Concrete Quantitative Witnesses — Closes Round 17, 135th Lean File)**:
1. `δ = 1, ε = 1/2, γ = 1/10 → n = 24` satisfies the `PAC` multi-head sample complexity condition (`20 ≤ exp 3`);
2. Concrete 4-layer `Muon` `Pre-Norm` stack (`λ = 1/2, η = 1/2, R₀ = 4, ε_m = 1/2 → t = 6`):
   directly instantiates `muon_prenorm_stack_log_entry_scaling` to prove **`‖h_4(6, i)‖ ≤ ‖h₀ i‖ + 5/2`**!
3. Concrete `H = 2, T = 2, d_v = d_o = 2, B = 5, L_tot = 1` concatenated hull:
   **`‖W_O_cat (concatHeads z V)‖ ≤ √2 * 5`**! -/
theorem pac_mha_muon_unified_m26_witness :
    (2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 ≤ (24 : ℝ)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let coeff : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ t => coeff t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     ∀ i : Fin 3, ‖prenormCausalStack (1 / 4) (1 / 4) (z 6) (V_step 6) h₀ 4 i‖ ≤ ‖h₀ i‖ + 5 / 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
     let W_O_cat : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun := fun u => e ![u (0, 0), u (0, 1)]
         map_add' := fun u v => by ext j; fin_cases j <;> simp [e]
         map_smul' := fun c u => by ext j; fin_cases j <;> simp [e] }
     ‖W_O_cat (concatHeads z V)‖ ≤ Real.sqrt 2 * 5) := by
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
    rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hlog : Real.log (20 : ℝ) ≤ 3 := by
      calc Real.log (20 : ℝ) ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h20
        _ = 3 := Real.log_exp 3
    have heq : 2 * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 10 : ℝ)) / (1 / 2 : ℝ) ^ 2 = 8 * Real.log 20 := by
      norm_num; ring
    rw [heq]; linarith
  · intro e coeff W_V V_step z h₀ i
    let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpec4I : SpecLe (W_V 0 0) 4 := by
      have hc0 : coeff 0 = 4 := by norm_num [coeff]
      dsimp only [W_V]; rw [hc0]
      have h := specLe_smul (4 : ℝ) hSpecI; norm_num at h; exact h
    have hstep : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ t; dsimp only [W_V, U]
      rw [smul_smul, ← add_smul]
      congr 1; dsimp only [coeff]; ring
    have hz_causal : ∀ t ℓ u u' j₀, (∀ j : Fin 3, j ≤ j₀ → u' j = u j) →
        ∀ j : Fin 3, j ≤ j₀ → z t ℓ u' j₀ j = z t ℓ u j₀ j := by
      intro _ _ u u' j₀ hu j hj; dsimp only [z]; rw [hu j₀ le_rfl, hu j hj]
    have h4 : (4 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hlog4 : Real.log (4 : ℝ) ≤ 3 / 2 := by
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp (3 / 2 : ℝ)) := Real.log_le_log (by norm_num) h4
        _ = 3 / 2 := Real.log_exp _
    have ht6 : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) ≤ ((6 : ℕ) : ℝ) := by
      have heq : Real.log ((4 - 1 / (1 / 2 : ℝ)) / (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 / 2)) =
          4 * Real.log 4 := by norm_num; ring
      rw [heq]; norm_num; linarith
    have hm := muon_prenorm_stack_log_entry_scaling (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_m := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      W_V U (fun _ => hSpec4I) (by norm_num) (by norm_num) (fun _ _ => hSpecI) hstep
      z hz_causal h₀ 6 ht6 i
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hα : prenormCausalStack (1 / 4) (1 / 4) (z 6) (V_step 6) h₀ 4 i =
        prenormCausalStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (z 6) (V_step 6) h₀ 4 i :=
      congrArg (fun α => prenormCausalStack (1 / 4) α (z 6) (V_step 6) h₀ 4 i) h14.symm
    rw [hα]
    exact le_of_eq_of_le (by congr 1) (hm.trans_eq (by norm_num))
  · intro e z V W_O_cat
    have hV : ∀ h j : Fin 2, ‖V h j‖ ≤ 5 := fun h j => by
      have hsq : ‖V h j‖ ^ 2 = 25 := by
        fin_cases h <;> fin_cases j <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V h j)]
    have hWO_cat : ∀ u, ‖W_O_cat u‖ ≤ (1 : ℝ) * ‖u‖ := fun u => by
      have hsq : ‖W_O_cat u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [W_O_cat, LinearMap.coe_mk, AddHom.coe_mk, e]
        change ‖u (0, 0)‖ ^ 2 + ‖u (0, 1)‖ ^ 2 ≤ _
        linarith [sq_nonneg ‖u (1, 0)‖, sq_nonneg ‖u (1, 1)‖]
      nlinarith [norm_nonneg (W_O_cat u), norm_nonneg u]
    have hcat := (mha_concat_sqrt_hull (H := 2) (T := 2) (d_v := 2) (d_o := 2)
      (by norm_num) (by norm_num) z V W_O_cat (by norm_num : (0 : ℝ) ≤ 1) hWO_cat hV).2
    simpa using hcat

end Witnesses

end TheoryLab.NNSubRiemannian
