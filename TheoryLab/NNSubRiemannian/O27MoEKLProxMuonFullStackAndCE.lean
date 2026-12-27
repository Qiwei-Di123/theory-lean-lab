import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A26LogSmaxFullBlockAndMoE
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE

/-!
# O27 (`O20 × O25 × O26 × A26 × M23 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 137th Lean file):
# `MoE` `KL-Prox` Router Robustness, `Muon`-Trained Full `Attn + MLP` Stack Dual-Ball Uniform Bound & Vocab-Independent `CE` Stability Under `Muon` LM-Head

Couples `A26` (`log_softmax_shift_and_lipschitz`, `full_transformer_block_invL_bound`,
`moe_gating_hull_and_margin_gap`) with `O25` (`attn_klprox_score_robustness`, `muon_multistep_spectral_envelope`)
and `E08` (`SpecLe`):

1. **`MoE` `KL-Prox` Router Robustness & Top-1 Preservation (`moe_klprox_router_robustness`)**:
   - For ANY `E ≥ 1, d : ℕ`, positive prior `q`, `η > 0`, `‖f e‖ ≤ B_e`, and router noise `|g e - g' e| ≤ δ`:
     - **`‖Δ moeOut‖ ≤ 2 * B_e * √(η * δ)`**;
     - Top-1 dominance under `KL-Prox` margin `∀ e ≠ e*, log(q e) - η g e + Δ ≤ log(q e*) - η g e*`:
       **`1 / (1 + (E - 1) * exp (-Δ)) ≤ klProxDist q g η e*`** and
       **`‖moeOut_kl - f e*‖ ≤ 2 * B_e * (1 - klProxDist q g η e*)`**!

2. **`Muon`-Trained Full `Pre-Norm` `Attn + MLP` Stack Dual-Ball Bound (`muon_full_transformer_stack_bound`)**:
   - When BOTH value matrices `W_V ℓ` lie in `1 / λ_a` AND MLP matrices `W_M ℓ` lie in `1 / λ_m`,
     proves for ALL `t : ℕ`, ALL `L ≥ 1` (`α = β = 1 / L`), and ALL tokens `i`:
     - **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + 1 / λ_a + 1 / λ_m`** (step- AND depth-independent!);
     - Exact causal future-token isolation across all `L` interleaved `Attn + MLP` layers!

3. **Vocab-Independent `Cross-Entropy` Stability Under `Muon` LM-Head (`ce_loss_muon_logit_stability`)**:
   - For ANY rectangular LM head `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) staying in the
     `Muon` absorbing ball `1 / λ_lm`, any simplex target `p`, and hidden states `h, h'` with `‖h - h'‖ ≤ ε_h`:
     - **`∀ t j, |z_t j - z'_t j| ≤ ε_h / λ_lm`**;
     - **`∀ t, |ceLoss p z_t - ceLoss p z'_t| ≤ 2 * ε_h / λ_lm`** (completely independent of vocab size `V`!)

4. **Concrete Quantitative Witnesses (`moe_muon_ce_o27_witness`)**:
   - `E = 4, B_e = 5, η = 1/8, δ = 2 → ‖Δ moeOut‖ ≤ 5`;
   - `L = 4, α = β = 1/4, λ_a = 1/2, λ_m = 1/4` (`W_V = 2 I₂, W_M = 4 I₂`) →
     **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 6`** for ALL `t : ℕ` + future token `2` isolated;
   - `V = 4, d = 2, λ_lm = 1/2, ‖h - h'‖ ≤ 1/4` → **`|Δ ceLoss| ≤ 1`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `MoE` `KL-Prox` Router Robustness & Top-1 Preservation (`A26 × O25`) -/

section MoEKLProx

private lemma klProxDist_eq_smaxVec_o27 {K : ℕ} (q g : Fin K → ℝ) (η : ℝ) (hq : ∀ j, 0 < q j) :
    klProxDist q g η = smaxVec (fun j => Real.log (q j) - η * g j) := by
  funext j; unfold klProxDist klProxZ smaxVec
  have hterm : ∀ k : Fin K, Real.exp (Real.log (q k) - η * g k) = q k * Real.exp (-η * g k) := by
    intro k
    rw [show Real.log (q k) - η * g k = Real.log (q k) + (-η * g k) by ring, Real.exp_add,
      Real.exp_log (hq k)]
  simp_rw [hterm]

/-- **O27 Theorem 1 (`MoE` `KL-Prox` Router Robustness & Top-1 Dominance)**:
Composes `O25.attn_klprox_score_robustness` with `A26.moe_gating_hull_and_margin_gap`. -/
theorem moe_klprox_router_robustness {E d : ℕ} (hE : 1 ≤ E)
    (q g g' : Fin E → ℝ) (f : Fin E → EuclideanSpace ℝ (Fin d))
    (eStar : Fin E) {η δ B_e Δ : ℝ}
    (hq : ∀ e, 0 < q e) (hη : 0 < η) (hdiff : ∀ e, |g e - g' e| ≤ δ)
    (hF : ∀ e, ‖f e‖ ≤ B_e)
    (hgap : ∀ e : Fin E, e ≠ eStar →
      (Real.log (q e) - η * g e) + Δ ≤ Real.log (q eStar) - η * g eStar) :
    ‖(∑ e : Fin E, klProxDist q g η e • f e) -
      (∑ e : Fin E, klProxDist q g' η e • f e)‖ ≤ 2 * B_e * Real.sqrt (η * δ) ∧
    1 / (1 + ((E : ℝ) - 1) * Real.exp (-Δ)) ≤ klProxDist q g η eStar ∧
    ‖(∑ e : Fin E, klProxDist q g η e • f e) - f eStar‖ ≤
      2 * B_e * (1 - klProxDist q g η eStar) := by
  have hrob := attn_klprox_score_robustness hE q g g' f η δ B_e hq hη hdiff hF
  have heq := klProxDist_eq_smaxVec_o27 q g η hq
  have hmoe := moe_gating_hull_and_margin_gap hE
    (fun e => Real.log (q e) - η * g e) (fun e => Real.log (q e) - η * g e) f eStar hF hgap
  have hsum_eq : ∑ e : Fin E, klProxDist q g η e • f e =
      moeOut (fun e => Real.log (q e) - η * g e) f := by
    unfold moeOut smaxAttnOut; rw [heq]
  have hw_eq : klProxDist q g η eStar = smaxVec (fun e => Real.log (q e) - η * g e) eStar := by
    rw [heq]
  exact ⟨hrob, by rw [hw_eq]; exact hmoe.2.2.1, by rw [hsum_eq, hw_eq]; exact hmoe.2.2.2⟩

end MoEKLProx

/-! ### 2. `Muon`-Trained Full `Pre-Norm` `Attn + MLP` Stack Dual-Ball Bound (`O25 × A26 × E08`) -/

section MuonFullStack

/-- **O27 Theorem 2 (`Muon`-Trained Full `Pre-Norm` `Attn + MLP` Stack Dual-Ball Bound)**:
Combines `O25.muon_multistep_spectral_envelope` (for BOTH `W_V ℓ` and `W_M ℓ`) with
`A26.full_transformer_block_invL_bound` and `O26.specLe_norm_matToEuclLin`. -/
theorem muon_full_transformer_stack_bound {T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ, SpecLe (W_V ℓ 0) R_a) (hRa : R_a ≤ 1 / lam_a)
    (hUV : ∀ ℓ t, SpecLe (U_V ℓ t) 1)
    (hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - η_a * lam_a) • W_V ℓ t + η_a • U_V ℓ t)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : R_m ≤ 1 / lam_m)
    (hUM : ∀ ℓ t, SpecLe (U_M ℓ t) 1)
    (hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - η_m * lam_m) • W_M ℓ t + η_m • U_M ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z t ℓ u' i j = z t ℓ u i j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀
    let h' := fun t => fullBlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) (mlp_step t) h₀'
    (∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam_a) ∧ SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + 1 / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro V_step mlp_step h h'
  have hspecV : ∀ t ℓ, SpecLe (W_V ℓ t) (1 / lam_a) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_V ℓ) (U_V ℓ) hη_a hlam_a hηlam_a
      (hWV0 ℓ) (hUV ℓ) (hstepV ℓ)).2 hRa t
  have hspecM : ∀ t ℓ, SpecLe (W_M ℓ t) (1 / lam_m) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_M ℓ) (U_M ℓ) hη_m hlam_m hηlam_m
      (hWM0 ℓ) (hUM ℓ) (hstepM ℓ)).2 hRm t
  have hV_bound : ∀ t ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u j‖ ≤ 1 / lam_a := by
    intro t ℓ u j hu
    calc ‖matToEuclLin (W_V ℓ t) (u j)‖
        ≤ (1 / lam_a) * ‖u j‖ := specLe_norm_matToEuclLin (hspecV t ℓ) (u j)
      _ ≤ (1 / lam_a) * 1 := mul_le_mul_of_nonneg_left (hu j).le (div_pos one_pos hlam_a).le
      _ = 1 / lam_a := mul_one _
  have hM_bound : ∀ t ℓ u, ‖u‖ < 1 → ‖mlp_step t ℓ u‖ ≤ 1 / lam_m := by
    intro t ℓ u hu
    calc ‖matToEuclLin (W_M ℓ t) u‖
        ≤ (1 / lam_m) * ‖u‖ := specLe_norm_matToEuclLin (hspecM t ℓ) u
      _ ≤ (1 / lam_m) * 1 := mul_le_mul_of_nonneg_left hu.le (div_pos one_pos hlam_m).le
      _ = 1 / lam_m := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V_step t ℓ u' j = V_step t ℓ u j := by
    intro t ℓ u u' i hu j hj; dsimp only [V_step]; rw [hu j hj]
  refine ⟨fun t ℓ => ⟨hspecV t ℓ, hspecM t ℓ⟩, ?_, ?_⟩
  · intro t i
    exact full_transformer_block_invL_bound hε hL (z t) (V_step t) (mlp_step t)
      (fun _ => 1 / lam_a) (fun _ => 1 / lam_m) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ i
  · intro t i hp j hj
    exact (full_transformer_block_stack_bound (α := 1 / (L : ℝ)) (β := 1 / (L : ℝ)) hε
      (z t) (V_step t) (mlp_step t) (fun _ => 1 / lam_a) (fun _ => 1 / lam_m)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj

end MuonFullStack

/-! ### 3. Vocab-Independent `Cross-Entropy` Stability Under `Muon` LM-Head (`A26 × O25`) -/

section CELossMuon

/-- **O27 Theorem 3 (Vocab-Independent `Cross-Entropy` Stability Under `Muon` LM-Head)**:
For ANY rectangular LM head `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside the `1 / λ_lm`
absorbing ball, hidden-state drift `‖h - h'‖ ≤ ε_h` yields `|Δ ceLoss| ≤ 2 * ε_h / λ_lm`,
completely independent of vocab size `V`! -/
theorem ce_loss_muon_logit_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h / lam) := by
  intro z z'
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (1 / lam) :=
    (muon_multistep_spectral_envelope W_lm U_lm hη hlam hηlam hW0 hU hstep).2 hR₀
  have hlogit : ∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam := by
    intro t j
    set v : Fin d → ℝ := WithLp.equiv 2 (Fin d → ℝ) (h - h')
    have hsub : z t j - z' t j = (W_lm t).mulVec v j := by
      dsimp only [z, z', v]
      have : (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h - WithLp.equiv 2 (Fin d → ℝ) h') =
          (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h) -
            (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h') := Matrix.mulVec_sub _ _ _
      exact (congrFun this j).symm
    have hsq_coord : ((W_lm t).mulVec v j) ^ 2 ≤ dotProduct ((W_lm t).mulVec v) ((W_lm t).mulVec v) := by
      have h1 := Finset.single_le_sum (fun i _ => mul_self_nonneg ((W_lm t).mulVec v i)) (Finset.mem_univ j)
      simpa [dotProduct, sq] using h1
    have hvv : dotProduct v v = ‖h - h'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
    have hsq_le : ((W_lm t).mulVec v j) ^ 2 ≤ (ε_h / lam) ^ 2 := by
      calc ((W_lm t).mulVec v j) ^ 2
          ≤ dotProduct ((W_lm t).mulVec v) ((W_lm t).mulVec v) := hsq_coord
        _ ≤ (1 / lam) ^ 2 * dotProduct v v := (hspec t).2 v
        _ = (1 / lam) ^ 2 * ‖h - h'‖ ^ 2 := by rw [hvv]
        _ ≤ (1 / lam) ^ 2 * ε_h ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hdiff 2
            exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (ε_h / lam) ^ 2 := by ring
    have hε_nn : 0 ≤ ε_h := le_trans (norm_nonneg _) hdiff
    have hrhs_nn : 0 ≤ ε_h / lam := div_nonneg hε_nn hlam.le
    rw [hsub]
    have : |(W_lm t).mulVec v j| ^ 2 ≤ (ε_h / lam) ^ 2 := by simpa [sq_abs] using hsq_le
    nlinarith [abs_nonneg ((W_lm t).mulVec v j)]
  have hce : ∀ t : ℕ, |ceLoss p (z t) - ceLoss p (z' t)| ≤ 2 * ε_h / lam := by
    intro t
    have h1 := (log_softmax_shift_and_lipschitz hV (z t) (z' t) p (hlogit t) hp_nn hp_sum).2.2.2.2.2.2
    linarith [show 2 * (ε_h / lam) = 2 * ε_h / lam by ring]
  exact ⟨hspec, hlogit, hce⟩

end CELossMuon

/-! ### 4. Concrete Quantitative Witnesses (`moe_muon_ce_o27_witness`) -/

section Witnesses

/-- **O27 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `E = 4, B_e = 5, η = 1/8, δ = 2` → **`‖Δ moeOut‖ ≤ 5`**;
2. `L = 4, α = β = 1/4, ε = 1/4, λ_a = 1/2, λ_m = 1/4` (`W_V = 2 I₂, W_M = 4 I₂`) →
   **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 6`** for ALL `t : ℕ` + causal isolation of token `0`;
3. `V = 4, d = 2, λ_lm = 1/2, ‖h - h'‖ ≤ 1/4` → **`|Δ ceLoss| ≤ 1`** for ALL `t : ℕ`! -/
theorem moe_muon_ce_o27_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
     let g : Fin 4 → ℝ := ![0, 0, 0, 0]
     let g' : Fin 4 → ℝ := ![0, 2, 0, 2]
     let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e ![3, 4], e ![0, 5], e ![-4, 3], e ![5, 0]]
     ‖(∑ j : Fin 4, klProxDist q g (1 / 8) j • f j) -
       (∑ j : Fin 4, klProxDist q g' (1 / 8) j • f j)‖ ≤ 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u j => matToEuclLin (W_V ℓ t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ _ u i j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀' 4 0 =
         fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 0)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       fun _ => Matrix.of fun i j => if i.val = j.val then (2 : ℝ) else 0
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1, 1]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![1, 5 / 4]
     ∀ t : ℕ,
       |ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)) -
         ceLoss p ((W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h'))| ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e q g g' f
    have hF : ∀ j : Fin 4, ‖f j‖ ≤ 5 := fun j => by
      have hsq : ‖f j‖ ^ 2 = 25 := by
        fin_cases j <;> (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f, e]; norm_num)
      nlinarith [norm_nonneg (f j)]
    have hm := (moe_klprox_router_robustness (E := 4) (d := 2) (by norm_num)
      q g g' f 0 (η := 1 / 8) (δ := 2) (B_e := 5) (Δ := 0)
      (fun j => by fin_cases j <;> norm_num [q]) (by norm_num)
      (fun j => by fin_cases j <;> norm_num [g, g']) hF
      (fun j _ => by fin_cases j <;> simp [q, g])).1
    have hs : Real.sqrt ((1 / 8 : ℝ) * 2) = 1 / 2 := by
      rw [show (1 / 8 : ℝ) * 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs] at hm; linarith
  · intro e W_V W_M V_step mlp_step z h₀ h₀'
    let U : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpec2I : SpecLe ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
      have h := specLe_smul (2 : ℝ) hSpecI; norm_num at h; exact h
    have hSpec4I : SpecLe ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 := by
      have h := specLe_smul (4 : ℝ) hSpecI; norm_num at h; exact h
    have hstepV : ∀ ℓ t, W_V ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ _; dsimp only [W_V, U]; rw [smul_smul, ← add_smul]; congr 1; norm_num
    have hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 4)) • W_M ℓ t + (1 / 2 : ℝ) • U ℓ t := by
      intro _ _; dsimp only [W_M, U]; rw [smul_smul, ← add_smul]; congr 1; norm_num
    have hz_causal : ∀ t ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z t ℓ u' i j = z t ℓ u i j := by
      intro _ _ u u' i hu j hj; dsimp only [z]; rw [hu i le_rfl, hu j hj]
    have hm := muon_full_transformer_stack_bound (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 2)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_V U W_M U (fun _ => hSpec2I) (by norm_num) (fun _ _ => hSpecI) hstepV
      (fun _ => hSpec4I) (by norm_num) (fun _ _ => hSpecI) hstepM z hz_causal h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    refine ⟨fun t i => ?_, fun t => ?_⟩
    · have hb := hm.2.1 t i
      have hα : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 i =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) (mlp_step t) h₀ 4 i :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z t) (V_step t) (mlp_step t) h₀ 4 i) h14.symm
      rw [hα]
      exact le_of_eq_of_le (by congr 1) (hb.trans_eq (by ring))
    · have hi := hm.2.2 t 1 (fun j hj => by fin_cases j <;> simp_all [h₀, h₀']) 0 (by decide)
      have hα1 : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀' 4 0 =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) (mlp_step t) h₀' 4 0 :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z t) (V_step t) (mlp_step t) h₀' 4 0) h14.symm
      have hα2 : fullBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (mlp_step t) h₀ 4 0 =
          fullBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) (mlp_step t) h₀ 4 0 :=
        congrArg (fun α => fullBlockStack (1 / 4) α α (z t) (V_step t) (mlp_step t) h₀ 4 0) h14.symm
      rw [hα1, hα2]; exact hi
  · intro e W_lm p h h' t
    let U_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
      fun _ => Matrix.of fun i j => if i.val = j.val then (1 : ℝ) else 0
    have hSpecU : SpecLe (U_lm 0) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp [U_lm, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec]
    have hSpecW : SpecLe (W_lm 0) 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp [W_lm, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec]; linarith
    have hstep : ∀ k, W_lm (k + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm k + (1 / 2 : ℝ) • U_lm k := by
      intro _; ext i j; simp [W_lm, U_lm]; split_ifs <;> norm_num
    have hhh' : ‖h - h'‖ ≤ 1 / 4 := by
      have hsq : ‖h - h'‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h, h', e]; norm_num
      nlinarith [norm_nonneg (h - h')]
    have hce := (ce_loss_muon_logit_stability (V := 4) (d := 2) (by norm_num)
      W_lm U_lm (η := 1 / 2) (lam := 1 / 2) (R₀ := 2) (ε_h := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hSpecW (by norm_num) (fun _ => hSpecU) hstep
      p (fun i => by fin_cases i <;> norm_num [p]) (by rw [Fin.sum_univ_four]; simp [p])
      h h' hhh').2.2 t
    linarith

end Witnesses

end TheoryLab.NNSubRiemannian
