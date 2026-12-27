import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE
import TheoryLab.NNSubRiemannian.O27MoEKLProxMuonFullStackAndCE

/-!
# O28 (`O25 × O26 × O27 × A27 × D15 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 141st Lean file):
# `Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability, `KL` Gap Perturbation Bound & `Muon`-Trained Full `MHA + MLP` Dual-Ball Stack

Couples `A27` (`softcap_ce_bounds_and_lipschitz`, `temp_ce_and_entropy_kl_decomp`,
`full_mha_mlp_stack_bound`) with `O27.ce_loss_muon_logit_stability`,
`O25.muon_multistep_spectral_envelope`, and `O26.specLe_norm_matToEuclLin`:

1. **`Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability (`muon_softcap_and_temp_ce_stability`)**:
   - For ANY rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside `1 / λ_lm`,
     simplex target `p`, cap `c > 0`, inverse temperature `β > 0`, and hidden drift `‖h - h'‖ ≤ ε_h`:
     - Soft-capped uniform loss cap `ceLoss p (logitSoftcap27 c ∘ z t) ≤ Real.log V + 2 * c`;
     - Soft-capped stability `|Δ ceLoss_sc| ≤ 2 * ε_h / λ_lm`;
     - Temperature-scaled stability `|Δ ceLoss_β| ≤ 2 * β * ε_h / λ_lm` (all vocab-independent!).

2. **`KL-Divergence` Stability Under `Muon` LM-Head (`muon_kl_div_stability`)**:
   - Via `A27.temp_ce_and_entropy_kl_decomp`, entropy `M20.finEnt p` cancels identically, giving
     **`0 ≤ klDiv p (smaxVec (β • z t))`** and
     **`|klDiv p (smaxVec (β • z t)) - klDiv p (smaxVec (β • z' t))| ≤ 2 * β * ε_h / λ_lm`**!

3. **`Muon`-Trained Full `Pre-Norm` `MHA + MLP` Dual-Ball Stack (`muon_full_mha_mlp_stack_bound`)**:
   - When ALL head value matrices `W_V ℓ hd` stay in `1 / λ_a` AND all MLP matrices `W_M ℓ` stay in
     `1 / λ_m`, proves for ALL `t : ℕ`, ALL `L ≥ 1` (`α = β = 1 / L`), `L_tot = ∑ hd, L_head hd`,
     and ALL tokens `i`: **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + L_tot / λ_a + 1 / λ_m`** plus exact
     future-token zero isolation across all `H` heads and all `L` interleaved layers!

4. **Concrete Quantitative Witnesses (`muon_softcap_kl_mha_o28_witness`)**:
   - `V = 4, d = 2, c = 2, β = 3, λ_lm = 1/2, ε_h = 1/4`: `ceLoss_sc ≤ log 4 + 4`,
     `|Δ ceLoss_sc| ≤ 1`, `|Δ klDiv_β| ≤ 3` for ALL `t : ℕ`;
   - `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, λ_m = 1/4` (`W_V = 2 I₂, W_M = 4 I₂`):
     **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 6`** for ALL `t : ℕ` + token `0` isolated!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability (`A27 × O27`) -/

section MuonSoftcapTempCE

/-- **O28 Theorem 1 (`Muon` Soft-Capped & Temperature-Scaled `CE` LM-Head Stability)**:
Combines `O27.ce_loss_muon_logit_stability` with `A27.softcap_ce_bounds_and_lipschitz` and
`A27.temp_ce_and_entropy_kl_decomp` for any rectangular `V × d` LM head (`V ≥ 1`). -/
theorem muon_softcap_and_temp_ce_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h / lam) := by
  intro z z'
  have ho27 := ce_loss_muon_logit_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    p hp_nn hp_sum h h' hdiff
  refine ⟨ho27.1, ho27.2.1, ?_, ?_, ?_⟩
  · intro t
    exact (softcap_ce_bounds_and_lipschitz hV hc (z t) (z' t) p (ho27.2.1 t) hp_nn hp_sum).2.2.2.1
  · intro t
    have h1 := (softcap_ce_bounds_and_lipschitz hV hc (z t) (z' t) p (ho27.2.1 t) hp_nn hp_sum).2.2.2.2.2
    linarith [show 2 * (ε_h / lam) = 2 * ε_h / lam by ring]
  · intro t
    have h1 := (temp_ce_and_entropy_kl_decomp hV hβ p (z t) (z' t) hp_nn hp_sum (ho27.2.1 t)).2.2.2.2.2
    linarith [show 2 * β * (ε_h / lam) = 2 * β * ε_h / lam by ring]

end MuonSoftcapTempCE

/-! ### 2. `KL-Divergence` Stability Under `Muon` LM-Head (`A27 × O27 × D15`) -/

section MuonKLDiv

/-- **O28 Theorem 2 (`KL-Divergence` Stability Under `Muon` LM-Head)**:
Using `A27.temp_ce_and_entropy_kl_decomp`, target Shannon entropy `finEnt p` cancels identically,
so `klDiv p (smaxVec (β • z t))` inherits the exact vocab-independent `2 β ε_h / λ` bound. -/
theorem muon_kl_div_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, 0 ≤ klDiv p (smaxVec (fun j => β * z t j))) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h / lam) := by
  intro z z'
  have ho27 := ce_loss_muon_logit_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    p hp_nn hp_sum h h' hdiff
  have hceβ := (muon_softcap_and_temp_ce_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    (c := 1) (by norm_num) hβ p hp_nn hp_sum h h' hdiff).2.2.2.2
  have hdecomp : ∀ (u : Fin V → ℝ),
      ceLoss p u = finEnt p + klDiv p (smaxVec u) := fun u =>
    (temp_ce_and_entropy_kl_decomp hV (β := 1) (δ := 0) (by norm_num) p u u
      hp_nn hp_sum (fun j => by simp)).1
  have hgibbs : ∀ (u : Fin V → ℝ), 0 ≤ klDiv p (smaxVec u) := fun u =>
    (temp_ce_and_entropy_kl_decomp hV (β := 1) (δ := 0) (by norm_num) p u u
      hp_nn hp_sum (fun j => by simp)).2.1
  refine ⟨fun t => hgibbs _, fun t => ?_⟩
  have hsub : klDiv p (smaxVec (fun j => β * z t j)) - klDiv p (smaxVec (fun j => β * z' t j)) =
      ceLoss p (fun j => β * z t j) - ceLoss p (fun j => β * z' t j) := by
    linarith [hdecomp (fun j => β * z t j), hdecomp (fun j => β * z' t j)]
  rw [hsub]; exact hceβ t

end MuonKLDiv

/-! ### 3. `Muon`-Trained Full `Pre-Norm` `MHA + MLP` Dual-Ball Stack (`A27 × O27 × E08`) -/

section MuonFullMHAStack

/-- **O28 Theorem 3 (`Muon`-Trained Full `Pre-Norm` `MHA + MLP` Dual-Ball Stack)**:
Couples `O25.muon_multistep_spectral_envelope` (for every head value matrix `W_V ℓ hd` in `1 / λ_a`
and every MLP matrix `W_M ℓ` in `1 / λ_m`) with `A27.full_mha_mlp_stack_bound`.
*(Note: uses square `d × d` `W_V, W_M` matching `fullMHABlockStack`, identical to `O27`.)* -/
theorem muon_full_mha_mlp_stack_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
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
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let L_tot : ℝ := ∑ hd : Fin H, L_head hd
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => matToEuclLin (W_M ℓ t) u
    let h := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀
    let h' := fun t => fullMHABlockStack ε (1 / (L : ℝ)) (1 / (L : ℝ)) (z t) (V_step t) W_O (mlp_step t) h₀'
    (∀ t ℓ hd, SpecLe (W_V ℓ hd t) (1 / lam_a)) ∧
    (∀ t ℓ, SpecLe (W_M ℓ t) (1 / lam_m)) ∧
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot / lam_a + 1 / lam_m) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro L_tot V_step mlp_step h h'
  have hspecV : ∀ t ℓ hd, SpecLe (W_V ℓ hd t) (1 / lam_a) := fun t ℓ hd =>
    (muon_multistep_spectral_envelope (W_V ℓ hd) (U_V ℓ hd) hη_a hlam_a hηlam_a
      (hWV0 ℓ hd) (hUV ℓ hd) (hstepV ℓ hd)).2 hRa t
  have hspecM : ∀ t ℓ, SpecLe (W_M ℓ t) (1 / lam_m) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_M ℓ) (U_M ℓ) hη_m hlam_m hηlam_m
      (hWM0 ℓ) (hUM ℓ) (hstepM ℓ)).2 hRm t
  have hV_bound : ∀ t ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u hd j‖ ≤ 1 / lam_a := by
    intro t ℓ u hd j hu
    calc ‖matToEuclLin (W_V ℓ hd t) (u j)‖
        ≤ (1 / lam_a) * ‖u j‖ := specLe_norm_matToEuclLin (hspecV t ℓ hd) (u j)
      _ ≤ (1 / lam_a) * 1 := mul_le_mul_of_nonneg_left (hu j).le (div_pos one_pos hlam_a).le
      _ = 1 / lam_a := mul_one _
  have hM_bound : ∀ t ℓ u, ‖u‖ < 1 → ‖mlp_step t ℓ u‖ ≤ 1 / lam_m := by
    intro t ℓ u hu
    calc ‖matToEuclLin (W_M ℓ t) u‖
        ≤ (1 / lam_m) * ‖u‖ := specLe_norm_matToEuclLin (hspecM t ℓ) u
      _ ≤ (1 / lam_m) * 1 := mul_le_mul_of_nonneg_left hu.le (div_pos one_pos hlam_m).le
      _ = 1 / lam_m := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V_step t ℓ u' hd j = V_step t ℓ u hd j := by
    intro t ℓ u u' i hu hd j hj; dsimp only [V_step]; rw [hu j hj]
  refine ⟨hspecV, hspecM, ?_, ?_⟩
  · intro t i
    have hm := (full_mha_mlp_stack_bound (H := H) (T := T) (d := d) (d_v := d) (L := L)
      (ε := ε) (B_v := 1 / lam_a) (B_mlp := 1 / lam_m)
      hε hL (z t) (V_step t) W_O L_head hLh_nn hWO (mlp_step t)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.1 i
    linarith [show L_tot * (1 / lam_a) = L_tot / lam_a by ring]
  · intro t i hp j hj
    exact (full_mha_mlp_stack_bound (H := H) (T := T) (d := d) (d_v := d) (L := L)
      (ε := ε) (B_v := 1 / lam_a) (B_mlp := 1 / lam_m)
      hε hL (z t) (V_step t) W_O L_head hLh_nn hWO (mlp_step t)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj

end MuonFullMHAStack

/-! ### 4. Concrete Quantitative Witnesses (`muon_softcap_kl_mha_o28_witness`) -/

section Witnesses

/-- **O28 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `V = 4, d = 2, c = 2, β = 3, λ_lm = 1/2, ε_h = 1/4` (`W_lm = 2 • E_{ij}`-style `2 • M`):
   `ceLoss_sc ≤ log 4 + 4`, `|Δ ceLoss_sc| ≤ 1`, and `|Δ klDiv_β| ≤ 3` for ALL `t : ℕ`;
2. `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, λ_m = 1/4` (`W_V = 2 I₂, W_M = 4 I₂`):
   **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 6`** for ALL `t : ℕ` + causal isolation of token `0`! -/
theorem muon_softcap_kl_mha_o28_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4) ∧
     (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 2 (z t j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' t j))| ≤ 1) ∧
     (∀ t : ℕ, |klDiv p (smaxVec (fun j => 3 * z t j)) -
       klDiv p (smaxVec (fun j => 3 * z' t j))| ≤ 3)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_M : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ => (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_O : ℕ → Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ _ => (1 / 2 : ℝ) • LinearMap.id
     let V_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hd j => matToEuclLin (W_V ℓ hd t) (u j)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => matToEuclLin (W_M ℓ t) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 2 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 6) ∧
     (∀ t : ℕ,
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀' 4 0 =
         fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) h₀ 4 0)) := by
  refine ⟨?_, ?_⟩
  · intro e W₀ W_lm p h h' z z'
    have hSpecW0 : SpecLe W₀ 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, W₀]
      norm_num; nlinarith
    have hSpecU : SpecLe ((1 / 2 : ℝ) • W₀) 1 := by
      have hs := specLe_smul (1 / 2 : ℝ) hSpecW0; norm_num at hs; exact hs
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm t +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • W₀) := by
      intro _; dsimp only [W_lm]; rw [smul_smul, ← add_smul]; norm_num
    have hdiff : ‖h - h'‖ ≤ 1 / 4 := by
      have hsq : ‖h - h'‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [h, h', e]
      nlinarith [norm_nonneg (h - h')]
    have hs := muon_softcap_and_temp_ce_stability (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => (1 / 2 : ℝ) • W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (ε_h := 1 / 4) (c := 2) (β := 3)
      (by norm_num) (by norm_num) (by norm_num) hSpecW0 (by norm_num) (fun _ => hSpecU) hstep
      (by norm_num) (by norm_num) p
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h h' hdiff
    have hk := muon_kl_div_stability (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => (1 / 2 : ℝ) • W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (ε_h := 1 / 4) (β := 3)
      (by norm_num) (by norm_num) (by norm_num) hSpecW0 (by norm_num) (fun _ => hSpecU) hstep
      (by norm_num) p
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h h' hdiff
    exact ⟨fun t => (hs.2.2.1 t).trans_eq (by norm_num),
           fun t => (hs.2.2.2.1 t).trans_eq (by norm_num),
           fun t => (hk.2 t).trans_eq (by norm_num)⟩
  · intro e W_V W_M W_O V_step mlp_step z h₀ h₀'
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hWV0 : SpecLe ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
      have hs := specLe_smul (2 : ℝ) hSpecI; norm_num at hs; exact hs
    have hWM0 : SpecLe ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 4 := by
      have hs := specLe_smul (4 : ℝ) hSpecI; norm_num at hs; exact hs
    have hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_V ℓ hd t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ _; dsimp only [W_V]; rw [smul_smul, ← add_smul]; norm_num
    have hstepM : ∀ ℓ t, W_M ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 4)) • W_M ℓ t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _; dsimp only [W_M]; rw [smul_smul, ← add_smul]; norm_num
    have hm := muon_full_mha_mlp_stack_bound (H := 2) (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 2)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 4)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_V (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ _ => hWV0) (by norm_num) (fun _ _ _ => hSpecI) hstepV
      W_M (fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => hWM0) (by norm_num) (fun _ _ => hSpecI) hstepM
      W_O (fun _ => 1 / 2) (fun _ => by norm_num)
      (fun _ _ u => by simp [W_O, norm_smul])
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ t (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) W_O (mlp_step t) x 4 =
        fullMHABlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t) W_O (mlp_step t) x 4 :=
      fun t x => congrArg (fun α => fullMHABlockStack (1 / 4) α α (z t) (V_step t) W_O (mlp_step t) x 4) h14.symm
    refine ⟨fun t i => ?_, fun t => ?_⟩
    · rw [hst t h₀]
      have htot : (∑ _hd : Fin 2, (1 / 2 : ℝ)) = 1 := by rw [Fin.sum_univ_two]; norm_num
      exact le_of_eq_of_le (by congr 1) ((hm.2.2.1 t i).trans_eq (by rw [htot]; norm_num; ring))
    · rw [hst t h₀', hst t h₀]
      exact hm.2.2.2 t 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl

end Witnesses

end TheoryLab.NNSubRiemannian
