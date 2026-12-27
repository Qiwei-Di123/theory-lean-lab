import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.D26MoEConcFullStackAndCERate
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O26MHAKLProxMuonStackAndRoPE
import TheoryLab.NNSubRiemannian.O28MuonSoftcapTempKLAndMHAStack

/-!
# D27 (`D24 × D26 × O28 × A27 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 142nd Lean file):
# Exponential-Rate `Muon` Soft-Capped `CE` & `KL` Stability and Dual-Ball `Muon` Full `MHA + MLP` Stack Entry Rate

Lifts `O28` from inside the `Muon` absorbing ball(s) to arbitrary initializations *outside* them
(`1 / λ ≤ R₀`) using `D24.muon_excess_spectral_exp_rate`:

1. **Exponential-Rate `Muon` Soft-Capped `CE` & Temperature-Scaled `KL` Stability (`muon_softcap_kl_exp_stability`)**:
   - For ANY rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) starting outside `1 / λ_lm`
     (`1 / λ_lm ≤ R₀`), cap `c > 0`, inverse temperature `β > 0`, simplex target `p`, and hidden
     drift `‖h - h'‖ ≤ ε_h`, define `B_t = 1 / λ_lm + exp(-t η λ_lm) * (R₀ - 1 / λ_lm)`. Proves for ALL `t : ℕ`:
     - `ceLoss p (logitSoftcap27 c ∘ z t) ≤ Real.log V + 2 * c`;
     - `|Δ ceLoss_sc(t)| ≤ 2 * ε_h * B_t`;
     - `|Δ ceLoss_β(t)| ≤ 2 * β * ε_h * B_t`;
     - `|Δ klDiv_β(t)| ≤ 2 * β * ε_h * B_t` (all completely vocab-independent!).

2. **Dual-Ball `Muon` Full `MHA + MLP` Stack Exponential Entry Rate (`muon_full_mha_mlp_dual_entry_bound`)**:
   - When ALL head value matrices `W_V ℓ hd 0` start outside `1 / λ_a` (`1 / λ_a ≤ R_a`) AND all MLP
     matrices `W_M ℓ 0` start outside `1 / λ_m` (`1 / λ_m ≤ R_m`), proves for ALL `t : ℕ`, ALL `L ≥ 1`
     (`α = β = 1 / L`), `L_tot = ∑ hd, L_head hd`, and ALL tokens `i`:
     - **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + L_tot * B_a(t) + B_m(t)`**;
     - Dual ball-entry bound **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + L_tot * (1 / λ_a + ε_a) + (1 / λ_m + ε_m)`**
       whenever `R_a - 1 / λ_a ≤ ε_a * exp(t η_a λ_a)` and `R_m - 1 / λ_m ≤ ε_m * exp(t η_m λ_m)`;
     - Exact causal future-token isolation across ALL `H` heads and ALL `L` interleaved layers!

3. **Concrete Quantitative Witnesses (`muon_softcap_kl_mha_d27_witness`)**:
   - `V = 4, d = 2, c = 2, β = 3, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2`:
     `ceLoss_sc ≤ log 4 + 4`, `|Δ ceLoss_sc| ≤ 1 + e^{-1/2}`, `|Δ klDiv_β| ≤ 3 + 3 e^{-1/2}`;
   - `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, R_a = 4, λ_m = 1/4, R_m = 6, η_a = η_m = 1/2, t = 2`:
     **`‖h_4(2, i)‖ ≤ ‖h₀ i‖ + (2 + 2 e^{-1/2}) + (4 + 2 e^{-1/4})`** + future token `2` isolated!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` Soft-Capped `CE` & Temperature-Scaled `KL` Stability (`D24 × O28 × A27`) -/

section MuonSoftcapKLExp

/-- **D27 Theorem 1 (Exponential-Rate `Muon` Soft-Capped `CE` & Temperature-Scaled `KL` Stability)**:
Extends `O28.muon_softcap_and_temp_ce_stability` and `O28.muon_kl_div_stability` to rectangular
LM heads `W_lm ∈ ℝ^{V × d}` starting outside the `1 / λ` ball (`1 / λ ≤ R₀`). -/
theorem muon_softcap_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h c β : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hc : 0 < c) (hβ : 0 < β)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ceLoss p (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss p (fun j => logitSoftcap27 c (z t j)) -
      ceLoss p (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, |ceLoss p (fun j => β * z t j) -
      ceLoss p (fun j => β * z' t j)| ≤ 2 * β * ε_h * B t) ∧
    (∀ t : ℕ, |klDiv p (smaxVec (fun j => β * z t j)) -
      klDiv p (smaxVec (fun j => β * z' t j))| ≤ 2 * β * ε_h * B t) := by
  intro z z' B
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (B t) := fun t =>
    (muon_excess_spectral_exp_rate W_lm U_lm hη hlam hηlam hW0 hU hstep hR₀).2.1 t
  have hlogit : ∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h * B t := by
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
    have hsq_le : ((W_lm t).mulVec v j) ^ 2 ≤ (ε_h * B t) ^ 2 := by
      calc ((W_lm t).mulVec v j) ^ 2
          ≤ dotProduct ((W_lm t).mulVec v) ((W_lm t).mulVec v) := hsq_coord
        _ ≤ (B t) ^ 2 * dotProduct v v := (hspec t).2 v
        _ = (B t) ^ 2 * ‖h - h'‖ ^ 2 := by rw [hvv]
        _ ≤ (B t) ^ 2 * ε_h ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (sq_nonneg _)
        _ = (ε_h * B t) ^ 2 := by ring
    have hrhs_nn : 0 ≤ ε_h * B t := mul_nonneg (le_trans (norm_nonneg _) hdiff) (hspec t).1
    rw [hsub]
    have : |(W_lm t).mulVec v j| ^ 2 ≤ (ε_h * B t) ^ 2 := by simpa [sq_abs] using hsq_le
    nlinarith [abs_nonneg ((W_lm t).mulVec v j)]
  have hdecomp : ∀ (u : Fin V → ℝ),
      ceLoss p u = finEnt p + klDiv p (smaxVec u) := fun u =>
    (temp_ce_and_entropy_kl_decomp hV (β := 1) (δ := 0) (by norm_num) p u u
      hp_nn hp_sum (fun j => by simp)).1
  have hceβ : ∀ t : ℕ, |ceLoss p (fun j => β * z t j) - ceLoss p (fun j => β * z' t j)| ≤
      2 * β * ε_h * B t := fun t => by
    have h1 := (temp_ce_and_entropy_kl_decomp hV hβ p (z t) (z' t) hp_nn hp_sum (hlogit t)).2.2.2.2.2
    linarith [show 2 * β * (ε_h * B t) = 2 * β * ε_h * B t by ring]
  refine ⟨hspec, ?_, ?_, hceβ, ?_⟩
  · intro t
    exact (softcap_ce_bounds_and_lipschitz hV hc (z t) (z' t) p (hlogit t) hp_nn hp_sum).2.2.2.1
  · intro t
    have h1 := (softcap_ce_bounds_and_lipschitz hV hc (z t) (z' t) p (hlogit t) hp_nn hp_sum).2.2.2.2.2
    linarith [show 2 * (ε_h * B t) = 2 * ε_h * B t by ring]
  · intro t
    have hsub : klDiv p (smaxVec (fun j => β * z t j)) - klDiv p (smaxVec (fun j => β * z' t j)) =
        ceLoss p (fun j => β * z t j) - ceLoss p (fun j => β * z' t j) := by
      linarith [hdecomp (fun j => β * z t j), hdecomp (fun j => β * z' t j)]
    rw [hsub]; exact hceβ t

end MuonSoftcapKLExp

/-! ### 2. Dual-Ball `Muon` Full `MHA + MLP` Stack Exponential Entry Rate (`D24 × O28 × A27`) -/

section MuonFullMHAEntry

/-- **D27 Theorem 2 (Dual-Ball `Muon` Full `MHA + MLP` Stack Exponential Entry Rate)**:
Extends `O28.muon_full_mha_mlp_stack_bound` to initializations `1 / λ_a ≤ R_a`, `1 / λ_m ≤ R_m`
outside both absorbing balls via `D24.muon_excess_spectral_exp_rate`.
*(Note: uses square `d × d` `W_V, W_M` matching `fullMHABlockStack`, identical to `O27`/`O28`.)* -/
theorem muon_full_mha_mlp_dual_entry_bound {H T d L : ℕ}
    {ε η_a lam_a R_a η_m lam_m R_m : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_a : 0 < η_a) (hlam_a : 0 < lam_a) (hηlam_a : η_a * lam_a ≤ 1)
    (hη_m : 0 < η_m) (hlam_m : 0 < lam_m) (hηlam_m : η_m * lam_m ≤ 1)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_a) (hRa : 1 / lam_a ≤ R_a)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_a * lam_a) • W_V ℓ hd t + η_a • U_V ℓ hd t)
    (W_M U_M : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hWM0 : ∀ ℓ, SpecLe (W_M ℓ 0) R_m) (hRm : 1 / lam_m ≤ R_m)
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
    let B_a : ℕ → ℝ := fun t => 1 / lam_a + Real.exp (-((t : ℝ) * (η_a * lam_a))) * (R_a - 1 / lam_a)
    let B_m : ℕ → ℝ := fun t => 1 / lam_m + Real.exp (-((t : ℝ) * (η_m * lam_m))) * (R_m - 1 / lam_m)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * B_a t + B_m t) ∧
    (∀ t : ℕ, ∀ ε_a ε_m : ℝ, 0 < ε_a → 0 < ε_m →
      R_a - 1 / lam_a ≤ ε_a * Real.exp ((t : ℝ) * (η_a * lam_a)) →
      R_m - 1 / lam_m ≤ ε_m * Real.exp ((t : ℝ) * (η_m * lam_m)) →
      ∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * (1 / lam_a + ε_a) + (1 / lam_m + ε_m)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro L_tot V_step mlp_step h h' B_a B_m
  have hLtot_nn : 0 ≤ L_tot := Finset.sum_nonneg fun hd _ => hLh_nn hd
  have hspecV : ∀ t ℓ hd, SpecLe (W_V ℓ hd t) (B_a t) := fun t ℓ hd =>
    (muon_excess_spectral_exp_rate (W_V ℓ hd) (U_V ℓ hd) hη_a hlam_a hηlam_a
      (hWV0 ℓ hd) (hUV ℓ hd) (hstepV ℓ hd) hRa).2.1 t
  have hspecM : ∀ t ℓ, SpecLe (W_M ℓ t) (B_m t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_M ℓ) (U_M ℓ) hη_m hlam_m hηlam_m
      (hWM0 ℓ) (hUM ℓ) (hstepM ℓ) hRm).2.1 t
  have hBa_nn : ∀ t, 0 ≤ B_a t := fun t => by
    dsimp only [B_a]; have : 0 ≤ R_a - 1 / lam_a := by linarith
    positivity
  have hBm_nn : ∀ t, 0 ≤ B_m t := fun t => by
    dsimp only [B_m]; have : 0 ≤ R_m - 1 / lam_m := by linarith
    positivity
  have hV_bound : ∀ t ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u hd j‖ ≤ B_a t := by
    intro t ℓ u hd j hu
    calc ‖matToEuclLin (W_V ℓ hd t) (u j)‖
        ≤ B_a t * ‖u j‖ := specLe_norm_matToEuclLin (hspecV t ℓ hd) (u j)
      _ ≤ B_a t * 1 := mul_le_mul_of_nonneg_left (hu j).le (hBa_nn t)
      _ = B_a t := mul_one _
  have hM_bound : ∀ t ℓ u, ‖u‖ < 1 → ‖mlp_step t ℓ u‖ ≤ B_m t := by
    intro t ℓ u hu
    calc ‖matToEuclLin (W_M ℓ t) u‖
        ≤ B_m t * ‖u‖ := specLe_norm_matToEuclLin (hspecM t ℓ) u
      _ ≤ B_m t * 1 := mul_le_mul_of_nonneg_left hu.le (hBm_nn t)
      _ = B_m t := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V_step t ℓ u' hd j = V_step t ℓ u hd j := by
    intro t ℓ u u' i hu hd j hj; dsimp only [V_step]; rw [hu j hj]
  have hout : ∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + L_tot * B_a t + B_m t := fun t i =>
    (full_mha_mlp_stack_bound (H := H) (T := T) (d := d) (d_v := d) (L := L)
      (ε := ε) (B_v := B_a t) (B_mlp := B_m t)
      hε hL (z t) (V_step t) W_O L_head hLh_nn hWO (mlp_step t)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.1 i
  have hcancel : ∀ (t : ℕ) (r Δ ε₀ : ℝ), Δ ≤ ε₀ * Real.exp ((t : ℝ) * r) →
      Real.exp (-((t : ℝ) * r)) * Δ ≤ ε₀ := by
    intro t r Δ ε₀ hcond
    have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * r))).le
    have hc : Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r)) = ε₀ := by
      calc Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r))
          = ε₀ * (Real.exp (-((t : ℝ) * r)) * Real.exp ((t : ℝ) * r)) := by ring
        _ = ε₀ * Real.exp (-((t : ℝ) * r) + (t : ℝ) * r) := by rw [← Real.exp_add]
        _ = ε₀ := by simp
    linarith
  refine ⟨hout, fun t ε_a ε_m _ _ hca hcm i => ?_, fun t i hp j hj => ?_⟩
  · have h1 : B_a t ≤ 1 / lam_a + ε_a := by
      dsimp only [B_a]; linarith [hcancel t (η_a * lam_a) (R_a - 1 / lam_a) ε_a hca]
    have h2 : B_m t ≤ 1 / lam_m + ε_m := by
      dsimp only [B_m]; linarith [hcancel t (η_m * lam_m) (R_m - 1 / lam_m) ε_m hcm]
    have hm1 := mul_le_mul_of_nonneg_left h1 hLtot_nn
    linarith [hout t i]
  · exact (full_mha_mlp_stack_bound (H := H) (T := T) (d := d) (d_v := d) (L := L)
      (ε := ε) (B_v := B_a t) (B_mlp := B_m t)
      hε hL (z t) (V_step t) W_O L_head hLh_nn hWO (mlp_step t)
      (hV_bound t) (hM_bound t) (hz_causal t) (hV_causal t) h₀ h₀').2.2 L i hp j hj

end MuonFullMHAEntry

/-! ### 3. Concrete Quantitative Witnesses (`muon_softcap_kl_mha_d27_witness`) -/

section Witnesses

/-- **D27 Theorem 3 (Concrete Quantitative Witnesses)**:
1. `V = 4, d = 2, c = 2, β = 3, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2`:
   `ceLoss_sc ≤ log 4 + 4`, `|Δ ceLoss_sc| ≤ 1 + e^{-1/2}`, `|Δ klDiv_β| ≤ 3 + 3 e^{-1/2}`;
2. `H = 2, L = 4, L_head = (1/2, 1/2), λ_a = 1/2, R_a = 4, λ_m = 1/4, R_m = 6, η_a = η_m = 1/2, t = 2`:
   `‖h_4(2, i)‖ ≤ ‖h₀ i‖ + (2 + 2 e^{-1/2}) + (4 + 2 e^{-1/4})` + future token `2` isolated! -/
theorem muon_softcap_kl_mha_d27_witness :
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
     ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4 ∧
     |ceLoss p (fun j => logitSoftcap27 2 (z 2 j)) -
       ceLoss p (fun j => logitSoftcap27 2 (z' 2 j))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv p (smaxVec (fun j => 3 * z 2 j)) -
       klDiv p (smaxVec (fun j => 3 * z' 2 j))| ≤ 3 + 3 * Real.exp (-(1 / 2 : ℝ))) ∧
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
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     (∀ i : Fin 3,
       ‖fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + (2 + 2 * Real.exp (-(1 / 2 : ℝ))) + (4 + 2 * Real.exp (-(1 / 4 : ℝ)))) ∧
     (fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀' 4 0 =
       fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) h₀ 4 0)) := by
  refine ⟨?_, ?_⟩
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
    have hs := muon_softcap_kl_exp_stability (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4)
      (ε_h := 1 / 4) (c := 2) (β := 3)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (fun _ => hSpecW0) hstep
      (by norm_num) (by norm_num) p
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h h' hdiff
    exact ⟨(hs.2.1 2).trans_eq (by norm_num),
           (hs.2.2.1 2).trans_eq (by norm_num; ring),
           (hs.2.2.2.2 2).trans_eq (by norm_num; ring)⟩
  · intro e cA cM W_V W_M W_O V_step mlp_step z h₀ h₀'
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
    have hm := muon_full_mha_mlp_dual_entry_bound (H := 2) (T := 3) (d := 2) (L := 4)
      (ε := 1 / 4) (η_a := 1 / 2) (lam_a := 1 / 2) (R_a := 4)
      (η_m := 1 / 2) (lam_m := 1 / 4) (R_m := 6)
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
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHABlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) W_O (mlp_step 2) x 4 =
        fullMHABlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2) W_O (mlp_step 2) x 4 :=
      fun x => congrArg (fun α => fullMHABlockStack (1 / 4) α α (z 2) (V_step 2) W_O (mlp_step 2) x 4) h14.symm
    refine ⟨fun i => ?_, ?_⟩
    · rw [hst h₀]
      have htot : (∑ _hd : Fin 2, (1 / 2 : ℝ)) = 1 := by rw [Fin.sum_univ_two]; norm_num
      exact le_of_eq_of_le (by congr 1) ((hm.1 2 i).trans_eq (by rw [htot]; norm_num; ring))
    · rw [hst h₀', hst h₀]
      exact hm.2.2 2 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl

end Witnesses

end TheoryLab.NNSubRiemannian
