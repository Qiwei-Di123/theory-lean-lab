import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat

/-!
# D28 (`D24 × D27 × O29 × A28 × D15` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — 146th Lean file):
# Exponential-Rate `Muon` `Label-Smoothing` `CE`/`KL` Stability, Quintuple-Ball `Concat-MHA + SwiGLU` Entry Rate & Causal Soft-Cap Uniform Anti-Collapse Margin

Lifts Round-20 `O29` from inside the 5 `Muon` absorbing balls to arbitrary initializations
*outside* them (`1 / λ_* ≤ R_*`) via `D24.muon_excess_spectral_exp_rate`, while lifting `A28`'s
causal soft-cap anti-collapse cap to full training trajectories:

1. **Exponential-Rate `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap Stability (`muon_ls_kl_exp_stability`)**:
   - For ANY rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) starting outside `1 / λ_lm`
     (`1 / λ_lm ≤ R₀`), smoothing `α ∈ [0, 1]`, cap `c > 0`, simplex target `p`, hidden drift
     `‖h - h'‖ ≤ ε_h`, let `ps = smoothLabel α p`, `B t = 1 / λ_lm + exp(-(t η λ_lm)) * (R₀ - 1 / λ_lm)`:
     proves for ALL `t : ℕ` (vocab-independent):
     - `SpecLe (W_lm t) (B t)`
     - `|ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * B t`
     - `0 ≤ klDiv ps (smaxVec (z t))` and `|klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * B t`
     - `ceLoss ps (logitSoftcap27 c ∘ z t) ≤ Real.log V + 2 * c` and `|Δ ceLoss_sc ps| ≤ 2 * ε_h * B t`!

2. **Quintuple-Ball Rectangular `Muon` `Concat-MHA + SwiGLU` Exponential Entry Rate (`muon_concat_mha_swiglu_exp_entry_bound`)**:
   - For ANY rectangular `H, T, d, d_v, d_ff, L : ℕ` (`1 ≤ L`), when ALL 5 rectangular weight families
     (`W_O_cat`, `W_V`, `W_gate`, `W_up`, `W_down`) start outside `1 / λ_*` (`1 / λ_* ≤ R_*`):
     - `‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * √H * B_v t + B_d t * B_g t * B_u t` for ALL `t : ℕ, i : Fin T`;
     - Ball-entry bound **`‖h t L i‖ ≤ ‖h₀ i‖ + (1/λ_o + ε_o) * √H * (1/λ_v + ε_v) + (1/λ_d + ε_d) * (1/λ_g + ε_g) * (1/λ_u + ε_u)`**
       whenever `R_* - 1/λ_* ≤ ε_* * exp(t η_* λ_*)` for all 5 families;
     - Exact causal future-token zero isolation across all `H` heads and all `L` layers!

3. **Uniform-in-Time Causal Soft-Cap Anti-Collapse Margin (`causal_softcap_uniform_anti_collapse`)**:
   - For ANY trajectory `z : ℕ → Fin T → ℝ`, `c > 0`, `1 ≤ i.val`, `j ≤ i`, and ALL `t : ℕ`:
     **`causalSmax (logitSoftcap27 c ∘ z t) i j ≤ exp(2c)/(exp(2c) + i) < 1`** AND
     **`i / (exp(2c) + i) ≤ 1 - causalSmax (logitSoftcap27 c ∘ z t) i j`**!

4. **Concrete Quantitative Witnesses (`muon_ls_swiglu_d28_witness`)**:
   - `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2`:
     `|Δ ceLoss_smooth(2)| ≤ 1 + e^{-1/2}`, `|Δ klDiv_smooth(2)| ≤ 1 + e^{-1/2}`, `ceLoss_smooth_sc(2) ≤ log 4 + 4`;
   - `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3` (truly rectangular!), `L = 4`, all 5 matrices starting strictly
     outside their absorbing balls (`R_o = 2, R_v = 2√2, R_g = R_u = 2, R_d = 4`), `η_* = 1/2, t = 2`:
     explicit exponential-contraction bound + token `0` isolated under token-`2` mutation `(999, 999)`;
   - `T = 3, c = 1, i = 2, j = 2`, diverging logit trajectory `z t = ![0, 0, t + 100]`:
     weight `≤ e² / (e² + 2) < 1` and complementary mass `≥ 2 / (e² + 2)` for ALL `t : ℕ`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

private lemma exp_entry_cancel (t : ℕ) (r Δ ε₀ : ℝ)
    (hcond : Δ ≤ ε₀ * Real.exp ((t : ℝ) * r)) :
    Real.exp (-((t : ℝ) * r)) * Δ ≤ ε₀ := by
  have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * r))).le
  have hc : Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r)) = ε₀ := by
    calc Real.exp (-((t : ℝ) * r)) * (ε₀ * Real.exp ((t : ℝ) * r))
        = ε₀ * (Real.exp (-((t : ℝ) * r)) * Real.exp ((t : ℝ) * r)) := by ring
      _ = ε₀ * Real.exp (-((t : ℝ) * r) + (t : ℝ) * r) := by rw [← Real.exp_add]
      _ = ε₀ := by simp
  linarith

/-! ### 1. Exponential-Rate `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap Stability (`D24 × O29 × A28`) -/

section MuonLSKLExp

/-- **D28 Theorem 1 (Exponential-Rate `Muon` `Label-Smoothing` `CE`, `KL` & Soft-Cap Stability)**:
Extends `O29.muon_label_smoothing_ce_kl_stability` to rectangular LM heads `W_lm ∈ ℝ^{V × d}`
starting outside the `1 / λ_lm` absorbing ball (`1 / λ_lm ≤ R₀`). -/
theorem muon_ls_kl_exp_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * B t) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t) := by
  intro ps z z' B
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (B t) := fun t =>
    (muon_excess_spectral_exp_rate W_lm U_lm hη hlam hηlam hW0 hU hstep hR₀).2.1 t
  have hlogit : ∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h * B t := by
    intro t j
    have hsub : z t j - z' t j = (rectMatToEuclLin (W_lm t) (h - h')) j := by
      dsimp only [z, z', rectMatToEuclLin]
      change (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h) j -
          (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h') j =
        (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h - WithLp.equiv 2 (Fin d → ℝ) h') j
      rw [Matrix.mulVec_sub]; rfl
    have hcoord : |(rectMatToEuclLin (W_lm t) (h - h')) j| ≤ ‖rectMatToEuclLin (W_lm t) (h - h')‖ := by
      have := PiLp.norm_apply_le (rectMatToEuclLin (W_lm t) (h - h')) j
      simpa [Real.norm_eq_abs] using this
    rw [hsub]
    calc |(rectMatToEuclLin (W_lm t) (h - h')) j|
        ≤ ‖rectMatToEuclLin (W_lm t) (h - h')‖ := hcoord
      _ ≤ B t * ‖h - h'‖ := specLe_norm_rectMatToEuclLin (hspec t) (h - h')
      _ ≤ B t * ε_h := mul_le_mul_of_nonneg_left hdiff (hspec t).1
      _ = ε_h * B t := mul_comm _ _
  have hls0 := label_smoothing_ce_and_stability hV hα0 hα1 hc p (fun _ => 0) (fun _ => 0)
    hp_nn hp_sum (δ := 0) (fun _ => by simp)
  have hps_nn : ∀ i : Fin V, 0 ≤ ps i := hls0.1
  have hps_sum : ∑ i : Fin V, ps i = 1 := hls0.2.1
  have hce : ∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h * B t := fun t => by
    have h1 := (label_smoothing_ce_and_stability hV hα0 hα1 hc p (z t) (z' t)
      hp_nn hp_sum (hlogit t)).2.2.2.2.2.1
    linarith [show 2 * (ε_h * B t) = 2 * ε_h * B t by ring]
  have hdecomp : ∀ u : Fin V → ℝ, ceLoss ps u = finEnt ps + klDiv ps (smaxVec u) := fun u =>
    (temp_ce_and_entropy_kl_decomp hV (β := 1) (δ := 0) (by norm_num) ps u u
      hps_nn hps_sum (fun _ => by simp)).1
  have hgibbs : ∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t)) := fun t =>
    (label_smoothing_ce_and_stability hV hα0 hα1 hc p (z t) (z' t)
      hp_nn hp_sum (hlogit t)).2.2.2.2.1
  have hkl : ∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h * B t :=
    fun t => by
      have hsub : klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t)) =
          ceLoss ps (z t) - ceLoss ps (z' t) := by linarith [hdecomp (z t), hdecomp (z' t)]
      rw [hsub]; exact hce t
  have hsc_cap : ∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c :=
    fun t => (label_smoothing_ce_and_stability hV hα0 hα1 hc p (z t) (z' t)
      hp_nn hp_sum (hlogit t)).2.2.2.2.2.2
  have hsc_lip : ∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h * B t := fun t => by
    have h1 := (softcap_ce_bounds_and_lipschitz hV hc (z t) (z' t) ps (hlogit t)
      hps_nn hps_sum).2.2.2.2.2
    linarith [show 2 * (ε_h * B t) = 2 * ε_h * B t by ring]
  exact ⟨hspec, hce, hgibbs, hkl, hsc_cap, hsc_lip⟩

end MuonLSKLExp

/-! ### 2. Quintuple-Ball Rectangular `Muon` `Concat-MHA + SwiGLU` Exponential Entry Rate (`D24 × O29 × A28`) -/

section MuonConcatSwiGLUExp

/-- **D28 Theorem 2 (Quintuple-Ball Rectangular `Muon` `Concat-MHA + SwiGLU` Exponential Entry Rate)**:
Extends `O29.muon_concat_mha_swiglu_stack_bound` to initializations outside all 5 absorbing balls
(`1 / λ_* ≤ R_*`) with zero square-matrix assumption. -/
theorem muon_concat_mha_swiglu_exp_entry_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (hη_o : 0 < η_o) (hlam_o : 0 < lam_o) (hηlam_o : η_o * lam_o ≤ 1)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (W_O_cat U_O_cat : ℕ → ℕ → Matrix (Fin d) (Fin H × Fin d_v) ℝ)
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : 1 / lam_o ≤ R_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V U_V : ℕ → Fin H → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hd, SpecLe (W_V ℓ hd 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hd t, SpecLe (U_V ℓ hd t) 1)
    (hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - η_v * lam_v) • W_V ℓ hd t + η_v • U_V ℓ hd t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : 1 / lam_g ≤ R_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : 1 / lam_u ≤ R_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : 1 / lam_d ≤ R_d)
    (hUd : ∀ ℓ t, SpecLe (U_down ℓ t) 1)
    (hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - η_d * lam_d) • W_down ℓ t + η_d • U_down ℓ t)
    (z : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin H → Fin T → ℝ)
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hd j => rectMatToEuclLin (W_V ℓ hd t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (V_step t) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (∀ t i, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
    (∀ t : ℕ, ∀ ε_o ε_v ε_g ε_u ε_d : ℝ,
      0 < ε_o → 0 < ε_v → 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_o - 1 / lam_o ≤ ε_o * Real.exp ((t : ℝ) * (η_o * lam_o)) →
      R_v - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      R_g - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) +
          (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro α V_step WO_step mlp_step h h' B_o B_v B_g B_u B_d
  have hso : ∀ t ℓ, SpecLe (W_O_cat ℓ t) (B_o t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_O_cat ℓ) (U_O_cat ℓ) hη_o hlam_o hηlam_o
      (hWO0 ℓ) (hUO ℓ) (hstepO ℓ) hRo).2.1 t
  have hsv : ∀ t ℓ hd, SpecLe (W_V ℓ hd t) (B_v t) := fun t ℓ hd =>
    (muon_excess_spectral_exp_rate (W_V ℓ hd) (U_V ℓ hd) hη_v hlam_v hηlam_v
      (hWV0 ℓ hd) (hUV ℓ hd) (hstepV ℓ hd) hRv).2.1 t
  have hsg : ∀ t ℓ, SpecLe (W_gate ℓ t) (B_g t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_gate ℓ) (U_gate ℓ) hη_g hlam_g hηlam_g
      (hWg0 ℓ) (hUg ℓ) (hstepG ℓ) hRg).2.1 t
  have hsu : ∀ t ℓ, SpecLe (W_up ℓ t) (B_u t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_up ℓ) (U_up ℓ) hη_u hlam_u hηlam_u
      (hWu0 ℓ) (hUu ℓ) (hstepU ℓ) hRu).2.1 t
  have hsd : ∀ t ℓ, SpecLe (W_down ℓ t) (B_d t) := fun t ℓ =>
    (muon_excess_spectral_exp_rate (W_down ℓ) (U_down ℓ) hη_d hlam_d hηlam_d
      (hWd0 ℓ) (hUd ℓ) (hstepD ℓ) hRd).2.1 t
  have hBo_nn : ∀ t, 0 ≤ B_o t := fun t => by
    dsimp only [B_o]; exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hBv_nn : ∀ t, 0 ≤ B_v t := fun t => by
    dsimp only [B_v]; exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hBg_nn : ∀ t, 0 ≤ B_g t := fun t => by
    dsimp only [B_g]; exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hBu_nn : ∀ t, 0 ≤ B_u t := fun t => by
    dsimp only [B_u]; exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hBd_nn : ∀ t, 0 ≤ B_d t := fun t => by
    dsimp only [B_d]; exact add_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hV_bound : ∀ t ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u hd j‖ ≤ B_v t := by
    intro t ℓ u hd j hu
    calc ‖rectMatToEuclLin (W_V ℓ hd t) (u j)‖
        ≤ B_v t * ‖u j‖ := specLe_norm_rectMatToEuclLin (hsv t ℓ hd) (u j)
      _ ≤ B_v t * 1 := mul_le_mul_of_nonneg_left (hu j).le (hBv_nn t)
      _ = B_v t := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V_step t ℓ u' hd j = V_step t ℓ u hd j := by
    intro t ℓ u u' i hu hd j hj; dsimp only [V_step]; rw [hu j hj]
  have hstack : ∀ t,
      (∀ i : Fin T, ‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * Real.sqrt (H : ℝ) * B_v t + B_d t * B_g t * B_u t) ∧
      (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) :=
    fun t => full_mha_concat_swiglu_stack_bound (H := H) (T := T) (d := d) (d_v := d_v)
      (d_ff := d_ff) (L := L) (ε := ε)
      (L_tot_cat := B_o t) (B_v := B_v t) (G := B_g t) (U := B_u t) (D := B_d t)
      hε hL (hBo_nn t) (hBv_nn t) (hBg_nn t) (hBu_nn t) (hBd_nn t)
      (z t) (V_step t) (WO_step t)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hso t ℓ) u)
      (fun ℓ => rectMatToEuclLin (W_gate ℓ t))
      (fun ℓ => rectMatToEuclLin (W_up ℓ t))
      (fun ℓ => rectMatToEuclLin (W_down ℓ t))
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hsg t ℓ) u)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hsu t ℓ) u)
      (fun ℓ w => specLe_norm_rectMatToEuclLin (hsd t ℓ) w)
      (hV_bound t) (hz_causal t) (hV_causal t) h₀ h₀'
  refine ⟨fun t i => (hstack t).1 i,
    fun t ε_o ε_v ε_g ε_u ε_d _ _ _ _ _ hco hcv hcg hcu hcd i => ?_,
    fun t i hp j hj => (hstack t).2 L i hp j hj⟩
  have h1 : B_o t ≤ 1 / lam_o + ε_o := by
    dsimp only [B_o]; linarith [exp_entry_cancel t (η_o * lam_o) (R_o - 1 / lam_o) ε_o hco]
  have h2 : B_v t ≤ 1 / lam_v + ε_v := by
    dsimp only [B_v]; linarith [exp_entry_cancel t (η_v * lam_v) (R_v - 1 / lam_v) ε_v hcv]
  have h3 : B_g t ≤ 1 / lam_g + ε_g := by
    dsimp only [B_g]; linarith [exp_entry_cancel t (η_g * lam_g) (R_g - 1 / lam_g) ε_g hcg]
  have h4 : B_u t ≤ 1 / lam_u + ε_u := by
    dsimp only [B_u]; linarith [exp_entry_cancel t (η_u * lam_u) (R_u - 1 / lam_u) ε_u hcu]
  have h5 : B_d t ≤ 1 / lam_d + ε_d := by
    dsimp only [B_d]; linarith [exp_entry_cancel t (η_d * lam_d) (R_d - 1 / lam_d) ε_d hcd]
  have hterm1 : B_o t * Real.sqrt (H : ℝ) * B_v t ≤
      (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) := by
    have ha : B_o t * Real.sqrt (H : ℝ) ≤ (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    exact mul_le_mul ha h2 (hBv_nn t) (mul_nonneg (le_trans (hBo_nn t) h1) (Real.sqrt_nonneg _))
  have hterm2 : B_d t * B_g t * B_u t ≤
      (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) := by
    have hb : B_d t * B_g t ≤ (1 / lam_d + ε_d) * (1 / lam_g + ε_g) :=
      mul_le_mul h5 h3 (hBg_nn t) (le_trans (hBd_nn t) h5)
    exact mul_le_mul hb h4 (hBu_nn t)
      (mul_nonneg (le_trans (hBd_nn t) h5) (le_trans (hBg_nn t) h3))
  linarith [(hstack t).1 i]

end MuonConcatSwiGLUExp

/-! ### 3. Uniform-in-Time Causal Soft-Cap Anti-Collapse Margin (`A28`) -/

section CausalSoftcapUniform

/-- **D28 Theorem 3 (Uniform-in-Time Causal Soft-Cap Anti-Collapse Margin)**:
Along ANY logit trajectory `z : ℕ → Fin T → ℝ`, Gemma-2 soft-capping uniformly bounds every
causal attention weight strictly below `1` and preserves complementary mass `≥ i / (e^{2c} + i)`. -/
theorem causal_softcap_uniform_anti_collapse {T : ℕ} {c : ℝ} (hc : 0 < c)
    (z : ℕ → Fin T → ℝ) (i j : Fin T) (hi : 1 ≤ i.val) (hj : j ≤ i) :
    ∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 c (z t k)) i j ≤
        Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) ∧
      Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) < 1 ∧
      (i.val : ℝ) / (Real.exp (2 * c) + (i.val : ℝ)) ≤
        1 - causalSmax (fun k => logitSoftcap27 c (z t k)) i j := by
  intro t
  have hcap := causal_softcap_max_weight_cap hc (z t) i j hi hj
  have hden : 0 < Real.exp (2 * c) + (i.val : ℝ) := by positivity
  have hcomp : (i.val : ℝ) / (Real.exp (2 * c) + (i.val : ℝ)) =
      1 - Real.exp (2 * c) / (Real.exp (2 * c) + (i.val : ℝ)) := by
    field_simp [hden.ne']; ring
  exact ⟨hcap.1, hcap.2, by linarith [hcap.1, hcomp]⟩

end CausalSoftcapUniform

/-! ### 4. Concrete Quantitative Witnesses (`muon_ls_swiglu_d28_witness`) -/

section Witnesses

/-- **D28 Theorem 4 (Concrete Quantitative Witnesses — 146th Lean File!)**:
1. `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, R₀ = 4, η = 1/2, ε_h = 1/4, t = 2`:
   `|Δ ceLoss_smooth(2)| ≤ 1 + e^{-1/2}`, `|Δ klDiv_smooth(2)| ≤ 1 + e^{-1/2}`, `ceLoss_smooth_sc(2) ≤ log 4 + 4`;
2. `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular matrices starting strictly
   outside their absorbing balls (`R_o = 2, R_v = 2√2, R_g = R_u = 2, R_d = 4`), `η_* = 1/2, t = 2`:
   explicit contraction bound + token `0` isolated under token-`2` mutation `(999, 999)`;
3. `T = 3, c = 1, i = 2, j = 2`, diverging logits `z t = ![0, 0, t + 100]`:
   weight `≤ e² / (e² + 2) < 1` and complementary mass `≥ 2 / (e² + 2)` for ALL `t : ℕ`! -/
theorem muon_ls_swiglu_d28_witness :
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
     |ceLoss ps (z 2) - ceLoss ps (z' 2)| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     |klDiv ps (smaxVec (z 2)) - klDiv ps (smaxVec (z' 2))| ≤ 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ceLoss ps (fun j => logitSoftcap27 2 (z 2 j)) ≤ Real.log 4 + 4) ∧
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
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bv : ℝ := Real.sqrt 2 * (1 + Real.exp (-(1 / Real.sqrt 2)))
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + B1 * Real.sqrt 2 * Bv + Bd * B1 * B1) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) h₀ 4 0) ∧
    (∀ t : ℕ,
      causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2 ≤
        Real.exp 2 / (Real.exp 2 + 2) ∧
      2 / (Real.exp 2 + 2) ≤
        1 - causalSmax (fun k => logitSoftcap27 1 ((![0, 0, (t : ℝ) + 100] : Fin 3 → ℝ) k)) 2 2) := by
  refine ⟨?_, ?_, ?_⟩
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
    have hd := muon_ls_kl_exp_stability (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε_h := 1 / 4) (α := 1 / 4) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (fun _ => hSpecW0) hstep
      (by norm_num) (by norm_num) (by norm_num) ![0, 0, 0, 1]
      (fun i => by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_four]; simp) h h' hdiff
    have hB : 2 * (1 / 4 : ℝ) * (1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / 2)))) *
        (4 - 1 / (1 / 2 : ℝ))) = 1 + Real.exp (-(1 / 2 : ℝ)) := by norm_num; ring
    exact ⟨(hd.2.1 2).trans_eq hB, (hd.2.2.2.1 2).trans_eq hB, (hd.2.2.2.2.1 2).trans_eq (by norm_num)⟩
  · intro e W_O0 W_gu0 W_d0 c1 cD rV cV W_O_cat W_V W_gate W_up W_down
      V_step WO_step mlp_step z h₀ h₀' B1 Bv Bd
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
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
    have hd := muon_concat_mha_swiglu_exp_entry_bound (H := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (ε := 1 / 4)
      (η_o := 1 / 2) (lam_o := 1) (R_o := 2)
      (η_v := 1 / 2) (lam_v := 1 / Real.sqrt 2) (R_v := 2 * Real.sqrt 2)
      (η_g := 1 / 2) (lam_g := 1) (R_g := 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u := 2)
      (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 4)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) hηlam_v
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_O_cat (fun _ _ => W_O0) hWO0 (by norm_num) (fun _ _ => hSpecWO0) hstepO
      W_V (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) hWV0
      (by field_simp [hsq2_pos.ne']; linarith) (fun _ _ _ => hSpecI) hstepV
      W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => W_d0)
      hWg0 (by norm_num) (fun _ _ => hSpecWgu0) hstepG
      hWu0 (by norm_num) (fun _ _ => hSpecWgu0) hstepU
      hWd0 (by norm_num) (fun _ _ => hSpecWd0) hstepD
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (V_step 2) (WO_step 2) (mlp_step 2) x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (V_step 2)
          (WO_step 2) (mlp_step 2) x 4 :=
      fun x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α (z 2) (V_step 2)
        (WO_step 2) (mlp_step 2) x 4) h14.symm
    have hBo : 1 / (1 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * 1))) * (2 - 1 / 1) = B1 := by
      dsimp only [B1]; norm_num
    have hBv : 1 / (1 / Real.sqrt 2) +
        Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / Real.sqrt 2)))) * (2 * Real.sqrt 2 - 1 / (1 / Real.sqrt 2)) = Bv := by
      dsimp only [Bv]; push_cast
      rw [show 1 / (1 / Real.sqrt 2) = Real.sqrt 2 by field_simp [hsq2_pos.ne']]
      rw [show -((2 : ℝ) * (1 / 2 * (1 / Real.sqrt 2))) = -(1 / Real.sqrt 2) by ring]
      ring
    have hBd : 1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / 2)))) * (4 - 1 / (1 / 2)) = Bd := by
      dsimp only [Bd]; norm_num; ring
    refine ⟨fun i => ?_, ?_⟩
    · rw [hst h₀]
      have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
      have h1 := hd.1 2 i
      exact le_of_eq_of_le (by congr 1) (h1.trans_eq (by dsimp only; rw [hBo, hBv, hBd, hcast]))
    · rw [hst h₀', hst h₀]
      exact hd.2.2 2 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl
  · intro t
    have hc := causal_softcap_uniform_anti_collapse (T := 3) (c := 1) (by norm_num)
      (fun s => ![0, 0, (s : ℝ) + 100]) 2 2 (by decide) le_rfl t
    norm_num at hc
    exact ⟨hc.1, hc.2.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
