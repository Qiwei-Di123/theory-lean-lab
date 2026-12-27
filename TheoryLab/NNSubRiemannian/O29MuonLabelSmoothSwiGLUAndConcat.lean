import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O28MuonSoftcapTempKLAndMHAStack

/-!
# O29 (`O25 × O27 × O28 × A28 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — 145th Lean file):
# `Muon`-Trained `Label-Smoothing` `CE`/`KL` Stability, `SwiGLU` Triple-Spectral-Ball Bound & `Concat-MHA + SwiGLU` Full Stack

Couples Round-20 opener `A28` (`smoothLabel`, `label_smoothing_ce_and_stability`,
`swigluFFN`, `swiglu_ffn_dim_free_bound`, `full_mha_concat_swiglu_stack_bound`) with
`O25.muon_multistep_spectral_envelope`, `O28` (`muon_softcap_and_temp_ce_stability`,
`muon_kl_div_stability`), and `E08.SpecLe` — using fully **rectangular** linear maps
`rectMatToEuclLin` so no square-matrix restriction is needed anywhere:

1. **`Muon` `Label-Smoothing` `CE` & `KL` LM-Head Stability (`muon_label_smoothing_ce_kl_stability`)**:
   - For ANY rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside `1 / λ_lm`,
     smoothing `α ∈ [0, 1]`, cap `c > 0`, simplex target `p`, and hidden drift `‖h - h'‖ ≤ ε_h`:
     proves for ALL `t : ℕ` (all vocab-independent):
     - `SpecLe (W_lm t) (1 / λ_lm)` and `|z t j - z' t j| ≤ ε_h / λ_lm`;
     - `|ceLoss (smoothLabel α p) (z t) - ceLoss (smoothLabel α p) (z' t)| ≤ 2 * ε_h / λ_lm`;
     - `0 ≤ klDiv (smoothLabel α p) (smaxVec (z t))` and
       `|klDiv (smoothLabel α p) (smaxVec (z t)) - klDiv (smoothLabel α p) (smaxVec (z' t))| ≤ 2 * ε_h / λ_lm`;
     - `ceLoss (smoothLabel α p) (logitSoftcap27 c ∘ z t) ≤ Real.log V + 2 * c` and
       `|Δ ceLoss_sc| ≤ 2 * ε_h / λ_lm`!

2. **`Muon`-Trained `SwiGLU` FFN Triple-Spectral-Ball Bound (`muon_swiglu_triple_ball_bound`)**:
   - For ANY rectangular `d, d_ff : ℕ`, `W_gate, W_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ`,
     `W_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ` following `Muon` updates in `1/λ_g, 1/λ_u, 1/λ_d`:
     proves for ALL `t : ℕ` and ALL `u : EuclideanSpace ℝ (Fin d)`:
     **`‖swigluFFN (W_gate t) (W_up t) (W_down t) u‖ ≤ (1 / (λ_d * λ_g * λ_u)) * ‖u‖²`**
     (completely free of `√d_ff`!).

3. **`Muon`-Trained `Concat-MHA + SwiGLU` Full Causal Stack (`muon_concat_mha_swiglu_stack_bound`)**:
   - Couples `O25.muon_multistep_spectral_envelope` across ALL 5 rectangular weight families
     (`W_O_cat`, `W_V`, `W_gate`, `W_up`, `W_down` — zero square-matrix assumption!) with
     `A28.full_mha_concat_swiglu_stack_bound`: proves for ALL `t : ℕ`, ALL `L ≥ 1` (`α = β = 1 / L`),
     and ALL tokens `i`:
     **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + √H / (λ_o * λ_v) + 1 / (λ_d * λ_g * λ_u)`**
     plus exact future-token zero isolation across all `H` heads and all `L` layers!

4. **Concrete Quantitative Witnesses (`muon_ls_swiglu_concat_o29_witness`)**:
   - `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, ε_h = 1/4`:
     `|Δ ceLoss_smooth| ≤ 1`, `|Δ klDiv_smooth| ≤ 1`, `ceLoss_smooth_sc ≤ log 4 + 4` for ALL `t`;
   - `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3` (truly rectangular!), `L = 4`,
     `λ_o = 1, λ_v = 1/√2, λ_g = λ_u = 1, λ_d = 1/2`:
     **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`** for ALL `t : ℕ` + token `0` isolated under token-`2` mutation `(999, 999)`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### Rectangular Matrix Linear Map Helper (`E08.SpecLe` → Operator Norm) -/

section RectMatrixOp

/-- Linear map `EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m` induced by a rectangular matrix `M`. -/
noncomputable def rectMatToEuclLin {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ m :=
  let em := (WithLp.equiv 2 (m → ℝ)).symm
  let en := WithLp.equiv 2 (n → ℝ)
  { toFun := fun u => em (M.mulVec (en u))
    map_add' := fun u v => by ext i; simp [em, en, Matrix.mulVec_add]
    map_smul' := fun r u => by ext i; simp [em, en, Matrix.mulVec_smul] }

/-- `E08.SpecLe M c` implies the Euclidean operator norm bound `‖rectMatToEuclLin M u‖ ≤ c * ‖u‖`
for ANY finite index types `m, n` (fully rectangular). -/
lemma specLe_norm_rectMatToEuclLin {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c : ℝ} (hM : SpecLe M c) (u : EuclideanSpace ℝ n) :
    ‖rectMatToEuclLin M u‖ ≤ c * ‖u‖ := by
  set v : n → ℝ := WithLp.equiv 2 (n → ℝ) u
  have hlhs : ‖rectMatToEuclLin M u‖ ^ 2 = dotProduct (M.mulVec v) (M.mulVec v) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [rectMatToEuclLin, v, dotProduct, sq]
  have hrhs : ‖u‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, sq]
  have hsq : ‖rectMatToEuclLin M u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
    rw [hlhs, mul_pow, hrhs]
    exact hM.2 v
  have hc_nn : 0 ≤ c := hM.1
  nlinarith [norm_nonneg (rectMatToEuclLin M u), mul_nonneg hc_nn (norm_nonneg u)]

end RectMatrixOp

/-! ### 1. `Muon` `Label-Smoothing` `CE` & `KL` LM-Head Stability (`A28 × O28`) -/

section MuonLabelSmoothing

/-- **O29 Theorem 1 (`Muon` `Label-Smoothing` `CE` & `KL` LM-Head Stability)**:
Combines `A28.label_smoothing_ce_and_stability` with `O28.muon_softcap_and_temp_ce_stability`
and `O28.muon_kl_div_stability` for any rectangular `V × d` LM head (`V ≥ 1`, `α ∈ [0, 1]`). -/
theorem muon_label_smoothing_ce_kl_stability {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ ε_h α c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hc : 0 < c)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h h' : EuclideanSpace ℝ (Fin d)) (hdiff : ‖h - h'‖ ≤ ε_h) :
    let ps := smoothLabel α p
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let z' : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h')
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j - z' t j| ≤ ε_h / lam) ∧
    (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, 0 ≤ klDiv ps (smaxVec (z t))) ∧
    (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 2 * ε_h / lam) ∧
    (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 c (z t j)) ≤ Real.log (V : ℝ) + 2 * c) ∧
    (∀ t : ℕ, |ceLoss ps (fun j => logitSoftcap27 c (z t j)) -
      ceLoss ps (fun j => logitSoftcap27 c (z' t j))| ≤ 2 * ε_h / lam) := by
  intro ps z z'
  have hls := label_smoothing_ce_and_stability hV hα0 hα1 hc p (fun _ => 0) (fun _ => 0)
    hp_nn hp_sum (δ := 0) (fun _ => by simp)
  have hps_nn : ∀ i : Fin V, 0 ≤ ps i := hls.1
  have hps_sum : ∑ i : Fin V, ps i = 1 := hls.2.1
  have hce := ce_loss_muon_logit_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    ps hps_nn hps_sum h h' hdiff
  have hsc := muon_softcap_and_temp_ce_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    hc (β := 1) (by norm_num) ps hps_nn hps_sum h h' hdiff
  have hkl := muon_kl_div_stability hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep
    (β := 1) (by norm_num) ps hps_nn hps_sum h h' hdiff
  refine ⟨hce.1, hce.2.1, hce.2.2, ?_, ?_, hsc.2.2.1, hsc.2.2.2.1⟩
  · intro t; simpa only [one_mul] using hkl.1 t
  · intro t; simpa only [one_mul, mul_one] using hkl.2 t

end MuonLabelSmoothing

/-! ### 2. `Muon`-Trained `SwiGLU` FFN Triple-Spectral-Ball Bound (`A28 × O25 × E08`) -/

section MuonSwiGLU

/-- **O29 Theorem 2 (`Muon`-Trained `SwiGLU` FFN Triple-Spectral-Ball Bound)**:
For ANY rectangular `d, d_ff : ℕ`, if `W_gate, W_up, W_down` follow `Muon` updates inside
`1/λ_g, 1/λ_u, 1/λ_d`, then for ALL `t : ℕ` and ALL `u`,
`‖swigluFFN (W_gate t) (W_up t) (W_down t) u‖ ≤ (1 / (λ_d * λ_g * λ_u)) * ‖u‖²`
with zero `√d_ff` dependence. -/
theorem muon_swiglu_triple_ball_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t) :
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ, ∀ u : EuclideanSpace ℝ (Fin d),
      ‖swigluFFN (rectMatToEuclLin (W_gate t)) (rectMatToEuclLin (W_up t))
        (rectMatToEuclLin (W_down t)) u‖ ≤ (1 / (lam_d * lam_g * lam_u)) * ‖u‖ ^ 2) := by
  have hsg : ∀ t, SpecLe (W_gate t) (1 / lam_g) :=
    (muon_multistep_spectral_envelope W_gate U_gate hη_g hlam_g hηlam_g hWg0 hUg hstepG).2 hRg
  have hsu : ∀ t, SpecLe (W_up t) (1 / lam_u) :=
    (muon_multistep_spectral_envelope W_up U_up hη_u hlam_u hηlam_u hWu0 hUu hstepU).2 hRu
  have hsd : ∀ t, SpecLe (W_down t) (1 / lam_d) :=
    (muon_multistep_spectral_envelope W_down U_down hη_d hlam_d hηlam_d hWd0 hUd hstepD).2 hRd
  refine ⟨fun t => ⟨hsg t, hsu t, hsd t⟩, fun t u => ?_⟩
  have hb := (swiglu_ffn_dim_free_bound
    (rectMatToEuclLin (W_gate t)) (rectMatToEuclLin (W_up t)) (rectMatToEuclLin (W_down t))
    (G := 1 / lam_g) (U := 1 / lam_u) (D := 1 / lam_d)
    (by positivity) (by positivity) (by positivity)
    (specLe_norm_rectMatToEuclLin (hsg t))
    (specLe_norm_rectMatToEuclLin (hsu t))
    (specLe_norm_rectMatToEuclLin (hsd t))).2.2 u
  exact hb.trans_eq (by field_simp [hlam_d.ne', hlam_g.ne', hlam_u.ne'])

end MuonSwiGLU

/-! ### 3. `Muon`-Trained `Concat-MHA + SwiGLU` Full Causal Stack (`A28 × O25 × O28 × E08`) -/

section MuonConcatMHASwiGLU

/-- **O29 Theorem 3 (`Muon`-Trained `Concat-MHA + SwiGLU` Full Causal Stack)**:
Couples `O25.muon_multistep_spectral_envelope` across ALL 5 rectangular weight families
(`W_O_cat`, `W_V`, `W_gate`, `W_up`, `W_down` — zero square-matrix assumption!) directly with
`A28.full_mha_concat_swiglu_stack_bound`. -/
theorem muon_concat_mha_swiglu_stack_bound {H T d d_v d_ff L : ℕ}
    {ε η_o lam_o R_o η_v lam_v R_v η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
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
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hd, SpecLe (W_V ℓ hd t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro α V_step WO_step mlp_step h h'
  have hso : ∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_O_cat ℓ) (U_O_cat ℓ) hη_o hlam_o hηlam_o
      (hWO0 ℓ) (hUO ℓ) (hstepO ℓ)).2 hRo t
  have hsv : ∀ t ℓ hd, SpecLe (W_V ℓ hd t) (1 / lam_v) := fun t ℓ hd =>
    (muon_multistep_spectral_envelope (W_V ℓ hd) (U_V ℓ hd) hη_v hlam_v hηlam_v
      (hWV0 ℓ hd) (hUV ℓ hd) (hstepV ℓ hd)).2 hRv t
  have hsg : ∀ t ℓ, SpecLe (W_gate ℓ t) (1 / lam_g) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_gate ℓ) (U_gate ℓ) hη_g hlam_g hηlam_g
      (hWg0 ℓ) (hUg ℓ) (hstepG ℓ)).2 hRg t
  have hsu : ∀ t ℓ, SpecLe (W_up ℓ t) (1 / lam_u) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_up ℓ) (U_up ℓ) hη_u hlam_u hηlam_u
      (hWu0 ℓ) (hUu ℓ) (hstepU ℓ)).2 hRu t
  have hsd : ∀ t ℓ, SpecLe (W_down ℓ t) (1 / lam_d) := fun t ℓ =>
    (muon_multistep_spectral_envelope (W_down ℓ) (U_down ℓ) hη_d hlam_d hηlam_d
      (hWd0 ℓ) (hUd ℓ) (hstepD ℓ)).2 hRd t
  have hV_bound : ∀ t ℓ u hd j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V_step t ℓ u hd j‖ ≤ 1 / lam_v := by
    intro t ℓ u hd j hu
    calc ‖rectMatToEuclLin (W_V ℓ hd t) (u j)‖
        ≤ (1 / lam_v) * ‖u j‖ := specLe_norm_rectMatToEuclLin (hsv t ℓ hd) (u j)
      _ ≤ (1 / lam_v) * 1 := mul_le_mul_of_nonneg_left (hu j).le (by positivity)
      _ = 1 / lam_v := mul_one _
  have hV_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → V_step t ℓ u' hd j = V_step t ℓ u hd j := by
    intro t ℓ u u' i hu hd j hj; dsimp only [V_step]; rw [hu j hj]
  have hstack : ∀ t,
      (∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o) * Real.sqrt (H : ℝ) * (1 / lam_v) +
          (1 / lam_d) * (1 / lam_g) * (1 / lam_u)) ∧
      (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) :=
    fun t => full_mha_concat_swiglu_stack_bound (H := H) (T := T) (d := d) (d_v := d_v)
      (d_ff := d_ff) (L := L) (ε := ε) (L_tot_cat := 1 / lam_o) (B_v := 1 / lam_v)
      (G := 1 / lam_g) (U := 1 / lam_u) (D := 1 / lam_d)
      hε hL (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (z t) (V_step t) (WO_step t)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hso t ℓ) u)
      (fun ℓ => rectMatToEuclLin (W_gate ℓ t))
      (fun ℓ => rectMatToEuclLin (W_up ℓ t))
      (fun ℓ => rectMatToEuclLin (W_down ℓ t))
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hsg t ℓ) u)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hsu t ℓ) u)
      (fun ℓ w => specLe_norm_rectMatToEuclLin (hsd t ℓ) w)
      (hV_bound t) (hz_causal t) (hV_causal t) h₀ h₀'
  refine ⟨fun t ℓ => ⟨hso t ℓ, hsv t ℓ, hsg t ℓ, hsu t ℓ, hsd t ℓ⟩, ?_, ?_⟩
  · intro t i
    exact ((hstack t).1 i).trans_eq (by
      field_simp [hlam_o.ne', hlam_v.ne', hlam_d.ne', hlam_g.ne', hlam_u.ne'])
  · intro t i hp j hj
    exact (hstack t).2 L i hp j hj

end MuonConcatMHASwiGLU

/-! ### 4. Concrete Quantitative Witnesses (`muon_ls_swiglu_concat_o29_witness`) -/

section Witnesses

/-- **O29 Theorem 4 (Concrete Quantitative Witnesses — 145th Lean File!)**:
1. `V = 4, d = 2, α = 1/4, c = 2, λ_lm = 1/2, ε_h = 1/4`:
   `|Δ ceLoss_smooth| ≤ 1`, `|Δ klDiv_smooth| ≤ 1`, and `ceLoss_smooth_sc ≤ log 4 + 4` for ALL `t`;
2. `H = 2, T = 3, d = 2, d_v = 2, d_ff = 3` (truly rectangular `SwiGLU`!), `L = 4`,
   `λ_o = 1, λ_v = 1/√2, λ_g = λ_u = 1, λ_d = 1/2`:
   **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`** for ALL `t : ℕ` + token `0` isolated under token-`2` mutation `(999, 999)`! -/
theorem muon_ls_swiglu_concat_o29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let ps := smoothLabel (1 / 4) p
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 4, 0]
     let h' : EuclideanSpace ℝ (Fin 2) := e ![0, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z' : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h')
     (∀ t : ℕ, |ceLoss ps (z t) - ceLoss ps (z' t)| ≤ 1) ∧
     (∀ t : ℕ, |klDiv ps (smaxVec (z t)) - klDiv ps (smaxVec (z' t))| ≤ 1) ∧
     (∀ t : ℕ, ceLoss ps (fun j => logitSoftcap27 2 (z t j)) ≤ Real.log 4 + 4)) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_O0 : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ :=
       fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ :=
       fun i j => if i.val = j.val then 2 else 0
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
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
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) h₀ 4 0)) := by
  refine ⟨?_, ?_⟩
  · intro e W₀ W_lm p ps h h' z z'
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
    have hm := muon_label_smoothing_ce_kl_stability (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => (1 / 2 : ℝ) • W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (ε_h := 1 / 4) (α := 1 / 4) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) hSpecW0 (by norm_num) (fun _ => hSpecU) hstep
      (by norm_num) (by norm_num) (by norm_num) p
      (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h h' hdiff
    exact ⟨fun t => (hm.2.2.1 t).trans_eq (by norm_num),
           fun t => (hm.2.2.2.2.1 t).trans_eq (by norm_num),
           fun t => (hm.2.2.2.2.2.1 t).trans_eq (by norm_num)⟩
  · intro e W_O0 W_O_cat W_V W_gu0 W_d0 W_gate W_up W_down V_step WO_step mlp_step z h₀ h₀'
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
    have hSpecWO0 : SpecLe W_O0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, W_O0]
      norm_num; nlinarith [sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1))]
    have hSpecWV0 : SpecLe ((Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Real.sqrt 2) := by
      have hs := specLe_smul (Real.sqrt 2) hSpecI
      simpa [abs_of_pos hsq2_pos] using hs
    have hSpecWgu0 : SpecLe W_gu0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_gu0]
      norm_num
    have hSpecWd0 : SpecLe W_d0 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_d0]
      norm_num; nlinarith [sq_nonneg (v 2)]
    have hSpecUd : SpecLe ((1 / 2 : ℝ) • W_d0) 1 := by
      have hs := specLe_smul (1 / 2 : ℝ) hSpecWd0; norm_num at hs; exact hs
    have hηlam_v : (1 / 2 : ℝ) * (1 / Real.sqrt 2) ≤ 1 := by
      rw [show (1 / 2 : ℝ) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt 2) by ring]
      rw [div_le_one (by positivity)]; linarith
    have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t +
        (1 / 2 : ℝ) • W_O0 := by
      intro _ _; dsimp only [W_O_cat]; rw [← add_smul]; norm_num
    have hstepV : ∀ ℓ hd t, W_V ℓ hd (t + 1) = (1 - (1 / 2 : ℝ) * (1 / Real.sqrt 2)) • W_V ℓ hd t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ _; dsimp only [W_V]; rw [smul_smul, ← add_smul]
      congr 1; field_simp [hsq2_pos.ne']; ring
    have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t +
        (1 / 2 : ℝ) • W_gu0 := by
      intro _ _; dsimp only [W_gate]; rw [← add_smul]; norm_num
    have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t +
        (1 / 2 : ℝ) • W_gu0 := by
      intro _ _; dsimp only [W_up]; rw [← add_smul]; norm_num
    have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • W_d0) := by
      intro _ _; dsimp only [W_down]; rw [smul_smul, ← add_smul]; norm_num
    have hm := muon_concat_mha_swiglu_stack_bound (H := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (ε := 1 / 4)
      (η_o := 1 / 2) (lam_o := 1) (R_o := 1)
      (η_v := 1 / 2) (lam_v := 1 / Real.sqrt 2) (R_v := Real.sqrt 2)
      (η_g := 1 / 2) (lam_g := 1) (R_g := 1)
      (η_u := 1 / 2) (lam_u := 1) (R_u := 1)
      (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by positivity) hηlam_v
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_O_cat (fun _ _ => W_O0) (fun _ => hSpecWO0) (by norm_num) (fun _ _ => hSpecWO0) hstepO
      W_V (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ => hSpecWV0)
      (by field_simp [hsq2_pos.ne']; exact le_rfl) (fun _ _ _ => hSpecI) hstepV
      W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => (1 / 2 : ℝ) • W_d0)
      (fun _ => hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepG
      (fun _ => hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepU
      (fun _ => hSpecWd0) (by norm_num) (fun _ _ => hSpecUd) hstepD
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ t (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (V_step t) (WO_step t) (mlp_step t) x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (V_step t)
          (WO_step t) (mlp_step t) x 4 :=
      fun t x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α (z t) (V_step t)
        (WO_step t) (mlp_step t) x 4) h14.symm
    refine ⟨fun t i => ?_, fun t => ?_⟩
    · rw [hst t h₀]
      have hcalc : Real.sqrt ((2 : ℕ) : ℝ) / (1 * (1 / Real.sqrt 2)) + 1 / (1 / 2 * 1 * 1) = 4 := by
        norm_num
      exact le_of_eq_of_le (by congr 1) ((hm.2.1 t i).trans_eq (by rw [add_assoc, hcalc]))
    · rw [hst t h₀', hst t h₀]
      exact hm.2.2 t 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl

end Witnesses

end TheoryLab.NNSubRiemannian
