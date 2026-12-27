import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A35LayerNormQuickGELUAndALiBi
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# O36 (`O35 × O25 × O29 × A35 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **173rd Lean file!**):
# `LayerNorm-ε → Muon Linear` Shift-Annihilation Chain, `Muon` `QuickGELU(β)`-`MLP` Lipschitz & `ReLU`-Gap Stability, and `Muon` `ALiBi + SWA` Slope Sensitivity

Advances Round 27 (`A35 → O36 → D35 → M36`) by coupling `A35` with
`O25.muon_multistep_spectral_envelope`, `O29.rectMatToEuclLin`, and `O32.card_swaWin_le_min`:

1. **`muon_layernorm_linear_jacobian_chain`**:
   - Rectangular `W ∈ ℝ^{m × d}` inside `1/λ`, `d ≥ 1, ε > 0`: exact `HasDerivAt`,
     exact shift annihilation `v = c • onesVec35 d → D_lin t = 0`, and global bound
     `‖D_lin t‖ ≤ ‖v‖ / (λ * r_c) ≤ ‖v‖ / (λ * √ε)` for ALL `t : ℕ`!

2. **`muon_quickgelu_mlp_lipschitz_and_relu_gap`**:
   - Rectangular `W_1 ∈ ℝ^{d_ff × d}`, `W_2 ∈ ℝ^{d × d_ff}` inside `1/λ_1, 1/λ_2`, `β > 0`:
     proves **β-independent** global Lipschitz
     `‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) / (λ_1 * λ_2) * ‖x - y‖` AND uniform `ReLU-MLP` gap
     `‖mlpQG t x - mlpReLU t x‖ ≤ √d_ff / (λ_2 * β)` for ALL `t : ℕ`!

3. **`muon_alibi_swa_slope_jacobian_bound`**:
   - Rectangular `W_V ∈ ℝ^{d_v × d}` inside `1/λ_v`, `‖x j‖ ≤ R_x` and `0 ≤ pos i - pos j ≤ W`
     on `Win = swaWin W i`: proves exact `HasDerivAt` and context-independent
     `‖D_out t‖ ≤ (R_x * W * √(min T (W + 1)) / (√2 * λ_v)) * |δ_m|` for ALL `t : ℕ`!

4. **Concrete Quantitative Witnesses (`muon_ln_qg_alibi_o36_witness`)**:
   - Nonzero rectangular `W ∈ ℝ^{3×2}` (`λ = 1/2`), `W_1 ∈ ℝ^{3×2}, W_2 ∈ ℝ^{2×3}`
     (`λ_1 = 1, λ_2 = 1/2, β = 17/10`), and `ALiBi` `T = 5, W = 1, i = 3, R_x = 1, δ_m = 1`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LayerNorm-ε → Muon Linear` Shift-Annihilation Chain (`O25 × O29 × A35`) -/

section MuonLayerNormChain

/-- **O36 Theorem 1 (`LayerNorm-ε → Muon Linear` Shift-Annihilation Jacobian Chain)**. -/
theorem muon_layernorm_linear_jacobian_chain {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * rc)) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ ‖v‖ / (lam * Real.sqrt ε)) := by
  intro xc vc rc Dln Dlin
  have hspec := (muon_multistep_spectral_envelope W U hη hlam hηlam hW0 hU hstep).2 hR₀
  have hln := layernorm_eps_jacobian_and_shift_annihilation hd hε x v
  have hrc_pos : 0 < rc := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖xc‖])
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine ⟨hspec, ?_, ?_, ?_, ?_⟩
  · intro t
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearMap.toContinuousLinearMap (rectMatToEuclLin (W t))
    exact L.hasFDerivAt.comp_hasDerivAt 0 hln.2.2.2.1
  · intro c hv t
    have h0 : Dln = 0 := hln.2.2.2.2.1 c hv
    dsimp only [Dlin]; rw [h0, map_zero]
  · intro t
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) Dln
    have h2 := mul_le_mul_of_nonneg_left hln.2.2.2.2.2.1 (by positivity : 0 ≤ 1 / lam)
    linarith [show (1 / lam) * (‖v‖ / rc) = ‖v‖ / (lam * rc) by field_simp [hlam.ne', hrc_pos.ne']]
  · intro t
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) Dln
    have h2 := mul_le_mul_of_nonneg_left hln.2.2.2.2.2.2.1 (by positivity : 0 ≤ 1 / lam)
    linarith [show (1 / lam) * (‖v‖ / Real.sqrt ε) = ‖v‖ / (lam * Real.sqrt ε) by
      field_simp [hlam.ne', hsqε_pos.ne']]

end MuonLayerNormChain

/-! ### 2. `Muon` `QuickGELU(β)`-`MLP` Scale-Free Lipschitz & `ReLU` Gap (`O25 × O29 × A35`) -/

section MuonQuickGELUMLP

/-- **O36 Theorem 2 (`Muon` `QuickGELU(β)`-`MLP` β-Free `5/4`-Lipschitz & `ReLU` Gap)**:
Rectangular `W_1 ∈ ℝ^{d_ff × d}`, `W_2 ∈ ℝ^{d × d_ff}` inside `1/λ_1, 1/λ_2`, for ALL `β > 0`. -/
theorem muon_quickgelu_mlp_lipschitz_and_relu_gap {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_1 η_2 lam_2 R_2 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_1) (hR1 : R_1 ≤ 1 / lam_1) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_2) (hR2 : R_2 ≤ 1 / lam_2) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (1 / lam_1) ∧ SpecLe (W_2 t) (1 / lam_2)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) / (lam_1 * lam_2) * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ Real.sqrt (d_ff : ℝ) / (lam_2 * β)) := by
  intro e mlpQG mlpReLU
  have hs1 := (muon_multistep_spectral_envelope W_1 U_1 hη_1 hlam_1 hηlam_1 hW10 hU1 hstep1).2 hR1
  have hs2 := (muon_multistep_spectral_envelope W_2 U_2 hη_2 hlam_2 hηlam_2 hW20 hU2 hstep2).2 hR2
  have hqg := quickgelu_deriv_lipschitz_and_relu_gap hβ
  refine ⟨fun t => ⟨hs1 t, hs2 t⟩, ?_, ?_⟩
  · intro t x y
    set h1x := rectMatToEuclLin (W_1 t) x
    set h1y := rectMatToEuclLin (W_1 t) y
    have hmid : ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => quickGelu35 β (h1y k))‖ ≤
        (5 / 4) * ‖h1x - h1y‖ := by
      have hsq : ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => quickGelu35 β (h1y k))‖ ^ 2 ≤
          ((5 / 4) * ‖h1x - h1y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [Real.norm_eq_abs, sq_abs]
        have hl := hqg.2.2.1 (h1x k) (h1y k)
        change (quickGelu35 β (h1x k) - quickGelu35 β (h1y k)) ^ 2 ≤
          (5 / 4) ^ 2 * (h1x k - h1y k) ^ 2
        nlinarith [sq_abs (quickGelu35 β (h1x k) - quickGelu35 β (h1y k)),
          sq_abs (h1x k - h1y k), abs_nonneg (quickGelu35 β (h1x k) - quickGelu35 β (h1y k)),
          abs_nonneg (h1x k - h1y k)]
      nlinarith [norm_nonneg ((e fun k => quickGelu35 β (h1x k)) - (e fun k => quickGelu35 β (h1y k))),
        norm_nonneg (h1x - h1y)]
    have hdiff : ‖h1x - h1y‖ ≤ (1 / lam_1) * ‖x - y‖ := by
      have heq : h1x - h1y = rectMatToEuclLin (W_1 t) (x - y) := by rw [map_sub]
      rw [heq]; exact specLe_norm_rectMatToEuclLin (hs1 t) (x - y)
    dsimp only [mlpQG]; rw [← map_sub]
    calc ‖rectMatToEuclLin (W_2 t) ((e fun k => quickGelu35 β (h1x k)) -
            (e fun k => quickGelu35 β (h1y k)))‖
        ≤ (1 / lam_2) * ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => quickGelu35 β (h1y k))‖ :=
          specLe_norm_rectMatToEuclLin (hs2 t) _
      _ ≤ (1 / lam_2) * ((5 / 4) * ((1 / lam_1) * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left (le_trans hmid (mul_le_mul_of_nonneg_left hdiff (by norm_num)))
            (by positivity)
      _ = (5 / 4) / (lam_1 * lam_2) * ‖x - y‖ := by field_simp [hlam_1.ne', hlam_2.ne']
  · intro t x
    set h1x := rectMatToEuclLin (W_1 t) x
    have hmid : ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => max (h1x k) 0)‖ ≤
        Real.sqrt (d_ff : ℝ) / β := by
      have hsq : ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => max (h1x k) 0)‖ ^ 2 ≤
          (Real.sqrt (d_ff : ℝ) / β) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d_ff), EuclideanSpace.norm_sq_eq]
        calc ∑ k : Fin d_ff, ‖((e fun k => quickGelu35 β (h1x k)) -
                (e fun k => max (h1x k) 0)) k‖ ^ 2
            ≤ ∑ _k : Fin d_ff, (1 / β) ^ 2 := Finset.sum_le_sum fun k _ => by
              simp only [Real.norm_eq_abs, sq_abs]
              have hg := hqg.2.2.2 (h1x k)
              change (quickGelu35 β (h1x k) - max (h1x k) 0) ^ 2 ≤ (1 / β) ^ 2
              nlinarith [sq_abs (quickGelu35 β (h1x k) - max (h1x k) 0),
                abs_nonneg (quickGelu35 β (h1x k) - max (h1x k) 0)]
          _ = (d_ff : ℝ) / β ^ 2 := by simp; ring
      nlinarith [norm_nonneg ((e fun k => quickGelu35 β (h1x k)) - (e fun k => max (h1x k) 0)),
        div_nonneg (Real.sqrt_nonneg (d_ff : ℝ)) hβ.le]
    dsimp only [mlpQG, mlpReLU]; rw [← map_sub]
    calc ‖rectMatToEuclLin (W_2 t) ((e fun k => quickGelu35 β (h1x k)) -
            (e fun k => max (h1x k) 0))‖
        ≤ (1 / lam_2) * ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => max (h1x k) 0)‖ :=
          specLe_norm_rectMatToEuclLin (hs2 t) _
      _ ≤ (1 / lam_2) * (Real.sqrt (d_ff : ℝ) / β) :=
          mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = Real.sqrt (d_ff : ℝ) / (lam_2 * β) := by field_simp [hlam_2.ne', hβ.ne']

end MuonQuickGELUMLP

/-! ### 3. `Muon` `ALiBi + SWA` Slope-to-Output Jacobian (`O25 × O29 × A35`) -/

section MuonALiBi

/-- **O36 Theorem 3 (`Muon`-Trained Rectangular `ALiBi + SWA` Slope Sensitivity)**:
Context-length-independent once `T ≥ W + 1`! -/
theorem muon_alibi_swa_slope_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * lam_v)) * |δ_m|) := by
  intro Win z_m u p μ V Dout
  have hspec := (muon_multistep_spectral_envelope W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV).2 hRv0
  have hV_bd : ∀ t : ℕ, ∀ j ∈ Win, ‖V t j‖ ≤ R_x / lam_v := fun t j hj => by
    have h1 := specLe_norm_rectMatToEuclLin (hspec t) (x j)
    have h2 := mul_le_mul_of_nonneg_left (hx j hj) (by positivity : 0 ≤ 1 / lam_v)
    linarith [show (1 / lam_v) * R_x = R_x / lam_v by ring]
  have hal := fun t => alibi_slope_swa_output_jacobian W i pos z₀ m δ_m (R_x / lam_v) (V t) hpos (hV_bd t)
  refine ⟨hspec, fun t => (hal t).1, fun t => ?_⟩
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  exact (hal t).2.trans_eq (by field_simp [hlam_v.ne', hs])

end MuonALiBi

/-! ### 4. Concrete Quantitative Witnesses (`muon_ln_qg_alibi_o36_witness`) -/

section Witnesses

private def rectEmbed32O36 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private def rectProj23O36 : Matrix (Fin 2) (Fin 3) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_o36 : SpecLe rectEmbed32O36 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32O36]
  norm_num

private lemma specLe_rectProj23_o36 : SpecLe rectProj23O36 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec, rectProj23O36]
  norm_num; nlinarith [sq_nonneg (v 2)]

private lemma specLe_smul_o36 {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c a : ℝ} (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **O36 Theorem 4 (Concrete Quantitative Witnesses — 173rd Lean File!)**. -/
theorem muon_ln_qg_alibi_o36_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O36
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O36
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O36
    (let x : EuclideanSpace ℝ (Fin 2) := 0
     let v : EuclideanSpace ℝ (Fin 2) := onesVec35 2
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     ∀ t : ℕ, rectMatToEuclLin (W t) Dln = 0) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) y k))‖ ≤
        (5 / 2) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 t) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 t) x k)) -
        rectMatToEuclLin (W2 t) (e3 fun k => max (rectMatToEuclLin (W1 t) x k) 0)‖ ≤
        (20 / 17) * Real.sqrt 3) ∧
    (let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ, ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W t) (x j)‖ ≤ 2) := by
  intro e2 e3 W W1 W2
  have hW_spec : SpecLe ((2 : ℝ) • rectEmbed32O36) 2 := by
    simpa using specLe_smul_o36 specLe_rectEmbed32_o36 (by norm_num : (0 : ℝ) ≤ 2)
  have hW2_spec : SpecLe ((2 : ℝ) • rectProj23O36) 2 := by
    simpa using specLe_smul_o36 specLe_rectProj23_o36 (by norm_num : (0 : ℝ) ≤ 2)
  have hstepW : ∀ t : ℕ, ((2 : ℝ) • rectEmbed32O36) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectEmbed32O36) + (1 : ℝ) • rectEmbed32O36 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hstep1 : ∀ t : ℕ, rectEmbed32O36 =
      (1 - (1 : ℝ) * 1) • rectEmbed32O36 + (1 : ℝ) • rectEmbed32O36 := by
    intro t; ext r c; simp
  have hstep2 : ∀ t : ℕ, ((2 : ℝ) • rectProj23O36) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectProj23O36) + (1 : ℝ) • rectProj23O36 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro x v rc Dln
    exact (muon_layernorm_linear_jacobian_chain W (fun _ => rectEmbed32O36)
      (η := 1) (lam := 1 / 2) (R₀ := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW_spec (by norm_num) (fun _ => specLe_rectEmbed32_o36) hstepW (by norm_num) (by norm_num)
      x v).2.2.1 1 (by simp [v])
  · have hqg := muon_quickgelu_mlp_lipschitz_and_relu_gap W1 (fun _ => rectEmbed32O36)
      W2 (fun _ => rectProj23O36) (η_1 := 1) (lam_1 := 1) (R_1 := 1)
      (η_2 := 1) (lam_2 := 1 / 2) (R_2 := 2) (β := 17 / 10)
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32_o36 (by norm_num)
      (fun _ => specLe_rectEmbed32_o36) hstep1
      (by norm_num) (by norm_num) (by norm_num) hW2_spec (by norm_num)
      (fun _ => specLe_rectProj23_o36) hstep2 (by norm_num)
    intro t x y
    exact ⟨(hqg.2.1 t x y).trans_eq (by norm_num),
      (hqg.2.2 t x).trans_eq (by norm_num; ring)⟩
  · intro pos z₀ x Win z_m u p μ
    have hWin : Win = ({2, 3} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hpos : ∀ j ∈ Win, 0 ≤ pos 3 - pos j ∧ pos 3 - pos j ≤ ((1 : ℕ) : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 2 ∨ j = 3) with rfl | rfl
      · simp [pos]; norm_num
      · simp [pos]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
      have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [norm_nonneg (e2 ![1, 0])]
    have hal := (muon_alibi_swa_slope_jacobian_bound 1 3 W (fun _ => rectEmbed32O36)
      (η_v := 1) (lam_v := 1 / 2) (R_v0 := 2) (R_x := 1) (by norm_num) (by norm_num) (by norm_num)
      hW_spec (by norm_num) (fun _ => specLe_rectEmbed32_o36) hstepW pos z₀ (1 / 2) 1 x hpos hx).2.2
    intro t
    have hval : (1 * ((1 : ℕ) : ℝ) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * (1 / 2))) * |(1 : ℝ)| = 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin]; field_simp [hs]; norm_num
    exact (hal t).trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
