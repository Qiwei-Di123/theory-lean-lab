import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A35LayerNormQuickGELUAndALiBi
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV
import TheoryLab.NNSubRiemannian.O36MuonLayerNormQuickGELUAndALiBi

/-!
# D35 (`D34 × D24 × O36 × A35` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **174th Lean file!**):
# Exponential-Rate `LayerNorm-ε → Muon` Shift Annihilation, `QuickGELU(β)`-`MLP` Lipschitz & `ReLU`-Gap Entry Rate, and `ALiBi + SWA` Slope Entry Rate

Lifts Round-27 `O36` from inside the `1/λ_*` absorbing balls to arbitrary rectangular
initializations outside them (`1 / λ_* ≤ R_*0`):

1. **`muon_layernorm_linear_exp_rate`**:
   - Rectangular `W ∈ ℝ^{m × d}` starting outside `1/λ`: exact `HasDerivAt`, exact shift
     annihilation `v = c • onesVec35 d → D_lin t = 0`, `‖D_lin t‖ ≤ B t * ‖v‖ / r_c ≤ B t * ‖v‖ / √ε`,
     and ball-entry certificate!

2. **`muon_quickgelu_mlp_exp_rate`**:
   - Rectangular `W_1 ∈ ℝ^{d_ff × d}, W_2 ∈ ℝ^{d × d_ff}` starting outside `1/λ_1, 1/λ_2`:
     β-independent Lipschitz `(5/4) * B_1 t * B_2 t * ‖x - y‖`, `ReLU-MLP` gap
     `B_2 t * √d_ff / β`, and dual ball-entry certificate!

3. **`muon_alibi_swa_slope_exp_rate`**:
   - Rectangular `W_V ∈ ℝ^{d_v × d}` starting outside `1/λ_v`:
     `‖D_out t‖ ≤ (R_x * B_v t * W * √(min T (W+1)) / √2) * |δ_m|`, and ball-entry certificate!

4. **Concrete Quantitative Witnesses (`muon_ln_qg_alibi_d35_witness`)**:
   - Nonzero rectangular `W, W_1, W_2` on non-stationary geometric trajectories proved strictly
     outside (`¬ SpecLe (W_1 0) 1`, `¬ SpecLe (W_2 0) 2`, at `t = 2`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `LayerNorm-ε → Muon Linear` Chain (`D24 × O36 × A35`) -/

section MuonLayerNormExp

theorem muon_layernorm_linear_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Dln
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ => rectMatToEuclLin (W t) (layerNormEps35 ε (x + τ • v))) (Dlin t) 0) ∧
    (∀ c : ℝ, v = c • onesVec35 d → ∀ t : ℕ, Dlin t = 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / rc) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε) := by
  intro B xc vc rc Dln Dlin
  have hexp := muon_excess_spectral_exp_rate W U hη hlam hηlam hW0 hU hstep hR₀
  have hln := layernorm_eps_jacobian_and_shift_annihilation hd hε x v
  refine ⟨hexp.2.1,
    fun t => (LinearMap.toContinuousLinearMap (rectMatToEuclLin (W t))).hasFDerivAt.comp_hasDerivAt 0
      hln.2.2.2.1,
    fun c hv t => by have h0 : Dln = 0 := hln.2.2.2.2.1 c hv; dsimp only [Dlin]; rw [h0, map_zero],
    fun t => by
      have h1 := specLe_norm_rectMatToEuclLin (hexp.2.1 t) Dln
      have h2 := mul_le_mul_of_nonneg_left hln.2.2.2.2.2.1 (hexp.2.1 t).1
      linarith [show B t * (‖v‖ / rc) = B t * ‖v‖ / rc by ring],
    fun t => by
      have h1 := specLe_norm_rectMatToEuclLin (hexp.2.1 t) Dln
      have h2 := mul_le_mul_of_nonneg_left hln.2.2.2.2.2.2.1 (hexp.2.1 t).1
      linarith [show B t * (‖v‖ / Real.sqrt ε) = B t * ‖v‖ / Real.sqrt ε by ring],
    fun t ε_w hε_w hent => by
      have hsp := hexp.2.2 t ε_w hε_w hent
      have h1 := specLe_norm_rectMatToEuclLin hsp Dln
      have h2 := mul_le_mul_of_nonneg_left hln.2.2.2.2.2.2.1 hsp.1
      linarith [show (1 / lam + ε_w) * (‖v‖ / Real.sqrt ε) =
        (1 / lam + ε_w) * ‖v‖ / Real.sqrt ε by ring]⟩

end MuonLayerNormExp

/-! ### 2. Exponential-Rate `Muon` `QuickGELU(β)`-`MLP` Lipschitz & `ReLU` Gap -/

section MuonQuickGELUExp

theorem muon_quickgelu_mlp_exp_rate {d d_ff : ℕ}
    (W_1 U_1 : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_2 U_2 : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_1 lam_1 R_10 η_2 lam_2 R_20 β : ℝ}
    (hη_1 : 0 < η_1) (hlam_1 : 0 < lam_1) (hηlam_1 : η_1 * lam_1 ≤ 1)
    (hW10 : SpecLe (W_1 0) R_10) (hR10 : 1 / lam_1 ≤ R_10) (hU1 : ∀ t, SpecLe (U_1 t) 1)
    (hstep1 : ∀ t, W_1 (t + 1) = (1 - η_1 * lam_1) • W_1 t + η_1 • U_1 t)
    (hη_2 : 0 < η_2) (hlam_2 : 0 < lam_2) (hηlam_2 : η_2 * lam_2 ≤ 1)
    (hW20 : SpecLe (W_2 0) R_20) (hR20 : 1 / lam_2 ≤ R_20) (hU2 : ∀ t, SpecLe (U_2 t) 1)
    (hstep2 : ∀ t, W_2 (t + 1) = (1 - η_2 * lam_2) • W_2 t + η_2 • U_2 t)
    (hβ : 0 < β) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_1 : ℕ → ℝ := fun t => 1 / lam_1 + Real.exp (-((t : ℝ) * (η_1 * lam_1))) * (R_10 - 1 / lam_1)
    let B_2 : ℕ → ℝ := fun t => 1 / lam_2 + Real.exp (-((t : ℝ) * (η_2 * lam_2))) * (R_20 - 1 / lam_2)
    let mlpQG : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => quickGelu35 β (rectMatToEuclLin (W_1 t) x k))
    let mlpReLU : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t x => rectMatToEuclLin (W_2 t)
        (e fun k => max (rectMatToEuclLin (W_1 t) x k) 0)
    (∀ t : ℕ, SpecLe (W_1 t) (B_1 t) ∧ SpecLe (W_2 t) (B_2 t)) ∧
    (∀ t : ℕ, ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * B_1 t * B_2 t * ‖x - y‖) ∧
    (∀ t : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖mlpQG t x - mlpReLU t x‖ ≤ B_2 t * Real.sqrt (d_ff : ℝ) / β) ∧
    (∀ t : ℕ, ∀ ε_1 ε_2 : ℝ, 0 < ε_1 → 0 < ε_2 →
      R_10 - 1 / lam_1 ≤ ε_1 * Real.exp ((t : ℝ) * (η_1 * lam_1)) →
      R_20 - 1 / lam_2 ≤ ε_2 * Real.exp ((t : ℝ) * (η_2 * lam_2)) →
      (∀ x y, ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * (1 / lam_1 + ε_1) * (1 / lam_2 + ε_2) * ‖x - y‖) ∧
      (∀ x, ‖mlpQG t x - mlpReLU t x‖ ≤ (1 / lam_2 + ε_2) * Real.sqrt (d_ff : ℝ) / β)) := by
  intro e B_1 B_2 mlpQG mlpReLU
  have he1 := muon_excess_spectral_exp_rate W_1 U_1 hη_1 hlam_1 hηlam_1 hW10 hU1 hstep1 hR10
  have he2 := muon_excess_spectral_exp_rate W_2 U_2 hη_2 hlam_2 hηlam_2 hW20 hU2 hstep2 hR20
  have hqg := quickgelu_deriv_lipschitz_and_relu_gap hβ
  have hbd_at : ∀ t : ℕ, ∀ b1 b2 : ℝ, SpecLe (W_1 t) b1 → SpecLe (W_2 t) b2 →
      (∀ x y, ‖mlpQG t x - mlpQG t y‖ ≤ (5 / 4) * b1 * b2 * ‖x - y‖) ∧
      (∀ x, ‖mlpQG t x - mlpReLU t x‖ ≤ b2 * Real.sqrt (d_ff : ℝ) / β) := by
    intro t b1 b2 h1 h2
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · set h1x := rectMatToEuclLin (W_1 t) x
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
      have hdiff : ‖h1x - h1y‖ ≤ b1 * ‖x - y‖ := by
        have heq : h1x - h1y = rectMatToEuclLin (W_1 t) (x - y) := by rw [map_sub]
        rw [heq]; exact specLe_norm_rectMatToEuclLin h1 (x - y)
      dsimp only [mlpQG]; rw [← map_sub]
      calc ‖rectMatToEuclLin (W_2 t) ((e fun k => quickGelu35 β (h1x k)) -
              (e fun k => quickGelu35 β (h1y k)))‖
          ≤ b2 * ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => quickGelu35 β (h1y k))‖ :=
            specLe_norm_rectMatToEuclLin h2 _
        _ ≤ b2 * ((5 / 4) * (b1 * ‖x - y‖)) :=
            mul_le_mul_of_nonneg_left (le_trans hmid (mul_le_mul_of_nonneg_left hdiff (by norm_num))) h2.1
        _ = (5 / 4) * b1 * b2 * ‖x - y‖ := by ring
    · set h1x := rectMatToEuclLin (W_1 t) x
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
          ≤ b2 * ‖(e fun k => quickGelu35 β (h1x k)) - (e fun k => max (h1x k) 0)‖ :=
            specLe_norm_rectMatToEuclLin h2 _
        _ ≤ b2 * (Real.sqrt (d_ff : ℝ) / β) := mul_le_mul_of_nonneg_left hmid h2.1
        _ = b2 * Real.sqrt (d_ff : ℝ) / β := by ring
  exact ⟨fun t => ⟨he1.2.1 t, he2.2.1 t⟩,
    fun t => (hbd_at t (B_1 t) (B_2 t) (he1.2.1 t) (he2.2.1 t)).1,
    fun t => (hbd_at t (B_1 t) (B_2 t) (he1.2.1 t) (he2.2.1 t)).2,
    fun t ε_1 ε_2 hε_1 hε_2 h1 h2 =>
      hbd_at t (1 / lam_1 + ε_1) (1 / lam_2 + ε_2)
        (he1.2.2 t ε_1 hε_1 h1) (he2.2.2 t ε_2 hε_2 h2)⟩

end MuonQuickGELUExp

/-! ### 3. Exponential-Rate `Muon` `ALiBi + SWA` Slope Sensitivity -/

section MuonALiBiExp

theorem muon_alibi_swa_slope_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos z₀ : Fin T → ℝ) (m δ_m : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) := fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) := fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * (W : ℝ) *
        Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m|) := by
  intro Win B_v z_m u p μ V Dout
  have hexp := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hbd_at : ∀ t : ℕ, ∀ bv : ℝ, SpecLe (W_V t) bv →
      ‖Dout t‖ ≤ (R_x * bv * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m| := by
    intro t bv hsp
    have hV_bd : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * bv := fun j hj => by
      have h1 := specLe_norm_rectMatToEuclLin hsp (x j)
      have h2 := mul_le_mul_of_nonneg_left (hx j hj) hsp.1
      linarith
    exact (alibi_slope_swa_output_jacobian W i pos z₀ m δ_m (R_x * bv) (V t) hpos hV_bd).2
  exact ⟨hexp.2.1, fun t => hbd_at t (B_v t) (hexp.2.1 t),
    fun t ε_v hε_v hent => hbd_at t (1 / lam_v + ε_v) (hexp.2.2 t ε_v hε_v hent)⟩

end MuonALiBiExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_ln_qg_alibi_d35_witness`) -/

section Witnesses

private def rectEmbed32D35 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private def rectProj23D35 : Matrix (Fin 2) (Fin 3) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_d35 : SpecLe rectEmbed32D35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32D35]
  norm_num

private lemma specLe_rectProj23_d35 : SpecLe rectProj23D35 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec, rectProj23D35]
  norm_num; nlinarith [sq_nonneg (v 2)]

private lemma specLe_smul_d35 {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c a : ℝ} (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **D35 Theorem 4 (Concrete Quantitative Witnesses — 174th Lean File!)**. -/
theorem muon_ln_qg_alibi_d35_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let W1 : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D35
    let W2 : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D35
    (¬ SpecLe (W1 0) 1 ∧ ¬ SpecLe (W2 0) 2) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) y k))‖ ≤
        (45 / 8) * ‖x - y‖ ∧
      ‖rectMatToEuclLin (W2 2) (e3 fun k => quickGelu35 (17 / 10) (rectMatToEuclLin (W1 2) x k)) -
        rectMatToEuclLin (W2 2) (e3 fun k => max (rectMatToEuclLin (W1 2) x k) 0)‖ ≤
        (30 / 17) * Real.sqrt 3) ∧
    (let WV : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D35
     let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
     let z₀ : Fin 5 → ℝ := fun _ => 0
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let Win := swaWin (T := 5) 1 3
     let z_m : Fin 5 → ℝ := fun j => z₀ j - (1 / 2) * (pos 3 - pos j)
     let u : Fin 5 → ℝ := fun j => -((1 : ℝ) * (pos 3 - pos j))
     let p := swaCausalSmax 1 z_m 3
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (WV 2) (x j)‖ ≤ 3) := by
  intro e2 e3 W1 W2
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hout1 : ¬ SpecLe (W1 0) 1 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [W1, rectEmbed32D35, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at h2; norm_num at h2
  have hout2 : ¬ SpecLe (W2 0) 2 := by
    intro h; have h2 := h.2 ![1, 0, 0]
    simp [W2, rectProj23D35, dotProduct, Fin.sum_univ_three, Matrix.mulVec] at h2; norm_num at h2
  have hW10 : SpecLe (W1 0) 2 := by
    have heq : W1 0 = (2 : ℝ) • rectEmbed32D35 := by simp [W1]; norm_num
    rw [heq]; simpa using specLe_smul_d35 specLe_rectEmbed32_d35 (by norm_num : (0 : ℝ) ≤ 2)
  have hW20 : SpecLe (W2 0) 4 := by
    have heq : W2 0 = (4 : ℝ) • rectProj23D35 := by simp [W2]; norm_num
    rw [heq]; simpa using specLe_smul_d35 specLe_rectProj23_d35 (by norm_num : (0 : ℝ) ≤ 4)
  have hstep1 : ∀ t : ℕ, W1 (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W1 t + (1 / 2 : ℝ) • rectEmbed32D35 := by
    intro t; ext r c; simp only [W1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstep2 : ∀ t : ℕ, W2 (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W2 t + (1 : ℝ) • rectProj23D35 := by
    intro t; ext r c; simp only [W2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have he1_ent : (2 : ℝ) - 1 / 1 ≤ (1 / 2) * Real.exp (((2 : ℕ) : ℝ) * ((1 / 2) * 1)) := by
    norm_num; linarith
  have he2_ent : (4 : ℝ) - 1 / (1 / 2) ≤ (1 : ℝ) * Real.exp (((2 : ℕ) : ℝ) * ((1 : ℝ) * (1 / 2))) := by
    norm_num; linarith
  refine ⟨⟨hout1, hout2⟩, ?_, ?_⟩
  · have hqg := (muon_quickgelu_mlp_exp_rate W1 (fun _ => rectEmbed32D35) W2 (fun _ => rectProj23D35)
      (η_1 := 1 / 2) (lam_1 := 1) (R_10 := 2)
      (η_2 := 1) (lam_2 := 1 / 2) (R_20 := 4) (β := 17 / 10)
      (by norm_num) (by norm_num) (by norm_num) hW10 (by norm_num)
      (fun _ => specLe_rectEmbed32_d35) hstep1
      (by norm_num) (by norm_num) (by norm_num) hW20 (by norm_num)
      (fun _ => specLe_rectProj23_d35) hstep2 (by norm_num)).2.2.2 2 (1 / 2) 1
      (by norm_num) (by norm_num) he1_ent he2_ent
    intro x y
    exact ⟨(hqg.1 x y).trans_eq (by norm_num), (hqg.2 x).trans_eq (by norm_num; ring)⟩
  · intro WV pos z₀ x Win z_m u p μ
    have hWV0 : SpecLe (WV 0) 4 := by
      have heq : WV 0 = (4 : ℝ) • rectEmbed32D35 := by simp [WV]; norm_num
      rw [heq]; simpa using specLe_smul_d35 specLe_rectEmbed32_d35 (by norm_num : (0 : ℝ) ≤ 4)
    have hstepV : ∀ t : ℕ, WV (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • WV t + (1 : ℝ) • rectEmbed32D35 := by
      intro t; ext r c; simp only [WV, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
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
    have hal := (muon_alibi_swa_slope_exp_rate 1 3 WV (fun _ => rectEmbed32D35)
      (η_v := 1) (lam_v := 1 / 2) (R_v0 := 4) (R_x := 1) (by norm_num) (by norm_num) (by norm_num)
      hWV0 (by norm_num) (fun _ => specLe_rectEmbed32_d35) hstepV pos z₀ (1 / 2) 1 x hpos hx).2.2
      2 1 (by norm_num) he2_ent
    have hval : (1 * (1 / (1 / 2) + 1) * ((1 : ℕ) : ℝ) *
        Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) * |(1 : ℝ)| = 3 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin]; field_simp [hs]; norm_num
    exact hal.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
