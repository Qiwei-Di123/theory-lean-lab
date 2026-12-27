import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack

/-!
# O32 (`O31 × A31 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **157th Lean file!**):
# `Muon`-Trained `SWA` Score-to-Output Jacobian (`1/(√2 λ_v)`), Inverse-Temperature `β`-Scaled `CE + Z-Loss` Global PSD Threshold & Triple-Ball `Q/K/V` Context-Independent Sensitivity

Advances Round 23 (`A31 → O32 → D31 → M32`) by coupling `A31`
(`swa_attn_score_jacobian_and_lipschitz`, `temp_ce_fisher_and_zloss_scaling`) with
`O25.muon_multistep_spectral_envelope` and `O29.rectMatToEuclLin`:

1. **`Muon`-Trained `SWA` Score-to-Output Jacobian Bound (`muon_swa_score_jacobian_bound`)**:
   - Rectangular `W_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ` inside the `1 / λ_v` absorbing ball,
     values `V t j = rectMatToEuclLin (W_V t) (x j)` with `‖x j‖ ≤ R_x` on `swaWin W i`:
     proves for ALL `t : ℕ` exact directional derivative, exact shift nullspace, exact
     stale/future masking, AND
     `‖D t‖ ≤ (R_x / λ_v) * √(Var_{p}(u)) ≤ (R_x / (√2 * λ_v)) * √(∑ j ∈ Win, (u j)²)`,
     completely independent of `T`, `d`, `d_v`, and `W`!

2. **`Muon`-Trained `β`-Scaled `CE + Z-Loss` Global PSD Threshold & Curvature Ceiling
   (`muon_temp_ce_zloss_hessian_psd_and_ceiling`)**:
   - Rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside `1 / λ_lm`, `β > 0`,
     `α_z > 0`, `‖h‖ ≤ R_h`: proves for ALL `t : ℕ` and ALL `v : Fin V → ℝ`:
     - `|lseVec (β • z t)| ≤ log V + β * R_h / λ_lm`;
     - `|ceFisherQuad (β • z t) (β • v) + zLossHessQuad α_z (β • z t) (β • v)| ≤ β² * ((1/2) + 2 α_z (1 + log V + β R_h / λ_lm)) * ∑ (v i)²`;
     - global PSD whenever `2 * α_z * (log V + β * R_h / λ_lm) ≤ 1`!

3. **Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Query-Perturbation Sensitivity
   (`muon_swa_qk_input_jacobian_bound`)**:
   - Rectangular `W_Q ∈ ℝ^{d_k × d}`, `W_K ∈ ℝ^{d_k × d}`, `W_V ∈ ℝ^{d_v × d}` inside
     `1 / λ_q, 1 / λ_k, 1 / λ_v`, query perturbation `‖Δq‖ ≤ δ_q`, keys `‖k_j‖ ≤ R_k`,
     values `‖x_j‖ ≤ R_x` on `Win`, with `u t j = inner ℝ (W_Q t Δq) (W_K t (k j))`:
     proves `(swaWin W i).card ≤ min T (W + 1)`, `|u t j| ≤ δ_q * R_k / (λ_q * λ_k)`, AND
     `‖D t‖ ≤ (R_x * R_k * √(min T (W + 1))) / (√2 * λ_v * λ_q * λ_k) * δ_q`
     (independent of total context length `T` once `T ≥ W + 1`!)!

4. **Concrete Quantitative Witnesses (`muon_swa_jac_temp_o32_witness`)**:
   - Nontrivial nonzero rectangular `W_V` (`T = 4, W = 1, i = 2, d = 2, d_v = 3, λ_v = 1/2, R_x = 1, u = ![999, 1, -1, 999]`): `‖D t‖ ≤ 2` for ALL `t : ℕ`;
   - `V = 4, d = 2, β = 2, α_z = 1/16, λ_lm = 1, R_h = 1/2`: `2 α_z (log 4 + 1) ≤ 1`, global PSD for ALL `t : ℕ` and ALL `v : Fin 4 → ℝ`;
   - Triple-ball rectangular `W_Q, W_K, W_V` (`T = 5, W = 1, d = 2, d_k = 3, d_v = 3, λ_q = λ_k = λ_v = 1, R_x = R_k = 1, δ_q = 1/2`): `√(min 5 2) / √2 = 1` exact cancellation, `‖D t‖ ≤ 1/2` for ALL `t : ℕ`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Cardinality of Causal Sliding Window `swaWin W i` -/

lemma card_swaWin_le_min {T : ℕ} (W : ℕ) (i : Fin T) :
    (swaWin W i).card ≤ min T (W + 1) := by
  refine le_min ?_ ?_
  · calc (swaWin W i).card ≤ Finset.univ.card := Finset.card_le_univ _
      _ = T := by simp
  · have hsub : (swaWin W i).card ≤ (Finset.range (W + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun j : Fin T => i.val - j.val)
        (fun j hj => by
          have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
          refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
          dsimp only; omega)
        (fun a ha b hb hab => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          dsimp only at hab
          exact Fin.ext (by omega))
    simpa using hsub

/-! ### 1. `Muon`-Trained `SWA` Score-to-Output Jacobian Bound (`O25 × O29 × A31`) -/

section MuonSWAScoreJac

/-- **O32 Theorem 1 (`Muon`-Trained Rectangular `SWA` Score-to-Output Jacobian Bound)**:
For rectangular `W_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ` inside the `1 / λ_v` absorbing ball and
values `V t j = rectMatToEuclLin (W_V t) (x j)` with `‖x j‖ ≤ R_x` on `swaWin W i`, proves for
ALL `t : ℕ` exact directional derivative, shift nullspace, stale/future masking, AND
`‖D t‖ ≤ (R_x / λ_v) * √(Var_p(u)) ≤ (R_x / (√2 * λ_v)) * √(∑ j ∈ Win, (u j)²)`. -/
theorem muon_swa_score_jacobian_bound {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (1 / lam_v)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / lam_v) * Real.sqrt (∑ j ∈ Win, p j * (u j - μ) ^ 2)) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) := by
  intro Win p μ V D
  have hspec : ∀ t : ℕ, SpecLe (W_V t) (1 / lam_v) :=
    (muon_multistep_spectral_envelope W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV).2 hRv0
  have hV_bd : ∀ t : ℕ, ∀ j ∈ Win, ‖V t j‖ ≤ R_x / lam_v := fun t j hj => by
    have h1 : ‖rectMatToEuclLin (W_V t) (x j)‖ ≤ (1 / lam_v) * ‖x j‖ :=
      specLe_norm_rectMatToEuclLin (hspec t) (x j)
    have h2 : (1 / lam_v) * ‖x j‖ ≤ (1 / lam_v) * R_x :=
      mul_le_mul_of_nonneg_left (hx j hj) (by positivity)
    linarith [show (1 / lam_v) * R_x = R_x / lam_v by ring]
  have hjac : ∀ t : ℕ, _ := fun t =>
    swa_attn_score_jacobian_and_lipschitz W i z u (V t) (hV_bd t)
  refine ⟨hspec, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hz0 : (fun k : Fin T => z k + (0 : ℝ) * u k) = z := by funext k; ring
    simpa only [hz0] using (hjac t).1 0
  · intro t c hc; exact (hjac t).2.2.1 c hc
  · intro t hu0; exact (hjac t).2.2.2.1 hu0
  · intro t; exact (hjac t).2.2.2.2.1
  · intro t
    have h1 := le_trans (hjac t).2.2.2.2.1 (hjac t).2.2.2.2.2
    have heq : (R_x / lam_v / Real.sqrt 2) = R_x / (Real.sqrt 2 * lam_v) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hlam_v.ne', hs]
    rwa [heq] at h1

end MuonSWAScoreJac

/-! ### 2. `Muon`-Trained `β`-Scaled `CE + Z-Loss` Global PSD Threshold (`O25 × A31`) -/

section MuonTempHessian

/-- **O32 Theorem 2 (`Muon`-Trained Inverse-Temperature `β`-Scaled `CE + Z-Loss` Curvature & Global PSD)**:
For rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside `1 / λ_lm`, `β > 0`,
`α_z > 0`, `∑ p_tgt = 1`, and `‖h‖ ≤ R_h`, proves for ALL `t : ℕ` and ALL `v : Fin V → ℝ`:
1. `|lseVec (β • z t)| ≤ log V + β * R_h / λ_lm`;
2. `|ceFisherQuad (β • z t) (β • v) + zLossHessQuad α_z (β • z t) (β • v)| ≤ β² * ((1/2) + 2 α_z (1 + log V + β R_h / λ_lm)) * ∑ (v i)²`;
3. Global PSD `0 ≤ ceFisherQuad (β • z t) (β • v) + zLossHessQuad α_z (β • z t) (β • v)` whenever
   `2 * α_z * (log V + β * R_h / λ_lm) ≤ 1`! -/
theorem muon_temp_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)) := by
  intro z zβ
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (1 / lam) :=
    (muon_multistep_spectral_envelope W_lm U_lm hη hlam hηlam hW0 hU hstep).2 hR₀
  have hRh_nn : 0 ≤ R_h := le_trans (norm_nonneg h) hRh
  have hlse : ∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h / lam := by
    intro t
    have hM_nn : 0 ≤ β * R_h / lam := by positivity
    have hcoord : ∀ j : Fin V, |zβ t j| ≤ β * R_h / lam := by
      intro j
      have hz_norm : ‖rectMatToEuclLin (W_lm t) h‖ ≤ R_h / lam := by
        have h1 := specLe_norm_rectMatToEuclLin (hspec t) h
        have h2 : (1 / lam) * ‖h‖ ≤ (1 / lam) * R_h :=
          mul_le_mul_of_nonneg_left hRh (by positivity)
        linarith [show (1 / lam) * R_h = R_h / lam by ring]
      have hz_j : |z t j| ≤ ‖rectMatToEuclLin (W_lm t) h‖ := by
        have hsq : (z t j) ^ 2 ≤ ‖rectMatToEuclLin (W_lm t) h‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hmem : j ∈ (Finset.univ : Finset (Fin V)) := Finset.mem_univ j
          have hle := Finset.single_le_sum (fun k _ => sq_nonneg (rectMatToEuclLin (W_lm t) h k)) hmem
          simpa [rectMatToEuclLin, z] using hle
        nlinarith [sq_abs (z t j), abs_nonneg (z t j), norm_nonneg (rectMatToEuclLin (W_lm t) h)]
      dsimp only [zβ]
      rw [abs_mul, abs_of_pos hβ]
      have hmul := mul_le_mul_of_nonneg_left (le_trans hz_j hz_norm) hβ.le
      linarith [show β * (R_h / lam) = β * R_h / lam by ring]
    set M := β * R_h / lam
    have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
    have hZpos : 0 < ∑ j : Fin V, Real.exp (zβ t j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hZ_up : ∑ j : Fin V, Real.exp (zβ t j) ≤ (V : ℝ) * Real.exp M := by
      calc ∑ j : Fin V, Real.exp (zβ t j)
          ≤ ∑ _j : Fin V, Real.exp M := Finset.sum_le_sum fun j _ =>
            Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hcoord j))
        _ = (V : ℝ) * Real.exp M := by simp
    have hZ_lo : Real.exp (-M) ≤ ∑ j : Fin V, Real.exp (zβ t j) := by
      let j0 : Fin V := ⟨0, by omega⟩
      have h1 : Real.exp (-M) ≤ Real.exp (zβ t j0) :=
        Real.exp_le_exp.mpr (by linarith [neg_abs_le (zβ t j0), hcoord j0])
      have h2 : Real.exp (zβ t j0) ≤ ∑ j : Fin V, Real.exp (zβ t j) :=
        Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
      exact le_trans h1 h2
    have hup : lseVec (zβ t) ≤ Real.log (V : ℝ) + M := by
      unfold lseVec
      calc Real.log (∑ j : Fin V, Real.exp (zβ t j))
          ≤ Real.log ((V : ℝ) * Real.exp M) := Real.log_le_log hZpos hZ_up
        _ = Real.log (V : ℝ) + Real.log (Real.exp M) := Real.log_mul hVpos.ne' (Real.exp_pos M).ne'
        _ = Real.log (V : ℝ) + M := by rw [Real.log_exp]
    have hlo : -(Real.log (V : ℝ) + M) ≤ lseVec (zβ t) := by
      unfold lseVec
      have h1 : -M ≤ Real.log (∑ j : Fin V, Real.exp (zβ t j)) := by
        calc -M = Real.log (Real.exp (-M)) := (Real.log_exp _).symm
          _ ≤ Real.log (∑ j : Fin V, Real.exp (zβ t j)) := Real.log_le_log (Real.exp_pos _) hZ_lo
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hceil : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
          ∑ i : Fin V, (v i) ^ 2 := by
    intro t v
    have h1 := (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (zβ t) (fun k => β * v k)
      hp_sum).2.2.2.2.2.2
    have hv_sq : ∑ i : Fin V, (β * v i) ^ 2 = β ^ 2 * ∑ i : Fin V, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : (1 / 2) + 2 * α_z * (1 + |lseVec (zβ t)|) ≤
        (1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam) := by
      linarith [mul_le_mul_of_nonneg_left (hlse t) (show 0 ≤ 2 * α_z by linarith)]
    rw [hv_sq] at h1
    calc |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)|
        ≤ ((1 / 2) + 2 * α_z * (1 + |lseVec (zβ t)|)) * (β ^ 2 * ∑ i : Fin V, (v i) ^ 2) := h1
      _ ≤ ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
            (β ^ 2 * ∑ i : Fin V, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg β) hsumv_nn)
      _ = β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h / lam)) *
            ∑ i : Fin V, (v i) ^ 2 := by ring
  have hpsd : 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k) := by
    intro hthresh t v
    have hbound : 2 * α_z * |lseVec (zβ t)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hlse t) (by linarith)) hthresh
    exact (temp_ce_fisher_and_zloss_scaling hV hβ hα p_tgt (z t) v hp_sum).2.2.2.2.2.2.2.2 hbound
  exact ⟨hlse, hceil, hpsd⟩

end MuonTempHessian

/-! ### 3. Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Query-Perturbation Sensitivity -/

section MuonSWAQKV

/-- **O32 Theorem 3 (Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Query-Perturbation Sensitivity)**:
When rectangular `W_Q, W_K ∈ ℝ^{d_k × d}` and `W_V ∈ ℝ^{d_v × d}` evolve inside `1/λ_q, 1/λ_k, 1/λ_v`,
a query perturbation `‖Δq‖ ≤ δ_q` induces `u t j = inner ℝ (W_Q t Δq) (W_K t (k j))` with
`|u t j| ≤ δ_q * R_k / (λ_q * λ_k)` on `Win`, giving the context-length-independent window bound
`‖D t‖ ≤ (R_x * R_k * √(min T (W + 1))) / (√2 * λ_v * λ_q * λ_k) * δ_q` for ALL `t : ℕ`! -/
theorem muon_swa_qk_input_jacobian_bound {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : R_q0 ≤ 1 / lam_q) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : R_k0 ≤ 1 / lam_k) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : R_v0 ≤ 1 / lam_v) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k / (lam_q * lam_k)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun m => z t m + s * u t m) (V t) i) (D t) 0) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q) := by
  intro Win u p μ V D
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hδq_nn : 0 ≤ δ_q := le_trans (norm_nonneg Δq) hΔq
  have hRk_nn : 0 ≤ R_k := le_trans (norm_nonneg (k i)) (hk i hi_mem)
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have hspecQ := (muon_multistep_spectral_envelope W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ).2 hRq0
  have hspecK := (muon_multistep_spectral_envelope W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK).2 hRk0
  have hu_bd : ∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k / (lam_q * lam_k) := by
    intro t j hj
    have hq_norm : ‖rectMatToEuclLin (W_Q t) Δq‖ ≤ δ_q / lam_q := by
      have h1 := specLe_norm_rectMatToEuclLin (hspecQ t) Δq
      have h2 := mul_le_mul_of_nonneg_left hΔq (by positivity : 0 ≤ 1 / lam_q)
      linarith [show (1 / lam_q) * δ_q = δ_q / lam_q by ring]
    have hk_norm : ‖rectMatToEuclLin (W_K t) (k j)‖ ≤ R_k / lam_k := by
      have h1 := specLe_norm_rectMatToEuclLin (hspecK t) (k j)
      have h2 := mul_le_mul_of_nonneg_left (hk j hj) (by positivity : 0 ≤ 1 / lam_k)
      linarith [show (1 / lam_k) * R_k = R_k / lam_k by ring]
    calc |u t j|
        ≤ ‖rectMatToEuclLin (W_Q t) Δq‖ * ‖rectMatToEuclLin (W_K t) (k j)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (δ_q / lam_q) * (R_k / lam_k) :=
          mul_le_mul hq_norm hk_norm (norm_nonneg _) (by positivity)
      _ = δ_q * R_k / (lam_q * lam_k) := by ring
  have hmuonV := fun t =>
    muon_swa_score_jacobian_bound W i W_V U_V hη_v hlam_v hηlam_v hWV0 hRv0 hUV hstepV (z t) (u t) x hx
  refine ⟨hu_bd, fun t => (hmuonV t).2.1 t, fun t => ?_⟩
  have hbase : ‖D t‖ ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) :=
    (hmuonV t).2.2.2.2.2 t
  set Umax : ℝ := δ_q * R_k / (lam_q * lam_k)
  have hUmax_nn : 0 ≤ Umax := by positivity
  have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_swaWin_le_min W i
  have hsum_sq : ∑ j ∈ Win, (u t j) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2 := by
    calc ∑ j ∈ Win, (u t j) ^ 2
        ≤ ∑ _j ∈ Win, Umax ^ 2 := Finset.sum_le_sum fun j hj => by
          have habs := hu_bd t j hj
          nlinarith [sq_abs (u t j), abs_nonneg (u t j)]
      _ = (Win.card : ℝ) * Umax ^ 2 := by simp
      _ ≤ ((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg Umax)
  have hsqrt : Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) ≤
      Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax := by
    calc Real.sqrt (∑ j ∈ Win, (u t j) ^ 2)
        ≤ Real.sqrt (((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2) := Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Real.sqrt (Umax ^ 2) :=
          Real.sqrt_mul (Nat.cast_nonneg _) _
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax := by rw [Real.sqrt_sq hUmax_nn]
  have hcoef_nn : 0 ≤ R_x / (Real.sqrt 2 * lam_v) := by positivity
  calc ‖D t‖
      ≤ (R_x / (Real.sqrt 2 * lam_v)) * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) := hbase
    _ ≤ (R_x / (Real.sqrt 2 * lam_v)) * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax) :=
        mul_le_mul_of_nonneg_left hsqrt hcoef_nn
    _ = (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ)) /
          (Real.sqrt 2 * lam_v * lam_q * lam_k) * δ_q := by
        dsimp only [Umax]
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs, hlam_v.ne', hlam_q.ne', hlam_k.ne']

end MuonSWAQKV

/-! ### 4. Concrete Quantitative Witnesses (`muon_swa_jac_temp_o32_witness`) -/

section Witnesses

/-- Rectangular embedding matrix `E : Matrix (Fin 3) (Fin 2) ℝ` with exact `SpecLe E 1`. -/
private def rectEmbed32 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32 : SpecLe rectEmbed32 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32]
  norm_num

/-- **O32 Theorem 4 (Concrete Quantitative Witnesses — 157th Lean File!)**:
1. Nonzero rectangular `W_V ∈ ℝ^{3 × 2}` (`T = 4, W = 1, i = 2, λ_v = 1/2, R_x = 1, u = ![999, 1, -1, 999]`):
   `‖D t‖ ≤ 2` for ALL `t : ℕ` (stale/future `999` masked);
2. `V = 4, d = 2, β = 2, α_z = 1/16, λ_lm = 1, R_h = 1/2`:
   `2 α_z (log 4 + 1) ≤ 1`, global PSD of `β`-scaled `CE + Z-Loss` for ALL `t : ℕ` and ALL `v : Fin 4 → ℝ`;
3. Triple-ball nonzero rectangular `W_Q, W_K, W_V ∈ ℝ^{3 × 2}` (`T = 5, W = 1, λ_q = λ_k = λ_v = 1, R_x = R_k = 1, δ_q = 1/2`):
   `√(min 5 2) / √2 = 1` exact cancellation, giving `‖D t‖ ≤ 1/2` for ALL `t : ℕ`! -/
theorem muon_swa_jac_temp_o32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32
     let U_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ∀ t : ℕ,
       (W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • U_V t) ∧
       ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V t) (x j)‖ ≤ 2) ∧
    (let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => 0
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     let z2 : ℕ → Fin 4 → ℝ := fun t k => (2 : ℝ) * z t k
     2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad (z2 t) (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) (z2 t) (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ∀ t : ℕ,
       ‖∑ j ∈ Win, (p t j * (u t j - μ t)) • rectMatToEuclLin (W_Q t) (x j)‖ ≤ 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e2 W_V U_V z u x Win p μ
    have hWV0 : SpecLe (W_V 0) 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      have h := specLe_rectEmbed32.2 v
      dsimp only [W_V]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      norm_num at h ⊢; linarith
    have hstep : ∀ t, W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • U_V t := by
      intro t; ext r c; simp only [W_V, U_V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := by
      intro j hj
      rw [hWin] at hj
      have hj' : j = 1 ∨ j = 2 := by simpa using hj
      rcases hj' with rfl | rfl
      · have hsq : ‖x 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 1)]
      · have hsq : ‖x 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 2)]
    have hth := muon_swa_score_jacobian_bound (T := 4) (d := 2) (d_v := 3) 1 2 W_V U_V
      (η_v := 1) (lam_v := 1 / 2) (R_v0 := 2) (R_x := 1)
      (by norm_num) (by norm_num) (by norm_num) hWV0 (by norm_num)
      (fun _ => specLe_rectEmbed32) hstep z u x hx
    have hu_sq : ∑ j ∈ Win, (u j) ^ 2 = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; simp [u]; norm_num
    intro t
    refine ⟨hstep t, ?_⟩
    have hb := hth.2.2.2.2.2 t
    rw [hu_sq] at hb
    have hval : (1 : ℝ) / (Real.sqrt 2 * (1 / 2)) * Real.sqrt 2 = 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]
    exact hb.trans_eq hval
  · intro W_lm h z z2
    let U_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => 0
    have hspec0 : SpecLe (0 : Matrix (Fin 4) (Fin 2) ℝ) 0 :=
      ⟨le_rfl, fun v => by simp [dotProduct]⟩
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 : ℝ) * 1) • W_lm t + (1 : ℝ) • U_lm t := by
      intro t; ext r c; simp [W_lm, U_lm]
    have hh : ‖h‖ ≤ (1 / 2 : ℝ) := by
      have hsq : ‖h‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h]
      nlinarith [norm_nonneg h]
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    have hthresh : 2 * ((1 : ℝ) / 16) * (Real.log (4 : ℝ) + 2 * (1 / 2) / 1) ≤ 1 := by
      linarith
    have hth := muon_temp_ce_zloss_hessian_psd_and_ceiling (V := 4) (d := 2) (by norm_num)
      W_lm U_lm (η := 1) (lam := 1) (R₀ := 0) (R_h := 1 / 2) (β := 2) (α_z := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) hspec0 (by norm_num) (fun _ => by
        refine ⟨by norm_num, fun v => ?_⟩
        simp only [U_lm, Matrix.zero_mulVec, dotProduct_zero, one_pow, one_mul]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      hstep (by norm_num) (by norm_num) (fun _ => (1 / 4 : ℝ))
      (by rw [Fin.sum_univ_four]; norm_num) h hh
    exact ⟨hthresh, hth.2.2 hthresh⟩
  · intro e2 W_Q z Δq k x Win u p μ
    have hstep : ∀ t, W_Q (t + 1) = (1 - (1 : ℝ) * 1) • W_Q t + (1 : ℝ) • W_Q t := by
      intro t; ext r c; simp [W_Q]
    have hΔq : ‖Δq‖ ≤ (1 / 2 : ℝ) := by
      have hsq : ‖Δq‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Δq, e2]
      nlinarith [norm_nonneg Δq]
    have hk : ∀ j ∈ Win, ‖k j‖ ≤ (1 : ℝ) := fun _ _ => by
      have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [norm_nonneg (e2 ![1, 0])]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
      have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [norm_nonneg (e2 ![0, 1])]
    have hth := muon_swa_qk_input_jacobian_bound (T := 5) (d := 2) (d_k := 3) (d_v := 3) 1 3
      W_Q W_Q W_Q W_Q W_Q W_Q
      (η_q := 1) (lam_q := 1) (R_q0 := 1)
      (η_k := 1) (lam_k := 1) (R_k0 := 1)
      (η_v := 1) (lam_v := 1) (R_v0 := 1)
      (R_x := 1) (R_k := 1) (δ_q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32 (by norm_num)
      (fun _ => specLe_rectEmbed32) hstep
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32 (by norm_num)
      (fun _ => specLe_rectEmbed32) hstep
      (by norm_num) (by norm_num) (by norm_num) specLe_rectEmbed32 (by norm_num)
      (fun _ => specLe_rectEmbed32) hstep
      z Δq hΔq k x hk hx
    intro t
    have hb := hth.2.2 t
    have hval : (1 * 1 * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ)) /
        (Real.sqrt 2 * 1 * 1 * 1) * (1 / 2) = (1 / 2 : ℝ) := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [hmin]; field_simp [hs]
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
