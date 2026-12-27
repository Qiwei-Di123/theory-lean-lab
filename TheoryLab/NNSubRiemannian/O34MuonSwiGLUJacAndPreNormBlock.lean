import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.A33SiLUDerivSwiGLUJacAndPreNorm
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O33MuonSoftcapRMSNormAndQKV

/-!
# O34 (`O33 × A33 × O25 × O29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **165th Lean file!**):
# `Muon`-Trained Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer Residual Stack Stability & Full `RMSNorm-ε → SwiGLU` Residual Block Bound

Advances Round 25 (`A33 → O34 → D33 → M34`) by coupling `A33`
(`silu_deriv_and_lipschitz`, `swiglu_ffn_directional_jacobian`, `prenorm_residual_jacobian_bound`)
with `O25.muon_multistep_spectral_envelope`, `O29.rectMatToEuclLin`, and
`O33.muon_rmsnorm_linear_jacobian_chain`:

1. **`Muon`-Trained Dimension-Free `SwiGLU` Directional Jacobian
   (`muon_swiglu_directional_jacobian_bound`)**:
   - Rectangular `W_gate, W_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ`,
     `W_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ` inside `1/λ_g, 1/λ_u, 1/λ_d`:
     proves exact `HasDerivAt` and dimension-free
     `‖D_ffn t‖ ≤ (9 / 4) / (λ_d * λ_g * λ_u) * ‖u‖ * ‖v‖` for ALL `t : ℕ` (zero `√d_ff` factor)!

2. **`Muon` `Pre-Norm` `L`-Layer Residual Jacobian Stack
   (`muon_prenorm_residual_stack_jacobian`)**:
   - Couples `O33.muon_rmsnorm_linear_jacobian_chain` (`1/(λ √ε)`) with
     `A33.prenorm_residual_jacobian_bound` (`α = 1/L` depth scaling):
     proves exact `HasDerivAt`, single-block amplification
     `‖D_block t‖ ≤ (1 + L_F / (L * λ * r)) * ‖v‖ ≤ (1 + L_F / (L * λ * √ε)) * ‖v‖`,
     `L`-layer product cap `(1 + L_F / (L * λ * √ε)) ^ L ≤ exp (L_F / (λ * √ε))`,
     AND `L`-step Jacobian propagation bound `‖v_seq L‖ ≤ exp (L_F / (λ * √ε)) * ‖v_seq 0‖`
     for ANY `t : ℕ`!

3. **End-to-End `Muon` `RMSNorm-ε → SwiGLU` Residual Block
   (`muon_swiglu_prenorm_block_bound`)**:
   - Couples `A32.rmsnorm_eps_jacobian_and_contraction` (`‖D_rms‖ ≤ ‖v‖ / r ≤ ‖v‖ / √ε`),
     `A24.rmsnorm_eps_contraction_and_leakage` (`‖rmsNormEpsVec ε x‖ < 1`), and
     `muon_swiglu_directional_jacobian_bound` along the curved `rmsNormEpsVec ε (x + s • v)` path:
     proves exact `HasDerivAt` for
     `x + α • swigluFFN (W_g t) (W_u t) (W_d t) (rmsNormEpsVec ε (x + s • v))`,
     sharp bound `‖D_block t‖ ≤ (1 + |α| * (9 / 4) / (λ_d * λ_g * λ_u * r)) * ‖v‖`,
     uniform bound `‖D_block t‖ ≤ (1 + |α| * (9 / 4) / (λ_d * λ_g * λ_u * √ε)) * ‖v‖`,
     AND `1/L` depth cap `(1 + (9 / 4) / (L * λ_d * λ_g * λ_u * √ε)) ^ L ≤ exp ((9 / 4) / (λ_d * λ_g * λ_u * √ε))`
     for ALL `t : ℕ`!

4. **Concrete Quantitative Witnesses (`muon_swiglu_prenorm_o34_witness`)**:
   - Nonzero rectangular `W_gate ≠ W_up ∈ ℝ^{3 × 2}` and `W_down ∈ ℝ^{2 × 3}` inside `1/λ_*`
     (`λ_g = λ_u = 1, λ_d = 1/2`), nonzero `x = e ![1, 0], v = e ![0, 1] : EuclideanSpace ℝ (Fin 2)`:
     - `SwiGLU` directional Jacobian: `‖D_ffn t‖ ≤ 9 / 2`;
     - `Pre-Norm` `L = 4` stack (`λ = 1/2, L_F = 1, ε = 1`): `‖D_block t‖ ≤ 3 / 2` and `(3 / 2)^4 ≤ exp 2`;
     - End-to-end `Pre-Norm SwiGLU` block (`α = 1/4, ε = 1`): `‖D_block t‖ ≤ 17 / 8` and `(17 / 8)^4 ≤ exp (9 / 2)`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Muon`-Trained Dimension-Free `SwiGLU` Directional Jacobian (`O25 × O29 × A33`) -/

section MuonSwiGLUJac

/-- **O34 Theorem 1 (`Muon`-Trained Dimension-Free `SwiGLU` Directional Jacobian)**:
Couples `O25.muon_multistep_spectral_envelope` for rectangular `W_gate, W_up ∈ ℝ^{d_ff × d}` and
`W_down ∈ ℝ^{d × d_ff}` with `A33.swiglu_ffn_directional_jacobian`. Zero `√d_ff` factor! -/
theorem muon_swiglu_directional_jacobian_bound {d d_ff : ℕ}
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
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t v k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t v k)))
    (∀ t : ℕ, SpecLe (W_gate t) (1 / lam_g) ∧ SpecLe (W_up t) (1 / lam_u) ∧
      SpecLe (W_down t) (1 / lam_d)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ,
      ‖Dffn t‖ ≤ (9 / 4) / (lam_d * lam_g * lam_u) * ‖u‖ * ‖v‖) := by
  intro e Wg Wu Wd Dffn
  have hsg : ∀ t, SpecLe (W_gate t) (1 / lam_g) :=
    (muon_multistep_spectral_envelope W_gate U_gate hη_g hlam_g hηlam_g hWg0 hUg hstepG).2 hRg
  have hsu : ∀ t, SpecLe (W_up t) (1 / lam_u) :=
    (muon_multistep_spectral_envelope W_up U_up hη_u hlam_u hηlam_u hWu0 hUu hstepU).2 hRu
  have hsd : ∀ t, SpecLe (W_down t) (1 / lam_d) :=
    (muon_multistep_spectral_envelope W_down U_down hη_d hlam_d hηlam_d hWd0 hUd hstepD).2 hRd
  have hjac := fun t => swiglu_ffn_directional_jacobian (Wg t) (Wu t) (Wd t)
    (G := 1 / lam_g) (U := 1 / lam_u) (D := 1 / lam_d)
    (by positivity) (by positivity) (by positivity)
    (specLe_norm_rectMatToEuclLin (hsg t))
    (specLe_norm_rectMatToEuclLin (hsu t))
    (specLe_norm_rectMatToEuclLin (hsd t)) u v
  refine ⟨fun t => ⟨hsg t, hsu t, hsd t⟩, fun t => (hjac t).1, fun t => ?_⟩
  have hb := (hjac t).2
  have heq : (9 / 4) * (1 / lam_d) * (1 / lam_g) * (1 / lam_u) * ‖u‖ * ‖v‖ =
      (9 / 4) / (lam_d * lam_g * lam_u) * ‖u‖ * ‖v‖ := by
    field_simp [hlam_d.ne', hlam_g.ne', hlam_u.ne']
  rwa [heq] at hb

end MuonSwiGLUJac

/-! ### 2. `Muon` `Pre-Norm` `L`-Layer Residual Jacobian Stack (`O33 × A33`) -/

section MuonPreNormStack

/-- **O34 Theorem 2 (`Muon` `Pre-Norm` `L`-Layer Residual Jacobian Stack)**:
Couples `O33.muon_rmsnorm_linear_jacobian_chain` (`1/(λ √ε)`) with
`A33.prenorm_residual_jacobian_bound` (`α = 1/L` depth scaling). Proves exact single-block
`HasDerivAt`, sharp `1/(L λ r)` and uniform `1/(L λ √ε)` amplification bounds, the `L`-layer
exponential cap `(1 + L_F / (L λ √ε))^L ≤ exp (L_F / (λ √ε))`, and multi-layer propagation for
any sequence of layer tangent norms satisfying the per-block bound. -/
theorem muon_prenorm_residual_stack_jacobian {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L)
    (x v : EuclideanSpace ℝ (Fin d))
    (hG_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (D_F t) 0)
    (hG_bound : ∀ t : ℕ,
      ‖D_F t‖ ≤ L_F * ‖rectMatToEuclLin (W t)
        ((Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
          (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x))‖) :
    let α : ℝ := 1 / (L : ℝ)
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (1 / lam)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / (lam * Real.sqrt ε))) ∧
    (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) * ‖v_seq ℓ‖) →
      ‖v_seq L‖ ≤ Real.exp (L_F / (lam * Real.sqrt ε)) * ‖v_seq 0‖) := by
  intro α r Dblock
  have hchain := muon_rmsnorm_linear_jacobian_chain W U hη hlam hηlam hW0 hR₀ hU hstep hε x v
  have hspec := hchain.1
  set Drms : EuclideanSpace ℝ (Fin d) :=
    r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
  have hF_bd_rms : ∀ t : ℕ, ‖D_F t‖ ≤ (L_F / lam) * ‖Drms‖ := fun t => by
    have h1 := hG_bound t
    have h2 := specLe_norm_rectMatToEuclLin (hspec t) Drms
    have h3 : L_F * ‖rectMatToEuclLin (W t) Drms‖ ≤ L_F * ((1 / lam) * ‖Drms‖) :=
      mul_le_mul_of_nonneg_left h2 hLF
    linarith [show L_F * ((1 / lam) * ‖Drms‖) = (L_F / lam) * ‖Drms‖ by ring]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_abs : |α| = 1 / (L : ℝ) := abs_of_pos (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖x‖])
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ha33 := fun t => prenorm_residual_jacobian_bound
    (F := fun y => G t (rectMatToEuclLin (W t) y)) (D_F t)
    (ε := ε) (α := α) (L_F := L_F / lam) (L := L)
    hε (div_nonneg hLF hlam.le) hL x v (hG_deriv t) (hF_bd_rms t)
  have hdepth : (1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)) ^ L ≤
      Real.exp (L_F / (lam * Real.sqrt ε)) := by
    have h := (ha33 0).2.2
    have h1 : (L_F / lam) / ((L : ℝ) * Real.sqrt ε) = L_F / ((L : ℝ) * lam * Real.sqrt ε) := by
      field_simp [hlam.ne', hLpos.ne', hsqε_pos.ne']
    have h2 : (L_F / lam) / Real.sqrt ε = L_F / (lam * Real.sqrt ε) := by
      field_simp [hlam.ne', hsqε_pos.ne']
    rwa [h1, h2] at h
  refine ⟨hspec, fun t => (ha33 t).1, ?_, ?_, hdepth, ?_⟩
  · intro t
    have h1 := hchain.2.2.1 t
    have h2 : ‖D_F t‖ ≤ L_F * (‖v‖ / (lam * r)) :=
      le_trans (hG_bound t) (mul_le_mul_of_nonneg_left h1 hLF)
    calc ‖v + α • D_F t‖ ≤ ‖v‖ + ‖α • D_F t‖ := norm_add_le _ _
      _ = ‖v‖ + |α| * ‖D_F t‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ + (1 / (L : ℝ)) * (L_F * (‖v‖ / (lam * r))) := by
          rw [hα_abs]; linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (L : ℝ))]
      _ = (1 + L_F / ((L : ℝ) * lam * r)) * ‖v‖ := by
          field_simp [hLpos.ne', hlam.ne', hr_pos.ne']
  · intro t
    have h := (ha33 t).2.1
    have heq : |α| * (L_F / lam) / Real.sqrt ε = L_F / ((L : ℝ) * lam * Real.sqrt ε) := by
      rw [hα_abs]; field_simp [hLpos.ne', hlam.ne', hsqε_pos.ne']
    rwa [heq] at h
  · intro v_seq hv
    set C : ℝ := 1 + L_F / ((L : ℝ) * lam * Real.sqrt ε)
    have hC_nn : 0 ≤ C := by positivity
    have hind : ∀ k : ℕ, k ≤ L → ‖v_seq k‖ ≤ C ^ k * ‖v_seq 0‖ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        calc ‖v_seq (j + 1)‖
            ≤ C * ‖v_seq j‖ := hv j (by omega)
          _ ≤ C * (C ^ j * ‖v_seq 0‖) := mul_le_mul_of_nonneg_left (ih (by omega)) hC_nn
          _ = C ^ (j + 1) * ‖v_seq 0‖ := by ring
    exact le_trans (hind L le_rfl) (mul_le_mul_of_nonneg_right hdepth (norm_nonneg (v_seq 0)))

end MuonPreNormStack

/-! ### 3. End-to-End `Muon` `RMSNorm-ε → SwiGLU` Residual Block (`A32 × A24 × O34`) -/

section MuonSwiGLUPreNormBlock

/-- **O34 Theorem 3 (End-to-End `Muon` `RMSNorm-ε → SwiGLU` Residual Block)**:
Composes `rmsNormEpsVec ε (x + s • v)` with a `Muon`-trained rectangular `SwiGLU` FFN along the
actual curved normalization trajectory (not merely linearized). Proves exact `HasDerivAt`,
sharp `1 / (λ_d λ_g λ_u r)` and uniform `1 / (λ_d λ_g λ_u √ε)` Jacobian amplification bounds,
and `1/L` depth stability for ALL `t : ℕ` (zero `√d_ff` factor). -/
theorem muon_swiglu_prenorm_block_bound {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g η_u lam_u R_u η_d lam_d R_d ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g) (hRg : R_g ≤ 1 / lam_g) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u) (hRu : R_u ≤ 1 / lam_u) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d) (hRd : R_d ≤ 1 / lam_d) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let u : EuclideanSpace ℝ (Fin d) := rmsNormEpsVec ε x
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Wg : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_gate t)
    let Wu : ℕ → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      fun t => rectMatToEuclLin (W_up t)
    let Wd : ℕ → EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun t => rectMatToEuclLin (W_down t)
    let Dffn : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      Wd t (e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k)))
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • Dffn t
    let K : ℝ := (9 / 4) / (lam_d * lam_g * lam_u)
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K / Real.sqrt ε) * ‖v‖) ∧
    ((1 + K / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K / Real.sqrt ε)) := by
  intro e r u Drms Wg Wu Wd Dffn Dblock K
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  have hrms_deriv : HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) Drms 0 := hrms.1
  have hrms0 : rmsNormEpsVec ε (x + (0 : ℝ) • v) = u := by simp [u]
  have hu_lt1 : ‖u‖ < 1 := (rmsnorm_eps_contraction_and_leakage hε).1 x
  have hsw := muon_swiglu_directional_jacobian_bound W_gate U_gate W_up U_up W_down U_down
    hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD u Drms
  have hsilu_deriv := silu_deriv_and_lipschitz.1
  have hffn_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dffn t) 0 := by
    intro t
    set dmid : EuclideanSpace ℝ (Fin d_ff) :=
      e (fun k =>
        siluDeriv33 (Wg t u k) * (Wg t Drms k) * (Wu t u k) +
          silu28 (Wg t u k) * (Wu t Drms k))
    have hmid_deriv : HasDerivAt
        (fun s : ℝ => swigluVec28 (Wg t (rmsNormEpsVec ε (x + s • v)))
          (Wu t (rmsNormEpsVec ε (x + s • v)))) dmid 0 := by
      have hcoord : ∀ k : Fin d_ff,
          HasDerivAt (fun s : ℝ =>
            (swigluVec28 (Wg t (rmsNormEpsVec ε (x + s • v)))
              (Wu t (rmsNormEpsVec ε (x + s • v)))) k) (dmid k) 0 := by
        intro k
        let Lg : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
          (EuclideanSpace.proj k).comp (LinearMap.toContinuousLinearMap (Wg t))
        let Lu : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
          (EuclideanSpace.proj k).comp (LinearMap.toContinuousLinearMap (Wu t))
        have hg_d : HasDerivAt (fun s : ℝ => Wg t (rmsNormEpsVec ε (x + s • v)) k)
            (Wg t Drms k) 0 := by
          exact Lg.hasFDerivAt.comp_hasDerivAt 0 hrms_deriv
        have hp_d : HasDerivAt (fun s : ℝ => Wu t (rmsNormEpsVec ε (x + s • v)) k)
            (Wu t Drms k) 0 := by
          exact Lu.hasFDerivAt.comp_hasDerivAt 0 hrms_deriv
        have hsg_d : HasDerivAt (fun s : ℝ => silu28 (Wg t (rmsNormEpsVec ε (x + s • v)) k))
            (siluDeriv33 (Wg t u k) * Wg t Drms k) 0 := by
          have hd := (hsilu_deriv (Wg t (rmsNormEpsVec ε (x + (0 : ℝ) • v)) k)).comp 0 hg_d
          rwa [hrms0] at hd
        have hprod := hsg_d.mul hp_d
        exact hprod.congr_deriv (by rw [hrms0]; rfl)
      have hpi := hasDerivAt_pi.mpr hcoord
      let E : (Fin d_ff → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
        LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin d_ff → ℝ)).symm.toLinearMap
      exact E.hasFDerivAt.comp_hasDerivAt 0 hpi
    let Ld : EuclideanSpace ℝ (Fin d_ff) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap (Wd t)
    exact Ld.hasFDerivAt.comp_hasDerivAt 0 hmid_deriv
  have hK_nn : 0 ≤ K := by positivity
  have hDffn_le : ∀ t : ℕ, ‖Dffn t‖ ≤ K * ‖Drms‖ := fun t => by
    have h1 : ‖Dffn t‖ ≤ K * ‖u‖ * ‖Drms‖ := hsw.2.2 t
    have h2 : K * ‖u‖ * ‖Drms‖ ≤ K * 1 * ‖Drms‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_lt1.le hK_nn) (norm_nonneg Drms)
    linarith
  have ha33 := fun t => prenorm_residual_jacobian_bound
    (F := fun y => swigluFFN (Wg t) (Wu t) (Wd t) y) (Dffn t)
    (ε := ε) (α := α) (L_F := K) (L := L) hε hK_nn hL x v (hffn_deriv t) (hDffn_le t)
  refine ⟨fun t => (ha33 t).1, hDffn_le, ?_, fun t => (ha33 t).2.1, (ha33 0).2.2⟩
  intro t
  have hDrms_r : ‖Drms‖ ≤ ‖v‖ / r := hrms.2.2.2.2.1
  calc ‖v + α • Dffn t‖ ≤ ‖v‖ + ‖α • Dffn t‖ := norm_add_le _ _
    _ = ‖v‖ + |α| * ‖Dffn t‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖v‖ + |α| * (K * (‖v‖ / r)) := by
        linarith [mul_le_mul_of_nonneg_left
          (le_trans (hDffn_le t) (mul_le_mul_of_nonneg_left hDrms_r hK_nn)) (abs_nonneg α)]
    _ = (1 + |α| * K / r) * ‖v‖ := by ring

end MuonSwiGLUPreNormBlock

/-! ### 4. Concrete Quantitative Witnesses (`muon_swiglu_prenorm_o34_witness`) -/

section Witnesses

private def rectEmbed32O34 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private def rectSwap32O34 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0) then 1 else 0

private def rectProj23O34 : Matrix (Fin 2) (Fin 3) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_o34 : SpecLe rectEmbed32O34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32O34]
  norm_num

private lemma specLe_rectSwap32_o34 : SpecLe rectSwap32O34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectSwap32O34]
  norm_num; linarith

private lemma specLe_rectProj23_o34 : SpecLe rectProj23O34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec, rectProj23O34]
  norm_num; nlinarith [sq_nonneg (v 2)]

private lemma specLe_smul_o34 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **O34 Theorem 4 (Concrete Quantitative Witnesses — 165th Lean File!)**:
All 3 witnesses use **distinct nonzero rectangular matrices** `W_gate ≠ W_up ∈ ℝ^{3 × 2}`,
`W_down ∈ ℝ^{2 × 3}` and **nonzero vectors** `x = e ![1, 0], v = e ![0, 1] : EuclideanSpace ℝ (Fin 2)`:
1. `Muon SwiGLU` directional Jacobian (`λ_g = λ_u = 1, λ_d = 1/2`): `‖D_ffn t‖ ≤ 9 / 2`;
2. `Muon Pre-Norm` `L = 4` stack (`W ∈ ℝ^{3×2}, λ = 1/2, L_F = 1, ε = 1`): `‖D_block t‖ ≤ 3 / 2`
   and `(3 / 2)^4 ≤ exp 2`;
3. End-to-end `Muon RMSNorm-ε → SwiGLU` residual block (`α = 1/4, L = 4, ε = 1`):
   `‖D_block t‖ ≤ 17 / 8` and `(17 / 8)^4 ≤ exp (9 / 2)`! -/
theorem muon_swiglu_prenorm_o34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectEmbed32O34
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => rectSwap32O34
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ => (2 : ℝ) • rectProj23O34
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0) ∧
    (∀ t : ℕ,
      let Lwg := rectMatToEuclLin (Wg t)
      let Lwu := rectMatToEuclLin (Wu t)
      let Lwd := rectMatToEuclLin (Wd t)
      let Dffn := Lwd (e3 (fun k =>
        siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
      HasDerivAt (fun s : ℝ => swigluFFN Lwg Lwu Lwd (x + s • v)) Dffn 0 ∧
      ‖Dffn‖ ≤ 9 / 2) ∧
    (let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ => (2 : ℝ) • rectEmbed32O34
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23O34 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let D_F := G t (rectMatToEuclLin (W t) Drms)
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • G t (rectMatToEuclLin (W t) (rmsNormEpsVec 1 (x + s • v))))
         (v + (1 / (4 : ℝ)) • D_F) 0 ∧
       ‖v + (1 / (4 : ℝ)) • D_F‖ ≤ 3 / 2) ∧
     (3 / 2 : ℝ) ^ 4 ≤ Real.exp 2) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     (∀ t : ℕ,
       let Lwg := rectMatToEuclLin (Wg t)
       let Lwu := rectMatToEuclLin (Wu t)
       let Lwd := rectMatToEuclLin (Wd t)
       let Dffn := Lwd (e3 (fun k =>
         siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
       HasDerivAt (fun s : ℝ =>
         (x + s • v) + (1 / (4 : ℝ)) • swigluFFN Lwg Lwu Lwd (rmsNormEpsVec 1 (x + s • v)))
         (v + (1 / (4 : ℝ)) • Dffn) 0 ∧
       ‖v + (1 / (4 : ℝ)) • Dffn‖ ≤ 17 / 8) ∧
     (17 / 8 : ℝ) ^ 4 ≤ Real.exp (9 / 2)) := by
  intro e2 e3 Wg Wu Wd x v
  have hne : Wg 0 ≠ Wu 0 := by
    intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp [Wg, Wu, rectEmbed32O34, rectSwap32O34] at h00
  have hstepG : ∀ t : ℕ, rectEmbed32O34 =
      (1 - (1 : ℝ) * 1) • rectEmbed32O34 + (1 : ℝ) • rectEmbed32O34 := by
    intro t; ext r c; simp
  have hstepU : ∀ t : ℕ, rectSwap32O34 =
      (1 - (1 : ℝ) * 1) • rectSwap32O34 + (1 : ℝ) • rectSwap32O34 := by
    intro t; ext r c; simp
  have hWd_spec : SpecLe ((2 : ℝ) • rectProj23O34) 2 := by
    simpa using specLe_smul_o34 specLe_rectProj23_o34 (by norm_num : (0 : ℝ) ≤ 2)
  have hstepD : ∀ t : ℕ, ((2 : ℝ) • rectProj23O34) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectProj23O34) + (1 : ℝ) • rectProj23O34 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hW2_spec : SpecLe ((2 : ℝ) • rectEmbed32O34) 2 := by
    simpa using specLe_smul_o34 specLe_rectEmbed32_o34 (by norm_num : (0 : ℝ) ≤ 2)
  have hstep2 : ∀ t : ℕ, ((2 : ℝ) • rectEmbed32O34) =
      (1 - (1 : ℝ) * (1 / 2)) • ((2 : ℝ) • rectEmbed32O34) + (1 : ℝ) • rectEmbed32O34 := by
    intro t; ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
    nlinarith [norm_nonneg x]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, e2]
    nlinarith [norm_nonneg v]
  refine ⟨hne, ?_, ?_, ?_⟩
  · have hsw := muon_swiglu_directional_jacobian_bound
      Wg (fun _ => rectEmbed32O34) Wu (fun _ => rectSwap32O34) Wd (fun _ => rectProj23O34)
      (η_g := 1) (lam_g := 1) (R_g := 1)
      (η_u := 1) (lam_u := 1) (R_u := 1)
      (η_d := 1) (lam_d := 1 / 2) (R_d := 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      specLe_rectEmbed32_o34 (by norm_num) (fun _ => specLe_rectEmbed32_o34) hstepG
      specLe_rectSwap32_o34 (by norm_num) (fun _ => specLe_rectSwap32_o34) hstepU
      hWd_spec (by norm_num) (fun _ => specLe_rectProj23_o34) hstepD x v
    intro t
    refine ⟨hsw.2.1 t, (hsw.2.2 t).trans_eq (by rw [hx_norm, hv_norm]; norm_num)⟩
  · intro W G r Drms
    have hch := muon_rmsnorm_linear_jacobian_chain W (fun _ => rectEmbed32O34)
      (η := 1) (lam := 1 / 2) (R₀ := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW2_spec (by norm_num) (fun _ => specLe_rectEmbed32_o34) hstep2 (by norm_num) x v
    have hG_deriv : ∀ t : ℕ,
        HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (W t) (rmsNormEpsVec 1 (x + s • v))))
          (G t (rectMatToEuclLin (W t) Drms)) 0 := fun t => by
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.toContinuousLinearMap (rectMatToEuclLin rectProj23O34)
      exact L.hasFDerivAt.comp_hasDerivAt 0 (hch.2.1 t)
    have hG_bd : ∀ t : ℕ,
        ‖G t (rectMatToEuclLin (W t) Drms)‖ ≤ 1 * ‖rectMatToEuclLin (W t) Drms‖ := fun t =>
      specLe_norm_rectMatToEuclLin specLe_rectProj23_o34 _
    have hst := muon_prenorm_residual_stack_jacobian (L := 4) W (fun _ => rectEmbed32O34) G
      (fun t => G t (rectMatToEuclLin (W t) Drms))
      (η := 1) (lam := 1 / 2) (R₀ := 2) (ε := 1) (L_F := 1)
      (by norm_num) (by norm_num) (by norm_num) hW2_spec (by norm_num)
      (fun _ => specLe_rectEmbed32_o34) hstep2 (by norm_num) (by norm_num) (by norm_num)
      x v hG_deriv hG_bd
    refine ⟨fun t => ⟨?_, ?_⟩, ?_⟩
    · simpa only [Nat.cast_ofNat] using hst.2.1 t
    · have hb := hst.2.2.2.1 t
      rw [hv_norm, Real.sqrt_one] at hb
      norm_num at hb ⊢
      exact hb
    · have hd := hst.2.2.2.2.1
      rw [Real.sqrt_one] at hd
      norm_num at hd ⊢
      exact hd
  · intro r u Drms
    have hbl := muon_swiglu_prenorm_block_bound (L := 4)
      Wg (fun _ => rectEmbed32O34) Wu (fun _ => rectSwap32O34) Wd (fun _ => rectProj23O34)
      (η_g := 1) (lam_g := 1) (R_g := 1)
      (η_u := 1) (lam_u := 1) (R_u := 1)
      (η_d := 1) (lam_d := 1 / 2) (R_d := 2)
      (ε := 1) (α := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      specLe_rectEmbed32_o34 (by norm_num) (fun _ => specLe_rectEmbed32_o34) hstepG
      specLe_rectSwap32_o34 (by norm_num) (fun _ => specLe_rectSwap32_o34) hstepU
      hWd_spec (by norm_num) (fun _ => specLe_rectProj23_o34) hstepD
      (by norm_num) (by norm_num) x v
    refine ⟨fun t => ⟨hbl.1 t, ?_⟩, ?_⟩
    · exact (hbl.2.2.2.1 t).trans_eq (by rw [hv_norm, Real.sqrt_one]; norm_num)
    · have hd := hbl.2.2.2.2
      rw [Real.sqrt_one] at hd
      norm_num at hd ⊢
      exact hd

end Witnesses

end TheoryLab.NNSubRiemannian
