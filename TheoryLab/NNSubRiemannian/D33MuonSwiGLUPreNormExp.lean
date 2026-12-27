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
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O33MuonSoftcapRMSNormAndQKV
import TheoryLab.NNSubRiemannian.O34MuonSwiGLUJacAndPreNormBlock

/-!
# D33 (`D32 × D24 × O34 × A33` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **166th Lean file!**):
# Exponential-Rate `Muon` Dimension-Free `SwiGLU` Jacobian, `Pre-Norm` `L`-Layer Stack Entry Rate & End-to-End `RMSNorm-ε → SwiGLU` Block Convergence

Lifts Round-25 `O34` from inside the `1/λ_*` absorbing balls to arbitrary rectangular
initializations outside them (`1 / λ_* ≤ R_*0`):

1. **`muon_swiglu_jacobian_exp_rate`**:
   - Rectangular `W_gate, W_up ∈ ℝ^{d_ff × d}`, `W_down ∈ ℝ^{d × d_ff}` starting outside `1/λ_*`:
     exact `HasDerivAt`, `‖D_ffn t‖ ≤ (9 / 4) * B_d t * B_g t * B_u t * ‖u‖ * ‖v‖` (zero `√d_ff`!),
     and triple ball-entry bound `(9 / 4) * (1/λ_d + ε_d) * (1/λ_g + ε_g) * (1/λ_u + ε_u) * ‖u‖ * ‖v‖`!

2. **`muon_prenorm_stack_exp_rate`**:
   - Rectangular `W ∈ ℝ^{m × d}` starting outside `1/λ` (`1/λ ≤ R₀`), `α = 1/L`:
     exact `HasDerivAt`, sharp `1 + L_F * B t / (L * r)` and uniform `1 + L_F * B t / (L * √ε)`
     bounds, `(1 + L_F * B t / (L * √ε)) ^ L ≤ exp (L_F * B t / √ε)`, AND ball-entry `L`-step
     propagation `‖v_seq L‖ ≤ exp (L_F * (1/λ + ε_w) / √ε) * ‖v_seq 0‖`!

3. **`muon_swiglu_prenorm_block_exp_rate`**:
   - All 3 rectangular `SwiGLU` families starting outside `1/λ_*` along the curved
     `rmsNormEpsVec ε (x + s • v)` trajectory: `K t = (9/4) * B_d t * B_g t * B_u t`,
     exact `HasDerivAt`, `‖D_block t‖ ≤ (1 + |α| * K t / r) * ‖v‖ ≤ (1 + |α| * K t / √ε) * ‖v‖`,
     depth cap `(1 + K t / (L * √ε))^L ≤ exp (K t / √ε)`, AND triple ball-entry certificate!

4. **Concrete Quantitative Witnesses (`muon_swiglu_prenorm_d33_witness`)**:
   - Distinct nonzero rectangular `W_gate ≠ W_up ∈ ℝ^{3 × 2}`, `W_down ∈ ℝ^{2 × 3}` initialized
     **strictly outside** their absorbing balls (`¬ SpecLe (W_g 0) 1`, `¬ SpecLe (W_d 0) 2`,
     `t = 2`, nonzero `x = e ![1, 0], v = e ![0, 1]`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` Dimension-Free `SwiGLU` Jacobian (`D24 × O34 × A33`) -/

section MuonSwiGLUExp

/-- **D33 Theorem 1 (Exponential-Rate `Muon` Dimension-Free `SwiGLU` Directional Jacobian)**:
Rectangular `W_gate, W_up ∈ ℝ^{d_ff × d}`, `W_down ∈ ℝ^{d × d_ff}` starting outside `1/λ_*`.
Zero `√d_ff` dependence! -/
theorem muon_swiglu_jacobian_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 : ℝ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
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
    (∀ t : ℕ, SpecLe (W_gate t) (B_g t) ∧ SpecLe (W_up t) (B_u t) ∧ SpecLe (W_down t) (B_d t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ (9 / 4) * B_d t * B_g t * B_u t * ‖u‖ * ‖v‖) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      ‖Dffn t‖ ≤ (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) * ‖u‖ * ‖v‖) := by
  intro e B_g B_u B_d Wg Wu Wd Dffn
  have heG := muon_excess_spectral_exp_rate W_gate U_gate hη_g hlam_g hηlam_g hWg0 hUg hstepG hRg0
  have heU := muon_excess_spectral_exp_rate W_up U_up hη_u hlam_u hηlam_u hWu0 hUu hstepU hRu0
  have heD := muon_excess_spectral_exp_rate W_down U_down hη_d hlam_d hηlam_d hWd0 hUd hstepD hRd0
  have hbd_at : ∀ t : ℕ, ∀ bg bu bd : ℝ,
      SpecLe (W_gate t) bg → SpecLe (W_up t) bu → SpecLe (W_down t) bd →
      HasDerivAt (fun s : ℝ => swigluFFN (Wg t) (Wu t) (Wd t) (u + s • v)) (Dffn t) 0 ∧
      ‖Dffn t‖ ≤ (9 / 4) * bd * bg * bu * ‖u‖ * ‖v‖ := fun t bg bu bd hG hU hD =>
    swiglu_ffn_directional_jacobian (Wg t) (Wu t) (Wd t) hG.1 hU.1 hD.1
      (specLe_norm_rectMatToEuclLin hG) (specLe_norm_rectMatToEuclLin hU)
      (specLe_norm_rectMatToEuclLin hD) u v
  exact ⟨fun t => ⟨heG.2.1 t, heU.2.1 t, heD.2.1 t⟩,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).1,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).2,
    fun t ε_g ε_u ε_d hε_g hε_u hε_d hg hu hd =>
      (hbd_at t (1 / lam_g + ε_g) (1 / lam_u + ε_u) (1 / lam_d + ε_d)
        (heG.2.2 t ε_g hε_g hg) (heU.2.2 t ε_u hε_u hu) (heD.2.2 t ε_d hε_d hd)).2⟩

end MuonSwiGLUExp

/-! ### 2. Exponential-Rate `Muon` `Pre-Norm` `L`-Layer Stack (`D32 × O34 × A33`) -/

section MuonPreNormStackExp

/-- **D33 Theorem 2 (Exponential-Rate `Muon` `Pre-Norm` `L`-Layer Residual Stack)**:
Rectangular `W ∈ ℝ^{m × d}` starting outside `1/λ` (`1/λ ≤ R₀`), `α = 1/L`. -/
theorem muon_prenorm_stack_exp_rate {m d L : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (D_F : ℕ → EuclideanSpace ℝ (Fin d))
    {η lam R₀ ε L_F : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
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
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Dblock : ℕ → EuclideanSpace ℝ (Fin d) := fun t => v + α • D_F t
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * r)) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) * ‖v‖) ∧
    (∀ t : ℕ, (1 + L_F * B t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤
      Real.exp (L_F * B t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      let Be : ℝ := 1 / lam + ε_w
      ‖Dblock t‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * Be / Real.sqrt ε) ∧
      (∀ v_seq : ℕ → EuclideanSpace ℝ (Fin d),
        (∀ ℓ < L, ‖v_seq (ℓ + 1)‖ ≤ (1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)) * ‖v_seq ℓ‖) →
        ‖v_seq L‖ ≤ Real.exp (L_F * Be / Real.sqrt ε) * ‖v_seq 0‖)) := by
  intro α r B Dblock
  have hexp := muon_excess_spectral_exp_rate W U hη hlam hηlam hW0 hU hstep hR₀
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  set Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_abs : |α| = 1 / (L : ℝ) := abs_of_pos (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖x‖])
  have hsqε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hbd_at : ∀ t : ℕ, ∀ bw : ℝ, SpecLe (W t) bw →
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • G t (rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))))
        (Dblock t) 0 ∧
      ‖Dblock t‖ ≤ (1 + L_F * bw / ((L : ℝ) * r)) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + L_F * bw / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ ∧
      (1 + L_F * bw / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F * bw / Real.sqrt ε) := by
    intro t bw hsp
    have hF_rms : ‖D_F t‖ ≤ (L_F * bw) * ‖Drms‖ := by
      have h1 := hG_bound t
      have h2 := mul_le_mul_of_nonneg_left (specLe_norm_rectMatToEuclLin hsp Drms) hLF
      linarith
    have ha33 := prenorm_residual_jacobian_bound
      (F := fun y => G t (rectMatToEuclLin (W t) y)) (D_F t)
      (ε := ε) (α := α) (L_F := L_F * bw) (L := L)
      hε (mul_nonneg hLF hsp.1) hL x v (hG_deriv t) hF_rms
    have hsharp : ‖Dblock t‖ ≤ (1 + L_F * bw / ((L : ℝ) * r)) * ‖v‖ := by
      have h1 : ‖D_F t‖ ≤ (L_F * bw) * (‖v‖ / r) :=
        le_trans hF_rms (mul_le_mul_of_nonneg_left hrms.2.2.2.2.1 (mul_nonneg hLF hsp.1))
      calc ‖v + α • D_F t‖ ≤ ‖v‖ + ‖α • D_F t‖ := norm_add_le _ _
        _ = ‖v‖ + |α| * ‖D_F t‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ + (1 / (L : ℝ)) * ((L_F * bw) * (‖v‖ / r)) := by
            rw [hα_abs]; linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (L : ℝ))]
        _ = (1 + L_F * bw / ((L : ℝ) * r)) * ‖v‖ := by field_simp [hLpos.ne', hr_pos.ne']
    have hunif : ‖Dblock t‖ ≤ (1 + L_F * bw / ((L : ℝ) * Real.sqrt ε)) * ‖v‖ := by
      have h := ha33.2.1
      have heq : |α| * (L_F * bw) / Real.sqrt ε = L_F * bw / ((L : ℝ) * Real.sqrt ε) := by
        rw [hα_abs]; field_simp [hLpos.ne', hsqε_pos.ne']
      rwa [heq] at h
    exact ⟨ha33.1, hsharp, hunif, ha33.2.2⟩
  refine ⟨hexp.2.1,
    fun t => (hbd_at t (B t) (hexp.2.1 t)).1,
    fun t => (hbd_at t (B t) (hexp.2.1 t)).2.1,
    fun t => (hbd_at t (B t) (hexp.2.1 t)).2.2.1,
    fun t => (hbd_at t (B t) (hexp.2.1 t)).2.2.2, ?_⟩
  intro t ε_w hε_w hentry Be
  have hsp : SpecLe (W t) Be := hexp.2.2 t ε_w hε_w hentry
  have h := hbd_at t Be hsp
  refine ⟨h.2.2.1, h.2.2.2, fun v_seq hv => ?_⟩
  set C : ℝ := 1 + L_F * Be / ((L : ℝ) * Real.sqrt ε)
  have hC_nn : 0 ≤ C := by have := hsp.1; positivity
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
  exact le_trans (hind L le_rfl) (mul_le_mul_of_nonneg_right h.2.2.2 (norm_nonneg (v_seq 0)))

end MuonPreNormStackExp

/-! ### 3. Exponential-Rate End-to-End `Muon` `RMSNorm-ε → SwiGLU` Residual Block -/

section MuonSwiGLUPreNormExp

/-- **D33 Theorem 3 (Exponential-Rate End-to-End `Muon` `RMSNorm-ε → SwiGLU` Residual Block)**:
All 3 rectangular `SwiGLU` families start outside `1/λ_*` (`1/λ_* ≤ R_*0`), composed along the
actual curved `rmsNormEpsVec ε (x + s • v)` trajectory! Zero `√d_ff` factor. -/
theorem muon_swiglu_prenorm_block_exp_rate {d d_ff : ℕ}
    (W_gate U_gate W_up U_up : ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    {η_g lam_g R_g0 η_u lam_u R_u0 η_d lam_d R_d0 ε α : ℝ} {L : ℕ}
    (hη_g : 0 < η_g) (hlam_g : 0 < lam_g) (hηlam_g : η_g * lam_g ≤ 1)
    (hη_u : 0 < η_u) (hlam_u : 0 < lam_u) (hηlam_u : η_u * lam_u ≤ 1)
    (hη_d : 0 < η_d) (hlam_d : 0 < lam_d) (hηlam_d : η_d * lam_d ≤ 1)
    (hWg0 : SpecLe (W_gate 0) R_g0) (hRg0 : 1 / lam_g ≤ R_g0) (hUg : ∀ t, SpecLe (U_gate t) 1)
    (hstepG : ∀ t, W_gate (t + 1) = (1 - η_g * lam_g) • W_gate t + η_g • U_gate t)
    (hWu0 : SpecLe (W_up 0) R_u0) (hRu0 : 1 / lam_u ≤ R_u0) (hUu : ∀ t, SpecLe (U_up t) 1)
    (hstepU : ∀ t, W_up (t + 1) = (1 - η_u * lam_u) • W_up t + η_u • U_up t)
    (hWd0 : SpecLe (W_down 0) R_d0) (hRd0 : 1 / lam_d ≤ R_d0) (hUd : ∀ t, SpecLe (U_down t) 1)
    (hstepD : ∀ t, W_down (t + 1) = (1 - η_d * lam_d) • W_down t + η_d • U_down t)
    (hε : 0 < ε) (hL : 1 ≤ L) (x v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g0 - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u0 - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d0 - 1 / lam_d)
    let K : ℕ → ℝ := fun t => (9 / 4) * B_d t * B_g t * B_u t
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
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0) ∧
    (∀ t : ℕ, ‖Dffn t‖ ≤ K t * ‖Drms‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / r) * ‖v‖) ∧
    (∀ t : ℕ, ‖Dblock t‖ ≤ (1 + |α| * K t / Real.sqrt ε) * ‖v‖) ∧
    (∀ t : ℕ, (1 + K t / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (K t / Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_g ε_u ε_d : ℝ, 0 < ε_g → 0 < ε_u → 0 < ε_d →
      R_g0 - 1 / lam_g ≤ ε_g * Real.exp ((t : ℝ) * (η_g * lam_g)) →
      R_u0 - 1 / lam_u ≤ ε_u * Real.exp ((t : ℝ) * (η_u * lam_u)) →
      R_d0 - 1 / lam_d ≤ ε_d * Real.exp ((t : ℝ) * (η_d * lam_d)) →
      let Ke : ℝ := (9 / 4) * (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u)
      ‖Dblock t‖ ≤ (1 + |α| * Ke / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * Ke / Real.sqrt ε) * ‖v‖ ∧
      (1 + Ke / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (Ke / Real.sqrt ε)) := by
  intro e B_g B_u B_d K r u Drms Wg Wu Wd Dffn Dblock
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  have hrms_deriv : HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) Drms 0 := hrms.1
  have hrms0 : rmsNormEpsVec ε (x + (0 : ℝ) • v) = u := by simp [u]
  have hu_lt1 : ‖u‖ < 1 := (rmsnorm_eps_contraction_and_leakage hε).1 x
  have heG := muon_excess_spectral_exp_rate W_gate U_gate hη_g hlam_g hηlam_g hWg0 hUg hstepG hRg0
  have heU := muon_excess_spectral_exp_rate W_up U_up hη_u hlam_u hηlam_u hWu0 hUu hstepU hRu0
  have heD := muon_excess_spectral_exp_rate W_down U_down hη_d hlam_d hηlam_d hWd0 hUd hstepD hRd0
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
            (Wg t Drms k) 0 := Lg.hasFDerivAt.comp_hasDerivAt 0 hrms_deriv
        have hp_d : HasDerivAt (fun s : ℝ => Wu t (rmsNormEpsVec ε (x + s • v)) k)
            (Wu t Drms k) 0 := Lu.hasFDerivAt.comp_hasDerivAt 0 hrms_deriv
        have hsg_d : HasDerivAt (fun s : ℝ => silu28 (Wg t (rmsNormEpsVec ε (x + s • v)) k))
            (siluDeriv33 (Wg t u k) * Wg t Drms k) 0 := by
          have hd := (hsilu_deriv (Wg t (rmsNormEpsVec ε (x + (0 : ℝ) • v)) k)).comp 0 hg_d
          rwa [hrms0] at hd
        exact (hsg_d.mul hp_d).congr_deriv (by rw [hrms0]; rfl)
      have hpi := hasDerivAt_pi.mpr hcoord
      let E : (Fin d_ff → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
        LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin d_ff → ℝ)).symm.toLinearMap
      exact E.hasFDerivAt.comp_hasDerivAt 0 hpi
    let Ld : EuclideanSpace ℝ (Fin d_ff) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap (Wd t)
    exact Ld.hasFDerivAt.comp_hasDerivAt 0 hmid_deriv
  have hbd_at : ∀ t : ℕ, ∀ bg bu bd : ℝ,
      SpecLe (W_gate t) bg → SpecLe (W_up t) bu → SpecLe (W_down t) bd →
      let kt : ℝ := (9 / 4) * bd * bg * bu
      HasDerivAt (fun s : ℝ =>
        (x + s • v) + α • swigluFFN (Wg t) (Wu t) (Wd t) (rmsNormEpsVec ε (x + s • v)))
        (Dblock t) 0 ∧
      ‖Dffn t‖ ≤ kt * ‖Drms‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * kt / r) * ‖v‖ ∧
      ‖Dblock t‖ ≤ (1 + |α| * kt / Real.sqrt ε) * ‖v‖ ∧
      (1 + kt / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (kt / Real.sqrt ε) := by
    intro t bg bu bd hG hU hD kt
    have hkt_nn : 0 ≤ kt := by have := hG.1; have := hU.1; have := hD.1; positivity
    have hsw := (swiglu_ffn_directional_jacobian (Wg t) (Wu t) (Wd t) hG.1 hU.1 hD.1
      (specLe_norm_rectMatToEuclLin hG) (specLe_norm_rectMatToEuclLin hU)
      (specLe_norm_rectMatToEuclLin hD) u Drms).2
    have hDffn : ‖Dffn t‖ ≤ kt * ‖Drms‖ := by
      have h1 : ‖Dffn t‖ ≤ kt * ‖u‖ * ‖Drms‖ := hsw
      have h2 : kt * ‖u‖ * ‖Drms‖ ≤ kt * 1 * ‖Drms‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_lt1.le hkt_nn) (norm_nonneg Drms)
      linarith
    have ha33 := prenorm_residual_jacobian_bound
      (F := fun y => swigluFFN (Wg t) (Wu t) (Wd t) y) (Dffn t)
      (ε := ε) (α := α) (L_F := kt) (L := L) hε hkt_nn hL x v (hffn_deriv t) hDffn
    have hsharp : ‖Dblock t‖ ≤ (1 + |α| * kt / r) * ‖v‖ := by
      calc ‖v + α • Dffn t‖ ≤ ‖v‖ + ‖α • Dffn t‖ := norm_add_le _ _
        _ = ‖v‖ + |α| * ‖Dffn t‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖v‖ + |α| * (kt * (‖v‖ / r)) := by
            linarith [mul_le_mul_of_nonneg_left
              (le_trans hDffn (mul_le_mul_of_nonneg_left hrms.2.2.2.2.1 hkt_nn)) (abs_nonneg α)]
        _ = (1 + |α| * kt / r) * ‖v‖ := by ring
    exact ⟨ha33.1, hDffn, hsharp, ha33.2.1, ha33.2.2⟩
  refine ⟨fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).1,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).2.1,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).2.2.1,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).2.2.2.1,
    fun t => (hbd_at t (B_g t) (B_u t) (B_d t) (heG.2.1 t) (heU.2.1 t) (heD.2.1 t)).2.2.2.2, ?_⟩
  intro t ε_g ε_u ε_d hε_g hε_u hε_d hg hu hd Ke
  have h := hbd_at t (1 / lam_g + ε_g) (1 / lam_u + ε_u) (1 / lam_d + ε_d)
    (heG.2.2 t ε_g hε_g hg) (heU.2.2 t ε_u hε_u hu) (heD.2.2 t ε_d hε_d hd)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end MuonSwiGLUPreNormExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_swiglu_prenorm_d33_witness`) -/

section Witnesses

private def rectEmbed32D33 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private def rectSwap32D33 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if (r.val = 0 ∧ c.val = 1) ∨ (r.val = 1 ∧ c.val = 0) then 1 else 0

private def rectProj23D33 : Matrix (Fin 2) (Fin 3) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_d33 : SpecLe rectEmbed32D33 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32D33]
  norm_num

private lemma specLe_rectSwap32_d33 : SpecLe rectSwap32D33 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectSwap32D33]
  norm_num; linarith

private lemma specLe_rectProj23_d33 : SpecLe rectProj23D33 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    Matrix.mulVec, rectProj23D33]
  norm_num; nlinarith [sq_nonneg (v 2)]

private lemma specLe_smul_d33 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **D33 Theorem 4 (Concrete Quantitative Witnesses — 166th Lean File!)**:
All 3 witnesses use **distinct nonzero rectangular matrices `W_gate ≠ W_up ∈ ℝ^{3 × 2}`,
`W_down ∈ ℝ^{2 × 3}` initialized STRICTLY OUTSIDE their absorbing balls** (`¬ SpecLe (W_g 0) 1`,
`¬ SpecLe (W_d 0) 2`, decaying geometrically across `t = 0 → 1 → 2`) and nonzero
`x = e ![1, 0], v = e ![0, 1] : EuclideanSpace ℝ (Fin 2)`:
1. `SwiGLU` Jacobian at `t = 2` (`ε_g = ε_u = 1/2, ε_d = 1`): `‖D_ffn 2‖ ≤ 243 / 16`;
2. `Pre-Norm` `L = 4` stack at `t = 2` (`W_lin 0 = 4 • E, λ = 1/2, ε_w = 1, L_F = 1, ε = 1`):
   `‖D_block 2‖ ≤ 7 / 4` and `(7 / 4)^4 ≤ exp 3`;
3. End-to-end `RMSNorm-ε → SwiGLU` block at `t = 2` (`α = 1/4, L = 4, ε = 1`):
   `‖D_block 2‖ ≤ 307 / 64` and `(1 + 243 / 64)^4 ≤ exp (243 / 16)`! -/
theorem muon_swiglu_prenorm_d33_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    let Wg : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectEmbed32D33
    let Wu : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • rectSwap32D33
    let Wd : ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectProj23D33
    let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    (Wg 0 ≠ Wu 0 ∧ ¬ SpecLe (Wg 0) 1 ∧ ¬ SpecLe (Wd 0) 2) ∧
    (let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg x k) * (Lwg v k) * (Lwu x k) + silu28 (Lwg x k) * (Lwu v k)))
     ‖Dffn2‖ ≤ 243 / 16) ∧
    (let Wl : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D33
     let G : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
       fun _ y => rectMatToEuclLin rectProj23D33 y
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let D_F2 := G 2 (rectMatToEuclLin (Wl 2) Drms)
     ‖v + (1 / (4 : ℝ)) • D_F2‖ ≤ 7 / 4 ∧ (7 / 4 : ℝ) ^ 4 ≤ Real.exp 3) ∧
    (let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let u := rmsNormEpsVec 1 x
     let Drms := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
     let Lwg := rectMatToEuclLin (Wg 2)
     let Lwu := rectMatToEuclLin (Wu 2)
     let Lwd := rectMatToEuclLin (Wd 2)
     let Dffn2 := Lwd (e3 (fun k =>
       siluDeriv33 (Lwg u k) * (Lwg Drms k) * (Lwu u k) + silu28 (Lwg u k) * (Lwu Drms k)))
     ‖v + (1 / (4 : ℝ)) • Dffn2‖ ≤ 307 / 64 ∧
     (1 + (243 / 64 : ℝ)) ^ 4 ≤ Real.exp (243 / 16)) := by
  intro e2 e3 Wg Wu Wd x v
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hne : Wg 0 ≠ Wu 0 := by
    intro h
    have h00 := congrArg (fun M => M 0 0) h
    simp [Wg, Wu, rectEmbed32D33, rectSwap32D33] at h00
  have houtG : ¬ SpecLe (Wg 0) 1 := by
    intro h
    have h2 := h.2 ![1, 0]
    simp [Wg, rectEmbed32D33, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at h2
    norm_num at h2
  have houtD : ¬ SpecLe (Wd 0) 2 := by
    intro h
    have h2 := h.2 ![1, 0, 0]
    simp [Wd, rectProj23D33, dotProduct, Fin.sum_univ_three, Matrix.mulVec] at h2
    norm_num at h2
  have hWg0 : SpecLe (Wg 0) 2 := by
    have heq : Wg 0 = (2 : ℝ) • rectEmbed32D33 := by simp [Wg]; norm_num
    rw [heq]; simpa using specLe_smul_d33 specLe_rectEmbed32_d33 (by norm_num : (0 : ℝ) ≤ 2)
  have hWu0 : SpecLe (Wu 0) 2 := by
    have heq : Wu 0 = (2 : ℝ) • rectSwap32D33 := by simp [Wu]; norm_num
    rw [heq]; simpa using specLe_smul_d33 specLe_rectSwap32_d33 (by norm_num : (0 : ℝ) ≤ 2)
  have hWd0 : SpecLe (Wd 0) 4 := by
    have heq : Wd 0 = (4 : ℝ) • rectProj23D33 := by simp [Wd]; norm_num
    rw [heq]; simpa using specLe_smul_d33 specLe_rectProj23_d33 (by norm_num : (0 : ℝ) ≤ 4)
  have hstepG : ∀ t : ℕ, Wg (t + 1) = (1 - (1 / 2 : ℝ) * 1) • Wg t + (1 / 2 : ℝ) • rectEmbed32D33 := by
    intro t; ext r c; simp only [Wg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepU : ∀ t : ℕ, Wu (t + 1) = (1 - (1 / 2 : ℝ) * 1) • Wu t + (1 / 2 : ℝ) • rectSwap32D33 := by
    intro t; ext r c; simp only [Wu, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepD : ∀ t : ℕ, Wd (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • Wd t + (1 : ℝ) • rectProj23D33 := by
    intro t; ext r c; simp only [Wd, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
    nlinarith [norm_nonneg x]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, e2]
    nlinarith [norm_nonneg v]
  have hg_entry : (2 : ℝ) - 1 / 1 ≤ (1 / 2) * Real.exp (((2 : ℕ) : ℝ) * ((1 / 2) * 1)) := by
    norm_num; linarith
  have hd_entry : (4 : ℝ) - 1 / (1 / 2) ≤ (1 : ℝ) * Real.exp (((2 : ℕ) : ℝ) * ((1 : ℝ) * (1 / 2))) := by
    norm_num; linarith
  refine ⟨⟨hne, houtG, houtD⟩, ?_, ?_, ?_⟩
  · have hsw := muon_swiglu_jacobian_exp_rate
      Wg (fun _ => rectEmbed32D33) Wu (fun _ => rectSwap32D33) Wd (fun _ => rectProj23D33)
      (η_g := 1 / 2) (lam_g := 1) (R_g0 := 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u0 := 2)
      (η_d := 1) (lam_d := 1 / 2) (R_d0 := 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hWg0 (by norm_num) (fun _ => specLe_rectEmbed32_d33) hstepG
      hWu0 (by norm_num) (fun _ => specLe_rectSwap32_d33) hstepU
      hWd0 (by norm_num) (fun _ => specLe_rectProj23_d33) hstepD x v
    exact (hsw.2.2.2 2 (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      hg_entry hg_entry hd_entry).trans_eq (by rw [hx_norm, hv_norm]; norm_num)
  · intro Wl G r Drms D_F2
    have hWl0 : SpecLe (Wl 0) 4 := by
      have heq : Wl 0 = (4 : ℝ) • rectEmbed32D33 := by simp [Wl]; norm_num
      rw [heq]; simpa using specLe_smul_d33 specLe_rectEmbed32_d33 (by norm_num : (0 : ℝ) ≤ 4)
    have hstepL : ∀ t : ℕ, Wl (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • Wl t + (1 : ℝ) • rectEmbed32D33 := by
      intro t; ext r c; simp only [Wl, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
    have hrms := rmsnorm_eps_jacobian_and_contraction (by norm_num : (0 : ℝ) < 1) x v
    have hG_deriv : ∀ t : ℕ,
        HasDerivAt (fun s : ℝ => G t (rectMatToEuclLin (Wl t) (rmsNormEpsVec 1 (x + s • v))))
          (G t (rectMatToEuclLin (Wl t) Drms)) 0 := fun t => by
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.toContinuousLinearMap ((rectMatToEuclLin rectProj23D33).comp (rectMatToEuclLin (Wl t)))
      exact L.hasFDerivAt.comp_hasDerivAt 0 hrms.1
    have hG_bd : ∀ t : ℕ,
        ‖G t (rectMatToEuclLin (Wl t) Drms)‖ ≤ 1 * ‖rectMatToEuclLin (Wl t) Drms‖ := fun t =>
      specLe_norm_rectMatToEuclLin specLe_rectProj23_d33 _
    have hst := muon_prenorm_stack_exp_rate (L := 4) Wl (fun _ => rectEmbed32D33) G
      (fun t => G t (rectMatToEuclLin (Wl t) Drms))
      (η := 1) (lam := 1 / 2) (R₀ := 4) (ε := 1) (L_F := 1)
      (by norm_num) (by norm_num) (by norm_num) hWl0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d33) hstepL (by norm_num) (by norm_num) (by norm_num)
      x v hG_deriv hG_bd
    have hent := hst.2.2.2.2.2 2 1 (by norm_num) hd_entry
    exact ⟨hent.1.trans_eq (by rw [hv_norm, Real.sqrt_one]; norm_num),
      by have h2 := hent.2.1; rw [Real.sqrt_one] at h2; norm_num at h2 ⊢; exact h2⟩
  · intro r u Drms Lwg Lwu Lwd Dffn2
    have hbl := muon_swiglu_prenorm_block_exp_rate (L := 4)
      Wg (fun _ => rectEmbed32D33) Wu (fun _ => rectSwap32D33) Wd (fun _ => rectProj23D33)
      (η_g := 1 / 2) (lam_g := 1) (R_g0 := 2)
      (η_u := 1 / 2) (lam_u := 1) (R_u0 := 2)
      (η_d := 1) (lam_d := 1 / 2) (R_d0 := 4)
      (ε := 1) (α := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      hWg0 (by norm_num) (fun _ => specLe_rectEmbed32_d33) hstepG
      hWu0 (by norm_num) (fun _ => specLe_rectSwap32_d33) hstepU
      hWd0 (by norm_num) (fun _ => specLe_rectProj23_d33) hstepD
      (by norm_num) (by norm_num) x v
    have hent := hbl.2.2.2.2.2 2 (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      hg_entry hg_entry hd_entry
    exact ⟨hent.2.1.trans_eq (by rw [hv_norm, Real.sqrt_one]; norm_num),
      by have h2 := hent.2.2; rw [Real.sqrt_one] at h2; norm_num at h2 ⊢; exact h2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
