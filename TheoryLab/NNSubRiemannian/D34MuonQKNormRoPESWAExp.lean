import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A34QKNormRoPEJacAndSWA
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV
import TheoryLab.NNSubRiemannian.O35MuonQKNormRoPESWA

/-!
# D34 (`D33 × D24 × O35 × A34` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **170th Lean file milestone!**):
# Exponential-Rate `Muon` `QK-Norm` Score Sensitivity, Triple-Ball `QK-Norm + RoPE + SWA` Entry Rate & `QK-Norm` Radial-Scale `O(1/α²)` Vanishing

Lifts Round-26 `O35` from inside the `1/λ_*` absorbing balls to arbitrary rectangular
initializations outside them (`1 / λ_* ≤ R_*0`), and locks in the `O(1/α²)` radial-scale damping
law as `‖q‖` grows:

1. **`muon_qknorm_logit_exp_rate`**:
   - Rectangular `W_Q, W_K ∈ ℝ^{(F×2) × d}` starting outside `1/λ_*` (`1/λ_* ≤ R_*0`):
     exact `HasDerivAt`, `|dz t| ≤ (B_q t * ‖δ_q‖ + B_k t * ‖δ_k‖) / (s √ε)` (zero `‖x_q‖, ‖x_k‖`!),
     and dual ball-entry bound `(1/λ_q + ε_q) ‖δ_q‖ + (1/λ_k + ε_k) ‖δ_k‖` over `s √ε`!

2. **`muon_qknorm_rope_swa_qkv_exp_rate`**:
   - Triple-ball rectangular `W_Q, W_K ∈ ℝ^{(F×2) × d}`, `W_V ∈ ℝ^{d_v × d}` starting outside `1/λ_*`:
     exact `HasDerivAt`, `‖D_out t‖ ≤ (R_x * B_v t * √(min T (W+1)) / (s * √(2 ε))) * (B_q t * ‖δ_q‖ + B_k t * δ_k_max)`,
     AND triple ball-entry certificate (zero `R_k` blowup, context-independent once `T ≥ W + 1`!)!

3. **`qknorm_radial_scale_vanishing`**:
   - For ANY real inner-product space `E`, `ε > 0, s > 0, α > 0, q ≠ 0, k : E`:
     exact radial `HasDerivAt` at `α • q`, sharp `|dz_rad| ≤ (ε * ‖α • q‖ / r_α^3) / s`,
     AND **`O(1/α²)` decay `(ε * ‖α • q‖ / r_α^3) / s ≤ ε / (s * α² * ‖q‖²)`**!

4. **`muon_qknorm_rope_swa_d34_witness`**:
   - Distinct nonzero rectangular `W_Q ≠ W_K ∈ ℝ^{(1×2)×2}`, `W_V ∈ ℝ^{3×2}` on non-stationary
     geometric trajectories proved strictly outside (`¬ SpecLe (W_Q 0) 1`, `¬ SpecLe (W_V 0) 2`,
     at `t = 2`), plus `qknorm_radial_scale_vanishing` check at `α = 2` (`≤ 1 / (4√2)`) and `α = 4`
     (`≤ 1 / (16√2)`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` `QK-Norm` Score Sensitivity (`D24 × O35 × A34`) -/

section MuonQKNormExp

/-- **D34 Theorem 1 (Exponential-Rate `Muon` Rectangular `QK-Norm` Score Sensitivity)**:
Zero `‖x_q‖` or `‖x_k‖` dependence! -/
theorem muon_qknorm_logit_exp_rate {F d : ℕ}
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 ε s : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hε : 0 < ε) (hs : 0 < s)
    (x_q x_k δ_q δ_k : EuclideanSpace ℝ (Fin d)) :
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let k : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) x_k
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let v : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_K t) δ_k
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → ℝ := fun t => Real.sqrt (‖k t‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rk t)⁻¹ • (v t - (((rk t) ^ 2)⁻¹ * inner ℝ (k t) (v t)) • k t)
    let dz : ℕ → ℝ :=
      fun t => (inner ℝ (Dq t) (rmsNormEpsVec ε (k t)) +
        inner ℝ (rmsNormEpsVec ε (q t)) (Dk t)) / s
    (∀ t : ℕ, SpecLe (W_Q t) (B_q t) ∧ SpecLe (W_K t) (B_k t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0) ∧
    (∀ t : ℕ, |dz t| ≤ (B_q t * ‖δ_q‖ + B_k t * ‖δ_k‖) / (s * Real.sqrt ε)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k : ℝ, 0 < ε_q → 0 < ε_k →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      |dz t| ≤ ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * ‖δ_k‖) / (s * Real.sqrt ε)) := by
  intro B_q B_k q k u v rq rk Dq Dk dz
  have heQ := muon_excess_spectral_exp_rate W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ hRq0
  have heK := muon_excess_spectral_exp_rate W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK hRk0
  have hbd_at : ∀ t : ℕ, ∀ bq bk : ℝ, SpecLe (W_Q t) bq → SpecLe (W_K t) bk →
      HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0 ∧
      |dz t| ≤ (bq * ‖δ_q‖ + bk * ‖δ_k‖) / (s * Real.sqrt ε) := by
    intro t bq bk hQ hK
    have hth := qknorm_logit_exact_jacobian_and_damping hε hs (q t) (k t) (u t) (v t)
    have hderiv : HasDerivAt (fun τ : ℝ =>
        inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
          (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) (dz t) 0 := by
      have heq : (fun τ : ℝ =>
          inner ℝ (rmsNormEpsVec ε (rectMatToEuclLin (W_Q t) (x_q + τ • δ_q)))
            (rmsNormEpsVec ε (rectMatToEuclLin (W_K t) (x_k + τ • δ_k))) / s) =
          fun τ : ℝ =>
            inner ℝ (rmsNormEpsVec ε (q t + τ • u t)) (rmsNormEpsVec ε (k t + τ • v t)) / s := by
        funext τ; simp only [q, k, u, v, map_add, map_smul]
      rw [heq]; exact hth.1
    exact ⟨hderiv, le_trans hth.2.2.1 (div_le_div_of_nonneg_right
      (add_le_add (specLe_norm_rectMatToEuclLin hQ δ_q) (specLe_norm_rectMatToEuclLin hK δ_k))
      (by positivity))⟩
  exact ⟨fun t => ⟨heQ.2.1 t, heK.2.1 t⟩,
    fun t => (hbd_at t (B_q t) (B_k t) (heQ.2.1 t) (heK.2.1 t)).1,
    fun t => (hbd_at t (B_q t) (B_k t) (heQ.2.1 t) (heK.2.1 t)).2,
    fun t ε_q ε_k hε_q hε_k hq hk =>
      (hbd_at t (1 / lam_q + ε_q) (1 / lam_k + ε_k)
        (heQ.2.2 t ε_q hε_q hq) (heK.2.2 t ε_k hε_k hk)).2⟩

end MuonQKNormExp

/-! ### 2. Exponential-Rate Triple-Ball `QK-Norm + RoPE + SWA` Output Jacobian -/

section MuonQKNormRoPESWAExp

/-- **D34 Theorem 2 (Exponential-Rate Triple-Ball `QK-Norm + RoPE + SWA` `Q/K/V` Output Jacobian)**:
Eliminates `R_k` input-norm blowup via `QK-Norm` and context-length blowup via `SWA`! -/
theorem muon_qknorm_rope_swa_qkv_exp_rate {T F d d_v : ℕ} (W : ℕ) (i : Fin T)
    (ω : Fin F → ℝ) {ω_max ε s R_x δ_k_max : ℝ}
    (hωmax : 0 ≤ ω_max) (hω : ∀ f : Fin F, |ω f| ≤ ω_max)
    (hε : 0 < ε) (hs : 0 < s)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin F × Fin 2) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (pos : Fin T → ℝ)
    (x_q δ_q : EuclideanSpace ℝ (Fin d))
    (x δ_k : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hδk : ∀ j ∈ swaWin W i, ‖δ_k j‖ ≤ δ_k_max) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let q : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) x_q
    let u : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) := fun t => rectMatToEuclLin (W_Q t) δ_q
    let k : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (x j)
    let v : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => rectMatToEuclLin (W_K t) (δ_k j)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let rq : ℕ → ℝ := fun t => Real.sqrt (‖q t‖ ^ 2 + ε)
    let rk : ℕ → Fin T → ℝ := fun t j => Real.sqrt (‖k t j‖ ^ 2 + ε)
    let Dq : ℕ → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t => (rq t)⁻¹ • (u t - (((rq t) ^ 2)⁻¹ * inner ℝ (q t) (u t)) • q t)
    let Dk : ℕ → Fin T → EuclideanSpace ℝ (Fin F × Fin 2) :=
      fun t j => (rk t j)⁻¹ • (v t j - (((rk t j) ^ 2)⁻¹ * inner ℝ (k t j) (v t j)) • k t j)
    let zt : ℕ → ℝ → Fin T → ℝ := fun t τ j =>
      inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t + τ • u t)))
        (rmsNormEpsVec ε (k t j + τ • v t j)) / s
    let dz : ℕ → Fin T → ℝ := fun t j =>
      (inner ℝ (ropeF ω (pos i - pos j) (Dq t)) (rmsNormEpsVec ε (k t j)) +
        inner ℝ (ropeF ω (pos i - pos j) (rmsNormEpsVec ε (q t))) (Dk t j)) / s
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (zt t 0) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * dz t j
    let Dout : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (dz t j - μ t)) • V t j
    (∀ t : ℕ, HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0) ∧
    (∀ t : ℕ,
      ‖Dout t‖ ≤ (R_x * B_v t * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * (B_q t * ‖δ_q‖ + B_k t * δ_k_max)) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dout t‖ ≤ (R_x * (1 / lam_v + ε_v) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * ((1 / lam_q + ε_q) * ‖δ_q‖ + (1 / lam_k + ε_k) * δ_k_max)) := by
  intro Win B_q B_k B_v q u k v V rq rk Dq Dk zt dz p μ Dout
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have hδk_nn : 0 ≤ δ_k_max := le_trans (norm_nonneg (δ_k i)) (hδk i hi_mem)
  have heQ := muon_excess_spectral_exp_rate W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ hRq0
  have heK := muon_excess_spectral_exp_rate W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK hRk0
  have heV := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hbd_at : ∀ t : ℕ, ∀ bq bk bv : ℝ,
      SpecLe (W_Q t) bq → SpecLe (W_K t) bk → SpecLe (W_V t) bv →
      HasDerivAt (fun τ : ℝ => swaCausalAttnOut W (zt t τ) (V t) i) (Dout t) 0 ∧
      ‖Dout t‖ ≤ (R_x * bv * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) /
        (s * Real.sqrt (2 * ε))) * (bq * ‖δ_q‖ + bk * δ_k_max) := by
    intro t bq bk bv hQ hK hV
    have hV_bd : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * bv := fun j hj => by
      have h1 := specLe_norm_rectMatToEuclLin hV (x j)
      have h2 := mul_le_mul_of_nonneg_left (hx j hj) hV.1
      linarith
    have ha34 := qknorm_rope_swa_output_jacobian_bound W i ω hωmax hω hε hs
      pos (q t) (u t) (k t) (v t) (V t) hV_bd
    refine ⟨ha34.1, ?_⟩
    set M : ℝ := bq * ‖δ_q‖ + bk * δ_k_max
    have hM_nn : 0 ≤ M := by have := hQ.1; have := hK.1; positivity
    have hu_bd : ‖u t‖ ≤ bq * ‖δ_q‖ := specLe_norm_rectMatToEuclLin hQ δ_q
    have hv_bd : ∀ j ∈ Win, ‖v t j‖ ≤ bk * δ_k_max := fun j hj => by
      have h1 := specLe_norm_rectMatToEuclLin hK (δ_k j)
      have h2 := mul_le_mul_of_nonneg_left (hδk j hj) hK.1
      linarith
    have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
      exact_mod_cast card_swaWin_le_min W i
    have hsum_le : ∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * M ^ 2 := by
      calc ∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2
          ≤ ∑ _j ∈ Win, M ^ 2 := Finset.sum_le_sum fun j hj =>
            pow_le_pow_left₀ (by positivity) (add_le_add hu_bd (hv_bd j hj)) 2
        _ = (Win.card : ℝ) * M ^ 2 := by simp
        _ ≤ ((min T (W + 1) : ℕ) : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
    have hsqrt : Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2) ≤
        Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M := by
      calc Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2)
          ≤ Real.sqrt (((min T (W + 1) : ℕ) : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM_nn]
    have hbv_nn : 0 ≤ bv := hV.1
    calc ‖Dout t‖
        ≤ (R_x * bv / (s * Real.sqrt (2 * ε))) * Real.sqrt (∑ j ∈ Win, (‖u t‖ + ‖v t j‖) ^ 2) :=
          ha34.2.2.1
      _ ≤ (R_x * bv / (s * Real.sqrt (2 * ε))) * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (R_x * bv * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / (s * Real.sqrt (2 * ε))) * M := by ring
  exact ⟨fun t => (hbd_at t (B_q t) (B_k t) (B_v t) (heQ.2.1 t) (heK.2.1 t) (heV.2.1 t)).1,
    fun t => (hbd_at t (B_q t) (B_k t) (B_v t) (heQ.2.1 t) (heK.2.1 t) (heV.2.1 t)).2,
    fun t ε_q ε_k ε_v hε_q hε_k hε_v hq hk hv =>
      (hbd_at t (1 / lam_q + ε_q) (1 / lam_k + ε_k) (1 / lam_v + ε_v)
        (heQ.2.2 t ε_q hε_q hq) (heK.2.2 t ε_k hε_k hk) (heV.2.2 t ε_v hε_v hv)).2⟩

end MuonQKNormRoPESWAExp

/-! ### 3. `QK-Norm` Radial-Scale `O(1/α²)` Vanishing Law (`A34`) -/

section RadialVanishing

/-- **D34 Theorem 3 (`QK-Norm` Radial-Scale `O(1/α²)` Vanishing Law)**:
As query scale `α > 0` grows (e.g., `‖W_Q t‖ → ∞`), radial score sensitivity decays as
`O(1 / α²)`. -/
theorem qknorm_radial_scale_vanishing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε s α : ℝ} (hε : 0 < ε) (hs : 0 < s) (hα : 0 < α)
    (q k : E) (hq : q ≠ 0) :
    let qα : E := α • q
    let rα : ℝ := Real.sqrt (‖qα‖ ^ 2 + ε)
    let Dq : E := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
    let dz : ℝ := inner ℝ Dq (rmsNormEpsVec ε k) / s
    HasDerivAt (fun τ : ℝ =>
      inner ℝ (rmsNormEpsVec ε ((1 + τ) • qα)) (rmsNormEpsVec ε k) / s) dz 0 ∧
    |dz| ≤ (ε * ‖qα‖ / rα ^ 3) / s ∧
    (ε * ‖qα‖ / rα ^ 3) / s ≤ ε / (s * α ^ 2 * ‖q‖ ^ 2) := by
  intro qα rα Dq dz
  have ha34 := qknorm_logit_exact_jacobian_and_damping hε hs qα k qα 0
  have hderiv : HasDerivAt (fun τ : ℝ =>
      inner ℝ (rmsNormEpsVec ε ((1 + τ) • qα)) (rmsNormEpsVec ε k) / s) dz 0 := by
    have heq : (fun τ : ℝ => inner ℝ (rmsNormEpsVec ε ((1 + τ) • qα)) (rmsNormEpsVec ε k) / s) =
        fun τ : ℝ => inner ℝ (rmsNormEpsVec ε (qα + τ • qα)) (rmsNormEpsVec ε (k + τ • 0)) / s := by
      funext τ; simp [add_smul]
    rw [heq]
    exact ha34.1.congr_deriv (by simp [dz, Dq, rα, qα])
  have hrad : |dz| ≤ (ε * ‖qα‖ / rα ^ 3) / s := by
    simpa [dz, Dq, rα] using ha34.2.2.2.1 rfl rfl
  have hqα_norm : ‖qα‖ = α * ‖q‖ := by
    dsimp only [qα]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have hqα_pos : 0 < ‖qα‖ := by rw [hqα_norm]; exact mul_pos hα (norm_pos_iff.mpr hq)
  have hrα_ge : ‖qα‖ ≤ rα := by
    calc ‖qα‖ = Real.sqrt (‖qα‖ ^ 2) := (Real.sqrt_sq (norm_nonneg qα)).symm
      _ ≤ Real.sqrt (‖qα‖ ^ 2 + ε) := Real.sqrt_le_sqrt (by linarith)
  have hpow3 : ‖qα‖ ^ 3 ≤ rα ^ 3 := pow_le_pow_left₀ hqα_pos.le hrα_ge 3
  have hdecay : (ε * ‖qα‖ / rα ^ 3) / s ≤ ε / (s * α ^ 2 * ‖q‖ ^ 2) := by
    calc (ε * ‖qα‖ / rα ^ 3) / s
        ≤ (ε * ‖qα‖ / ‖qα‖ ^ 3) / s :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hqα_pos 3) hpow3) hs.le
      _ = ε / (s * ‖qα‖ ^ 2) := by field_simp [hqα_pos.ne', hs.ne']
      _ = ε / (s * α ^ 2 * ‖q‖ ^ 2) := by rw [hqα_norm]; ring
  exact ⟨hderiv, hrad, hdecay⟩

end RadialVanishing

/-! ### 4. Concrete Quantitative Witnesses (`muon_qknorm_rope_swa_d34_witness`) -/

section Witnesses

private def matId12D34 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val = c.val then 1 else 0

private def matSwap12D34 : Matrix (Fin 1 × Fin 2) (Fin 2) ℝ :=
  fun p c => if p.2.val ≠ c.val then 1 else 0

private def rectEmbed32D34 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_matId12_d34 : SpecLe matId12D34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matId12D34]
  norm_num

private lemma specLe_matSwap12_d34 : SpecLe matSwap12D34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, Matrix.mulVec, matSwap12D34]
  norm_num; linarith

private lemma specLe_rectEmbed32_d34 : SpecLe rectEmbed32D34 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbed32D34]
  norm_num

private lemma specLe_smul_d34 {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c a : ℝ} (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **D34 Theorem 4 (Concrete Quantitative Witnesses — 170th Lean File Milestone!)**:
Distinct nonzero rectangular `W_Q ≠ W_K ∈ ℝ^{(1×2)×2}`, `W_V ∈ ℝ^{3×2}` on non-stationary
geometric trajectories proved strictly outside (`¬ SpecLe (W_Q 0) 1`, `¬ SpecLe (W_V 0) 2`,
evaluated at `t = 2`), plus `qknorm_radial_scale_vanishing` at `α = 2` (`≤ 1 / (4√2)`) and
`α = 4` (`≤ 1 / (16√2)`)! -/
theorem muon_qknorm_rope_swa_d34_witness :
    let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let W_Q : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matId12D34
    let W_K : ℕ → Matrix (Fin 1 × Fin 2) (Fin 2) ℝ := fun t => (1 + (1 / 2 : ℝ) ^ t) • matSwap12D34
    let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun t => (2 + 2 * (1 / 2 : ℝ) ^ t) • rectEmbed32D34
    let ω : Fin 1 → ℝ := ![1]
    let x_q : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
    let δ_q : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
    let δ_k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
    let pos : Fin 5 → ℝ := ![0, 1, 2, 3, 4]
    let Win := swaWin (T := 5) 1 3
    (W_Q 0 ≠ W_K 0 ∧ ¬ SpecLe (W_Q 0) 1 ∧ ¬ SpecLe (W_V 0) 2) ∧
    (let q := rectMatToEuclLin (W_Q 2) x_q
     let u := rectMatToEuclLin (W_Q 2) δ_q
     let k := fun j => rectMatToEuclLin (W_K 2) (x j)
     let v := fun j => rectMatToEuclLin (W_K 2) (δ_k j)
     let V := fun j => rectMatToEuclLin (W_V 2) (x j)
     let rq := Real.sqrt (‖q‖ ^ 2 + 1)
     let rk := fun j => Real.sqrt (‖k j‖ ^ 2 + 1)
     let Dq := rq⁻¹ • (u - ((rq ^ 2)⁻¹ * inner ℝ q u) • q)
     let Dk := fun j => (rk j)⁻¹ • (v j - (((rk j) ^ 2)⁻¹ * inner ℝ (k j) (v j)) • k j)
     let z0 := fun j =>
       inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (rmsNormEpsVec 1 (k j)) / Real.sqrt 2
     let dz := fun j =>
       (inner ℝ (ropeF ω (pos 3 - pos j) Dq) (rmsNormEpsVec 1 (k j)) +
         inner ℝ (ropeF ω (pos 3 - pos j) (rmsNormEpsVec 1 q)) (Dk j)) / Real.sqrt 2
     let p := swaCausalSmax 1 z0 3
     let μ := ∑ j ∈ Win, p j * dz j
     ‖∑ j ∈ Win, (p j * (dz j - μ)) • V j‖ ≤ (9 / 2) * Real.sqrt 2) ∧
    (∀ α : ℝ, α = 2 ∨ α = 4 →
      let qα : EuclideanSpace ℝ (Fin 2) := α • x_q
      let rα := Real.sqrt (‖qα‖ ^ 2 + 1)
      let Dq := rα⁻¹ • (qα - ((rα ^ 2)⁻¹ * inner ℝ qα qα) • qα)
      |inner ℝ Dq (rmsNormEpsVec 1 δ_q) / Real.sqrt 2| ≤ 1 / (Real.sqrt 2 * α ^ 2)) := by
  intro e2 W_Q W_K W_V ω x_q δ_q x δ_k pos Win
  have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hω : ∀ f : Fin 1, |ω f| ≤ (1 : ℝ) := fun f => by fin_cases f; norm_num [ω]
  have hne : W_Q 0 ≠ W_K 0 := by
    intro h; have h00 := congrArg (fun M => M (0, 0) 0) h
    simp [W_Q, W_K, matId12D34, matSwap12D34] at h00
  have houtQ : ¬ SpecLe (W_Q 0) 1 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [W_Q, matId12D34, dotProduct, Fintype.sum_prod_type, Matrix.mulVec] at h2; norm_num at h2
  have houtV : ¬ SpecLe (W_V 0) 2 := by
    intro h; have h2 := h.2 ![1, 0]
    simp [W_V, rectEmbed32D34, dotProduct, Fin.sum_univ_two, Matrix.mulVec] at h2; norm_num at h2
  have hWQ0 : SpecLe (W_Q 0) 2 := by
    have heq : W_Q 0 = (2 : ℝ) • matId12D34 := by simp [W_Q]; norm_num
    rw [heq]; simpa using specLe_smul_d34 specLe_matId12_d34 (by norm_num : (0 : ℝ) ≤ 2)
  have hWK0 : SpecLe (W_K 0) 2 := by
    have heq : W_K 0 = (2 : ℝ) • matSwap12D34 := by simp [W_K]; norm_num
    rw [heq]; simpa using specLe_smul_d34 specLe_matSwap12_d34 (by norm_num : (0 : ℝ) ≤ 2)
  have hWV0 : SpecLe (W_V 0) 4 := by
    have heq : W_V 0 = (4 : ℝ) • rectEmbed32D34 := by simp [W_V]; norm_num
    rw [heq]; simpa using specLe_smul_d34 specLe_rectEmbed32_d34 (by norm_num : (0 : ℝ) ≤ 4)
  have hstepQ : ∀ t : ℕ, W_Q (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_Q t + (1 / 2 : ℝ) • matId12D34 := by
    intro t; ext r c; simp only [W_Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepK : ∀ t : ℕ, W_K (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_K t + (1 / 2 : ℝ) • matSwap12D34 := by
    intro t; ext r c; simp only [W_K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hstepV : ∀ t : ℕ, W_V (t + 1) = (1 - (1 : ℝ) * (1 / 2)) • W_V t + (1 : ℝ) • rectEmbed32D34 := by
    intro t; ext r c; simp only [W_V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]; ring
  have hxq_norm : ‖x_q‖ = 1 := by
    have hsq : ‖x_q‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x_q, e2]
    nlinarith [norm_nonneg x_q]
  have hδq : ‖δ_q‖ = 1 := by
    have hsq : ‖δ_q‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [δ_q, e2]
    nlinarith [norm_nonneg δ_q]
  have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![1, 0]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![1, 0])]
  have hδk : ∀ j ∈ Win, ‖δ_k j‖ ≤ (1 : ℝ) := fun _ _ => by
    have hsq : ‖e2 ![0, 1]‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]
    nlinarith [norm_nonneg (e2 ![0, 1])]
  have hq_ent : (2 : ℝ) - 1 / 1 ≤ (1 / 2) * Real.exp (((2 : ℕ) : ℝ) * ((1 / 2) * 1)) := by
    norm_num; linarith
  have hv_ent : (4 : ℝ) - 1 / (1 / 2) ≤ (1 : ℝ) * Real.exp (((2 : ℕ) : ℝ) * ((1 : ℝ) * (1 / 2))) := by
    norm_num; linarith
  refine ⟨⟨hne, houtQ, houtV⟩, ?_, ?_⟩
  · have hth := muon_qknorm_rope_swa_qkv_exp_rate (T := 5) (F := 1) (d := 2) (d_v := 3)
      1 3 ω (by norm_num : (0 : ℝ) ≤ 1) hω (by norm_num : (0 : ℝ) < 1) hs2_pos
      W_Q (fun _ => matId12D34) W_K (fun _ => matSwap12D34) W_V (fun _ => rectEmbed32D34)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2)
      (η_v := 1) (lam_v := 1 / 2) (R_v0 := 4)
      (R_x := 1) (δ_k_max := 1)
      (by norm_num) (by norm_num) (by norm_num) hWQ0 (by norm_num)
      (fun _ => specLe_matId12_d34) hstepQ
      (by norm_num) (by norm_num) (by norm_num) hWK0 (by norm_num)
      (fun _ => specLe_matSwap12_d34) hstepK
      (by norm_num) (by norm_num) (by norm_num) hWV0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d34) hstepV
      pos x_q δ_q x δ_k hx hδk
    have hent := hth.2.2 2 (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
      hq_ent hq_ent hv_ent
    have hval : (1 * (1 / (1 / 2) + 1) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) /
        (Real.sqrt 2 * Real.sqrt (2 * 1))) * ((1 / 1 + 1 / 2) * ‖δ_q‖ + (1 / 1 + 1 / 2) * 1) =
        (9 / 2) * Real.sqrt 2 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin, hδq, mul_one]; field_simp [hs2_pos.ne']; nlinarith [hs2_sq]
    simpa only [zero_smul, add_zero] using hent.trans_eq hval
  · intro α hα
    have hα_pos : 0 < α := by rcases hα with rfl | rfl <;> norm_num
    have hxq_ne : x_q ≠ 0 := by intro h; rw [h, norm_zero] at hxq_norm; norm_num at hxq_norm
    have hr := qknorm_radial_scale_vanishing (by norm_num : (0 : ℝ) < 1) hs2_pos hα_pos x_q δ_q hxq_ne
    exact (le_trans hr.2.1 hr.2.2).trans_eq (by rw [hxq_norm]; ring)

end Witnesses

end TheoryLab.NNSubRiemannian
