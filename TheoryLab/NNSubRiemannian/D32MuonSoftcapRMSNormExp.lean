import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV
import TheoryLab.NNSubRiemannian.O33MuonSoftcapRMSNormAndQKV

/-!
# D32 (`D31 × D24 × O33 × A32` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **162nd Lean file!**):
# Exponential-Rate `Muon` Soft-Capped `SWA` `sech²`-Damped Jacobian, `RMSNorm-ε → Linear` Pre-Norm Exponential Chain & Triple-Ball Soft-Cap `Q/K/V` Entry Rate

Lifts Round-24 `O33` from inside the absorbing balls to arbitrary rectangular initializations
outside them (`1 / λ_* ≤ R_*`):

1. **`muon_softcap_swa_jacobian_exp_rate`**:
   - Rectangular `W_V ∈ ℝ^{d_v × d}` starting outside `1/λ_v` (`1/λ_v ≤ R_v0`):
     `‖D_sc t‖ ≤ (R_x * κ * B_v t / √2) * √(∑ j ∈ Win, (u j)²)` + ball-entry bound!
2. **`muon_rmsnorm_linear_jacobian_exp_rate`**:
   - Rectangular `W ∈ ℝ^{m × d}` starting outside `1/λ` (`1/λ ≤ R₀`):
     `‖D_lin t‖ ≤ B t * ‖v‖ / r ≤ B t * ‖v‖ / √ε` + radial damping `B t * ε * ‖x‖ / r³`
     + ball-entry bound!
3. **`muon_softcap_swa_qkv_exp_rate`**:
   - Triple-ball rectangular `W_Q, W_K, W_V` starting outside `1/λ_*` (`1/λ_* ≤ R_*`):
     `‖D_sc t‖ ≤ (R_x R_k κ √(min T (W+1)) / √2) * B_v t * B_q t * B_k t * δ_q`
     + 3-ball entry certificate!
4. **`muon_softcap_rmsnorm_d32_witness`**:
   - ALL 3 witnesses use **nonzero rectangular matrices `ℝ^{3 × 2}` initialized strictly outside
     their absorbing balls** (`4 • E` / `2 • E`, `t = 2`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` Soft-Capped `SWA` Jacobian (`D24 × O33 × A32`) -/

section MuonSoftcapSWAExp

theorem muon_softcap_swa_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 c R_x κ : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc j * (w j - μsc)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0) ∧
    (∀ t : ℕ, ‖Dsc t‖ ≤ (R_x * κ * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * κ * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) := by
  intro Win zsc psc w μsc B_v V Dsc
  have hexp := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hbd_at : ∀ t : ℕ, ∀ bv : ℝ, SpecLe (W_V t) bv →
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) (V t) i)
        (Dsc t) 0 ∧
      ‖Dsc t‖ ≤ (R_x * κ * bv / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by
    intro t bv hsp
    have hV_bd : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * bv := fun j hj => by
      have h1 := specLe_norm_rectMatToEuclLin hsp (x j)
      have h2 := mul_le_mul_of_nonneg_left (hx j hj) hsp.1
      linarith
    have hth := softcap_swa_score_jacobian_and_damping W i hc z u (V t) hV_bd hκ
    refine ⟨hth.1, ?_⟩
    have hb := hth.2.1
    have heq : R_x * bv / Real.sqrt 2 * κ = R_x * κ * bv / Real.sqrt 2 := by ring
    rwa [heq] at hb
  exact ⟨hexp.2.1,
    fun t => (hbd_at t (B_v t) (hexp.2.1 t)).1,
    fun t => (hbd_at t (B_v t) (hexp.2.1 t)).2,
    fun t ε_v hε_v hentry => (hbd_at t (1 / lam_v + ε_v) (hexp.2.2 t ε_v hε_v hentry)).2⟩

end MuonSoftcapSWAExp

/-! ### 2. Exponential-Rate `RMSNorm-ε → Muon Linear` Chain (`D24 × O33 × A32`) -/

section MuonRMSNormExp

theorem muon_rmsnorm_linear_jacobian_exp_rate {m d : ℕ}
    (W U : ℕ → Matrix (Fin m) (Fin d) ℝ)
    {η lam R₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U t) 1)
    (hstep : ∀ t, W (t + 1) = (1 - η * lam) • W t + η • U t)
    (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    let Drms : EuclideanSpace ℝ (Fin d) := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    let Dlin : ℕ → EuclideanSpace ℝ (Fin m) := fun t => rectMatToEuclLin (W t) Drms
    (∀ t : ℕ, SpecLe (W t) (B t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / r) ∧
    (∀ t : ℕ, ‖Dlin t‖ ≤ B t * ‖v‖ / Real.sqrt ε) ∧
    (v = x → ∀ t : ℕ, ‖Dlin t‖ ≤ B t * ε * ‖x‖ / r ^ 3) ∧
    (∀ t : ℕ, ∀ ε_w : ℝ, 0 < ε_w →
      R₀ - 1 / lam ≤ ε_w * Real.exp ((t : ℝ) * (η * lam)) →
      ‖Dlin t‖ ≤ (1 / lam + ε_w) * ‖v‖ / r) := by
  intro r B Drms Dlin
  have hexp := muon_excess_spectral_exp_rate W U hη hlam hηlam hW0 hU hstep hR₀
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  have hlin_deriv : ∀ t : ℕ,
      HasDerivAt (fun s : ℝ => rectMatToEuclLin (W t) (rmsNormEpsVec ε (x + s • v))) (Dlin t) 0 := by
    intro t
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearMap.toContinuousLinearMap (rectMatToEuclLin (W t))
    exact L.hasFDerivAt.comp_hasDerivAt 0 hrms.1
  have hbd_at : ∀ t : ℕ, ∀ bw : ℝ, SpecLe (W t) bw → ‖Dlin t‖ ≤ bw * ‖v‖ / r := by
    intro t bw hsp
    have h1 := specLe_norm_rectMatToEuclLin hsp Drms
    have h2 := mul_le_mul_of_nonneg_left hrms.2.2.2.2.1 hsp.1
    linarith [show bw * (‖v‖ / r) = bw * ‖v‖ / r by ring]
  refine ⟨hexp.2.1, hlin_deriv,
    fun t => hbd_at t (B t) (hexp.2.1 t),
    fun t => by
      have h1 := specLe_norm_rectMatToEuclLin (hexp.2.1 t) Drms
      have h2 := mul_le_mul_of_nonneg_left (le_trans hrms.2.2.2.2.1 hrms.2.2.2.2.2) (hexp.2.1 t).1
      linarith [show B t * (‖v‖ / Real.sqrt ε) = B t * ‖v‖ / Real.sqrt ε by ring],
    fun hvx t => by
      have h1 := specLe_norm_rectMatToEuclLin (hexp.2.1 t) Drms
      rw [(hrms.2.2.1 hvx).2.1] at h1
      linarith [show B t * (ε * ‖x‖ / r ^ 3) = B t * ε * ‖x‖ / r ^ 3 by ring],
    fun t ε_w hε_w hentry => hbd_at t (1 / lam + ε_w) (hexp.2.2 t ε_w hε_w hentry)⟩

end MuonRMSNormExp

/-! ### 3. Triple-Ball Rectangular `Muon` Soft-Capped `SWA` `Q/K/V` Entry Rate -/

section MuonSoftcapQKVExp

theorem muon_softcap_swa_qkv_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 c R_x R_k δ_q κ : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (hc : 0 < c)
    (z : ℕ → Fin T → ℝ)
    (hκ : ∀ t : ℕ, ∀ j ∈ swaWin W i, 1 / Real.cosh (z t j / c) ^ 2 ≤ κ)
    (Δq : EuclideanSpace ℝ (Fin d)) (hΔq : ‖Δq‖ ≤ δ_q)
    (k x : Fin T → EuclideanSpace ℝ (Fin d))
    (hk : ∀ j ∈ swaWin W i, ‖k j‖ ≤ R_k)
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let B_q : ℕ → ℝ := fun t => 1 / lam_q + Real.exp (-((t : ℝ) * (η_q * lam_q))) * (R_q0 - 1 / lam_q)
    let B_k : ℕ → ℝ := fun t => 1 / lam_k + Real.exp (-((t : ℝ) * (η_k * lam_k))) * (R_k0 - 1 / lam_k)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let u : ℕ → Fin T → ℝ :=
      fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_K t) (k j))
    let psc : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (fun m => logitSoftcap27 c (z t m)) i
    let w : ℕ → Fin T → ℝ := fun t j => (1 / Real.cosh (z t j / c) ^ 2) * u t j
    let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let Dsc : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (psc t j * (w t j - μsc t)) • V t j
    (∀ t : ℕ,
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q) := by
  intro Win B_q B_k B_v u psc w μsc V Dsc
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hδq_nn : 0 ≤ δ_q := le_trans (norm_nonneg Δq) hΔq
  have hRk_nn : 0 ≤ R_k := le_trans (norm_nonneg (k i)) (hk i hi_mem)
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have hκ_nn : 0 ≤ κ := le_trans (sech_sq_bounds (z 0 i / c)).1.le (hκ 0 i hi_mem)
  have heQ := muon_excess_spectral_exp_rate W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ hRq0
  have heK := muon_excess_spectral_exp_rate W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK hRk0
  have heV := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hbd_at : ∀ t : ℕ, ∀ bq bk bv : ℝ,
      SpecLe (W_Q t) bq → SpecLe (W_K t) bk → SpecLe (W_V t) bv →
      ‖Dsc t‖ ≤ (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        bv * bq * bk * δ_q := by
    intro t bq bk bv hQ hK hV
    have hbq_nn : 0 ≤ bq := hQ.1
    have hbk_nn : 0 ≤ bk := hK.1
    have hbv_nn : 0 ≤ bv := hV.1
    have hu_bd : ∀ j ∈ Win, |u t j| ≤ δ_q * R_k * bq * bk := fun j hj => by
      have hqn := le_trans (specLe_norm_rectMatToEuclLin hQ Δq)
        (mul_le_mul_of_nonneg_left hΔq hbq_nn)
      have hkn := le_trans (specLe_norm_rectMatToEuclLin hK (k j))
        (mul_le_mul_of_nonneg_left (hk j hj) hbk_nn)
      calc |u t j|
          ≤ ‖rectMatToEuclLin (W_Q t) Δq‖ * ‖rectMatToEuclLin (W_K t) (k j)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (bq * δ_q) * (bk * R_k) := mul_le_mul hqn hkn (norm_nonneg _) (by positivity)
        _ = δ_q * R_k * bq * bk := by ring
    have hV_bd : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * bv := fun j hj => by
      have h1 := le_trans (specLe_norm_rectMatToEuclLin hV (x j))
        (mul_le_mul_of_nonneg_left (hx j hj) hbv_nn)
      linarith
    have hth := softcap_swa_score_jacobian_and_damping W i hc (z t) (u t) (V t) hV_bd (hκ t)
    set Umax : ℝ := δ_q * R_k * bq * bk
    have hUmax_nn : 0 ≤ Umax := by positivity
    have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
      exact_mod_cast card_swaWin_le_min W i
    have hsum_sq : ∑ j ∈ Win, (u t j) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * Umax ^ 2 := by
      calc ∑ j ∈ Win, (u t j) ^ 2
          ≤ ∑ _j ∈ Win, Umax ^ 2 := Finset.sum_le_sum fun j hj => by
            have habs := hu_bd j hj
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
    calc ‖Dsc t‖
        ≤ (R_x * bv / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) := hth.2.1
      _ ≤ (R_x * bv / Real.sqrt 2) * κ * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (R_x * R_k * κ * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
            bv * bq * bk * δ_q := by dsimp only [Umax]; ring
  exact ⟨fun t => hbd_at t (B_q t) (B_k t) (B_v t) (heQ.2.1 t) (heK.2.1 t) (heV.2.1 t),
    fun t ε_q ε_k ε_v hε_q hε_k hε_v hq hk' hv =>
      hbd_at t (1 / lam_q + ε_q) (1 / lam_k + ε_k) (1 / lam_v + ε_v)
        (heQ.2.2 t ε_q hε_q hq) (heK.2.2 t ε_k hε_k hk') (heV.2.2 t ε_v hε_v hv)⟩

end MuonSoftcapQKVExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_softcap_rmsnorm_d32_witness`) -/

section Witnesses

private def rectEmbedD32 : Matrix (Fin 3) (Fin 2) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_d32 : SpecLe rectEmbedD32 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedD32]
  norm_num

private lemma specLe_smul_d32 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **D32 Theorem 4 (Concrete Quantitative Witnesses — 162nd Lean File!)**:
All 3 witnesses use **nonzero rectangular matrices `ℝ^{3 × 2}` initialized strictly outside
their absorbing balls** (`4 • E` / `2 • E`, `t = 2`). -/
theorem muon_softcap_rmsnorm_d32_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 10, 10, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999,999], e2 ![1,0], e2 ![0,1], e2 ![999,999]]
     let Win := swaWin (T := 4) 1 2
     let psc := swaCausalSmax 1 (fun k => logitSoftcap27 1 (z k)) 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     ‖∑ j ∈ Win, (psc j * (w j - μsc)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       4 * Real.exp (-20) * (2 + 2 * Real.exp (-(1 / 2)))) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let x : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖rectMatToEuclLin (W 2) D_orth‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / Real.sqrt 2 ∧
     ‖rectMatToEuclLin (W 2) D_rad‖ ≤ (2 + 2 * Real.exp (-(1 / 2))) / (2 * Real.sqrt 2)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD32
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ => ![0, 10, 10, 10, 0]
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let psc : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (fun m => logitSoftcap27 1 (z t m)) 3
     let w : ℕ → Fin 5 → ℝ := fun t j => (1 / Real.cosh (z t j / 1) ^ 2) * u t j
     let μsc : ℕ → ℝ := fun t => ∑ j ∈ Win, psc t j * w t j
     ‖∑ j ∈ Win, (psc 2 j * (w 2 j - μsc 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       2 * Real.exp (-20) * (1 + Real.exp (-1)) ^ 3) := by
  have hW4 : SpecLe ((4 : ℝ) • rectEmbedD32) 4 := by
    simpa using specLe_smul_d32 specLe_rectEmbed32_d32 (by norm_num : (0 : ℝ) ≤ 4)
  have hW2 : SpecLe ((2 : ℝ) • rectEmbedD32) 2 := by
    simpa using specLe_smul_d32 specLe_rectEmbed32_d32 (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨?_, ?_, ?_⟩
  · intro e2 E W_V z u x Win psc w μsc
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hx : ∀ j ∈ Win, ‖x j‖ ≤ (1 : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · have hsq : ‖x 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 1)]
      · have hsq : ‖x 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
        nlinarith [norm_nonneg (x 2)]
    have hκ : ∀ j ∈ Win, 1 / Real.cosh (z j / 1) ^ 2 ≤ 4 * Real.exp (-20) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · simpa only [z, Matrix.cons_val_one, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
      · simpa only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
    have hth := muon_softcap_swa_jacobian_exp_rate (T := 4) (d := 2) (d_v := 3) 1 2
      W_V (fun _ => E) (η_v := 1 / 2) (lam_v := 1 / 2) (R_v0 := 4) (c := 1) (R_x := 1)
      (κ := 4 * Real.exp (-20)) (by norm_num) (by norm_num) (by norm_num) hW4 (by norm_num)
      (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl) (by norm_num) z u x hx hκ
    have hu_sq : ∑ j ∈ Win, (u j) ^ 2 = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; simp [u]; norm_num
    have hb := hth.2.2.1 2
    rw [hu_sq] at hb
    have hval : 1 * (4 * Real.exp (-20)) *
        (1 / (1 / 2) + Real.exp (-((2 : ℝ) * ((1 / 2) * (1 / 2)))) * (4 - 1 / (1 / 2))) /
        Real.sqrt 2 * Real.sqrt 2 = 4 * Real.exp (-20) * (2 + 2 * Real.exp (-(1 / 2))) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have he : -((2 : ℝ) * ((1 / 2) * (1 / 2))) = -(1 / 2) := by norm_num
      rw [he]; field_simp [hs]; ring
    exact hb.trans_eq hval
  · intro e2 E W x v_orth r D_orth D_rad
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e2]
      nlinarith [norm_nonneg x]
    have hv_norm : ‖v_orth‖ = 1 := by
      have hsq : ‖v_orth‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_orth, e2]
      nlinarith [norm_nonneg v_orth]
    have hr_eq : r = Real.sqrt 2 := by dsimp only [r]; rw [hx_norm]; norm_num
    have ho := muon_rmsnorm_linear_jacobian_exp_rate W (fun _ => E)
      (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW4 (by norm_num) (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl) (by norm_num) x v_orth
    have hr := muon_rmsnorm_linear_jacobian_exp_rate W (fun _ => E)
      (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (ε := 1) (by norm_num) (by norm_num) (by norm_num)
      hW4 (by norm_num) (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl) (by norm_num) x x
    have he : -((2 : ℝ) * ((1 / 2) * (1 / 2))) = -(1 / 2) := by norm_num
    refine ⟨?_, ?_⟩
    · exact (ho.2.2.1 2).trans_eq (by
        dsimp only; rw [hv_norm, hx_norm]
        norm_num; ring)
    · exact (hr.2.2.2.2.1 rfl 2).trans_eq (by
        dsimp only; rw [hx_norm]
        rw [show (1 : ℝ) ^ 2 + 1 = 2 by norm_num, pow_succ, Real.sq_sqrt (by norm_num)]
        norm_num; ring)
  · intro e2 E W_Q z Δq k x Win u psc w μsc
    have hWin : Win = ({2, 3} : Finset (Fin 5)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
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
    have hκ : ∀ t : ℕ, ∀ j ∈ Win, 1 / Real.cosh (z t j / 1) ^ 2 ≤ 4 * Real.exp (-20) := by
      intro _ j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 2 ∨ j = 3) with rfl | rfl
      · simpa only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
      · simpa only [z, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, div_one,
          show |(10 : ℝ)| = 10 by norm_num, show -(2 : ℝ) * 10 = -20 by norm_num]
          using (sech_sq_bounds 10).2.2
    have hth := muon_softcap_swa_qkv_exp_rate (T := 5) (d := 2) (d_k := 3) (d_v := 3) 1 3
      W_Q (fun _ => E) W_Q (fun _ => E) W_Q (fun _ => E)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2)
      (η_v := 1 / 2) (lam_v := 1) (R_v0 := 2)
      (c := 1) (R_x := 1) (R_k := 1) (δ_q := 1 / 2) (κ := 4 * Real.exp (-20))
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num)
      (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num)
      (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW2 (by norm_num)
      (fun _ => specLe_rectEmbed32_d32) (fun _ => rfl)
      (by norm_num) z hκ Δq hΔq k x hk hx
    have hb := hth.1 2
    have hval : (1 * 1 * (4 * Real.exp (-20)) * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) * (1 / 2) =
        2 * Real.exp (-20) * (1 + Real.exp (-1)) ^ 3 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have he : -((2 : ℝ) * ((1 / 2) * 1)) = -1 := by norm_num
      rw [hmin, he]; field_simp [hs]; ring
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
