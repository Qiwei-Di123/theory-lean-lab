import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# D31 (`D30 × D24 × O32 × A31` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **158th Lean file!**):
# Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian, Finite-Time `β`-Scaled `CE + Z-Loss` Global PSD Entry & Triple-Ball `Q/K/V` Context-Independent Exponential Sensitivity Rate

Lifts Round-23 `O32` from inside the absorbing balls to arbitrary rectangular initializations
outside them (`1 / λ_* ≤ R_*`):

1. **Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian (`muon_swa_score_jacobian_exp_rate`)**:
   - Rectangular `W_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ` starting at `1/λ_v ≤ R_v0`,
     `B_v t = 1/λ_v + exp(-t η_v λ_v) * (R_v0 - 1/λ_v)`:
     proves `SpecLe (W_V t) (B_v t)`, exact `HasDerivAt`, shift nullspace, stale/future masking,
     `‖D t‖ ≤ (R_x * B_v t / √2) * √(∑ j ∈ Win, (u j)²)`, and explicit ball-entry bound
     whenever `R_v0 - 1/λ_v ≤ ε_v * exp(t η_v λ_v)`!

2. **Exponential-Rate `Muon` `β`-Scaled `CE + Z-Loss` Curvature & Finite-Time Global PSD Entry
   (`muon_temp_ce_zloss_hessian_exp_rate`)**:
   - Rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) starting at `1/λ ≤ R₀`,
     `B t = 1/λ + exp(-t η λ) * (R₀ - 1/λ)`:
     proves `|lseVec (β • z t)| ≤ log V + β R_h B t`, `β²`-scaled curvature ceiling, AND
     finite-time global PSD entry whenever `2 α_z (log V + β R_h / λ) < 1` and
     `2 α_z β R_h (R₀ - 1/λ) ≤ (1 - 2 α_z (log V + β R_h / λ)) * exp(t η λ)`!

3. **Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Exponential Sensitivity Rate
   (`muon_swa_qk_input_jacobian_exp_rate`)**:
   - All 3 rectangular families `W_Q, W_K ∈ ℝ^{d_k × d}, W_V ∈ ℝ^{d_v × d}` starting at
     `1/λ_* ≤ R_*`: proves `|u t j| ≤ δ_q R_k B_q t B_k t`,
     `‖D t‖ ≤ (R_x R_k √(min T (W+1)) / √2) * B_v t * B_q t * B_k t * δ_q`
     (independent of `T ≥ W + 1`!), AND explicit 3-ball entry certificate!

4. **Concrete Quantitative Witnesses (`muon_swa_jac_temp_d31_witness`)**:
   - Nonzero rectangular `W_V ∈ ℝ^{3 × 2}` strictly outside (`λ_v = 1/2, R_v0 = 4, η_v = 1/2, t = 2 → ‖D 2‖ ≤ 2 + 2 e^{-1/2}`);
   - Nonzero rectangular `W_lm ∈ ℝ^{4 × 2}` strictly outside (`V = 4, d = 2, β = 2, α_z = 1/16, λ = 1, R₀ = 2, R_h = 1/2, η = 1/2, t = 2 →` global PSD for ALL `v : Fin 4 → ℝ`);
   - Triple-ball nonzero rectangular `W_Q, W_K, W_V ∈ ℝ^{3 × 2}` strictly outside
     (`R_q0 = R_k0 = R_v0 = 2, λ_* = 1, η_* = 1/2, t = 2, T = 5, W = 1, δ_q = 1/2 → ‖D 2‖ ≤ (1 + e^{-1})³ / 2`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Helper: Coordinatewise `|lseVec|` Ceiling From `SpecLe` -/

lemma abs_lseVec_le_of_specLe {V d : ℕ} (hV : 1 ≤ V)
    {M : Matrix (Fin V) (Fin d) ℝ} {B R_h β : ℝ}
    (hM : SpecLe M B) (hβ : 0 < β)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    |lseVec (fun k => β * (M.mulVec (WithLp.equiv 2 (Fin d → ℝ) h)) k)| ≤
      Real.log (V : ℝ) + β * R_h * B := by
  set z : Fin V → ℝ := M.mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
  set zβ : Fin V → ℝ := fun k => β * z k
  set Bound : ℝ := β * R_h * B
  have hB_nn : 0 ≤ B := hM.1
  have hRh_nn : 0 ≤ R_h := le_trans (norm_nonneg h) hRh
  have hBound_nn : 0 ≤ Bound := by positivity
  have hcoord : ∀ j : Fin V, |zβ j| ≤ Bound := by
    intro j
    have hz_norm : ‖rectMatToEuclLin M h‖ ≤ B * R_h := by
      have h1 := specLe_norm_rectMatToEuclLin hM h
      exact le_trans h1 (mul_le_mul_of_nonneg_left hRh hB_nn)
    have hz_j : |z j| ≤ ‖rectMatToEuclLin M h‖ := by
      have hsq : (z j) ^ 2 ≤ ‖rectMatToEuclLin M h‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg (rectMatToEuclLin M h k))
          (Finset.mem_univ j)
        simpa [rectMatToEuclLin, z] using hle
      nlinarith [sq_abs (z j), abs_nonneg (z j), norm_nonneg (rectMatToEuclLin M h)]
    dsimp only [zβ, Bound]
    rw [abs_mul, abs_of_pos hβ]
    linarith [mul_le_mul_of_nonneg_left (le_trans hz_j hz_norm) hβ.le]
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  have hZpos : 0 < ∑ j : Fin V, Real.exp (zβ j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZ_up : ∑ j : Fin V, Real.exp (zβ j) ≤ (V : ℝ) * Real.exp Bound := by
    calc ∑ j : Fin V, Real.exp (zβ j)
        ≤ ∑ _j : Fin V, Real.exp Bound := Finset.sum_le_sum fun j _ =>
          Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hcoord j))
      _ = (V : ℝ) * Real.exp Bound := by simp
  have hZ_lo : Real.exp (-Bound) ≤ ∑ j : Fin V, Real.exp (zβ j) := by
    let j0 : Fin V := ⟨0, by omega⟩
    have h1 : Real.exp (-Bound) ≤ Real.exp (zβ j0) :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le (zβ j0), hcoord j0])
    have h2 : Real.exp (zβ j0) ≤ ∑ j : Fin V, Real.exp (zβ j) :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
    exact le_trans h1 h2
  have hup : lseVec zβ ≤ Real.log (V : ℝ) + Bound := by
    unfold lseVec
    calc Real.log (∑ j : Fin V, Real.exp (zβ j))
        ≤ Real.log ((V : ℝ) * Real.exp Bound) := Real.log_le_log hZpos hZ_up
      _ = Real.log (V : ℝ) + Real.log (Real.exp Bound) := Real.log_mul hVpos.ne' (Real.exp_pos _).ne'
      _ = Real.log (V : ℝ) + Bound := by rw [Real.log_exp]
  have hlo : -(Real.log (V : ℝ) + Bound) ≤ lseVec zβ := by
    unfold lseVec
    have h1 : -Bound ≤ Real.log (∑ j : Fin V, Real.exp (zβ j)) := by
      calc -Bound = Real.log (Real.exp (-Bound)) := (Real.log_exp _).symm
        _ ≤ Real.log (∑ j : Fin V, Real.exp (zβ j)) := Real.log_le_log (Real.exp_pos _) hZ_lo
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-! ### 1. Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian (`D24 × O32 × A31`) -/

section MuonSWAJacExp

/-- **D31 Theorem 1 (Exponential-Rate `Muon` `SWA` Score-to-Output Jacobian)**:
Lifts `O32.muon_swa_score_jacobian_bound` to arbitrary rectangular `W_V` starting outside
`1 / λ_v` (`1 / λ_v ≤ R_v0`). -/
theorem muon_swa_score_jacobian_exp_rate {T d d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_v lam_v R_v0 R_x : ℝ}
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0)
    (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z u : Fin T → ℝ) (x : Fin T → EuclideanSpace ℝ (Fin d))
    (hx : ∀ j ∈ swaWin W i, ‖x j‖ ≤ R_x) :
    let Win := swaWin W i
    let p : Fin T → ℝ := swaCausalSmax W z i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v0 - 1 / lam_v)
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p j * (u j - μ)) • V t j
    (∀ t : ℕ, SpecLe (W_V t) (B_v t)) ∧
    (∀ t : ℕ,
      HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => z k + s * u k) (V t) i) (D t) 0) ∧
    (∀ t : ℕ, ∀ c : ℝ, u = (fun _ => c) → D t = 0) ∧
    (∀ t : ℕ, (∀ j ∈ Win, u j = 0) → D t = 0) ∧
    (∀ t : ℕ, ‖D t‖ ≤ (R_x * B_v t / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ t : ℕ, ∀ ε_v : ℝ, 0 < ε_v →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * (1 / lam_v + ε_v) / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) := by
  intro Win p μ B_v V D
  have hexp := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hV_bd : ∀ t : ℕ, ∀ j ∈ Win, ‖V t j‖ ≤ R_x * B_v t := fun t j hj => by
    have h1 := specLe_norm_rectMatToEuclLin (hexp.2.1 t) (x j)
    have h2 := mul_le_mul_of_nonneg_left (hx j hj) (hexp.2.1 t).1
    linarith
  have hjac := fun t => swa_attn_score_jacobian_and_lipschitz W i z u (V t) (hV_bd t)
  refine ⟨hexp.2.1, ?_, fun t c hc => (hjac t).2.2.1 c hc,
    fun t hu0 => (hjac t).2.2.2.1 hu0,
    fun t => le_trans (hjac t).2.2.2.2.1 (hjac t).2.2.2.2.2,
    fun t ε_v hε_v hentry => ?_⟩
  · intro t
    have hz0 : (fun k : Fin T => z k + (0 : ℝ) * u k) = z := by funext k; ring
    simpa only [hz0] using (hjac t).1 0
  · have hsp : SpecLe (W_V t) (1 / lam_v + ε_v) := hexp.2.2 t ε_v hε_v hentry
    have hVe : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * (1 / lam_v + ε_v) := fun j hj => by
      have h1 := specLe_norm_rectMatToEuclLin hsp (x j)
      have h2 := mul_le_mul_of_nonneg_left (hx j hj) hsp.1
      linarith
    have hj := swa_attn_score_jacobian_and_lipschitz W i z u (V t) hVe
    exact le_trans hj.2.2.2.2.1 hj.2.2.2.2.2

end MuonSWAJacExp

/-! ### 2. Exponential-Rate `Muon` `β`-Scaled `CE + Z-Loss` PSD Entry (`D24 × O32 × A31`) -/

section MuonTempHessianExp

/-- **D31 Theorem 2 (Exponential-Rate `Muon` `β`-Scaled `CE + Z-Loss` Curvature & Global PSD Entry)**:
Lifts `O32.muon_temp_ce_zloss_hessian_psd_and_ceiling` to arbitrary rectangular LM heads starting
outside `1 / lam` (`1 / lam ≤ R₀`). -/
theorem muon_temp_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h β α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hβ : 0 < β) (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let zβ : ℕ → Fin V → ℝ := fun t k => β * z t k
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1 →
      2 * α_z * β * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)) := by
  intro z zβ B
  have hexp := muon_excess_spectral_exp_rate W_lm U_lm hη hlam hηlam hW0 hU hstep hR₀
  have hlse : ∀ t : ℕ, |lseVec (zβ t)| ≤ Real.log (V : ℝ) + β * R_h * B t := fun t =>
    abs_lseVec_le_of_specLe hV (hexp.2.1 t) hβ h hRh
  have hceil : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)| ≤
        β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
          ∑ i : Fin V, (v i) ^ 2 := by
    intro t v
    have h1 := (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (zβ t) (fun k => β * v k)
      hp_sum).2.2.2.2.2.2
    have hv_sq : ∑ i : Fin V, (β * v i) ^ 2 = β ^ 2 * ∑ i : Fin V, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : (1 / 2) + 2 * α_z * (1 + |lseVec (zβ t)|) ≤
        (1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t) := by
      linarith [mul_le_mul_of_nonneg_left (hlse t) (show 0 ≤ 2 * α_z by linarith)]
    rw [hv_sq] at h1
    calc |ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k)|
        ≤ ((1 / 2) + 2 * α_z * (1 + |lseVec (zβ t)|)) * (β ^ 2 * ∑ i : Fin V, (v i) ^ 2) := h1
      _ ≤ ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
            (β ^ 2 * ∑ i : Fin V, (v i) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sq_nonneg β) hsumv_nn)
      _ = β ^ 2 * ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + β * R_h * B t)) *
            ∑ i : Fin V, (v i) ^ 2 := by ring
  have hpsd : ∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) < 1 →
      2 * α_z * β * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (zβ t) (fun k => β * v k) + zLossHessQuad α_z (zβ t) (fun k => β * v k) := by
    intro t _ hcond v
    have hexp_pos : 0 < Real.exp (-((t : ℝ) * (η * lam))) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hcond hexp_pos.le
    have hcancel : Real.exp (-((t : ℝ) * (η * lam))) *
        ((1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam))) =
        1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) := by
      calc Real.exp (-((t : ℝ) * (η * lam))) *
              ((1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)))
          = (1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam)) *
              (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = 1 - 2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) := by
              rw [← Real.exp_add]; simp
    have hlse_bd : 2 * α_z * (Real.log (V : ℝ) + β * R_h * B t) ≤ 1 := by
      dsimp only [B]
      rw [hcancel] at hmul
      have heq : 2 * α_z * (Real.log (V : ℝ) + β * R_h * (1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam))) =
          2 * α_z * (Real.log (V : ℝ) + β * R_h / lam) +
            Real.exp (-((t : ℝ) * (η * lam))) * (2 * α_z * β * R_h * (R₀ - 1 / lam)) := by ring
      linarith
    have habs : 2 * α_z * |lseVec (zβ t)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hlse t) (by linarith)) hlse_bd
    exact (temp_ce_fisher_and_zloss_scaling hV hβ hα p_tgt (z t) v hp_sum).2.2.2.2.2.2.2.2 habs
  exact ⟨hlse, hceil, hpsd⟩

end MuonTempHessianExp

/-! ### 3. Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Exponential Sensitivity Rate -/

section MuonSWAQKVExp

/-- **D31 Theorem 3 (Triple-Ball Rectangular `Muon` `SWA` `Q/K/V` Exponential Sensitivity Rate)**:
Lifts `O32.muon_swa_qk_input_jacobian_bound` to arbitrary rectangular `W_Q, W_K, W_V` starting
outside `1/λ_q, 1/λ_k, 1/λ_v`. -/
theorem muon_swa_qk_input_jacobian_exp_rate {T d d_k d_v : ℕ} (W : ℕ) (i : Fin T)
    (W_Q U_Q W_K U_K : ℕ → Matrix (Fin d_k) (Fin d) ℝ)
    (W_V U_V : ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    {η_q lam_q R_q0 η_k lam_k R_k0 η_v lam_v R_v0 R_x R_k δ_q : ℝ}
    (hη_q : 0 < η_q) (hlam_q : 0 < lam_q) (hηlam_q : η_q * lam_q ≤ 1)
    (hWQ0 : SpecLe (W_Q 0) R_q0) (hRq0 : 1 / lam_q ≤ R_q0) (hUQ : ∀ t, SpecLe (U_Q t) 1)
    (hstepQ : ∀ t, W_Q (t + 1) = (1 - η_q * lam_q) • W_Q t + η_q • U_Q t)
    (hη_k : 0 < η_k) (hlam_k : 0 < lam_k) (hηlam_k : η_k * lam_k ≤ 1)
    (hWK0 : SpecLe (W_K 0) R_k0) (hRk0 : 1 / lam_k ≤ R_k0) (hUK : ∀ t, SpecLe (U_K t) 1)
    (hstepK : ∀ t, W_K (t + 1) = (1 - η_k * lam_k) • W_K t + η_k • U_K t)
    (hη_v : 0 < η_v) (hlam_v : 0 < lam_v) (hηlam_v : η_v * lam_v ≤ 1)
    (hWV0 : SpecLe (W_V 0) R_v0) (hRv0 : 1 / lam_v ≤ R_v0) (hUV : ∀ t, SpecLe (U_V t) 1)
    (hstepV : ∀ t, W_V (t + 1) = (1 - η_v * lam_v) • W_V t + η_v • U_V t)
    (z : ℕ → Fin T → ℝ)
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
    let p : ℕ → Fin T → ℝ := fun t => swaCausalSmax W (z t) i
    let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
    let V : ℕ → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t j => rectMatToEuclLin (W_V t) (x j)
    let D : ℕ → EuclideanSpace ℝ (Fin d_v) :=
      fun t => ∑ j ∈ Win, (p t j * (u t j - μ t)) • V t j
    (∀ t : ℕ, ∀ j ∈ Win, |u t j| ≤ δ_q * R_k * B_q t * B_k t) ∧
    (∀ t : ℕ,
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        B_v t * B_q t * B_k t * δ_q) ∧
    (∀ t : ℕ, ∀ ε_q ε_k ε_v : ℝ, 0 < ε_q → 0 < ε_k → 0 < ε_v →
      R_q0 - 1 / lam_q ≤ ε_q * Real.exp ((t : ℝ) * (η_q * lam_q)) →
      R_k0 - 1 / lam_k ≤ ε_k * Real.exp ((t : ℝ) * (η_k * lam_k)) →
      R_v0 - 1 / lam_v ≤ ε_v * Real.exp ((t : ℝ) * (η_v * lam_v)) →
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / lam_v + ε_v) * (1 / lam_q + ε_q) * (1 / lam_k + ε_k) * δ_q) := by
  intro Win B_q B_k B_v u p μ V D
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hδq_nn : 0 ≤ δ_q := le_trans (norm_nonneg Δq) hΔq
  have hRk_nn : 0 ≤ R_k := le_trans (norm_nonneg (k i)) (hk i hi_mem)
  have hRx_nn : 0 ≤ R_x := le_trans (norm_nonneg (x i)) (hx i hi_mem)
  have heQ := muon_excess_spectral_exp_rate W_Q U_Q hη_q hlam_q hηlam_q hWQ0 hUQ hstepQ hRq0
  have heK := muon_excess_spectral_exp_rate W_K U_K hη_k hlam_k hηlam_k hWK0 hUK hstepK hRk0
  have heV := muon_excess_spectral_exp_rate W_V U_V hη_v hlam_v hηlam_v hWV0 hUV hstepV hRv0
  have hbound_at : ∀ t : ℕ, ∀ bq bk bv : ℝ,
      SpecLe (W_Q t) bq → SpecLe (W_K t) bk → SpecLe (W_V t) bv →
      (∀ j ∈ Win, |u t j| ≤ δ_q * R_k * bq * bk) ∧
      ‖D t‖ ≤ (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        bv * bq * bk * δ_q := by
    intro t bq bk bv hQ hK hV
    have hbq_nn : 0 ≤ bq := hQ.1
    have hbk_nn : 0 ≤ bk := hK.1
    have hbv_nn : 0 ≤ bv := hV.1
    have hu_bd : ∀ j ∈ Win, |u t j| ≤ δ_q * R_k * bq * bk := fun j hj => by
      have hqn : ‖rectMatToEuclLin (W_Q t) Δq‖ ≤ bq * δ_q :=
        le_trans (specLe_norm_rectMatToEuclLin hQ Δq) (mul_le_mul_of_nonneg_left hΔq hbq_nn)
      have hkn : ‖rectMatToEuclLin (W_K t) (k j)‖ ≤ bk * R_k :=
        le_trans (specLe_norm_rectMatToEuclLin hK (k j)) (mul_le_mul_of_nonneg_left (hk j hj) hbk_nn)
      calc |u t j|
          ≤ ‖rectMatToEuclLin (W_Q t) Δq‖ * ‖rectMatToEuclLin (W_K t) (k j)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (bq * δ_q) * (bk * R_k) := mul_le_mul hqn hkn (norm_nonneg _) (by positivity)
        _ = δ_q * R_k * bq * bk := by ring
    have hV_bd : ∀ j ∈ Win, ‖V t j‖ ≤ R_x * bv := fun j hj => by
      have h1 := le_trans (specLe_norm_rectMatToEuclLin hV (x j))
        (mul_le_mul_of_nonneg_left (hx j hj) hbv_nn)
      linarith
    have hjac := swa_attn_score_jacobian_and_lipschitz W i (z t) (u t) (V t) hV_bd
    have hbase : ‖D t‖ ≤ (R_x * bv / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) :=
      le_trans hjac.2.2.2.2.1 hjac.2.2.2.2.2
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
    refine ⟨hu_bd, ?_⟩
    calc ‖D t‖
        ≤ (R_x * bv / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u t j) ^ 2) := hbase
      _ ≤ (R_x * bv / Real.sqrt 2) * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * Umax) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (R_x * R_k * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) *
            bv * bq * bk * δ_q := by dsimp only [Umax]; ring
  exact ⟨fun t => (hbound_at t (B_q t) (B_k t) (B_v t) (heQ.2.1 t) (heK.2.1 t) (heV.2.1 t)).1,
    fun t => (hbound_at t (B_q t) (B_k t) (B_v t) (heQ.2.1 t) (heK.2.1 t) (heV.2.1 t)).2,
    fun t ε_q ε_k ε_v hε_q hε_k hε_v hq hk' hv =>
      (hbound_at t (1 / lam_q + ε_q) (1 / lam_k + ε_k) (1 / lam_v + ε_v)
        (heQ.2.2 t ε_q hε_q hq) (heK.2.2 t ε_k hε_k hk') (heV.2.2 t ε_v hε_v hv)).2⟩

end MuonSWAQKVExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_swa_jac_temp_d31_witness`) -/

section Witnesses

private def rectEmbedD31 (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun r c => if r.val = c.val then 1 else 0

private lemma specLe_rectEmbed32_d31 : SpecLe (rectEmbedD31 3 2) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedD31]
  norm_num

private lemma specLe_rectEmbed42_d31 : SpecLe (rectEmbedD31 4 2) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp only [one_pow, one_mul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.mulVec, rectEmbedD31]
  norm_num

private lemma specLe_smul_d31 {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {c a : ℝ}
    (hM : SpecLe M c) (ha : 0 ≤ a) : SpecLe (a • M) (a * c) := by
  refine ⟨mul_nonneg ha hM.1, fun v => ?_⟩
  have h := hM.2 v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  nlinarith [sq_nonneg a]

/-- **D31 Theorem 4 (Concrete Quantitative Witnesses — 158th Lean File!)**:
All 3 witnesses use **nonzero rectangular matrices initialized strictly outside their absorbing balls**:
1. `W_V ∈ ℝ^{3 × 2}` (`λ_v = 1/2, R_v0 = 4, η_v = 1/2, t = 2`): `‖D 2‖ ≤ 2 + 2 e^{-1/2}`;
2. `W_lm ∈ ℝ^{4 × 2}` (`V = 4, d = 2, β = 2, α_z = 1/16, λ = 1, R₀ = 2, R_h = 1/2, η = 1/2, t = 2`):
   finite-time global PSD for ALL `v : Fin 4 → ℝ`!
3. Triple-ball `W_Q, W_K, W_V ∈ ℝ^{3 × 2}` (`R_q0 = R_k0 = R_v0 = 2, λ_* = 1, η_* = 1/2, t = 2, T = 5, W = 1, δ_q = 1/2`):
   `‖D 2‖ ≤ (1 + e^{-1})³ / 2`! -/
theorem muon_swa_jac_temp_d31_witness :
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_V : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((4 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * (1 / 2)) • W + (1 / 2 : ℝ) • E)
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![999, 999], e2 ![1, 0], e2 ![0, 1], e2 ![999, 999]]
     let Win := swaWin (T := 4) 1 2
     let p := swaCausalSmax 1 z 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • rectMatToEuclLin (W_V 2) (x j)‖ ≤
       2 + 2 * Real.exp (-(1 / 2))) ∧
    (let E := rectEmbedD31 4 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0]
     let z2 : Fin 4 → ℝ := fun k => (2 : ℝ) * (W_lm 2).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h) k
     ∀ v : Fin 4 → ℝ,
       0 ≤ ceFisherQuad z2 (fun k => (2 : ℝ) * v k) +
         zLossHessQuad (1 / 16) z2 (fun k => (2 : ℝ) * v k)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let E := rectEmbedD31 3 2
     let W_Q : ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
       Nat.rec ((2 : ℝ) • E) (fun _ W => (1 - (1 / 2 : ℝ) * 1) • W + (1 / 2 : ℝ) • E)
     let z : ℕ → Fin 5 → ℝ := fun _ _ => 0
     let Δq : EuclideanSpace ℝ (Fin 2) := e2 ![1 / 2, 0]
     let k : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![1, 0]
     let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun _ => e2 ![0, 1]
     let Win := swaWin (T := 5) 1 3
     let u : ℕ → Fin 5 → ℝ :=
       fun t j => inner ℝ (rectMatToEuclLin (W_Q t) Δq) (rectMatToEuclLin (W_Q t) (k j))
     let p : ℕ → Fin 5 → ℝ := fun t => swaCausalSmax 1 (z t) 3
     let μ : ℕ → ℝ := fun t => ∑ j ∈ Win, p t j * u t j
     ‖∑ j ∈ Win, (p 2 j * (u 2 j - μ 2)) • rectMatToEuclLin (W_Q 2) (x j)‖ ≤
       (1 + Real.exp (-1)) ^ 3 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e2 E W_V z u x Win p μ
    have hWV0 : SpecLe (W_V 0) 4 := by
      simpa [W_V] using specLe_smul_d31 specLe_rectEmbed32_d31 (by norm_num : (0 : ℝ) ≤ 4)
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
    have hth := muon_swa_score_jacobian_exp_rate (T := 4) (d := 2) (d_v := 3) 1 2
      W_V (fun _ => E) (η_v := 1 / 2) (lam_v := 1 / 2) (R_v0 := 4) (R_x := 1)
      (by norm_num) (by norm_num) (by norm_num) hWV0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d31) (fun _ => rfl) z u x hx
    have hu_sq : ∑ j ∈ Win, (u j) ^ 2 = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; simp [u]; norm_num
    have hb := hth.2.2.2.2.1 2
    rw [hu_sq] at hb
    have hval : (1 : ℝ) * (1 / (1 / 2) + Real.exp (-((2 : ℝ) * ((1 / 2) * (1 / 2)))) * (4 - 1 / (1 / 2))) /
        Real.sqrt 2 * Real.sqrt 2 = 2 + 2 * Real.exp (-(1 / 2)) := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have he : -((2 : ℝ) * ((1 / 2) * (1 / 2))) = -(1 / 2) := by norm_num
      rw [he]; field_simp [hs]; ring
    exact hb.trans_eq hval
  · intro E W_lm h z2
    have hW0 : SpecLe (W_lm 0) 2 := by
      simpa [W_lm] using specLe_smul_d31 specLe_rectEmbed42_d31 (by norm_num : (0 : ℝ) ≤ 2)
    have hh : ‖h‖ ≤ (1 / 2 : ℝ) := by
      have hsq : ‖h‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [h]
      nlinarith [norm_nonneg h]
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hth := muon_temp_ce_zloss_hessian_exp_rate (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => E) (η := 1 / 2) (lam := 1) (R₀ := 2) (R_h := 1 / 2) (β := 2) (α_z := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num)
      (fun _ => specLe_rectEmbed42_d31) (fun _ => rfl) (by norm_num) (by norm_num)
      (fun _ => (1 / 4 : ℝ)) (by rw [Fin.sum_univ_four]; norm_num) h hh
    exact hth.2.2 2 (by linarith) (by
      have harg : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * 1) = 1 := by norm_num
      rw [harg]; nlinarith)
  · intro e2 E W_Q z Δq k x Win u p μ
    have hW0 : SpecLe (W_Q 0) 2 := by
      simpa [W_Q] using specLe_smul_d31 specLe_rectEmbed32_d31 (by norm_num : (0 : ℝ) ≤ 2)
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
    have hth := muon_swa_qk_input_jacobian_exp_rate (T := 5) (d := 2) (d_k := 3) (d_v := 3) 1 3
      W_Q (fun _ => E) W_Q (fun _ => E) W_Q (fun _ => E)
      (η_q := 1 / 2) (lam_q := 1) (R_q0 := 2)
      (η_k := 1 / 2) (lam_k := 1) (R_k0 := 2)
      (η_v := 1 / 2) (lam_v := 1) (R_v0 := 2)
      (R_x := 1) (R_k := 1) (δ_q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d31) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d31) (fun _ => rfl)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num)
      (fun _ => specLe_rectEmbed32_d31) (fun _ => rfl)
      z Δq hΔq k x hk hx
    have hb := hth.2.1 2
    have hval : (1 * 1 * Real.sqrt ((min 5 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) *
        (1 / 1 + Real.exp (-((2 : ℝ) * ((1 / 2) * 1))) * (2 - 1 / 1)) * (1 / 2) =
        (1 + Real.exp (-1)) ^ 3 / 2 := by
      have hmin : ((min 5 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have he : -((2 : ℝ) * ((1 / 2) * 1)) = -1 := by norm_num
      rw [hmin, he]; field_simp [hs]; ring
    exact hb.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
