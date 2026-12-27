import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.D29MuonZLossExpAndGQAEntry
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O30MuonZLossShiftAndGQAStack
import TheoryLab.NNSubRiemannian.O31MuonZLossHessianAndSWAStack

/-!
# D30 (`D29 × O31 × A30` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **30th `D` milestone, 154th Lean file!**):
# Exponential-Rate `Muon` `CE + Z-Loss` Hessian Entry to Global PSD, Shift-Centering Convexification & Quintuple-Ball `SWA + GQA + SwiGLU` Exponential Entry Rate

Lifts Round-22 `O31` from inside the absorbing balls to arbitrary initializations outside them
(`1 / λ_* ≤ R_*`) and proves finite-time convexification of `CE + Z-Loss`:

1. **Exponential-Rate `Muon` `CE + Z-Loss` Hessian Ceiling & Finite-Time Global PSD Entry
   (`muon_ce_zloss_hessian_exp_rate`)**:
   - For ANY rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`) starting outside `1/λ` (`1/λ ≤ R₀`),
     `B t = 1/λ + exp(-t η λ) * (R₀ - 1/λ)`, proves for ALL `t : ℕ`, `v : Fin V → ℝ`:
     uniform curvature ceiling
     `|ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤ ((1/2) + 2 α_z (1 + log V + R_h B t)) * ∑ (v i)²`,
     AND finite-time global PSD entry whenever `2 α_z (log V + R_h / λ) < 1` and
     `2 α_z R_h (R₀ - 1/λ) ≤ (1 - 2 α_z (log V + R_h / λ)) * exp(t η λ)`!

2. **`Z-Loss` Shift-Centering Convexification Rate (`zloss_shift_convexification_exp_rate`)**:
   - Under GD shift centering `c (t + 1) = c t - η (2 α_z (lseVec z + c t))` (`2 η α_z ≤ 1`),
     proves exact shift invariance `ceFisherQuad (z + c t 1) v = ceFisherQuad z v`,
     exponential curvature ceiling
     `≤ ((1/2) + 2 α_z (1 + exp(-t (2 η α_z)) |lseVec z|)) * ∑ (v i)²`,
     AND guaranteed global PSD for ALL `v : Fin V → ℝ` once
     `2 α_z |lseVec z| ≤ exp(t (2 η α_z))`!

3. **Quintuple-Ball Rectangular `Muon` `SWA + GQA + SwiGLU` Exponential Entry Rate
   (`muon_swa_gqa_swiglu_exp_entry_bound`)**:
   - Shared `W_V_kv` indexed ONLY by `hk : Fin H_kv` (exact KV weight ratio `H_kv / H` and
     KV-cache cap ratio `(min T (W + 1) / T) * (H_kv / H) ≤ ((W + 1) / T) * (H_kv / H)`),
     all 5 rectangular weight families starting outside `1/λ_*` (`1/λ_* ≤ R_*`):
     proves exponential norm envelope `‖h t L i‖ ≤ ‖h₀ i‖ + B_o t √H B_v t + B_d t B_g t B_u t`,
     5-ball entry-time certificate, multi-layer future isolation, AND multi-layer `K * W`
     receptive-field stale-history isolation for ALL `t : ℕ`!

4. **Concrete Quantitative Witnesses (`muon_zloss_convexify_swa_d30_witness`)**:
   - Rectangular `W_lm` strictly outside ball (`V = 4, d = 2, R₀ = 4, λ = 1/2, R_h = 1/2, α_z = 1/8, η = 1/2, t = 2`):
     explicit ceiling AND global PSD for ALL `v : Fin 4 → ℝ`;
   - Genuine non-convex-to-convex transition via shift centering
     (`V = 2, z = ![-6, -6], v = ![1, -1], α_z = 1/4, η = 1/2`): strictly **negative** combined
     Hessian curvature `< 0` at `t = 0`, becoming globally **PSD** for ALL `v : Fin 2 → ℝ` at `t = 4`!
   - `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families
     strictly outside their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, η_* = 1/2, t = 2`):
     KV `8/40 = 1/5`, `‖h_4(2, i)‖ ≤ ‖h₀ i‖ + 2 B₁² + B_d B₁²`, stale token `0` isolation
     (`K = 1`, token `2`), and future token `4` isolation (`K = 4`, tokens `0..3`)!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` `CE + Z-Loss` Hessian Ceiling & Global PSD Entry (`D29 × O31`) -/

section MuonHessianExp

/-- **D30 Theorem 1 (Exponential-Rate `Muon` `CE + Z-Loss` Hessian Ceiling & Global PSD Entry)**:
Lifts `O31.muon_ce_zloss_hessian_psd_and_ceiling` to arbitrary rectangular LM heads starting
outside the `1 / lam` absorbing ball (`1 / lam ≤ R₀`). -/
theorem muon_ce_zloss_hessian_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h * B t)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + R_h / lam) < 1 →
      2 * α_z * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v) := by
  intro z B
  have hlse : ∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t :=
    (muon_zloss_drift_exp_rate hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep hα
      p_tgt hp_nn hp_sum h hRh).2.2.1
  have hceil : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h * B t)) * ∑ i : Fin V, (v i) ^ 2 := by
    intro t v
    have h1 := (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (z t) v hp_sum).2.2.2.2.2.2
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : (1 / 2) + 2 * α_z * (1 + |lseVec (z t)|) ≤
        (1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h * B t) := by
      linarith [hlse t, mul_le_mul_of_nonneg_left (hlse t) (show 0 ≤ 2 * α_z by linarith)]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef hsumv_nn)
  have hpsd : ∀ t : ℕ,
      2 * α_z * (Real.log (V : ℝ) + R_h / lam) < 1 →
      2 * α_z * R_h * (R₀ - 1 / lam) ≤
        (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)) →
      ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v := by
    intro t _ hcond v
    have hexp_pos : 0 < Real.exp (-((t : ℝ) * (η * lam))) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hcond hexp_pos.le
    have hcancel : Real.exp (-((t : ℝ) * (η * lam))) *
        ((1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam))) =
        1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam) := by
      calc Real.exp (-((t : ℝ) * (η * lam))) *
              ((1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) * Real.exp ((t : ℝ) * (η * lam)))
          = (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) *
              (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
        _ = (1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam)) *
              Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
        _ = 1 - 2 * α_z * (Real.log (V : ℝ) + R_h / lam) := by simp
    have hB_le : 2 * α_z * (Real.log (V : ℝ) + R_h * B t) ≤ 1 := by
      have hexpand : 2 * α_z * (Real.log (V : ℝ) + R_h * B t) =
          2 * α_z * (Real.log (V : ℝ) + R_h / lam) +
            Real.exp (-((t : ℝ) * (η * lam))) * (2 * α_z * R_h * (R₀ - 1 / lam)) := by
        dsimp only [B]; ring
      linarith
    have hbound : 2 * α_z * |lseVec (z t)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hlse t) (by linarith)) hB_le
    have hneg : -|lseVec (z t)| ≤ lseVec (z t) := neg_abs_le _
    have hpos : 0 ≤ 1 + 2 * α_z * lseVec (z t) := by
      nlinarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2 * α_z by linarith)]
    exact (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (z t) v hp_sum).2.2.2.2.2.1 hpos
  exact ⟨hlse, hceil, hpsd⟩

end MuonHessianExp

/-! ### 2. `Z-Loss` Shift-Centering Convexification Rate (`D29 × O31 × A30`) -/

section ShiftConvexification

/-- **D30 Theorem 2 (`Z-Loss` Shift-Centering Convexification Rate)**:
GD centering keeps `ceFisherQuad` frozen while exponentially shrinking `|lseVec|`, driving a
possibly non-convex `CE + Z-Loss` Hessian to become globally PSD in `O(log(2 α_z |lse z|)/(η α_z))`
steps. -/
theorem zloss_shift_convexification_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (p_tgt : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, ∀ v : Fin V → ℝ, ceFisherQuad (fun j => z j + c t) v = ceFisherQuad z v) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|)) *
          ∑ i : Fin V, (v i) ^ 2) ∧
    (∀ t : ℕ, 2 * α_z * |lseVec z| ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v) := by
  have hsmax_shift : ∀ s : ℝ, smaxVec (fun j => z j + s) = smaxVec z := fun s => by
    funext i; unfold smaxVec
    have hsum : ∑ k : Fin V, Real.exp (z k + s) = (∑ k : Fin V, Real.exp (z k)) * Real.exp s := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [Real.exp_add, hsum, mul_div_mul_right _ _ (Real.exp_pos s).ne']
  have hfish_shift : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      ceFisherQuad (fun j => z j + c t) v = ceFisherQuad z v := fun t v => by
    unfold ceFisherQuad; rw [hsmax_shift (c t)]
  have hlse_bd : ∀ t : ℕ, |lseVec (fun j => z j + c t)| ≤
      Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z| :=
    (zloss_shift_centering_exp_rate hV hα hη hηα z c hc0 hstep).1
  have hceil : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|)) *
          ∑ i : Fin V, (v i) ^ 2 := by
    intro t v
    have h1 := (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt
      (fun j => z j + c t) v hp_sum).2.2.2.2.2.2
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : (1 / 2) + 2 * α_z * (1 + |lseVec (fun j => z j + c t)|) ≤
        (1 / 2) + 2 * α_z * (1 + Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|) := by
      linarith [hlse_bd t, mul_le_mul_of_nonneg_left (hlse_bd t) (show 0 ≤ 2 * α_z by linarith)]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef hsumv_nn)
  have hpsd : ∀ t : ℕ, 2 * α_z * |lseVec z| ≤ Real.exp ((t : ℝ) * (2 * η * α_z)) →
      ∀ v : Fin V → ℝ,
        0 ≤ ceFisherQuad (fun j => z j + c t) v + zLossHessQuad α_z (fun j => z j + c t) v := by
    intro t hcond v
    have hmul := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (2 * η * α_z)))).le
    have hcancel : Real.exp (-((t : ℝ) * (2 * η * α_z))) * Real.exp ((t : ℝ) * (2 * η * α_z)) = 1 := by
      rw [← Real.exp_add]; simp
    have hbound : 2 * α_z * |lseVec (fun j => z j + c t)| ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left (hlse_bd t) (show 0 ≤ 2 * α_z by linarith)
      linarith
    have hneg : -|lseVec (fun j => z j + c t)| ≤ lseVec (fun j => z j + c t) := neg_abs_le _
    have hpos : 0 ≤ 1 + 2 * α_z * lseVec (fun j => z j + c t) := by
      nlinarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2 * α_z by linarith)]
    exact (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt
      (fun j => z j + c t) v hp_sum).2.2.2.2.2.1 hpos
  exact ⟨hfish_shift, hceil, hpsd⟩

end ShiftConvexification

/-! ### 3. Quintuple-Ball Rectangular `Muon` `SWA + GQA + SwiGLU` Exponential Entry Rate (`D29 × O31 × A30`) -/

section MuonSWAExp

private lemma exp_ball_entry_d30 {R lam η ε₀ : ℝ} {t : ℕ}
    (hcond : R - 1 / lam ≤ ε₀ * Real.exp ((t : ℝ) * (η * lam))) :
    1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R - 1 / lam) ≤ 1 / lam + ε₀ := by
  have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (η * lam)))).le
  have hcancel : Real.exp (-((t : ℝ) * (η * lam))) * (ε₀ * Real.exp ((t : ℝ) * (η * lam))) = ε₀ := by
    calc Real.exp (-((t : ℝ) * (η * lam))) * (ε₀ * Real.exp ((t : ℝ) * (η * lam)))
        = ε₀ * (Real.exp (-((t : ℝ) * (η * lam))) * Real.exp ((t : ℝ) * (η * lam))) := by ring
      _ = ε₀ * Real.exp (-((t : ℝ) * (η * lam)) + (t : ℝ) * (η * lam)) := by rw [← Real.exp_add]
      _ = ε₀ := by simp
  linarith

/-- **D30 Theorem 3 (Quintuple-Ball Rectangular `Muon` `SWA + GQA + SwiGLU` Exponential Entry Rate)**:
Lifts `O31.muon_swa_gqa_swiglu_stack_bound` to arbitrary initializations outside the 5 absorbing
balls (`1 / λ_* ≤ R_*`), preserving exact KV weight/cache compression and multi-layer `K * W`
receptive-field isolation for ALL `t : ℕ`. -/
theorem muon_swa_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
    (hT : 1 ≤ T) (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
    (grp : Fin H → Fin H_kv)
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
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : 1 / lam_v ≤ R_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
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
    (hz_window : ∀ t ℓ u u' i,
      (∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, (i.val ≤ j.val + W ∧ j.val ≤ i.val) → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => swaMHACatBlockStack W ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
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
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i) := by
  intro α V_kv_step WO_step mlp_step h h' B_o B_v B_g B_u B_d
  have hparam_ratio : ((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ) := by
    push_cast
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hH_ne, hdv_ne, hd_ne]
  have hO : ∀ ℓ t, SpecLe (W_O_cat ℓ t) (B_o t) := fun ℓ t =>
    (muon_excess_spectral_exp_rate (W_O_cat ℓ) (U_O_cat ℓ) hη_o hlam_o hηlam_o
      (hWO0 ℓ) (hUO ℓ) (hstepO ℓ) hRo).2.1 t
  have hV : ∀ ℓ hk t, SpecLe (W_V_kv ℓ hk t) (B_v t) := fun ℓ hk t =>
    (muon_excess_spectral_exp_rate (W_V_kv ℓ hk) (U_V_kv ℓ hk) hη_v hlam_v hηlam_v
      (hWV0 ℓ hk) (hUV ℓ hk) (hstepV ℓ hk) hRv).2.1 t
  have hG : ∀ ℓ t, SpecLe (W_gate ℓ t) (B_g t) := fun ℓ t =>
    (muon_excess_spectral_exp_rate (W_gate ℓ) (U_gate ℓ) hη_g hlam_g hηlam_g
      (hWg0 ℓ) (hUg ℓ) (hstepG ℓ) hRg).2.1 t
  have hU : ∀ ℓ t, SpecLe (W_up ℓ t) (B_u t) := fun ℓ t =>
    (muon_excess_spectral_exp_rate (W_up ℓ) (U_up ℓ) hη_u hlam_u hηlam_u
      (hWu0 ℓ) (hUu ℓ) (hstepU ℓ) hRu).2.1 t
  have hD : ∀ ℓ t, SpecLe (W_down ℓ t) (B_d t) := fun ℓ t =>
    (muon_excess_spectral_exp_rate (W_down ℓ) (U_down ℓ) hη_d hlam_d hηlam_d
      (hWd0 ℓ) (hUd ℓ) (hstepD ℓ) hRd).2.1 t
  have hBo_nn : ∀ t, 0 ≤ B_o t := fun t => by dsimp only [B_o]; positivity [show 0 ≤ R_o - 1 / lam_o by linarith]
  have hBv_nn : ∀ t, 0 ≤ B_v t := fun t => by dsimp only [B_v]; positivity [show 0 ≤ R_v - 1 / lam_v by linarith]
  have hBg_nn : ∀ t, 0 ≤ B_g t := fun t => by dsimp only [B_g]; positivity [show 0 ≤ R_g - 1 / lam_g by linarith]
  have hBu_nn : ∀ t, 0 ≤ B_u t := fun t => by dsimp only [B_u]; positivity [show 0 ≤ R_u - 1 / lam_u by linarith]
  have hBd_nn : ∀ t, 0 ≤ B_d t := fun t => by dsimp only [B_d]; positivity [show 0 ≤ R_d - 1 / lam_d by linarith]
  have hswa := fun t : ℕ =>
    swa_gqa_swiglu_stack_bound (H := H) (H_kv := H_kv) (T := T) (d := d) (d_v := d_v)
      (d_ff := d_ff) (L := L) W hT hH hdv grp
      (ε := ε) (L_tot_cat := B_o t) (B_v := B_v t)
      (G := B_g t) (U := B_u t) (D := B_d t)
      hε hL (hBo_nn t) (hBv_nn t) (hBg_nn t) (hBu_nn t) (hBd_nn t)
      (z t) (V_kv_step t) (WO_step t)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hO ℓ t) u)
      (fun ℓ => rectMatToEuclLin (W_gate ℓ t))
      (fun ℓ => rectMatToEuclLin (W_up ℓ t))
      (fun ℓ => rectMatToEuclLin (W_down ℓ t))
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hG ℓ t) u)
      (fun ℓ u => specLe_norm_rectMatToEuclLin (hU ℓ t) u)
      (fun ℓ w => specLe_norm_rectMatToEuclLin (hD ℓ t) w)
      (fun ℓ u hk j hu => by
        calc ‖rectMatToEuclLin (W_V_kv ℓ hk t) (u j)‖
            ≤ B_v t * ‖u j‖ := specLe_norm_rectMatToEuclLin (hV ℓ hk t) (u j)
          _ ≤ B_v t * 1 := mul_le_mul_of_nonneg_left (hu j).le (hBv_nn t)
          _ = B_v t := mul_one _)
      (hz_window t)
      (fun ℓ u u' i hu hk j hj => by dsimp only [V_kv_step]; rw [hu j hj])
      h₀ h₀'
  have hswa0 := hswa 0
  refine ⟨hparam_ratio, hswa0.1, hswa0.2.1, fun t i => (hswa t).2.2.1 i,
    fun t ε_o ε_v ε_g ε_u ε_d _ _ _ _ _ ho hv hg hu hd i => ?_,
    fun t => (hswa t).2.2.2.1,
    fun t => (hswa t).2.2.2.2⟩
  have hbo : B_o t ≤ 1 / lam_o + ε_o := exp_ball_entry_d30 ho
  have hbv : B_v t ≤ 1 / lam_v + ε_v := exp_ball_entry_d30 hv
  have hbg : B_g t ≤ 1 / lam_g + ε_g := exp_ball_entry_d30 hg
  have hbu : B_u t ≤ 1 / lam_u + ε_u := exp_ball_entry_d30 hu
  have hbd : B_d t ≤ 1 / lam_d + ε_d := exp_ball_entry_d30 hd
  have hterm1 : B_o t * Real.sqrt (H : ℝ) * B_v t ≤
      (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) * (1 / lam_v + ε_v) := by
    have h1 : B_o t * Real.sqrt (H : ℝ) ≤ (1 / lam_o + ε_o) * Real.sqrt (H : ℝ) :=
      mul_le_mul_of_nonneg_right hbo (Real.sqrt_nonneg _)
    exact mul_le_mul h1 hbv (hBv_nn t) (mul_nonneg (le_trans (hBo_nn t) hbo) (Real.sqrt_nonneg _))
  have hterm2 : B_d t * B_g t * B_u t ≤
      (1 / lam_d + ε_d) * (1 / lam_g + ε_g) * (1 / lam_u + ε_u) := by
    have h1 : B_d t * B_g t ≤ (1 / lam_d + ε_d) * (1 / lam_g + ε_g) :=
      mul_le_mul hbd hbg (hBg_nn t) (le_trans (hBd_nn t) hbd)
    exact mul_le_mul h1 hbu (hBu_nn t) (mul_nonneg (le_trans (hBd_nn t) hbd) (le_trans (hBg_nn t) hbg))
  linarith [(hswa t).2.2.1 i]

end MuonSWAExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_zloss_convexify_swa_d30_witness`) -/

section Witnesses

private lemma d30_swa_pair_aux
    (grp : Fin 4 → Fin 2)
    (W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ)
    (W_gu0 : Matrix (Fin 3) (Fin 2) ℝ)
    (W_d0 : Matrix (Fin 2) (Fin 3) ℝ)
    (c1 cD : ℕ → ℝ)
    (W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ)
    (W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (W_gate W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ)
    (W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ)
    (V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2))
    (WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ)
    (h₀ h₀' : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hSpecWO0 : SpecLe W_O0 1) (hSpecWgu0 : SpecLe W_gu0 1) (hSpecWd0 : SpecLe W_d0 1)
    (hc1_eq : ∀ t, c1 t = (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1)
    (hcD_eq : ∀ t, cD t = (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2)
    (hWO_eq : ∀ ℓ t, W_O_cat ℓ t = c1 t • W_O0)
    (hWV_eq : ∀ ℓ hk t, W_V_kv ℓ hk t = c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hWg_eq : ∀ ℓ t, W_gate ℓ t = c1 t • W_gu0)
    (hWu_eq : ∀ ℓ t, W_up ℓ t = c1 t • W_gu0)
    (hWd_eq : ∀ ℓ t, W_down ℓ t = cD t • W_d0)
    (hVk_eq : V_kv_step = fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j))
    (hWOs_eq : WO_step = fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t))
    (hmlp_eq : mlp_step = fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t))
      (rectMatToEuclLin (W_up ℓ t)) (rectMatToEuclLin (W_down ℓ t)) u)
    (hz_eq : ∀ t ℓ u i hd j, z t ℓ u i hd j = inner ℝ (u i) (u j)) :
    let B1 : ℝ := 1 + Real.exp (-1)
    let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
    (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
    (∀ i : Fin 5,
      ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
        ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
    (∀ t K i, (∀ j : Fin 5, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin 5, j ≤ i →
      swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K j =
        swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K j) ∧
    (∀ t K i, (∀ j : Fin 5, (i.val ≤ j.val + K * 1 ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K i =
        swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K i) := by
  intro B1 Bd
  subst hVk_eq; subst hWOs_eq; subst hmlp_eq
  have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
  have hc1_0 : c1 0 = 2 := by rw [hc1_eq]; norm_num
  have hcD_0 : cD 0 = 4 := by rw [hcD_eq]; norm_num
  have hstep1 : ∀ t, c1 (t + 1) = (1 - (1 / 2 : ℝ) * 1) * c1 t + 1 / 2 := fun t => by
    rw [hc1_eq, hc1_eq]; ring
  have hstepD1 : ∀ t, cD (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) * cD t + 1 / 2 := fun t => by
    rw [hcD_eq, hcD_eq]; ring
  have hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) 2 := fun ℓ => by
    rw [hWO_eq, hc1_0]; have hs := specLe_smul (2 : ℝ) hSpecWO0; norm_num at hs; exact hs
  have hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) 2 := fun ℓ hk => by
    rw [hWV_eq, hc1_0]; have hs := specLe_smul (2 : ℝ) hSpecI; norm_num at hs; exact hs
  have hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) 2 := fun ℓ => by
    rw [hWg_eq, hc1_0]; have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num at hs; exact hs
  have hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) 2 := fun ℓ => by
    rw [hWu_eq, hc1_0]; have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num at hs; exact hs
  have hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) 4 := fun ℓ => by
    rw [hWd_eq, hcD_0]; have hs := specLe_smul (4 : ℝ) hSpecWd0; norm_num at hs; exact hs
  have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 :=
    fun ℓ t => by rw [hWO_eq, hWO_eq, hstep1, smul_smul, ← add_smul]
  have hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_V_kv ℓ hk t +
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    fun ℓ hk t => by rw [hWV_eq, hWV_eq, hstep1, smul_smul, ← add_smul]
  have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 :=
    fun ℓ t => by rw [hWg_eq, hWg_eq, hstep1, smul_smul, ← add_smul]
  have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 :=
    fun ℓ t => by rw [hWu_eq, hWu_eq, hstep1, smul_smul, ← add_smul]
  have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t + (1 / 2 : ℝ) • W_d0 :=
    fun ℓ t => by rw [hWd_eq, hWd_eq, hstepD1, smul_smul, ← add_smul]
  have hd := muon_swa_gqa_swiglu_exp_entry_bound (H := 4) (H_kv := 2) (T := 5) (d := 2)
    (d_v := 2) (d_ff := 3) (L := 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) grp
    (ε := 1 / 4)
    (η_o := 1 / 2) (lam_o := 1) (R_o := 2)
    (η_v := 1 / 2) (lam_v := 1) (R_v := 2)
    (η_g := 1 / 2) (lam_g := 1) (R_g := 2)
    (η_u := 1 / 2) (lam_u := 1) (R_u := 2)
    (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 4)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    W_O_cat (fun _ _ => W_O0) hWO0 (by norm_num) (fun _ _ => hSpecWO0) hstepO
    W_V_kv (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) hWV0 (by norm_num) (fun _ _ _ => hSpecI) hstepV
    W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => W_d0)
    hWg0 (by norm_num) (fun _ _ => hSpecWgu0) hstepG
    hWu0 (by norm_num) (fun _ _ => hSpecWgu0) hstepU
    hWd0 (by norm_num) (fun _ _ => hSpecWd0) hstepD
    z (fun t ℓ u u' i hu hd j hj => by rw [hz_eq, hz_eq, hu i ⟨by omega, le_rfl⟩, hu j hj])
    h₀ h₀'
  have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
  have hBo : 1 / (1 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * 1))) * (2 - 1 / 1) = B1 := by
    dsimp only [B1]; norm_num
  have hBd : 1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / 2)))) * (4 - 1 / (1 / 2)) = Bd := by
    dsimp only [Bd]; norm_num; ring
  have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
  rcases hd with ⟨_, _, _, hbd, _, hfut_iso, hrf_iso⟩
  refine ⟨by norm_num, fun i => ?_, fun t K i hp j hj => ?_, fun t K i hp => ?_⟩
  · have hb := hbd 2 i
    simp only [h14, hBo, hBd, hsq4] at hb
    exact hb.trans_eq (by ring)
  · have hf := hfut_iso t K i hp j hj; simp only [h14] at hf; exact hf
  · have hr := hrf_iso t K i hp; simp only [h14] at hr; exact hr

/-- **D30 Theorem 4 (Concrete Quantitative Witnesses — 30th `D` Milestone, 154th Lean File!)**:
1. Rectangular `W_lm` strictly outside `1/λ` (`V = 4, d = 2, R₀ = 4, λ = 1/2, R_h = 1/2, α_z = 1/8, η = 1/2, t = 2`):
   explicit curvature ceiling AND global PSD for ALL `v : Fin 4 → ℝ`;
2. Genuine non-convex-to-convex transition via shift centering
   (`V = 2, z = ![-6, -6], v = ![1, -1], α_z = 1/4, η = 1/2`): strictly negative combined
   Hessian curvature `< 0` at `t = 0`, becoming globally PSD for ALL `v : Fin 2 → ℝ` at `t = 4`!
3. `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families
   strictly outside their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, η_* = 1/2, t = 2`):
   KV `8/40 = 1/5`, `‖h_4(2, i)‖ ≤ ‖h₀ i‖ + 2 B₁² + B_d B₁²`, stale token `0` isolation (`K = 1`, token `2`),
   and future token `4` isolation (`K = 4`, tokens `0..3`)! -/
theorem muon_zloss_convexify_swa_d30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ v : Fin 4 → ℝ,
       |ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v| ≤
         ((1 / 2) + (1 / 4) * (1 + Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)))) *
           ∑ i : Fin 4, (v i) ^ 2) ∧
     (∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z 2) v + zLossHessQuad (1 / 8) (z 2) v)) ∧
    (let z : Fin 2 → ℝ := ![-6, -6]
     let v : Fin 2 → ℝ := ![1, -1]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     ceFisherQuad (fun j => z j + c 0) v + zLossHessQuad (1 / 4) (fun j => z j + c 0) v < 0 ∧
     ∀ w : Fin 2 → ℝ,
       0 ≤ ceFisherQuad (fun j => z j + c 4) w + zLossHessQuad (1 / 4) (fun j => z j + c 4) w) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 1 else 0
     let c1 : ℕ → ℝ := fun t => (1 / 2 : ℝ) ^ t * 2 + (1 - (1 / 2 : ℝ) ^ t) * 1
     let cD : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ t => c1 t • W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ t => c1 t • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ t => c1 t • W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ t => cD t • W_d0
     let V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_stale : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![0, 1], e ![1, 1], e ![1, 0], e ![0, 1]]
     let h_fut : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![1, 0], e ![0, 1], e ![1, 1], e ![1, 0], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j)) := by
  have he1_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_gt : (20 : ℝ) < Real.exp 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  have he3_lt : Real.exp 3 < (32 : ℝ) := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 ≤ (32 : ℝ) by norm_num]
  have hlog4_le : Real.log 4 ≤ (3 / 2 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; linarith
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog2_le : Real.log 2 ≤ (3 / 4 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow] at hlog4_le
    norm_num at hlog4_le; linarith
  have hlog2_gt : (3 / 5 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h5 : (Real.exp (3 / 5 : ℝ)) ^ 5 < (2 : ℝ) ^ 5 := by
      have : (Real.exp (3 / 5 : ℝ)) ^ 5 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; norm_num; linarith
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 5
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro e W₀ cT W_lm h z
    have hSpecW0 : SpecLe W₀ 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, W₀]
      norm_num
    have hW0 : SpecLe (W_lm 0) 4 := by
      have hs := specLe_smul (4 : ℝ) hSpecW0; norm_num [W_lm, cT] at hs ⊢; exact hs
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm t + (1 / 2 : ℝ) • W₀ := by
      intro t; dsimp only [W_lm, cT]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hRh : ‖h‖ ≤ 1 / 2 := by
      have hsq : ‖h‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [h, e]
      nlinarith [norm_nonneg h]
    have hd := muon_ce_zloss_hessian_exp_rate (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (R_h := 1 / 2) (α_z := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (fun _ => hSpecW0) hstep
      (by norm_num) ![0, 0, 0, 1] (fun i => by fin_cases i <;> norm_num)
      (by rw [Fin.sum_univ_four]; simp) h hRh
    refine ⟨fun v => (hd.2.1 2 v).trans_eq (by dsimp only []; norm_num; exact Or.inl (by ring)),
      hd.2.2 2 (by norm_num; linarith) ?_⟩
    have hehalf : (1 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
    norm_num
    nlinarith
  · intro z v c
    have hZ : ∑ i : Fin 2, Real.exp (z i) = 2 * Real.exp (-6) := by
      rw [Fin.sum_univ_two]; simp [z]; ring
    have hs : ∀ i : Fin 2, smaxVec z i = 1 / 2 := fun i => by
      unfold smaxVec; rw [hZ]
      fin_cases i <;> simp [z] <;> field_simp [(Real.exp_pos (-6 : ℝ)).ne']
    have hlse : lseVec z = Real.log 2 - 6 := by
      unfold lseVec; rw [hZ, Real.log_mul (by norm_num) (Real.exp_pos (-6)).ne', Real.log_exp]; ring
    have hc0_eq : c 0 = 0 := rfl
    have hneg0 : ceFisherQuad (fun j => z j + c 0) v + zLossHessQuad (1 / 4) (fun j => z j + c 0) v < 0 := by
      have hz0 : (fun j : Fin 2 => z j + c 0) = z := by funext j; rw [hc0_eq, add_zero]
      rw [hz0]
      have hμ : ∑ i : Fin 2, smaxVec z i * v i = 0 := by
        rw [Fin.sum_univ_two]; simp [hs, v]
      have hfish : ceFisherQuad z v = 1 := by
        unfold ceFisherQuad; rw [hμ, Fin.sum_univ_two]; simp [hs, v]; norm_num
      have hzl : zLossHessQuad (1 / 4) z v = Real.log 2 / 2 - 3 := by
        unfold zLossHessQuad; rw [hμ, hlse, hfish]; ring
      rw [hfish, hzl]; linarith
    have hconv := zloss_shift_convexification_exp_rate (V := 2) (α_z := 1 / 4) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ![0, 1] (by rw [Fin.sum_univ_two]; simp) z c rfl (fun _ => rfl)
    have hthresh : 2 * (1 / 4 : ℝ) * |lseVec z| ≤ Real.exp (((4 : ℕ) : ℝ) * (2 * (1 / 2 : ℝ) * (1 / 4))) := by
      rw [hlse, abs_of_neg (by linarith)]
      norm_num; linarith
    exact ⟨hneg0, hconv.2.2 4 hthresh⟩
  · intro e grp W_O0 W_gu0 W_d0 c1 cD W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_stale h_fut B1 Bd
    have hSpecWO0 : SpecLe W_O0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two, W_O0]
      norm_num
      nlinarith [sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1)), sq_nonneg (v (2, 0)),
        sq_nonneg (v (2, 1)), sq_nonneg (v (3, 0)), sq_nonneg (v (3, 1))]
    have hSpecWgu0 : SpecLe W_gu0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_gu0]
      norm_num
    have hSpecWd0 : SpecLe W_d0 1 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_d0]
      norm_num; nlinarith [sq_nonneg (v 2)]
    rcases d30_swa_pair_aux grp W_O0 W_gu0 W_d0 c1 cD W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_stale
      hSpecWO0 hSpecWgu0 hSpecWd0 (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rfl rfl rfl (fun _ _ _ _ _ _ => rfl) with ⟨hs1, hs2, _, hs4⟩
    rcases d30_swa_pair_aux grp W_O0 W_gu0 W_d0 c1 cD W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_fut
      hSpecWO0 hSpecWgu0 hSpecWd0 (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rfl rfl rfl (fun _ _ _ _ _ _ => rfl) with ⟨_, _, hf3, _⟩
    refine ⟨hs1, hs2, fun t => hs4 t 1 2 ?_, fun t j hj => hf3 t 4 3 ?_ j hj⟩
    · intro k hk
      fin_cases k
      · exact absurd hk.1 (by norm_num)
      · simp only [Fin.mk_one, h_stale, h₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      · simp only [Fin.reduceFinMk, h_stale, h₀, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · simp only [Fin.reduceFinMk, h_stale, h₀, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      · exact absurd hk.2 (by norm_num)
    · intro k hk
      fin_cases k
      · simp only [Fin.zero_eta, h_fut, h₀, Matrix.cons_val_zero]
      · simp only [Fin.mk_one, h_fut, h₀, Matrix.cons_val_one, Matrix.cons_val_zero]
      · simp only [Fin.reduceFinMk, h_fut, h₀, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · simp only [Fin.reduceFinMk, h_fut, h₀, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
      · exact absurd (Fin.le_def.mp hk) (by norm_num)

end Witnesses

end TheoryLab.NNSubRiemannian
