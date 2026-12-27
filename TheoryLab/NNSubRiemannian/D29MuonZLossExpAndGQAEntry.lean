import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.D24MuonExpRateAttnHoeffdingAndRMSDecay
import TheoryLab.NNSubRiemannian.D28MuonLSKLExpAndSwiGLURate
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O30MuonZLossShiftAndGQAStack

/-!
# D29 (`D24 × D28 × O30 × A29` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5` — **150th Lean File Milestone!**):
# Exponential-Rate `Muon` `Z-Loss` Drift Control, Geometric `Z-Loss` Shift-Centering Rate & Quintuple-Ball `GQA + SwiGLU` Exponential Entry Rate

Lifts Round-21 `O30` from inside the absorbing balls to arbitrary initializations outside them
(`1 / λ_* ≤ R_*`) and turns `z-loss` shift-centering into an explicit exponential decay law:

1. **Exponential-Rate `Muon` `Z-Loss` Logit-Drift & Regularized-`CE` Gradient Ceiling (`muon_zloss_drift_exp_rate`)**:
   - For ANY rectangular `W_lm ∈ ℝ^{V × d}` (`V ≥ 1`) starting outside `1/λ_lm` (`1/λ_lm ≤ R₀`),
     `α_z > 0`, simplex `p`, `‖h‖ ≤ R_h`, and `B t = 1/λ_lm + exp(-(t η λ_lm)) * (R₀ - 1/λ_lm)`:
     proves for ALL `t : ℕ`:
     - `SpecLe (W_lm t) (B t)` and `|z t j| ≤ R_h * B t` (zero `√d` factor!);
     - `|lseVec (z t)| ≤ Real.log V + R_h * B t`;
     - `zLoss α_z (z t) ≤ α_z * (Real.log V + R_h * B t)²`;
     - `‖∇ (CE + zLoss)‖₁ ≤ 2 + 2 * α_z * (Real.log V + R_h * B t)`!

2. **Exponential `Z-Loss` Shift-Centering Convergence Rate (`zloss_shift_centering_exp_rate`)**:
   - For `0 < η`, `0 < α_z`, `2 * η * α_z ≤ 1`, and GD shift `c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))`
     (`c 0 = 0`): proves **`|lseVec (z + c t)| ≤ exp(-(t * (2 η α_z))) * |lseVec z|`**,
     **`zLoss α_z (z + c t) ≤ exp(-(t * (4 η α_z))) * zLoss α_z z`**, and entry condition
     `|lseVec z| ≤ ε_z * exp(t * (2 η α_z)) → |lseVec (z + c t)| ≤ ε_z`!

3. **Quintuple-Ball Rectangular `Muon` `GQA + SwiGLU` Exponential Entry Rate (`muon_gqa_swiglu_exp_entry_bound`)**:
   - Shared `W_V_kv` indexed ONLY by `hk : Fin H_kv` (exact KV parameter ratio `H_kv / H`), all 5
     rectangular weight families starting outside `1/λ_*` (`1/λ_* ≤ R_*`):
     proves for ALL `t : ℕ`, `L ≥ 1` (`α = β = 1/L`), `i : Fin T`:
     **`‖h t L i‖ ≤ ‖h₀ i‖ + B_o t * √H * B_v t + B_d t * B_g t * B_u t`**,
     5-ball entry-time certificate, and exact future-token zero isolation!

4. **Concrete Quantitative Witnesses (`muon_zloss_gqa_d29_witness`)**:
   - `V = 4, d = 2, α_z = 1/4, λ_lm = 1/2, R₀ = 4, η = 1/2, R_h = 1/2, t = 2`:
     `|lseVec (z 2)| ≤ log 4 + 1 + e^{-1/2}` & `‖∇ (CE + zLoss)‖₁ ≤ 2 + (log 4 + 1 + e^{-1/2}) / 2`;
   - GD centering `V = 4, α_z = 1/4, η = 1/2, z = ![2, 2, 2, 2], t = 4 → |lseVec| ≤ e^{-1} * (2 + log 4)`;
   - `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families strictly outside
     their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, η_* = 1/2, t = 2`):
     KV ratio `= 1/2`, **`‖h_4(2, i)‖ ≤ ‖h₀ i‖ + 2 * B₁² + B_d * B₁²`** + token `0` isolated!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exponential-Rate `Muon` `Z-Loss` Logit-Drift & Gradient Ceiling (`D24 × O30 × A29`) -/

section MuonZLossExp

/-- **D29 Theorem 1 (Exponential-Rate `Muon` `Z-Loss` Drift & Regularized-`CE` Gradient Ceiling)**:
Extends `O30.muon_zloss_ce_grad_and_drift` to rectangular LM heads starting outside `1/λ_lm`. -/
theorem muon_zloss_drift_exp_rate {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : 1 / lam ≤ R₀) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    let B : ℕ → ℝ := fun t => 1 / lam + Real.exp (-((t : ℝ) * (η * lam))) * (R₀ - 1 / lam)
    (∀ t : ℕ, SpecLe (W_lm t) (B t)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h * B t) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h * B t) ^ 2) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * (Real.log (V : ℝ) + R_h * B t)) := by
  intro z B
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (B t) := fun t =>
    (muon_excess_spectral_exp_rate W_lm U_lm hη hlam hηlam hW0 hU hstep hR₀).2.1 t
  have hcoord : ∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h * B t := fun t j => by
    have hnorm := PiLp.norm_apply_le (rectMatToEuclLin (W_lm t) h) j
    have hle : |z t j| ≤ ‖rectMatToEuclLin (W_lm t) h‖ := by
      simpa [z, rectMatToEuclLin, Real.norm_eq_abs] using hnorm
    calc |z t j| ≤ ‖rectMatToEuclLin (W_lm t) h‖ := hle
      _ ≤ B t * ‖h‖ := specLe_norm_rectMatToEuclLin (hspec t) h
      _ ≤ B t * R_h := mul_le_mul_of_nonneg_left hRh (hspec t).1
      _ = R_h * B t := mul_comm _ _
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  have hlse : ∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h * B t := fun t => by
    have hsum_pos : 0 < ∑ j : Fin V, Real.exp (z t j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hup : lseVec (z t) ≤ Real.log (V : ℝ) + R_h * B t := by
      have hle_sum : ∑ j : Fin V, Real.exp (z t j) ≤ (V : ℝ) * Real.exp (R_h * B t) := by
        calc ∑ j : Fin V, Real.exp (z t j)
            ≤ ∑ _j : Fin V, Real.exp (R_h * B t) :=
              Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ((abs_le.mp (hcoord t j)).2)
          _ = (V : ℝ) * Real.exp (R_h * B t) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc lseVec (z t) = Real.log (∑ j : Fin V, Real.exp (z t j)) := rfl
        _ ≤ Real.log ((V : ℝ) * Real.exp (R_h * B t)) := Real.log_le_log hsum_pos hle_sum
        _ = Real.log (V : ℝ) + R_h * B t := by
            rw [Real.log_mul hVpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlo : -(Real.log (V : ℝ) + R_h * B t) ≤ lseVec (z t) := by
      let j0 : Fin V := ⟨0, by omega⟩
      have hle_sum : Real.exp (-(R_h * B t)) ≤ ∑ j : Fin V, Real.exp (z t j) := by
        calc Real.exp (-(R_h * B t))
            ≤ Real.exp (z t j0) := Real.exp_le_exp.mpr ((abs_le.mp (hcoord t j0)).1)
          _ ≤ ∑ j : Fin V, Real.exp (z t j) :=
              Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
      have hlb : -(R_h * B t) ≤ lseVec (z t) := by
        calc -(R_h * B t) = Real.log (Real.exp (-(R_h * B t))) := (Real.log_exp _).symm
          _ ≤ Real.log (∑ j : Fin V, Real.exp (z t j)) :=
              Real.log_le_log (Real.exp_pos _) hle_sum
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hzl : ∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h * B t) ^ 2 := fun t => by
    unfold zLoss
    have hsq : (lseVec (z t)) ^ 2 ≤ (Real.log (V : ℝ) + R_h * B t) ^ 2 := by
      rw [← sq_abs (lseVec (z t))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlse t) 2
    exact mul_le_mul_of_nonneg_left hsq hα.le
  have hl1 : ∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * (Real.log (V : ℝ) + R_h * B t) := fun t => by
    have hce := ce_softmax_grad_and_bounds hV p (z t) hp_nn hp_sum
    have hzg := palm_olmo_zloss_geometry hV hα (z t)
    have hbase : ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * |lseVec (z t)| := by
      calc ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j|
          ≤ ∑ j : Fin V, (|smaxVec (z t) j - p j| + |2 * α_z * lseVec (z t) * smaxVec (z t) j|) :=
            Finset.sum_le_sum fun j _ => abs_add_le _ _
        _ = (∑ j : Fin V, |smaxVec (z t) j - p j|) +
              ∑ j : Fin V, |2 * α_z * lseVec (z t) * smaxVec (z t) j| := Finset.sum_add_distrib
        _ = 2 * tvDist (smaxVec (z t)) p + 2 * α_z * |lseVec (z t)| := by
            rw [hce.2.2.1, hzg.2.2.2.2.2]
        _ ≤ 2 + 2 * α_z * |lseVec (z t)| := by linarith [hce.2.2.2.1]
    have hm := mul_le_mul_of_nonneg_left (hlse t) (show 0 ≤ 2 * α_z by linarith)
    linarith
  exact ⟨hspec, hcoord, hlse, hzl, hl1⟩

end MuonZLossExp

/-! ### 2. Exponential `Z-Loss` Shift-Centering Convergence Rate (`O30 × D24`) -/

section ZLossShiftExp

/-- **D29 Theorem 2 (Exponential `Z-Loss` Shift-Centering Convergence Rate)**:
Turns `O30.zloss_shift_centering_gd_step` into exponential contraction via `1 - x ≤ exp (-x)`. -/
theorem zloss_shift_centering_exp_rate {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ}
    (hα : 0 < α_z) (_hη : 0 < η) (hηα : 2 * η * α_z ≤ 1)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, |lseVec (fun j => z j + c t)| ≤
      Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z|) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) ≤
      Real.exp (-((t : ℝ) * (4 * η * α_z))) * zLoss α_z z) ∧
    (∀ t : ℕ, ∀ ε_z : ℝ, 0 < ε_z →
      |lseVec z| ≤ ε_z * Real.exp ((t : ℝ) * (2 * η * α_z)) →
      |lseVec (fun j => z j + c t)| ≤ ε_z) := by
  have ho30 := zloss_shift_centering_gd_step hV hα z c hc0 hstep
  have h1m_nn : 0 ≤ 1 - 2 * η * α_z := by linarith
  have hpow_exp : ∀ t : ℕ, (1 - 2 * η * α_z) ^ t ≤ Real.exp (-((t : ℝ) * (2 * η * α_z))) := by
    intro t
    have h1 : 1 - 2 * η * α_z ≤ Real.exp (-(2 * η * α_z)) := by
      have := Real.add_one_le_exp (-(2 * η * α_z)); linarith
    calc (1 - 2 * η * α_z) ^ t
        ≤ (Real.exp (-(2 * η * α_z))) ^ t := pow_le_pow_left₀ h1m_nn h1 t
      _ = Real.exp ((t : ℝ) * (-(2 * η * α_z))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-((t : ℝ) * (2 * η * α_z))) := by ring_nf
  have hlse_bd : ∀ t : ℕ, |lseVec (fun j => z j + c t)| ≤
      Real.exp (-((t : ℝ) * (2 * η * α_z))) * |lseVec z| := fun t => by
    rw [ho30.2.1 t, abs_mul, abs_of_nonneg (pow_nonneg h1m_nn t)]
    exact mul_le_mul_of_nonneg_right (hpow_exp t) (abs_nonneg _)
  have hzl_bd : ∀ t : ℕ, zLoss α_z (fun j => z j + c t) ≤
      Real.exp (-((t : ℝ) * (4 * η * α_z))) * zLoss α_z z := fun t => by
    rw [ho30.2.2.1 t]
    have hpow2 : (1 - 2 * η * α_z) ^ (2 * t) ≤ Real.exp (-((t : ℝ) * (4 * η * α_z))) := by
      rw [mul_comm 2 t, pow_mul]
      calc ((1 - 2 * η * α_z) ^ t) ^ 2
          ≤ (Real.exp (-((t : ℝ) * (2 * η * α_z)))) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg h1m_nn t) (hpow_exp t) 2
        _ = Real.exp ((2 : ℝ) * (-((t : ℝ) * (2 * η * α_z)))) := by
            rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp (-((t : ℝ) * (4 * η * α_z))) := by ring_nf
    have hzl_nn : 0 ≤ zLoss α_z z := mul_nonneg hα.le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hpow2 hzl_nn
  refine ⟨hlse_bd, hzl_bd, fun t ε_z _ hcond => ?_⟩
  have hm := mul_le_mul_of_nonneg_left hcond (Real.exp_pos (-((t : ℝ) * (2 * η * α_z)))).le
  have hcancel : Real.exp (-((t : ℝ) * (2 * η * α_z))) *
      (ε_z * Real.exp ((t : ℝ) * (2 * η * α_z))) = ε_z := by
    calc Real.exp (-((t : ℝ) * (2 * η * α_z))) * (ε_z * Real.exp ((t : ℝ) * (2 * η * α_z)))
        = ε_z * (Real.exp (-((t : ℝ) * (2 * η * α_z))) * Real.exp ((t : ℝ) * (2 * η * α_z))) := by
          ring
      _ = ε_z * Real.exp (-((t : ℝ) * (2 * η * α_z)) + (t : ℝ) * (2 * η * α_z)) := by
          rw [← Real.exp_add]
      _ = ε_z := by simp
  linarith [hlse_bd t]

end ZLossShiftExp

/-! ### 3. Quintuple-Ball Rectangular `Muon` `GQA + SwiGLU` Exponential Entry Rate (`D24 × D28 × O30 × A29`) -/

section MuonGQAExp

/-- **D29 Theorem 3 (Quintuple-Ball Rectangular `Muon` `GQA + SwiGLU` Exponential Entry Rate)**:
Shared `W_V_kv` indexed only by `hk : Fin H_kv` (true `H_kv / H` parameter saving), all 5
rectangular weight families starting outside `1/λ_*` (`1/λ_* ≤ R_*`). -/
theorem muon_gqa_swiglu_exp_entry_bound {H H_kv T d d_v d_ff L : ℕ}
    (hH : 1 ≤ H) (hdv : 1 ≤ d_v) (hd : 1 ≤ d)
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
    (hz_causal : ∀ t ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ hd : Fin H, ∀ j : Fin T, j ≤ i → z t ℓ u' i hd j = z t ℓ u i hd j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let α : ℝ := 1 / (L : ℝ)
    let V_kv_step : ℕ → ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin H_kv → Fin T → EuclideanSpace ℝ (Fin d_v) :=
      fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
    let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
    let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
        (rectMatToEuclLin (W_down ℓ t)) u
    let h := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀
    let h' := fun t => fullMHACatBlockStack ε α α (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀'
    let B_o : ℕ → ℝ := fun t => 1 / lam_o + Real.exp (-((t : ℝ) * (η_o * lam_o))) * (R_o - 1 / lam_o)
    let B_v : ℕ → ℝ := fun t => 1 / lam_v + Real.exp (-((t : ℝ) * (η_v * lam_v))) * (R_v - 1 / lam_v)
    let B_g : ℕ → ℝ := fun t => 1 / lam_g + Real.exp (-((t : ℝ) * (η_g * lam_g))) * (R_g - 1 / lam_g)
    let B_u : ℕ → ℝ := fun t => 1 / lam_u + Real.exp (-((t : ℝ) * (η_u * lam_u))) * (R_u - 1 / lam_u)
    let B_d : ℕ → ℝ := fun t => 1 / lam_d + Real.exp (-((t : ℝ) * (η_d * lam_d))) * (R_d - 1 / lam_d)
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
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
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro α V_kv_step WO_step mlp_step h h' B_o B_v B_g B_u B_d
  have hratio : ((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ) := by
    push_cast
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hH_ne, hdv_ne, hd_ne]
  have hd28 := muon_concat_mha_swiglu_exp_entry_bound (H := H) (T := T) (d := d) (d_v := d_v)
    (d_ff := d_ff) (L := L) (ε := ε)
    hε hL hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo hUO hstepO
    (fun ℓ hd t => W_V_kv ℓ (grp hd) t) (fun ℓ hd t => U_V_kv ℓ (grp hd) t)
    (fun ℓ hd => hWV0 ℓ (grp hd)) hRv (fun ℓ hd t => hUV ℓ (grp hd) t) (fun ℓ hd t => hstepV ℓ (grp hd) t)
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD
    z hz_causal h₀ h₀'
  exact ⟨hratio, hd28.1, hd28.2.1, hd28.2.2⟩

end MuonGQAExp

/-! ### 4. Concrete Quantitative Witnesses (`muon_zloss_gqa_d29_witness`) -/

section Witnesses

/-- **D29 Theorem 4 (Concrete Quantitative Witnesses — 150th Lean File Milestone!)**:
1. `V = 4, d = 2, α_z = 1/4, λ_lm = 1/2, R₀ = 4, η = 1/2, R_h = 1/2, t = 2`:
   `|lseVec (z 2)| ≤ log 4 + 1 + e^{-1/2}` & `‖∇ (CE + zLoss)‖₁ ≤ 2 + (log 4 + 1 + e^{-1/2}) / 2`;
2. GD shift centering `V = 4, α_z = 1/4, η = 1/2, z = ![2, 2, 2, 2], t = 4`:
   `|lseVec (z + c 4)| ≤ e^{-1} * (2 + log 4)`;
3. `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4`, all 5 rectangular families strictly outside
   their balls (`R_o = R_v = R_g = R_u = 2, R_d = 4, η_* = 1/2, t = 2`):
   KV ratio `= 1/2`, **`‖h_4(2, i)‖ ≤ ‖h₀ i‖ + 2 * B₁² + B_d * B₁²`** + token `0` isolated! -/
theorem muon_zloss_gqa_d29_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 1 else 0
     let cT : ℕ → ℝ := fun t => (3 / 4 : ℝ) ^ t * 4 + (1 - (3 / 4 : ℝ) ^ t) * 2
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun t => cT t • W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     |lseVec (z 2)| ≤ Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)) ∧
     ∑ j : Fin 4, |(smaxVec (z 2) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z 2) * smaxVec (z 2) j| ≤
       2 + (Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ))) / 2) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - (1 / 2 : ℝ) * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     |lseVec (fun j => z j + c 4)| ≤ Real.exp (-1) * (2 + Real.log 4)) ∧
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
     let V_kv_step : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j)
     let WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t)
     let mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
       fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t)) (rectMatToEuclLin (W_up ℓ t))
         (rectMatToEuclLin (W_down ℓ t)) u
     let z : ℕ → ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 4 → Fin 3 → ℝ :=
       fun _ _ u i _ j => inner ℝ (u i) (u j)
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let B1 : ℝ := 1 + Real.exp (-1)
     let Bd : ℝ := 2 + 2 * Real.exp (-(1 / 2 : ℝ))
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 2 * B1 ^ 2 + Bd * B1 ^ 2) ∧
     fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀' 4 0 =
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) h₀ 4 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e W₀ cT W_lm p h z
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
    have hd := muon_zloss_drift_exp_rate (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 4) (R_h := 1 / 2) (α_z := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hW0 (by norm_num) (fun _ => hSpecW0) hstep
      (by norm_num) p (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h hRh
    have harg : Real.log ((4 : ℕ) : ℝ) + (1 / 2 : ℝ) *
        (1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / 2)))) * (4 - 1 / (1 / 2 : ℝ))) =
        Real.log 4 + 1 + Real.exp (-(1 / 2 : ℝ)) := by norm_num; ring
    exact ⟨(hd.2.2.1 2).trans_eq harg, (hd.2.2.2.2 2).trans_eq (by rw [harg]; ring)⟩
  · intro z c
    have hlse : lseVec z = 2 + Real.log 4 := by
      unfold lseVec
      have hsum : ∑ j : Fin 4, Real.exp (z j) = 4 * Real.exp 2 := by
        rw [Fin.sum_univ_four]; simp [z]; ring
      rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp]; ring
    have hd := (zloss_shift_centering_exp_rate (V := 4) (α_z := 1 / 4) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) z c rfl (fun _ => rfl)).1 4
    have hlse_nn : 0 ≤ 2 + Real.log 4 := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
    rw [hlse, abs_of_nonneg hlse_nn] at hd
    exact hd.trans_eq (by norm_num)
  · intro e grp W_O0 W_gu0 W_d0 c1 cD W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h₀' B1 Bd
    have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
      refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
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
    have hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWO0; norm_num [W_O_cat, c1] at hs ⊢; exact hs
    have hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) 2 := fun _ _ => by
      have hs := specLe_smul (2 : ℝ) hSpecI; norm_num [W_V_kv, c1] at hs ⊢; exact hs
    have hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_gate, c1] at hs ⊢; exact hs
    have hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) 2 := fun _ => by
      have hs := specLe_smul (2 : ℝ) hSpecWgu0; norm_num [W_up, c1] at hs ⊢; exact hs
    have hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) 4 := fun _ => by
      have hs := specLe_smul (4 : ℝ) hSpecWd0; norm_num [W_down, cD] at hs ⊢; exact hs
    have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 := by
      intro _ t; dsimp only [W_O_cat, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_V_kv ℓ hk t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ t; dsimp only [W_V_kv, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_gate, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ t; dsimp only [W_up, c1]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t + (1 / 2 : ℝ) • W_d0 := by
      intro _ t; dsimp only [W_down, cD]; rw [smul_smul, ← add_smul]; congr 1; ring
    have hd := muon_gqa_swiglu_exp_entry_bound (H := 4) (H_kv := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (by norm_num) (by norm_num) (by norm_num) grp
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
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z 2) (gqaLift grp (V_kv_step 2)) (WO_step 2) (mlp_step 2) x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z 2) (gqaLift grp (V_kv_step 2))
          (WO_step 2) (mlp_step 2) x 4 :=
      fun x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α (z 2) (gqaLift grp (V_kv_step 2))
        (WO_step 2) (mlp_step 2) x 4) h14.symm
    have hBo : 1 / (1 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * 1))) * (2 - 1 / 1) = B1 := by
      dsimp only [B1]; norm_num
    have hBd : 1 / (1 / 2 : ℝ) + Real.exp (-(((2 : ℕ) : ℝ) * (1 / 2 * (1 / 2)))) * (4 - 1 / (1 / 2)) = Bd := by
      dsimp only [Bd]; norm_num; ring
    have hsq4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by norm_num
    refine ⟨by norm_num, fun i => ?_, ?_⟩
    · rw [hst h₀]
      have h1 := hd.2.1 2 i
      exact le_of_eq_of_le (by congr 1) (h1.trans_eq (by dsimp only; rw [hBo, hBd, hsq4]; ring))
    · rw [hst h₀', hst h₀]
      exact hd.2.2.2 2 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl

end Witnesses

end TheoryLab.NNSubRiemannian
