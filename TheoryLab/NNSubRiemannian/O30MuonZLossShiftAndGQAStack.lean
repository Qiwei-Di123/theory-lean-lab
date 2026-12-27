import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat

/-!
# O30 (`O29 × A29 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **30th `O` milestone, 149th Lean file!**):
# `Muon`-Trained `Z-Loss` Regularized `CE` Gradient/Stability, Exact `Z-Loss` Shift-Centering Step & Rectangular 5-Ball `GQA + SwiGLU` Full Stack

Couples Round-21 opener `A29` (`zLoss`, `palm_olmo_zloss_geometry`, `ce_softmax_grad_and_bounds`,
`gqa_concat_swiglu_stack_bound`) with `O25.muon_multistep_spectral_envelope` and
`O29.rectMatToEuclLin`:

1. **`Z-Loss`-Regularized `CE` Exact Gradient & `Muon` LM-Head Logit-Drift Bound (`muon_zloss_ce_grad_and_drift`)**:
   - For ANY rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` (`V ≥ 1`) inside `1 / λ_lm`,
     `α_z > 0`, simplex `p`, and `‖h‖ ≤ R_h`:
     - `|z t j| ≤ R_h / λ_lm` for all `j` and `t` (no `√d` factor!);
     - `|lseVec (z t)| ≤ Real.log V + R_h / λ_lm` and `zLoss α_z (z t) ≤ α_z * (Real.log V + R_h / λ_lm)²`;
     - exact coordinatewise gradient of `ceLoss p + zLoss α_z` equals
       `(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j`;
     - exact vocab-independent `ℓ₁` bound `≤ 2 + 2 * α_z * |lseVec (z t)|`!

2. **Exact `Z-Loss` Shift-Centering Gradient Step (`zloss_shift_centering_gd_step`)**:
   - For shift parameter `c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))` (`c 0 = 0`):
     - `lseVec (z + c (t + 1) 1) = (1 - 2 * η * α_z) * lseVec (z + c t 1)`;
     - `lseVec (z + c t 1) = (1 - 2 * η * α_z)^t * lseVec z`;
     - `zLoss α_z (z + c t 1) = (1 - 2 * η * α_z)^(2 * t) * zLoss α_z z`;
     - exact 1-step centering at `η = 1 / (2 * α_z)` (`zLoss = 0` at `t = 1`)!

3. **`Muon`-Trained Rectangular 5-Ball `GQA + SwiGLU` Full Causal Stack (`muon_gqa_concat_swiglu_stack_bound`)**:
   - Shared `W_V` indexed only by `hk : Fin H_kv` (true `H_kv / H` parameter saving!), rectangular
     `W_O_cat`, `W_gate`, `W_up`, `W_down` all inside their `Muon` absorbing balls:
     proves exact KV parameter ratio `H_kv / H`, uniform depth bound
     **`‖h_L(t, i)‖ ≤ ‖h₀ i‖ + √H / (λ_o * λ_v) + 1 / (λ_d * λ_g * λ_u)`** for ALL `t : ℕ`,
     and exact future-token zero isolation across all `H` query heads, `H_kv` KV heads, and `L` layers!

4. **Concrete Quantitative Witnesses (`muon_zloss_gqa_o30_witness`)**:
   - `V = 4, d = 2, α_z = 1/4, λ_lm = 1/2, R_h = 1/2`: `|lseVec (z t)| ≤ log 4 + 1` and
     `‖∇ (CE + zLoss)‖₁ ≤ 2 + (log 4 + 1) / 2` for ALL `t : ℕ`;
   - 1-step centering `η = 2, α_z = 1/4, z = ![2, 2, 2, 2] → zLoss (1/4) (z + c 1) = 0`;
   - `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4, λ_o = λ_v = λ_g = λ_u = 1, λ_d = 1/2`:
     KV ratio `= 1/2`, **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`** for ALL `t : ℕ` + token `0` isolated!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Z-Loss`-Regularized `CE` Gradient & `Muon` LM-Head Drift Bound (`A29 × O29`) -/

section MuonZLossCE

/-- **O30 Theorem 1 (`Muon` `Z-Loss`-Regularized `CE` Exact Gradient & Logit-Drift Bound)**:
Combines `O25.muon_multistep_spectral_envelope` and `O29.specLe_norm_rectMatToEuclLin` with
`A29.palm_olmo_zloss_geometry` and `A29.ce_softmax_grad_and_bounds`. -/
theorem muon_zloss_ce_grad_and_drift {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin V, p i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, SpecLe (W_lm t) (1 / lam)) ∧
    (∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h / lam) ∧
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h / lam) ^ 2) ∧
    (∀ t : ℕ, ∀ j : Fin V,
      HasDerivAt (fun s : ℝ =>
        ceLoss p (Function.update (z t) j (z t j + s)) +
          zLoss α_z (Function.update (z t) j (z t j + s)))
        ((smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j) 0) ∧
    (∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * |lseVec (z t)|) := by
  intro z
  have hspec : ∀ t : ℕ, SpecLe (W_lm t) (1 / lam) :=
    (muon_multistep_spectral_envelope W_lm U_lm hη hlam hηlam hW0 hU hstep).2 hR₀
  have hcoord : ∀ t : ℕ, ∀ j : Fin V, |z t j| ≤ R_h / lam := fun t j => by
    have hnorm := PiLp.norm_apply_le (rectMatToEuclLin (W_lm t) h) j
    have hle : |z t j| ≤ ‖rectMatToEuclLin (W_lm t) h‖ := by
      simpa [z, rectMatToEuclLin, Real.norm_eq_abs] using hnorm
    calc |z t j| ≤ ‖rectMatToEuclLin (W_lm t) h‖ := hle
      _ ≤ (1 / lam) * ‖h‖ := specLe_norm_rectMatToEuclLin (hspec t) h
      _ ≤ (1 / lam) * R_h := mul_le_mul_of_nonneg_left hRh (by positivity)
      _ = R_h / lam := by ring
  have hVpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogV_nn : 0 ≤ Real.log (V : ℝ) := Real.log_nonneg (by exact_mod_cast hV)
  have hlse : ∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam := fun t => by
    have hsum_pos : 0 < ∑ j : Fin V, Real.exp (z t j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hup : lseVec (z t) ≤ Real.log (V : ℝ) + R_h / lam := by
      have hle_sum : ∑ j : Fin V, Real.exp (z t j) ≤ (V : ℝ) * Real.exp (R_h / lam) := by
        calc ∑ j : Fin V, Real.exp (z t j)
            ≤ ∑ _j : Fin V, Real.exp (R_h / lam) :=
              Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ((abs_le.mp (hcoord t j)).2)
          _ = (V : ℝ) * Real.exp (R_h / lam) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc lseVec (z t) = Real.log (∑ j : Fin V, Real.exp (z t j)) := rfl
        _ ≤ Real.log ((V : ℝ) * Real.exp (R_h / lam)) := Real.log_le_log hsum_pos hle_sum
        _ = Real.log (V : ℝ) + R_h / lam := by
            rw [Real.log_mul hVpos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlo : -(Real.log (V : ℝ) + R_h / lam) ≤ lseVec (z t) := by
      let j0 : Fin V := ⟨0, by omega⟩
      have hle_sum : Real.exp (-(R_h / lam)) ≤ ∑ j : Fin V, Real.exp (z t j) := by
        calc Real.exp (-(R_h / lam))
            ≤ Real.exp (z t j0) := Real.exp_le_exp.mpr ((abs_le.mp (hcoord t j0)).1)
          _ ≤ ∑ j : Fin V, Real.exp (z t j) :=
              Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
      have hlb : -(R_h / lam) ≤ lseVec (z t) := by
        calc -(R_h / lam) = Real.log (Real.exp (-(R_h / lam))) := (Real.log_exp _).symm
          _ ≤ Real.log (∑ j : Fin V, Real.exp (z t j)) :=
              Real.log_le_log (Real.exp_pos _) hle_sum
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hzl : ∀ t : ℕ, zLoss α_z (z t) ≤ α_z * (Real.log (V : ℝ) + R_h / lam) ^ 2 := fun t => by
    unfold zLoss
    have hsq : (lseVec (z t)) ^ 2 ≤ (Real.log (V : ℝ) + R_h / lam) ^ 2 := by
      rw [← sq_abs (lseVec (z t))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlse t) 2
    exact mul_le_mul_of_nonneg_left hsq hα.le
  have hgrad : ∀ t : ℕ, ∀ j : Fin V,
      HasDerivAt (fun s : ℝ =>
        ceLoss p (Function.update (z t) j (z t j + s)) +
          zLoss α_z (Function.update (z t) j (z t j + s)))
        ((smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j) 0 := fun t j =>
    ((ce_softmax_grad_and_bounds hV p (z t) hp_nn hp_sum).1 j).add
      ((palm_olmo_zloss_geometry hV hα (z t)).2.2.2.2.1 j)
  have hl1 : ∀ t : ℕ,
      ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j| ≤
        2 + 2 * α_z * |lseVec (z t)| := fun t => by
    have hce := ce_softmax_grad_and_bounds hV p (z t) hp_nn hp_sum
    have hzg := palm_olmo_zloss_geometry hV hα (z t)
    calc ∑ j : Fin V, |(smaxVec (z t) j - p j) + 2 * α_z * lseVec (z t) * smaxVec (z t) j|
        ≤ ∑ j : Fin V, (|smaxVec (z t) j - p j| + |2 * α_z * lseVec (z t) * smaxVec (z t) j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = (∑ j : Fin V, |smaxVec (z t) j - p j|) +
            ∑ j : Fin V, |2 * α_z * lseVec (z t) * smaxVec (z t) j| := Finset.sum_add_distrib
      _ = 2 * tvDist (smaxVec (z t)) p + 2 * α_z * |lseVec (z t)| := by rw [hce.2.2.1, hzg.2.2.2.2.2]
      _ ≤ 2 + 2 * α_z * |lseVec (z t)| := by linarith [hce.2.2.2.1]
  exact ⟨hspec, hcoord, hlse, hzl, hgrad, hl1⟩

end MuonZLossCE

/-! ### 2. Exact `Z-Loss` Shift-Centering Gradient Step (`A29`) -/

section ZLossShiftGD

/-- **O30 Theorem 2 (Exact `Z-Loss` Shift-Centering Gradient-Descent Contraction)**:
Gradient descent on the global logit-mean shift `c` shrinks `lseVec (z + c_t 1)` geometrically
by `(1 - 2 η α_z)^t` and hits `zLoss = 0` in exactly 1 step at `η = 1 / (2 α_z)`. -/
theorem zloss_shift_centering_gd_step {V : ℕ} (hV : 1 ≤ V) {α_z η : ℝ} (hα : 0 < α_z)
    (z : Fin V → ℝ) (c : ℕ → ℝ) (hc0 : c 0 = 0)
    (hstep : ∀ t : ℕ, c (t + 1) = c t - η * (2 * α_z * (lseVec z + c t))) :
    (∀ t : ℕ, lseVec (fun j => z j + c (t + 1)) = (1 - 2 * η * α_z) * lseVec (fun j => z j + c t)) ∧
    (∀ t : ℕ, lseVec (fun j => z j + c t) = (1 - 2 * η * α_z) ^ t * lseVec z) ∧
    (∀ t : ℕ, zLoss α_z (fun j => z j + c t) = (1 - 2 * η * α_z) ^ (2 * t) * zLoss α_z z) ∧
    (η = 1 / (2 * α_z) → zLoss α_z (fun j => z j + c 1) = 0) := by
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ j : Fin V, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hlse_shift : ∀ s : ℝ, lseVec (fun j => z j + s) = lseVec z + s := fun s => by
    unfold lseVec
    have hsum : ∑ j : Fin V, Real.exp (z j + s) = (∑ j : Fin V, Real.exp (z j)) * Real.exp s := by
      simp_rw [Real.exp_add]; rw [← Finset.sum_mul]
    rw [hsum, Real.log_mul hZpos.ne' (Real.exp_pos s).ne', Real.log_exp]
  have hrec : ∀ t : ℕ,
      lseVec (fun j => z j + c (t + 1)) = (1 - 2 * η * α_z) * lseVec (fun j => z j + c t) := by
    intro t; rw [hlse_shift, hlse_shift, hstep t]; ring
  have hpow : ∀ t : ℕ, lseVec (fun j => z j + c t) = (1 - 2 * η * α_z) ^ t * lseVec z := by
    intro t
    induction t with
    | zero => simp [hc0]
    | succ k ih => rw [hrec k, ih, pow_succ']; ring
  have hzl : ∀ t : ℕ, zLoss α_z (fun j => z j + c t) =
      (1 - 2 * η * α_z) ^ (2 * t) * zLoss α_z z := fun t => by
    unfold zLoss
    rw [hpow t, mul_pow, ← pow_mul, mul_comm t 2]
    ring
  refine ⟨hrec, hpow, hzl, fun hη => ?_⟩
  rw [hzl 1, hη]
  have hzero : 1 - 2 * (1 / (2 * α_z)) * α_z = 0 := by field_simp [hα.ne']; ring
  rw [hzero]; norm_num

end ZLossShiftGD

/-! ### 3. `Muon`-Trained Rectangular 5-Ball `GQA + SwiGLU` Full Causal Stack (`A29 × O29 × E08`) -/

section MuonGQAConcatSwiGLU

/-- **O30 Theorem 3 (`Muon`-Trained Rectangular 5-Ball `GQA + SwiGLU` Full Causal Stack)**:
Shared KV value matrices `W_V` are indexed ONLY by `hk : Fin H_kv`, cutting KV weight memory
by exact factor `H_kv / H` while keeping the full depth- and step-independent bound and causality. -/
theorem muon_gqa_concat_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ}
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
    (hWO0 : ∀ ℓ, SpecLe (W_O_cat ℓ 0) R_o) (hRo : R_o ≤ 1 / lam_o)
    (hUO : ∀ ℓ t, SpecLe (U_O_cat ℓ t) 1)
    (hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - η_o * lam_o) • W_O_cat ℓ t + η_o • U_O_cat ℓ t)
    (W_V_kv U_V_kv : ℕ → Fin H_kv → ℕ → Matrix (Fin d_v) (Fin d) ℝ)
    (hWV0 : ∀ ℓ hk, SpecLe (W_V_kv ℓ hk 0) R_v) (hRv : R_v ≤ 1 / lam_v)
    (hUV : ∀ ℓ hk t, SpecLe (U_V_kv ℓ hk t) 1)
    (hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - η_v * lam_v) • W_V_kv ℓ hk t + η_v • U_V_kv ℓ hk t)
    (W_gate U_gate W_up U_up : ℕ → ℕ → Matrix (Fin d_ff) (Fin d) ℝ)
    (W_down U_down : ℕ → ℕ → Matrix (Fin d) (Fin d_ff) ℝ)
    (hWg0 : ∀ ℓ, SpecLe (W_gate ℓ 0) R_g) (hRg : R_g ≤ 1 / lam_g)
    (hUg : ∀ ℓ t, SpecLe (U_gate ℓ t) 1)
    (hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - η_g * lam_g) • W_gate ℓ t + η_g • U_gate ℓ t)
    (hWu0 : ∀ ℓ, SpecLe (W_up ℓ 0) R_u) (hRu : R_u ≤ 1 / lam_u)
    (hUu : ∀ ℓ t, SpecLe (U_up ℓ t) 1)
    (hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - η_u * lam_u) • W_up ℓ t + η_u • U_up ℓ t)
    (hWd0 : ∀ ℓ, SpecLe (W_down ℓ 0) R_d) (hRd : R_d ≤ 1 / lam_d)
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
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t L j = h t L j) := by
  intro α V_kv_step WO_step mlp_step h h'
  have hparam_ratio : ((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ) := by
    push_cast
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hH_ne, hdv_ne, hd_ne]
  have hm := muon_concat_mha_swiglu_stack_bound (H := H) (T := T) (d := d) (d_v := d_v)
    (d_ff := d_ff) (L := L) (ε := ε)
    hε hL hη_o hlam_o hηlam_o hη_v hlam_v hηlam_v hη_g hlam_g hηlam_g hη_u hlam_u hηlam_u hη_d hlam_d hηlam_d
    W_O_cat U_O_cat hWO0 hRo hUO hstepO
    (fun ℓ hd t => W_V_kv ℓ (grp hd) t) (fun ℓ hd t => U_V_kv ℓ (grp hd) t)
    (fun ℓ hd => hWV0 ℓ (grp hd)) hRv (fun ℓ hd t => hUV ℓ (grp hd) t) (fun ℓ hd t => hstepV ℓ (grp hd) t)
    W_gate U_gate W_up U_up W_down U_down
    hWg0 hRg hUg hstepG hWu0 hRu hUu hstepU hWd0 hRd hUd hstepD
    z hz_causal h₀ h₀'
  have hsg_v : ∀ t ℓ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v) := fun t ℓ hk =>
    (muon_multistep_spectral_envelope (W_V_kv ℓ hk) (U_V_kv ℓ hk) hη_v hlam_v hηlam_v
      (hWV0 ℓ hk) (hUV ℓ hk) (hstepV ℓ hk)).2 hRv t
  refine ⟨hparam_ratio, fun t ℓ => ⟨(hm.1 t ℓ).1, hsg_v t ℓ, (hm.1 t ℓ).2.2.1,
    (hm.1 t ℓ).2.2.2.1, (hm.1 t ℓ).2.2.2.2⟩, hm.2.1, hm.2.2⟩

end MuonGQAConcatSwiGLU

/-! ### 4. Concrete Quantitative Witnesses (`muon_zloss_gqa_o30_witness`) -/

section Witnesses

/-- **O30 Theorem 4 (Concrete Quantitative Witnesses — 30th `O` milestone, 149th Lean file!)**:
1. `V = 4, d = 2, α_z = 1/4, λ_lm = 1/2, R_h = 1/2`: `|lseVec (z t)| ≤ log 4 + 1` and
   `‖∇ (CE + zLoss)‖₁ ≤ 2 + (log 4 + 1) / 2` for ALL `t : ℕ`;
2. Exact 1-step `Z-loss` centering `η = 2, α_z = 1/4, z = ![2, 2, 2, 2] → zLoss = 0` at `t = 1`;
3. `H = 4, H_kv = 2, T = 3, d = 2, d_v = 2, d_ff = 3, L = 4, λ_o = λ_v = λ_g = λ_u = 1, λ_d = 1/2`:
   KV param ratio `= 1/2`, **`‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`** for ALL `t : ℕ` + token `0` isolated! -/
theorem muon_zloss_gqa_o30_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let p : Fin 4 → ℝ := ![0, 0, 0, 1]
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     (∀ t : ℕ, |lseVec (z t)| ≤ Real.log 4 + 1) ∧
     (∀ t : ℕ,
       ∑ j : Fin 4, |(smaxVec (z t) j - p j) + 2 * (1 / 4 : ℝ) * lseVec (z t) * smaxVec (z t) j| ≤
         2 + (Real.log 4 + 1) / 2)) ∧
    (let z : Fin 4 → ℝ := ![2, 2, 2, 2]
     let c : ℕ → ℝ := Nat.rec 0 (fun _ ct => ct - 2 * (2 * (1 / 4 : ℝ) * (lseVec z + ct)))
     zLoss (1 / 4) (fun j => z j + c 1) = 0) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let grp : Fin 4 → Fin 2 := fun hd => ⟨hd.val / 2, by omega⟩
     let W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ :=
       fun i p => if p.1.val = 0 ∧ i.val = p.2.val then 1 else 0
     let W_gu0 : Matrix (Fin 3) (Fin 2) ℝ := fun i j => if i.val = j.val then 1 else 0
     let W_d0 : Matrix (Fin 2) (Fin 3) ℝ := fun i j => if i.val = j.val then 2 else 0
     let W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ := fun _ _ => W_O0
     let W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let W_gate : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ := fun _ _ => W_gu0
     let W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ := fun _ _ => W_d0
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
     (((2 * 2 * 2 : ℕ) : ℝ) / ((4 * 2 * 2 : ℕ) : ℝ) = 1 / 2) ∧
     (∀ t : ℕ, ∀ i : Fin 3,
       ‖fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' 4 0 =
         fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e W₀ W_lm p h z
    have hSpecW0 : SpecLe W₀ 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two, W₀]
      norm_num; nlinarith
    have hSpecU : SpecLe ((1 / 2 : ℝ) • W₀) 1 := by
      have hs := specLe_smul (1 / 2 : ℝ) hSpecW0; norm_num at hs; exact hs
    have hstep : ∀ t, W_lm (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_lm t +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • W₀) := by
      intro _; dsimp only [W_lm]; rw [smul_smul, ← add_smul]; norm_num
    have hRh : ‖h‖ ≤ 1 / 2 := by
      have hsq : ‖h‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [h, e]
      nlinarith [norm_nonneg h]
    have hm := muon_zloss_ce_grad_and_drift (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => (1 / 2 : ℝ) • W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (R_h := 1 / 2) (α_z := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hSpecW0 (by norm_num) (fun _ => hSpecU) hstep
      (by norm_num) p (fun i => by fin_cases i <;> norm_num [p])
      (by rw [Fin.sum_univ_four]; simp [p]) h hRh
    refine ⟨fun t => (hm.2.2.1 t).trans_eq (by norm_num), fun t => ?_⟩
    have hl : |lseVec (z t)| ≤ Real.log 4 + 1 := (hm.2.2.1 t).trans_eq (by norm_num)
    linarith [hm.2.2.2.2.2 t]
  · intro z c
    exact (zloss_shift_centering_gd_step (V := 4) (α_z := 1 / 4) (η := 2)
      (by norm_num) (by norm_num) z c rfl (fun _ => rfl)).2.2.2 (by norm_num)
  · intro e grp W_O0 W_gu0 W_d0 W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h₀'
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
    have hSpecWd0 : SpecLe W_d0 2 := by
      refine ⟨by norm_num, fun v => ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, W_d0]
      norm_num; nlinarith [sq_nonneg (v 2)]
    have hSpecUd : SpecLe ((1 / 2 : ℝ) • W_d0) 1 := by
      have hs := specLe_smul (1 / 2 : ℝ) hSpecWd0; norm_num at hs; exact hs
    have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 := by
      intro _ _; dsimp only [W_O_cat]; rw [← add_smul]; norm_num
    have hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_V_kv ℓ hk t +
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro _ _ _; dsimp only [W_V_kv]; rw [← add_smul]; norm_num
    have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ _; dsimp only [W_gate]; rw [← add_smul]; norm_num
    have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 := by
      intro _ _; dsimp only [W_up]; rw [← add_smul]; norm_num
    have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t +
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • W_d0) := by
      intro _ _; dsimp only [W_down]; rw [smul_smul, ← add_smul]; norm_num
    have hm := muon_gqa_concat_swiglu_stack_bound (H := 4) (H_kv := 2) (T := 3) (d := 2) (d_v := 2)
      (d_ff := 3) (L := 4) (by norm_num) (by norm_num) (by norm_num) grp
      (ε := 1 / 4)
      (η_o := 1 / 2) (lam_o := 1) (R_o := 1)
      (η_v := 1 / 2) (lam_v := 1) (R_v := 1)
      (η_g := 1 / 2) (lam_g := 1) (R_g := 1)
      (η_u := 1 / 2) (lam_u := 1) (R_u := 1)
      (η_d := 1 / 2) (lam_d := 1 / 2) (R_d := 2)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      W_O_cat (fun _ _ => W_O0) (fun _ => hSpecWO0) (by norm_num) (fun _ _ => hSpecWO0) hstepO
      W_V_kv (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ => hSpecI) (by norm_num)
      (fun _ _ _ => hSpecI) hstepV
      W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => (1 / 2 : ℝ) • W_d0)
      (fun _ => hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepG
      (fun _ => hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepU
      (fun _ => hSpecWd0) (by norm_num) (fun _ _ => hSpecUd) hstepD
      z (fun _ _ u u' i hu _ j hj => by dsimp only [z]; rw [hu i le_rfl, hu j hj])
      h₀ h₀'
    have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
    have hst : ∀ t (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
        fullMHACatBlockStack (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) x 4 =
        fullMHACatBlockStack (1 / 4) (1 / ((4 : ℕ) : ℝ)) (1 / ((4 : ℕ) : ℝ)) (z t) (gqaLift grp (V_kv_step t))
          (WO_step t) (mlp_step t) x 4 :=
      fun t x => congrArg (fun α => fullMHACatBlockStack (1 / 4) α α (z t) (gqaLift grp (V_kv_step t))
        (WO_step t) (mlp_step t) x 4) h14.symm
    refine ⟨by norm_num, fun t i => ?_, fun t => ?_⟩
    · rw [hst t h₀]
      have hcalc : Real.sqrt ((4 : ℕ) : ℝ) / (1 * 1) + 1 / (1 / 2 * 1 * 1) = 4 := by
        norm_num
      exact le_of_eq_of_le (by congr 1) ((hm.2.2.1 t i).trans_eq (by rw [add_assoc, hcalc]))
    · rw [hst t h₀', hst t h₀]
      exact hm.2.2.2 t 0 (fun k hk => by fin_cases k <;> simp_all [h₀, h₀']) 0 le_rfl

end Witnesses

end TheoryLab.NNSubRiemannian
