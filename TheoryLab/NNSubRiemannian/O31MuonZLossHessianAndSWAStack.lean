import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A29ZLossCEGradAndGQAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O25AttnKLProxMuonEnvAndRMSLeak
import TheoryLab.NNSubRiemannian.O29MuonLabelSmoothSwiGLUAndConcat
import TheoryLab.NNSubRiemannian.O30MuonZLossShiftAndGQAStack

/-!
# O31 (`O30 × A30 × E08` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5` — **153rd Lean file!**):
# `Muon`-Trained `CE + Z-Loss` Full Directional Hessian (Non-Convexity vs. Global PSD Threshold) & Rectangular 5-Ball `SWA + GQA + SwiGLU` Causal Stack

Advances Round 22 (`A30 → O31 → D30 → M31`) by coupling `A30` (`ceFisherQuad`,
`ce_fisher_hessian_and_zloss_shift_curvature`, `swa_gqa_swiglu_stack_bound`) with `O30`
(`muon_zloss_ce_grad_and_drift`), `O25.muon_multistep_spectral_envelope`, and
`O29.rectMatToEuclLin`:

1. **Exact `Z-Loss` Full Directional Hessian & `CE + Z-Loss` PSD/Non-Convexity Dichotomy
   (`zloss_full_hessian_and_ce_psd_dichotomy`)**:
   - Defines `zLossHessQuad α_z z v = 2 * α_z * ((∑ i, p i * v i)^2 + lseVec z * ceFisherQuad z v)`.
   - Proves literal 1st & 2nd directional derivatives of `zLoss α_z (z + s • v)` (and of
     `ceLoss p_tgt + zLoss α_z` along `s ↦ z + s • v`), identifying `zLossHessQuad` as the exact
     Hessian quadratic form of `Z-Loss`.
   - Proves standalone `Z-Loss` PSD whenever `0 ≤ lseVec z`, exact combined PSD whenever
     `0 ≤ 1 + 2 * α_z * lseVec z`, AND combined upper curvature ceiling
     `|ceFisherQuad z v + zLossHessQuad α_z z v| ≤ ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i, (v i) ^ 2`!

2. **`Muon` LM-Head Uniform Curvature Ceiling & Guaranteed Global PSD Threshold
   (`muon_ce_zloss_hessian_psd_and_ceiling`)**:
   - Under rectangular `W_lm : ℕ → Matrix (Fin V) (Fin d) ℝ` inside `1 / lam`, `‖h‖ ≤ R_h`,
     for ALL `t : ℕ` and ALL `v : Fin V → ℝ`:
     - Uniform curvature ceiling
       `|ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤ ((1 / 2) + 2 * α_z * (1 + Real.log V + R_h / lam)) * ∑ i, (v i) ^ 2`;
     - Guaranteed global PSD `0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v`
       whenever `2 * α_z * (Real.log V + R_h / lam) ≤ 1`!

3. **`Muon`-Trained Rectangular 5-Ball `SWA + GQA + SwiGLU` Full Causal Stack
   (`muon_swa_gqa_swiglu_stack_bound`)**:
   - Shared `W_V_kv` indexed ONLY by `hk : Fin H_kv` (true `H_kv / H` weight ratio and
     `(min T (W + 1) / T) * (H_kv / H) ≤ ((W + 1) / T) * (H_kv / H)` KV-cache cap ratio),
     all 5 rectangular weight families inside their `Muon` absorbing balls:
     proves uniform depth- and step-independent bound
     `‖h t L i‖ ≤ ‖h₀ i‖ + √H / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)` for ALL `t : ℕ`,
     multi-layer future-token zero isolation, AND multi-layer `K * W` receptive-field
     stale-history isolation for ALL `t : ℕ`!

4. **Concrete Quantitative Witnesses (`muon_zloss_hess_swa_o31_witness`)**:
   - Standalone `Z-Loss` negative curvature vs. combined PSD:
     `V = 2, z = ![-2, -2], v = ![1, -1], α_z = 1/4 → zLossHessQuad < 0` while
     `ceFisherQuad + zLossHessQuad = (log 2) / 2 > 0`;
   - `Muon` LM-head global PSD:
     `V = 4, d = 2, α_z = 1/8, lam = 1/2, R_h = 1/2 → 2 * α_z * (log 4 + 1) ≤ 1`,
     globally PSD for ALL `t : ℕ` and ALL `v : Fin 4 → ℝ`;
   - `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4, λ_o = λ_v = λ_g = λ_u = 1, λ_d = 1/2`:
     KV cache `8 / 40 = 1 / 5`, `‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`, stale token `0` isolation
     (`K = 1`, token `2`), and future token `4` isolation (`K = 4`, tokens `0..3`) for ALL `t : ℕ`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `Z-Loss` Full Directional Hessian & `CE + Z-Loss` PSD Dichotomy (`A30 × O30`) -/

section ZLossFullHessian

/-- Exact Hessian quadratic form of `zLoss α_z` at logits `z` along direction `v`. -/
noncomputable def zLossHessQuad {V : ℕ} (α_z : ℝ) (z v : Fin V → ℝ) : ℝ :=
  2 * α_z * ((∑ i : Fin V, smaxVec z i * v i) ^ 2 + lseVec z * ceFisherQuad z v)

/-- **O31 Theorem 1 (Exact `Z-Loss` Full Directional Hessian & `CE + Z-Loss` PSD/Non-Convexity Dichotomy)**:
1. Exact 1st directional derivative of `zLoss α_z (z + s • v)` for all `t : ℝ`;
2. Exact 2nd directional derivative at `t = 0`, identifying `zLossHessQuad α_z z v` as the literal
   Hessian quadratic form (and similarly `ceFisherQuad z v + zLossHessQuad α_z z v` for `CE + Z-Loss`);
3. Exact combined factorization
   `ceFisherQuad z v + zLossHessQuad α_z z v = 2 α_z μ² + (1 + 2 α_z lseVec z) ceFisherQuad z v`;
4. Standalone `Z-Loss` PSD whenever `0 ≤ lseVec z`;
5. Combined `CE + Z-Loss` PSD whenever `0 ≤ 1 + 2 α_z lseVec z`;
6. Combined curvature ceiling
   `|ceFisherQuad z v + zLossHessQuad α_z z v| ≤ ((1 / 2) + 2 α_z (1 + |lseVec z|)) * ∑ i, (v i)²`. -/
theorem zloss_full_hessian_and_ce_psd_dichotomy {V : ℕ} (hV : 1 ≤ V)
    {α_z : ℝ} (hα : 0 < α_z) (p_tgt z v : Fin V → ℝ) (hp_sum : ∑ i : Fin V, p_tgt i = 1) :
    let p := smaxVec z
    let μ : ℝ := ∑ i : Fin V, p i * v i
    let μt : ℝ → ℝ := fun t => ∑ i : Fin V, smaxVec (fun k => z k + t * v k) i * v i
    (∀ t : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun k => z k + s * v k))
        (2 * α_z * lseVec (fun k => z k + t * v k) * μt t) t) ∧
    HasDerivAt
      (fun t : ℝ => 2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (zLossHessQuad α_z z v) 0 ∧
    HasDerivAt
      (fun t : ℝ =>
        (∑ i : Fin V, (smaxVec (fun k => z k + t * v k) i - p_tgt i) * v i) +
          2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (ceFisherQuad z v + zLossHessQuad α_z z v) 0 ∧
    (ceFisherQuad z v + zLossHessQuad α_z z v =
      2 * α_z * μ ^ 2 + (1 + 2 * α_z * lseVec z) * ceFisherQuad z v) ∧
    (0 ≤ lseVec z → 0 ≤ zLossHessQuad α_z z v) ∧
    (0 ≤ 1 + 2 * α_z * lseVec z → 0 ≤ ceFisherQuad z v + zLossHessQuad α_z z v) ∧
    (|ceFisherQuad z v + zLossHessQuad α_z z v| ≤
      ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i : Fin V, (v i) ^ 2) := by
  intro p μ μt
  have hne : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ i : Fin V, Real.exp (z i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hp_nn : ∀ i : Fin V, 0 ≤ p i := fun i => div_nonneg (Real.exp_pos _).le hZpos.le
  have hps : ∑ i : Fin V, p i = 1 := by
    change ∑ i : Fin V, Real.exp (z i) / ∑ k : Fin V, Real.exp (z k) = 1
    rw [← Finset.sum_div, div_self hZpos.ne']
  have hce := ce_fisher_hessian_and_zloss_shift_curvature hV hα p_tgt z v hp_sum
  have hfish_nn : 0 ≤ ceFisherQuad z v := hce.2.2.2.2.1
  have hfish_le : ceFisherQuad z v ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2 := hce.2.2.2.2.2.1
  have hd1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => zLoss α_z (fun k => z k + s * v k))
        (2 * α_z * lseVec (fun k => z k + t * v k) * μt t) t := by
    intro t
    have hlse := hasDerivAt_lseVec_dir hV z v t
    have hpow := (hlse.pow 2).const_mul α_z
    exact hpow.congr_deriv (by ring)
  have hdμ : HasDerivAt μt (ceFisherQuad z v) 0 := by
    have hterm : ∀ i : Fin V,
        HasDerivAt (fun t : ℝ => smaxVec (fun k => z k + t * v k) i * v i)
          (p i * (v i - μ) * v i) 0 := by
      intro i
      have hm := (hasDerivAt_smaxVec_dir hV z v i 0).mul_const (v i)
      have hz0 : (fun k : Fin V => z k + (0 : ℝ) * v k) = z := by funext k; ring
      simpa only [hz0] using hm
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    have hval : ∑ i : Fin V, p i * (v i - μ) * v i = ceFisherQuad z v := by
      unfold ceFisherQuad
      have hexp : ∀ i : Fin V, p i * (v i - μ) * v i = p i * (v i) ^ 2 - μ * (p i * v i) :=
        fun i => by ring
      simp_rw [hexp]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      change ∑ i : Fin V, p i * (v i) ^ 2 - μ * μ = ∑ i : Fin V, p i * (v i) ^ 2 - μ ^ 2
      ring
    simpa only [hval] using hsum
  have hd2 : HasDerivAt
      (fun t : ℝ => 2 * α_z * lseVec (fun k => z k + t * v k) * μt t)
      (zLossHessQuad α_z z v) 0 := by
    have hz0 : (fun k : Fin V => z k + (0 : ℝ) * v k) = z := by funext k; ring
    have hlse0 := (hasDerivAt_lseVec_dir hV z v 0).const_mul (2 * α_z)
    have hprod := hlse0.mul hdμ
    have hval : (2 * α_z * ∑ k : Fin V, smaxVec (fun j => z j + (0 : ℝ) * v j) k * v k) * μt 0 +
        (2 * α_z * lseVec (fun k => z k + (0 : ℝ) * v k)) * ceFisherQuad z v =
        zLossHessQuad α_z z v := by
      simp only [μt, hz0, zLossHessQuad]; ring
    exact hprod.congr_deriv hval
  have hd2_comb := hce.2.1.add hd2
  have hfact : ceFisherQuad z v + zLossHessQuad α_z z v =
      2 * α_z * μ ^ 2 + (1 + 2 * α_z * lseVec z) * ceFisherQuad z v := by
    unfold zLossHessQuad; ring
  have hzl_psd : 0 ≤ lseVec z → 0 ≤ zLossHessQuad α_z z v := fun hlse => by
    unfold zLossHessQuad
    have h1 : 0 ≤ (∑ i : Fin V, smaxVec z i * v i) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ lseVec z * ceFisherQuad z v := mul_nonneg hlse hfish_nn
    nlinarith
  have hcomb_psd : 0 ≤ 1 + 2 * α_z * lseVec z → 0 ≤ ceFisherQuad z v + zLossHessQuad α_z z v :=
    fun hcond => by
      rw [hfact]
      exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (mul_nonneg hcond hfish_nn)
  have hceil : |ceFisherQuad z v + zLossHessQuad α_z z v| ≤
      ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i : Fin V, (v i) ^ 2 := by
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hμ_sq_le : μ ^ 2 ≤ ∑ i : Fin V, (v i) ^ 2 := by
      have h1 : μ ^ 2 ≤ ∑ i : Fin V, p i * (v i) ^ 2 := by
        have hdef : ceFisherQuad z v = ∑ i : Fin V, p i * (v i) ^ 2 - μ ^ 2 := rfl
        linarith
      have h2 : ∑ i : Fin V, p i * (v i) ^ 2 ≤ ∑ i : Fin V, (v i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          have hpi_le : p i ≤ 1 := by
            have := Finset.single_le_sum (fun k _ => hp_nn k) (Finset.mem_univ i)
            linarith
          nlinarith [sq_nonneg (v i)]
      exact le_trans h1 h2
    have habs_fish : |ceFisherQuad z v| = ceFisherQuad z v := abs_of_nonneg hfish_nn
    have hfish_le1 : ceFisherQuad z v ≤ ∑ i : Fin V, (v i) ^ 2 := by linarith
    have habs_z : |zLossHessQuad α_z z v| ≤
        2 * α_z * (1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2 := by
      unfold zLossHessQuad
      rw [abs_mul, abs_of_pos (show 0 < 2 * α_z by linarith)]
      have hinner : |μ ^ 2 + lseVec z * ceFisherQuad z v| ≤
          (1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2 := by
        calc |μ ^ 2 + lseVec z * ceFisherQuad z v|
            ≤ |μ ^ 2| + |lseVec z * ceFisherQuad z v| := abs_add_le _ _
          _ = μ ^ 2 + |lseVec z| * ceFisherQuad z v := by
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, habs_fish]
          _ ≤ ∑ i : Fin V, (v i) ^ 2 + |lseVec z| * ∑ i : Fin V, (v i) ^ 2 := by
              gcongr
          _ = (1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2 := by ring
      calc 2 * α_z * |μ ^ 2 + lseVec z * ceFisherQuad z v|
          ≤ 2 * α_z * ((1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (by linarith)
        _ = 2 * α_z * (1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2 := by ring
    calc |ceFisherQuad z v + zLossHessQuad α_z z v|
        ≤ |ceFisherQuad z v| + |zLossHessQuad α_z z v| := abs_add_le _ _
      _ = ceFisherQuad z v + |zLossHessQuad α_z z v| := by rw [habs_fish]
      _ ≤ (1 / 2) * ∑ i : Fin V, (v i) ^ 2 +
            2 * α_z * (1 + |lseVec z|) * ∑ i : Fin V, (v i) ^ 2 := add_le_add hfish_le habs_z
      _ = ((1 / 2) + 2 * α_z * (1 + |lseVec z|)) * ∑ i : Fin V, (v i) ^ 2 := by ring
  exact ⟨hd1, hd2, hd2_comb, hfact, hzl_psd, hcomb_psd, hceil⟩

end ZLossFullHessian

/-! ### 2. `Muon` LM-Head Uniform Curvature Ceiling & Global PSD Threshold (`O30 × A30`) -/

section MuonCEZLossHessian

/-- **O31 Theorem 2 (`Muon` LM-Head Uniform Curvature Ceiling & Guaranteed Global PSD Threshold)**:
Combines `O30.muon_zloss_ce_grad_and_drift` with `zloss_full_hessian_and_ce_psd_dichotomy`. -/
theorem muon_ce_zloss_hessian_psd_and_ceiling {V d : ℕ} (hV : 1 ≤ V)
    (W_lm U_lm : ℕ → Matrix (Fin V) (Fin d) ℝ)
    {η lam R₀ R_h α_z : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW0 : SpecLe (W_lm 0) R₀) (hR₀ : R₀ ≤ 1 / lam) (hU : ∀ t, SpecLe (U_lm t) 1)
    (hstep : ∀ t, W_lm (t + 1) = (1 - η * lam) • W_lm t + η • U_lm t)
    (hα : 0 < α_z)
    (p_tgt : Fin V → ℝ) (hp_nn : ∀ i, 0 ≤ p_tgt i) (hp_sum : ∑ i : Fin V, p_tgt i = 1)
    (h : EuclideanSpace ℝ (Fin d)) (hRh : ‖h‖ ≤ R_h) :
    let z : ℕ → Fin V → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin d → ℝ) h)
    (∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam) ∧
    (∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam)) * ∑ i : Fin V, (v i) ^ 2) ∧
    (2 * α_z * (Real.log (V : ℝ) + R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v) := by
  intro z
  have hlse : ∀ t : ℕ, |lseVec (z t)| ≤ Real.log (V : ℝ) + R_h / lam :=
    (muon_zloss_ce_grad_and_drift hV W_lm U_lm hη hlam hηlam hW0 hR₀ hU hstep hα p_tgt hp_nn hp_sum h hRh).2.2.1
  have hceil : ∀ t : ℕ, ∀ v : Fin V → ℝ,
      |ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v| ≤
        ((1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam)) * ∑ i : Fin V, (v i) ^ 2 := by
    intro t v
    have h1 := (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (z t) v hp_sum).2.2.2.2.2.2
    have hsumv_nn : 0 ≤ ∑ i : Fin V, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcoef : (1 / 2) + 2 * α_z * (1 + |lseVec (z t)|) ≤
        (1 / 2) + 2 * α_z * (1 + Real.log (V : ℝ) + R_h / lam) := by
      linarith [hlse t, mul_le_mul_of_nonneg_left (hlse t) (show 0 ≤ 2 * α_z by linarith)]
    exact le_trans h1 (mul_le_mul_of_nonneg_right hcoef hsumv_nn)
  have hpsd : 2 * α_z * (Real.log (V : ℝ) + R_h / lam) ≤ 1 →
      ∀ t : ℕ, ∀ v : Fin V → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad α_z (z t) v := by
    intro hthresh t v
    have hbound : 2 * α_z * |lseVec (z t)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (hlse t) (by linarith)) hthresh
    have hneg : -|lseVec (z t)| ≤ lseVec (z t) := neg_abs_le _
    have hpos : 0 ≤ 1 + 2 * α_z * lseVec (z t) := by
      nlinarith [mul_le_mul_of_nonneg_left hneg (show 0 ≤ 2 * α_z by linarith)]
    exact (zloss_full_hessian_and_ce_psd_dichotomy hV hα p_tgt (z t) v hp_sum).2.2.2.2.2.1 hpos
  exact ⟨hlse, hceil, hpsd⟩

end MuonCEZLossHessian

/-! ### 3. `Muon`-Trained Rectangular 5-Ball `SWA + GQA + SwiGLU` Full Causal Stack (`A30 × O30 × E08`) -/

section MuonSWAGQASwiGLU

/-- **O31 Theorem 3 (`Muon`-Trained Rectangular 5-Ball `SWA + GQA + SwiGLU` Full Causal Stack)**:
Couples `O25.muon_multistep_spectral_envelope` across all 5 rectangular weight families (with
shared `W_V_kv` indexed ONLY by `Fin H_kv`) with `A30.swa_gqa_swiglu_stack_bound`. -/
theorem muon_swa_gqa_swiglu_stack_bound {H H_kv T d d_v d_ff L : ℕ} (W : ℕ)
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
    (((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ)) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
      ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
      ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
    (∀ t ℓ, SpecLe (W_O_cat ℓ t) (1 / lam_o) ∧
      (∀ hk, SpecLe (W_V_kv ℓ hk t) (1 / lam_v)) ∧
      SpecLe (W_gate ℓ t) (1 / lam_g) ∧ SpecLe (W_up ℓ t) (1 / lam_u) ∧
      SpecLe (W_down ℓ t) (1 / lam_d)) ∧
    (∀ t i, ‖h t L i‖ ≤
      ‖h₀ i‖ + Real.sqrt (H : ℝ) / (lam_o * lam_v) + 1 / (lam_d * lam_g * lam_u)) ∧
    (∀ t K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
    (∀ t K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      h' t K i = h t K i) := by
  intro α V_kv_step WO_step mlp_step h h'
  have hparam_ratio : ((H_kv * d_v * d : ℕ) : ℝ) / ((H * d_v * d : ℕ) : ℝ) = (H_kv : ℝ) / (H : ℝ) := by
    push_cast
    have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdv_ne : (d_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hH_ne, hdv_ne, hd_ne]
  have hO : ∀ ℓ t, SpecLe (W_O_cat ℓ t) (1 / lam_o) := fun ℓ =>
    (muon_multistep_spectral_envelope (W_O_cat ℓ) (U_O_cat ℓ) hη_o hlam_o hηlam_o
      (hWO0 ℓ) (hUO ℓ) (hstepO ℓ)).2 hRo
  have hV : ∀ ℓ hk t, SpecLe (W_V_kv ℓ hk t) (1 / lam_v) := fun ℓ hk =>
    (muon_multistep_spectral_envelope (W_V_kv ℓ hk) (U_V_kv ℓ hk) hη_v hlam_v hηlam_v
      (hWV0 ℓ hk) (hUV ℓ hk) (hstepV ℓ hk)).2 hRv
  have hG : ∀ ℓ t, SpecLe (W_gate ℓ t) (1 / lam_g) := fun ℓ =>
    (muon_multistep_spectral_envelope (W_gate ℓ) (U_gate ℓ) hη_g hlam_g hηlam_g
      (hWg0 ℓ) (hUg ℓ) (hstepG ℓ)).2 hRg
  have hU : ∀ ℓ t, SpecLe (W_up ℓ t) (1 / lam_u) := fun ℓ =>
    (muon_multistep_spectral_envelope (W_up ℓ) (U_up ℓ) hη_u hlam_u hηlam_u
      (hWu0 ℓ) (hUu ℓ) (hstepU ℓ)).2 hRu
  have hD : ∀ ℓ t, SpecLe (W_down ℓ t) (1 / lam_d) := fun ℓ =>
    (muon_multistep_spectral_envelope (W_down ℓ) (U_down ℓ) hη_d hlam_d hηlam_d
      (hWd0 ℓ) (hUd ℓ) (hstepD ℓ)).2 hRd
  have hswa : ∀ t : ℕ,
      (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) =
        ((min T (W + 1) : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
      (((min T (W + 1) * H_kv * d_v : ℕ) : ℝ) / ((T * H * d_v : ℕ) : ℝ) ≤
        ((W + 1 : ℕ) : ℝ) / (T : ℝ) * ((H_kv : ℝ) / (H : ℝ))) ∧
      (∀ i : Fin T, ‖h t L i‖ ≤
        ‖h₀ i‖ + (1 / lam_o) * Real.sqrt (H : ℝ) * (1 / lam_v) +
          (1 / lam_d) * (1 / lam_g) * (1 / lam_u)) ∧
      (∀ K i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' t K j = h t K j) ∧
      (∀ K i, (∀ j : Fin T, (i.val ≤ j.val + K * W ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
        h' t K i = h t K i) := fun t =>
    swa_gqa_swiglu_stack_bound (H := H) (H_kv := H_kv) (T := T) (d := d) (d_v := d_v)
      (d_ff := d_ff) (L := L) W hT hH hdv grp
      (ε := ε) (L_tot_cat := 1 / lam_o) (B_v := 1 / lam_v)
      (G := 1 / lam_g) (U := 1 / lam_u) (D := 1 / lam_d)
      hε hL (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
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
            ≤ (1 / lam_v) * ‖u j‖ := specLe_norm_rectMatToEuclLin (hV ℓ hk t) (u j)
          _ ≤ (1 / lam_v) * 1 := mul_le_mul_of_nonneg_left (hu j).le (by positivity)
          _ = 1 / lam_v := mul_one _)
      (hz_window t)
      (fun ℓ u u' i hu hk j hj => by dsimp only [V_kv_step]; rw [hu j hj])
      h₀ h₀'
  have hswa0 := hswa 0
  refine ⟨hparam_ratio, hswa0.1, hswa0.2.1,
    fun t ℓ => ⟨hO ℓ t, fun hk => hV ℓ hk t, hG ℓ t, hU ℓ t, hD ℓ t⟩,
    fun t i => ((hswa t).2.2.1 i).trans_eq (by ring),
    fun t => (hswa t).2.2.2.1,
    fun t => (hswa t).2.2.2.2⟩

end MuonSWAGQASwiGLU

/-! ### 4. Concrete Quantitative Witnesses (`muon_zloss_hess_swa_o31_witness`) -/

section Witnesses

private lemma o31_swa_pair_aux
    (grp : Fin 4 → Fin 2)
    (W_O0 : Matrix (Fin 2) (Fin 4 × Fin 2) ℝ)
    (W_gu0 : Matrix (Fin 3) (Fin 2) ℝ)
    (W_d0 : Matrix (Fin 2) (Fin 3) ℝ)
    (W_O_cat : ℕ → ℕ → Matrix (Fin 2) (Fin 4 × Fin 2) ℝ)
    (W_V_kv : ℕ → Fin 2 → ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (W_gate W_up : ℕ → ℕ → Matrix (Fin 3) (Fin 2) ℝ)
    (W_down : ℕ → ℕ → Matrix (Fin 2) (Fin 3) ℝ)
    (V_kv_step : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 5 → EuclideanSpace ℝ (Fin 2))
    (WO_step : ℕ → ℕ → (EuclideanSpace ℝ (Fin 4 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (mlp_step : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (z : ℕ → ℕ → (Fin 5 → EuclideanSpace ℝ (Fin 2)) → Fin 5 → Fin 4 → Fin 5 → ℝ)
    (h₀ h₀' : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hSpecWO0 : SpecLe W_O0 1) (hSpecWgu0 : SpecLe W_gu0 1) (hSpecWd0 : SpecLe W_d0 2)
    (hWO_eq : ∀ ℓ t, W_O_cat ℓ t = W_O0)
    (hWV_eq : ∀ ℓ hk t, W_V_kv ℓ hk t = (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hWg_eq : ∀ ℓ t, W_gate ℓ t = W_gu0)
    (hWu_eq : ∀ ℓ t, W_up ℓ t = W_gu0)
    (hWd_eq : ∀ ℓ t, W_down ℓ t = W_d0)
    (hVk_eq : V_kv_step = fun t ℓ u hk j => rectMatToEuclLin (W_V_kv ℓ hk t) (u j))
    (hWOs_eq : WO_step = fun t ℓ => rectMatToEuclLin (W_O_cat ℓ t))
    (hmlp_eq : mlp_step = fun t ℓ u => swigluFFN (rectMatToEuclLin (W_gate ℓ t))
      (rectMatToEuclLin (W_up ℓ t)) (rectMatToEuclLin (W_down ℓ t)) u)
    (hz_eq : ∀ t ℓ u i hd j, z t ℓ u i hd j = inner ℝ (u i) (u j)) :
    (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
    (∀ t : ℕ, ∀ i : Fin 5,
      ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
        ‖h₀ i‖ + 4) ∧
    (∀ t K i, (∀ j : Fin 5, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin 5, j ≤ i →
      swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K j =
        swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K j) ∧
    (∀ t K i, (∀ j : Fin 5, (i.val ≤ j.val + K * 1 ∧ j.val ≤ i.val) → h₀' j = h₀ j) →
      swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀' K i =
        swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ K i) := by
  subst hVk_eq; subst hWOs_eq; subst hmlp_eq
  have hSpecI : SpecLe (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    refine ⟨by norm_num, fun v => ?_⟩; simp [Matrix.one_mulVec]
  have hSpecUd : SpecLe ((1 / 2 : ℝ) • W_d0) 1 := by
    have hs := specLe_smul (1 / 2 : ℝ) hSpecWd0; norm_num at hs; exact hs
  have hstepO : ∀ ℓ t, W_O_cat ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_O_cat ℓ t + (1 / 2 : ℝ) • W_O0 := by
    intro ℓ t; rw [hWO_eq, hWO_eq, ← add_smul]; norm_num
  have hstepV : ∀ ℓ hk t, W_V_kv ℓ hk (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_V_kv ℓ hk t +
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro ℓ hk t; rw [hWV_eq, hWV_eq, ← add_smul]; norm_num
  have hstepG : ∀ ℓ t, W_gate ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_gate ℓ t + (1 / 2 : ℝ) • W_gu0 := by
    intro ℓ t; rw [hWg_eq, hWg_eq, ← add_smul]; norm_num
  have hstepU : ∀ ℓ t, W_up ℓ (t + 1) = (1 - (1 / 2 : ℝ) * 1) • W_up ℓ t + (1 / 2 : ℝ) • W_gu0 := by
    intro ℓ t; rw [hWu_eq, hWu_eq, ← add_smul]; norm_num
  have hstepD : ∀ ℓ t, W_down ℓ (t + 1) = (1 - (1 / 2 : ℝ) * (1 / 2)) • W_down ℓ t +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • W_d0) := by
    intro ℓ t; rw [hWd_eq, hWd_eq, smul_smul, ← add_smul]; norm_num
  have hbase := muon_swa_gqa_swiglu_stack_bound (H := 4) (H_kv := 2) (T := 5) (d := 2)
    (d_v := 2) (d_ff := 3) (L := 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) grp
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
    W_O_cat (fun _ _ => W_O0) (fun ℓ => by rw [hWO_eq]; exact hSpecWO0) (by norm_num)
    (fun _ _ => hSpecWO0) hstepO
    W_V_kv (fun _ _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun ℓ hk => by rw [hWV_eq]; exact hSpecI)
    (by norm_num) (fun _ _ _ => hSpecI) hstepV
    W_gate (fun _ _ => W_gu0) W_up (fun _ _ => W_gu0) W_down (fun _ _ => (1 / 2 : ℝ) • W_d0)
    (fun ℓ => by rw [hWg_eq]; exact hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepG
    (fun ℓ => by rw [hWu_eq]; exact hSpecWgu0) (by norm_num) (fun _ _ => hSpecWgu0) hstepU
    (fun ℓ => by rw [hWd_eq]; exact hSpecWd0) (by norm_num) (fun _ _ => hSpecUd) hstepD
    z (fun t ℓ u u' i hu hd j hj => by rw [hz_eq, hz_eq, hu i ⟨by omega, le_rfl⟩, hu j hj])
    h₀ h₀'
  have h14 : (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) := by norm_num
  have hcalc : Real.sqrt ((4 : ℕ) : ℝ) / (1 * 1) + 1 / (1 / 2 * 1 * 1) = 4 := by norm_num
  rcases hbase with ⟨_, _, _, _, hbd, hfut_iso, hrf_iso⟩
  refine ⟨by norm_num, fun t i => ?_, fun t K i hp j hj => ?_, fun t K i hp => ?_⟩
  · have hb := hbd t i; simp only [h14, add_assoc, hcalc] at hb; exact hb
  · have hf := hfut_iso t K i hp j hj; simp only [h14] at hf; exact hf
  · have hr := hrf_iso t K i hp; simp only [h14] at hr; exact hr

/-- **O31 Theorem 4 (Concrete Quantitative Witnesses — 153rd Lean File!)**:
1. Negative curvature of standalone `Z-Loss` vs. combined PSD:
   `V = 2, z = ![-2, -2], v = ![1, -1], α_z = 1/4 → zLossHessQuad < 0` while
   `ceFisherQuad + zLossHessQuad = (log 2) / 2 > 0`;
2. `Muon` LM-head global PSD:
   `V = 4, d = 2, α_z = 1/8, lam = 1/2, R_h = 1/2 → 2 * α_z * (log 4 + 1) ≤ 1`,
   globally PSD for ALL `t : ℕ` and ALL `v : Fin 4 → ℝ`;
3. `T = 5, W = 1, H = 4, H_kv = 2, d = 2, d_v = 2, d_ff = 3, L = 4, λ_o = λ_v = λ_g = λ_u = 1, λ_d = 1/2`:
   KV cache `8 / 40 = 1 / 5`, `‖h_4(t, i)‖ ≤ ‖h₀ i‖ + 4`, stale token `0` isolation (`K = 1`, token `2`),
   and future token `4` isolation (`K = 4`, tokens `0..3`) for ALL `t : ℕ`! -/
theorem muon_zloss_hess_swa_o31_witness :
    (let z : Fin 2 → ℝ := ![-2, -2]
     let v : Fin 2 → ℝ := ![1, -1]
     zLossHessQuad (1 / 4) z v < 0 ∧
     ceFisherQuad z v + zLossHessQuad (1 / 4) z v = Real.log 2 / 2 ∧
     0 < ceFisherQuad z v + zLossHessQuad (1 / 4) z v) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let W₀ : Matrix (Fin 4) (Fin 2) ℝ :=
       fun i j => if i.val < 2 ∧ i.val = j.val then 2 else 0
     let W_lm : ℕ → Matrix (Fin 4) (Fin 2) ℝ := fun _ => W₀
     let h : EuclideanSpace ℝ (Fin 2) := e ![1 / 2, 0]
     let z : ℕ → Fin 4 → ℝ := fun t => (W_lm t).mulVec (WithLp.equiv 2 (Fin 2 → ℝ) h)
     2 * (1 / 8 : ℝ) * (Real.log 4 + (1 / 2 : ℝ) / (1 / 2)) ≤ 1 ∧
     ∀ t : ℕ, ∀ v : Fin 4 → ℝ, 0 ≤ ceFisherQuad (z t) v + zLossHessQuad (1 / 8) (z t) v) ∧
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
     (((min 5 (1 + 1) * 2 * 2 : ℕ) : ℝ) / ((5 * 4 * 2 : ℕ) : ℝ) = 1 / 5) ∧
     (∀ t : ℕ, ∀ i : Fin 5,
       ‖swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 i‖ ≤
         ‖h₀ i‖ + 4) ∧
     (∀ t : ℕ,
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_stale 1 2 =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 1 2) ∧
     (∀ t : ℕ, ∀ j : Fin 5, j ≤ 3 →
       swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h_fut 4 j =
         swaMHACatBlockStack 1 (1 / 4) (1 / 4) (1 / 4) (z t) (gqaLift grp (V_kv_step t)) (WO_step t) (mlp_step t) h₀ 4 j)) := by
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3_gt : (20 : ℝ) < Real.exp 3 := by
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he3]
    have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  have hlog4 : Real.log 4 ≤ (3 / 2 : ℝ) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsq : (4 : ℝ) ^ 2 ≤ (Real.exp (3 / 2 : ℝ)) ^ 2 := by
      have : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; linarith
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  have hlog2_lt : Real.log 2 < 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow] at hlog4
    norm_num at hlog4; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro z v
    have hZ : ∑ i : Fin 2, Real.exp (z i) = 2 * Real.exp (-2) := by
      rw [Fin.sum_univ_two]; simp [z]; ring
    have hs : ∀ i : Fin 2, smaxVec z i = 1 / 2 := fun i => by
      unfold smaxVec; rw [hZ]
      fin_cases i <;> simp [z] <;> field_simp [(Real.exp_pos (-2 : ℝ)).ne']
    have hlse : lseVec z = Real.log 2 - 2 := by
      unfold lseVec; rw [hZ, Real.log_mul (by norm_num) (Real.exp_pos (-2)).ne', Real.log_exp]; ring
    have hμ : ∑ i : Fin 2, smaxVec z i * v i = 0 := by
      rw [Fin.sum_univ_two]; simp [hs, v]
    have hfish : ceFisherQuad z v = 1 := by
      unfold ceFisherQuad; rw [hμ, Fin.sum_univ_two]; simp [hs, v]; norm_num
    have hzl : zLossHessQuad (1 / 4) z v = Real.log 2 / 2 - 1 := by
      unfold zLossHessQuad; rw [hμ, hlse, hfish]; ring
    exact ⟨by linarith, by rw [hfish, hzl]; ring, by rw [hfish, hzl]; linarith⟩
  · intro e W₀ W_lm h z
    have hthresh : 2 * (1 / 8 : ℝ) * (Real.log 4 + (1 / 2 : ℝ) / (1 / 2)) ≤ 1 := by
      norm_num; linarith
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
    have hm := muon_ce_zloss_hessian_psd_and_ceiling (V := 4) (d := 2) (by norm_num)
      W_lm (fun _ => (1 / 2 : ℝ) • W₀) (η := 1 / 2) (lam := 1 / 2) (R₀ := 2)
      (R_h := 1 / 2) (α_z := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) hSpecW0 (by norm_num) (fun _ => hSpecU) hstep
      (by norm_num) ![0, 0, 0, 1]
      (fun i => by fin_cases i <;> norm_num)
      (by rw [Fin.sum_univ_four]; simp) h hRh
    exact ⟨hthresh, hm.2.2 (by simpa only [Nat.cast_ofNat] using hthresh)⟩
  · intro e grp W_O0 W_gu0 W_d0 W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_stale h_fut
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
    rcases o31_swa_pair_aux grp W_O0 W_gu0 W_d0 W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_stale
      hSpecWO0 hSpecWgu0 hSpecWd0 (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (fun _ _ _ _ _ _ => rfl) with ⟨hs1, hs2, _, hs4⟩
    rcases o31_swa_pair_aux grp W_O0 W_gu0 W_d0 W_O_cat W_V_kv W_gate W_up W_down
      V_kv_step WO_step mlp_step z h₀ h_fut
      hSpecWO0 hSpecWgu0 hSpecWd0 (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl rfl (fun _ _ _ _ _ _ => rfl) with ⟨_, _, hf3, _⟩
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
