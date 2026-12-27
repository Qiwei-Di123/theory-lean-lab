import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac
import TheoryLab.NNSubRiemannian.A33SiLUDerivSwiGLUJacAndPreNorm
import TheoryLab.NNSubRiemannian.O32MuonSWAJacTempAndQKV

/-!
# A35 (`A12 × A14 × A15 × A31 × A32 × A33` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 27, 172nd Lean file!**):
# `LayerNorm-ε` vs `RMSNorm-ε` Shift-Annihilation Dichotomy, `QuickGELU(β)` Scale-Free `5/4`-Lipschitz & `O(1/β)` `ReLU` Gap, and `ALiBi` Slope-to-Output Jacobian

Opens Round 27 (`A35 → O36 → D35 → M36`) with three foundational architecture differential laws:

1. **`LayerNorm-ε` vs `RMSNorm-ε` Exact Shift-Annihilation Dichotomy
   (`layernorm_eps_jacobian_and_shift_annihilation`)**:
   - On `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`, `ε > 0`), with `meanCenter x = x - ((∑ k, x k)/d) • 1`
     and `layerNormEps ε x = rmsNormEpsVec ε (meanCenter x)`:
     proves exact orthogonality `⟨meanCenter x, 1⟩ = 0`, idempotence, Pythagorean split &
     non-expansion `‖meanCenter x‖ ≤ ‖x‖`, exact `HasDerivAt`, **exact shift annihilation**
     `v = c • 1 → D_ln = 0`, global bound `‖D_ln‖ ≤ ‖v‖ / √(‖meanCenter x‖² + ε) ≤ ‖v‖ / √ε`,
     AND strict separation `‖D_rms‖ = √d / √ε > 0` for `RMSNorm-ε` at `x = 0, v = 1`!

2. **`QuickGELU(β)` Scale-Free `5/4`-Lipschitz & `O(1/β)` `ReLU` Convergence
   (`quickgelu_deriv_lipschitz_and_relu_gap`)**:
   - For `quickGelu β x = x * σ(β x)` (`β > 0`, e.g., CLIP/Whisper `β = 1.702`):
     proves exact `HasDerivAt quickGelu (siluDeriv33 (β x)) x`, **β-independent** uniform bound
     `|quickGelu' β x| ≤ 5/4` & global `(5/4)`-Lipschitz law, AND uniform convergence to `ReLU`:
     **`∀ x : ℝ, |quickGelu β x - max x 0| ≤ 1 / β`**!

3. **`ALiBi` Slope-to-Output `SWA` Jacobian (`alibi_slope_swa_output_jacobian`)**:
   - For `z_m(j) = z₀ j - m * (pos i - pos j)` with `0 ≤ pos i - pos j ≤ W` on `Win = swaWin W i`
     and `‖V j‖ ≤ B_v`: proves exact `HasDerivAt` w.r.t. slope `m` and context-length-independent
     **`‖D_out‖ ≤ (B_v * W * √(min T (W + 1)) / √2) * |δ_m|`**!

4. **Concrete Quantitative Witnesses (`layernorm_quickgelu_alibi_a35_witness`)**:
   - `d = 3, ε = 1, x = 0, v = (1, 1, 1)`: `D_ln = 0` vs `‖D_rms‖ = √3`;
   - `QuickGELU` `β = 17/10`: `5/4`-Lipschitz & `ReLU` gap `≤ 10/17`;
   - `ALiBi` `T = 4, W = 1, i = 2, B_v = 1, δ_m = 1`: `‖D_out‖ ≤ 1`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LayerNorm-ε` vs `RMSNorm-ε` Shift-Annihilation Dichotomy (`A14 × A15 × A32`) -/

section LayerNormShift

/-- All-ones vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def onesVec35 (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ => 1

/-- Coordinate mean `(∑ k, x k) / d`. -/
noncomputable def meanVal35 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin d, x k) / (d : ℝ)

/-- Mean-centering projection `x ↦ x - mean(x) • 1`. -/
noncomputable def meanCenter35 {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - meanVal35 x • onesVec35 d

/-- Linear-map view of `meanCenter35`. -/
noncomputable def meanCenterLin35 (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := meanCenter35
  map_add' x y := by
    have hm : meanVal35 (x + y) = meanVal35 x + meanVal35 y := by
      unfold meanVal35; rw [← add_div, ← Finset.sum_add_distrib]; rfl
    unfold meanCenter35; rw [hm, add_smul]; abel
  map_smul' r x := by
    have hm : meanVal35 (r • x) = r * meanVal35 x := by
      unfold meanVal35; rw [← mul_div_assoc, Finset.mul_sum]; rfl
    unfold meanCenter35; simp only [RingHom.id_apply]; rw [hm, mul_smul, smul_sub]

/-- Smooth `LayerNorm-ε`: `rmsNormEpsVec ε (meanCenter35 x)`. -/
noncomputable def layerNormEps35 {d : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  rmsNormEpsVec ε (meanCenter35 x)

/-- **A35 Theorem 1 (`LayerNorm-ε` vs `RMSNorm-ε` Exact Shift-Annihilation Dichotomy)**:
Proves mean-centering orthogonality/idempotence/non-expansion, exact `LayerNorm-ε` Jacobian,
exact shift annihilation `v = c • 1 → D_ln = 0`, global bound `‖D_ln‖ ≤ ‖v‖ / r_c ≤ ‖v‖ / √ε`,
and explicit `RMSNorm-ε` nonzero shift sensitivity `‖D_rms‖ = √d / √ε` at `x = 0, v = 1`! -/
theorem layernorm_eps_jacobian_and_shift_annihilation {d : ℕ} {ε : ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (x v : EuclideanSpace ℝ (Fin d)) :
    let xc := meanCenter35 x
    let vc := meanCenter35 v
    let rc := Real.sqrt (‖xc‖ ^ 2 + ε)
    let Dln := rc⁻¹ • (vc - ((rc ^ 2)⁻¹ * inner ℝ xc vc) • xc)
    let Drms0 := (Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε))⁻¹ •
      (onesVec35 d - ((Real.sqrt (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + ε) ^ 2)⁻¹ *
        inner ℝ (0 : EuclideanSpace ℝ (Fin d)) (onesVec35 d)) • (0 : EuclideanSpace ℝ (Fin d)))
    inner ℝ xc (onesVec35 d) = 0 ∧
    meanCenter35 xc = xc ∧
    ‖xc‖ ≤ ‖x‖ ∧
    HasDerivAt (fun t : ℝ => layerNormEps35 ε (x + t • v)) Dln 0 ∧
    (∀ c : ℝ, v = c • onesVec35 d → Dln = 0) ∧
    ‖Dln‖ ≤ ‖v‖ / rc ∧
    ‖Dln‖ ≤ ‖v‖ / Real.sqrt ε ∧
    ‖Drms0‖ = Real.sqrt (d : ℝ) / Real.sqrt ε := by
  intro xc vc rc Dln Drms0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hones_sq : ‖onesVec35 d‖ ^ 2 = (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [onesVec35]
  have hmean_ones : meanVal35 (onesVec35 d) = 1 := by
    unfold meanVal35; simp [onesVec35, hd_pos.ne']
  have hsum_xc : ∑ k : Fin d, xc k = 0 := by
    change ∑ k : Fin d, (x k - meanVal35 x * 1) = 0
    rw [Finset.sum_sub_distrib]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold meanVal35; field_simp [hd_pos.ne']; ring
  have horth : inner ℝ xc (onesVec35 d) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    change ∑ k : Fin d, (1 : ℝ) * xc k = 0
    simpa only [one_mul] using hsum_xc
  have hidem : meanCenter35 xc = xc := by
    unfold meanCenter35
    have hm : meanVal35 xc = 0 := by unfold meanVal35; rw [hsum_xc, zero_div]
    rw [hm, zero_smul, sub_zero]
  have hnonexp : ∀ y : EuclideanSpace ℝ (Fin d), ‖meanCenter35 y‖ ≤ ‖y‖ := by
    intro y
    have hy_orth : inner ℝ (meanCenter35 y) (meanVal35 y • onesVec35 d) = 0 := by
      rw [inner_smul_right]
      have hsy : ∑ k : Fin d, (meanCenter35 y) k = 0 := by
        change ∑ k : Fin d, (y k - meanVal35 y * 1) = 0
        rw [Finset.sum_sub_distrib]
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold meanVal35; field_simp [hd_pos.ne']; ring
      have ho : inner ℝ (meanCenter35 y) (onesVec35 d) = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        change ∑ k : Fin d, (1 : ℝ) * (meanCenter35 y) k = 0
        simpa only [one_mul] using hsy
      rw [ho, mul_zero]
    have hpyth : ‖y‖ ^ 2 = ‖meanCenter35 y‖ ^ 2 + ‖meanVal35 y • onesVec35 d‖ ^ 2 := by
      have heq : y = meanCenter35 y + meanVal35 y • onesVec35 d := by
        unfold meanCenter35; abel
      conv_lhs => rw [heq]
      rw [norm_add_sq_real, hy_orth]; ring
    nlinarith [norm_nonneg (meanCenter35 y), norm_nonneg y,
      sq_nonneg ‖meanVal35 y • onesVec35 d‖]
  have hrms := rmsnorm_eps_jacobian_and_contraction hε xc vc
  have hderiv : HasDerivAt (fun t : ℝ => layerNormEps35 ε (x + t • v)) Dln 0 := by
    have heq : (fun t : ℝ => layerNormEps35 ε (x + t • v)) =
        fun t : ℝ => rmsNormEpsVec ε (xc + t • vc) := by
      funext t; unfold layerNormEps35
      have hlin : meanCenter35 (x + t • v) = xc + t • vc := by
        change meanCenterLin35 d (x + t • v) = meanCenterLin35 d x + t • meanCenterLin35 d v
        rw [map_add, map_smul]
      rw [hlin]
    rw [heq]; exact hrms.1
  have hannih : ∀ c : ℝ, v = c • onesVec35 d → Dln = 0 := by
    intro c hv
    have hvc0 : vc = 0 := by
      show meanCenter35 v = 0
      rw [hv]; unfold meanCenter35
      have hmc : meanVal35 (c • onesVec35 d) = c := by
        unfold meanVal35
        change (∑ k : Fin d, c * 1) / (d : ℝ) = c
        simp [hd_pos.ne']
      rw [hmc, sub_self]
    simp [Dln, hvc0]
  have hrc_pos : 0 < rc := Real.sqrt_pos.mpr (by linarith [sq_nonneg ‖xc‖])
  have hbd_rc : ‖Dln‖ ≤ ‖v‖ / rc :=
    le_trans hrms.2.2.2.2.1 (div_le_div_of_nonneg_right (hnonexp v) hrc_pos.le)
  have hbd_unif : ‖Dln‖ ≤ ‖v‖ / Real.sqrt ε :=
    le_trans hbd_rc (div_le_div_of_nonneg_left (norm_nonneg v) (Real.sqrt_pos.mpr hε)
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖xc‖])))
  have hrms0_norm : ‖Drms0‖ = Real.sqrt (d : ℝ) / Real.sqrt ε := by
    have hsq_ones : ‖onesVec35 d‖ = Real.sqrt (d : ℝ) := by
      have : Real.sqrt (‖onesVec35 d‖ ^ 2) = Real.sqrt (d : ℝ) := congrArg Real.sqrt hones_sq
      rwa [Real.sqrt_sq (norm_nonneg _)] at this
    dsimp only [Drms0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      inner_zero_left, mul_zero, smul_zero, sub_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hε)),
      hsq_ones, inv_mul_eq_div]
  exact ⟨horth, hidem, hnonexp x, hderiv, hannih, hbd_rc, hbd_unif, hrms0_norm⟩

end LayerNormShift

/-! ### 2. `QuickGELU(β)` Scale-Free `5/4`-Lipschitz & `O(1/β)` `ReLU` Gap (`A33`) -/

section QuickGELU

/-- `QuickGELU(β)` activation `x * σ(β x)` (CLIP/Whisper uses `β = 1.702`; `β = 1` is `SiLU`). -/
noncomputable def quickGelu35 (β x : ℝ) : ℝ := x * sigmoid33 (β * x)

/-- **A35 Theorem 2 (`QuickGELU(β)` Scale-Free `5/4`-Lipschitz & Uniform `O(1/β)` `ReLU` Gap)**:
For ALL `β > 0`, `|quickGelu35' β x| ≤ 5/4` independently of `β`, and
`|quickGelu35 β x - max x 0| ≤ 1 / β` uniformly on `ℝ`! -/
theorem quickgelu_deriv_lipschitz_and_relu_gap {β : ℝ} (hβ : 0 < β) :
    (∀ x : ℝ, HasDerivAt (quickGelu35 β) (siluDeriv33 (β * x)) x) ∧
    (∀ x : ℝ, |siluDeriv33 (β * x)| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |quickGelu35 β x - quickGelu35 β y| ≤ (5 / 4) * |x - y|) ∧
    (∀ x : ℝ, |quickGelu35 β x - max x 0| ≤ 1 / β) := by
  have hsilu := silu_deriv_and_lipschitz
  have hderiv : ∀ x : ℝ, HasDerivAt (quickGelu35 β) (siluDeriv33 (β * x)) x := by
    intro x
    have hmul : HasDerivAt (fun t : ℝ => β * t) β x := by
      simpa only [mul_one] using (hasDerivAt_id x).const_mul β
    have hs : HasDerivAt (fun t : ℝ => silu28 (β * t)) (siluDeriv33 (β * x) * β) x := by
      simpa only [Function.comp_def] using (hsilu.1 (β * x)).comp x hmul
    have hdiv := hs.div_const β
    have heq : (fun t : ℝ => silu28 (β * t) / β) = quickGelu35 β := by
      funext t; unfold silu28 quickGelu35 sigmoid33; field_simp [hβ.ne']
    rw [heq] at hdiv
    exact hdiv.congr_deriv (by field_simp [hβ.ne'])
  have habs : ∀ x : ℝ, |siluDeriv33 (β * x)| ≤ 5 / 4 := fun x => hsilu.2.2.2.1 (β * x)
  have hlip : ∀ x y : ℝ, |quickGelu35 β x - quickGelu35 β y| ≤ (5 / 4) * |x - y| := by
    intro x y
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := quickGelu35 β) (f' := fun t => siluDeriv33 (β * t))
      (s := Set.univ) (C := 5 / 4)
      (fun z _ => (hderiv z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact habs z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  have haux : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-(β * y)) ≤ 1 / β := by
    intro y hy
    have hexp : β * y ≤ Real.exp (β * y) := by linarith [Real.add_one_le_exp (β * y)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hβ]
    nlinarith
  have hgap : ∀ x : ℝ, |quickGelu35 β x - max x 0| ≤ 1 / β := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx]
      have hden : 0 < 1 + Real.exp (-(β * x)) := by linarith [Real.exp_pos (-(β * x))]
      have hid : quickGelu35 β x - x = -(x * Real.exp (-(β * x)) / (1 + Real.exp (-(β * x)))) := by
        unfold quickGelu35 sigmoid33; field_simp [hden.ne']; ring
      rw [hid, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hx (Real.exp_pos _).le) hden.le)]
      calc x * Real.exp (-(β * x)) / (1 + Real.exp (-(β * x)))
          ≤ x * Real.exp (-(β * x)) :=
            div_le_self (mul_nonneg hx (Real.exp_pos _).le) (by linarith [Real.exp_pos (-(β * x))])
        _ ≤ 1 / β := haux x hx
    · have hnx : 0 ≤ -x := by linarith
      rw [max_eq_right (le_of_not_ge hx), sub_zero]
      have hden : 0 < 1 + Real.exp (-(β * x)) := by linarith [Real.exp_pos (-(β * x))]
      have h1e : Real.exp (β * x) * Real.exp (-(β * x)) = 1 := by rw [← Real.exp_add]; simp
      have hid : quickGelu35 β x = -((-x) * Real.exp (β * x) / (1 + Real.exp (β * x))) := by
        have hd2 : 0 < 1 + Real.exp (β * x) := by linarith [Real.exp_pos (β * x)]
        unfold quickGelu35 sigmoid33; field_simp [hden.ne', hd2.ne']
        have h1e' : Real.exp (x * β) * Real.exp (-(x * β)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      rw [hid, abs_neg, abs_of_nonneg
        (div_nonneg (mul_nonneg hnx (Real.exp_pos _).le) (by linarith [Real.exp_pos (β * x)]))]
      calc (-x) * Real.exp (β * x) / (1 + Real.exp (β * x))
          ≤ (-x) * Real.exp (β * x) :=
            div_le_self (mul_nonneg hnx (Real.exp_pos _).le) (by linarith [Real.exp_pos (β * x)])
        _ = (-x) * Real.exp (-(β * (-x))) := by congr 2; ring
        _ ≤ 1 / β := haux (-x) hnx
  exact ⟨hderiv, habs, hlip, hgap⟩

end QuickGELU

/-! ### 3. `ALiBi` Slope-to-Output `SWA` Jacobian (`A12 × A31 × O32`) -/

section ALiBiJac

/-- **A35 Theorem 3 (`ALiBi` Slope-to-Output `SWA` Jacobian)**:
Context-length-independent once `T ≥ W + 1`! -/
theorem alibi_slope_swa_output_jacobian {T d_v : ℕ} (W : ℕ) (i : Fin T)
    (pos z₀ : Fin T → ℝ) (m δ_m B_v : ℝ)
    (V : Fin T → EuclideanSpace ℝ (Fin d_v))
    (hpos : ∀ j ∈ swaWin W i, 0 ≤ pos i - pos j ∧ pos i - pos j ≤ (W : ℝ))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v) :
    let Win := swaWin W i
    let z_m : Fin T → ℝ := fun j => z₀ j - m * (pos i - pos j)
    let u : Fin T → ℝ := fun j => -(δ_m * (pos i - pos j))
    let p : Fin T → ℝ := swaCausalSmax W z_m i
    let μ : ℝ := ∑ j ∈ Win, p j * u j
    let Dout : EuclideanSpace ℝ (Fin d_v) := ∑ j ∈ Win, (p j * (u j - μ)) • V j
    HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) V i) Dout 0 ∧
    ‖Dout‖ ≤ (B_v * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m| := by
  intro Win z_m u p μ Dout
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hBv_nn : 0 ≤ B_v := le_trans (norm_nonneg (V i)) (hV i hi_mem)
  have hjac := swa_attn_score_jacobian_and_lipschitz W i z_m u V hV
  have hderiv : HasDerivAt (fun τ : ℝ =>
      swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) V i) Dout 0 := by
    have heq : (fun τ : ℝ =>
        swaCausalAttnOut W (fun j => z₀ j - (m + τ * δ_m) * (pos i - pos j)) V i) =
        fun τ : ℝ => swaCausalAttnOut W (fun j => z_m j + τ * u j) V i := by
      funext τ; congr 1; funext j; dsimp only [z_m, u]; ring
    rw [heq]; simpa only [zero_mul, add_zero] using hjac.1 0
  have hcard : (Win.card : ℝ) ≤ ((min T (W + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_swaWin_le_min W i
  have hsum_sq : ∑ j ∈ Win, (u j) ^ 2 ≤ ((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|) ^ 2 := by
    calc ∑ j ∈ Win, (u j) ^ 2
        ≤ ∑ _j ∈ Win, ((W : ℝ) * |δ_m|) ^ 2 := Finset.sum_le_sum fun j hj => by
          have hp := hpos j hj
          have habs : |u j| ≤ (W : ℝ) * |δ_m| := by
            dsimp only [u]; rw [abs_neg, abs_mul, abs_of_nonneg hp.1, mul_comm]
            exact mul_le_mul_of_nonneg_right hp.2 (abs_nonneg δ_m)
          nlinarith [sq_abs (u j), abs_nonneg (u j)]
      _ = (Win.card : ℝ) * ((W : ℝ) * |δ_m|) ^ 2 := by simp
      _ ≤ ((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsqrt : Real.sqrt (∑ j ∈ Win, (u j) ^ 2) ≤
      Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|) := by
    calc Real.sqrt (∑ j ∈ Win, (u j) ^ 2)
        ≤ Real.sqrt (((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|) ^ 2) :=
          Real.sqrt_le_sqrt hsum_sq
      _ = Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  refine ⟨hderiv, ?_⟩
  calc ‖Dout‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) :=
        le_trans hjac.2.2.2.2.1 hjac.2.2.2.2.2
    _ ≤ (B_v / Real.sqrt 2) * (Real.sqrt ((min T (W + 1) : ℕ) : ℝ) * ((W : ℝ) * |δ_m|)) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (B_v * (W : ℝ) * Real.sqrt ((min T (W + 1) : ℕ) : ℝ) / Real.sqrt 2) * |δ_m| := by ring

end ALiBiJac

/-! ### 4. Concrete Quantitative Witnesses (`layernorm_quickgelu_alibi_a35_witness`) -/

section Witnesses

/-- **A35 Theorem 4 (Concrete Quantitative Witnesses — Opens Round 27, 172nd Lean File!)**:
1. `d = 3, ε = 1, x = 0, v = (1, 1, 1)`: `LayerNorm-ε` `D_ln = 0` vs `RMSNorm-ε` `‖D_rms‖ = √3`;
2. `QuickGELU` `β = 17/10` (CLIP/Whisper `1.7`): `5/4`-Lipschitz & `ReLU` gap `≤ 10/17`;
3. `ALiBi` `T = 4, W = 1, i = 2, B_v = 1, δ_m = 1`: `‖D_out‖ ≤ 1`! -/
theorem layernorm_quickgelu_alibi_a35_witness :
    (let x : EuclideanSpace ℝ (Fin 3) := 0
     let v : EuclideanSpace ℝ (Fin 3) := onesVec35 3
     let rc := Real.sqrt (‖meanCenter35 x‖ ^ 2 + 1)
     let Dln := rc⁻¹ • (meanCenter35 v - ((rc ^ 2)⁻¹ * inner ℝ (meanCenter35 x) (meanCenter35 v)) • meanCenter35 x)
     let r0 := Real.sqrt (‖x‖ ^ 2 + 1)
     let Drms := r0⁻¹ • (v - ((r0 ^ 2)⁻¹ * inner ℝ x v) • x)
     Dln = 0 ∧ ‖Drms‖ = Real.sqrt 3) ∧
    ((∀ x y : ℝ, |quickGelu35 (17 / 10) x - quickGelu35 (17 / 10) y| ≤ (5 / 4) * |x - y|) ∧
     (∀ x : ℝ, |quickGelu35 (17 / 10) x - max x 0| ≤ 10 / 17)) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let pos : Fin 4 → ℝ := ![0, 1, 2, 3]
     let z₀ : Fin 4 → ℝ := ![0, 0, 0, 0]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e2 ![0, 0], e2 ![1, 0], e2 ![0, 1], e2 ![0, 0]]
     let Win := swaWin (T := 4) 1 2
     let z_m : Fin 4 → ℝ := fun j => z₀ j - (1 / 2) * (pos 2 - pos j)
     let u : Fin 4 → ℝ := fun j => -((1 : ℝ) * (pos 2 - pos j))
     let p := swaCausalSmax 1 z_m 2
     let μ := ∑ j ∈ Win, p j * u j
     ‖∑ j ∈ Win, (p j * (u j - μ)) • V j‖ ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hln := layernorm_eps_jacobian_and_shift_annihilation (d := 3) (ε := 1)
      (by norm_num) (by norm_num) 0 (onesVec35 3)
    exact ⟨hln.2.2.2.2.1 1 (by simp), by simpa using hln.2.2.2.2.2.2.2⟩
  · have hqg := quickgelu_deriv_lipschitz_and_relu_gap (β := 17 / 10) (by norm_num)
    exact ⟨hqg.2.2.1, fun x => (hqg.2.2.2 x).trans_eq (by norm_num)⟩
  · intro e2 pos z₀ V Win z_m u p μ
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hpos : ∀ j ∈ Win, 0 ≤ pos 2 - pos j ∧ pos 2 - pos j ≤ ((1 : ℕ) : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · simp [pos]; norm_num
      · simp [pos]
    have hV : ∀ j ∈ Win, ‖V j‖ ≤ (1 : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · have hsq : ‖V 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e2]
        nlinarith [norm_nonneg (V 1)]
      · have hsq : ‖V 2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e2]
        nlinarith [norm_nonneg (V 2)]
    have hal := (alibi_slope_swa_output_jacobian 1 2 pos z₀ (1 / 2) 1 1 V hpos hV).2
    have hval : (1 * ((1 : ℕ) : ℝ) * Real.sqrt ((min 4 (1 + 1) : ℕ) : ℝ) / Real.sqrt 2) * |(1 : ℝ)| = 1 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hmin : ((min 4 (1 + 1) : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin]; field_simp [hs]; norm_num
    exact hal.trans_eq hval

end Witnesses

end TheoryLab.NNSubRiemannian
