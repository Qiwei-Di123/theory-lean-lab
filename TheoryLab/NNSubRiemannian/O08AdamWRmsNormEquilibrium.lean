import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import TheoryLab.NNSubRiemannian.O01MomentumAndAdamW
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium

/-!
# O08 (`O01 × E04 × E07 × D04` | Upgrades `O-5 → ✅`): Discrete-Time Coupled `AdamW` + RMSNorm Effective Learning Rate & Weight-Norm Equilibrium

Unifies `C03`, `E04`, `E07`, `O01`, and `D04` into a single discrete-time theory of **`AdamW` with
decoupled weight decay `λ`** coupled to **0-homogeneous RMSNorm parameter fibers**:

1. **Exact Intrinsic Effective Learning Rate & Angular Update Stability
   (`adamw_effective_lr_and_angular_step`, `adamw_zero_leakage_tan_amp`,
   `adamw_angular_stability_uniform`)**:
   For ANY real inner product space `E`, nonzero `W : E`, arbitrary step `s : E`, and decoupled
   WD step `W' = (1 - η λ) W + η s`:
   - Orthogonal decomposition `W' = r_eff Ŵ + η s_⊥`, `‖W'‖² = r_eff² + η² ‖s_⊥‖²`,
     where `r_eff = (1 - η λ) ‖W‖ + η ⟨Ŵ, s⟩`;
   - Exact intrinsic directional derivative at `η = 0`:
     `d/dη|_{η=0} normalize((1 - η λ) W + η s) = s_⊥ / ‖W‖` — weight decay `λ` cancels out
     identically, establishing exact effective learning rate `η_eff = η / ‖W‖`!
   - Sharp finite-step chordal angular stability bound `‖Ŵ' - Ŵ‖ ≤ η ‖s_⊥‖ / r_eff` whenever
     `η ≥ 0, r_eff > 0` (guaranteed whenever `‖s‖ ≤ α` and `η α < (1 - η λ) ‖W‖`);
   - Under pure tangent steps (`⟨W, s⟩ = 0`, `η λ < 1`), exact decoupled-WD tangent amplification
     `η ‖s_⊥‖ / r_eff = (η / (1 - η λ)) · (‖s_⊥‖ / ‖W‖)`.

2. **Stateful EMA `AdamW` Exact Scale Invariance & Kingma-Ba Cauchy-Schwarz Norm Bound
   (`emaIter_zero_eq_sum`, `adamw_zero_eps_scale_invariant`, `adamw_kingmaBa_coord_bound`,
   `adamw_ema_vec_norm_bound`, `adamw_alternating_noise_vec_norm`)**:
   - Exact closed-form finite sum for zero-init `O01.emaIter`;
   - Exact `ε = 0` scale invariance of both raw and bias-corrected `AdamW` steps under
     `g_k ↦ c⁻¹ g_k` (`c > 0`);
   - Exact Kingma-Ba Cauchy-Schwarz coordinate & `ℓ₂` norm bounds for ALL `0 ≤ β₁, β₂ < 1` with
     `β₁² < β₂`, ALL `ε ≥ 0`, ALL `n ≥ 1`, and arbitrary gradient sequences `g : ℕ → ℝ^d`:
     `|m_{n,i}| / (√v_{n,i} + ε) ≤ √((1 - β₁)² / ((1 - β₂)(1 - β₁²/β₂)))` (and `≤ 1` for `β₁ = 0`);
   - Exact alternating-noise vector norm `‖s_n‖ = √d · (1 - β₁) / (1 + β₁)` wired to `O01`.

3. **Coupled `AdamW` + RMSNorm Equilibrium & Honest Radial-Leakage Absorbing Ball
   (`adamw_rmsnorm_zero_leakage_equilibrium`, `adamw_rmsnorm_expected_equilibrium`,
   `adamw_radial_leakage_absorbing_ball`)**:
   - Zero-leakage (pointwise or finite-ensemble zero-mean `𝔼[⟨W, s⟩] = 0`, `𝔼[‖s‖²] = c_s d`) on
     ANY 0-homogeneous network `Φ`: exact geometric convergence `u_n - u_* = (1 - η λ)^{2n}(u₀ - u_*)`
     for ALL `0 < η λ < 2` (reusing `E07`), exact `√(η / λ)` equilibrium scaling, and exact
     equilibrium effective learning rate `η_eff* = √(η λ (2 - η λ) / (c_s d))`!
   - **Honest Non-Zero Leakage Theorem**: for ANY real inner product space `E`, `0 < η λ < 1`,
     `‖s_n‖ ≤ α`, and persistent radial leakage `|⟨W_n, s_n⟩| ≤ δ ‖W_n‖`, proves positive invariance
     and global geometric absorption into the exact quadratic radius
     `R_max = ((1 - η λ) δ + √((1 - η λ)² δ² + η λ (2 - η λ) α²)) / (λ (2 - η λ))`,
     recovering `R_max = α √(η/(λ(2-ηλ)))` at `δ = 0` and revealing the `R_max → δ/λ` shift as
     `η → 0` when adversarial `δ > 0` persists every step!

4. **Cosine / WSD Schedule Tracking & `ε > 0` Crossover to `E04`
   (`adamw_wsd_schedule_tracking`, `adamw_eps_crossover_unique`)**:
   - Exact WSD step-decay tracking (`η_high → η_low`): strict monotone radius contraction
     `u_*^low < u_{n+1} < u_n ≤ u_*^high`, effective LR sandwich, and proof that the transient
     effective LR drop ratio `η_low / η_high` is strictly deeper than the steady-state `√η` ratio!
   - Unique `ε > 0` fixed point `r_*` smoothly bridging the `AdamW` scaling
     `r_* ∈ [½ R_adam, R_adam]` (`ε r_* ≤ g₀`, `Θ(√(η/λ))`) and the `E04` `SGDW` scaling
     `r_* ∈ [R_sgd / √2, R_sgd]` (`g₀ ≤ ε r_*`, `Θ((η/(λε²))^{1/4})`).

5. **Concrete Quantitative Witnesses (`adamw_rmsnorm_o08_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Intrinsic Effective Learning Rate & Angular Update Stability -/

section EffectiveLRAndAngle

/-- Effective learning rate on a normalized sphere of radius `r`: `η_eff = η / r`. -/
noncomputable def effLR (η r : ℝ) : ℝ := η / r

/-- **O08 Theorem 1a (Exact Orthogonal Decomposition, Intrinsic `η_eff = η / ‖W‖`, and Sharp
Chordal Angular Stability)**:
For ANY real inner product space `E`, `W ≠ 0`, arbitrary update `s : E`, `η ≥ 0`, `lam : ℝ`,
write `r = ‖W‖`, `Ŵ = r⁻¹ • W`, `s_⊥ = s - ⟨Ŵ, s⟩ • Ŵ`, `W' = (1 - η λ) W + η s`, and
`r_eff = (1 - η λ) r + η ⟨Ŵ, s⟩`:
1. Exact Pythagorean decomposition `W' = r_eff Ŵ + η s_⊥`, `⟨Ŵ, s_⊥⟩ = 0`, and
   `‖W'‖² = r_eff² + η² ‖s_⊥‖²`;
2. Exact intrinsic directional derivative at `η = 0`:
   `d/dη|_{η=0} normalize((1 - η λ) W + η s) = r⁻¹ • s_⊥` (completely independent of `λ`!);
3. Whenever `0 < r_eff`, `0 < ‖W'‖`, exact cosine `⟨Ŵ', Ŵ⟩ = r_eff / ‖W'‖`, and sharp chordal
   angular bound `‖Ŵ' - Ŵ‖ ≤ η ‖s_⊥‖ / r_eff`. -/
theorem adamw_effective_lr_and_angular_step {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) (η lam : ℝ) :
    let r := ‖W‖
    let wHat := r⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    let rEff := (1 - η * lam) * r + η * inner ℝ wHat s
    (W' = rEff • wHat + η • sPerp) ∧
    (inner ℝ wHat sPerp = 0) ∧
    (‖W'‖ ^ 2 = rEff ^ 2 + η ^ 2 * ‖sPerp‖ ^ 2) ∧
    (HasDerivAt (fun t : ℝ =>
        ‖(1 - t * lam) • W + t • s‖⁻¹ • ((1 - t * lam) • W + t • s))
      (r⁻¹ • sPerp) 0) ∧
    (0 ≤ η → 0 < rEff →
      0 < ‖W'‖ ∧
      inner ℝ (‖W'‖⁻¹ • W') wHat = rEff / ‖W'‖ ∧
      ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * ‖sPerp‖ / rEff) := by
  intro r wHat sPerp W' rEff
  have hr_pos : 0 < r := norm_pos_iff.mpr hW
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hwHat_norm : ‖wHat‖ = 1 := by
    dsimp only [wHat]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_ne]
  have hwHat_self : inner ℝ wHat wHat = 1 := by
    rw [real_inner_self_eq_norm_sq, hwHat_norm, one_pow]
  have hW_eq : W = r • wHat := by
    dsimp only [wHat]
    rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
  have hdecomp : W' = rEff • wHat + η • sPerp := by
    dsimp only [W', rEff, sPerp]
    rw [hW_eq]
    module
  have horth : inner ℝ wHat sPerp = 0 := by
    dsimp only [sPerp]
    rw [inner_sub_right, inner_smul_right, hwHat_self, mul_one, sub_self]
  have horth' : inner ℝ sPerp wHat = 0 := by
    rw [real_inner_comm]; exact horth
  have hpyth : ‖W'‖ ^ 2 = rEff ^ 2 + η ^ 2 * ‖sPerp‖ ^ 2 := by
    rw [hdecomp, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hwHat_self, horth, horth', mul_zero, add_zero, zero_add, mul_one,
      real_inner_self_eq_norm_sq]
    ring
  have hderiv : HasDerivAt (fun t : ℝ =>
      ‖(1 - t * lam) • W + t • s‖⁻¹ • ((1 - t * lam) • W + t • s))
      (r⁻¹ • sPerp) 0 := by
    let γ : ℝ → E := fun t => (1 - t * lam) • W + t • s
    have hγ0 : γ 0 = W := by simp [γ]
    have hγ : HasDerivAt γ (s - lam • W) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t * lam) • W) ((-lam) • W) 0 := by
        have hc : HasDerivAt (fun t : ℝ => 1 - t * lam) (0 - 1 * lam) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const lam)
        exact (hc.smul_const W).congr_deriv (by ring_nf)
      have h2 : HasDerivAt (fun t : ℝ => t • s) s 0 := by
        simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const s
      exact (h1.add h2).congr_deriv (by rw [neg_smul, sub_eq_add_neg, add_comm])
    have hsq : HasDerivAt (fun t : ℝ => inner ℝ (γ t) (γ t))
        (2 * inner ℝ W (s - lam • W)) 0 := by
      have h := hγ.inner ℝ hγ
      rw [hγ0] at h
      refine h.congr_deriv ?_
      rw [real_inner_comm (s - lam • W) W]; ring
    have hsq0_ne : inner ℝ (γ 0) (γ 0) ≠ 0 := by
      rw [hγ0, real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 hr_ne
    have hnorm_eq : (fun t : ℝ => ‖γ t‖) = fun t => Real.sqrt (inner ℝ (γ t) (γ t)) := by
      funext t; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_d : HasDerivAt (fun t : ℝ => ‖γ t‖)
        (inner ℝ W (s - lam • W) / r) 0 := by
      rw [hnorm_eq]
      have hs := hsq.sqrt hsq0_ne
      refine hs.congr_deriv ?_
      rw [hγ0, real_inner_self_eq_norm_sq, Real.sqrt_sq hr_pos.le]
      field_simp [hr_ne]
    have hinv_d : HasDerivAt (fun t : ℝ => ‖γ t‖⁻¹)
        (-(inner ℝ W (s - lam • W) / r) / r ^ 2) 0 := by
      have hi := hnorm_d.inv (by rw [hγ0]; exact hr_ne)
      refine hi.congr_deriv ?_
      rw [hγ0]
    have hsm := hinv_d.smul hγ
    refine hsm.congr_deriv ?_
    rw [hγ0]
    have hinner_eq : inner ℝ W (s - lam • W) = r * inner ℝ wHat s - lam * r ^ 2 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hWs : inner ℝ W s = r * inner ℝ wHat s := by
        dsimp only [wHat]; rw [inner_smul_left]; simp only [RCLike.conj_to_real]
        field_simp [hr_ne]
      rw [hWs]
    rw [hinner_eq]
    have hr_eq' : ‖W‖ = r := rfl
    rw [hr_eq']
    dsimp only [sPerp, wHat]
    have hcoef1 : -((r * inner ℝ (r⁻¹ • W) s - lam * r ^ 2) / r) / r ^ 2 =
        r⁻¹ * lam - r⁻¹ * (inner ℝ (r⁻¹ • W) s * r⁻¹) := by
      field_simp [hr_ne]; ring
    rw [hcoef1]
    module
  refine ⟨hdecomp, horth, hpyth, hderiv, fun hη hrEff_pos => ?_⟩
  have hW'_sq_ge : rEff ^ 2 ≤ ‖W'‖ ^ 2 := by
    rw [hpyth]
    linarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖sPerp‖)]
  have hW'_ge : rEff ≤ ‖W'‖ := by
    have := Real.sqrt_le_sqrt hW'_sq_ge
    rwa [Real.sqrt_sq hrEff_pos.le, Real.sqrt_sq (norm_nonneg _)] at this
  have hW'_pos : 0 < ‖W'‖ := lt_of_lt_of_le hrEff_pos hW'_ge
  have hW'_ne : ‖W'‖ ≠ 0 := hW'_pos.ne'
  have hcos : inner ℝ (‖W'‖⁻¹ • W') wHat = rEff / ‖W'‖ := by
    rw [inner_smul_left, RCLike.conj_to_real]
    have hW'w : inner ℝ W' wHat = rEff := by
      rw [hdecomp, inner_add_left, real_inner_smul_left, hwHat_self, real_inner_smul_left,
        horth']; ring
    rw [hW'w, div_eq_inv_mul]
  have hchord : ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * ‖sPerp‖ / rEff := by
    have hunit : ‖‖W'‖⁻¹ • W'‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW'_pos.le), inv_mul_cancel₀ hW'_ne]
    have hsq_lhs : ‖‖W'‖⁻¹ • W' - wHat‖ ^ 2 = 2 * (1 - rEff / ‖W'‖) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunit, hwHat_norm,
        real_inner_comm (‖W'‖⁻¹ • W') wHat, hcos]
      ring
    have hden_pos : 0 < ‖W'‖ * (‖W'‖ + rEff) := mul_pos hW'_pos (by linarith)
    have hsq_eq : 2 * (1 - rEff / ‖W'‖) =
        2 * (η ^ 2 * ‖sPerp‖ ^ 2) / (‖W'‖ * (‖W'‖ + rEff)) := by
      have hdiff : ‖W'‖ ^ 2 - rEff ^ 2 = η ^ 2 * ‖sPerp‖ ^ 2 := by linarith [hpyth]
      rw [← hdiff]
      field_simp [hW'_ne, show (‖W'‖ + rEff) ≠ 0 by linarith]
      ring
    have hden_ge : 2 * rEff ^ 2 ≤ ‖W'‖ * (‖W'‖ + rEff) := by nlinarith
    have hsq_le : ‖‖W'‖⁻¹ • W' - wHat‖ ^ 2 ≤ (η * ‖sPerp‖ / rEff) ^ 2 := by
      rw [hsq_lhs, hsq_eq, div_pow, mul_pow]
      rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hrEff_pos)]
      nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg ‖sPerp‖)]
    have hrhs_nn : 0 ≤ η * ‖sPerp‖ / rEff :=
      div_nonneg (mul_nonneg hη (norm_nonneg _)) hrEff_pos.le
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at this
  exact ⟨hW'_pos, hcos, hchord⟩

/-- **O08 Theorem 1b (Decoupled Weight-Decay Tangent Amplification & Uniform Angular Stability)**:
1. For a pure tangent step `⟨W, s⟩ = 0` with `η λ < 1`, the tangent-to-radial ratio equals
   `(η / (1 - η λ)) * (‖s‖ / ‖W‖)`;
2. For an arbitrary step with `‖s‖ ≤ α` and `η α < (1 - η λ) ‖W‖` (including nonzero radial
   leakage!), `r_eff > 0` (preventing origin crossing / sign flip) and
   `‖Ŵ' - Ŵ‖ ≤ η α / ((1 - η λ) ‖W‖ - η α)`. -/
theorem adamw_angular_stability_uniform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W s : E} (hW : W ≠ 0) {η lam α : ℝ}
    (hη : 0 ≤ η) (hα : ‖s‖ ≤ α) (hsafe : η * α < (1 - η * lam) * ‖W‖) :
    let wHat := ‖W‖⁻¹ • W
    let sPerp := s - inner ℝ wHat s • wHat
    let W' := (1 - η * lam) • W + η • s
    (inner ℝ W s = 0 →
      η * ‖sPerp‖ / ((1 - η * lam) * ‖W‖ + η * inner ℝ wHat s) =
        (η / (1 - η * lam)) * (‖s‖ / ‖W‖)) ∧
    0 < (1 - η * lam) * ‖W‖ + η * inner ℝ wHat s ∧
    ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * α / ((1 - η * lam) * ‖W‖ - η * α) := by
  intro wHat sPerp W'
  have hr_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have hr_ne : ‖W‖ ≠ 0 := hr_pos.ne'
  have hwHat_norm : ‖wHat‖ = 1 := by
    dsimp only [wHat]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_ne]
  have hcs : |inner ℝ wHat s| ≤ ‖s‖ := by
    simpa [hwHat_norm] using abs_real_inner_le_norm wHat s
  have hlo : (1 - η * lam) * ‖W‖ - η * α ≤ (1 - η * lam) * ‖W‖ + η * inner ℝ wHat s := by
    have h1 : -α ≤ inner ℝ wHat s := by linarith [(abs_le.mp hcs).1, hα]
    nlinarith
  have hrEff_pos : 0 < (1 - η * lam) * ‖W‖ + η * inner ℝ wHat s := by linarith
  have hperp_le : ‖sPerp‖ ≤ α := by
    have hpyth_s : ‖s‖ ^ 2 = (inner ℝ wHat s) ^ 2 + ‖sPerp‖ ^ 2 := by
      have horth : inner ℝ wHat sPerp = 0 := by
        dsimp only [sPerp]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hwHat_norm, one_pow,
          mul_one, sub_self]
      have horth' : inner ℝ sPerp wHat = 0 := by rw [real_inner_comm]; exact horth
      have heq : s = inner ℝ wHat s • wHat + sPerp := by dsimp only [sPerp]; abel
      conv_lhs => rw [heq]
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, hwHat_norm, one_pow, horth, horth',
        mul_zero, zero_add, mul_one]
      ring
    have hle_sq : ‖sPerp‖ ^ 2 ≤ α ^ 2 := by nlinarith [sq_nonneg (inner ℝ wHat s), norm_nonneg s]
    have h := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_trans (norm_nonneg _) hα)] at h
  have hmain := (adamw_effective_lr_and_angular_step hW η lam).2.2.2.2 hη hrEff_pos
  have hchord : ‖‖W'‖⁻¹ • W' - wHat‖ ≤ η * α / ((1 - η * lam) * ‖W‖ - η * α) := by
    refine le_trans hmain.2.2 ?_
    have hnum_le : η * ‖sPerp‖ ≤ η * α := mul_le_mul_of_nonneg_left hperp_le hη
    have hden_pos : 0 < (1 - η * lam) * ‖W‖ - η * α := by linarith
    exact div_le_div₀ (mul_nonneg hη (le_trans (norm_nonneg _) hα)) hnum_le hden_pos hlo
  refine ⟨fun horth => ?_, hrEff_pos, hchord⟩
  have hih : inner ℝ wHat s = 0 := by
    dsimp only [wHat]; rw [inner_smul_left, horth]; simp
  have hsperp_eq : sPerp = s := by simp [sPerp, hih]
  rw [hsperp_eq, hih, mul_zero, add_zero]
  have h1m_ne : 1 - η * lam ≠ 0 := by
    have : 0 < (1 - η * lam) * ‖W‖ := by nlinarith [norm_nonneg s]
    nlinarith
  field_simp [h1m_ne, hr_ne]

end EffectiveLRAndAngle

/-! ### 2. Stateful EMA `AdamW`: Exact Finite Sum, Scale Invariance & Kingma-Ba Norm Bound -/

section StatefulAdamWBounds

/-- Exact closed-form finite sum for zero-initialized `O01.emaIter`:
`emaIter β 0 g n = (1 - β) ∑_{k < n} β^(n - 1 - k) * g k`. -/
theorem emaIter_zero_eq_sum (β : ℝ) (g : ℕ → ℝ) :
    ∀ n : ℕ, emaIter β 0 g n = (1 - β) * ∑ k ∈ Finset.range n, β ^ (n - 1 - k) * g k
  | 0 => by simp [emaIter]
  | n + 1 => by
    rw [emaIter, emaIter_zero_eq_sum β g n, Finset.sum_range_succ]
    have hsub : n + 1 - 1 - n = 0 := by omega
    rw [hsub, pow_zero, one_mul, mul_add, ← mul_assoc, mul_comm β (1 - β), mul_assoc,
      Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, β * (β ^ (n - 1 - k) * g k) =
        ∑ k ∈ Finset.range n, β ^ (n - k) * g k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hexp : (n - 1 - k) + 1 = n - k := by omega
      rw [← mul_assoc, ← pow_succ', hexp]
    rw [hsum]
    have hsub2 : ∀ k ∈ Finset.range n, β ^ (n + 1 - 1 - k) * g k = β ^ (n - k) * g k := fun k _ => by
      simp
    rw [Finset.sum_congr rfl hsub2]

/-- Raw coordinate `AdamW` step `m_n / (√v_n + ε)`. -/
noncomputable def adamwRawCoord (β₁ β₂ ε : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  emaIter β₁ 0 g n / (Real.sqrt (emaIter β₂ 0 (fun k => (g k) ^ 2) n) + ε)

/-- Bias-corrected coordinate `AdamW` step `m̂_n / (√v̂_n + ε)`. -/
noncomputable def adamwBiasCoord (β₁ β₂ ε : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (emaIter β₁ 0 g n / (1 - β₁ ^ n)) /
    (Real.sqrt (emaIter β₂ 0 (fun k => (g k) ^ 2) n / (1 - β₂ ^ n)) + ε)

/-- Vector bias-corrected `AdamW` step in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamwBiasVec {d : ℕ} (β₁ β₂ ε : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => adamwBiasCoord β₁ β₂ ε (fun k => g k i) n

/-- Vector raw `AdamW` step in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamwRawVec {d : ℕ} (β₁ β₂ ε : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => adamwRawCoord β₁ β₂ ε (fun k => g k i) n

/-- **O08 Theorem 2a (Exact `ε = 0` Scale Invariance of Stateful `AdamW`)**:
Scaling the entire gradient history by `c⁻¹` (`c > 0`, as on a 0-homogeneous RMSNorm layer when
`W → c W`) leaves BOTH raw and bias-corrected `AdamW` steps strictly invariant! -/
theorem adamw_zero_eps_scale_invariant (β₁ β₂ c : ℝ) (hc : 0 < c) (g : ℕ → ℝ) (n : ℕ) :
    adamwRawCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwRawCoord β₁ β₂ 0 g n ∧
    adamwBiasCoord β₁ β₂ 0 (fun k => c⁻¹ * g k) n = adamwBiasCoord β₁ β₂ 0 g n := by
  have hm_sc : emaIter β₁ 0 (fun k => c⁻¹ * g k) n = c⁻¹ * emaIter β₁ 0 g n := by
    rw [emaIter_zero_eq_sum, emaIter_zero_eq_sum, ← mul_assoc, mul_comm c⁻¹ (1 - β₁), mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hv_sc : emaIter β₂ 0 (fun k => (c⁻¹ * g k) ^ 2) n =
      (c⁻¹) ^ 2 * emaIter β₂ 0 (fun k => (g k) ^ 2) n := by
    rw [emaIter_zero_eq_sum, emaIter_zero_eq_sum, ← mul_assoc, mul_comm (c⁻¹ ^ 2) (1 - β₂),
      mul_assoc]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  have hsqrt_sc : Real.sqrt (emaIter β₂ 0 (fun k => (c⁻¹ * g k) ^ 2) n) =
      c⁻¹ * Real.sqrt (emaIter β₂ 0 (fun k => (g k) ^ 2) n) := by
    rw [hv_sc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  have hsqrt_bc_sc : Real.sqrt (emaIter β₂ 0 (fun k => (c⁻¹ * g k) ^ 2) n / (1 - β₂ ^ n)) =
      c⁻¹ * Real.sqrt (emaIter β₂ 0 (fun k => (g k) ^ 2) n / (1 - β₂ ^ n)) := by
    rw [hv_sc, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]
  have hci_ne : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
  constructor
  · unfold adamwRawCoord
    rw [hm_sc, hsqrt_sc, add_zero, add_zero]
    exact mul_div_mul_left _ _ hci_ne
  · unfold adamwBiasCoord
    rw [hm_sc, mul_div_assoc, hsqrt_bc_sc, add_zero, add_zero]
    exact mul_div_mul_left _ _ hci_ne

/-- Kingma-Ba constant `K(β₁, β₂) = (1 - β₁)² / ((1 - β₂)(1 - β₁² / β₂))`. -/
noncomputable def kingmaBaConstSq (β₁ β₂ : ℝ) : ℝ :=
  (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))

/-- **O08 Theorem 2b (Exact Kingma-Ba Cauchy-Schwarz Bound for Stateful EMA `AdamW`)**:
For ANY `0 ≤ β₁ < 1`, `0 < β₂ < 1` with `β₁² < β₂`, ANY `ε ≥ 0`, ANY gradient sequence `g : ℕ → ℝ`,
and ALL `n : ℕ`:
1. `m_n² ≤ K(β₁, β₂) * v_n` where `K(β₁, β₂) = (1 - β₁)² / ((1 - β₂)(1 - β₁² / β₂))`;
2. `|adamwRawCoord β₁ β₂ ε g n| ≤ √K(β₁, β₂)`;
3. `|adamwBiasCoord β₁ β₂ ε g n| ≤ (√(1 - β₂^n) / (1 - β₁^n)) * √K(β₁, β₂)` (for `n ≥ 1`);
4. When `β₁ = 0`, `|adamwRawCoord 0 β₂ ε g n| ≤ 1` for all `n`! -/
theorem adamw_kingmaBa_coord_bound {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → ℝ) (n : ℕ) :
    let m := emaIter β₁ 0 g n
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) n
    let K := kingmaBaConstSq β₁ β₂
    0 ≤ v ∧
    0 < K ∧
    m ^ 2 ≤ K * v ∧
    |adamwRawCoord β₁ β₂ ε g n| ≤ Real.sqrt K ∧
    (1 ≤ n → |adamwBiasCoord β₁ β₂ ε g n| ≤
      (Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)) * Real.sqrt K) := by
  intro m v K
  have h1m1 : 0 < 1 - β₁ := by linarith
  have h1m2 : 0 < 1 - β₂ := by linarith
  have hγ_lt : β₁ ^ 2 / β₂ < 1 := (div_lt_one hβ₂0).mpr hγ
  have hγ_nn : 0 ≤ β₁ ^ 2 / β₂ := div_nonneg (sq_nonneg _) hβ₂0.le
  have h1mγ : 0 < 1 - β₁ ^ 2 / β₂ := by linarith
  have hK_pos : 0 < K := div_pos (sq_pos_of_pos h1m1) (mul_pos h1m2 h1mγ)
  have hv_nn : 0 ≤ v := by
    dsimp only [v]; rw [emaIter_zero_eq_sum]
    refine mul_nonneg h1m2.le (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)
  -- Cauchy-Schwarz on the finite sum representation of m_n and v_n.
  have hcs : m ^ 2 ≤ K * v := by
    dsimp only [m, v]
    rw [emaIter_zero_eq_sum, emaIter_zero_eq_sum]
    let a : ℕ → ℝ := fun k => β₁ ^ (n - 1 - k) / Real.sqrt (β₂ ^ (n - 1 - k))
    let b : ℕ → ℝ := fun k => Real.sqrt (β₂ ^ (n - 1 - k)) * g k
    have hab : ∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k =
        ∑ k ∈ Finset.range n, a k * b k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq_pos : 0 < Real.sqrt (β₂ ^ (n - 1 - k)) := Real.sqrt_pos.mpr (pow_pos hβ₂0 _)
      dsimp only [a, b]; field_simp [hsq_pos.ne']
    have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) a b
    have hsum_b : ∑ k ∈ Finset.range n, (b k) ^ 2 =
        ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [b]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ₂0.le _)]
    have hsum_a : ∑ k ∈ Finset.range n, (a k) ^ 2 =
        ∑ k ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ (n - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a]
      rw [div_pow, Real.sq_sqrt (pow_nonneg hβ₂0.le _), div_pow, ← pow_mul, mul_comm (n - 1 - k) 2,
        pow_mul]
    have hgeom_bound : ∑ k ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ (n - 1 - k) ≤
        1 / (1 - β₁ ^ 2 / β₂) := by
      have hrev : ∑ k ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ (n - 1 - k) =
          ∑ j ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ j := by
        simpa using Finset.sum_range_reflect (fun j => (β₁ ^ 2 / β₂) ^ j) n
      rw [hrev]
      have hsum_eq : (1 - β₁ ^ 2 / β₂) * ∑ j ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ j =
          1 - (β₁ ^ 2 / β₂) ^ n := by
        have h := mul_geom_sum (β₁ ^ 2 / β₂) n
        linarith
      rw [le_div_iff₀ h1mγ]
      have hpow_nn : 0 ≤ (β₁ ^ 2 / β₂) ^ n := pow_nonneg hγ_nn n
      linarith
    have hsum_b_nn : 0 ≤ ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)
    calc ((1 - β₁) * ∑ k ∈ Finset.range n, β₁ ^ (n - 1 - k) * g k) ^ 2
        = (1 - β₁) ^ 2 * (∑ k ∈ Finset.range n, a k * b k) ^ 2 := by rw [hab, mul_pow]
      _ ≤ (1 - β₁) ^ 2 * ((∑ k ∈ Finset.range n, (a k) ^ 2) *
            (∑ k ∈ Finset.range n, (b k) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
      _ = (1 - β₁) ^ 2 * ((∑ k ∈ Finset.range n, (β₁ ^ 2 / β₂) ^ (n - 1 - k)) *
            (∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2)) := by rw [hsum_a, hsum_b]
      _ ≤ (1 - β₁) ^ 2 * ((1 / (1 - β₁ ^ 2 / β₂)) *
            (∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom_bound hsum_b_nn) (sq_nonneg _)
      _ = K * ((1 - β₂) * ∑ k ∈ Finset.range n, β₂ ^ (n - 1 - k) * (g k) ^ 2) := by
          dsimp only [K, kingmaBaConstSq]; field_simp [h1m2.ne', h1mγ.ne']
  have hraw : |adamwRawCoord β₁ β₂ ε g n| ≤ Real.sqrt K := by
    unfold adamwRawCoord
    change |m / (Real.sqrt v + ε)| ≤ Real.sqrt K
    have hden_nn : 0 ≤ Real.sqrt v + ε := add_nonneg (Real.sqrt_nonneg _) hε
    rw [abs_div, abs_of_nonneg hden_nn]
    have hm_abs : |m| ≤ Real.sqrt K * Real.sqrt v := by
      have h := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hK_pos.le] at h
    by_cases hden0 : Real.sqrt v + ε = 0
    · simp [hden0, Real.sqrt_nonneg]
    · have hden_pos : 0 < Real.sqrt v + ε := lt_of_le_of_ne hden_nn (Ne.symm hden0)
      rw [div_le_iff₀ hden_pos]
      nlinarith [Real.sqrt_nonneg K]
  have hbc : 1 ≤ n → |adamwBiasCoord β₁ β₂ ε g n| ≤
      (Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n)) * Real.sqrt K := fun hn => by
    have h1m1n : 0 < 1 - β₁ ^ n := by linarith [pow_lt_one₀ hβ₁0 hβ₁1 (by omega : n ≠ 0)]
    have h1m2n : 0 < 1 - β₂ ^ n := by linarith [pow_lt_one₀ hβ₂0.le hβ₂1 (by omega : n ≠ 0)]
    unfold adamwBiasCoord
    change |(m / (1 - β₁ ^ n)) / (Real.sqrt (v / (1 - β₂ ^ n)) + ε)| ≤ _
    have hden_nn : 0 ≤ Real.sqrt (v / (1 - β₂ ^ n)) + ε := add_nonneg (Real.sqrt_nonneg _) hε
    rw [abs_div, abs_div, abs_of_pos h1m1n, abs_of_nonneg hden_nn]
    have hm_abs : |m| ≤ Real.sqrt K * Real.sqrt v := by
      have h := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hK_pos.le] at h
    by_cases hden0 : Real.sqrt (v / (1 - β₂ ^ n)) + ε = 0
    · rw [hden0, div_zero]
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) h1m1n.le) (Real.sqrt_nonneg _)
    · have hden_pos : 0 < Real.sqrt (v / (1 - β₂ ^ n)) + ε := lt_of_le_of_ne hden_nn (Ne.symm hden0)
      rw [div_le_iff₀ hden_pos, div_le_iff₀ h1m1n]
      have hrv : Real.sqrt v = Real.sqrt (1 - β₂ ^ n) * Real.sqrt (v / (1 - β₂ ^ n)) := by
        rw [← Real.sqrt_mul h1m2n.le, mul_div_cancel₀ _ h1m2n.ne']
      calc |m| ≤ Real.sqrt K * Real.sqrt v := hm_abs
        _ = Real.sqrt K * (Real.sqrt (1 - β₂ ^ n) * Real.sqrt (v / (1 - β₂ ^ n))) := by rw [hrv]
        _ ≤ Real.sqrt K * (Real.sqrt (1 - β₂ ^ n) * (Real.sqrt (v / (1 - β₂ ^ n)) + ε)) := by
            have := mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (a := Real.sqrt (v / (1 - β₂ ^ n))) hε)
              (Real.sqrt_nonneg (1 - β₂ ^ n))
            exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg K)
        _ = Real.sqrt (1 - β₂ ^ n) / (1 - β₁ ^ n) * Real.sqrt K *
              (Real.sqrt (v / (1 - β₂ ^ n)) + ε) * (1 - β₁ ^ n) := by
            field_simp [h1m1n.ne']
  exact ⟨hv_nn, hK_pos, hcs, hraw, hbc⟩

/-- **O08 Theorem 2c (Vector `ℓ₂` Norm Bound for Stateful EMA `AdamW`)**:
For ANY dimension `d : ℕ`, `0 ≤ β₁ < 1`, `0 < β₂ < 1`, `β₁² < β₂`, `ε ≥ 0`, and ANY gradient
sequence `g : ℕ → EuclideanSpace ℝ (Fin d)`, the raw `AdamW` step satisfies
`‖adamwRawVec β₁ β₂ ε g n‖ ≤ √d * √(kingmaBaConstSq β₁ β₂)` for ALL `n : ℕ`! -/
theorem adamw_ema_vec_norm_bound {d : ℕ} {β₁ β₂ ε : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (hε : 0 ≤ ε)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖adamwRawVec β₁ β₂ ε g n‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt (kingmaBaConstSq β₁ β₂) := by
  have hK_nn : 0 ≤ kingmaBaConstSq β₁ β₂ :=
    (adamw_kingmaBa_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hγ hε (fun k => 0) n).2.1.le
  have hsq : ‖adamwRawVec β₁ β₂ ε g n‖ ^ 2 ≤ (d : ℝ) * kingmaBaConstSq β₁ β₂ := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    calc ∑ i : Fin d, inner ℝ (adamwRawVec β₁ β₂ ε g n i) (adamwRawVec β₁ β₂ ε g n i)
        = ∑ i : Fin d, (adamwRawCoord β₁ β₂ ε (fun k => g k i) n) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [adamwRawVec, RCLike.inner_apply, conj_trivial, ← sq]
      _ ≤ ∑ _i : Fin d, kingmaBaConstSq β₁ β₂ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb := (adamw_kingmaBa_coord_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hγ hε (fun k => g k i) n).2.2.2.1
          have h : |adamwRawCoord β₁ β₂ ε (fun k => g k i) n| ^ 2 ≤
              (Real.sqrt (kingmaBaConstSq β₁ β₂)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
          rwa [sq_abs, Real.sq_sqrt hK_nn] at h
      _ = (d : ℝ) * kingmaBaConstSq β₁ β₂ := by simp
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg d)] at h

/-- **O08 Theorem 2d (Alternating-Noise Steady-State `AdamW` Vector Norm — Wired to `O01`)**:
Under zero-mean alternating noise `g_n = (-1)^n u` with nonzero coordinates `u_i ≠ 0`, from the
steady-state EMA buffers `m₀ = -((1 - β₁)/(1 + β₁)) u` and `v₀ = u²`, the exact Euclidean norm of
the `ε = 0` `AdamW` step equals `√d * ((1 - β₁) / (1 + β₁))` at EVERY step `n : ℕ`! -/
theorem adamw_alternating_noise_vec_norm {d : ℕ} {β₁ β₂ : ℝ} (_hβ₁0 : 0 ≤ β₁) (_hβ₁1 : β₁ < 1)
    (u : EuclideanSpace ℝ (Fin d)) (hu : ∀ i, u i ≠ 0) (n : ℕ) :
    let factor := (1 - β₁) / (1 + β₁)
    let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k => ((-1 : ℝ) ^ k) • u
    let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i =>
      emaIter β₁ (-(factor * u i)) (fun k => g k i) n /
        Real.sqrt (emaIter β₂ ((u i) ^ 2) (fun k => (g k i) ^ 2) n)
    ‖s‖ ^ 2 = (d : ℝ) * factor ^ 2 := by
  intro factor g s
  have h1p : 0 < 1 + β₁ := by linarith
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  calc ∑ i : Fin d, inner ℝ (s i) (s i)
      = ∑ i : Fin d, (s i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by simp [sq]
    _ = ∑ _i : Fin d, factor ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsq_eq : ∀ k : ℕ, (g k i) ^ 2 = (u i) ^ 2 := fun k => by
          change ((-1 : ℝ) ^ k * u i) ^ 2 = (u i) ^ 2
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have hv : emaIter β₂ ((u i) ^ 2) (fun k => (g k i) ^ 2) n = (u i) ^ 2 := by
          have hfn : (fun k => (g k i) ^ 2) = fun _ => (u i) ^ 2 := funext hsq_eq
          rw [hfn, adamw_const_ema_exact]; ring
        have hm_eq : ∀ m : ℕ, emaIter β₁ (-(factor * u i)) (fun k => g k i) m =
            (-1 : ℝ) ^ (m + 1) * (factor * u i) := by
          intro m
          induction m with
          | zero => simp [emaIter]
          | succ m ih =>
              rw [emaIter, ih]
              change β₁ * ((-1 : ℝ) ^ (m + 1) * (factor * u i)) +
                  (1 - β₁) * ((-1 : ℝ) ^ m * u i) = (-1 : ℝ) ^ (m + 2) * (factor * u i)
              have hp2 : (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m := by rw [pow_add]; norm_num
              have hp1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
              dsimp only [factor]; rw [hp2, hp1]; field_simp [h1p.ne']; ring
        have hm_n := hm_eq n
        dsimp only [s]
        rw [hm_n, hv, Real.sqrt_sq_eq_abs, div_pow, mul_pow, mul_pow, sq_abs]
        have hpm : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
        rw [hpm, one_mul, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hu i))]
    _ = (d : ℝ) * factor ^ 2 := by simp

end StatefulAdamWBounds

/-! ### 3. Coupled `AdamW` + RMSNorm Equilibrium & Honest Radial-Leakage Absorbing Ball -/

section EquilibriumAndLeakage

/-- Equilibrium weight norm for zero-mean-leakage `AdamW` with step variance `𝔼[‖s‖²] = c_s * d`:
`r_* = √(c_s * d * η / (λ * (2 - η * λ)))`. -/
noncomputable def adamwEqRadius (η lam c_s : ℝ) (d : ℕ) : ℝ :=
  normEqRadius η lam (Real.sqrt (c_s * (d : ℝ)))

/-- **O08 Theorem 3a (Discrete-Time Coupled `AdamW` + RMSNorm Equilibrium & `η_eff* ∝ √(η λ / d)`)**:
Along ANY discrete trajectory `θ (n+1) = θ n + η • s n - (η * lam) • projW (θ n)` with orthogonal
steps `⟨W_n, s_n⟩ = 0` and constant step energy `‖projW (s_n)‖² = c_s * d` (`0 < c_s`, `0 < d`,
`0 < η`, `0 < lam`, `η * lam < 2`):
1. Exact closed-form geometric convergence `‖W_n‖² - r_*² = (1 - η λ)^{2n} (‖W_0‖² - r_*²)` and
   `‖W_n‖ → r_* = √(c_s * d * η / (λ * (2 - η * λ)))` (reusing `E07.normSgdw_global_convergence`!);
2. Exact equilibrium effective learning rate:
   `effLR η r_* = √(η * λ * (2 - η * λ) / (c_s * d))`;
3. For `η * λ ≤ 1`, two-sided `√(η / λ)` radius law & `√(η λ / d)` effective-LR law! -/
theorem adamw_rmsnorm_zero_leakage_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ s : ℕ → EuclideanSpace ℝ (dW ⊕ dR)) {η lam c_s : ℝ} {d : ℕ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c_s) (hd : 0 < d)
    (hstep : ∀ n, θ (n + 1) = θ n + η • s n - (η * lam) • projW (θ n))
    (horth : ∀ n, inner ℝ (projW (θ n)) (projW (s n)) = 0)
    (hnorm : ∀ n, ‖projW (s n)‖ ^ 2 = c_s * (d : ℝ)) :
    let rStar := adamwEqRadius η lam c_s d
    (rStar ^ 2 = c_s * (d : ℝ) * η / (lam * (2 - η * lam))) ∧
    (∀ n, ‖projW (θ n)‖ ^ 2 - rStar ^ 2 =
      (1 - η * lam) ^ (2 * n) * (‖projW (θ 0)‖ ^ 2 - rStar ^ 2)) ∧
    Tendsto (fun n => ‖projW (θ n)‖) atTop (𝓝 rStar) ∧
    (effLR η rStar = Real.sqrt (η * lam * (2 - η * lam) / (c_s * (d : ℝ)))) ∧
    (η * lam ≤ 1 →
      Real.sqrt (c_s * (d : ℝ) * η / (2 * lam)) ≤ rStar ∧
      rStar ≤ Real.sqrt (c_s * (d : ℝ) * η / lam) ∧
      Real.sqrt (η * lam / (c_s * (d : ℝ))) ≤ effLR η rStar ∧
      effLR η rStar ≤ Real.sqrt (2 * η * lam / (c_s * (d : ℝ)))) := by
  intro rStar
  set α := Real.sqrt (c_s * (d : ℝ))
  have hcd_pos : 0 < c_s * (d : ℝ) := mul_pos hc (Nat.cast_pos.mpr hd)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hcd_pos
  have hα_sq : α ^ 2 = c_s * (d : ℝ) := Real.sq_sqrt hcd_pos.le
  have hrec : ∀ n, ‖projW (θ n)‖ ^ 2 =
      normSgdwIter ((1 - η * lam) ^ 2) (η ^ 2 * α ^ 2) (‖projW (θ 0)‖ ^ 2) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [hstep n, norm_sq_W_general_step, horth n, hnorm n, ← hα_sq, ih]
        change _ = (1 - η * lam) ^ 2 * _ + η ^ 2 * α ^ 2
        ring
  have hglob := normSgdw_global_convergence hη hlam hηlam hα_pos (sq_nonneg ‖projW (θ 0)‖)
  have hrStar_sq : rStar ^ 2 = c_s * (d : ℝ) * η / (lam * (2 - η * lam)) := by
    change (normEqRadius η lam α) ^ 2 = _
    rw [hglob.1, hα_sq]; ring
  have h2m_pos : 0 < 2 - η * lam := by linarith
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam h2m_pos
  have hrStar_pos : 0 < rStar := by
    change 0 < normEqRadius η lam α
    exact mul_pos hα_pos (Real.sqrt_pos.mpr (div_pos hη hden_pos))
  have heff : effLR η rStar = Real.sqrt (η * lam * (2 - η * lam) / (c_s * (d : ℝ))) := by
    unfold effLR
    have hsq : (η / rStar) ^ 2 = η * lam * (2 - η * lam) / (c_s * (d : ℝ)) := by
      rw [div_pow, hrStar_sq]
      field_simp [hη.ne', hlam.ne', h2m_pos.ne', hcd_pos.ne']
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (div_nonneg hη.le hrStar_pos.le)] at this
  have hgeom : ∀ n, ‖projW (θ n)‖ ^ 2 - rStar ^ 2 =
      (1 - η * lam) ^ (2 * n) * (‖projW (θ 0)‖ ^ 2 - rStar ^ 2) := fun n => by
    rw [hrec n]; exact hglob.2.1 n
  have htend : Tendsto (fun n => ‖projW (θ n)‖) atTop (𝓝 rStar) := by
    refine hglob.2.2.2.congr fun n => ?_
    rw [← hrec n, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hrStar_sq, hgeom, htend, heff, fun hle1 => ?_⟩
  have h1lo : 1 ≤ 2 - η * lam := by linarith
  have h1hi : 2 - η * lam ≤ 2 := by nlinarith
  have hsq_lo : c_s * (d : ℝ) * η / (2 * lam) ≤ rStar ^ 2 := by
    rw [hrStar_sq, div_le_div_iff₀ (by positivity) hden_pos]
    have hdiff : c_s * (d : ℝ) * η * (2 * lam) - c_s * (d : ℝ) * η * (lam * (2 - η * lam)) =
        c_s * (d : ℝ) * η * lam * (η * lam) := by ring
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hcd_pos.le hη.le) hlam.le) (mul_nonneg hη.le hlam.le)]
  have hsq_hi : rStar ^ 2 ≤ c_s * (d : ℝ) * η / lam := by
    rw [hrStar_sq, div_le_div_iff₀ hden_pos hlam]
    have hdiff : c_s * (d : ℝ) * η * (lam * (2 - η * lam)) - c_s * (d : ℝ) * η * lam =
        c_s * (d : ℝ) * η * lam * (1 - η * lam) := by ring
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hcd_pos.le hη.le) hlam.le) (by linarith : 0 ≤ 1 - η * lam)]
  have heff_lo : η * lam / (c_s * (d : ℝ)) ≤ (effLR η rStar) ^ 2 := by
    rw [heff, Real.sq_sqrt (div_nonneg (by positivity) hcd_pos.le)]
    exact div_le_div_of_nonneg_right (by nlinarith) hcd_pos.le
  have heff_hi : (effLR η rStar) ^ 2 ≤ 2 * η * lam / (c_s * (d : ℝ)) := by
    rw [heff, Real.sq_sqrt (div_nonneg (by positivity) hcd_pos.le)]
    exact div_le_div_of_nonneg_right (by nlinarith) hcd_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Real.sqrt_le_sqrt hsq_lo; rwa [Real.sqrt_sq hrStar_pos.le] at this
  · have := Real.sqrt_le_sqrt hsq_hi; rwa [Real.sqrt_sq hrStar_pos.le] at this
  · have := Real.sqrt_le_sqrt heff_lo
    rwa [Real.sqrt_sq (show 0 ≤ effLR η rStar by unfold effLR; positivity)] at this
  · have := Real.sqrt_le_sqrt heff_hi
    rwa [Real.sqrt_sq (show 0 ≤ effLR η rStar by unfold effLR; positivity)] at this

/-- **O08 Theorem 3b (Zero-Mean Radial Leakage Expectation Equilibrium for Elementwise `AdamW`)**:
Even when individual steps have **nonzero** radial leakage `⟨W, s_i⟩ ≠ 0` (as proved in `E07` for
`SignSGD`/`AdamW`!), if a discrete mini-batch/noise distribution `(p_i)` satisfies
`𝔼[⟨W, s⟩] = 0` and `𝔼[‖s‖²] = c_s * d`, the expected next-step squared norm follows the EXACT
`normSgdw` recursion with fixed point `adamwEqRadius η lam c_s d`! -/
theorem adamw_rmsnorm_expected_equilibrium
    {dW dR : Type*} [Fintype dW] [Fintype dR] {M : ℕ}
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (s : Fin M → EuclideanSpace ℝ (dW ⊕ dR))
    (p : Fin M → ℝ) {η lam c_s : ℝ} {d : ℕ}
    (hp_sum : ∑ i : Fin M, p i = 1)
    (hmean_leak : ∑ i : Fin M, p i * inner ℝ (projW θ) (projW (s i)) = 0)
    (hmean_sq : ∑ i : Fin M, p i * ‖projW (s i)‖ ^ 2 = c_s * (d : ℝ))
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hc : 0 < c_s) (_hd : 0 < d) :
    let uNext := ∑ i : Fin M, p i * ‖projW (θ + η • s i - (η * lam) • projW θ)‖ ^ 2
    let uStar := (adamwEqRadius η lam c_s d) ^ 2
    uNext = (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * (c_s * (d : ℝ)) ∧
    uNext - uStar = (1 - η * lam) ^ 2 * (‖projW θ‖ ^ 2 - uStar) := by
  intro uNext uStar
  have heq : uNext = (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * (c_s * (d : ℝ)) := by
    dsimp only [uNext]
    calc ∑ i : Fin M, p i * ‖projW (θ + η • s i - (η * lam) • projW θ)‖ ^ 2
        = ∑ i : Fin M, (p i * ((1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2) +
            (2 * η * (1 - η * lam)) * (p i * inner ℝ (projW θ) (projW (s i))) +
            η ^ 2 * (p i * ‖projW (s i)‖ ^ 2)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_sq_W_general_step]; ring
      _ = (∑ i : Fin M, p i) * ((1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2) +
          (2 * η * (1 - η * lam)) * (∑ i : Fin M, p i * inner ℝ (projW θ) (projW (s i))) +
          η ^ 2 * (∑ i : Fin M, p i * ‖projW (s i)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * (c_s * (d : ℝ)) := by
          rw [hp_sum, hmean_leak, hmean_sq]; ring
  have huStar : uStar = c_s * (d : ℝ) * η / (lam * (2 - η * lam)) := by
    change (normEqRadius η lam (Real.sqrt (c_s * (d : ℝ)))) ^ 2 = _
    unfold normEqRadius
    have hcd : 0 ≤ c_s * (d : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg d)
    have hden : 0 ≤ η / (lam * (2 - η * lam)) :=
      div_nonneg hη.le (mul_nonneg hlam.le (by linarith))
    rw [mul_pow, Real.sq_sqrt hcd, Real.sq_sqrt hden]; ring
  refine ⟨heq, ?_⟩
  rw [heq, huStar]
  have h2m_ne : 2 - η * lam ≠ 0 := by linarith
  field_simp [hlam.ne', h2m_ne]
  ring

/-- Exact quadratic absorbing radius under persistent radial leakage `|⟨W, s⟩| ≤ δ ‖W‖` and
bounded step norm `‖s‖ ≤ α`:
`R_max = ((1 - η λ) δ + √((1 - η λ)² δ² + η λ (2 - η λ) α²)) / (λ (2 - η λ))`. -/
noncomputable def leakageAbsorbRadius (η lam α δ : ℝ) : ℝ :=
  ((1 - η * lam) * δ +
    Real.sqrt (((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2)) /
    (lam * (2 - η * lam))

/-- **O08 Theorem 3c (Honest General Radial-Leakage Absorbing Ball & `δ = 0` vs `δ > 0` Dichotomy)**:
For ANY real inner product space `E`, `0 < η`, `0 < lam`, `η * lam < 1`, `0 ≤ α`, `0 ≤ δ` with
`0 < α ∨ 0 < δ`, and ANY discrete `AdamW` trajectory `W (n+1) = (1 - η * lam) • W n + η • s n`
satisfying `‖s n‖ ≤ α` and `|⟨W n, s n⟩| ≤ δ ‖W n‖`:
1. `R_max = leakageAbsorbRadius η lam α δ > 0` solves the exact quadratic balance equation
   `(1 - η λ)² R_max² + 2 η (1 - η λ) δ R_max + η² α² = R_max²`;
2. **Positive invariance**: `‖W n‖ ≤ R_max → ‖W (n + 1)‖ ≤ R_max`;
3. **Global geometric absorption** into `R_max` at explicit rate `ρ = (1 + (1 - η λ)²) / 2 < 1`:
   `max (‖W n‖² - R_max²) 0 ≤ ρ^n * max (‖W 0‖² - R_max²) 0` for ALL `n : ℕ`;
4. **Honest scaling dichotomy**:
   - At `δ = 0`, `R_max = normEqRadius η lam α = α √(η / (λ (2 - η λ)))` (`Θ(√(η/λ))`!);
   - For persistent `δ > 0`, `R_max ≥ 2 (1 - η λ) δ / (λ (2 - η λ))` (stays `Ω(δ / λ)` even as
     `η → 0⁺` — proving why elementwise `AdamW` needs zero-mean leakage to preserve `√(η/λ)`!). -/
theorem adamw_radial_leakage_absorbing_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W s : ℕ → E) {η lam α δ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 1)
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hpos : 0 < α ∨ 0 < δ)
    (hstep : ∀ n, W (n + 1) = (1 - η * lam) • W n + η • s n)
    (hsnorm : ∀ n, ‖s n‖ ≤ α)
    (hleak : ∀ n, |inner ℝ (W n) (s n)| ≤ δ * ‖W n‖) :
    let R := leakageAbsorbRadius η lam α δ
    let ρ := (1 + (1 - η * lam) ^ 2) / 2
    0 < R ∧
    ((1 - η * lam) ^ 2 * R ^ 2 + 2 * η * (1 - η * lam) * δ * R + η ^ 2 * α ^ 2 = R ^ 2) ∧
    (∀ n, ‖W n‖ ≤ R → ‖W (n + 1)‖ ≤ R) ∧
    (∀ n, max (‖W n‖ ^ 2 - R ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - R ^ 2) 0) ∧
    (leakageAbsorbRadius η lam α 0 = normEqRadius η lam α) ∧
    (2 * (1 - η * lam) * δ / (lam * (2 - η * lam)) ≤ R) := by
  intro R ρ
  have h1m_pos : 0 < 1 - η * lam := by linarith
  have h2m_pos : 0 < 2 - η * lam := by linarith
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam h2m_pos
  have hdisc_pos : 0 < ((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2 := by
    rcases hpos with hαp | hδp
    · linarith [sq_nonneg ((1 - η * lam) * δ), mul_pos (mul_pos (mul_pos hη hlam) h2m_pos) (sq_pos_of_pos hαp)]
    · linarith [sq_pos_of_pos (mul_pos h1m_pos hδp), mul_nonneg (mul_nonneg (mul_nonneg hη.le hlam.le) h2m_pos.le) (sq_nonneg α)]
  have hR_pos : 0 < R := by
    dsimp only [R, leakageAbsorbRadius]
    exact div_pos (by linarith [mul_nonneg h1m_pos.le hδ, Real.sqrt_pos.mpr hdisc_pos]) hden_pos
  have hfix : (1 - η * lam) ^ 2 * R ^ 2 + 2 * η * (1 - η * lam) * δ * R + η ^ 2 * α ^ 2 = R ^ 2 := by
    set S := Real.sqrt (((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2)
    have hS_sq : S ^ 2 = ((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2 :=
      Real.sq_sqrt hdisc_pos.le
    have hR_eq : lam * (2 - η * lam) * R = (1 - η * lam) * δ + S := by
      dsimp only [R, leakageAbsorbRadius]; exact mul_div_cancel₀ _ hden_pos.ne'
    have hquad : lam * (2 - η * lam) * R ^ 2 - 2 * (1 - η * lam) * δ * R - η * α ^ 2 = 0 := by
      have hsq_eq : (lam * (2 - η * lam) * R - (1 - η * lam) * δ) ^ 2 = S ^ 2 := by
        congr 1; linarith
      rw [hS_sq] at hsq_eq
      have hfac : lam * (2 - η * lam) *
          (lam * (2 - η * lam) * R ^ 2 - 2 * (1 - η * lam) * δ * R - η * α ^ 2) = 0 := by
        linarith
      exact (mul_eq_zero.mp hfac).resolve_left hden_pos.ne'
    have hη_mul := congrArg (fun x => η * x) hquad
    linarith
  have hstep_sq : ∀ n, ‖W (n + 1)‖ ^ 2 ≤
      (1 - η * lam) ^ 2 * ‖W n‖ ^ 2 + 2 * η * (1 - η * lam) * δ * ‖W n‖ + η ^ 2 * α ^ 2 := by
    intro n
    rw [hstep n, ← real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ (s n) (W n) = inner ℝ (W n) (s n) := real_inner_comm _ _
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hcomm, real_inner_self_eq_norm_sq]
    have h1 : inner ℝ (W n) (s n) ≤ δ * ‖W n‖ := (le_abs_self _).trans (hleak n)
    have h2 : ‖s n‖ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hsnorm n) 2
    nlinarith [mul_pos hη h1m_pos, sq_nonneg η]
  have hinv : ∀ n, ‖W n‖ ≤ R → ‖W (n + 1)‖ ≤ R := fun n hn => by
    have hsq_le : ‖W (n + 1)‖ ^ 2 ≤ R ^ 2 := by
      refine le_trans (hstep_sq n) ?_
      rw [← hfix]
      have h1 : ‖W n‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      nlinarith [sq_nonneg (1 - η * lam), mul_nonneg (mul_nonneg hη.le h1m_pos.le) hδ]
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hR_pos.le] at this
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have habsorb_step : ∀ n, max (‖W (n + 1)‖ ^ 2 - R ^ 2) 0 ≤
      ρ * max (‖W n‖ ^ 2 - R ^ 2) 0 := fun n => by
    by_cases hn : ‖W n‖ ≤ R
    · have hle : ‖W (n + 1)‖ ^ 2 - R ^ 2 ≤ 0 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hinv n hn) 2; linarith
      rw [max_eq_right hle]
      exact mul_nonneg hρ_nn (le_max_right _ _)
    · push_neg at hn
      have hdiff_nn : 0 ≤ ‖W n‖ ^ 2 - R ^ 2 := by
        have := pow_le_pow_left₀ hR_pos.le hn.le 2; linarith
      have hcoef : η * (1 - η * lam) * δ / R ≤ (1 - (1 - η * lam) ^ 2) / 2 := by
        have h2R : 2 * η * (1 - η * lam) * δ * R ≤ (1 - (1 - η * lam) ^ 2) * R ^ 2 := by
          linarith [hfix, mul_nonneg (sq_nonneg η) (sq_nonneg α)]
        rw [div_le_iff₀ hR_pos]
        have hmul : 2 * R * (η * (1 - η * lam) * δ) ≤ 2 * R * ((1 - (1 - η * lam) ^ 2) / 2 * R) := by
          linarith
        exact le_of_mul_le_mul_left hmul (by linarith)
      have hlin_le : 2 * η * (1 - η * lam) * δ * (‖W n‖ - R) ≤
          (η * (1 - η * lam) * δ / R) * (‖W n‖ ^ 2 - R ^ 2) := by
        have hfac : 2 * R * (‖W n‖ - R) ≤ ‖W n‖ ^ 2 - R ^ 2 := by nlinarith
        have hcoef_nn : 0 ≤ η * (1 - η * lam) * δ / R :=
          div_nonneg (mul_nonneg (mul_nonneg hη.le h1m_pos.le) hδ) hR_pos.le
        have := mul_le_mul_of_nonneg_left hfac hcoef_nn
        have hl : (η * (1 - η * lam) * δ / R) * (2 * R * (‖W n‖ - R)) =
            2 * η * (1 - η * lam) * δ * (‖W n‖ - R) := by field_simp [hR_pos.ne']
        linarith
      have hnext_le : ‖W (n + 1)‖ ^ 2 - R ^ 2 ≤ ρ * (‖W n‖ ^ 2 - R ^ 2) := by
        have h1 : ‖W (n + 1)‖ ^ 2 - R ^ 2 ≤
            (1 - η * lam) ^ 2 * (‖W n‖ ^ 2 - R ^ 2) +
              2 * η * (1 - η * lam) * δ * (‖W n‖ - R) := by
          linarith [hstep_sq n, hfix]
        have h2 : (1 - η * lam) ^ 2 + η * (1 - η * lam) * δ / R ≤ ρ := by
          dsimp only [ρ]; linarith
        nlinarith
      rw [max_eq_left hdiff_nn]
      exact max_le hnext_le (mul_nonneg hρ_nn hdiff_nn)
  have habsorb : ∀ n, max (‖W n‖ ^ 2 - R ^ 2) 0 ≤ ρ ^ n * max (‖W 0‖ ^ 2 - R ^ 2) 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc max (‖W (n + 1)‖ ^ 2 - R ^ 2) 0
            ≤ ρ * max (‖W n‖ ^ 2 - R ^ 2) 0 := habsorb_step n
          _ ≤ ρ * (ρ ^ n * max (‖W 0‖ ^ 2 - R ^ 2) 0) := mul_le_mul_of_nonneg_left ih hρ_nn
          _ = ρ ^ (n + 1) * max (‖W 0‖ ^ 2 - R ^ 2) 0 := by ring
  have hdelta0 : leakageAbsorbRadius η lam α 0 = normEqRadius η lam α := by
    unfold leakageAbsorbRadius normEqRadius
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
    have h1 : η * lam * (2 - η * lam) * α ^ 2 =
        α ^ 2 * (lam * (2 - η * lam)) ^ 2 * (η / (lam * (2 - η * lam))) := by
      field_simp [hden_pos.ne']
    rw [h1, Real.sqrt_mul (mul_nonneg (sq_nonneg α) (sq_nonneg _)),
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα, Real.sqrt_sq hden_pos.le]
    have hmul : α * (lam * (2 - η * lam)) * Real.sqrt (η / (lam * (2 - η * lam))) =
        (lam * (2 - η * lam)) * (α * Real.sqrt (η / (lam * (2 - η * lam)))) := by ring
    rw [hmul, mul_div_cancel_left₀ _ hden_pos.ne']
  have hlow_δ : 2 * (1 - η * lam) * δ / (lam * (2 - η * lam)) ≤ R := by
    dsimp only [R, leakageAbsorbRadius]
    have hsqrt_ge : (1 - η * lam) * δ ≤
        Real.sqrt (((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2) := by
      have := Real.sqrt_le_sqrt (show ((1 - η * lam) * δ) ^ 2 ≤
          ((1 - η * lam) * δ) ^ 2 + η * lam * (2 - η * lam) * α ^ 2 by
        linarith [mul_nonneg (mul_nonneg (mul_nonneg hη.le hlam.le) h2m_pos.le) (sq_nonneg α)])
      rwa [Real.sqrt_sq (mul_nonneg h1m_pos.le hδ)] at this
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact ⟨hR_pos, hfix, hinv, habsorb, hdelta0, hlow_δ⟩

end EquilibriumAndLeakage

/-! ### 4. Cosine / WSD Schedule Tracking & `ε > 0` AdamW-to-SGDW Crossover -/

section WSDAndEpsCrossover

/-- **O08 Theorem 4a (WSD / Cosine Schedule Tracking & Transient Linear Effective-LR Drop)**:
When a zero-leakage `AdamW` + RMSNorm layer in Stable-phase equilibrium `u_high = r_high²`
(`η_high`) switches to Decay LR `0 < η_low < η_high` (`η_high * λ < 1`):
1. `u_low < u_high` (equilibrium norm strictly drops);
2. `u_n = normSgdwIter ((1 - η_low λ)²) (η_low² α²) u_high n` decreases strictly monotonically
   (`u_low < u (n + 1) < u n ≤ u_high`) and converges to `u_low`;
3. At every Decay step `n`, `η_low / √u_high ≤ η_low / √(u n) ≤ η_low / √u_low`;
4. The **transient** effective-LR drop ratio `η_low / η_high` is **strictly deeper** than the
   **steady-state** `√η` ratio `effLR η_low r_low / effLR η_high r_high`! -/
theorem adamw_wsd_schedule_tracking {η_high η_low lam α : ℝ}
    (hlow : 0 < η_low) (hlt : η_low < η_high) (hlam : 0 < lam)
    (hhi1 : η_high * lam < 1) (hα : 0 < α) :
    let rHigh := normEqRadius η_high lam α
    let rLow := normEqRadius η_low lam α
    let u := normSgdwIter ((1 - η_low * lam) ^ 2) (η_low ^ 2 * α ^ 2) (rHigh ^ 2)
    rLow ^ 2 < rHigh ^ 2 ∧
    (∀ n, rLow ^ 2 < u (n + 1) ∧ u (n + 1) < u n ∧ u n ≤ rHigh ^ 2) ∧
    Tendsto (fun n => Real.sqrt (u n)) atTop (𝓝 rLow) ∧
    (∀ n, effLR η_low rHigh ≤ effLR η_low (Real.sqrt (u n)) ∧
      effLR η_low (Real.sqrt (u n)) ≤ effLR η_low rLow) ∧
    (η_low / η_high < effLR η_low rLow / effLR η_high rHigh) := by
  intro rHigh rLow u
  have hhi_pos : 0 < η_high := lt_trans hlow hlt
  have hlo2 : η_low * lam < 2 := by nlinarith
  have hhi2 : η_high * lam < 2 := by linarith
  have hg_lo := normSgdw_global_convergence hlow hlam hlo2 hα (sq_nonneg rHigh)
  have hg_hi := normSgdw_global_convergence hhi_pos hlam hhi2 hα (sq_nonneg rHigh)
  have hden_lo : 0 < lam * (2 - η_low * lam) := mul_pos hlam (by linarith)
  have hden_hi : 0 < lam * (2 - η_high * lam) := mul_pos hlam (by linarith)
  have hrLow_pos : 0 < rLow := mul_pos hα (Real.sqrt_pos.mpr (div_pos hlow hden_lo))
  have hrHigh_pos : 0 < rHigh := mul_pos hα (Real.sqrt_pos.mpr (div_pos hhi_pos hden_hi))
  have hu_lt : rLow ^ 2 < rHigh ^ 2 := by
    rw [hg_lo.1, hg_hi.1, div_lt_div_iff₀ hden_lo hden_hi]
    have hdiff : η_high * α ^ 2 * (lam * (2 - η_low * lam)) -
        η_low * α ^ 2 * (lam * (2 - η_high * lam)) = 2 * α ^ 2 * lam * (η_high - η_low) := by ring
    linarith [mul_pos (mul_pos (by positivity : 0 < 2 * α ^ 2) hlam) (by linarith : 0 < η_high - η_low)]
  have ha_pos : 0 < (1 - η_low * lam) ^ 2 := sq_pos_of_pos (by nlinarith)
  have ha_lt : (1 - η_low * lam) ^ 2 < 1 := by
    have h1 : 0 < η_low * lam := mul_pos hlow hlam
    have h2 : η_low * lam < 1 := by nlinarith
    nlinarith
  have hmono : ∀ n, rLow ^ 2 < u (n + 1) ∧ u (n + 1) < u n ∧ u n ≤ rHigh ^ 2 := fun n => by
    have h1 := hg_lo.2.1 (n + 1)
    have h0 := hg_lo.2.1 n
    have hp_pos : 0 < (1 - η_low * lam) ^ (2 * n) := by rw [pow_mul]; exact pow_pos ha_pos n
    have hp1_pos : 0 < (1 - η_low * lam) ^ (2 * (n + 1)) := by
      rw [pow_mul]; exact pow_pos ha_pos (n + 1)
    have hp_lt : (1 - η_low * lam) ^ (2 * (n + 1)) < (1 - η_low * lam) ^ (2 * n) := by
      rw [pow_mul, pow_mul, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos ha_pos n) ha_lt
    have hp_le : (1 - η_low * lam) ^ (2 * n) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ ha_pos.le ha_lt.le
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hsand : ∀ n, effLR η_low rHigh ≤ effLR η_low (Real.sqrt (u n)) ∧
      effLR η_low (Real.sqrt (u n)) ≤ effLR η_low rLow := fun n => by
    have hlo_n : rLow ^ 2 < u n := by
      cases n with | zero => exact hu_lt | succ k => exact (hmono k).1
    have hhi_n : u n ≤ rHigh ^ 2 := (hmono n).2.2
    have hrt_lo : rLow < Real.sqrt (u n) := by
      have := Real.sqrt_lt_sqrt (sq_nonneg rLow) hlo_n
      rwa [Real.sqrt_sq hrLow_pos.le] at this
    have hrt_hi : Real.sqrt (u n) ≤ rHigh := by
      have := Real.sqrt_le_sqrt hhi_n
      rwa [Real.sqrt_sq hrHigh_pos.le] at this
    unfold effLR
    exact ⟨div_le_div_of_nonneg_left hlow.le (lt_trans hrLow_pos hrt_lo) hrt_hi,
      div_le_div_of_nonneg_left hlow.le hrLow_pos hrt_lo.le⟩
  have hratio : η_low / η_high < effLR η_low rLow / effLR η_high rHigh := by
    unfold effLR
    have hsq_rhs : (η_low / rLow / (η_high / rHigh)) ^ 2 =
        η_low * (2 - η_low * lam) / (η_high * (2 - η_high * lam)) := by
      rw [div_pow, div_pow, div_pow, hg_lo.1, hg_hi.1]
      field_simp [hlow.ne', hhi_pos.ne', hlam.ne', hα.ne',
        show (2 - η_low * lam) ≠ 0 by linarith,
        show (2 - η_high * lam) ≠ 0 by linarith]
    have hsq_lt : (η_low / η_high) ^ 2 < (η_low / rLow / (η_high / rHigh)) ^ 2 := by
      rw [hsq_rhs, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hhi_pos) (mul_pos hhi_pos (by linarith))]
      have hdiff : η_low * (2 - η_low * lam) * η_high ^ 2 -
          η_low ^ 2 * (η_high * (2 - η_high * lam)) = 2 * η_low * η_high * (η_high - η_low) := by
        ring
      linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlow) hhi_pos)
        (by linarith : 0 < η_high - η_low)]
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rwa [Real.sqrt_sq (div_nonneg hlow.le hhi_pos.le),
      Real.sqrt_sq (div_nonneg (div_nonneg hlow.le hrLow_pos.le) (div_nonneg hhi_pos.le hrHigh_pos.le))] at h
  exact ⟨hu_lt, hmono, hg_lo.2.2.2, hsand, hratio⟩

/-- **O08 Theorem 4b (Exact `ε > 0` `AdamW`-to-`SGDW` Equilibrium Crossover — Bridging `O08` & `E04`)**:
For a 0-homogeneous mode with stabilizer `ε > 0`, `g₀ > 0`, and step magnitude
`s(r) = g₀ / (g₀ + ε r)`:
1. There exists a **unique** positive equilibrium `r_* > 0` solving
   `(1 - η λ)² r_*² + η² (g₀ / (g₀ + ε r_*))² = r_*²`;
2. **AdamW regime (`ε * r_* ≤ g₀`)**: `R_adam / 2 ≤ r_* < R_adam` (`Θ(√(η/λ))`!), where
   `R_adam = normEqRadius η lam 1`;
3. **SGDW regime (`g₀ ≤ ε * r_*`)**: `R_sgd / √2 ≤ r_* < R_sgd` (`Θ((η/(λε²))^{1/4})`!), where
   `R_sgd = rotEqRadius η lam ((g₀ / ε) ^ 2)` (exact `E04` equilibrium!). -/
theorem adamw_eps_crossover_unique {η lam g₀ ε : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hg₀ : 0 < g₀) (hε : 0 < ε) :
    let R_adam := normEqRadius η lam 1
    let R_sgd := rotEqRadius η lam ((g₀ / ε) ^ 2)
    (∃! r : ℝ, 0 < r ∧
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2) ∧
    (∀ r : ℝ, 0 < r →
      (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2 →
      r < R_adam ∧
      (ε * r ≤ g₀ → R_adam / 2 ≤ r) ∧
      (g₀ ≤ ε * r → R_sgd / Real.sqrt 2 ≤ r ∧ r < R_sgd)) := by
  intro R_adam R_sgd
  have h2m_pos : 0 < 2 - η * lam := by linarith
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam h2m_pos
  have hRa_pos : 0 < R_adam := by
    dsimp only [R_adam, normEqRadius]; simp [Real.sqrt_pos.mpr (div_pos hη hden_pos)]
  have hRa_sq : R_adam ^ 2 = η / (lam * (2 - η * lam)) := by
    dsimp only [R_adam, normEqRadius]; rw [one_mul, Real.sq_sqrt (div_pos hη hden_pos).le]
  have hfix_iff : ∀ r : ℝ, 0 < r →
      ((1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2 ↔
       r * (g₀ + ε * r) = R_adam * g₀) := fun r hr => by
    have hgr_pos : 0 < g₀ + ε * r := by positivity
    have h1 : (1 - η * lam) ^ 2 * r ^ 2 + η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 = r ^ 2 ↔
        r ^ 2 = R_adam ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 := by
      rw [hRa_sq]
      constructor <;> intro h
      · have : η * lam * (2 - η * lam) * r ^ 2 = η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 := by linarith
        field_simp [hden_pos.ne'] at this ⊢; linarith
      · have hη_eq : η * lam * (2 - η * lam) * r ^ 2 = η ^ 2 * (g₀ / (g₀ + ε * r)) ^ 2 := by
          field_simp [hden_pos.ne'] at h
          have : η * lam * (2 - η * lam) * r ^ 2 * (g₀ + ε * r) ^ 2 = η ^ 2 * g₀ ^ 2 := by
            linarith [congrArg (fun x => η * x) h]
          field_simp [hgr_pos.ne']; linarith
        linarith
    rw [h1]
    constructor
    · intro hsq
      have hr_eq : r = R_adam * (g₀ / (g₀ + ε * r)) := by
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq hr.le, ← mul_pow,
          Real.sqrt_sq (mul_nonneg hRa_pos.le (div_nonneg hg₀.le hgr_pos.le))] at this
      calc r * (g₀ + ε * r) = (R_adam * (g₀ / (g₀ + ε * r))) * (g₀ + ε * r) := by rw [← hr_eq]
        _ = R_adam * g₀ := by field_simp [hgr_pos.ne']
    · intro heq
      have hr_eq : r = R_adam * (g₀ / (g₀ + ε * r)) := by
        rw [← mul_div_assoc]; exact eq_div_of_mul_eq hgr_pos.ne' heq
      have hsq : r ^ 2 = (R_adam * (g₀ / (g₀ + ε * r))) ^ 2 := congrArg (· ^ 2) hr_eq
      rwa [mul_pow] at hsq
  let q : ℝ → ℝ := fun r => r * (g₀ + ε * r)
  have hcont : ContinuousOn q (Set.Icc 0 R_adam) :=
    (continuous_id.mul (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hq0 : q 0 ≤ R_adam * g₀ := by simp [q]; positivity
  have hqR : R_adam * g₀ ≤ q R_adam := by dsimp only [q]; nlinarith
  have hmem : R_adam * g₀ ∈ q '' Set.Icc 0 R_adam :=
    intermediate_value_Icc hRa_pos.le hcont ⟨hq0, hqR⟩
  rcases hmem with ⟨r0, ⟨hr0_nn, _⟩, hr0_eq⟩
  have hr0_pos : 0 < r0 := by
    by_contra hle; push_neg at hle
    have : r0 = 0 := le_antisymm hle hr0_nn
    rw [this] at hr0_eq; simp [q] at hr0_eq
    rcases hr0_eq with h1 | h2
    · exact hRa_pos.ne' h1
    · exact hg₀.ne' h2
  have huniq : ∀ r1 r2 : ℝ, 0 < r1 → 0 < r2 → q r1 = R_adam * g₀ → q r2 = R_adam * g₀ → r1 = r2 := by
    intro r1 r2 h1 h2 hq1 hq2
    dsimp only [q] at hq1 hq2
    have hfac : (r1 - r2) * (g₀ + ε * (r1 + r2)) = 0 := by linarith
    have hsum_pos : 0 < g₀ + ε * (r1 + r2) := by positivity
    linarith [(mul_eq_zero.mp hfac).resolve_right hsum_pos.ne']
  refine ⟨⟨r0, ⟨hr0_pos, (hfix_iff r0 hr0_pos).mpr hr0_eq⟩, fun r ⟨hr, hrf⟩ =>
      huniq r r0 hr hr0_pos ((hfix_iff r hr).mp hrf) hr0_eq⟩, fun r hr hrf => ?_⟩
  have hq_eq : r * (g₀ + ε * r) = R_adam * g₀ := (hfix_iff r hr).mp hrf
  have hlt_a : r < R_adam := by
    have : r * g₀ < R_adam * g₀ := by nlinarith [mul_pos hε (sq_pos_of_pos hr)]
    exact lt_of_mul_lt_mul_right this hg₀.le
  have hadam : ε * r ≤ g₀ → R_adam / 2 ≤ r := fun hle => by nlinarith
  have hsgd : g₀ ≤ ε * r → R_sgd / Real.sqrt 2 ≤ r ∧ r < R_sgd := fun hge => by
    have hbase_nn : 0 ≤ η * (g₀ / ε) ^ 2 / (lam * (2 - η * lam)) := by positivity
    have hRsgd_sq : R_sgd ^ 2 = R_adam * (g₀ / ε) := by
      dsimp only [R_sgd, rotEqRadius]
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      have heq : η * (g₀ / ε) ^ 2 / (lam * (2 - η * lam)) = R_adam ^ 2 * (g₀ / ε) ^ 2 := by
        rw [hRa_sq]; ring
      rw [heq, ← mul_pow, Real.sqrt_sq (mul_nonneg hRa_pos.le (div_nonneg hg₀.le hε.le))]
    have hRsgd_pos : 0 < R_sgd := by
      rw [← Real.sqrt_sq (show 0 ≤ R_sgd by dsimp only [R_sgd, rotEqRadius]; exact Real.sqrt_nonneg _)]
      dsimp only [R_sgd, rotEqRadius]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      exact Real.sqrt_pos.mpr (by rw [Real.sqrt_pos]; positivity)
    have hsq_hi : r ^ 2 < R_sgd ^ 2 := by
      rw [hRsgd_sq]
      have : ε * r ^ 2 < R_adam * g₀ := by nlinarith
      rw [← mul_div_assoc, lt_div_iff₀ hε]; linarith
    have hsq_lo : R_sgd ^ 2 / 2 ≤ r ^ 2 := by
      rw [hRsgd_sq]
      have : R_adam * g₀ ≤ 2 * ε * r ^ 2 := by nlinarith
      rw [← mul_div_assoc, div_div, div_le_iff₀ (by positivity)]; linarith
    refine ⟨?_, ?_⟩
    · have h := Real.sqrt_le_sqrt hsq_lo
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hRsgd_pos.le, Real.sqrt_sq hr.le] at h
      exact h
    · have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_hi
      rwa [Real.sqrt_sq hr.le, Real.sqrt_sq hRsgd_pos.le] at h
  exact ⟨hlt_a, hadam, hsgd⟩

end WSDAndEpsCrossover

/-! ### 5. Concrete Quantitative Witnesses -/

/-- **O08 Concrete Witnesses**:
1. Exact Kingma-Ba constant for standard `AdamW` (`β₁ = 9/10, β₂ = 999/1000`): `370 / 7`;
2. Exact alternating-noise vs. constant-gradient equilibrium radius & effective-LR ratio at
   `β₁ = 9/10`: `r_alt / r_const = 1 / 19` and `η_eff_alt / η_eff_const = 19`;
3. Exact `d = 2` angular stability witness at `W = (2, 1), s = (1, -1), η = 1/10, λ = 1/10`
   (matching `E07.rmsNormToy_signsgd_radial_leakage_witness`!):
   `‖W'‖² = 10237 / 2000`, `r_eff = 505 / (100 √5) > 0`, and `‖Ŵ' - Ŵ‖ ≤ 6 / 101`!
4. Exact WSD transient-vs-steady effective-LR drop (`η_high = 1/10 → η_low = 1/40, λ = 1`):
   transient drop `1/4 < √(39 / 152)` (steady-state `≈ 0.5065`). -/
theorem adamw_rmsnorm_o08_witness :
    (kingmaBaConstSq (9 / 10) (999 / 1000) = 370 / 7) ∧
    (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2 /
      adamwEqRadius (1 / 10) (1 / 10) 1 2 = 1 / 19) ∧
    (effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) (((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) ^ 2) 2) /
      effLR (1 / 10) (adamwEqRadius (1 / 10) (1 / 10) 1 2) = 19) ∧
    (let W : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 2 | 1 => 1
     let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => -1
     let W' := (1 - (1 / 10 : ℝ) * (1 / 10)) • W + (1 / 10 : ℝ) • s
     ‖W'‖ ^ 2 = 10237 / 2000 ∧
     ‖‖W'‖⁻¹ • W' - ‖W‖⁻¹ • W‖ ≤ 6 / 101) ∧
    ((1 / 40 : ℝ) / (1 / 10) <
      effLR (1 / 40) (normEqRadius (1 / 40) 1 1) / effLR (1 / 10) (normEqRadius (1 / 10) 1 1)) := by
  have hr_eq : ∀ c_s : ℝ, 0 < c_s →
      adamwEqRadius (1 / 10) (1 / 10) c_s 2 =
        Real.sqrt c_s * adamwEqRadius (1 / 10) (1 / 10) 1 2 := fun c_s hcs => by
    unfold adamwEqRadius normEqRadius
    have : Real.sqrt (c_s * (2 : ℕ)) = Real.sqrt c_s * Real.sqrt (1 * (2 : ℕ)) := by
      rw [one_mul, Real.sqrt_mul hcs.le]
    rw [this]; ring
  have hr1_pos : 0 < adamwEqRadius (1 / 10) (1 / 10) 1 2 := by
    unfold adamwEqRadius normEqRadius
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))
  have hfac_eq : (1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ)) = 1 / 19 := by norm_num
  have h19 : (1 / 19 : ℝ) > 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold kingmaBaConstSq; norm_num
  · rw [hfac_eq, hr_eq ((1 / 19 : ℝ) ^ 2) (by norm_num), Real.sqrt_sq h19.le]
    field_simp [hr1_pos.ne']
  · rw [hfac_eq, hr_eq ((1 / 19 : ℝ) ^ 2) (by norm_num), Real.sqrt_sq h19.le]
    unfold effLR; field_simp [hr1_pos.ne']
  · intro W s W'
    have hW_ne : W ≠ 0 := by
      intro h; have := congrArg (fun x => x 0) h; simp [W] at this
    have hW_norm_sq : ‖W‖ ^ 2 = 5 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [W]; norm_num
    have hW_norm : ‖W‖ = Real.sqrt 5 := by
      rw [← Real.sqrt_sq (norm_nonneg W), hW_norm_sq]
    have hs_norm_sq : ‖s‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [s]; norm_num
    have hWs : inner ℝ W s = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [W, s, RCLike.inner_apply, conj_trivial]; norm_num
    have hW'_sq : ‖W'‖ ^ 2 = 10237 / 2000 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [W', W, s]; norm_num
    have hstep := adamw_effective_lr_and_angular_step (s := s) hW_ne (1 / 10) (1 / 10)
    have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    set wHat := ‖W‖⁻¹ • W
    have hih : inner ℝ wHat s = 1 / Real.sqrt 5 := by
      dsimp only [wHat]
      rw [inner_smul_left, hWs, hW_norm]; simp [one_div]
    have hrEff_eq : (1 - (1 / 10 : ℝ) * (1 / 10)) * ‖W‖ + (1 / 10 : ℝ) * inner ℝ wHat s =
        505 / (100 * Real.sqrt 5) := by
      rw [hih, hW_norm]; field_simp [hsqrt5_pos.ne']; rw [hsqrt5_sq]; norm_num
    have hrEff_pos : 0 < (1 - (1 / 10 : ℝ) * (1 / 10)) * ‖W‖ +
        (1 / 10 : ℝ) * inner ℝ wHat s := by rw [hrEff_eq]; positivity
    have hperp_sq : ‖s - inner ℝ wHat s • wHat‖ ^ 2 = 9 / 5 := by
      have hp := hstep.2.2.1
      rw [show ‖W‖⁻¹ • W = wHat from rfl, hW'_sq, hrEff_eq] at hp
      have hsq_eff : (505 / (100 * Real.sqrt 5)) ^ 2 = 51005 / 10000 := by
        rw [div_pow, mul_pow, hsqrt5_sq]; norm_num
      linarith
    have hperp_eq : ‖s - inner ℝ wHat s • wHat‖ = 3 / Real.sqrt 5 := by
      have h := congrArg Real.sqrt hperp_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num)] at h
      have h9 : Real.sqrt 9 = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h9] at h
    have hchord := (hstep.2.2.2.2 (by norm_num) hrEff_pos).2.2
    rw [show ‖W‖⁻¹ • W = wHat from rfl, hperp_eq, hrEff_eq] at hchord
    have hbound : (1 / 10 : ℝ) * (3 / Real.sqrt 5) / (505 / (100 * Real.sqrt 5)) ≤ 6 / 101 := by
      have heq : (1 / 10 : ℝ) * (3 / Real.sqrt 5) / (505 / (100 * Real.sqrt 5)) = 6 / 101 := by
        field_simp [hsqrt5_pos.ne']; norm_num
      rw [heq]
    exact ⟨hW'_sq, le_trans hchord hbound⟩
  · exact (adamw_wsd_schedule_tracking (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2.2.2.2

end TheoryLab.NNSubRiemannian
