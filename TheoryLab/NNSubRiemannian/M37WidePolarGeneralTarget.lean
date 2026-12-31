import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe

/-!
# M37 Full-Target Generalization (`M37WidePolarGeneralTarget.lean` | Reuses Immutable ID `M37`):
# General `1 ≤ m < n` Wide-Matrix & `1 ≤ n ≤ m` Tall/Square-Matrix
# `stdGaussMeasure` `FULL_TARGET` Theorem (`P01` / `M-1`)

Upgrades `M37`'s end-to-end Gaussian law instantiation from the `1 × 2` concrete witness
(`M37WidePolarGaussianLaw.gaussian_wide_1x2_end_to_end_witness`) to **arbitrary matrix shapes**
with **no** abstract `f, g` monotonicity or polar-derivative assumptions:

1. **Canonical Full-Rank Polar Operators (`widePolarOp`, `tallPolarOp`) & Exact Projector Algebra**:
   - Reuses `O46WidePolarMatrixAe.polarMat`, `measurable_polarMat`, `isRectPolar_polarMat`,
     `isSPD_gram`, `isSPD_inv`, `spdSqrt_spec`, and `hasFDerivAt_matInv_comp`.
   - Proves `gram_det_ne_zero_iff_scale`: for every orthogonal `Q ∈ O(n)`, positive spectrum `c > 0`,
     and every `a : ℝ`, `((M * S_a) * (M * S_a)ᵀ).det ≠ 0 ↔ (M * Mᵀ).det ≠ 0` (a single
     `a`-independent full-measure set `Ω_full` under `stdGaussMeasure`).

2. **General Wide-Matrix `FULL_TARGET` (`m37_wide_gaussian_full_target`)**:
   For **every** `1 ≤ m < n`, **every** orthogonal `Q ∈ O(n)`, **every** positive non-scalar spectrum
   `c : Fin n → ℝ` (`∃ i₀ j₀, c i₀ ≠ c j₀`), and **every** `b < 1 / 2`:
   - Exact Bayesian posterior `μ[X_{ij} | σ(N_{B,τ})] =ᵐ α(B, τ) N_{B,τ,ij}`;
   - Exact expected post-step risk equals `M37.oneStepRisk (m * n) B τ h fIndepWide gIndepWide a`
     with genuinely `B, τ`-independent `(fIndepWide, gIndepWide)` for the exact `IsRectPolar` factor;
   - `∀ a, 0 < fIndepWide a ∧ fIndepWide a ≤ fIndepWide b` and `HasDerivAt fIndepWide 0 b`
     (discharged via `O45.asymmetric_polar_kantorovich_alignment` +
     `M37.polar_alignment_kantorovich_zero_deriv_at_matched`);
   - `∀ a, 0 < gIndepWide a`, `∀ a, HasDerivAt gIndepWide (gDerivWide a) a ∧ gDerivWide a < 0`,
     and `StrictAnti gIndepWide` (discharged via `hasFDerivAt_matInv_comp`,
     `M37.rowspace_projector_hasDerivAt`, `M37.wide_projector_curvature_cost_hasDerivAt`,
     `M37.wide_projector_curvature_cost_deriv_uniform_bound`, dominated convergence with constant
     envelope `m * osc_m * osc_l`, and `M37GaussianLaw.wide_noisyGrad_as_eigenspace_mixing`);
   - Strict overshooting `a* > b` for every `B > 0, h > 0` (`∀ a₁ ≤ b, ∃ a₂ > b, R_B(a₂, h) < R_B(a₁, h)`,
     and every minimizer on `[0, 1]` lies strictly in `(b, 1]` for `b ∈ [0, 1)`);
   - Unconditional fixed-step batch comparative statics (`0 < B₁ < B₂ ⇒ f(a₁) ≤ f(a₂), g(a₁) ≤ g(a₂), a₂ ≤ a₁`)
     using `StrictAnti gIndepWide` (no unproved `StrictAntiOn f` hypothesis needed!);
   - Exact LR-optimized batch-size no-go theorem (`arg min_a inf_{h > 0} R_B(a, h)` is independent of `B`).

3. **General Tall/Square-Matrix `FULL_TARGET` (`m37_tall_square_gaussian_full_target`)**:
   For **every** `1 ≤ n ≤ m`, **every** orthogonal `Q ∈ O(n)`, **every** positive non-scalar spectrum
   `c > 0`, and **every** `b : ℝ`:
   - `gIndepTall a = ∑ j, c j ^ (1 - 2 * b)` is strictly constant in `a`;
   - `fIndepTall a < fIndepTall b` strictly for every `a ≠ b` (via SPD von Neumann equality case +
     a.s. nonzero `(Qᵀ A_bᵀ A_b Q)_{i₀, j₀}`);
   - `a = b` is the **unique global minimizer** of `R_B(·, h)` on all of `ℝ` for every `B > 0, τ, h > 0`.

Motivated by: `P01` (`arXiv:2612.47176v1`).
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe
open TheoryLab.NNSubRiemannian.M37WidePolarRisk
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.Support.AnalyticNullity

namespace TheoryLab.NNSubRiemannian.M37WidePolarGeneral

/-! ### 1. Scaling Matrix, Canonical Polar Operators & Projector Algebra -/

/-- Symmetric power-scaled covariance factor `Q diag(c^t) Qᵀ`. -/
noncomputable def scaleMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  orthDiag Q (fun j => c j ^ t)

lemma scaleMat_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (t : ℝ) :
    (scaleMat Q c t)ᵀ = scaleMat Q c t :=
  orthDiag_transpose Q _

lemma scaleMat_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) (t₁ t₂ : ℝ) :
    scaleMat Q c t₁ * scaleMat Q c t₂ = scaleMat Q c (t₁ + t₂) := by
  unfold scaleMat
  rw [orthDiag_mul hQ2]
  congr 1; funext j
  exact (Real.rpow_add (hc j) t₁ t₂).symm

lemma scaleMat_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ1 : Q * Qᵀ = 1)
    (c : Fin n → ℝ) :
    scaleMat Q c 0 = 1 := by
  unfold scaleMat orthDiag
  simp [hQ1]

lemma scaleMat_mulVec_eq_zero_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) (t : ℝ) (v : Fin n → ℝ) :
    (scaleMat Q c t).mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have hinv : scaleMat Q c (-t) * scaleMat Q c t = 1 := by
      rw [scaleMat_mul hQ2 hc, neg_add_cancel, scaleMat_zero hQ1]
    calc v = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (scaleMat Q c (-t) * scaleMat Q c t).mulVec v := by rw [hinv]
      _ = (scaleMat Q c (-t)).mulVec ((scaleMat Q c t).mulVec v) := (Matrix.mulVec_mulVec v _ _).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  · intro hv; rw [hv, Matrix.mulVec_zero]

private lemma gram_det_ne_zero_iff_transpose_mulVec {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) :
    (U * Uᵀ).det ≠ 0 ↔ ∀ v : Fin m → ℝ, Uᵀ.mulVec v = 0 → v = 0 := by
  constructor
  · intro hdet v hv
    have hspd : IsSPD (U * Uᵀ) := isSPD_gram hdet
    by_contra hne
    have hpos := hspd.2 v hne
    have hq : dotProduct v ((U * Uᵀ).mulVec v) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]
    linarith
  · intro hinj
    have hspd : IsSPD (U * Uᵀ) := ⟨by simp [Matrix.transpose_mul], fun v hv => by
      have hw : Uᵀ.mulVec v ≠ 0 := fun h0 => hv (hinj v h0)
      have hq : dotProduct v ((U * Uᵀ).mulVec v) = dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) := by
        rw [← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        calc ∑ i : Fin m, v i * ∑ j : Fin n, U i j * ∑ k : Fin m, U k j * v k
            = ∑ i : Fin m, ∑ j : Fin n, v i * U i j * ∑ k : Fin m, U k j * v k :=
                Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, ∑ i : Fin m, v i * U i j * ∑ k : Fin m, U k j * v k := Finset.sum_comm
          _ = ∑ j : Fin n, (∑ i : Fin m, U i j * v i) * (∑ k : Fin m, U k j * v k) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hq]
      obtain ⟨j, hj⟩ : ∃ j, Uᵀ.mulVec v j ≠ 0 := by
        by_contra h; push_neg at h; exact hw (funext h)
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
        ⟨j, Finset.mem_univ _, mul_self_pos.mpr hj⟩⟩
    intro h0
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr h0 with ⟨v, hv, hmv⟩
    have hpos := hspd.2 v hv
    rw [hmv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- For every orthogonal `Q`, positive `c`, and `a : ℝ`, right scaling by `C^{1/2 - a}` preserves
full row rank identically. -/
lemma gram_det_ne_zero_iff_scale {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) (a : ℝ) :
    let A := U * scaleMat Q c (1 / 2 - a)
    (A * Aᵀ).det ≠ 0 ↔ (U * Uᵀ).det ≠ 0 := by
  intro A
  rw [gram_det_ne_zero_iff_transpose_mulVec, gram_det_ne_zero_iff_transpose_mulVec]
  have hAT : ∀ v : Fin m → ℝ, Aᵀ.mulVec v = (scaleMat Q c (1 / 2 - a)).mulVec (Uᵀ.mulVec v) := fun v => by
    dsimp only [A]
    rw [Matrix.transpose_mul, scaleMat_transpose, Matrix.mulVec_mulVec]
  simp_rw [hAT, scaleMat_mulVec_eq_zero_iff hQ1 hQ2 hc]

/-- Canonical wide-matrix polar factor `polar(M * C^{1/2 - a})` (zero on volume-zero singular set). -/
noncomputable def widePolarOp {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))))

/-- Canonical row-space orthogonal projector `Aᵀ (A Aᵀ)⁻¹ A` for `A = M * C^{1/2 - a}`. -/
noncomputable def wideProjOp {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
  Aᵀ * (A * Aᵀ)⁻¹ * A

lemma widePolarOp_measurable {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ) :
    ∀ i j, Measurable (fun M : Fin m → Fin n → ℝ => widePolarOp Q c a M i j) := by
  have hmul_m : Measurable (fun M : Fin m → Fin n → ℝ => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    change Measurable fun M : Fin m → Fin n → ℝ =>
      ∑ l : Fin n, M i l * scaleMat Q c (1 / 2 - a) l j
    exact Finset.measurable_sum _ fun l _ =>
      ((measurable_pi_apply l).comp (measurable_pi_apply i)).mul measurable_const
  have hp_m := (measurable_polarMat m n).comp hmul_m
  intro i j
  exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hp_m)

lemma widePolarOp_specLe {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ) :
    SpecLe (widePolarOp Q c a M) 1 := by
  unfold widePolarOp
  set U : Mat m n := O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))
  by_cases hU : U ∈ fullRankSet m n
  · exact (isRectPolar_polarMat hU).spec_le_one
  · have hp0 : O46WidePolarMatrixAe.toMat (polarMat U) = 0 := by
      unfold polarMat; dsimp only
      have hU' : ¬(O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 := hU
      rw [if_neg hU']; rfl
    rw [hp0]
    exact ⟨by norm_num, fun v => by simp [dotProduct, Matrix.zero_mulVec]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _⟩

lemma wideProjOp_measurable {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ) :
    ∀ i j, Measurable (fun M : Fin m → Fin n → ℝ => wideProjOp Q c a M i j) := by
  have hA_m : ∀ r s, Measurable (fun M : Fin m → Fin n → ℝ => (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)) r s) :=
    fun r s => by
      simp only [Matrix.mul_apply, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
      exact Finset.measurable_sum _ fun l _ =>
        ((measurable_pi_apply l).comp (measurable_pi_apply r)).mul measurable_const
  have hG_m : ∀ r s, Measurable (fun M : Fin m → Fin n → ℝ =>
      let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
      (A * Aᵀ) r s) := fun r s => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun l _ => (hA_m r l).mul (hA_m s l)
  have hG_mat_m : Measurable (fun M : Fin m → Fin n → ℝ =>
      fun r s => (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a) *
        (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ) r s) :=
    measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun s => hG_m r s
  have hdet_c : Continuous (fun G : Fin m → Fin m → ℝ => (Matrix.of G).det) :=
    continuous_id.matrix_det.comp (continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp (continuous_apply i))
  have hdet_m : Measurable (fun M : Fin m → Fin n → ℝ =>
      let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
      (A * Aᵀ).det) := hdet_c.measurable.comp hG_mat_m
  have hadj_m : ∀ r s, Measurable (fun M : Fin m → Fin n → ℝ =>
      let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
      (A * Aᵀ).adjugate r s) := fun r s => by
    have hc_adj : Continuous (fun G : Fin m → Fin m → ℝ => (Matrix.of G).adjugate r s) := by
      have hupd : Continuous (fun G : Fin m → Fin m → ℝ =>
          (Matrix.of G).updateRow s (Pi.single r 1)) :=
        continuous_pi fun i => continuous_pi fun j => by
          by_cases his : i = s
          · simp only [Matrix.updateRow_apply, his, ↓reduceIte]
            exact continuous_const
          · simp only [Matrix.updateRow_apply, his, ↓reduceIte, Matrix.of_apply]
            exact (continuous_apply j).comp (continuous_apply i)
      simpa only [Matrix.adjugate_apply] using continuous_id.matrix_det.comp hupd
    exact hc_adj.measurable.comp hG_mat_m
  have hGinv_m : ∀ r s, Measurable (fun M : Fin m → Fin n → ℝ =>
      let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
      (A * Aᵀ)⁻¹ r s) := fun r s => by
    have heq : (fun M : Fin m → Fin n → ℝ =>
        (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a) * (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ)⁻¹ r s) =
      fun M => (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a) * (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ).det⁻¹ *
        (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a) * (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ).adjugate r s := by
      funext M
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [heq]
    exact (hdet_m.inv).mul (hadj_m r s)
  intro i j
  simp only [wideProjOp, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun s _ =>
    (Finset.measurable_sum _ fun r _ => (hA_m r i).mul (hGinv_m r s)).mul (hA_m s j)

lemma widePolarOp_transpose_mul_self {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ)
    (hdet : let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a); (A * Aᵀ).det ≠ 0) :
    (widePolarOp Q c a M)ᵀ * widePolarOp Q c a M = wideProjOp Q c a M := by
  set A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
  set G := A * Aᵀ
  have hG_spd : IsSPD G := isSPD_gram hdet
  have hsp := spdSqrt_spec hG_spd
  have hdetX : (spdSqrt G).det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hsp.2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hdet h.symm
  have hXinv_sym : (spdSqrt G)⁻¹ᵀ = (spdSqrt G)⁻¹ := (isSPD_inv hsp.1).1
  have hXinv_sq : (spdSqrt G)⁻¹ * (spdSqrt G)⁻¹ = G⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    have hmul : G = spdSqrt G * spdSqrt G := hsp.2.symm
    generalize spdSqrt G = X at hdetX hmul ⊢
    calc G * (X⁻¹ * X⁻¹)
        = (X * X) * (X⁻¹ * X⁻¹) := by rw [hmul]
      _ = X * (X * (X⁻¹ * X⁻¹)) := by rw [Matrix.mul_assoc]
      _ = X * ((X * X⁻¹) * X⁻¹) := by rw [← Matrix.mul_assoc X X⁻¹ X⁻¹]
      _ = X * (1 * X⁻¹) := by rw [Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hdetX)]
      _ = X * X⁻¹ := by rw [Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv X (isUnit_iff_ne_zero.mpr hdetX)
  have hP_eq : widePolarOp Q c a M = (spdSqrt G)⁻¹ * A := by
    unfold widePolarOp polarMat
    change O46WidePolarMatrixAe.toMat (if (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A) * (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A))ᵀ).det ≠ 0 then
      O46WidePolarMatrixAe.ofMat ((spdSqrt (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A) * (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A)) else 0) = _
    simp only [O46WidePolarMatrixAe.toMat_ofMat]
    rw [if_pos hdet, O46WidePolarMatrixAe.toMat_ofMat]
  rw [hP_eq, Matrix.transpose_mul, hXinv_sym]
  unfold wideProjOp
  dsimp only [A, G] at *
  calc Aᵀ * (spdSqrt G)⁻¹ * ((spdSqrt G)⁻¹ * A)
      = Aᵀ * ((spdSqrt G)⁻¹ * (spdSqrt G)⁻¹) * A := by simp only [Matrix.mul_assoc]
    _ = Aᵀ * G⁻¹ * A := by rw [hXinv_sq]

lemma wideProjOp_props {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hdet : let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a); (A * Aᵀ).det ≠ 0) :
    let Proj := wideProjOp Q c a M
    Projᵀ = Proj ∧ Proj * Proj = Proj ∧ Matrix.trace Proj = (m : ℝ) ∧
    Matrix.trace (Qᵀ * Proj * Q) = (m : ℝ) := by
  intro Proj
  set A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
  set G := A * Aᵀ
  have hG_inv_l : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hG_inv_sym : G⁻¹ᵀ = G⁻¹ := (isSPD_inv (isSPD_gram hdet)).1
  have hsym : Projᵀ = Proj := by
    calc (Aᵀ * G⁻¹ * A)ᵀ
        = Aᵀ * (Aᵀ * G⁻¹)ᵀ := Matrix.transpose_mul (Aᵀ * G⁻¹) A
      _ = Aᵀ * (G⁻¹ᵀ * Aᵀᵀ) := by rw [Matrix.transpose_mul Aᵀ G⁻¹]
      _ = Aᵀ * G⁻¹ * A := by rw [hG_inv_sym, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  have hidem : Proj * Proj = Proj := by
    dsimp only [Proj, wideProjOp]
    calc Aᵀ * G⁻¹ * A * (Aᵀ * G⁻¹ * A)
        = Aᵀ * (G⁻¹ * (A * Aᵀ)) * G⁻¹ * A := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * G⁻¹ * A := by rw [show A * Aᵀ = G from rfl, hG_inv_l, Matrix.mul_one]
  have htr : Matrix.trace Proj = (m : ℝ) := by
    dsimp only [Proj, wideProjOp]
    calc Matrix.trace (Aᵀ * G⁻¹ * A)
        = Matrix.trace (A * (Aᵀ * G⁻¹)) := Matrix.trace_mul_comm _ A
      _ = Matrix.trace ((A * Aᵀ) * G⁻¹) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (1 : Matrix (Fin m) (Fin m) ℝ) := by
            rw [show A * Aᵀ = G from rfl, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
      _ = (m : ℝ) := by simp [Matrix.trace]
  have htrQ : Matrix.trace (Qᵀ * Proj * Q) = (m : ℝ) := by
    calc Matrix.trace (Qᵀ * Proj * Q)
        = Matrix.trace (Q * (Qᵀ * Proj)) := Matrix.trace_mul_comm _ Q
      _ = Matrix.trace ((Q * Qᵀ) * Proj) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace Proj := by rw [hQ1, Matrix.one_mul]
      _ = (m : ℝ) := htr
  exact ⟨hsym, hidem, htr, htrQ⟩

lemma frobNorm_widePolarOp_R_sq_eq_trace {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ)
    (M : Fin m → Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hdet : let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a); (A * Aᵀ).det ≠ 0) :
    frobNorm (widePolarOp Q c a M * scaleMat Q c (1 / 2 - b)) ^ 2 =
      Matrix.trace (orthDiag Q (fun j => c j ^ (1 - 2 * b)) * wideProjOp Q c a M) := by
  set P := widePolarOp Q c a M
  set R := scaleMat Q c (1 / 2 - b)
  have hRR : R * R = orthDiag Q (fun j => c j ^ (1 - 2 * b)) := by
    dsimp only [R]; rw [scaleMat_mul hQ2 hc]; unfold scaleMat
    congr 1; funext j; congr 1; ring
  have hPT : (P * R)ᵀ * (P * R) = R * (Pᵀ * P) * R := by
    have hRT : Rᵀ = R := by dsimp only [R]; exact scaleMat_transpose Q c (1 / 2 - b)
    rw [Matrix.transpose_mul, hRT]; simp only [Matrix.mul_assoc]
  have hfn : frobNorm (P * R) ^ 2 = Matrix.trace ((P * R)ᵀ * (P * R)) := by
    unfold frobNorm frobInner
    exact Real.sq_sqrt (by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  rw [hfn, hPT, Matrix.trace_mul_comm (R * (Pᵀ * P)) R, ← Matrix.mul_assoc, hRR]
  rw [widePolarOp_transpose_mul_self Q c a M hdet]

/-! ### 2. `B, τ`-Independent Observables, Kantorovich Alignment & `f'(b) = 0` -/

/-- `B, τ`-independent alignment observable `f(a) = 𝔼[⟨X, P_a(X) R_b⟩_F]` under `stdGaussMeasure`. -/
noncomputable def fIndepWide {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, frobInner (gaussX z) (widePolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b))
    ∂(stdGaussMeasure (m * n + m * n))

/-- `B, τ`-independent curvature-cost observable `g(a) = 𝔼[‖P_a(X) R_b‖_F²]` under `stdGaussMeasure`. -/
noncomputable def gIndepWide {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, frobNorm (widePolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) ^ 2
    ∂(stdGaussMeasure (m * n + m * n))

/-- `B, τ`-independent pointwise derivative integral `g'(a)` for `1 ≤ m < n`. -/
noncomputable def gDerivWide {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, -∑ i : Fin n, ∑ j : Fin n,
    (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
    (Real.log (c i) - Real.log (c j)) *
    (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i j ^ 2
    ∂(stdGaussMeasure (m * n + m * n))

private lemma measurable_gaussX_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable (fun z : Fin (m * n + m * n) → ℝ => gaussX z i j) := by
  change Measurable fun z : Fin (m * n + m * n) → ℝ => 1 * z (eIdx (N := n) i j)
  exact measurable_const.mul (measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j))

private lemma measurable_gaussX_fun {m n : ℕ} :
    Measurable (fun z : Fin (m * n + m * n) → ℝ => fun i j => gaussX z i j) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_gaussX_entry i j

private lemma specLe_one_mul_entry_le {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : SpecLe P 1) (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |(P * R) i j| ≤ ∑ l : Fin n, ∑ j' : Fin n, |R l j'| := by
  have hPe : ∀ l : Fin n, |P i l| ≤ 1 := fun l => by
    have hq := hP.2 (Pi.single l 1)
    have h1 : dotProduct (P.mulVec (Pi.single l 1)) (P.mulVec (Pi.single l 1)) =
        ∑ r : Fin m, P r l ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, sq]
    have h2 : dotProduct (Pi.single l (1 : ℝ)) (Pi.single l 1) = 1 := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, h2, one_pow, one_mul] at hq
    have hsq : P i l ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (fun r _ => sq_nonneg (P r l)) (Finset.mem_univ i)) hq
    exact abs_le_of_sq_le_sq (by simpa using hsq) (by norm_num)
  calc |(P * R) i j|
      = |∑ l : Fin n, P i l * R l j| := by rw [Matrix.mul_apply]
    _ ≤ ∑ l : Fin n, |P i l * R l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin n, |R l j| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hPe l)
    _ ≤ ∑ l : Fin n, ∑ j' : Fin n, |R l j'| :=
          Finset.sum_le_sum fun l _ => Finset.single_le_sum (f := fun j' => |R l j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

private lemma integrable_frobInner_gaussX_PR {m n : ℕ}
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z => frobInner (gaussX z) (P (fun i j => gaussX z i j) * R))
      (stdGaussMeasure (m * n + m * n)) := by
  have heq : (fun z => frobInner (gaussX z) (P (fun i j => gaussX z i j) * R)) =
      fun z => ∑ i : Fin m, ∑ j : Fin n,
        gaussX z i j * (P (fun r s => gaussX z r s) * R) i j := by
    funext z; unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [heq]
  let Cbd : ℝ := ∑ l : Fin n, ∑ j' : Fin n, |R l j'|
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  have hPRm : Measurable (fun z => (P (fun r s => gaussX z r s) * R) i j) := by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => ((hPm i l).comp measurable_gaussX_fun).mul measurable_const
  exact ((integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j)).norm.const_mul Cbd).mono'
    ((measurable_gaussX_entry i j).mul hPRm).aestronglyMeasurable (ae_of_all _ fun z => by
      simp only [gaussX, gaussE, Matrix.of_apply, one_mul, norm_mul, Real.norm_eq_abs, mul_comm Cbd]
      exact mul_le_mul_of_nonneg_left (specLe_one_mul_entry_le (hPbd _) R i j) (abs_nonneg _))

private lemma integrable_frobNorm_PR_sq_gaussX {m n : ℕ}
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun z => frobNorm (P (fun i j => gaussX z i j) * R) ^ 2)
      (stdGaussMeasure (m * n + m * n)) := by
  let Cbd : ℝ := ∑ l : Fin n, ∑ j' : Fin n, |R l j'|
  have hPRm : ∀ i j, Measurable (fun z => (P (fun r s => gaussX z r s) * R) i j) := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => ((hPm i l).comp measurable_gaussX_fun).mul measurable_const
  have heq : (fun z => frobNorm (P (fun i j => gaussX z i j) * R) ^ 2) =
      fun z => ∑ i : Fin m, ∑ j : Fin n, (P (fun r s => gaussX z r s) * R) i j ^ 2 := by
    funext z; unfold frobNorm frobInner
    rw [Real.sq_sqrt (by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [heq]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (integrable_const (Cbd ^ 2)).mono' ((hPRm i j).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := specLe_one_mul_entry_le (hPbd (fun r s => gaussX z r s)) R i j
        have hC_nn : 0 ≤ Cbd := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hsq := mul_le_mul h1 h1 (abs_nonneg _) hC_nn
        simpa [sq, sq_abs] using hsq)

private lemma ae_gaussX_full_row_rank {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      (gaussX z * (gaussX z)ᵀ).det ≠ 0 := by
  have h1 := noisyGrad_as_full_row_rank (m := m) (n := n) hmn (B := 1) (τ := 0) (a := 0)
    zero_lt_one (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => 1) (by simp) (by simp) (fun _ => zero_lt_one)
  filter_upwards [h1] with z hz
  have hN : noisyGrad (m := m) (n := n) 1 0 z = gaussX z := by
    funext i j; simp [noisyGrad, batchSignalFactor]
  have hD : orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ : Fin n => (1 : ℝ) ^ ((1 : ℝ) / 2 - 0)) = 1 := by
    simp [orthDiag]
  have hz' := hz.ne_zero
  rw [hN, hD, Matrix.mul_one] at hz'
  exact hz'

private lemma ae_gaussX_eigenspace_mixing {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (a : ℝ) {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i₀ j₀ ≠ 0 := by
  have h1 := wide_noisyGrad_as_eigenspace_mixing (m := m) (n := n) hm hmn
    (B := 1) (τ := 0) (a := a) zero_lt_one Q c hQ1 hQ2 hc hne
  filter_upwards [h1] with z hz
  have hN : noisyGrad (m := m) (n := n) 1 0 z = gaussX z := by
    funext i j; simp [noisyGrad, batchSignalFactor]
  simpa [wideProjOp, scaleMat, O46WidePolarMatrixAe.toMat, hN] using hz.2

/-- Exact Kantorovich alignment sandwich, strict positivity, and `HasDerivAt fIndepWide 0 b`
for **every** `1 ≤ m ≤ n`, orthogonal `Q`, positive `c`, and `b : ℝ`. -/
theorem fIndepWide_pos_and_kantorovich_zero_deriv {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    0 < fIndepWide (m := m) Q c b b ∧
    (∀ a : ℝ, 0 < fIndepWide (m := m) Q c b a ∧
      fIndepWide (m := m) Q c b a ≤ fIndepWide (m := m) Q c b b) ∧
    HasDerivAt (fIndepWide (m := m) Q c b) 0 b := by
  let μ := stdGaussMeasure (m * n + m * n)
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega : 0 < m) hmn
  let cMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ c
  let cMax : ℝ := Finset.sup' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun j _ => hc j
  have hcMin_le : ∀ j, cMin ≤ c j := fun j => Finset.inf'_le c (Finset.mem_univ j)
  have hcMax_ge : ∀ j, c j ≤ cMax := fun j => Finset.le_sup' c (Finset.mem_univ j)
  have hcMin_le_max : cMin ≤ cMax := (hcMin_le ⟨0, hn_pos⟩).trans (hcMax_ge ⟨0, hn_pos⟩)
  let κ : ℝ := cMax / cMin
  have hκ_ge1 : 1 ≤ κ := (one_le_div hcMin_pos).mpr hcMin_le_max
  have hκ_pos : 0 < κ := by linarith
  have hfull := ae_gaussX_full_row_rank (m := m) (n := n) hmn
  have htr_pos_eq : ∀ z : Fin (m * n + m * n) → ℝ, (gaussX z * (gaussX z)ᵀ).det ≠ 0 →
      let M : Matrix (Fin m) (Fin n) ℝ := gaussX z
      let A_b : Matrix (Fin m) (Fin n) ℝ := M * scaleMat Q c (1 / 2 - b)
      let P_b : Matrix (Fin m) (Fin n) ℝ := widePolarOp Q c b (fun i j => M i j)
      frobInner M (P_b * scaleMat Q c (1 / 2 - b)) = Matrix.trace (P_bᵀ * A_b) ∧
      0 < Matrix.trace (P_bᵀ * A_b) := by
    intro z hdet M A_b P_b
    have hdet_b : (A_b * A_bᵀ).det ≠ 0 :=
      (gram_det_ne_zero_iff_scale M hQ1 hQ2 hc b).mpr hdet
    have hshift : frobInner M (P_b * scaleMat Q c (1 / 2 - b)) = Matrix.trace (P_bᵀ * A_b) := by
      unfold frobInner
      calc Matrix.trace (Mᵀ * (P_b * scaleMat Q c (1 / 2 - b)))
          = Matrix.trace ((M * scaleMat Q c (1 / 2 - b))ᵀ * P_b) := by
              rw [Matrix.transpose_mul, scaleMat_transpose, Matrix.mul_assoc]
              simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm (Mᵀ * P_b) (scaleMat Q c (1 / 2 - b))
        _ = Matrix.trace (P_bᵀ * A_b) := by
              rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hG_spd : IsSPD (A_b * A_bᵀ) := isSPD_gram hdet_b
    have hsp := spdSqrt_spec hG_spd
    have hdetX : (spdSqrt (A_b * A_bᵀ)).det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det hsp.2
      rw [Matrix.det_mul, h0, zero_mul] at h; exact hdet_b h.symm
    have hP_eq : P_b = (spdSqrt (A_b * A_bᵀ))⁻¹ * A_b := by
      dsimp only [P_b]; unfold widePolarOp polarMat
      change O46WidePolarMatrixAe.toMat (if (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A_b) * (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A_b))ᵀ).det ≠ 0 then
        O46WidePolarMatrixAe.ofMat ((spdSqrt (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A_b) * (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A_b))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat A_b)) else 0) = _
      simp only [O46WidePolarMatrixAe.toMat_ofMat]; rw [if_pos hdet_b, O46WidePolarMatrixAe.toMat_ofMat]
    have htr_eq : Matrix.trace (P_bᵀ * A_b) = Matrix.trace (spdSqrt (A_b * A_bᵀ)) := by
      have hsq_b : A_b * A_bᵀ = spdSqrt (A_b * A_bᵀ) * spdSqrt (A_b * A_bᵀ) := hsp.2.symm
      have hsym_b : (spdSqrt (A_b * A_bᵀ))⁻¹ᵀ = (spdSqrt (A_b * A_bᵀ))⁻¹ := (isSPD_inv hsp.1).1
      rw [hP_eq, Matrix.transpose_mul, hsym_b]
      generalize spdSqrt (A_b * A_bᵀ) = X_b at hdetX hsq_b ⊢
      calc Matrix.trace (A_bᵀ * X_b⁻¹ * A_b)
          = Matrix.trace (X_b⁻¹ * (A_b * A_bᵀ)) := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm A_bᵀ _, Matrix.mul_assoc]
        _ = Matrix.trace (X_b⁻¹ * (X_b * X_b)) := by rw [hsq_b]
        _ = Matrix.trace X_b := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.one_mul]
    have htr_pos : 0 < Matrix.trace (spdSqrt (A_b * A_bᵀ)) := by
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have h := hsp.1.2 (Pi.single i 1) (fun h0 => by
        have := congrFun h0 i; simp at this)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
    exact ⟨hshift, htr_eq.symm ▸ htr_pos⟩
  have hfb_pos : 0 < fIndepWide (m := m) Q c b b := by
    have hint := integrable_frobInner_gaussX_PR (m := m) (n := n)
      (widePolarOp (m := m) Q c b) (widePolarOp_measurable (m := m) Q c b)
      (widePolarOp_specLe (m := m) Q c b) (scaleMat Q c (1 / 2 - b))
    have hnn : 0 ≤ᵐ[μ] fun z => frobInner (gaussX z)
        (widePolarOp Q c b (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) := by
      filter_upwards [hfull] with z hz
      have h := htr_pos_eq z hz
      dsimp only at h
      rw [h.1]; exact h.2.le
    unfold fIndepWide
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsub : {z : Fin (m * n + m * n) → ℝ | (gaussX z * (gaussX z)ᵀ).det ≠ 0} ⊆
        Function.support (fun z : Fin (m * n + m * n) → ℝ => frobInner (gaussX z)
          (widePolarOp (m := m) Q c b (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b))) := by
      intro z hz; change frobInner _ _ ≠ 0
      have h := htr_pos_eq z hz
      dsimp only at h
      rw [h.1]; exact h.2.ne'
    have hdet_c : Continuous (fun G : Fin m → Fin m → ℝ => (Matrix.of G).det) :=
      continuous_id.matrix_det.comp (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j).comp (continuous_apply i))
    have hdet_m : Measurable (fun z : Fin (m * n + m * n) → ℝ => (gaussX z * (gaussX z)ᵀ).det) :=
      hdet_c.measurable.comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
        have heq : (fun z : Fin (m * n + m * n) → ℝ => (gaussX z * (gaussX z)ᵀ) i j) =
            fun z => ∑ l : Fin n, gaussX z i l * gaussX z j l := by
          funext z; simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [heq]
        exact Finset.measurable_sum _ fun l _ => (measurable_gaussX_entry i l).mul (measurable_gaussX_entry j l))
    have hm_set : MeasurableSet {z | (gaussX z * (gaussX z)ᵀ).det ≠ 0} :=
      (measurableSet_eq_fun hdet_m measurable_const).compl
    have hu := measure_add_measure_compl hm_set (μ := μ)
    have hc0 : μ {z | (gaussX z * (gaussX z)ᵀ).det ≠ 0}ᶜ = 0 := by
      rw [Set.compl_setOf]; exact ae_iff.mp hfull
    rw [hc0, add_zero, measure_univ] at hu
    have h1 : μ (Function.support (fun z => frobInner (gaussX z)
        (widePolarOp Q c b (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)))) = 1 :=
      le_antisymm prob_le_one (hu ▸ measure_mono hsub)
    rw [h1]; exact zero_lt_one
  have hsand : ∀ a : ℝ,
      (2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|))) * fIndepWide (m := m) Q c b b ≤
        fIndepWide (m := m) Q c b a ∧
      fIndepWide (m := m) Q c b a ≤ fIndepWide (m := m) Q c b b := by
    intro a
    set ℓ := if a ≥ b then cMin ^ (a - b) else cMax ^ (a - b)
    set u := if a ≥ b then cMax ^ (a - b) else cMin ^ (a - b)
    have hcMax_pos : 0 < cMax := lt_of_lt_of_le hcMin_pos (le_trans (hcMin_le ⟨0, hn_pos⟩) (hcMax_ge ⟨0, hn_pos⟩))
    have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; split_ifs <;> [exact Real.rpow_pos_of_pos hcMin_pos _; exact Real.rpow_pos_of_pos hcMax_pos _]
    have hu_pos : 0 < u := by dsimp only [u]; split_ifs <;> [exact Real.rpow_pos_of_pos hcMax_pos _; exact Real.rpow_pos_of_pos hcMin_pos _]
    have hratio : ∀ j : Fin n, ℓ ≤ c j ^ (1 / 2 - b) / c j ^ (1 / 2 - a) ∧
        c j ^ (1 / 2 - b) / c j ^ (1 / 2 - a) ≤ u := fun j => by
      have hdiv : c j ^ (1 / 2 - b) / c j ^ (1 / 2 - a) = c j ^ (a - b) := by
        rw [← Real.rpow_sub (hc j)]; congr 1; ring
      rw [hdiv]; dsimp only [ℓ, u]
      split_ifs with hab
      · have hexp : 0 ≤ a - b := by linarith
        exact ⟨Real.rpow_le_rpow hcMin_pos.le (hcMin_le j) hexp,
               Real.rpow_le_rpow (hc j).le (hcMax_ge j) hexp⟩
      · have hexp : a - b ≤ 0 := by linarith
        exact ⟨Real.rpow_le_rpow_of_nonpos (hc j) (hcMax_ge j) hexp,
               Real.rpow_le_rpow_of_nonpos hcMin_pos (hcMin_le j) hexp⟩
    have hkant_eq : 2 * Real.sqrt (ℓ * u) / (ℓ + u) =
        2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|)) := by
      have hrat_eq : ℓ / u = κ ^ (-|a - b|) := by
        dsimp only [ℓ, u, κ]
        split_ifs with hab
        · rw [abs_of_nonneg (by linarith : 0 ≤ a - b), ← Real.div_rpow hcMin_pos.le (by linarith : 0 ≤ cMax),
            Real.rpow_neg (div_nonneg (by linarith : 0 ≤ cMax) hcMin_pos.le),
            ← Real.inv_rpow (div_nonneg (by linarith : 0 ≤ cMax) hcMin_pos.le), inv_div]
        · rw [abs_of_neg (by linarith : a - b < 0), neg_neg,
            ← Real.div_rpow (by linarith : 0 ≤ cMax) hcMin_pos.le]
      have h1 : ℓ = u * κ ^ (-|a - b|) := by rw [← hrat_eq, mul_div_cancel₀ _ hu_pos.ne']
      rw [h1]
      have hsq : Real.sqrt (u * κ ^ (-|a - b|) * u) = u * Real.sqrt (κ ^ (-|a - b|)) := by
        rw [show u * κ ^ (-|a - b|) * u = u ^ 2 * κ ^ (-|a - b|) by ring,
          Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_pos.le]
      rw [hsq]
      field_simp [hu_pos.ne', (by positivity : 0 < 1 + κ ^ (-|a - b|)).ne']
      ring
    have hint_a := integrable_frobInner_gaussX_PR
      (widePolarOp Q c a) (widePolarOp_measurable Q c a) (widePolarOp_specLe Q c a) (scaleMat Q c (1 / 2 - b))
    have hint_b := integrable_frobInner_gaussX_PR
      (widePolarOp Q c b) (widePolarOp_measurable Q c b) (widePolarOp_specLe Q c b) (scaleMat Q c (1 / 2 - b))
    have hpt : ∀ᵐ z ∂μ,
        (2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|))) *
            frobInner (gaussX z) (widePolarOp Q c b (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) ≤
          frobInner (gaussX z) (widePolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) ∧
        frobInner (gaussX z) (widePolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) ≤
          frobInner (gaussX z) (widePolarOp Q c b (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) := by
      filter_upwards [hfull] with z hz
      have hdet_a : (gaussX z * scaleMat Q c (1 / 2 - a) * (gaussX z * scaleMat Q c (1 / 2 - a))ᵀ).det ≠ 0 :=
        (gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc a).mpr hz
      have hdet_b : (gaussX z * scaleMat Q c (1 / 2 - b) * (gaussX z * scaleMat Q c (1 / 2 - b))ᵀ).det ≠ 0 :=
        (gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc b).mpr hz
      have hpol_a := isRectPolar_polarMat (U := O46WidePolarMatrixAe.ofMat (gaussX z * scaleMat Q c (1 / 2 - a))) (by simpa [fullRankSet] using hdet_a)
      have hpol_b := isRectPolar_polarMat (U := O46WidePolarMatrixAe.ofMat (gaussX z * scaleMat Q c (1 / 2 - b))) (by simpa [fullRankSet] using hdet_b)
      have hka := asymmetric_polar_kantorovich_alignment (gaussX z)
        (widePolarOp Q c a (fun i j => gaussX z i j))
        (widePolarOp Q c b (fun i j => gaussX z i j))
        Q _ _ (fun j => c j ^ (1 / 2 - a)) (fun j => c j ^ (1 / 2 - b))
        hQ1 hQ2 (fun j => Real.rpow_pos_of_pos (hc j) _) (fun j => Real.rpow_pos_of_pos (hc j) _)
        hℓ_pos hratio
        (by simpa [widePolarOp, scaleMat, O46WidePolarMatrixAe.toMat_ofMat] using hpol_a)
        (by simpa [widePolarOp, scaleMat, O46WidePolarMatrixAe.toMat_ofMat] using hpol_b)
      rw [hkant_eq, ← (htr_pos_eq z hz).1] at hka
      exact hka
    constructor
    · have := integral_mono_ae (hint_b.const_mul _) hint_a (hpt.mono fun _ h => h.1)
      simpa only [integral_const_mul, fIndepWide] using this
    · have := integral_mono_ae hint_a hint_b (hpt.mono fun _ h => h.2)
      simpa only [fIndepWide] using this
  have hpos_all : ∀ a : ℝ, 0 < fIndepWide (m := m) Q c b a := fun a => by
    have h1 := (hsand a).1
    have hfac : 0 < 2 * Real.sqrt (κ ^ (-|a - b|)) / (1 + κ ^ (-|a - b|)) := by positivity
    exact lt_of_lt_of_le (mul_pos hfac hfb_pos) h1
  have hderiv0 : HasDerivAt (fIndepWide (m := m) Q c b) 0 b :=
    polar_alignment_kantorovich_zero_deriv_at_matched hκ_ge1 hfb_pos.le hsand
  exact ⟨hfb_pos, fun a => ⟨hpos_all a, (hsand a).2⟩, hderiv0⟩

/-! ### 3. Exact Dominated-Convergence Derivative `g'(a) < 0` (`1 ≤ m < n`) -/

private lemma hasMatDerivAt_scaleMat {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) (a₀ : ℝ) :
    HasMatDerivAt (fun a => scaleMat Q c (1 / 2 - a))
      (-(scaleMat Q c (1 / 2 - a₀) * orthDiag Q (fun j => Real.log (c j)))) a₀ := by
  have hd_entry : ∀ j : Fin n,
      HasDerivAt (fun a => c j ^ (1 / 2 - a)) (-(c j ^ (1 / 2 - a₀) * Real.log (c j))) a₀ := fun j => by
    have h1 : HasDerivAt (fun a => (1 / 2 - a : ℝ)) (-1) a₀ :=
      ((hasDerivAt_id a₀).const_sub (1 / 2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun a : ℝ => Real.exp ((1 / 2 - a) * Real.log (c j)))
        (-(c j ^ (1 / 2 - a₀) * Real.log (c j))) a₀ :=
      ((Real.hasDerivAt_exp _).comp a₀ (h1.mul_const (Real.log (c j)))).congr_deriv (by
        rw [mul_comm (1 / 2 - a₀), ← Real.rpow_def_of_pos (hc j)]; ring)
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun a => by
      dsimp only; rw [Real.rpow_def_of_pos (hc j), mul_comm])
  have hmul : scaleMat Q c (1 / 2 - a₀) * orthDiag Q (fun j => Real.log (c j)) =
      orthDiag Q (fun j => c j ^ (1 / 2 - a₀) * Real.log (c j)) := orthDiag_mul hQ2 _ _
  rw [hmul]
  intro i j
  have heq : (fun a => scaleMat Q c (1 / 2 - a) i j) =
      fun a => ∑ k : Fin n, Q i k * c k ^ (1 / 2 - a) * Q j k := by
    funext a; simp [scaleMat, orthDiag, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply]
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hd_entry k).const_mul (Q i k)).mul_const (Q j k)
  convert hsum using 1
  simp [orthDiag, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
    ← Finset.sum_neg_distrib]

private lemma hasMatDerivAt_gramInv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hdet : (M * Mᵀ).det ≠ 0) (a₀ : ℝ) :
    let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun a => M * scaleMat Q c (1 / 2 - a)
    ∃ Ginv' : Matrix (Fin m) (Fin m) ℝ,
      HasMatDerivAt (fun a => (A a * (A a)ᵀ)⁻¹) Ginv' a₀ := by
  intro A
  let L : Matrix (Fin n) (Fin n) ℝ := orthDiag Q (fun j => Real.log (c j))
  have hA : HasMatDerivAt A (-(A a₀ * L)) a₀ := by
    intro i j
    have heq : (fun a => A a i j) = fun a => ∑ l : Fin n, M i l * scaleMat Q c (1 / 2 - a) l j := by
      funext a; simp [A, Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hasMatDerivAt_scaleMat Q c hQ2 hc a₀ l j).const_mul (M i l)
    convert hsum using 1
    simp [A, L, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
  let G' : Matrix (Fin m) (Fin m) ℝ := -(A a₀ * L * (A a₀)ᵀ + ((A a₀ * L * (A a₀)ᵀ)ᵀ))
  let LG : ℝ →L[ℝ] Mat m m := LinearMap.toContinuousLinearMap
    { toFun := fun (t : ℝ) => (t • O46WidePolarMatrixAe.ofMat G' : Mat m m)
      map_add' := fun a b => by funext i j; exact add_mul a b (G' i j)
      map_smul' := fun r a => by funext i j; exact mul_assoc r a (G' i j) }
  have hG : HasFDerivAt (fun a : ℝ => O46WidePolarMatrixAe.ofMat (A a * (A a)ᵀ)) LG a₀ := by
    let p_ij : Fin m → Fin m → (ℝ →L[ℝ] ℝ) := fun i j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).comp LG
    have hpi : HasFDerivAt (fun a : ℝ => fun i : Fin m => fun j : Fin m => (A a * (A a)ᵀ) i j)
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => p_ij i j) a₀ :=
      hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => by
        have hterm : ∀ l : Fin n, HasDerivAt (fun a => A a i l * A a j l)
            ((-(A a₀ * L)) i l * A a₀ j l + A a₀ i l * (-(A a₀ * L)) j l) a₀ :=
          fun l => (hA i l).mul (hA j l)
        have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm l).hasFDerivAt
        have hval : ∑ l : Fin n, ((-(A a₀ * L)) i l * A a₀ j l + A a₀ i l * (-(A a₀ * L)) j l) = G' i j := by
          simp only [G', Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply,
            show ∀ r s, (A a₀ * L * (A a₀)ᵀ) r s = ∑ l : Fin n, (A a₀ * L) r l * A a₀ s l from
              fun r s => by simp [Matrix.mul_apply, Matrix.transpose_apply],
            Finset.sum_add_distrib]
          rw [neg_add]
          congr 1
          · rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun l _ => by ring
          · rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun l _ => by ring
        have hsum : HasFDerivAt (fun a => ∑ l : Fin n, A a i l * A a j l) (p_ij i j) a₀ :=
          h1.congr_fderiv (ContinuousLinearMap.ext fun t => by
            simp [p_ij, LG, ContinuousLinearMap.smulRight_apply, smul_eq_mul, O46WidePolarMatrixAe.ofMat]
            exact Or.inl (by simpa only [Matrix.neg_apply, neg_mul, mul_neg] using hval))
        exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun a => by
          simp [Matrix.mul_apply, Matrix.transpose_apply])
    exact hpi.congr_fderiv (ContinuousLinearMap.ext fun t => funext fun i => funext fun j => rfl)
  have hdet_a : (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat (A a₀ * (A a₀)ᵀ))).det ≠ 0 := by
    rw [O46WidePolarMatrixAe.toMat_ofMat]; exact (gram_det_ne_zero_iff_scale M hQ1 hQ2 hc a₀).mpr hdet
  have hinv := hasFDerivAt_matInv_comp hG hdet_a
  refine ⟨O46WidePolarMatrixAe.toMat (((matInvDerivCLM (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat (A a₀ * (A a₀)ᵀ)))⁻¹).comp LG) 1), fun i j => ?_⟩
  have hcomp := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).hasFDerivAt.comp a₀ hinv).hasDerivAt
  simpa [O46WidePolarMatrixAe.toMat_ofMat, O46WidePolarMatrixAe.toMat, O46WidePolarMatrixAe.ofMat] using hcomp

/-- Exact global differentiability, strict negativity `g'(a) < 0` for all `a : ℝ`, and `StrictAnti`
of `gIndepWide` for **every** `1 ≤ m < n`, orthogonal `Q`, non-scalar `c > 0`, and `b < 1 / 2`. -/
theorem gIndepWide_hasDerivAt_neg_and_strictAnti {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    (∀ a : ℝ, 0 < gIndepWide (m := m) Q c b a) ∧
    (∀ a : ℝ, HasDerivAt (gIndepWide (m := m) Q c b) (gDerivWide (m := m) Q c b a) a) ∧
    (∀ a : ℝ, gDerivWide (m := m) Q c b a < 0) ∧
    StrictAnti (gIndepWide (m := m) Q c b) := by
  let μ := stdGaussMeasure (m * n + m * n)
  have hn_pos : 0 < n := by omega
  let cMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ c
  let cMax : ℝ := Finset.sup' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ c
  have hcMin_pos : 0 < cMin := (Finset.lt_inf'_iff _).mpr fun j _ => hc j
  have hcMin_le : ∀ j, cMin ≤ c j := fun j => Finset.inf'_le c (Finset.mem_univ j)
  have hcMax_ge : ∀ j, c j ≤ cMax := fun j => Finset.le_sup' c (Finset.mem_univ j)
  have hpow_pos : 0 < 1 - 2 * b := by linarith
  let mVec : Fin n → ℝ := fun j => c j ^ (1 - 2 * b)
  let lVec : Fin n → ℝ := fun j => Real.log (c j)
  let oscM : ℝ := cMax ^ (1 - 2 * b) - cMin ^ (1 - 2 * b)
  let oscL : ℝ := Real.log cMax - Real.log cMin
  have hm_osc : ∀ i j : Fin n, |mVec i - mVec j| ≤ oscM := fun i j => by
    have hi_lo : cMin ^ (1 - 2 * b) ≤ mVec i := Real.rpow_le_rpow hcMin_pos.le (hcMin_le i) hpow_pos.le
    have hi_hi : mVec i ≤ cMax ^ (1 - 2 * b) := Real.rpow_le_rpow (hc i).le (hcMax_ge i) hpow_pos.le
    have hj_lo : cMin ^ (1 - 2 * b) ≤ mVec j := Real.rpow_le_rpow hcMin_pos.le (hcMin_le j) hpow_pos.le
    have hj_hi : mVec j ≤ cMax ^ (1 - 2 * b) := Real.rpow_le_rpow (hc j).le (hcMax_ge j) hpow_pos.le
    rw [abs_le]; constructor <;> linarith
  have hl_osc : ∀ i j : Fin n, |lVec i - lVec j| ≤ oscL := fun i j => by
    have hi_lo : Real.log cMin ≤ lVec i := Real.log_le_log hcMin_pos (hcMin_le i)
    have hi_hi : lVec i ≤ Real.log cMax := Real.log_le_log (hc i) (hcMax_ge i)
    have hj_lo : Real.log cMin ≤ lVec j := Real.log_le_log hcMin_pos (hcMin_le j)
    have hj_hi : lVec j ≤ Real.log cMax := Real.log_le_log (hc j) (hcMax_ge j)
    rw [abs_le]; constructor <;> linarith
  let gp : (Fin (m * n + m * n) → ℝ) → ℝ → ℝ := fun z a =>
    Matrix.trace (orthDiag Q mVec * wideProjOp Q c a (fun r s => gaussX z r s))
  let dgp : (Fin (m * n + m * n) → ℝ) → ℝ → ℝ := fun z a =>
    -∑ i : Fin n, ∑ j : Fin n,
      (mVec i - mVec j) * (lVec i - lVec j) *
      (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i j ^ 2
  have hfull := ae_gaussX_full_row_rank (m := m) (n := n) hmn.le
  have hg_eq : gIndepWide (m := m) Q c b = fun a => ∫ z, gp z a ∂μ := by
    funext a; unfold gIndepWide
    refine integral_congr_ae (hfull.mono fun z hz => ?_)
    exact frobNorm_widePolarOp_R_sq_eq_trace Q c b a (gaussX z) hQ2 hc
      ((gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc a).mpr hz)
  have hgp_m : ∀ a, Measurable (fun z => gp z a) := fun a => by
    simp only [gp, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
      measurable_const.mul ((wideProjOp_measurable Q c a l i).comp measurable_gaussX_fun)
  have hdgp_m : ∀ a, Measurable (fun z : Fin (m * n + m * n) → ℝ => dgp z a) := fun a => by
    refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).neg
    have hB : Measurable (fun z : Fin (m * n + m * n) → ℝ =>
        (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun s _ =>
        (Finset.measurable_sum _ fun r _ =>
          measurable_const.mul ((wideProjOp_measurable Q c a r s).comp measurable_gaussX_fun)).mul measurable_const
    exact measurable_const.mul (hB.pow_const 2)
  have hpt_all : ∀ z, (gaussX z * (gaussX z)ᵀ).det ≠ 0 → ∀ a : ℝ,
      HasDerivAt (gp z) (dgp z a) a ∧
      dgp z a ≤ 0 ∧
      |dgp z a| ≤ (m : ℝ) * oscM * oscL ∧
      (cMin ^ (1 - 2 * b)) * (m : ℝ) ≤ gp z a ∧
      gp z a ≤ (cMax ^ (1 - 2 * b)) * (m : ℝ) := by
    intro z hz a
    let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun x => gaussX z * scaleMat Q c (1 / 2 - x)
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => (A x)ᵀ * (A x * (A x)ᵀ)⁻¹ * A x
    have hA_d : HasMatDerivAt A (-(A a * orthDiag Q lVec)) a := by
      intro i j
      have heq : (fun x => A x i j) = fun x => ∑ l : Fin n, gaussX z i l * scaleMat Q c (1 / 2 - x) l j := by
        funext x; simp [A, Matrix.mul_apply]
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
        (hasMatDerivAt_scaleMat Q c hQ2 hc a l j).const_mul (gaussX z i l)
      convert hsum using 1
      simp [A, lVec, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
    obtain ⟨Ginv', hGinv_d⟩ := hasMatDerivAt_gramInv (gaussX z) Q c hQ1 hQ2 hc hz a
    have hinv_l : ∀ x, (A x * (A x)ᵀ)⁻¹ * (A x * (A x)ᵀ) = 1 := fun x =>
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc x).mpr hz))
    have hinv_r : (A a * (A a)ᵀ) * (A a * (A a)ᵀ)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ((gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc a).mpr hz))
    have hProj_d := rowspace_projector_hasDerivAt A (fun x => (A x * (A x)ᵀ)⁻¹) Ginv'
      (orthDiag Q lVec) (orthDiag_transpose Q lVec) hA_d hGinv_d hinv_l hinv_r
    have hprops : (Proj a)ᵀ = Proj a ∧ Proj a * Proj a = Proj a ∧ Matrix.trace (Proj a) = (m : ℝ) ∧
        Matrix.trace (Qᵀ * Proj a * Q) = (m : ℝ) :=
      wideProjOp_props Q c a (gaussX z) hQ1 hQ2
        ((gram_det_ne_zero_iff_scale (gaussX z) hQ1 hQ2 hc a).mpr hz)
    have hcost := wide_projector_curvature_cost_hasDerivAt Q c Proj (b := b) (a₀ := a)
      hQ1 hQ2 hc hprops.1 hprops.2.1 hProj_d
    have hB_sym : (Qᵀ * Proj a * Q)ᵀ = Qᵀ * Proj a * Q := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hprops.1, ← Matrix.mul_assoc]
    have hB_idem : (Qᵀ * Proj a * Q) * (Qᵀ * Proj a * Q) = Qᵀ * Proj a * Q := by
      calc Qᵀ * Proj a * Q * (Qᵀ * Proj a * Q)
          = Qᵀ * Proj a * (Q * Qᵀ) * Proj a * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Proj a * Proj a) * Q := by rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * Proj a * Q := by rw [hprops.2.1]
    have hbd := wide_projector_curvature_cost_deriv_uniform_bound (Qᵀ * Proj a * Q) mVec lVec
      hB_sym hB_idem hm_osc hl_osc
    have htrB : Matrix.trace (Qᵀ * Proj a * Q) = (m : ℝ) := hprops.2.2.2
    rw [htrB] at hbd
    have hB_diag_nn : ∀ i : Fin n, 0 ≤ (Qᵀ * Proj a * Q) i i := fun i => by
      have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i i) hB_idem
      dsimp only at h; rw [Matrix.mul_apply] at h; rw [← h]
      exact Finset.sum_nonneg fun j _ => by
        have hsym : (Qᵀ * Proj a * Q) j i = (Qᵀ * Proj a * Q) i j := by
          have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hB_sym
          simpa [Matrix.transpose_apply] using this
        rw [hsym]; exact mul_self_nonneg _
    have hgp_eq : gp z a = ∑ i : Fin n, mVec i * (Qᵀ * Proj a * Q) i i := by
      dsimp only [gp, Proj, orthDiag]
      calc Matrix.trace (Q * Matrix.diagonal mVec * Qᵀ * wideProjOp Q c a (gaussX z))
          = Matrix.trace (Matrix.diagonal mVec * (Qᵀ * wideProjOp Q c a (gaussX z) * Q)) := by
              rw [show Q * Matrix.diagonal mVec * Qᵀ * wideProjOp Q c a (gaussX z) =
                Q * (Matrix.diagonal mVec * Qᵀ * wideProjOp Q c a (gaussX z)) by simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm Q _]
              simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin n, mVec i * (Qᵀ * wideProjOp Q c a (gaussX z) * Q) i i := by
              simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    have hlo_gp : cMin ^ (1 - 2 * b) * (m : ℝ) ≤ gp z a := by
      rw [hgp_eq, ← htrB]; simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hcMin_pos.le (hcMin_le i) hpow_pos.le) (hB_diag_nn i)
    have hhi_gp : gp z a ≤ cMax ^ (1 - 2 * b) * (m : ℝ) := by
      rw [hgp_eq, ← htrB]; simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hc i).le (hcMax_ge i) hpow_pos.le) (hB_diag_nn i)
    exact ⟨hcost.1, hcost.2.1 hb, by simpa [dgp, abs_neg] using hbd, hlo_gp, hhi_gp⟩
  have hg_pos : ∀ a : ℝ, 0 < gIndepWide (m := m) Q c b a := fun a => by
    rw [hg_eq]
    have hgi : Integrable (fun z => gp z a) μ :=
      (integrable_const (cMax ^ (1 - 2 * b) * (m : ℝ))).mono' (hgp_m a).aestronglyMeasurable
        (hfull.mono fun z hz => by
          have hp := hpt_all z hz a
          have hnn : 0 ≤ gp z a := le_trans (by positivity) hp.2.2.2.1
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact hp.2.2.2.2)
    have hlb : cMin ^ (1 - 2 * b) * (m : ℝ) ≤ ∫ z, gp z a ∂μ := by
      calc cMin ^ (1 - 2 * b) * (m : ℝ)
          = ∫ _z, cMin ^ (1 - 2 * b) * (m : ℝ) ∂μ := by simp
        _ ≤ ∫ z, gp z a ∂μ := integral_mono_ae (integrable_const _) hgi
              (hfull.mono fun z hz => (hpt_all z hz a).2.2.2.1)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hcMin_pos _) (by exact_mod_cast (by omega : 0 < m))) hlb
  have hg_deriv : ∀ a : ℝ, HasDerivAt (gIndepWide (m := m) Q c b) (gDerivWide (m := m) Q c b a) a := by
    intro a
    have hgi : Integrable (fun z => gp z a) μ :=
      (integrable_const (cMax ^ (1 - 2 * b) * (m : ℝ))).mono' (hgp_m a).aestronglyMeasurable
        (hfull.mono fun z hz => by
          have hp := hpt_all z hz a
          rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hp.2.2.2.1)]; exact hp.2.2.2.2)
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
      (Eventually.of_forall fun x => (hgp_m x).aestronglyMeasurable)
      hgi (hdgp_m a).aestronglyMeasurable
      (hfull.mono fun z hz x _ => by rw [Real.norm_eq_abs]; exact (hpt_all z hz x).2.2.1)
      (integrable_const ((m : ℝ) * oscM * oscL))
      (hfull.mono fun z hz x _ => (hpt_all z hz x).1)
    rw [hg_eq]; exact hdom.2
  have hg_deriv_neg : ∀ a : ℝ, gDerivWide (m := m) Q c b a < 0 := by
    intro a
    rcases hnonscalar with ⟨i₀, j₀, hne_c⟩
    have hne : i₀ ≠ j₀ := fun heq => hne_c (congrArg c heq)
    have hmix := ae_gaussX_eigenspace_mixing hm hmn Q c hQ1 hQ2 hc a hne
    have hdi : Integrable (fun z => -dgp z a) μ :=
      (integrable_const ((m : ℝ) * oscM * oscL)).mono' (hdgp_m a).neg.aestronglyMeasurable
        (hfull.mono fun z hz => by
          rw [Real.norm_eq_abs, abs_neg]; exact (hpt_all z hz a).2.2.1)
    have hstrict_ae : ∀ᵐ z ∂μ, 0 < -dgp z a := by
      filter_upwards [hfull, hmix] with z hz hmz
      have hterm_nn : ∀ i j : Fin n, 0 ≤ (mVec i - mVec j) * (lVec i - lVec j) *
          (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i j ^ 2 := fun i j => by
        refine mul_nonneg ?_ (sq_nonneg _)
        by_cases hle : c i ≤ c j
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (Real.rpow_le_rpow (hc i).le hle hpow_pos.le))
            (sub_nonpos.mpr (Real.log_le_log (hc i) hle))
        · push_neg at hle
          exact mul_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow (hc j).le hle.le hpow_pos.le))
            (sub_nonneg.mpr (Real.log_le_log (hc j) hle.le))
      have hterm_pos : 0 < (mVec i₀ - mVec j₀) * (lVec i₀ - lVec j₀) *
          (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i₀ j₀ ^ 2 := by
        refine mul_pos ?_ (sq_pos_of_ne_zero hmz)
        rcases lt_or_gt_of_ne hne_c with hlt | hgt
        · exact mul_pos_of_neg_of_neg
            (sub_neg.mpr (Real.rpow_lt_rpow (hc i₀).le hlt hpow_pos))
            (sub_neg.mpr (Real.log_lt_log (hc i₀) hlt))
        · exact mul_pos
            (sub_pos.mpr (Real.rpow_lt_rpow (hc j₀).le hgt hpow_pos))
            (sub_pos.mpr (Real.log_lt_log (hc j₀) hgt))
      have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n,
          (mVec i - mVec j) * (lVec i - lVec j) *
          (Qᵀ * wideProjOp Q c a (fun r s => gaussX z r s) * Q) i j ^ 2 :=
        Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
          ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hterm_nn i₀ j) ⟨j₀, Finset.mem_univ _, hterm_pos⟩⟩
      simpa [dgp] using hsum_pos
    have hpos : 0 < ∫ z, -dgp z a ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae (hstrict_ae.mono fun _ h => h.le) hdi]
      have hsub : {z | 0 < -dgp z a} ⊆ Function.support (fun z => -dgp z a) :=
        fun z hz => ne_of_gt hz
      have hm_set : MeasurableSet {z | 0 < -dgp z a} :=
        measurableSet_lt measurable_const (hdgp_m a).neg
      have hu := measure_add_measure_compl hm_set (μ := μ)
      have hc0 : μ {z | 0 < -dgp z a}ᶜ = 0 := by
        rw [Set.compl_setOf]; exact ae_iff.mp hstrict_ae
      rw [hc0, add_zero, measure_univ] at hu
      have h1 : μ (Function.support (fun z => -dgp z a)) = 1 :=
        le_antisymm prob_le_one (hu ▸ measure_mono hsub)
      rw [h1]; exact zero_lt_one
    have hneg_eq : gDerivWide (m := m) Q c b a = -∫ z, -dgp z a ∂μ := by
      unfold gDerivWide; rw [← integral_neg]; congr 1; funext z; dsimp only [dgp, mVec, lVec]; ring
    linarith
  have hanti : StrictAnti (gIndepWide (m := m) Q c b) :=
    strictAnti_of_deriv_neg fun a => by rw [(hg_deriv a).deriv]; exact hg_deriv_neg a
  exact ⟨hg_pos, hg_deriv, hg_deriv_neg, hanti⟩

/-! ### 4. Flagship General `1 ≤ m < n` Wide-Matrix `FULL_TARGET` Theorem -/

set_option maxHeartbeats 800000 in
/-- **M37 Wide-Matrix `FULL_TARGET` (`m37_wide_gaussian_full_target`)**:
Complete, unconditional end-to-end theorem on genuine Mathlib `stdGaussMeasure` for **every**
wide shape `1 ≤ m < n`, **every** orthogonal `Q ∈ O(n)`, **every** positive non-scalar spectrum
`c : Fin n → ℝ`, and **every** `b < 1 / 2` (discharging every behavioral assumption in `M37-R`
with the exact `IsRectPolar` polar factor `widePolarOp`). -/
theorem m37_wide_gaussian_full_target {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) (hb : b < 1 / 2) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepWide (m := m) Q c b
    let g := gIndepWide (m := m) Q c b
    -- (1) Exact Bayesian posterior for all B > 0, τ ∈ ℝ
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m := m) (n := n) B τ)] =ᵐ[μ]
        fun z => batchSignalFactor B τ * noisyGrad B τ z i j) ∧
    -- (2) Exact post-step risk equals `oneStepRisk` with B, τ-independent (f, g)
    (∀ B > 0, ∀ τ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm
        (gaussX z - h • (widePolarOp Q c a (fun i j => noisyGrad (m := m) (n := n) B τ z i j) * Rmat)) ^ 2 ∂μ =
        oneStepRisk (m * n : ℝ) B τ h f g a) ∧
    -- (3) Exact matching-exponent alignment & Kantorovich zero derivative at b
    ((∀ a : ℝ, 0 < f a ∧ f a ≤ f b) ∧ HasDerivAt f 0 b) ∧
    -- (4) Exact global differentiability, strict negativity & StrictAnti of curvature cost g
    ((∀ a : ℝ, 0 < g a) ∧ StrictAnti g ∧ (∀ a : ℝ, HasDerivAt g (gDerivWide (m := m) Q c b a) a ∧ gDerivWide (m := m) Q c b a < 0)) ∧
    -- (5) Strict overshooting a* > b for EVERY B > 0, τ ∈ ℝ, h > 0
    (∀ B > 0, ∀ τ h : ℝ, 0 < h →
      (∀ a₁ ≤ b, ∃ a₂ > b,
        oneStepRisk (m * n : ℝ) B τ h f g a₂ < oneStepRisk (m * n : ℝ) B τ h f g a₁) ∧
      (0 ≤ b → b < 1 → ∀ aStar ∈ Set.Icc (0 : ℝ) 1,
        (∀ a ∈ Set.Icc (0 : ℝ) 1,
          oneStepRisk (m * n : ℝ) B τ h f g aStar ≤ oneStepRisk (m * n : ℝ) B τ h f g a) →
        b < aStar)) ∧
    -- (6) Unconditional fixed-step batch comparative statics (larger B pulls a* closer to b)
    (∀ B₁ B₂ τ h : ℝ, 0 < B₁ → B₁ < B₂ → 0 < τ → 0 < h →
      ∀ (S : Set ℝ) (a₁ a₂ : ℝ), a₁ ∈ S → a₂ ∈ S →
        (∀ a ∈ S, oneStepRisk (m * n : ℝ) B₁ τ h f g a₁ ≤ oneStepRisk (m * n : ℝ) B₁ τ h f g a) →
        (∀ a ∈ S, oneStepRisk (m * n : ℝ) B₂ τ h f g a₂ ≤ oneStepRisk (m * n : ℝ) B₂ τ h f g a) →
        f a₁ ≤ f a₂ ∧ g a₁ ≤ g a₂ ∧ a₂ ≤ a₁) ∧
    -- (7) Exact LR-optimized batch-size no-go theorem
    (∀ B₁ > 0, ∀ B₂ > 0, ∀ τ : ℝ, ∀ S : Set ℝ, ∀ aStar ∈ S,
      ((∀ a ∈ S,
          oneStepRisk (m * n : ℝ) B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk (m * n : ℝ) B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk (m * n : ℝ) B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk (m * n : ℝ) B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a))) := by
  intro μ Rmat f g
  have hf_all := fIndepWide_pos_and_kantorovich_zero_deriv hm hmn.le Q c b hQ1 hQ2 hc
  have hg_all := gIndepWide_hasDerivAt_neg_and_strictAnti hm hmn Q c b hQ1 hQ2 hc hnonscalar hb
  have hrisk : ∀ B > 0, ∀ τ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm
        (gaussX z - h • (widePolarOp Q c a (fun i j => noisyGrad (m := m) (n := n) B τ z i j) * Rmat)) ^ 2 ∂μ =
        oneStepRisk (m * n : ℝ) B τ h f g a := by
    intro B hB τ h a
    have hr := gaussian_postStepRisk_eq_oneStepRisk (m := m) (n := n) (τ := τ) (h := h) hB
      (widePolarOp Q c a) (widePolarOp_measurable Q c a) (widePolarOp_specLe Q c a) Rmat
    exact hr.trans (by dsimp only [oneStepRisk, f, g, fIndepWide, gIndepWide])
  refine ⟨fun B hB τ i j => noisyGrad_posterior_condExp hB i j, hrisk,
    ⟨hf_all.2.1, hf_all.2.2⟩,
    ⟨hg_all.1, hg_all.2.2.2, fun a => ⟨hg_all.2.1 a, hg_all.2.2.1 a⟩⟩,
    ?_, ?_, ?_⟩
  · intro B hB τ h hh
    constructor
    · intro a₁ ha₁
      have hα_pos : 0 < batchSignalFactor B τ := (show 0 < batchSignalFactor B τ by unfold batchSignalFactor; positivity)
      have hRd : HasDerivAt (fun a => oneStepRisk (m * n : ℝ) B τ h f g a)
          ((h ^ 2 / 2) * gDerivWide (m := m) Q c b b) b := by
        have h1 : HasDerivAt (fun a => (m * n : ℝ) / 2 - h * batchSignalFactor B τ * f a) 0 b := by
          simpa using ((hf_all.2.2.const_mul (h * batchSignalFactor B τ)).const_sub ((m * n : ℝ) / 2))
        have h2 : HasDerivAt (fun a => h ^ 2 / 2 * g a) (h ^ 2 / 2 * gDerivWide (m := m) Q c b b) b :=
          (hg_all.2.1 b).const_mul (h ^ 2 / 2)
        simpa [oneStepRisk] using h1.add h2
      have hRd_neg : (h ^ 2 / 2) * gDerivWide (m := m) Q c b b < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (hg_all.2.2.1 b)
      have hlt_right : ∃ a₂ > b, oneStepRisk (m * n : ℝ) B τ h f g a₂ < oneStepRisk (m * n : ℝ) B τ h f g b := by
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hRd
        have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
            t⁻¹ * (oneStepRisk (m * n : ℝ) B τ h f g (b + t) - oneStepRisk (m * n : ℝ) B τ h f g b) < 0 := by
          have := hslope.eventually (gt_mem_nhds hRd_neg)
          filter_upwards [this] with t ht; simpa [smul_eq_mul] using ht
        have hev_pos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            t⁻¹ * (oneStepRisk (m * n : ℝ) B τ h f g (b + t) - oneStepRisk (m * n : ℝ) B τ h f g b) < 0 :=
          hev.filter_mono (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
        have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        obtain ⟨t, ht_neg, ht_pos⟩ := (hev_pos.and self_mem_nhdsWithin).exists
        refine ⟨b + t, by linarith, ?_⟩
        have hsub : oneStepRisk (m * n : ℝ) B τ h f g (b + t) - oneStepRisk (m * n : ℝ) B τ h f g b < 0 := by
          have ht0 : 0 < t := ht_pos
          have := mul_lt_mul_of_pos_left ht_neg ht0
          field_simp [ht0.ne'] at this; linarith
        linarith
      obtain ⟨a₂, ha₂_gt, ha₂_lt⟩ := hlt_right
      refine ⟨a₂, ha₂_gt, lt_of_lt_of_le ha₂_lt ?_⟩
      unfold oneStepRisk
      have h1 : f a₁ ≤ f b := (hf_all.2.1 a₁).2
      have h2 : g b ≤ g a₁ := hg_all.2.2.2.antitone ha₁
      nlinarith [mul_pos hh hα_pos, sq_nonneg h]
    · intro hb0 hb1 aStar haStar hmin
      exact (wide_risk_minimizer_strictly_gt_b (mn := (m * n : ℝ)) (B := B) (τ := τ) hh hb0 hb1
        (fun a _ => (hf_all.2.1 a).2) hf_all.2.2
        (fun a ha => hg_all.2.2.2.antitone ha.2) (hg_all.2.1 b) (hg_all.2.2.1 b)).2.2.2 aStar haStar hmin
  · intro B₁ B₂ τ h hB1 hB12 hτ hh S a₁ a₂ ha1 ha2 hmin1 hmin2
    have hcs := fixed_step_batch_comparative_statics hB1 hB12 hτ hh ha1 ha2 hmin1 hmin2
    refine ⟨hcs.1, hcs.2.1, ?_⟩
    by_contra hgt; push_neg at hgt
    exact not_lt_of_ge hcs.2.1 (hg_all.2.2.2 hgt)
  · intro B₁ hB1 B₂ hB2 τ S aStar haStar
    exact ((lr_optimized_batch_size_nogo (mn := (m * n : ℝ)) (τ := τ) (f := f) (g := g)
      hB1 hB2).2 S aStar (fun a _ => ⟨(hf_all.2.1 a).1, hg_all.1 a⟩) haStar).2

/-! ### 5. General Tall/Square `1 ≤ n ≤ m` `FULL_TARGET` Theorem -/

/-- Canonical tall/square polar factor `polar(M * C^{1/2 - a})` satisfying `Pᵀ * P = I_n`
on the full-column-rank event `{(Aᵀ A).det ≠ 0}`. -/
noncomputable def tallPolarOp {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ)))ᵀ

lemma tallPolarOp_measurable {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ) :
    ∀ i j, Measurable (fun M : Fin m → Fin n → ℝ => tallPolarOp Q c a M i j) := by
  have hmul_m : Measurable (fun M : Fin m → Fin n → ℝ =>
      O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ) := by
    refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i => ?_
    change Measurable fun M : Fin m → Fin n → ℝ =>
      ∑ l : Fin n, M i l * scaleMat Q c (1 / 2 - a) l j
    exact Finset.measurable_sum _ fun l _ =>
      ((measurable_pi_apply l).comp (measurable_pi_apply i)).mul measurable_const
  have hp_m := (measurable_polarMat n m).comp hmul_m
  intro i j
  exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hp_m)

lemma tallPolarOp_specLe {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ) :
    SpecLe (tallPolarOp Q c a M) 1 := by
  unfold tallPolarOp
  set U : Mat n m := O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a))ᵀ
  by_cases hU : U ∈ fullRankSet n m
  · exact specLe_transpose (isRectPolar_polarMat hU).spec_le_one
  · have hp0 : (O46WidePolarMatrixAe.toMat (polarMat U))ᵀ = 0 := by
      unfold polarMat; dsimp only
      have hU' : ¬(O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 := hU
      rw [if_neg hU']; rfl
    rw [hp0]
    exact ⟨by norm_num, fun v => by simp [dotProduct, Matrix.zero_mulVec]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _⟩

lemma tallPolarOp_isRectPolar {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (a : ℝ)
    (M : Fin m → Fin n → ℝ)
    (hdet : let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a); (Aᵀ * A).det ≠ 0) :
    let A := O46WidePolarMatrixAe.toMat M * scaleMat Q c (1 / 2 - a)
    let P := tallPolarOp Q c a M
    Pᵀ * P = 1 ∧ IsRectPolar A P (Pᵀ * A) := by
  intro A P
  have hU : O46WidePolarMatrixAe.ofMat Aᵀ ∈ fullRankSet n m := by
    change (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat Aᵀ) *
      (O46WidePolarMatrixAe.toMat (O46WidePolarMatrixAe.ofMat Aᵀ))ᵀ).det ≠ 0
    rw [O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_transpose]
    exact hdet
  have hPPT : O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat Aᵀ)) *
      (O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat Aᵀ)))ᵀ = 1 :=
    polarMat_mul_transpose hU
  have hPTP : Pᵀ * P = 1 := by
    change ((O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat Aᵀ)))ᵀ)ᵀ *
      (O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat Aᵀ)))ᵀ = 1
    rw [Matrix.transpose_transpose]; exact hPPT
  have hG_spd : IsSPD (Aᵀ * A) := by
    have h := isSPD_gram (U := Aᵀ) (by rw [Matrix.transpose_transpose]; exact hdet)
    rwa [Matrix.transpose_transpose] at h
  have hsq := spdSqrt_spec hG_spd
  have hdetX : (spdSqrt (Aᵀ * A)).det ≠ 0 := by
    intro h0; have h := congrArg Matrix.det hsq.2
    rw [Matrix.det_mul, h0, zero_mul] at h; exact hdet h.symm
  have hP_eq : P = A * (spdSqrt (Aᵀ * A))⁻¹ := by
    dsimp only [P, tallPolarOp]; unfold polarMat
    simp only [O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_transpose]
    rw [if_pos hdet, O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSPD_inv hsq.1).1]
  have hSA : Pᵀ * A = spdSqrt (Aᵀ * A) := by
    calc Pᵀ * A = (spdSqrt (Aᵀ * A))⁻¹ * (Aᵀ * A) := by
          rw [hP_eq, Matrix.transpose_mul, (isSPD_inv hsq.1).1, Matrix.mul_assoc]
      _ = (spdSqrt (Aᵀ * A))⁻¹ * (spdSqrt (Aᵀ * A) * spdSqrt (Aᵀ * A)) := by
          conv_lhs => arg 2; rw [← hsq.2]
      _ = spdSqrt (Aᵀ * A) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.one_mul]
  have hS_psd : IsPSD (Pᵀ * A) := by
    rw [hSA]
    exact ⟨hsq.1.1, fun v => if hv : v = 0 then by simp [hv] else (hsq.1.2 v hv).le⟩
  have hPS : P * (Pᵀ * A) = A := by
    rw [hSA, hP_eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetX), Matrix.mul_one]
  exact ⟨hPTP, ⟨tallPolarOp_specLe Q c a M, hS_psd, hPS.symm, by rw [hPTP, Matrix.one_mul]⟩⟩

noncomputable def fIndepTall {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b))
    ∂(stdGaussMeasure (m * n + m * n))

noncomputable def gIndepTall {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, frobNorm (tallPolarOp Q c a (fun i j => gaussX z i j) * scaleMat Q c (1 / 2 - b)) ^ 2
    ∂(stdGaussMeasure (m * n + m * n))

set_option maxHeartbeats 800000 in
/-- **M37 Tall/Square `FULL_TARGET` (`m37_tall_square_gaussian_full_target`)**:
For **every** tall/square shape `1 ≤ n ≤ m`, **every** orthogonal `Q ∈ O(n)`, **every** positive
non-scalar spectrum `c : Fin n → ℝ`, and **every** `b : ℝ`:
1. Exact Bayesian posterior & exact `oneStepRisk` identification;
2. `gIndepTall a = ∑ j, c j ^ (1 - 2 * b)` is strictly constant in `a`;
3. `fIndepTall a < fIndepTall b` strictly for every `a ≠ b`;
4. `a = b` is the **unique global minimizer** of `R_B(·, h)` on all of `ℝ` for every `B > 0, τ, h > 0`! -/
theorem m37_tall_square_gaussian_full_target {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (b : ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    (hnonscalar : ∃ i₀ j₀ : Fin n, c i₀ ≠ c j₀) :
    let μ := stdGaussMeasure (m * n + m * n)
    let Rmat := scaleMat Q c (1 / 2 - b)
    let f := fIndepTall (m := m) Q c b
    let g := gIndepTall (m := m) Q c b
    (∀ B > 0, ∀ τ : ℝ, ∀ i : Fin m, ∀ j : Fin n,
      μ[fun z => gaussX z i j | matComap (noisyGrad (m := m) (n := n) B τ)] =ᵐ[μ]
        fun z => batchSignalFactor B τ * noisyGrad B τ z i j) ∧
    (∀ B > 0, ∀ τ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm
        (gaussX z - h • (tallPolarOp Q c a (fun i j => noisyGrad (m := m) (n := n) B τ z i j) * Rmat)) ^ 2 ∂μ =
        oneStepRisk (m * n : ℝ) B τ h f g a) ∧
    (∀ a : ℝ, g a = ∑ j : Fin n, c j ^ (1 - 2 * b)) ∧
    (∀ a : ℝ, a ≠ b → f a < f b) ∧
    (∀ B > 0, ∀ τ h : ℝ, 0 < h → ∀ a : ℝ, a ≠ b →
      oneStepRisk (m * n : ℝ) B τ h f g b < oneStepRisk (m * n : ℝ) B τ h f g a) := by
  intro μ Rmat f g
  have hfull_col : ∀ a : ℝ, ∀ᵐ z ∂μ,
      let A := gaussX z * scaleMat Q c (1 / 2 - a)
      (Aᵀ * A).det ≠ 0 := fun a => by
    have h1 := noisyGrad_as_full_col_rank (m := m) (n := n) hnm (B := 1) (τ := 0) (a := a)
      zero_lt_one Q c hQ1 hQ2 hc
    filter_upwards [h1] with z hz
    have hN : noisyGrad (m := m) (n := n) 1 0 z = gaussX z := by
      funext i j; simp [noisyGrad, batchSignalFactor]
    simpa [scaleMat, hN] using hz.ne_zero
  have hg_const : ∀ a : ℝ, g a = ∑ j : Fin n, c j ^ (1 - 2 * b) := fun a => by
    unfold g gIndepTall
    have hpt : ∀ᵐ z ∂μ,
        frobNorm (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat) ^ 2 =
          ∑ j : Fin n, c j ^ (1 - 2 * b) := by
      filter_upwards [hfull_col a] with z hz
      have hPTP := (tallPolarOp_isRectPolar Q c a (gaussX z) hz).1
      have hfn : frobNorm (tallPolarOp Q c a (gaussX z) * Rmat) ^ 2 =
          Matrix.trace ((tallPolarOp Q c a (gaussX z) * Rmat)ᵀ * (tallPolarOp Q c a (gaussX z) * Rmat)) := by
        unfold frobNorm frobInner
        exact Real.sq_sqrt (by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      rw [hfn, Matrix.transpose_mul, scaleMat_transpose,
        show Rmat * (tallPolarOp Q c a (gaussX z))ᵀ * (tallPolarOp Q c a (gaussX z) * Rmat) =
          Rmat * ((tallPolarOp Q c a (gaussX z))ᵀ * tallPolarOp Q c a (gaussX z)) * Rmat by
          simp only [Matrix.mul_assoc],
        hPTP, Matrix.mul_one, scaleMat_mul hQ2 hc]
      unfold scaleMat orthDiag
      calc Matrix.trace (Q * Matrix.diagonal (fun j => c j ^ ((1 / 2 - b) + (1 / 2 - b))) * Qᵀ)
          = Matrix.trace (Matrix.diagonal (fun j => c j ^ (1 - 2 * b)) * (Qᵀ * Q)) := by
              rw [show (1 / 2 - b) + (1 / 2 - b) = 1 - 2 * b by ring]
              simpa [Matrix.mul_assoc] using
                Matrix.trace_mul_comm Q (Matrix.diagonal (fun j => c j ^ (1 - 2 * b)) * Qᵀ)
        _ = ∑ j : Fin n, c j ^ (1 - 2 * b) := by rw [hQ2, Matrix.mul_one]; simp [Matrix.trace, Matrix.diag]
    rw [integral_congr_ae hpt]; simp
  have hf_strict : ∀ a : ℝ, a ≠ b → f a < f b := fun a hne_ab => by
    rcases hnonscalar with ⟨i₀, j₀, hne_c⟩
    -- Polynomial `(Mᵀ M)_{i₀, j₀}` is nonzero since `n ≤ m` (`M = E_{0, i₀} + E_{0, j₀}`)
    let polyOff : MvPolynomial (Fin (m * n + m * n)) ℝ :=
      ∑ r : Fin m, MvPolynomial.X (eIdx (m := m) (n := n) (N := n) r i₀) *
        MvPolynomial.X (eIdx (m := m) (n := n) (N := n) r j₀)
    have hpoly_ne : polyOff ≠ 0 := by
      intro h0
      let z0 : Fin (m * n + m * n) → ℝ := fun t =>
        if t = eIdx (m := m) (n := n) (N := n) ⟨0, by omega⟩ i₀ ∨
           t = eIdx (m := m) (n := n) (N := n) ⟨0, by omega⟩ j₀ then 1 else 0
      have hev := congrArg (MvPolynomial.eval z0) h0
      simp only [polyOff, map_sum, map_mul, MvPolynomial.eval_X, map_zero] at hev
      have hterm0 : z0 (eIdx ⟨0, by omega⟩ i₀) * z0 (eIdx ⟨0, by omega⟩ j₀) = 1 := by
        simp [z0]
      have hother : ∀ r : Fin m, r ≠ ⟨0, by omega⟩ →
          z0 (eIdx (m := m) (n := n) (N := n) r i₀) * z0 (eIdx (m := m) (n := n) (N := n) r j₀) = 0 := by
        intro r hr
        have h1 : eIdx (m := m) (n := n) (N := n) r i₀ ≠ eIdx (m := m) (n := n) (N := n) ⟨0, by omega⟩ i₀ := by
          intro h; apply hr; apply Fin.ext
          have hv := congrArg Fin.val h; simp [eIdx, finProdFinEquiv] at hv
          rcases hv with hn0 | hr0
          · omega
          · exact hr0
        have h2 : eIdx (m := m) (n := n) (N := n) r i₀ ≠ eIdx (m := m) (n := n) (N := n) ⟨0, by omega⟩ j₀ := by
          intro h; apply hr; apply Fin.ext
          have hv := congrArg Fin.val h; simp [eIdx, finProdFinEquiv] at hv
          by_contra hrne
          have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hrne
          nlinarith [i₀.isLt, j₀.isLt]
        simp [z0, h1, h2]
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun r _ hr => hother r hr) (fun h => (h (Finset.mem_univ _)).elim)] at hev
      linarith
    have hae_off : ∀ᵐ z ∂μ,
        let A_b := gaussX z * scaleMat Q c (1 / 2 - b)
        (Qᵀ * (A_bᵀ * A_b) * Q) i₀ j₀ ≠ 0 := by
      have hnull := stdGaussMeasure_mvPoly_zero_null polyOff hpoly_ne
      have hpre : orthRightEquiv (m := m) Q hQ1 hQ2 ⁻¹' {z | MvPolynomial.eval z polyOff = 0}ᶜ ∈ ae μ := by
        rw [mem_ae_iff]
        have h1 := (orthRightEquiv_measurePreserving (m := m) Q hQ1 hQ2).quasiMeasurePreserving.preimage_null hnull
        simpa [Set.preimage_compl] using h1
      filter_upwards [hpre] with z hz
      have hne0 : MvPolynomial.eval (orthRightEquiv (m := m) Q hQ1 hQ2 z) polyOff ≠ 0 := hz
      have hev_eq : MvPolynomial.eval (orthRightEquiv (m := m) Q hQ1 hQ2 z) polyOff =
          ((gaussX z * Q)ᵀ * (gaussX z * Q)) i₀ j₀ := by
        simp only [polyOff, map_sum, map_mul, MvPolynomial.eval_X, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hX := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => (M r i₀, M r j₀))
          (gaussX_orthRightEquiv (m := m) Q hQ1 hQ2 z)
        simpa [gaussX, gaussE, Matrix.of_apply, one_mul] using
          congrArg (fun p : ℝ × ℝ => p.1 * p.2) hX
      rw [hev_eq] at hne0
      have hQ_eq : (Qᵀ * ((gaussX z * scaleMat Q c (1 / 2 - b))ᵀ * (gaussX z * scaleMat Q c (1 / 2 - b))) * Q) i₀ j₀ =
          c i₀ ^ (1 / 2 - b) * c j₀ ^ (1 / 2 - b) * ((gaussX z * Q)ᵀ * (gaussX z * Q)) i₀ j₀ := by
        have hM : Qᵀ * ((gaussX z * scaleMat Q c (1 / 2 - b))ᵀ * (gaussX z * scaleMat Q c (1 / 2 - b))) * Q =
            Matrix.diagonal (fun j => c j ^ (1 / 2 - b)) *
              ((gaussX z * Q)ᵀ * (gaussX z * Q)) *
              Matrix.diagonal (fun j => c j ^ (1 / 2 - b)) := by
          set D := Matrix.diagonal (fun j => c j ^ (1 / 2 - b))
          have hS : scaleMat Q c (1 / 2 - b) = Q * D * Qᵀ := rfl
          have hST : (scaleMat Q c (1 / 2 - b))ᵀ = Q * D * Qᵀ := scaleMat_transpose Q c (1 / 2 - b)
          rw [Matrix.transpose_mul, hST, hS]
          calc Qᵀ * (Q * D * Qᵀ * (gaussX z)ᵀ * (gaussX z * (Q * D * Qᵀ))) * Q
              = (Qᵀ * Q) * D * (Qᵀ * (gaussX z)ᵀ) * (gaussX z * Q) * D * (Qᵀ * Q) := by
                  simp only [Matrix.mul_assoc]
            _ = D * ((gaussX z * Q)ᵀ * (gaussX z * Q)) * D := by
                  rw [hQ2, Matrix.one_mul, Matrix.mul_one, ← Matrix.transpose_mul]
                  simp only [Matrix.mul_assoc]
        rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
      dsimp only; rw [hQ_eq]
      exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (hc i₀) _).ne' (Real.rpow_pos_of_pos (hc j₀) _).ne') hne0
    have hint_a := integrable_frobInner_gaussX_PR (m := m) (n := n)
      (tallPolarOp (m := m) Q c a) (tallPolarOp_measurable (m := m) Q c a) (tallPolarOp_specLe (m := m) Q c a) Rmat
    have hint_b := integrable_frobInner_gaussX_PR (m := m) (n := n)
      (tallPolarOp (m := m) Q c b) (tallPolarOp_measurable (m := m) Q c b) (tallPolarOp_specLe (m := m) Q c b) Rmat
    have hpt_le : ∀ᵐ z ∂μ,
        frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat) ≤
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) := by
      filter_upwards [hfull_col b] with z hz_b
      have hpol_b : (tallPolarOp Q c b (gaussX z))ᵀ * tallPolarOp Q c b (gaussX z) = 1 ∧
          IsRectPolar (gaussX z * Rmat) (tallPolarOp Q c b (gaussX z))
            ((tallPolarOp Q c b (gaussX z))ᵀ * (gaussX z * Rmat)) :=
        tallPolarOp_isRectPolar Q c b (gaussX z) hz_b
      have hsh : ∀ P : Matrix (Fin m) (Fin n) ℝ,
          frobInner (gaussX z) (P * Rmat) = frobInner (gaussX z * Rmat) P := fun P => by
        unfold frobInner
        calc Matrix.trace ((gaussX z)ᵀ * (P * Rmat))
            = Matrix.trace (((gaussX z)ᵀ * P) * Rmat) := by rw [← Matrix.mul_assoc]
          _ = Matrix.trace (Rmat * ((gaussX z)ᵀ * P)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Rmat * (gaussX z)ᵀ) * P) := by rw [← Matrix.mul_assoc]
          _ = Matrix.trace ((gaussX z * Rmat)ᵀ * P) := by rw [Matrix.transpose_mul, scaleMat_transpose]
      have h1 := (rect_polar_vonNeumann_duality hpol_b.2).2.1
        (tallPolarOp Q c a (gaussX z)) (tallPolarOp_specLe Q c a (gaussX z))
      have h2 := (rect_polar_vonNeumann_duality hpol_b.2).1
      rw [hsh, hsh]
      exact h1.trans_eq h2.symm
    have hpt_lt : ∀ᵐ z ∂μ,
        frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat) <
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) := by
      filter_upwards [hfull_col a, hfull_col b, hae_off, hpt_le] with z hz_a hz_b hoff hle
      refine lt_of_le_of_ne hle ?_
      intro heq0
      set A_a : Matrix (Fin m) (Fin n) ℝ := gaussX z * scaleMat Q c (1 / 2 - a)
      set A_b : Matrix (Fin m) (Fin n) ℝ := gaussX z * scaleMat Q c (1 / 2 - b)
      set P_a : Matrix (Fin m) (Fin n) ℝ := tallPolarOp Q c a (gaussX z)
      set P_b : Matrix (Fin m) (Fin n) ℝ := tallPolarOp Q c b (gaussX z)
      set S_a : Matrix (Fin n) (Fin n) ℝ := P_aᵀ * A_a
      set S_b : Matrix (Fin n) (Fin n) ℝ := P_bᵀ * A_b
      have hpa : P_aᵀ * P_a = 1 ∧ IsRectPolar A_a P_a S_a :=
        tallPolarOp_isRectPolar Q c a (gaussX z) hz_a
      have hpb : P_bᵀ * P_b = 1 ∧ IsRectPolar A_b P_b S_b :=
        tallPolarOp_isRectPolar Q c b (gaussX z) hz_b
      have hsh : ∀ P : Matrix (Fin m) (Fin n) ℝ,
          frobInner (gaussX z) (P * Rmat) = frobInner A_b P := fun P => by
        unfold frobInner
        calc Matrix.trace ((gaussX z)ᵀ * (P * Rmat))
            = Matrix.trace (((gaussX z)ᵀ * P) * Rmat) := by rw [← Matrix.mul_assoc]
          _ = Matrix.trace (Rmat * ((gaussX z)ᵀ * P)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((Rmat * (gaussX z)ᵀ) * P) := by rw [← Matrix.mul_assoc]
          _ = Matrix.trace (A_bᵀ * P) := by
                dsimp only [A_b, Rmat]; rw [Matrix.transpose_mul, scaleMat_transpose]
      have htr_b_eq : frobInner A_b P_b = Matrix.trace S_b :=
        (rect_polar_vonNeumann_duality hpb.2).1
      have heq : frobInner A_b P_a = Matrix.trace S_b := by
        have h0 : frobInner A_b P_a = frobInner A_b P_b :=
          (hsh P_a).symm.trans (heq0.trans (hsh P_b))
        exact h0.trans htr_b_eq
      -- Spectral decomposition of SPD `S_b` proves `P_a = P_b`!
      have hSb_spd : IsSPD S_b := by
        have hG_spd : IsSPD (A_bᵀ * A_b) := by
          have h := isSPD_gram (U := A_bᵀ) (by rw [Matrix.transpose_transpose]; exact hz_b)
          rwa [Matrix.transpose_transpose] at h
        have hsq := spdSqrt_spec hG_spd
        have hdetX : (spdSqrt (A_bᵀ * A_b)).det ≠ 0 := by
          intro h0; have h := congrArg Matrix.det hsq.2
          rw [Matrix.det_mul, h0, zero_mul] at h; exact hz_b h.symm
        have hPb_eq : P_b = A_b * (spdSqrt (A_bᵀ * A_b))⁻¹ := by
          have hdet_b' : (A_bᵀ * A_b).det ≠ 0 := hz_b
          have htmp : P_b = (O46WidePolarMatrixAe.toMat (if (A_bᵀ * A_b).det ≠ 0 then
              O46WidePolarMatrixAe.ofMat ((spdSqrt (A_bᵀ * A_b))⁻¹ * A_bᵀ) else 0))ᵀ := by
            dsimp only [P_b, tallPolarOp]; unfold polarMat
            simp only [O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_transpose]
            rfl
          rw [htmp, if_pos hdet_b', O46WidePolarMatrixAe.toMat_ofMat,
            Matrix.transpose_mul, Matrix.transpose_transpose, (isSPD_inv hsq.1).1]
        have hSeq : S_b = spdSqrt (A_bᵀ * A_b) := by
          have hmul : A_bᵀ * A_b = spdSqrt (A_bᵀ * A_b) * spdSqrt (A_bᵀ * A_b) := hsq.2.symm
          dsimp only [S_b]
          rw [hPb_eq, Matrix.transpose_mul, (isSPD_inv hsq.1).1, Matrix.mul_assoc]
          generalize spdSqrt (A_bᵀ * A_b) = X at hdetX hmul ⊢
          rw [hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hdetX), Matrix.one_mul]
        exact hSeq ▸ hsq.1
      rcases real_symm_spectral hSb_spd.1 with ⟨V, σ, hV1, hV2, hspec⟩
      have hσ_pos : ∀ k : Fin n, 0 < σ k := fun k => by
        let vk : Fin n → ℝ := fun j => V j k
        have hvk_norm : dotProduct vk vk = 1 := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k k) hV2
          simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, vk] using this
        have hvk_ne : vk ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hvk_norm; norm_num at hvk_norm
        have hSV : S_b * V = V * Matrix.diagonal σ := by
          calc S_b * V = V * Matrix.diagonal σ * (Vᵀ * V) := by rw [hspec]; simp only [Matrix.mul_assoc]
            _ = V * Matrix.diagonal σ := by rw [hV2, Matrix.mul_one]
        have heig : S_b.mulVec vk = σ k • vk := by
          ext j; have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k) hSV
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vk, Matrix.diagonal, mul_comm] using this
        have hp := hSb_spd.2 vk hvk_ne
        rw [heig, dotProduct_smul, smul_eq_mul, hvk_norm, mul_one] at hp; exact hp
      have hgap : ∑ k : Fin n, σ k *
          dotProduct ((P_a - P_b).mulVec (fun j => V j k)) ((P_a - P_b).mulVec (fun j => V j k)) ≤ 0 := by
        have htr_id : frobInner A_b P_a = Matrix.trace (S_b * (P_bᵀ * P_a)) := by
          unfold frobInner
          rw [hpb.2.eq_mul, Matrix.transpose_mul, hpb.2.psd.1]
          simp only [Matrix.mul_assoc]
        have hsum_eq : Matrix.trace S_b - Matrix.trace (S_b * (P_bᵀ * P_a)) =
            ∑ k : Fin n, σ k * (1 - dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k))) := by
          rw [hspec, show V * Matrix.diagonal σ * Vᵀ * (P_bᵀ * P_a) =
              V * (Matrix.diagonal σ * Vᵀ * (P_bᵀ * P_a)) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm V _,
            show Matrix.trace (V * Matrix.diagonal σ * Vᵀ) = ∑ k : Fin n, σ k by
              rw [show V * Matrix.diagonal σ * Vᵀ = V * (Matrix.diagonal σ * Vᵀ) by simp only [Matrix.mul_assoc],
                Matrix.trace_mul_comm V _, Matrix.mul_assoc, hV2, Matrix.mul_one]
              simp [Matrix.trace, Matrix.diag]]
          have h2 : Matrix.trace (Matrix.diagonal σ * Vᵀ * (P_bᵀ * P_a) * V) =
              ∑ k : Fin n, σ k * dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k)) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_assoc, Matrix.diagonal_mul]
            refine Finset.sum_congr rfl fun k _ => ?_; congr 1
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
            calc ∑ l : Fin n, V l k * ∑ r : Fin m, P_b r l * ∑ s : Fin n, P_a r s * V s k
                = ∑ l : Fin n, ∑ r : Fin m, V l k * P_b r l * ∑ s : Fin n, P_a r s * V s k :=
                    Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
              _ = ∑ r : Fin m, ∑ l : Fin n, V l k * P_b r l * ∑ s : Fin n, P_a r s * V s k := Finset.sum_comm
              _ = ∑ r : Fin m, (∑ l : Fin n, P_b r l * V l k) * ∑ s : Fin n, P_a r s * V s k :=
                    Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun l _ => by ring
          rw [h2, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hzero_sum : ∑ k : Fin n, σ k * (1 - dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k))) = 0 := by
          linarith [htr_id, heq, hsum_eq]
        have hle_diff : ∀ k : Fin n,
            dotProduct ((P_a - P_b).mulVec (fun j => V j k)) ((P_a - P_b).mulVec (fun j => V j k)) ≤
              2 * (1 - dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k))) := fun k => by
          let vk : Fin n → ℝ := fun j => V j k
          have hvk_norm : dotProduct vk vk = 1 := by
            have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k k) hV2
            simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, vk] using this
          have hPa_bd : dotProduct (P_a.mulVec vk) (P_a.mulVec vk) ≤ 1 := by
            simpa [hvk_norm] using hpa.2.spec_le_one.2 vk
          have hPb_eq1 : dotProduct (P_b.mulVec vk) (P_b.mulVec vk) = 1 := by
            have h1 : dotProduct (P_b.mulVec vk) (P_b.mulVec vk) = dotProduct vk ((P_bᵀ * P_b).mulVec vk) := by
              rw [← Matrix.mulVec_mulVec]; simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
              calc ∑ r : Fin m, (∑ l : Fin n, P_b r l * vk l) * ∑ s : Fin n, P_b r s * vk s
                  = ∑ r : Fin m, ∑ l : Fin n, vk l * P_b r l * ∑ s : Fin n, P_b r s * vk s :=
                      Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
                _ = ∑ l : Fin n, ∑ r : Fin m, vk l * P_b r l * ∑ s : Fin n, P_b r s * vk s := Finset.sum_comm
                _ = ∑ l : Fin n, vk l * ∑ r : Fin m, P_b r l * ∑ s : Fin n, P_b r s * vk s :=
                      Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
            rw [h1, hpb.1, Matrix.one_mulVec, hvk_norm]
          have hcomm_dp : dotProduct (P_a.mulVec vk) (P_b.mulVec vk) = dotProduct (P_b.mulVec vk) (P_a.mulVec vk) :=
            dotProduct_comm _ _
          change dotProduct ((P_a - P_b).mulVec vk) ((P_a - P_b).mulVec vk) ≤
            2 * (1 - dotProduct (P_b.mulVec vk) (P_a.mulVec vk))
          simp only [Matrix.sub_mulVec, dotProduct_sub, sub_dotProduct]
          linarith [hPa_bd, hPb_eq1, hcomm_dp]
        calc ∑ k : Fin n, σ k * dotProduct ((P_a - P_b).mulVec (fun j => V j k)) ((P_a - P_b).mulVec (fun j => V j k))
            ≤ ∑ k : Fin n, σ k * (2 * (1 - dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k)))) :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle_diff k) (hσ_pos k).le
          _ = 2 * ∑ k : Fin n, σ k * (1 - dotProduct (P_b.mulVec (fun j => V j k)) (P_a.mulVec (fun j => V j k))) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hzero_sum, mul_zero]
      have hPa_eq_Pb : P_a = P_b := by
        have hzero : ∀ k : Fin n, (P_a - P_b).mulVec (fun j => V j k) = 0 := fun k => by
          have hterm_nn : ∀ r : Fin n, 0 ≤ σ r *
              dotProduct ((P_a - P_b).mulVec (fun j => V j r)) ((P_a - P_b).mulVec (fun j => V j r)) :=
            fun r => mul_nonneg (hσ_pos r).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          have h0 : σ k * dotProduct ((P_a - P_b).mulVec (fun j => V j k)) ((P_a - P_b).mulVec (fun j => V j k)) = 0 :=
            le_antisymm (le_trans (Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_univ k)) hgap) (hterm_nn k)
          have hdp0 : dotProduct ((P_a - P_b).mulVec (fun j => V j k)) ((P_a - P_b).mulVec (fun j => V j k)) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (hσ_pos k).ne'
          ext i; by_contra hne0
          have hpos := Finset.sum_pos' (fun r _ => mul_self_nonneg ((P_a - P_b).mulVec (fun j => V j k) r))
            ⟨i, Finset.mem_univ _, mul_self_pos.mpr hne0⟩
          change ∑ r : Fin m, (P_a - P_b).mulVec (fun j => V j k) r * (P_a - P_b).mulVec (fun j => V j k) r = 0 at hdp0
          linarith
        have hmul0 : (P_a - P_b) * V = 0 := by
          ext i k; have := congrFun (hzero k) i
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        have hsub0 : P_a - P_b = 0 := by
          calc P_a - P_b = ((P_a - P_b) * V) * Vᵀ := by rw [Matrix.mul_assoc, hV1, Matrix.mul_one]
            _ = 0 := by rw [hmul0, Matrix.zero_mul]
        exact sub_eq_zero.mp hsub0
      -- `P_a = P_b` forces `S_b` (hence `A_bᵀ A_b = S_b²`) to commute with `D = C^{b - a}`, contradicting `hoff`!
      set D := scaleMat Q c (b - a)
      have hAa_eq : A_a = A_b * D := by
        dsimp only [A_a, A_b, D]
        rw [Matrix.mul_assoc, scaleMat_mul hQ2 hc, show (1 / 2 - b) + (b - a) = 1 / 2 - a by ring]
      have hSa_eq : S_a = S_b * D := by
        calc S_a = P_aᵀ * A_a := rfl
          _ = P_bᵀ * (A_b * D) := by rw [hPa_eq_Pb, hAa_eq]
          _ = (P_bᵀ * A_b) * D := (Matrix.mul_assoc _ _ _).symm
          _ = S_b * D := rfl
      have hcomm1 : S_b * D = D * S_b := by
        have hsym := hpa.2.psd.1
        rw [hSa_eq, Matrix.transpose_mul, scaleMat_transpose, hpb.2.psd.1] at hsym
        exact hsym.symm
      have hSb_sq : S_b * S_b = A_bᵀ * A_b := by
        calc S_b * S_b = S_bᵀ * S_b := by rw [hpb.2.psd.1]
          _ = (A_bᵀ * P_b) * S_b := by dsimp only [S_b]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = A_bᵀ * (P_b * S_b) := Matrix.mul_assoc _ _ _
          _ = A_bᵀ * A_b := by rw [← hpb.2.eq_mul]
      have hcomm2 : (A_bᵀ * A_b) * D = D * (A_bᵀ * A_b) := by
        rw [← hSb_sq]
        calc S_b * S_b * D = S_b * (S_b * D) := by rw [Matrix.mul_assoc]
          _ = S_b * (D * S_b) := by rw [hcomm1]
          _ = (S_b * D) * S_b := by rw [← Matrix.mul_assoc]
          _ = D * (S_b * S_b) := by rw [hcomm1, Matrix.mul_assoc]
      have hQcomm : (Qᵀ * (A_bᵀ * A_b) * Q) * Matrix.diagonal (fun j => c j ^ (b - a)) =
          Matrix.diagonal (fun j => c j ^ (b - a)) * (Qᵀ * (A_bᵀ * A_b) * Q) := by
        calc Qᵀ * (A_bᵀ * A_b) * Q * Matrix.diagonal (fun j => c j ^ (b - a))
            = Qᵀ * ((A_bᵀ * A_b) * D) * Q := by
                dsimp only [D, scaleMat, orthDiag]
                simp only [Matrix.mul_assoc]; rw [hQ2, Matrix.mul_one]
          _ = Qᵀ * (D * (A_bᵀ * A_b)) * Q := by rw [hcomm2]
          _ = Matrix.diagonal (fun j => c j ^ (b - a)) * (Qᵀ * (A_bᵀ * A_b) * Q) := by
                dsimp only [D, scaleMat, orthDiag]
                calc Qᵀ * ((Q * Matrix.diagonal (fun j => c j ^ (b - a)) * Qᵀ) * (A_bᵀ * A_b)) * Q
                    = (Qᵀ * Q) * (Matrix.diagonal (fun j => c j ^ (b - a)) * (Qᵀ * (A_bᵀ * A_b) * Q)) := by
                        simp only [Matrix.mul_assoc]
                  _ = Matrix.diagonal (fun j => c j ^ (b - a)) * (Qᵀ * (A_bᵀ * A_b) * Q) := by
                        rw [hQ2, Matrix.one_mul]
      have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i₀ j₀) hQcomm
      dsimp only at hentry
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      have hpow_ne : c i₀ ^ (b - a) ≠ c j₀ ^ (b - a) := by
        intro hp
        rcases lt_or_gt_of_ne hne_ab with hab | hba
        · have hexp : 0 < b - a := by linarith
          rcases lt_or_gt_of_ne hne_c with hlt | hgt
          · exact ne_of_lt (Real.rpow_lt_rpow (hc i₀).le hlt hexp) hp
          · exact ne_of_gt (Real.rpow_lt_rpow (hc j₀).le hgt hexp) hp
        · have hexp : b - a < 0 := by linarith
          rcases lt_or_gt_of_ne hne_c with hlt | hgt
          · exact ne_of_gt (Real.rpow_lt_rpow_of_neg (hc i₀) hlt hexp) hp
          · exact ne_of_lt (Real.rpow_lt_rpow_of_neg (hc j₀) hgt hexp) hp
      exact hoff ((mul_eq_zero.mp (by linarith :
        (Qᵀ * (A_bᵀ * A_b) * Q) i₀ j₀ * (c j₀ ^ (b - a) - c i₀ ^ (b - a)) = 0)).resolve_right
        (sub_ne_zero.mpr hpow_ne.symm))
    have hdiff_pos : 0 < ∫ z, (frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
        frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat)) ∂μ := by
      have hdiff_nn : 0 ≤ᵐ[μ] fun z =>
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat) :=
        hpt_le.mono fun _ h => sub_nonneg.mpr h
      have hmeas_diff : Measurable (fun z =>
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat)) := by
        have hm1 : ∀ x, Measurable (fun z =>
            frobInner (gaussX z) (tallPolarOp Q c x (fun i j => gaussX z i j) * Rmat)) := fun x => by
          unfold frobInner
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
          exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
            (measurable_gaussX_entry i j).mul (Finset.measurable_sum _ fun l _ =>
              ((tallPolarOp_measurable Q c x i l).comp measurable_gaussX_fun).mul measurable_const)
        exact (hm1 b).sub (hm1 a)
      have hsub : {z | 0 < frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat)} ⊆
          Function.support (fun z => frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
            frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat)) :=
        fun z hz => ne_of_gt hz
      have hm_set := measurableSet_lt measurable_const hmeas_diff
      have hu := measure_add_measure_compl hm_set (μ := μ)
      have hc0 : μ {z | 0 < frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat)}ᶜ = 0 := by
        rw [Set.compl_setOf]; exact ae_iff.mp (hpt_lt.mono fun _ h => sub_pos.mpr h)
      rw [hc0, add_zero, measure_univ] at hu
      have h1 : μ (Function.support (fun z =>
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat))) = 1 :=
        le_antisymm prob_le_one (hu ▸ measure_mono hsub)
      have hpos_m : (0 : ENNReal) < μ (Function.support (fun z =>
          frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) -
          frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat))) := by
        rw [h1]; exact ENNReal.zero_lt_one
      exact (integral_pos_iff_support_of_nonneg_ae hdiff_nn (hint_b.sub hint_a)).mpr hpos_m
    have hsub_eq := integral_sub hint_b hint_a
    have hlt_sub : 0 < ∫ z, frobInner (gaussX z) (tallPolarOp Q c b (fun i j => gaussX z i j) * Rmat) ∂μ -
        ∫ z, frobInner (gaussX z) (tallPolarOp Q c a (fun i j => gaussX z i j) * Rmat) ∂μ := by
      rwa [← hsub_eq]
    exact sub_pos.mp hlt_sub
  refine ⟨fun B hB τ i j => noisyGrad_posterior_condExp hB i j, ?_, hg_const, hf_strict, ?_⟩
  · intro B hB τ h a
    have hr := gaussian_postStepRisk_eq_oneStepRisk (m := m) (n := n) (τ := τ) (h := h) hB
      (tallPolarOp Q c a) (tallPolarOp_measurable Q c a) (tallPolarOp_specLe Q c a) Rmat
    exact hr.trans (by dsimp only [oneStepRisk, f, g, fIndepTall, gIndepTall])
  · intro B hB τ h hh a hne_ab
    have hα : 0 < batchSignalFactor B τ := (show 0 < batchSignalFactor B τ by unfold batchSignalFactor; positivity)
    have h1 := hf_strict a hne_ab
    have h2 : g a = g b := by rw [hg_const a, hg_const b]
    unfold oneStepRisk; rw [h2]; nlinarith [mul_pos hh hα]

end TheoryLab.NNSubRiemannian.M37WidePolarGeneral
