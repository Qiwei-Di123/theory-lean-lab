import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D48WishartConcentrationAndRidgeStability
import TheoryLab.NNSubRiemannian.M39SameBatchGeneralTarget

/-!
# M41 (`M-1` | `D48 × M39-R`):
# Random-Batch Gaussian Wishart Polar Shrinkage Concentration,
# Unconditional High-Probability Exponent Localization & `O(1/N)` Asymptotic Law

Closes the #1 remaining open gap of `FRAMEWORK.md` **`M-1`** (*"random Wishart `X` distribution
integration"*), directly bridging **`D48`** (`wishart_anisotropic_opNorm_concentration` on genuine
Mathlib Lebesgue-density `stdGaussMeasure (N * n)`) into **`M39-R`**
(`m39_tall_square_gaussian_full_target` & `m39_wide_gaussian_full_target`):

1. **Exact Two-Sided MVT Bound for `pairShrinkSlope` (`pairShrinkSlope_mvt_bounds`)**:
   For ALL `0 < s₁ < s₂` and `δ > 0`, applying the Mean Value Theorem to `u ↦ log(exp u + δ)`
   on `[log s₁, log s₂]` gives the **gap-independent** strict sandwich:
   `s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ)`.
   Consequently, `pMinEig` and `pMaxEig` lie strictly inside
   `(s_lo / (s_lo + δ), s_hi / (s_hi + δ))` whenever `∀ j, s_lo ≤ s_j ≤ s_hi`.

2. **Eigenvalue Interval & Non-Scalarity Under Operator-Norm Perturbation**:
   - `eigs_in_band_and_nonscalar_of_opNorm`: For any real symmetric `S, Σ` with
     `λ_min ≤ vᵀ Σ v ≤ λ_max` (for unit `v`), unit eigenvectors realizing `λ_min < λ_max`,
     and `OpNormLe (S - Σ) η` with `η < min(λ_min, (λ_max - λ_min) / 2)`:
     * Every eigenvalue `s_j` of any orthogonal diagonalization `S = Q diag(s) Qᵀ` satisfies
       `0 < λ_min - η ≤ s_j ≤ λ_max + η`;
     * `S` is automatically **non-scalar** (`∃ i j, s_i < s_j`)!

3. **Unconditional High-Probability Random-Batch `M39-R` Theorems (`stdGaussMeasure (N * n)`)**:
   With random batch `X(z) = (matOfVec N n z * Σ^{1/2})ᵀ : Matrix (Fin n) (Fin N) ℝ`,
   confidence `s ≥ 0`, `x = n log 9 + s`, `ε = 2(2√(x/N) + 2x/N)`, `η = L_Σ ε`,
   and `δ_N = σ_ε² / (N σ_w²)`:
   - **`m41_random_wishart_tall_polar_hp`** (`1 ≤ n ≤ m`, all `b : ℝ`, `η < min(λ_min, (λ_max - λ_min)/2)`):
     With probability `≥ 1 - 2 e^{-s}` over `z ~ stdGaussMeasure (N * n)`, `S_N(z)` is SPD and
     non-scalar, `M39-R` holds in full for `X(z)`, and **every** global minimizer `a*` (for any
     `h > 0`) satisfies the **population-only** band
     `b + (λ_min - η) / (λ_min - η + δ_N) < a* < b + (λ_max + η) / (λ_max + η + δ_N)`!
   - **`m41_random_wishart_wide_polar_hp`** (`1 ≤ m < n`, `b ≥ 0`, same condition):
     With probability `≥ 1 - 2 e^{-s}` over `z ~ stdGaussMeasure (N * n)`, `M39-R` holds in full
     for `X(z)`, giving `p_lo < a* < p_hi` at `b = 0` and strict downward correction
     `a* < b + (λ_max + η) / (λ_max + η + δ_N)` at `b > 0` for BOTH fixed `h > 0` and LR-optimized
     expected risk!
   - **Exact `O(1/N)` Asymptotic Gap (`1 - δ_N / (λ_min - η + δ_N) < a* - b < 1`)**: immediate from
     the population lower/upper bounds for all tall/square and `b = 0` wide batches!

4. **Concrete Witness (`m41_random_wishart_polar_witness`)**:
   `n = 2, N = 70000, s = 2, Σ = diag(4, 1)` (`λ_min = 1, λ_max = 4, L_Σ = 4`), `σ_w = σ_ε = 1`
   (`δ_N = 1/70000`, `4 ε < 1/2`, so `λ_min - η > 1/2`, `λ_max + η < 9/2`, `2 η < 3`):
   proves that with probability **`≥ 1 - 2 e^{-2}`** over `z ~ stdGaussMeasure 140000`,
   the tall (`m = 2, b = 1/2`) same-batch polar exponent obeys the sharp population-level band
   (`35000/35001 < pairShrinkSlope < 1` and `1/2 + (1-η)/(1-η+1/70000) < a* < 1/2 + (4+η)/(4+η+1/70000)`).
-/

open scoped BigOperators Matrix
open MeasureTheory
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D47AnisoPriorBLT
open TheoryLab.NNSubRiemannian.D48WishartRidge
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.M37WidePolarGeneral
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.M39SameBatchGeneral

namespace TheoryLab.NNSubRiemannian.M41WishartPolar

/-! ### 1. Gap-Independent MVT Sandwich for `pairShrinkSlope` & `pMinEig`/`pMaxEig` -/

/-- **Sharp Gap-Independent MVT Sandwich (`0 < s₁ < s₂, δ > 0`)**:
`s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ)`. -/
theorem pairShrinkSlope_mvt_bounds {s₁ s₂ δ : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    s₁ / (s₁ + δ) < pairShrinkSlope s₁ s₂ δ ∧
    pairShrinkSlope s₁ s₂ δ < s₂ / (s₂ + δ) := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ h12
  have hlog_lt : Real.log s₁ < Real.log s₂ := Real.log_lt_log hs₁ h12
  let g : ℝ → ℝ := fun u => Real.log (Real.exp u + δ)
  have hgd : ∀ u : ℝ, HasDerivAt g (Real.exp u / (Real.exp u + δ)) u := fun u => by
    have hpos : 0 < Real.exp u + δ := by linarith [Real.exp_pos u]
    have hin : HasDerivAt (fun x : ℝ => Real.exp x + δ) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).add_const δ
    have hc := (Real.hasDerivAt_log hpos.ne').comp u hin
    simpa only [div_eq_mul_inv, mul_comm] using hc
  have hcont : ContinuousOn g (Set.Icc (Real.log s₁) (Real.log s₂)) := fun u _ =>
    (hgd u).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo (Real.log s₁) (Real.log s₂)) := fun u _ =>
    (hgd u).differentiableAt.differentiableWithinAt
  obtain ⟨c, ⟨hlo, hhi⟩, hslope⟩ := exists_deriv_eq_slope g hlog_lt hcont hdiff
  have hderiv_c : deriv g c = Real.exp c / (Real.exp c + δ) := (hgd c).deriv
  have hval : (g (Real.log s₂) - g (Real.log s₁)) / (Real.log s₂ - Real.log s₁) =
      pairShrinkSlope s₁ s₂ δ := by
    dsimp only [g, pairShrinkSlope]
    rw [Real.exp_log hs₂, Real.exp_log hs₁,
        ← Real.log_div (by linarith : s₂ + δ ≠ 0) (by linarith : s₁ + δ ≠ 0),
        ← Real.log_div hs₂.ne' hs₁.ne']
  rw [hderiv_c, hval] at hslope
  have hec_lo : s₁ < Real.exp c := by rw [← Real.exp_log hs₁]; exact Real.exp_lt_exp.mpr hlo
  have hec_hi : Real.exp c < s₂ := by rw [← Real.exp_log hs₂]; exact Real.exp_lt_exp.mpr hhi
  have hmono : ∀ a b : ℝ, 0 < a → a < b → a / (a + δ) < b / (b + δ) := fun a b ha hab => by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  rw [← hslope]
  exact ⟨hmono s₁ (Real.exp c) hs₁ hec_lo, hmono (Real.exp c) s₂ (lt_trans hs₁ hec_lo) hec_hi⟩

/-- Population-level bounds on `pMinEig s δ` and `pMaxEig s δ` whenever `∀ j, sLo ≤ s j ≤ sHi`. -/
theorem pMin_pMax_in_band {n : ℕ} {s : Fin n → ℝ} {δ sLo sHi : ℝ}
    (hsLo : 0 < sLo) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (hband : ∀ j : Fin n, sLo ≤ s j ∧ s j ≤ sHi) :
    sLo / (sLo + δ) < pMinEig s δ hns ∧
    pMaxEig s δ hns < sHi / (sHi + δ) := by
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → a / (a + δ) ≤ b / (b + δ) := fun a b ha hab => by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  set P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => s p.1 < s p.2
  have hPne : P.Nonempty := by
    obtain ⟨i, j, hij⟩ := hns
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  constructor
  · change sLo / (sLo + δ) < P.inf' hPne (fun p => pairShrinkSlope (s p.1) (s p.2) δ)
    refine (Finset.lt_inf'_iff hPne).mpr fun p hp => ?_
    have hlt : s p.1 < s p.2 := (Finset.mem_filter.mp hp).2
    have h1 := hmono sLo (s p.1) hsLo (hband p.1).1
    have h2 := (pairShrinkSlope_mvt_bounds (lt_of_lt_of_le hsLo (hband p.1).1) hlt hδ).1
    exact lt_of_le_of_lt h1 h2
  · change P.sup' hPne (fun p => pairShrinkSlope (s p.1) (s p.2) δ) < sHi / (sHi + δ)
    refine (Finset.sup'_lt_iff hPne).mpr fun p hp => ?_
    have hlt : s p.1 < s p.2 := (Finset.mem_filter.mp hp).2
    have h1 := (pairShrinkSlope_mvt_bounds (lt_of_lt_of_le hsLo (hband p.1).1) hlt hδ).2
    have h2 := hmono (s p.2) sHi (lt_of_lt_of_le hsLo (hband p.2).1) (hband p.2).2
    exact lt_of_lt_of_le h1 h2

/-! ### 2. Eigenvalue Band & Non-Scalarity Under Operator-Norm Perturbation -/

private lemma dp_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dotProduct u (A.mulVec v) = dotProduct (Aᵀ.mulVec u) v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

private lemma quad_orthDiag_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (v : Fin n → ℝ) :
    dotProduct v ((orthDiag Q s).mulVec v) =
      ∑ j : Fin n, s j * (Qᵀ.mulVec v j) ^ 2 := by
  dsimp only [orthDiag]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      dp_mulVec_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma abs_quad_diff_le_opNorm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hOp : OpNormLe M η) (v : Fin n → ℝ) (hv : euclNormSq v = 1) :
    |dotProduct v (M.mulVec v)| ≤ η := by
  have hcs := abs_dotProduct_le_euclNorm_mul v (M.mulVec v)
  have hnorm_v : euclNorm v = 1 := by
    rw [euclNorm, hv, Real.sqrt_one]
  have hmv := hOp v
  rw [hnorm_v, mul_one] at hmv
  rw [hnorm_v, one_mul] at hcs
  exact hcs.trans hmv

/-- **Spectral Perturbation Band & Automatic Non-Scalarity (`∀ n ≥ 1`)**:
If `S = Q diag(s) Qᵀ` satisfies `OpNormLe (S - Σ) η`, `Σ` has Rayleigh range `[λMin, λMax]`
attained at unit vectors `uMin, uMax`, and `η < min λMin ((λMax - λMin) / 2)`, then:
1. Every eigenvalue `s j` satisfies `0 < λMin - η ≤ s j ≤ λMax + η`;
2. `S` is automatically **non-scalar** (`∃ i j, s i < s j`). -/
theorem eigs_in_band_and_nonscalar_of_opNorm {n : ℕ}
    {S Sig Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    {lamMin lamMax η : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hS : S = orthDiag Q s)
    (hOp : OpNormLe (S - Sig) η)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hη_pos : η < lamMin) (hη_gap : 2 * η < lamMax - lamMin) :
    (∀ j : Fin n, 0 < s j ∧ lamMin - η ≤ s j ∧ s j ≤ lamMax + η) ∧
    (∃ i j : Fin n, s i < s j) := by
  have hq_norm : ∀ j : Fin n, euclNormSq (Q.mulVec (Pi.single j 1)) = 1 := fun j => by
    have hdp : euclNormSq (Q.mulVec (Pi.single j 1)) =
        dotProduct (Pi.single j (1 : ℝ)) ((Qᵀ * Q).mulVec (Pi.single j 1)) := by
      dsimp only [euclNormSq]
      rw [dp_mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
    rw [hdp, hQ2, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hq_eig : ∀ j : Fin n,
      dotProduct (Q.mulVec (Pi.single j 1)) (S.mulVec (Q.mulVec (Pi.single j 1))) = s j := fun j => by
    rw [hS, quad_orthDiag_eq, show Qᵀ.mulVec (Q.mulVec (Pi.single j 1)) = Pi.single j 1 by
      rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]]
    simp [Pi.single_apply]
  have hband : ∀ j : Fin n, 0 < s j ∧ lamMin - η ≤ s j ∧ s j ≤ lamMax + η := fun j => by
    set qj := Q.mulVec (Pi.single j 1)
    have hqj := hq_norm j
    have hdiff := abs_quad_diff_le_opNorm hOp qj hqj
    rw [Matrix.sub_mulVec, dotProduct_sub, hq_eig j] at hdiff
    have ⟨hlo, hhi⟩ := hRay qj hqj
    have ⟨hd1, hd2⟩ := abs_le.mp hdiff
    exact ⟨by linarith, by linarith, by linarith⟩
  have hns : ∃ i j : Fin n, s i < s j := by
    by_contra hall; push_neg at hall
    have hconst : ∀ i j : Fin n, s i = s j := fun i j => le_antisymm (hall j i) (hall i j)
    have hnonempty : Nonempty (Fin n) := by
      by_contra hne; rw [not_nonempty_iff] at hne
      have : euclNormSq uMin = 0 := by simp [euclNormSq, dotProduct]
      linarith
    obtain ⟨j₀⟩ := hnonempty
    set c : ℝ := s j₀
    have hS_scalar : ∀ v : Fin n → ℝ, euclNormSq v = 1 → dotProduct v (S.mulVec v) = c := fun v hv => by
      rw [hS, quad_orthDiag_eq]
      have hnormQ : ∑ j : Fin n, (Qᵀ.mulVec v j) ^ 2 = 1 := by
        have hdp : ∑ j : Fin n, (Qᵀ.mulVec v j) ^ 2 = dotProduct (Qᵀ.mulVec v) (Qᵀ.mulVec v) := by
          simp only [dotProduct, sq]
        rw [hdp, dp_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQ1,
            Matrix.one_mulVec]
        exact hv
      calc ∑ j : Fin n, s j * (Qᵀ.mulVec v j) ^ 2
          = ∑ j : Fin n, c * (Qᵀ.mulVec v j) ^ 2 := Finset.sum_congr rfl fun j _ => by
              rw [hconst j j₀]
        _ = c * ∑ j : Fin n, (Qᵀ.mulVec v j) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = c := by rw [hnormQ, mul_one]
    have hdMin := abs_quad_diff_le_opNorm hOp uMin huMin
    have hdMax := abs_quad_diff_le_opNorm hOp uMax huMax
    rw [Matrix.sub_mulVec, dotProduct_sub, hS_scalar uMin huMin, hAtMin] at hdMin
    rw [Matrix.sub_mulVec, dotProduct_sub, hS_scalar uMax huMax, hAtMax] at hdMax
    have := abs_le.mp hdMin; have := abs_le.mp hdMax
    linarith
  exact ⟨hband, hns⟩

/-- Spectral decomposition helper matching `M39-R`'s `orthDiag` API from `Matrix.IsHermitian`. -/
private lemma exists_orthDiag_of_isSymm {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hSym : S.IsSymm) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ S = orthDiag Q s := by
  have hH : S.IsHermitian := hSym
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let s : Fin n → ℝ := hH.eigenvalues
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hS : S = orthDiag Q s := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change S = Q * Matrix.diagonal (RCLike.ofReal ∘ s) * Qᴴ at hspec
    simpa [orthDiag, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def, RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hspec
  exact ⟨Q, s, hQ1, hQ2, hS⟩

/-! ### 3. Unconditional High-Probability Random-Batch `M39-R` Theorems -/

/-- Exact bridge between `D48.sampleCov` and `M39.sampleCov` under transposition. -/
lemma m39_sampleCov_transpose_eq_d48 {n N : ℕ} (Y : Matrix (Fin N) (Fin n) ℝ) :
    M39SampleBatchPolar.sampleCov (Yᵀ) = D48WishartRidge.sampleCov N n Y := by
  unfold M39SampleBatchPolar.sampleCov D48WishartRidge.sampleCov
  rw [Matrix.transpose_transpose, one_div]

/-- **M41 Theorem 1 (`m41_random_wishart_tall_polar_hp`)**:
Unconditional **random-batch** `M39-R` tall/square (`1 ≤ n ≤ m`) same-batch polar theorem on
genuine `stdGaussMeasure (N * n)`! Whenever `η = L_Σ ε < min(λMin, (λMax - λMin) / 2)`, with
probability **`≥ 1 - 2 e^{-s}`** over random `z ~ stdGaussMeasure (N * n)`:
1. `S_N(z) = (1/N) X(z) X(z)ᵀ` is automatically SPD and non-scalar;
2. `M39-R`'s full exact tower-law risk identity, `f_N > 0`, and strict monotonicity hold for `X(z)`;
3. Every global minimizer `a*` (for any `h > 0`) lies in the **population-only** band
   `b + (λMin - η)/(λMin - η + δ_N) < a* < b + (λMax + η)/(λMax + η + δ_N)`
   (yielding `1 - δ_N/(λMin - η + δ_N) < a* - b < 1`, i.e., exact `O(1/N)` convergence to `b + 1`!). -/
theorem m41_random_wishart_tall_polar_hp {m n N : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (tallPolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            b + (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < b + (lamMax + η) / (lamMax + η + δ))}
      stdGaussMeasure (N * n) Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
  obtain ⟨B, hB_symm, hB_sq, hconc⟩ :=
    wishart_anisotropic_opNorm_concentration (n := N) (p := n) hN hn hSym hPSD hL hOp hs
  refine ⟨B, hB_symm, hB_sq, ?_⟩
  intro x ε η δ Xof Good
  have hsub : Goodᶜ ⊆ {z : Fin (N * n) → ℝ |
      ¬ OpNormLe (D48WishartRidge.sampleCov N n (matOfVec N n z * B) - Sig) η} := by
    intro z hz hgood
    apply hz
    have hS_sym : (M39SampleBatchPolar.sampleCov (Xof z)).IsSymm := by
      rw [m39_sampleCov_transpose_eq_d48]; exact sampleCov_isSymm _
    obtain ⟨Q, ev, hQ1, hQ2, hS⟩ := exists_orthDiag_of_isSymm hS_sym
    have hOp' : OpNormLe (M39SampleBatchPolar.sampleCov (Xof z) - Sig) η := by
      rwa [m39_sampleCov_transpose_eq_d48]
    obtain ⟨hband, hns⟩ := eigs_in_band_and_nonscalar_of_opNorm hQ1 hQ2 hS hOp'
      hRay uMin uMax huMin huMax hAtMin hAtMax hsmall.1 hsmall.2
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hp := pMin_pMax_in_band (s := ev) (δ := δ) (sLo := lamMin - η) (sHi := lamMax + η)
      (by linarith [hsmall.1]) hδ_pos hns (fun j => ⟨(hband j).2.1, (hband j).2.2⟩)
    have htall := m39_tall_square_gaussian_full_target hn hnm (by omega : 0 < N) (Xof z) hσw hσε
      Q ev hQ1 hQ2 (fun j => (hband j).1) hns hS b
    refine ⟨Q, ev, hQ1, hQ2, hband, hns, hS, fun h hh aStar hmin => ?_⟩
    have hloc := htall.2.2.2.2.2 h hh aStar fun a => by
      have h1 := htall.1 h aStar
      have h2 := htall.1 h a
      linarith [hmin a]
    exact ⟨by linarith [hloc.1, hp.1], by linarith [hloc.2, hp.2]⟩
  exact (measure_mono hsub).trans hconc

/-- **M41 Theorem 2 (`m41_random_wishart_wide_polar_hp`)**:
Unconditional **random-batch** `M39-R` wide (`1 ≤ m < n, b ≥ 0`) same-batch polar theorem on
genuine `stdGaussMeasure (N * n)`! With probability **`≥ 1 - 2 e^{-s}`** over random `X(z)`:
- At `b = 0`: every global minimizer lies in `((λMin - η)/(λMin - η + δ_N), (λMax + η)/(λMax + η + δ_N))`;
- At `b > 0`: every global minimizer satisfies strict downward correction
  **`a* < b + (λMax + η) / (λMax + η + δ_N)`** for **both** fixed `h > 0` and LR-optimized risk! -/
theorem m41_random_wishart_wide_polar_hp {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m < n) (hN : 1 ≤ N)
    {Sig : Matrix (Fin n) (Fin n) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lamMin lamMax s σ_w σ_ε : ℝ}
    (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hs : 0 ≤ s)
    (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (hRay : ∀ v : Fin n → ℝ, euclNormSq v = 1 →
      lamMin ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ lamMax)
    (uMin uMax : Fin n → ℝ) (huMin : euclNormSq uMin = 1) (huMax : euclNormSq uMax = 1)
    (hAtMin : dotProduct uMin (Sig.mulVec uMin) = lamMin)
    (hAtMax : dotProduct uMax (Sig.mulVec uMax) = lamMax)
    (hsmall :
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      L * ε < lamMin ∧ 2 * (L * ε) < lamMax - lamMin)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (n : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (N : ℝ)) + 2 * x / (N : ℝ))
      let η : ℝ := L * ε
      let δ : ℝ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
      let Xof : (Fin (N * n) → ℝ) → Matrix (Fin n) (Fin N) ℝ := fun z => (matOfVec N n z * B)ᵀ
      let Good : Set (Fin (N * n) → ℝ) := {z |
        ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ lamMin - η ≤ ev j ∧ ev j ≤ lamMax + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (b = 0 → ∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                h • (widePolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                  orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
            (lamMin - η) / (lamMin - η + δ) < aStar ∧
            aStar < (lamMax + η) / (lamMax + η + δ)) ∧
          (0 < b →
            (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
              (∀ a : ℝ,
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (aStar + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N)) ≤
                ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE σ_w w -
                  h • (widePolarOp Q ev (a + 1 / 2)
                    (fun r c => sameBatchG (Xof z) σ_w σ_ε w r c) *
                    orthDiag Q (fun j => ev j ^ (-b)))) ^ 2 ∂(stdGaussMeasure (m * n + m * N))) →
              aStar < b + (lamMax + η) / (lamMax + η + δ)) ∧
            (∀ aStar : ℝ,
              (∀ a : ℝ,
                (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
                  (1 / 2 : ℝ) * (sameBatchFWide (m := m) (Xof z) σ_w σ_ε Q ev δ b aStar ^ 2 /
                    sameBatchGWide (m := m) (Xof z) σ_w σ_ε Q ev b aStar) ≤
                (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
                  (1 / 2 : ℝ) * (sameBatchFWide (m := m) (Xof z) σ_w σ_ε Q ev δ b a ^ 2 /
                    sameBatchGWide (m := m) (Xof z) σ_w σ_ε Q ev b a)) →
              aStar < b + (lamMax + η) / (lamMax + η + δ)))}
      stdGaussMeasure (N * n) Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
  obtain ⟨B, hB_symm, hB_sq, hconc⟩ :=
    wishart_anisotropic_opNorm_concentration (n := N) (p := n) (by omega : 1 ≤ N) (by omega : 1 ≤ n)
      hSym hPSD hL hOp hs
  refine ⟨B, hB_symm, hB_sq, ?_⟩
  intro x ε η δ Xof Good
  have hsub : Goodᶜ ⊆ {z : Fin (N * n) → ℝ |
      ¬ OpNormLe (D48WishartRidge.sampleCov N n (matOfVec N n z * B) - Sig) η} := by
    intro z hz hgood
    apply hz
    have hS_sym : (M39SampleBatchPolar.sampleCov (Xof z)).IsSymm := by
      rw [m39_sampleCov_transpose_eq_d48]; exact sampleCov_isSymm _
    obtain ⟨Q, ev, hQ1, hQ2, hS⟩ := exists_orthDiag_of_isSymm hS_sym
    have hOp' : OpNormLe (M39SampleBatchPolar.sampleCov (Xof z) - Sig) η := by
      rwa [m39_sampleCov_transpose_eq_d48]
    obtain ⟨hband, hns⟩ := eigs_in_band_and_nonscalar_of_opNorm hQ1 hQ2 hS hOp'
      hRay uMin uMax huMin huMax hAtMin hAtMax hsmall.1 hsmall.2
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hp := pMin_pMax_in_band (s := ev) (δ := δ) (sLo := lamMin - η) (sHi := lamMax + η)
      (by linarith [hsmall.1]) hδ_pos hns (fun j => ⟨(hband j).2.1, (hband j).2.2⟩)
    have hwide := m39_wide_gaussian_full_target hm hmn (by omega : 0 < N) (Xof z) hσw hσε
      Q ev hQ1 hQ2 (fun j => (hband j).1) hns hS b hb
    refine ⟨Q, ev, hQ1, hQ2, hband, hns, hS, ?_, ?_⟩
    · intro hb0 h hh aStar hmin
      have hloc := hwide.2.2.2.2.2.2.1 hb0 h hh aStar fun a => by
        have h1 := hwide.1 h aStar; have h2 := hwide.1 h a; linarith [hmin a]
      exact ⟨by linarith [hloc.1, hp.1], by linarith [hloc.2, hp.2]⟩
    · intro hbp
      have hb_part := hwide.2.2.2.2.2.2.2 hbp
      refine ⟨fun h hh aStar hmin => ?_, fun aStar hmin => ?_⟩
      · have hloc := hb_part.2.1 h hh aStar fun a => by
          have h1 := hwide.1 h aStar; have h2 := hwide.1 h a; linarith [hmin a]
        exact lt_trans hloc (by linarith [hp.2])
      · have hloc := hb_part.2.2 aStar hmin
        exact lt_trans hloc (by linarith [hp.2])
  exact (measure_mono hsub).trans hconc

/-! ### 4. Concrete `n = 2, N = 70000` Random-Batch Witness -/

/-- **M41 Witness (`n = 2, N = 70000, s = 2, Σ = diag(4, 1), σ_w = σ_ε = 1`)**:
With `x = 2 log 9 + 2 < 7`, `4 ε < 1/2`, `λMin - η > 1/2`, `λMax + η < 9/2`, `δ_N = 1/70000`,
proves that with probability `≥ 1 - 2 e^{-2}` over `z ~ stdGaussMeasure 140000`:
- Tall (`m = 2, b = 1/2`): every global minimizer obeys
  `a* ∈ (1/2 + (1 - η)/(1 - η + 1/70000), 1/2 + (4 + η)/(4 + η + 1/70000))`! -/
theorem m41_random_wishart_polar_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let x : ℝ := 2 * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 70000) + 2 * x / 70000)
    let η : ℝ := 4 * ε
    η < 1 / 2 ∧
    (∀ (s₁ s₂ : ℝ), 1 / 2 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 2 →
      (35000 / 35001 : ℝ) < pairShrinkSlope s₁ s₂ (1 / 70000) ∧
      pairShrinkSlope s₁ s₂ (1 / 70000) < 1) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (70000 * 2) → ℝ) → Matrix (Fin 2) (Fin 70000) ℝ :=
        fun z => (matOfVec 70000 2 z * B)ᵀ
      stdGaussMeasure (70000 * 2) {z |
        ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (ev : Fin 2 → ℝ),
          Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧
          (∀ j, 0 < ev j ∧ 1 - η ≤ ev j ∧ ev j ≤ 4 + η) ∧
          (∃ i j, ev i < ev j) ∧
          M39SampleBatchPolar.sampleCov (Xof z) = orthDiag Q ev ∧
          (∀ h : ℝ, h > 0 → ∀ aStar : ℝ,
            (∀ a : ℝ,
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE (m := 2) (n := 2) (N := 70000) 1 w -
                h • (tallPolarOp Q ev (aStar + 1 / 2)
                  (fun r c => sameBatchG (m := 2) (Xof z) 1 1 w r c) *
                  orthDiag Q (fun j => ev j ^ (-(1 / 2 : ℝ))))) ^ 2 ∂(stdGaussMeasure (2 * 2 + 2 * 70000)) ≤
              ∫ w, (1 / 2 : ℝ) * frobNorm (gaussE (m := 2) (n := 2) (N := 70000) 1 w -
                h • (tallPolarOp Q ev (a + 1 / 2)
                  (fun r c => sameBatchG (m := 2) (Xof z) 1 1 w r c) *
                  orthDiag Q (fun j => ev j ^ (-(1 / 2 : ℝ))))) ^ 2 ∂(stdGaussMeasure (2 * 2 + 2 * 70000))) →
            1 / 2 + (1 - η) / (1 - η + 1 / 70000) < aStar ∧
            aStar < 1 / 2 + (4 + η) / (4 + η + 1 / 70000))}ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-2))) := by
  intro Sig x ε η
  have hlog9 : Real.log 9 < 5 / 2 := by
    have h9 : (9 : ℝ) < Real.exp (5 / 2) := by
      have h5 : (81 : ℝ) < Real.exp 5 := by
        have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have hp : (5 / 2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
        norm_num at hp; linarith
      have hsq : Real.exp (5 / 2) ^ 2 = Real.exp 5 := by rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (5 / 2)]
    rw [← Real.log_exp (5 / 2)]; exact Real.log_lt_log (by norm_num) h9
  have hx_lt : x < 7 := by dsimp only [x]; linarith
  have hx_nn : 0 ≤ x := by dsimp only [x]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9); linarith
  have hη_lt : η < 1 / 2 := by
    have hdiv : x / 70000 ≤ 1 / 10000 := by linarith
    have hsq : Real.sqrt (x / 70000) ≤ 1 / 100 := by
      have h100 : Real.sqrt (1 / 10000 : ℝ) = 1 / 100 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [← h100]
      exact Real.sqrt_le_sqrt hdiv
    dsimp only [η, ε]; linarith
  refine ⟨hη_lt, ?_, ?_⟩
  · intro s₁ s₂ hs1 h12 hs2
    have hb := pairShrinkSlope_mvt_bounds (by linarith : 0 < s₁) h12 (by norm_num : (0 : ℝ) < 1 / 70000)
    have hlo : (35000 / 35001 : ℝ) ≤ s₁ / (s₁ + 1 / 70000) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hhi : s₂ / (s₂ + 1 / 70000) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    exact ⟨lt_of_le_of_lt hlo hb.1, lt_trans hb.2 hhi⟩
  · have hSym : Sig.IsSymm := Matrix.isSymm_diagonal _
    have hPSD : IsMatrixPSD Sig := fun v => by
      simp [Sig, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hOp : OpNormLe Sig 4 := fun v => by
      have hsq : euclNormSq (Sig.mulVec v) ≤ 16 * euclNormSq v := by
        simp [Sig, euclNormSq, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have := Real.sqrt_le_sqrt hsq
      have hsq16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), hsq16] at this
    have hRay : ∀ v : Fin 2 → ℝ, euclNormSq v = 1 →
        1 ≤ dotProduct v (Sig.mulVec v) ∧ dotProduct v (Sig.mulVec v) ≤ 4 := fun v hv => by
      simp [Sig, euclNormSq, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two] at hv ⊢
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hres := m41_random_wishart_tall_polar_hp (m := 2) (n := 2) (N := 70000)
      (L := 4) (lamMin := 1) (lamMax := 4) (s := 2) (σ_w := 1) (σ_ε := 1)
      (by norm_num) le_rfl (by norm_num) hSym hPSD (by norm_num) hOp (by norm_num)
      one_pos one_pos hRay ![0, 1] ![1, 0]
      (by simp [euclNormSq, dotProduct, Fin.sum_univ_two])
      (by simp [euclNormSq, dotProduct, Fin.sum_univ_two])
      (by simp [Sig, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two])
      (by simp [Sig, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two])
      ⟨by change η < 1; linarith, by change 2 * η < 4 - 1; linarith⟩
      (1 / 2)
    simpa only [Sig, x, ε, η, one_pow, mul_one, Nat.cast_ofNat] using hres

end TheoryLab.NNSubRiemannian.M41WishartPolar
