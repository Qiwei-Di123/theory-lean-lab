import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D51FiniteSampleBenignOverfitting

/-!
# D54 (`D-4` | `D47 × D48 × D49 × D51`):
# Full-Signal (`β₂ ≠ 0`) Finite-Sample BLT Benign Overfitting &
# Matching Two-Sided Expected Variance Lower Bound on Product Gaussian Laws

Closes the two main open gaps left by `D51` under `FRAMEWORK.md` **`D-4`**:

1. **Exact Nonzero-Tail-Signal (`β₂ ≠ 0`) Spike-Leakage & Tail-Bias Algebra**:
   - `spike_leakage_energy_bound`: for any symmetric `G ⪰ c I_k` (`c > 0`), positive diagonal
     `s₁ : Fin k → ℝ`, `(G + diag(s₁⁻¹)) p = w` ⇒ `‖p‖₂² ≤ c⁻² ‖w‖₂²` (zero commutativity!).
   - `blt_tail_signal_deterministic_bound`: bounds the full excess risk of the `β₂` component
     `b⁽²⁾ = (X₁ᵀ A⁻¹ (X₂ β₂), X₂ᵀ A⁻¹ (X₂ β₂) - β₂)` directly in terms of `∑ s₂_j β₂_j²`.

2. **End-to-End Full-Signal (`y = X₁ β₁ + X₂ β₂ + σ ε`) Finite-Sample BLT Upper Bound**:
   - `blt_full_signal_benign_overfitting`: on genuine
     `μ = (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))`,
     reuses `D51.blt_finite_sample_benign_overfitting` directly to cover ALL `β₁ : Fin k → ℝ`,
     ALL `β₂ : Fin q → ℝ`, and ALL `σ ≥ 0`: with probability
     `≥ 1 - 4 e^{-s₁t} - 5 e^{-s₂t} - 4 e^{-sε}`, `A = X Xᵀ` is invertible, `X βhat = y`, and
     excess risk obeys the exact BLT bias + irreducible tail-signal + variance bound.

3. **Exact Expected Noise-Risk Identity & Matching Two-Sided Variance Lower Bound**:
   - `integral_stdGauss_quadForm`: `∫ ε, εᵀ B ε ∂stdGaussMeasure n = tr(B)` for any matrix `B`.
   - `blt_spike_trace_lower_bound`: exact non-commuting Woodbury lower bound
     `tr(A⁻¹ X₁ Σ₁ X₁ᵀ A⁻¹) ≥ (2 / (9 n)) ∑_j (s₁_j / (3 s₁_j + S_k / n))²`, specializing to
     `k / (72 n)` whenever `∀ j, S_k / n ≤ s₁_j`.
   - `blt_tail_trace_lower_bound`: via explicit orthogonal projection `P_W = I_n - Z₁ (Z₁ᵀ Z₁)⁻¹ Z₁ᵀ`
     onto `ker Z₁ᵀ`, proves `tr(A⁻¹ X₂ Σ₂ X₂ᵀ A⁻¹) ≥ (4 / (9 S_k²)) tr(P_W X₂ Σ₂ X₂ᵀ P_W)`.
   - `blt_finite_sample_variance_lower_bound`: on `(stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))`,
     under `16 L₂² s_L ≤ (n - k) Q_k`, with probability `≥ 1 - 2 e^{-s₁t} - 2 e^{-s₂t} - e^{-s_L}`,
     proves the genuine Lebesgue-integral lower bound
     `∫ ε, R(b^{(ε)}) ∂stdGaussMeasure n ≥ σ² [(2/(9n)) ∑ (s₁_j/(3 s₁_j + S_k/n))² + 2 (n - k) Q_k / (9 S_k²)]`
     — establishing necessity of BOTH `k ≪ n` and `R_k(Σ) ≫ n`!
   - `blt_high_spike_variance_lower_bound`: clean `k / (72 n) + 2 (n - k) / (9 R_k(Σ))` corollary.

4. **Concrete Witnesses (`d54_full_signal_and_two_sided_blt_witness`)**:
   - `n = 2000, k = 1, q = 2,000,000, s₁ = ![1], s₂ = fun _ => 1/(2×10⁶), β₁ = ![1], β₂ = fun _ => 1, σ = 1`:
     exact zero train error and full-signal excess risk `≤ 13` w.p. `≥ 1 - 13 e^{-4} > 0`, paired
     with matching expected noise variance `≥ 1/144000 + 1999/9000000` w.p. `≥ 1 - 5 e^{-2} > 0`!
-/

open scoped BigOperators Matrix ENNReal
open MeasureTheory
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.D47AnisoPriorBLT
open TheoryLab.NNSubRiemannian.D48WishartRidge
open TheoryLab.NNSubRiemannian.D49RandomRidge
open TheoryLab.NNSubRiemannian.D51BenignOverfitting

namespace TheoryLab.NNSubRiemannian.D54TwoSidedBLT

/-! ### 0. Reusable Spectral, Matrix-Inverse & Measurability Helpers -/

private lemma matrix_isSymm_mul_transpose {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    (M * Mᵀ).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]

private lemma matrix_isSymm_transpose_mul {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ) :
    (Mᵀ * M).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]

private lemma pd_matrix_inv_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v (A.mulVec v)) :
    IsUnit A ∧ A⁻¹.IsSymm ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧
    (∀ v : Fin n → ℝ, dotProduct v (A⁻¹.mulVec v) ≤ c⁻¹ * euclNormSq v) ∧
    (∀ v : Fin n → ℝ, euclNorm (A⁻¹.mulVec v) ≤ c⁻¹ * euclNorm v) := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hAv : A.mulVec v = 0 := hv
    have h := hpd v; rw [hAv, dotProduct_zero] at h
    have h0 : euclNormSq v = 0 := le_antisymm (by nlinarith) (euclNormSq_nonneg v)
    funext i
    have hle := Finset.single_le_sum (f := fun j : Fin n => v j * v j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp
      (le_antisymm (by simp [euclNormSq, dotProduct] at h0; linarith) (mul_self_nonneg _))
  have hunit : IsUnit A := by
    have hsurj : Function.Surjective (Matrix.toLin' A) := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hinj, hsurj⟩
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => e.symm (Pi.single j 1) i
    have hAB : A * B = 1 := by
      ext i j
      change A.mulVec (e.symm (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      have h := congr_fun (e.apply_symm_apply (Pi.single j 1)) i
      change A.mulVec (e.symm (Pi.single j (1 : ℝ))) i = (Pi.single j (1 : ℝ) : Fin n → ℝ) i at h
      rw [h, Pi.single_apply, Matrix.one_apply]
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (by
      have hd := congr_arg Matrix.det hAB; rw [Matrix.det_mul, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd)
  have hmul1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  have hmul2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  have hinv_symm : A⁻¹.IsSymm := by
    have ht : (A⁻¹)ᵀ * A = 1 := by
      have := congr_arg Matrix.transpose hmul1
      rw [Matrix.transpose_mul, hA_symm.eq, Matrix.transpose_one] at this; exact this
    calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul1, Matrix.mul_one]
      _ = ((A⁻¹)ᵀ * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹ := by rw [ht, Matrix.one_mul]
  have hop : ∀ v : Fin n → ℝ, euclNorm (A⁻¹.mulVec v) ≤ c⁻¹ * euclNorm v := fun v => by
    set w : Fin n → ℝ := A⁻¹.mulVec v
    have hAw : A.mulVec w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
    have hcs : dotProduct w (A.mulVec w) ≤ euclNorm w * euclNorm v := by
      rw [hAw]; exact le_of_abs_le (abs_dotProduct_le_euclNorm_mul w v)
    have h2 : c * euclNorm w ^ 2 ≤ euclNorm w * euclNorm v := by rw [euclNorm_sq]; linarith [hpd w]
    by_cases hw0 : euclNorm w = 0
    · rw [hw0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (euclNorm_nonneg v)
    · have hwpos : 0 < euclNorm w := lt_of_le_of_ne (euclNorm_nonneg w) (Ne.symm hw0)
      have h3 : c * euclNorm w ≤ euclNorm v := by nlinarith
      rw [show c⁻¹ * euclNorm v = euclNorm v / c by ring, le_div_iff₀ hc]; linarith
  have hq : ∀ v : Fin n → ℝ, dotProduct v (A⁻¹.mulVec v) ≤ c⁻¹ * euclNormSq v := fun v => by
    calc dotProduct v (A⁻¹.mulVec v)
        ≤ euclNorm v * euclNorm (A⁻¹.mulVec v) := le_of_abs_le (abs_dotProduct_le_euclNorm_mul _ _)
      _ ≤ euclNorm v * (c⁻¹ * euclNorm v) := mul_le_mul_of_nonneg_left (hop v) (euclNorm_nonneg v)
      _ = c⁻¹ * euclNormSq v := by rw [← mul_left_comm, ← sq, euclNorm_sq]
  exact ⟨hunit, hinv_symm, hmul1, hmul2, hq, hop⟩

private lemma symm_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ),
      Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ A = Q * Matrix.diagonal μ * Qᵀ := by
  have hH : A.IsHermitian := hA
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = Q * Matrix.diagonal μ * Qᵀ := by
    have hs' := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs'
    change A = Q * Matrix.diagonal (RCLike.ofReal ∘ μ) * Qᴴ at hs'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs'
  exact ⟨Q, μ, hQ1, hQ2, hspec⟩

private lemma symm_eigvec {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {μ : Fin n → ℝ}
    (hQ2 : Qᵀ * Q = 1) (hspec : A = Q * Matrix.diagonal μ * Qᵀ) (i : Fin n) :
    A.mulVec (Q.mulVec (Pi.single i 1)) = μ i • Q.mulVec (Pi.single i 1) := by
  have hd : (Matrix.diagonal μ).mulVec (Pi.single i (1 : ℝ)) = μ i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    ext r; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]; split_ifs with hr; exact congrArg μ hr; rfl
  calc A.mulVec (Q.mulVec (Pi.single i 1))
      = (Q * Matrix.diagonal μ * Qᵀ * Q).mulVec (Pi.single i 1) := by
          rw [hspec, Matrix.mulVec_mulVec]
    _ = (Q * Matrix.diagonal μ * (Qᵀ * Q)).mulVec (Pi.single i 1) := by
          simp only [Matrix.mul_assoc]
    _ = (Q * Matrix.diagonal μ).mulVec (Pi.single i 1) := by rw [hQ2, Matrix.mul_one]
    _ = Q.mulVec ((Matrix.diagonal μ).mulVec (Pi.single i 1)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = μ i • Q.mulVec (Pi.single i 1) := by rw [hd, Matrix.mulVec_smul]

private lemma dotProduct_transpose_mulVec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    dotProduct u (M.mulVec v) = dotProduct (Mᵀ.mulVec u) v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1; ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

private lemma dotProduct_mulVec_transpose {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    dotProduct (M.mulVec u) v = dotProduct u (Mᵀ.mulVec v) := by
  rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]

private lemma quad_mul_transpose_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) :
    dotProduct v ((M * Mᵀ).mulVec v) = euclNormSq (Mᵀ.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]; rfl

private lemma quad_transpose_mul_eq {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    dotProduct v ((Mᵀ * M).mulVec v) = euclNormSq (M.mulVec v) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, Matrix.transpose_transpose]; rfl

private lemma pd_inv_lower_and_norm_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hpd_lo : ∀ v : Fin n → ℝ, lo * euclNormSq v ≤ dotProduct v (A.mulVec v))
    (hpd_hi : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ hi * euclNormSq v) :
    (∀ v : Fin n → ℝ, hi⁻¹ * euclNormSq v ≤ dotProduct v (A⁻¹.mulVec v)) ∧
    (∀ v : Fin n → ℝ, hi⁻¹ ^ 2 * euclNormSq v ≤ euclNormSq (A⁻¹.mulVec v)) ∧
    (∀ v : Fin n → ℝ, euclNormSq (A.mulVec v) ≤ hi ^ 2 * euclNormSq v) := by
  obtain ⟨_, _, hmul1, hmul2, _, _⟩ := pd_matrix_inv_exists hA_symm hlo hpd_lo
  obtain ⟨Q, μ, hQ1, hQ2, hspec⟩ := symm_spectral_decomp hA_symm
  have heig_bd : ∀ i : Fin n, lo ≤ μ i ∧ μ i ≤ hi := fun i => by
    let v : Fin n → ℝ := Q.mulVec (Pi.single i 1)
    have hvv : euclNormSq v = 1 := by
      change dotProduct v v = 1
      dsimp only [v]; rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hAv : A.mulVec v = μ i • v := symm_eigvec hQ2 hspec i
    have hq : dotProduct v (A.mulVec v) = μ i := by
      rw [hAv, dotProduct_smul, smul_eq_mul]; change μ i * euclNormSq v = μ i; rw [hvv, mul_one]
    have h1 := hpd_lo v; have h2 := hpd_hi v
    rw [hq, hvv, mul_one] at h1 h2; exact ⟨h1, h2⟩
  have hinv_spec : A⁻¹ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by
    have hmul : A * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) = 1 := by
      rw [hspec]
      calc (Q * Matrix.diagonal μ * Qᵀ) * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)
          = Q * (Matrix.diagonal μ * ((Qᵀ * Q) * Matrix.diagonal (fun i => (μ i)⁻¹))) * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal μ * Matrix.diagonal (fun i => (μ i)⁻¹)) * Qᵀ := by
              rw [hQ2, Matrix.one_mul]
        _ = Q * (1 : Matrix (Fin n) (Fin n) ℝ) * Qᵀ := by
              congr 2; ext i j
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with hij
              · exact mul_inv_cancel₀ (lt_of_lt_of_le hlo (heig_bd i).1).ne'
              · rfl
        _ = 1 := by rw [Matrix.mul_one, hQ1]
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)) := by rw [hmul]
      _ = (A⁻¹ * A) * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by rw [hmul2, Matrix.one_mul]
  have hnorm_Q : ∀ v : Fin n → ℝ, euclNormSq (Qᵀ.mulVec v) = euclNormSq v := fun v => by
    rw [← quad_mul_transpose_eq Q v, hQ1, Matrix.one_mulVec]; rfl
  have hnorm_Qt : ∀ v : Fin n → ℝ, euclNormSq (Q.mulVec v) = euclNormSq v := fun v => by
    rw [← quad_transpose_mul_eq Q v, hQ2, Matrix.one_mulVec]; rfl
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  · have hq : dotProduct v (A⁻¹.mulVec v) = ∑ i : Fin n, (μ i)⁻¹ * (Qᵀ.mulVec v i) ^ 2 := by
      rw [hinv_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq, ← hnorm_Q v]
    change hi⁻¹ * ∑ i : Fin n, Qᵀ.mulVec v i * Qᵀ.mulVec v i ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμp : 0 < μ i := lt_of_lt_of_le hlo (heig_bd i).1
    have hinv_ge : hi⁻¹ ≤ (μ i)⁻¹ := inv_anti₀ hμp (heig_bd i).2
    rw [← sq]; exact mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg _)
  · have hsq : euclNormSq (A⁻¹.mulVec v) = ∑ i : Fin n, (μ i)⁻¹ ^ 2 * (Qᵀ.mulVec v i) ^ 2 := by
      rw [hinv_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hnorm_Qt]
      simp only [euclNormSq, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsq, ← hnorm_Q v]
    change hi⁻¹ ^ 2 * ∑ i : Fin n, Qᵀ.mulVec v i * Qᵀ.mulVec v i ≤ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμp : 0 < μ i := lt_of_lt_of_le hlo (heig_bd i).1
    have hinv_ge : hi⁻¹ ≤ (μ i)⁻¹ := inv_anti₀ hμp (heig_bd i).2
    have hsq_ge : hi⁻¹ ^ 2 ≤ (μ i)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hhi.le) hinv_ge 2
    rw [← sq]; exact mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg _)
  · have hsq : euclNormSq (A.mulVec v) = ∑ i : Fin n, μ i ^ 2 * (Qᵀ.mulVec v i) ^ 2 := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hnorm_Qt]
      simp only [euclNormSq, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsq, ← hnorm_Q v]
    change ∑ i : Fin n, μ i ^ 2 * (Qᵀ.mulVec v i) ^ 2 ≤
      hi ^ 2 * ∑ i : Fin n, Qᵀ.mulVec v i * Qᵀ.mulVec v i
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hμp : 0 < μ i := lt_of_lt_of_le hlo (heig_bd i).1
    have hsq_le : μ i ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ hμp.le (heig_bd i).2 2
    rw [← sq]; exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

private lemma pd_inv_diag_lower {k : ℕ} {H : Matrix (Fin k) (Fin k) ℝ}
    (hH_symm : H.IsSymm) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (H.mulVec v)) (j : Fin k) :
    (dotProduct (Pi.single j 1) (H.mulVec (Pi.single j 1)))⁻¹ ≤
      dotProduct (Pi.single j 1) (H⁻¹.mulVec (Pi.single j 1)) := by
  obtain ⟨_, _, hmul1, hmul2, _, _⟩ := pd_matrix_inv_exists hH_symm hc hpd
  obtain ⟨Q, μ, hQ1, hQ2, hspec⟩ := symm_spectral_decomp hH_symm
  have hμ_pos : ∀ i : Fin k, 0 < μ i := fun i => by
    let v : Fin k → ℝ := Q.mulVec (Pi.single i 1)
    have hvv : euclNormSq v = 1 := by
      change dotProduct v v = 1
      dsimp only [v]; rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hHv : H.mulVec v = μ i • v := symm_eigvec hQ2 hspec i
    have hq : dotProduct v (H.mulVec v) = μ i := by
      rw [hHv, dotProduct_smul, smul_eq_mul]; change μ i * euclNormSq v = μ i; rw [hvv, mul_one]
    have h1 := hpd v; rw [hq, hvv, mul_one] at h1; linarith
  have hinv_spec : H⁻¹ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by
    have hmul : H * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) = 1 := by
      rw [hspec]
      calc (Q * Matrix.diagonal μ * Qᵀ) * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)
          = Q * (Matrix.diagonal μ * ((Qᵀ * Q) * Matrix.diagonal (fun i => (μ i)⁻¹))) * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal μ * Matrix.diagonal (fun i => (μ i)⁻¹)) * Qᵀ := by
              rw [hQ2, Matrix.one_mul]
        _ = Q * (1 : Matrix (Fin k) (Fin k) ℝ) * Qᵀ := by
              congr 2; ext i r
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with hir
              · exact mul_inv_cancel₀ (hμ_pos i).ne'
              · rfl
        _ = 1 := by rw [Matrix.mul_one, hQ1]
    calc H⁻¹ = H⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = H⁻¹ * (H * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)) := by rw [hmul]
      _ = (H⁻¹ * H) * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) := (Matrix.mul_assoc _ _ _).symm
      _ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by rw [hmul2, Matrix.one_mul]
  let a : Fin k → ℝ := Qᵀ.mulVec (Pi.single j 1)
  have ha_sq : ∑ i : Fin k, a i ^ 2 = 1 := by
    have h1 : dotProduct a a = dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
      change euclNormSq (Qᵀ.mulVec (Pi.single j 1)) = euclNormSq (Pi.single j 1)
      rw [← quad_mul_transpose_eq Q, hQ1, Matrix.one_mulVec]; rfl
    simpa [dotProduct, sq, Pi.single_apply] using h1
  have hqH : dotProduct (Pi.single j 1) (H.mulVec (Pi.single j 1)) = ∑ i : Fin k, a i ^ 2 * μ i := by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, a]; exact Finset.sum_congr rfl fun i _ => by ring
  have hqHi : dotProduct (Pi.single j 1) (H⁻¹.mulVec (Pi.single j 1)) =
      ∑ i : Fin k, a i ^ 2 * (μ i)⁻¹ := by
    rw [hinv_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, a]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hqH, hqHi]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
    (fun i => a i * Real.sqrt (μ i)) (fun i => a i * (Real.sqrt (μ i))⁻¹)
  have hlhs : ∑ i : Fin k, (a i * Real.sqrt (μ i)) * (a i * (Real.sqrt (μ i))⁻¹) = 1 := by
    calc ∑ i : Fin k, (a i * Real.sqrt (μ i)) * (a i * (Real.sqrt (μ i))⁻¹)
        = ∑ i : Fin k, a i ^ 2 := Finset.sum_congr rfl fun i _ => by
            have hs : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr (hμ_pos i)
            field_simp [hs.ne']
      _ = 1 := ha_sq
  have hr1 : ∑ i : Fin k, (a i * Real.sqrt (μ i)) ^ 2 = ∑ i : Fin k, a i ^ 2 * μ i :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hμ_pos i).le]
  have hr2 : ∑ i : Fin k, (a i * (Real.sqrt (μ i))⁻¹) ^ 2 = ∑ i : Fin k, a i ^ 2 * (μ i)⁻¹ :=
    Finset.sum_congr rfl fun i _ => by rw [mul_pow, inv_pow, Real.sq_sqrt (hμ_pos i).le]
  rw [hlhs, hr1, hr2, one_pow] at hcs
  have hposH : 0 < ∑ i : Fin k, a i ^ 2 * μ i := by
    have h1 := hpd (Pi.single j 1); rw [hqH] at h1
    have hnorm : euclNormSq (Pi.single j (1 : ℝ)) = 1 := by simp [euclNormSq, dotProduct, Pi.single_apply]
    rw [hnorm, mul_one] at h1; linarith
  exact (inv_le_iff_one_le_mul₀ hposH).mpr (by rw [mul_comm]; exact hcs)

private lemma measurable_mat_inv {n : ℕ} {α : Type*} [MeasurableSpace α]
    (M : α → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, Measurable fun a => M a i j) :
    ∀ i j, Measurable fun a => (M a)⁻¹ i j := by
  have hdet : Measurable fun a => (M a).det := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun i _ => hM (σ i) i
  have hadj : ∀ i j, Measurable fun a => (M a).adjugate i j := fun i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
    refine Finset.measurable_prod _ fun r _ => ?_
    by_cases hr : σ r = j
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact measurable_const
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hM (σ r) r
  intro i j
  have heq : (fun a => (M a)⁻¹ i j) = fun a => ((M a).det)⁻¹ * (M a).adjugate i j := by
    funext a; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]; exact hdet.inv.mul (hadj i j)

private lemma measurable_mat_det {n : ℕ} {α : Type*} [MeasurableSpace α]
    (M : α → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun a => M a i j) :
    Measurable fun a => (M a).det := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
  exact Finset.measurable_prod _ fun i _ => hM (σ i) i

private lemma measurableSet_quad_sandwich {n : ℕ} {α : Type*} [MeasurableSpace α]
    (M : α → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun a => M a i j) (lo hi : ℝ) :
    MeasurableSet {a : α | ∀ v : Fin n → ℝ,
      lo * euclNormSq v ≤ dotProduct v ((M a).mulVec v) ∧
      dotProduct v ((M a).mulVec v) ≤ hi * euclNormSq v} := by
  have hrew : {a : α | ∀ v : Fin n → ℝ,
        lo * euclNormSq v ≤ dotProduct v ((M a).mulVec v) ∧
        dotProduct v ((M a).mulVec v) ≤ hi * euclNormSq v} =
      ⋂ v : Fin n → ℚ, {a : α |
        lo * euclNormSq (fun i => (v i : ℝ)) ≤
          dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) ∧
        dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) ≤
          hi * euclNormSq (fun i => (v i : ℝ))} := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    refine ⟨fun h q => h _, fun h v => ?_⟩
    have hcontQ : Continuous fun w : Fin n → ℝ => dotProduct w ((M a).mulVec w) := by
      unfold dotProduct; simp only [Matrix.mulVec]
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul
        (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
    have hcontN : Continuous fun w : Fin n → ℝ => euclNormSq w := by
      unfold euclNormSq dotProduct
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    constructor
    · by_contra hlt; push_neg at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcontQ (continuous_const.mul hcontN)) v hlt
      choose q hq using fun i : Fin n => exists_rat_btwn (show v i - δ < v i + δ by linarith)
      have hmem : (fun i => (q i : ℝ)) ∈ Metric.ball v δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(hq i).1], by linarith [(hq i).2]⟩
      exact absurd (h q).1 (not_le_of_gt (hball hmem))
    · by_contra hlt; push_neg at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt (continuous_const.mul hcontN) hcontQ) v hlt
      choose q hq using fun i : Fin n => exists_rat_btwn (show v i - δ < v i + δ by linarith)
      have hmem : (fun i => (q i : ℝ)) ∈ Metric.ball v δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(hq i).1], by linarith [(hq i).2]⟩
      exact absurd (h q).2 (not_le_of_gt (hball hmem))
  rw [hrew]
  refine MeasurableSet.iInter fun v => ?_
  have hm : Measurable fun a : α =>
      dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) := by
    unfold dotProduct; simp only [Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => (hM i j).mul_const _)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma vec_gauss_mat_mul_tail {n q : ℕ} (u : Fin q → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * (n : ℝ) * euclNormSq u <
        euclNormSq ((matOfVec n q z).mulVec u)} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  let B : Matrix (Fin (n * q)) (Fin (n * q)) ℝ := fun a b =>
    if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
      u (finProdFinEquiv.symm a).2 * u (finProdFinEquiv.symm b).2
    else 0
  have hB_symm : B.IsSymm := by
    ext a b; dsimp only [B, Matrix.transpose_apply]
    by_cases h : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
    · rw [if_pos h, if_pos h.symm, mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hB_quad : ∀ z : Fin (n * q) → ℝ,
      dotProduct z (B.mulVec z) = euclNormSq ((matOfVec n q z).mulVec u) := fun z => by
    have hlhs : dotProduct z (B.mulVec z) =
        ∑ p₁ : Fin n × Fin q, ∑ p₂ : Fin n × Fin q,
          z (finProdFinEquiv p₁) *
            ((if p₁.1 = p₂.1 then u p₁.2 * u p₂.2 else 0) * z (finProdFinEquiv p₂)) := by
      unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [show (∑ a : Fin (n * q), ∑ b : Fin (n * q), z a * (B a b * z b)) =
          ∑ p₁ : Fin n × Fin q, ∑ b : Fin (n * q),
            z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) b * z b) from
        (Equiv.sum_comp finProdFinEquiv _).symm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [show (∑ b : Fin (n * q), z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) b * z b)) =
          ∑ p₂ : Fin n × Fin q,
            z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) (finProdFinEquiv p₂) * z (finProdFinEquiv p₂)) from
        (Equiv.sum_comp finProdFinEquiv _).symm]
      refine Finset.sum_congr rfl fun p₂ _ => by simp only [B, Equiv.symm_apply_apply]
    rw [hlhs]
    have hsplit : (∑ p₁ : Fin n × Fin q, ∑ p₂ : Fin n × Fin q,
        z (finProdFinEquiv p₁) * ((if p₁.1 = p₂.1 then u p₁.2 * u p₂.2 else 0) * z (finProdFinEquiv p₂))) =
        ∑ i : Fin n, (∑ j₁ : Fin q, z (finProdFinEquiv (i, j₁)) * u j₁) *
          (∑ j₂ : Fin q, z (finProdFinEquiv (i, j₂)) * u j₂) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hsplit]; simp only [euclNormSq, dotProduct, Matrix.mulVec, matOfVec]
  have hB_tr : Matrix.trace B = (n : ℝ) * euclNormSq u := by
    change ∑ a : Fin (n * q), B a a = _
    rw [show (∑ a : Fin (n * q), B a a) = ∑ p : Fin n × Fin q, B (finProdFinEquiv p) (finProdFinEquiv p) from
      (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
    simp only [B, Equiv.symm_apply_apply, ↓reduceIte, euclNormSq, dotProduct, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htail := psd_quadForm_upper_tail hB_symm (fun z => by rw [hB_quad]; exact euclNormSq_nonneg _) hs
  refine (measure_mono fun z hz => ?_).trans htail
  simp only [Set.mem_setOf_eq] at hz ⊢
  rw [hB_tr, hB_quad]; linarith

private lemma vec_gauss_mat_transpose_mul_tail {n k : ℕ} (v : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure (n * k) {z : Fin (n * k) → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * (k : ℝ) * euclNormSq v <
        euclNormSq ((matOfVec n k z)ᵀ.mulVec v)} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  let B : Matrix (Fin (n * k)) (Fin (n * k)) ℝ := fun a b =>
    if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then
      v (finProdFinEquiv.symm a).1 * v (finProdFinEquiv.symm b).1
    else 0
  have hB_symm : B.IsSymm := by
    ext a b; dsimp only [B, Matrix.transpose_apply]
    by_cases h : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2
    · rw [if_pos h, if_pos h.symm, mul_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hB_quad : ∀ z : Fin (n * k) → ℝ,
      dotProduct z (B.mulVec z) = euclNormSq ((matOfVec n k z)ᵀ.mulVec v) := fun z => by
    have hlhs : dotProduct z (B.mulVec z) =
        ∑ p₁ : Fin n × Fin k, ∑ p₂ : Fin n × Fin k,
          z (finProdFinEquiv p₁) *
            ((if p₁.2 = p₂.2 then v p₁.1 * v p₂.1 else 0) * z (finProdFinEquiv p₂)) := by
      unfold dotProduct; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [show (∑ a : Fin (n * k), ∑ b : Fin (n * k), z a * (B a b * z b)) =
          ∑ p₁ : Fin n × Fin k, ∑ b : Fin (n * k),
            z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) b * z b) from
        (Equiv.sum_comp finProdFinEquiv _).symm]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [show (∑ b : Fin (n * k), z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) b * z b)) =
          ∑ p₂ : Fin n × Fin k,
            z (finProdFinEquiv p₁) * (B (finProdFinEquiv p₁) (finProdFinEquiv p₂) * z (finProdFinEquiv p₂)) from
        (Equiv.sum_comp finProdFinEquiv _).symm]
      refine Finset.sum_congr rfl fun p₂ _ => by simp only [B, Equiv.symm_apply_apply]
    rw [hlhs]
    have hsplit : (∑ p₁ : Fin n × Fin k, ∑ p₂ : Fin n × Fin k,
        z (finProdFinEquiv p₁) * ((if p₁.2 = p₂.2 then v p₁.1 * v p₂.1 else 0) * z (finProdFinEquiv p₂))) =
        ∑ j : Fin k, (∑ i₁ : Fin n, z (finProdFinEquiv (i₁, j)) * v i₁) *
          (∑ i₂ : Fin n, z (finProdFinEquiv (i₂, j)) * v i₂) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Fintype.sum_prod_type_right]
      simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ => by ring
    rw [hsplit]; simp only [euclNormSq, dotProduct, Matrix.mulVec, Matrix.transpose_apply, matOfVec]
  have hB_tr : Matrix.trace B = (k : ℝ) * euclNormSq v := by
    change ∑ a : Fin (n * k), B a a = _
    rw [show (∑ a : Fin (n * k), B a a) = ∑ p : Fin n × Fin k, B (finProdFinEquiv p) (finProdFinEquiv p) from
      (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type_right]
    simp only [B, Equiv.symm_apply_apply, ↓reduceIte, euclNormSq, dotProduct, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htail := psd_quadForm_upper_tail hB_symm (fun z => by rw [hB_quad]; exact euclNormSq_nonneg _) hs
  refine (measure_mono fun z hz => ?_).trans htail
  simp only [Set.mem_setOf_eq] at hz ⊢
  rw [hB_tr, hB_quad]; linarith

/-! ### 1. Exact Nonzero-Tail-Signal (`β₂ ≠ 0`) Spike-Leakage & Tail-Bias Bounds -/

/-- **Non-Commuting Spike-Leakage Energy Bound (`FULL_TARGET` / `EXACT_INSTANCE`)**:
For ANY positive diagonal `s₁ : Fin k → ℝ`, ANY `G ⪰ c I_k` (`c > 0`), and `(G + diag(s₁⁻¹)) p = w`:
`‖p‖₂² ≤ c⁻² ‖w‖₂²` (zero commutativity between `G` and `Σ₁`!). -/
theorem spike_leakage_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (p w : Fin k → ℝ)
    (heq : (G + Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec p = w) :
    euclNormSq p ≤ c⁻¹ ^ 2 * euclNormSq w := by
  have hd := congr_arg (fun v => dotProduct p v) heq
  dsimp only at hd; rw [Matrix.add_mulVec, dotProduct_add] at hd
  have hdiag_nn : 0 ≤ dotProduct p ((Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec p) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun j _ => by
      have := inv_nonneg.mpr (hs₁ j).le; nlinarith [mul_self_nonneg (p j)]
  have hcs : dotProduct p w ≤ euclNorm p * euclNorm w :=
    le_of_abs_le (abs_dotProduct_le_euclNorm_mul p w)
  have hbd : c * euclNorm p ^ 2 ≤ euclNorm p * euclNorm w := by
    rw [euclNorm_sq]; linarith [hG p]
  have hlin : euclNorm p ≤ c⁻¹ * euclNorm w := by
    by_cases hp0 : euclNorm p = 0
    · rw [hp0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (euclNorm_nonneg w)
    · have hppos : 0 < euclNorm p := lt_of_le_of_ne (euclNorm_nonneg p) (Ne.symm hp0)
      have h3 : c * euclNorm p ≤ euclNorm w := by nlinarith
      rw [show c⁻¹ * euclNorm w = euclNorm w / c by ring, le_div_iff₀ hc]; linarith
  have hsq := pow_le_pow_left₀ (euclNorm_nonneg p) hlin 2
  rw [mul_pow, euclNorm_sq, euclNorm_sq] at hsq; exact hsq

set_option maxHeartbeats 800000 in
/-- **Deterministic Tail-Signal (`β₂ ≠ 0`) Excess-Risk Bound (`FULL_TARGET` / `EXACT_INSTANCE`)**:
Under the `G1`/`G2a` sandwiches and tail/spike norms `M_r, M_s`, bounds the population excess risk
of `b⁽²⁾ = (X₁ᵀ A⁻¹ (X₂ β₂), X₂ᵀ A⁻¹ (X₂ β₂) - β₂)` directly in terms of `∑ s₂_j β₂_j²`. -/
theorem blt_tail_signal_deterministic_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₂ : Fin q → ℝ) {s₂t sε : ℝ} (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hr_norm : let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
               let M := 1 + 2 * Real.sqrt sε + 2 * sε
               euclNormSq (Z₂.mulVec (D₂.mulVec β₂)) ≤ M * (n : ℝ) * ∑ j : Fin q, s₂ j * β₂ j ^ 2)
    (hsp_r : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
             let r := X₂.mulVec β₂
             let A₂ := X₂ * X₂ᵀ
             let M := 1 + 2 * Real.sqrt sε + 2 * sε
             euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec r)) ≤ M * (k : ℝ) * euclNormSq (A₂⁻¹.mulVec r)) :
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let r := X₂.mulVec β₂
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec r)
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec r) - β₂
    let M := 1 + 2 * Real.sqrt sε + 2 * sε
    ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤
      (2 + M / 128 + 36 * M ^ 2 * ((k : ℝ) / (n : ℝ))) * ∑ j : Fin q, s₂ j * β₂ j ^ 2 := by
  intro D₁ D₂ X₁ X₂ A r b₁ b₂ M
  set S_k := ∑ j : Fin q, s₂ j
  set tailE := ∑ j : Fin q, s₂ j * β₂ j ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have htailE_nn : 0 ≤ tailE := Finset.sum_nonneg fun j _ => mul_nonneg (hs₂ j) (sq_nonneg _)
  set A₂ := X₂ * X₂ᵀ
  have hA₂_symm : A₂.IsSymm := matrix_isSymm_mul_transpose X₂
  have hA_symm : A.IsSymm := by
    ext i j; simp [A, A₂, hA₂_symm.apply i j, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hA_pd : ∀ v : Fin n → ℝ, (S_k / 2) * euclNormSq v ≤ dotProduct v (A.mulVec v) := fun v => by
    have hnn : 0 ≤ dotProduct v ((X₁ * X₁ᵀ).mulVec v) := by
      rw [quad_mul_transpose_eq]; exact euclNormSq_nonneg _
    rw [Matrix.add_mulVec, dotProduct_add]; linarith [(hX₂_sw v).1]
  obtain ⟨_, hA₂inv_symm, hA₂_r, _, _, hA₂inv_op⟩ :=
    pd_matrix_inv_exists hA₂_symm (by positivity : 0 < S_k / 2) (fun v => (hX₂_sw v).1)
  obtain ⟨_, hAinv_symm, hA_r, _, hAinv_q, _⟩ :=
    pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
  obtain ⟨hA₂inv_lo, _, _⟩ := pd_inv_lower_and_norm_bounds hA₂_symm (by positivity : 0 < S_k / 2)
    (by positivity : 0 < 3 * S_k / 2) (fun v => (hX₂_sw v).1) (fun v => (hX₂_sw v).2)
  -- 1. Spike leakage term `∑ s₁_j b₁_j² ≤ 36 M² (k / n) tailE`
  let G : Matrix (Fin k) (Fin k) ℝ := Z₁ᵀ * A₂⁻¹ * Z₁
  let p : Fin k → ℝ := D₁.mulVec b₁
  have hD₁_sq : D₁ * D₁ = Matrix.diagonal s₁ := by
    ext i j; simp only [D₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h; exact Real.mul_self_sqrt (hs₁ i).le; rfl
  have hD₁_tr : D₁ᵀ = D₁ := by ext i j; by_cases h : i = j <;> simp [D₁, h, eq_comm]
  have hG_pd : ∀ v : Fin k → ℝ, ((n : ℝ) / (3 * S_k)) * euclNormSq v ≤ dotProduct v (G.mulVec v) := fun v => by
    have hq : dotProduct v (G.mulVec v) = dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
      dsimp only [G]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    rw [hq]
    have h1 := hA₂inv_lo (Z₁.mulVec v)
    rw [← quad_transpose_mul_eq Z₁ v] at h1
    have h3 : (3 * S_k / 2)⁻¹ * (((n : ℝ) / 2) * euclNormSq v) ≤
        (3 * S_k / 2)⁻¹ * dotProduct v ((Z₁ᵀ * Z₁).mulVec v) :=
      mul_le_mul_of_nonneg_left (hZ₁_lo v) (inv_nonneg.mpr (by positivity))
    have hc : (3 * S_k / 2)⁻¹ * ((n : ℝ) / 2) = (n : ℝ) / (3 * S_k) := by
      change (3 * (∑ j : Fin q, s₂ j) / 2)⁻¹ * ((n : ℝ) / 2) = (n : ℝ) / (3 * ∑ j : Fin q, s₂ j)
      field_simp [hS_pos.ne']
    calc ((n : ℝ) / (3 * S_k)) * euclNormSq v
        = (3 * S_k / 2)⁻¹ * (((n : ℝ) / 2) * euclNormSq v) := by rw [← mul_assoc, hc]
      _ ≤ (3 * S_k / 2)⁻¹ * dotProduct v ((Z₁ᵀ * Z₁).mulVec v) := h3
      _ ≤ dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
            have h2 := hA₂inv_lo (Z₁.mulVec v); rwa [← quad_transpose_mul_eq Z₁ v] at h2
  have hp_eq : (G + Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec p = Z₁ᵀ.mulVec (A₂⁻¹.mulVec r) := by
    have hp_rw : p = (Matrix.diagonal s₁).mulVec (Z₁ᵀ.mulVec (A⁻¹.mulVec r)) := by
      calc p = D₁.mulVec ((D₁ * Z₁ᵀ).mulVec (A⁻¹.mulVec r)) := by
              dsimp only [p, b₁, X₁]; rw [Matrix.transpose_mul, hD₁_tr]
        _ = (D₁ * (D₁ * Z₁ᵀ)).mulVec (A⁻¹.mulVec r) := Matrix.mulVec_mulVec _ _ _
        _ = (Matrix.diagonal s₁ * Z₁ᵀ).mulVec (A⁻¹.mulVec r) := by rw [← Matrix.mul_assoc, hD₁_sq]
        _ = (Matrix.diagonal s₁).mulVec (Z₁ᵀ.mulVec (A⁻¹.mulVec r)) := (Matrix.mulVec_mulVec _ _ _).symm
    have hinv_s : Matrix.diagonal (fun j => (s₁ j)⁻¹) * Matrix.diagonal s₁ = 1 := by
      ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h; exact inv_mul_cancel₀ (hs₁ i).ne'; rfl
    have hdiag_cancel : (Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec p = Z₁ᵀ.mulVec (A⁻¹.mulVec r) := by
      rw [hp_rw, Matrix.mulVec_mulVec, hinv_s, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, hdiag_cancel, hp_rw]
    have hG_term : G.mulVec ((Matrix.diagonal s₁).mulVec (Z₁ᵀ.mulVec (A⁻¹.mulVec r))) =
        (Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ) * A⁻¹).mulVec r := by
      have hX1X1 : X₁ * X₁ᵀ = Z₁ * Matrix.diagonal s₁ * Z₁ᵀ := by
        dsimp only [X₁]; rw [Matrix.transpose_mul, hD₁_tr, Matrix.mul_assoc Z₁, ← Matrix.mul_assoc D₁,
          hD₁_sq]; simp only [Matrix.mul_assoc]
      rw [hX1X1]; dsimp only [G]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hz1 : Z₁ᵀ.mulVec (A⁻¹.mulVec r) = (Z₁ᵀ * A⁻¹).mulVec r := Matrix.mulVec_mulVec _ _ _
    rw [hG_term, hz1, ← Matrix.add_mulVec]
    have hfactor : Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ) * A⁻¹ + Z₁ᵀ * A⁻¹ = Z₁ᵀ * A₂⁻¹ := by
      calc Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ) * A⁻¹ + Z₁ᵀ * A⁻¹
          = Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ) * A⁻¹ + Z₁ᵀ * (A₂⁻¹ * A₂) * A⁻¹ := by
              rw [show A₂⁻¹ * A₂ = 1 from by
                have := congrArg Matrix.transpose hA₂_r
                rw [Matrix.transpose_mul, hA₂_symm.eq, hA₂inv_symm.eq, Matrix.transpose_one] at this
                exact this, Matrix.mul_one]
        _ = Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ + A₂) * A⁻¹ := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Z₁ᵀ * A₂⁻¹ * (A * A⁻¹) := by
              rw [show X₁ * X₁ᵀ + A₂ = A from add_comm _ _]; simp only [Matrix.mul_assoc]
        _ = Z₁ᵀ * A₂⁻¹ := by rw [hA_r, Matrix.mul_one]
    rw [hfactor, ← Matrix.mulVec_mulVec]
  have hp_bd := spike_leakage_energy_bound s₁ hs₁ (by positivity : 0 < (n : ℝ) / (3 * S_k))
    hG_pd p (Z₁ᵀ.mulVec (A₂⁻¹.mulVec r)) hp_eq
  have hp_sq : euclNormSq p = ∑ j : Fin k, s₁ j * b₁ j ^ 2 := by
    simp only [euclNormSq, dotProduct, p, D₁, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc Real.sqrt (s₁ j) * b₁ j * (Real.sqrt (s₁ j) * b₁ j)
        = (Real.sqrt (s₁ j) * Real.sqrt (s₁ j)) * b₁ j ^ 2 := by ring
      _ = s₁ j * b₁ j ^ 2 := by rw [Real.mul_self_sqrt (hs₁ j).le]
  have hr_eq : r = Z₂.mulVec (D₂.mulVec β₂) := by
    dsimp only [r, X₂]; rw [Matrix.mulVec_mulVec]
  have hAr_sq : euclNormSq (A₂⁻¹.mulVec r) ≤ (2 / S_k) ^ 2 * euclNormSq r := by
    have h1 := hA₂inv_op r
    rw [show (S_k / 2)⁻¹ = 2 / S_k by field_simp [hS_pos.ne']] at h1
    have h2 := pow_le_pow_left₀ (euclNorm_nonneg _) h1 2
    rw [mul_pow, euclNorm_sq, euclNorm_sq] at h2; exact h2
  have hspike_bd : ∑ j : Fin k, s₁ j * b₁ j ^ 2 ≤ 36 * M ^ 2 * ((k : ℝ) / (n : ℝ)) * tailE := by
    have h1 : ∑ j : Fin k, s₁ j * b₁ j ^ 2 ≤
        ((n : ℝ) / (3 * S_k))⁻¹ ^ 2 * (M * (k : ℝ) * ((2 / S_k) ^ 2 * (M * (n : ℝ) * tailE))) := by
      rw [← hp_sq]; refine hp_bd.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      refine hsp_r.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hAr_sq.trans (mul_le_mul_of_nonneg_left (hr_eq ▸ hr_norm) (sq_nonneg _))
    refine h1.trans_eq ?_; field_simp [hn_pos.ne', hS_pos.ne']; ring
  -- 2. Tail bias term `∑ s₂_j b₂_j² ≤ (2 + M / 128) tailE`
  have hX₂Ar_sq : euclNormSq (X₂ᵀ.mulVec (A⁻¹.mulVec r)) ≤ (2 / S_k) * euclNormSq r := by
    set z := A⁻¹.mulVec r
    have h1 : euclNormSq (X₂ᵀ.mulVec z) = dotProduct z (A₂.mulVec z) := (quad_mul_transpose_eq X₂ z).symm
    have h2 : dotProduct z (A₂.mulVec z) ≤ dotProduct z (A.mulVec z) := by
      have hnn : 0 ≤ dotProduct z ((X₁ * X₁ᵀ).mulVec z) := by
        rw [quad_mul_transpose_eq]; exact euclNormSq_nonneg _
      dsimp only [A]; rw [Matrix.add_mulVec, dotProduct_add]; linarith
    have h3 : dotProduct z (A.mulVec z) = dotProduct r (A⁻¹.mulVec r) := by
      have hAz : A.mulVec z = r := by dsimp only [z]; rw [Matrix.mulVec_mulVec, hA_r, Matrix.one_mulVec]
      rw [hAz, dotProduct_comm]
    rw [h1]; refine h2.trans (h3.le.trans ?_)
    have h4 := hAinv_q r
    rwa [show (S_k / 2)⁻¹ = 2 / S_k by field_simp [hS_pos.ne']] at h4
  have hlog9 : (2 : ℝ) ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 9)]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hL_ratio : 4 * L₂ * (n : ℝ) / S_k ≤ 1 / 128 := by
    rw [div_le_iff₀ hS_pos]
    have : 256 * L₂ * ((n : ℝ) * 2) ≤ 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have htail_bd : ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤ (2 + M / 128) * tailE := by
    have hsplit : ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤
        2 * tailE + 2 * ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j) ^ 2 := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) fun j _ =>
        show s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j - β₂ j) ^ 2 ≤
            2 * (s₂ j * β₂ j ^ 2) + 2 * (s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j) ^ 2) by
          nlinarith [hs₂ j, sq_nonneg (X₂ᵀ.mulVec (A⁻¹.mulVec r) j + β₂ j)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h; exact h
    have hterm2 : ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j) ^ 2 ≤
        L₂ * euclNormSq (X₂ᵀ.mulVec (A⁻¹.mulVec r)) := by
      simp only [euclNormSq, dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [← sq]; exact mul_le_mul_of_nonneg_right (hs₂L j) (sq_nonneg _)
    have hbd2 : 2 * (L₂ * euclNormSq (X₂ᵀ.mulVec (A⁻¹.mulVec r))) ≤ (M / 128) * tailE := by
      calc 2 * (L₂ * euclNormSq (X₂ᵀ.mulVec (A⁻¹.mulVec r)))
          ≤ 2 * (L₂ * ((2 / S_k) * (M * (n : ℝ) * tailE))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hL₂) (by norm_num)
              exact hX₂Ar_sq.trans (mul_le_mul_of_nonneg_left (hr_eq ▸ hr_norm) (by positivity))
        _ = (4 * L₂ * (n : ℝ) / S_k) * (M * tailE) := by ring
        _ ≤ (1 / 128 : ℝ) * (M * tailE) :=
              mul_le_mul_of_nonneg_right hL_ratio (mul_nonneg hM_nn htailE_nn)
        _ = (M / 128) * tailE := by ring
    linarith
  linarith

/-! ### 2. End-to-End Full-Signal (`β₁, β₂`) Finite-Sample BLT Upper Bound -/

set_option maxHeartbeats 1200000 in
/-- **D54 Full-Signal BLT Theorem (`FULL_TARGET` / `EXACT_INSTANCE`)**:
Extends `D51.blt_finite_sample_benign_overfitting` to **arbitrary nonzero tail signal `β₂ : Fin q → ℝ`**
(`y = X₁ β₁ + X₂ β₂ + σ ε`) on the genuine product Gaussian law! -/
theorem blt_full_signal_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) (β₂ : Fin q → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let M := 1 + 2 * Real.sqrt sε + 2 * sε
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        2 * (20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
          σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
            8 * M * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)) +
        (4 + M / 64 + 72 * M ^ 2 * ((k : ℝ) / (n : ℝ))) * ∑ j : Fin q, s₂ j * β₂ j ^ 2} ≥
      1 - ENNReal.ofReal (4 * Real.exp (-s₁t) + 5 * Real.exp (-s₂t) + 4 * Real.exp (-sε)) := by
  intro μ S_k Q_k D₁ D₂ M
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD₁_m := blt_finite_sample_benign_overfitting hn hk s₁ hs₁ s₂ hs₂ hL₂ hs₂L β₁
    hσ hs₁t hs₂t hsε hn_spikes hrk hS_pos
  set d51Rhs := 20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
    σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
      8 * M * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)
  let Good₁ : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) :=
    {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
         let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
         let y₁ := X₁.mulVec β₁ + σ • ε
         let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y₁) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y₁)
         IsUnit A ∧
         X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y₁)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y₁)) = y₁ ∧
         (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ d51Rhs}
  have hM_Z₁ : ∀ i j, Measurable fun z₁ : Fin (n * k) → ℝ => matOfVec n k z₁ i j :=
    fun _ _ => measurable_pi_apply _
  have hM_Z₂ : ∀ i j, Measurable fun z₂ : Fin (n * q) → ℝ => matOfVec n q z₂ i j :=
    fun _ _ => measurable_pi_apply _
  have hM_X₁ : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      (matOfVec n k ω.1 * D₁) i j := fun i j => by
    simp only [Matrix.mul_apply, D₁, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ((hM_Z₁ i j).comp measurable_fst).mul_const _
  have hM_X₂z : ∀ i j, Measurable fun z₂ : Fin (n * q) → ℝ => (matOfVec n q z₂ * D₂) i j := fun i j => by
    simp only [Matrix.mul_apply, D₂, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (hM_Z₂ i j).mul_const _
  have hM_X₂ : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      (matOfVec n q ω.2.1 * D₂) i j := fun i j => (hM_X₂z i j).comp (measurable_fst.comp measurable_snd)
  have hM_A : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
       (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ) i j := fun i j => by
    change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      (∑ r : Fin q, (matOfVec n q ω.2.1 * D₂) i r * (matOfVec n q ω.2.1 * D₂) j r) +
      (∑ r : Fin k, (matOfVec n k ω.1 * D₁) i r * (matOfVec n k ω.1 * D₁) j r)
    exact (Finset.measurable_sum _ fun r _ => (hM_X₂ i r).mul (hM_X₂ j r)).add
      (Finset.measurable_sum _ fun r _ => (hM_X₁ i r).mul (hM_X₁ j r))
  have hM_Ainv := measurable_mat_inv _ hM_A
  have hM_y₁ : ∀ i, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2) i := fun i => by
    have h1 : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        ∑ j : Fin k, (matOfVec n k ω.1 * D₁) i j * β₁ j :=
      Finset.measurable_sum _ fun j _ => (hM_X₁ i j).mul_const _
    have h2 : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) => σ * ω.2.2 i :=
      measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    exact h1.add h2
  have hM_Aiy₁ : ∀ i, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
        (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
        ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2)) i := fun i => by
    change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ∑ j : Fin n, ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
        (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹ i j *
        ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2) j
    exact Finset.measurable_sum _ fun j _ => (hM_Ainv i j).mul (hM_y₁ j)
  have hM_b₁ : ∀ j : Fin k, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n k ω.1 * D₁)ᵀ.mulVec
        (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
          (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
          ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2))) j := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun r _ => (hM_X₁ r j).mul (hM_Aiy₁ r)
  have hM_b₂ : ∀ j : Fin q, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n q ω.2.1 * D₂)ᵀ.mulVec
        (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
          (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
          ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2))) j := fun j => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun r _ => (hM_X₂ r j).mul (hM_Aiy₁ r)
  have hGood₁_meas : MeasurableSet Good₁ := by
    have hm_unit : MeasurableSet {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
        IsUnit ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
          (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)} := by
      have : {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
          IsUnit ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
            (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)} =
          {ω | ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
            (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ).det ≠ 0} := by
        ext ω; simp [Matrix.isUnit_iff_isUnit_det]
      rw [this]; exact (measurableSet_singleton 0).compl.preimage (measurable_mat_det _ hM_A)
    have hm_eq : MeasurableSet {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
        let X₁ := matOfVec n k ω.1 * D₁; let X₂ := matOfVec n q ω.2.1 * D₂
        let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ; let y₁ := X₁.mulVec β₁ + σ • ω.2.2
        X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y₁)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y₁)) = y₁} := by
      rw [show {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
          let X₁ := matOfVec n k ω.1 * D₁; let X₂ := matOfVec n q ω.2.1 * D₂
          let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ; let y₁ := X₁.mulVec β₁ + σ • ω.2.2
          X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y₁)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y₁)) = y₁} =
          ⋂ i : Fin n, {ω |
            let X₁ := matOfVec n k ω.1 * D₁; let X₂ := matOfVec n q ω.2.1 * D₂
            let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ; let y₁ := X₁.mulVec β₁ + σ • ω.2.2
            (X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y₁)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y₁))) i = y₁ i} by
        ext ω; simp [funext_iff]]
      refine MeasurableSet.iInter fun i => measurableSet_eq_fun ?_ (hM_y₁ i)
      change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        (∑ j : Fin k, (matOfVec n k ω.1 * D₁) i j *
          ((matOfVec n k ω.1 * D₁)ᵀ.mulVec
            (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
              (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
              ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2)) j)) +
        (∑ j : Fin q, (matOfVec n q ω.2.1 * D₂) i j *
          ((matOfVec n q ω.2.1 * D₂)ᵀ.mulVec
            (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
              (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
              ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2)) j))
      exact (Finset.measurable_sum _ fun j _ => (hM_X₁ i j).mul (hM_b₁ j)).add
        (Finset.measurable_sum _ fun j _ => (hM_X₂ i j).mul (hM_b₂ j))
    have hm_bd : MeasurableSet {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
        let X₁ := matOfVec n k ω.1 * D₁; let X₂ := matOfVec n q ω.2.1 * D₂
        let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ; let y₁ := X₁.mulVec β₁ + σ • ω.2.2
        let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y₁) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y₁)
        ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤ d51Rhs} := by
      have hm1 : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          ∑ j : Fin k, s₁ j * ((matOfVec n k ω.1 * D₁)ᵀ.mulVec
            (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
              (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
              ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2)) j - β₁ j) ^ 2 :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (((hM_b₁ j).sub measurable_const).pow_const 2)
      have hm2 : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          ∑ j : Fin q, s₂ j * ((matOfVec n q ω.2.1 * D₂)ᵀ.mulVec
            (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
              (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹.mulVec
              ((matOfVec n k ω.1 * D₁).mulVec β₁ + σ • ω.2.2)) j) ^ 2 :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul ((hM_b₂ j).pow_const 2)
      exact measurableSet_le (hm1.add hm2) measurable_const
    exact hm_unit.inter (hm_eq.inter hm_bd)
  have hGood₁_compl : μ Good₁ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε)) := by
    have hμu : μ Set.univ = 1 := measure_univ
    rw [measure_compl hGood₁_meas (by simp [hμu])]
    have : μ Set.univ - μ Good₁ ≤
        1 - (1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε))) :=
      tsub_le_tsub hμu.le hD₁_m
    refine this.trans ?_
    exact tsub_le_iff_right.mpr (by rw [add_comm]; exact le_tsub_add)
  -- `G1`, `G2a`, `E_r`, `E_sp`
  let G1 : Set (Fin (n * k) → ℝ) := {z₁ | ∀ v : Fin k → ℝ,
    ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ∧
    dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v}
  let G2a : Set (Fin (n * q) → ℝ) := {z₂ |
    let X₂ := matOfVec n q z₂ * D₂
    ∀ v : Fin n → ℝ,
      (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
      dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v}
  have hG1_bd : stdGaussMeasure (n * k) G1ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hw := D48WishartRidge.wishart_isotropic_opNorm_concentration hn hk hs₁t
    refine (measure_mono ?_).trans hw
    intro z₁ hz₁ hOp; apply hz₁; intro v
    set x₁ := (k : ℝ) * Real.log 9 + s₁t
    set ε₁ := 2 * (2 * Real.sqrt (x₁ / (n : ℝ)) + 2 * x₁ / (n : ℝ))
    have hε₁ : ε₁ ≤ 1 / 2 := by
      have hdiv : x₁ / (n : ℝ) ≤ 1 / 256 := by rw [div_le_iff₀ hn_pos]; dsimp only [x₁]; linarith
      have hsq : Real.sqrt (x₁ / (n : ℝ)) ≤ 1 / 16 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [ε₁]; rw [mul_div_assoc]; linarith
    have hcs : |dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v)| ≤
        ε₁ * euclNormSq v :=
      (abs_dotProduct_le_euclNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left (hOp v) (euclNorm_nonneg v)).trans_eq
          (by rw [← mul_left_comm, ← sq, euclNorm_sq])
    have hdiff : dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v) =
        (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) - euclNormSq v := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, D48WishartRidge.sampleCov,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
    rw [hdiff, abs_le] at hcs
    have hlo := mul_le_mul_of_nonneg_left (show (1 - ε₁) * euclNormSq v ≤
      (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) by linarith) hn_pos.le
    have hhi := mul_le_mul_of_nonneg_left (show
      (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤
      (1 + ε₁) * euclNormSq v by linarith) hn_pos.le
    rw [← mul_assoc (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', one_mul] at hlo hhi
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · rw [show (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((1 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (euclNormSq_nonneg v)) hn_pos.le
    · rw [show 3 * (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((3 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (euclNormSq_nonneg v)) hn_pos.le
  have hG2a_bd : stdGaussMeasure (n * q) G2aᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) :=
    weighted_wishart_row_gram_sandwich hn s₂ hL₂ hs₂ hs₂L hs₂t hrk
  let E1 : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := Prod.fst ⁻¹' G1ᶜ
  let E2a : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := (Prod.fst ∘ Prod.snd) ⁻¹' G2aᶜ
  let E_r : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) :=
    {ω | M * (n : ℝ) * ∑ j : Fin q, s₂ j * β₂ j ^ 2 < euclNormSq ((matOfVec n q ω.2.1).mulVec (D₂.mulVec β₂))}
  let E_sp : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) :=
    {ω | ω.2.1 ∈ G2a ∧
      let X₂ := matOfVec n q ω.2.1 * D₂
      let r := X₂.mulVec β₂
      let A₂ := X₂ * X₂ᵀ
      M * (k : ℝ) * euclNormSq (A₂⁻¹.mulVec r) < euclNormSq ((matOfVec n k ω.1)ᵀ.mulVec (A₂⁻¹.mulVec r))}
  have hE1_m : μ E1 ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hm : μ E1 = stdGaussMeasure (n * k) G1ᶜ := by
      dsimp only [μ]
      rw [show E1 = G1ᶜ ×ˢ (Set.univ : Set ((Fin (n * q) → ℝ) × (Fin n → ℝ))) by ext ω; simp [E1],
        Measure.prod_prod, measure_univ, mul_one]
    exact hm ▸ hG1_bd
  have hE2a_m : μ E2a ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) := by
    have hm : μ E2a = stdGaussMeasure (n * q) G2aᶜ := by
      dsimp only [μ]
      rw [show E2a = (Set.univ : Set (Fin (n * k) → ℝ)) ×ˢ (G2aᶜ ×ˢ (Set.univ : Set (Fin n → ℝ))) by
        ext ω; simp [E2a], Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    exact hm ▸ hG2a_bd
  have hEr_m : μ E_r ≤ ENNReal.ofReal (Real.exp (-sε)) := by
    let Sr : Set (Fin (n * q) → ℝ) :=
      {z₂ | M * (n : ℝ) * ∑ j : Fin q, s₂ j * β₂ j ^ 2 < euclNormSq ((matOfVec n q z₂).mulVec (D₂.mulVec β₂))}
    have hm : μ E_r = stdGaussMeasure (n * q) Sr := by
      dsimp only [μ]
      rw [show E_r = (Set.univ : Set (Fin (n * k) → ℝ)) ×ˢ (Sr ×ˢ (Set.univ : Set (Fin n → ℝ))) by
        ext ω; simp [E_r, Sr], Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
    have hnorm_u : euclNormSq (D₂.mulVec β₂) = ∑ j : Fin q, s₂ j * β₂ j ^ 2 := by
      simp only [euclNormSq, dotProduct, D₂, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc Real.sqrt (s₂ j) * β₂ j * (Real.sqrt (s₂ j) * β₂ j)
          = (Real.sqrt (s₂ j) * Real.sqrt (s₂ j)) * β₂ j ^ 2 := by ring
        _ = s₂ j * β₂ j ^ 2 := by rw [Real.mul_self_sqrt (hs₂ j)]
    rw [hm]
    refine (measure_mono fun z₂ hz₂ => ?_).trans (vec_gauss_mat_mul_tail (D₂.mulVec β₂) hsε)
    dsimp only [Sr, Set.mem_setOf_eq] at hz₂ ⊢
    rwa [hnorm_u]
  have hEsp_m : μ E_sp ≤ ENNReal.ofReal (Real.exp (-sε)) := by
    have hG2a_meas : MeasurableSet G2a := measurableSet_quad_sandwich
      (fun z₂ => (matOfVec n q z₂ * D₂) * (matOfVec n q z₂ * D₂)ᵀ)
      (fun i j => by
        change Measurable fun z₂ => ∑ r : Fin q, (matOfVec n q z₂ * D₂) i r * (matOfVec n q z₂ * D₂) j r
        exact Finset.measurable_sum _ fun r _ => (hM_X₂z i r).mul (hM_X₂z j r)) _ _
    have hM_A₂inv := measurable_mat_inv
      (fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        (matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)
      (fun i j => by
        change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          ∑ r : Fin q, (matOfVec n q ω.2.1 * D₂) i r * (matOfVec n q ω.2.1 * D₂) j r
        exact Finset.measurable_sum _ fun r _ => (hM_X₂ i r).mul (hM_X₂ j r))
    have hM_v : ∀ i, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec
          ((matOfVec n q ω.2.1 * D₂).mulVec β₂)) i := fun i => by
      change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        ∑ j : Fin n, ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹ i j *
          ∑ r : Fin q, (matOfVec n q ω.2.1 * D₂) j r * β₂ r
      exact Finset.measurable_sum _ fun j _ => (hM_A₂inv i j).mul
        (Finset.measurable_sum _ fun r _ => (hM_X₂ j r).mul_const _)
    have hEsp_meas : MeasurableSet E_sp := by
      have hm_lhs : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          M * (k : ℝ) * euclNormSq (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec
            ((matOfVec n q ω.2.1 * D₂).mulVec β₂)) := by
        dsimp only [euclNormSq, dotProduct]
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ => (hM_v i).mul (hM_v i))
      have hm_rhs : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          euclNormSq ((matOfVec n k ω.1)ᵀ.mulVec
            (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec
              ((matOfVec n q ω.2.1 * D₂).mulVec β₂))) := by
        simp only [euclNormSq, dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun j _ =>
          (Finset.measurable_sum _ fun i _ => ((hM_Z₁ i j).comp measurable_fst).mul (hM_v i)).mul
          (Finset.measurable_sum _ fun i _ => ((hM_Z₁ i j).comp measurable_fst).mul (hM_v i))
      show MeasurableSet E_sp
      dsimp only [E_sp]
      exact (hG2a_meas.preimage (measurable_fst.comp measurable_snd)).inter (measurableSet_lt hm_lhs hm_rhs)
    let Ssp : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ)) :=
      {p | p.2 ∈ G2a ∧
        let X₂ := matOfVec n q p.2 * D₂; let r := X₂.mulVec β₂; let A₂ := X₂ * X₂ᵀ
        M * (k : ℝ) * euclNormSq (A₂⁻¹.mulVec r) < euclNormSq ((matOfVec n k p.1)ᵀ.mulVec (A₂⁻¹.mulVec r))}
    have hpre : (fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) => (p.1, p.2, (0 : Fin n → ℝ))) ⁻¹' E_sp = Ssp := by
      ext p; simp only [E_sp, Ssp, Set.mem_preimage, Set.mem_setOf_eq]
    have hSsp_meas : MeasurableSet Ssp := by
      rw [← hpre]
      exact hEsp_meas.preimage (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (0 : Fin n → ℝ)))))
    have hm : μ E_sp = (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q)) Ssp := by
      dsimp only [μ]
      rw [Measure.prod_apply hEsp_meas, Measure.prod_apply hSsp_meas]
      refine lintegral_congr fun z₁ => ?_
      have hsec_m : MeasurableSet ((fun p : (Fin (n * q) → ℝ) × (Fin n → ℝ) => (z₁, p)) ⁻¹' E_sp) :=
        hEsp_meas.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.prod_apply hsec_m]
      have hcongr : ∀ z₂ : Fin (n * q) → ℝ,
          stdGaussMeasure n ((Prod.mk z₂) ⁻¹' ((fun p => (z₁, p)) ⁻¹' E_sp)) =
            ((Prod.mk z₁) ⁻¹' Ssp).indicator (fun _ => (1 : ENNReal)) z₂ := fun z₂ => by
        by_cases h : (z₁, z₂) ∈ Ssp
        · rw [Set.indicator_of_mem (show z₂ ∈ Prod.mk z₁ ⁻¹' Ssp from h),
            show (Prod.mk z₂) ⁻¹' ((fun p => (z₁, p)) ⁻¹' E_sp) = Set.univ by
            ext ε; simp only [Set.mem_preimage, Set.mem_univ, iff_true, E_sp, Ssp, Set.mem_setOf_eq] at h ⊢; exact h,
            measure_univ]
        · rw [Set.indicator_of_notMem (show z₂ ∉ Prod.mk z₁ ⁻¹' Ssp from h),
            show (Prod.mk z₂) ⁻¹' ((fun p => (z₁, p)) ⁻¹' E_sp) = ∅ by
            ext ε; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, E_sp, Ssp, Set.mem_setOf_eq] at h ⊢; exact h,
            measure_empty]
      simp_rw [hcongr]
      exact lintegral_indicator_one (hSsp_meas.preimage (measurable_const.prodMk measurable_id))
    rw [hm, Measure.prod_apply_symm hSsp_meas]
    calc ∫⁻ z₂, stdGaussMeasure (n * k) {z₁ | (z₁, z₂) ∈ Ssp} ∂stdGaussMeasure (n * q)
        ≤ ∫⁻ _z₂, ENNReal.ofReal (Real.exp (-sε)) ∂stdGaussMeasure (n * q) := by
            refine lintegral_mono fun z₂ => ?_
            by_cases h2 : z₂ ∈ G2a
            · let X₂ := matOfVec n q z₂ * D₂; let r := X₂.mulVec β₂; let A₂ := X₂ * X₂ᵀ
              refine (measure_mono fun z₁ hz₁ => ?_).trans (vec_gauss_mat_transpose_mul_tail (A₂⁻¹.mulVec r) hsε)
              exact hz₁.2
            · simp [Ssp, h2]
      _ = ENNReal.ofReal (Real.exp (-sε)) := by simp [lintegral_const, measure_univ]
  let Good := {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
    let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
    let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let y := X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ε
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
    IsUnit A ∧
    X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
    (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
      2 * d51Rhs + (4 + M / 64 + 72 * M ^ 2 * ((k : ℝ) / (n : ℝ))) * ∑ j : Fin q, s₂ j * β₂ j ^ 2}
  have hsub : Goodᶜ ⊆ Good₁ᶜ ∪ E1 ∪ E2a ∪ E_r ∪ E_sp := by
    intro ω hω; by_contra hnone
    simp only [Set.mem_union, not_or, E1, E2a, Set.mem_preimage, Set.mem_compl_iff,
      Function.comp_apply, not_not] at hnone
    obtain ⟨⟨⟨⟨hg1, h1⟩, h2a⟩, hr⟩, hsp⟩ := hnone
    have hr_le : euclNormSq ((matOfVec n q ω.2.1).mulVec (D₂.mulVec β₂)) ≤
        M * (n : ℝ) * ∑ j : Fin q, s₂ j * β₂ j ^ 2 := by
      by_contra hgt; exact hr (lt_of_not_ge hgt)
    have hsp_le : let X₂ := matOfVec n q ω.2.1 * D₂; let r := X₂.mulVec β₂; let A₂ := X₂ * X₂ᵀ
        euclNormSq ((matOfVec n k ω.1)ᵀ.mulVec (A₂⁻¹.mulVec r)) ≤
          M * (k : ℝ) * euclNormSq (A₂⁻¹.mulVec r) := by
      by_contra hgt; exact hsp ⟨h2a, lt_of_not_ge hgt⟩
    have htail := blt_tail_signal_deterministic_bound hn s₁ hs₁ s₂ hs₂ hL₂ hs₂L
      (matOfVec n k ω.1) (matOfVec n q ω.2.1) β₂ hs₂t hsε (fun v => (h1 v).1) h2a hrk hS_pos hr_le hsp_le
    dsimp only [Good₁, Set.mem_setOf_eq] at hg1
    set X₁ := matOfVec n k ω.1 * D₁; set X₂ := matOfVec n q ω.2.1 * D₂
    set A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    set y₁ := X₁.mulVec β₁ + σ • ω.2.2; set r := X₂.mulVec β₂
    set y := y₁ + r
    have hy_eq : X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ω.2.2 = y := by dsimp only [y, y₁, r]; abel
    have hA_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hg1.1)
    have hfit_r : X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec r)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec r)) = r := by
      have h1 : X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec r)) = (X₁ * X₁ᵀ).mulVec (A⁻¹.mulVec r) :=
        Matrix.mulVec_mulVec _ _ _
      have h2 : X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec r)) = (X₂ * X₂ᵀ).mulVec (A⁻¹.mulVec r) :=
        Matrix.mulVec_mulVec _ _ _
      rw [h1, h2, add_comm, ← Matrix.add_mulVec, show X₂ * X₂ᵀ + X₁ * X₁ᵀ = A from rfl,
        Matrix.mulVec_mulVec, hA_r, Matrix.one_mulVec]
    have hfit : X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y := by
      have : X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) =
          (X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y₁)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y₁))) +
          (X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec r)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec r))) := by
        dsimp only [y]; simp only [Matrix.mulVec_add]; abel
      rw [this, hg1.2.1, hfit_r]
    have hsplit_s1 : ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec y) j - β₁ j) ^ 2 ≤
        2 * ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec y₁) j - β₁ j) ^ 2 +
        2 * ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec r) j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : X₁ᵀ.mulVec (A⁻¹.mulVec y) j - β₁ j =
          (X₁ᵀ.mulVec (A⁻¹.mulVec y₁) j - β₁ j) + X₁ᵀ.mulVec (A⁻¹.mulVec r) j := by
        dsimp only [y]; simp only [Matrix.mulVec_add, Pi.add_apply]; ring
      rw [heq]; nlinarith [hs₁ j, sq_nonneg ((X₁ᵀ.mulVec (A⁻¹.mulVec y₁) j - β₁ j) - X₁ᵀ.mulVec (A⁻¹.mulVec r) j)]
    have hsplit_s2 : ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec y) j - β₂ j) ^ 2 ≤
        2 * ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec y₁) j) ^ 2 +
        2 * ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j - β₂ j) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : X₂ᵀ.mulVec (A⁻¹.mulVec y) j - β₂ j =
          X₂ᵀ.mulVec (A⁻¹.mulVec y₁) j + (X₂ᵀ.mulVec (A⁻¹.mulVec r) j - β₂ j) := by
        dsimp only [y]; simp only [Matrix.mulVec_add, Pi.add_apply]; ring
      rw [heq]; nlinarith [hs₂ j, sq_nonneg (X₂ᵀ.mulVec (A⁻¹.mulVec y₁) j - (X₂ᵀ.mulVec (A⁻¹.mulVec r) j - β₂ j))]
    exact hω ⟨hg1.1, hy_eq.symm ▸ hfit, by
      change ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec (X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ω.2.2)) j - β₁ j) ^ 2 +
        ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec (X₁.mulVec β₁ + X₂.mulVec β₂ + σ • ω.2.2)) j - β₂ j) ^ 2 ≤ _
      rw [hy_eq]
      dsimp only [M] at htail ⊢
      have hg1_bd := hg1.2.2
      simp only [Pi.sub_apply] at hg1_bd
      have htail_bd : ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec r) j) ^ 2 +
          ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec r) j - β₂ j) ^ 2 ≤
          (2 + (1 + 2 * Real.sqrt sε + 2 * sε) / 128 +
            36 * (1 + 2 * Real.sqrt sε + 2 * sε) ^ 2 * ((k : ℝ) / (n : ℝ))) *
            ∑ j : Fin q, s₂ j * β₂ j ^ 2 := by
        simpa only [Pi.sub_apply] using htail
      linarith [hg1_bd, htail_bd, hsplit_s1, hsplit_s2]⟩
  have hbad : μ Goodᶜ ≤ ENNReal.ofReal (4 * Real.exp (-s₁t) + 5 * Real.exp (-s₂t) + 4 * Real.exp (-sε)) := by
    calc μ Goodᶜ
        ≤ μ (Good₁ᶜ ∪ E1 ∪ E2a ∪ E_r ∪ E_sp) := measure_mono hsub
      _ ≤ μ (Good₁ᶜ ∪ E1 ∪ E2a ∪ E_r) + μ E_sp := measure_union_le _ _
      _ ≤ (μ (Good₁ᶜ ∪ E1 ∪ E2a) + μ E_r) + μ E_sp := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((μ (Good₁ᶜ ∪ E1) + μ E2a) + μ E_r) + μ E_sp :=
            add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ ≤ (((μ Good₁ᶜ + μ E1) + μ E2a) + μ E_r) + μ E_sp :=
            add_le_add (add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε)) +
            ENNReal.ofReal (2 * Real.exp (-s₁t)) + ENNReal.ofReal (2 * Real.exp (-s₂t)) +
            ENNReal.ofReal (Real.exp (-sε)) + ENNReal.ofReal (Real.exp (-sε)) :=
          add_le_add (add_le_add (add_le_add (add_le_add hGood₁_compl hE1_m) hE2a_m) hEr_m) hEsp_m
      _ = ENNReal.ofReal (4 * Real.exp (-s₁t) + 5 * Real.exp (-s₂t) + 4 * Real.exp (-sε)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hprob : (1 : ℝ≥0∞) ≤ μ Good + μ Goodᶜ :=
    (measure_univ (μ := μ)).symm.le.trans <|
      (Set.union_compl_self Good ▸ measure_union_le Good Goodᶜ)
  exact tsub_le_iff_right.mpr (hprob.trans (add_le_add le_rfl hbad))

/-! ### 3. Exact Expected Noise Risk & Matching Two-Sided BLT Variance Lower Bound -/

/-- Exact Gaussian quadratic-form expectation: `∫ ε, εᵀ B ε ∂stdGaussMeasure n = trace B`. -/
theorem integral_stdGauss_quadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ε : Fin n → ℝ, dotProduct ε (B.mulVec ε) ∂stdGaussMeasure n = Matrix.trace B := by
  have heq : (fun ε : Fin n → ℝ => dotProduct ε (B.mulVec ε)) =
      fun ε => ∑ i : Fin n, ∑ j : Fin n, B i j * (ε i * ε j) := by
    funext ε; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq, integral_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ =>
      (integrable_and_integral_stdGauss_coord_mul i j).1.const_mul (B i j)]
  change ∑ i : Fin n, ∫ ε, ∑ j : Fin n, B i j * (ε i * ε j) ∂stdGaussMeasure n = ∑ i : Fin n, B i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ =>
    (integrable_and_integral_stdGauss_coord_mul i j).1.const_mul (B i j)]
  have hinner : ∀ j : Fin n, ∫ ε, B i j * (ε i * ε j) ∂stdGaussMeasure n =
      if i = j then B i j else 0 := fun j => by
    rw [integral_const_mul, (integrable_and_integral_stdGauss_coord_mul i j).2]
    split_ifs <;> ring
  simp [hinner]

/-- **BLT Spike Variance Lower Bound (`FULL_TARGET` / `EXACT_INSTANCE`)**:
Under `Z₁ᵀ Z₁ ⪰ (n / 2) I_k` and `S_k / 2 ≤ X₂ X₂ᵀ ≤ 3 S_k / 2`, proves the exact
non-commuting Woodbury trace lower bound `tr(A⁻¹ X₁ Σ₁ X₁ᵀ A⁻¹) ≥ (2 / (9 n)) ∑ (s₁_j / (3 s₁_j + S_k / n))²`. -/
theorem blt_spike_trace_lower_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    (2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 ≤
      Matrix.trace (A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹) := by
  intro S_k D₁ D₂ X₁ X₂ A
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set A₂ := X₂ * X₂ᵀ
  have hA₂_symm : A₂.IsSymm := matrix_isSymm_mul_transpose X₂
  have hA_symm : A.IsSymm := by
    ext i j; simp [A, A₂, hA₂_symm.apply i j, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hA_pd : ∀ v : Fin n → ℝ, (S_k / 2) * euclNormSq v ≤ dotProduct v (A.mulVec v) := fun v => by
    have hnn : 0 ≤ dotProduct v ((X₁ * X₁ᵀ).mulVec v) := by
      rw [quad_mul_transpose_eq]; exact euclNormSq_nonneg _
    rw [Matrix.add_mulVec, dotProduct_add]; linarith [(hX₂_sw v).1]
  obtain ⟨_, hA₂inv_symm, hA₂_r, hA₂_l, hA₂inv_q, _⟩ :=
    pd_matrix_inv_exists hA₂_symm (by positivity : 0 < S_k / 2) (fun v => (hX₂_sw v).1)
  obtain ⟨_, hAinv_symm, hA_r, _, _, _⟩ :=
    pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
  obtain ⟨_, hA₂inv_sq_lo, _⟩ := pd_inv_lower_and_norm_bounds hA₂_symm (by positivity : 0 < S_k / 2)
    (by positivity : 0 < 3 * S_k / 2) (fun v => (hX₂_sw v).1) (fun v => (hX₂_sw v).2)
  have hD₁_sq : D₁ * D₁ = Matrix.diagonal s₁ := by
    ext i j; simp only [D₁, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs with h; exact Real.mul_self_sqrt (hs₁ i).le; rfl
  have hD₁_tr : D₁ᵀ = D₁ := by ext i j; by_cases h : i = j <;> simp [D₁, h, eq_comm]
  let G₁ : Matrix (Fin k) (Fin k) ℝ := Z₁ᵀ * A₂⁻¹ * Z₁
  let H : Matrix (Fin k) (Fin k) ℝ := G₁ + Matrix.diagonal (fun j => (s₁ j)⁻¹)
  have hG₁_symm : G₁.IsSymm := by
    dsimp only [G₁]; change (Z₁ᵀ * A₂⁻¹ * Z₁)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA₂inv_symm.eq,
      Matrix.mul_assoc]
  have hH_symm : H.IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply, H, Matrix.diagonal_apply]
    rw [hG₁_symm.apply j i]; by_cases h : i = j <;> simp [h, eq_comm]
  have hS_pos' : 0 < S_k := hS_pos
  have hG₁_hi : ∀ v : Fin k → ℝ, dotProduct v (G₁.mulVec v) ≤ (3 * (n : ℝ) / S_k) * euclNormSq v := fun v => by
    have hq : dotProduct v (G₁.mulVec v) = dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
      dsimp only [G₁]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    rw [hq]
    have h1 := hA₂inv_q (Z₁.mulVec v)
    rw [← quad_transpose_mul_eq Z₁ v] at h1
    have h3 := mul_le_mul_of_nonneg_left (hZ₁_hi v) (inv_nonneg.mpr (by positivity : 0 ≤ S_k / 2))
    have hc : (S_k / 2)⁻¹ * (3 * (n : ℝ) / 2) = 3 * (n : ℝ) / S_k := by field_simp [hS_pos'.ne']
    calc dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (Z₁.mulVec v))
        ≤ (S_k / 2)⁻¹ * dotProduct v ((Z₁ᵀ * Z₁).mulVec v) := h1
      _ ≤ (S_k / 2)⁻¹ * ((3 * (n : ℝ) / 2) * euclNormSq v) := h3
      _ = (3 * (n : ℝ) / S_k) * euclNormSq v := by rw [← mul_assoc, hc]
  -- `H ⪰ c_H I_k` for some `c_H > 0` (take minimum of `(s₁ j)⁻¹`)
  have hH_pd : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (H.mulVec v) := by
    by_cases hk0 : k = 0
    · refine ⟨1, one_pos, fun v => ?_⟩
      have : v = 0 := funext fun j => Fin.elim0 (hk0 ▸ j)
      simp [this, euclNormSq]
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => (s₁ j)⁻¹) hne
      refine ⟨(s₁ j₀)⁻¹, inv_pos.mpr (hs₁ j₀), fun v => ?_⟩
      have hG₁_nn : 0 ≤ dotProduct v (G₁.mulVec v) := by
        have hq : dotProduct v (G₁.mulVec v) = dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
          dsimp only [G₁]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            dotProduct_transpose_mulVec, Matrix.transpose_transpose]
        rw [hq]; set z := A₂⁻¹.mulVec (Z₁.mulVec v)
        have : dotProduct (Z₁.mulVec v) z = dotProduct z (A₂.mulVec z) := by
          rw [show Z₁.mulVec v = A₂.mulVec z by dsimp only [z]; rw [Matrix.mulVec_mulVec, hA₂_r, Matrix.one_mulVec],
            dotProduct_comm]
        rw [this]; exact le_trans (mul_nonneg (by positivity) (euclNormSq_nonneg z)) (hX₂_sw z).1
      rw [Matrix.add_mulVec, dotProduct_add]
      have hd : (s₁ j₀)⁻¹ * euclNormSq v ≤
          dotProduct v ((Matrix.diagonal (fun j => (s₁ j)⁻¹)).mulVec v) := by
        simp only [euclNormSq, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by
          have := hj₀ j (Finset.mem_univ j)
          nlinarith [mul_self_nonneg (v j)]
      linarith
  obtain ⟨cH, hcH, hH_c⟩ := hH_pd
  obtain ⟨_, hHinv_symm, _, hH_l, _, _⟩ := pd_matrix_inv_exists hH_symm hcH hH_c
  -- Exact identity `D₁ X₁ᵀ A⁻¹ = H⁻¹ Z₁ᵀ A₂⁻¹`
  have hS_id : D₁ * X₁ᵀ * A⁻¹ = H⁻¹ * Z₁ᵀ * A₂⁻¹ := by
    have hmul : H * (D₁ * X₁ᵀ * A⁻¹) = Z₁ᵀ * A₂⁻¹ := by
      have h1 : D₁ * X₁ᵀ = Matrix.diagonal s₁ * Z₁ᵀ := by
        dsimp only [X₁]; rw [Matrix.transpose_mul, hD₁_tr, ← Matrix.mul_assoc, hD₁_sq]
      have hinv_s : Matrix.diagonal (fun j => (s₁ j)⁻¹) * Matrix.diagonal s₁ = 1 := by
        ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h; exact inv_mul_cancel₀ (hs₁ i).ne'; rfl
      have hX1X1 : Z₁ * Matrix.diagonal s₁ * Z₁ᵀ = X₁ * X₁ᵀ := by
        dsimp only [X₁]; rw [Matrix.transpose_mul, hD₁_tr]
        calc Z₁ * Matrix.diagonal s₁ * Z₁ᵀ
            = Z₁ * (D₁ * D₁) * Z₁ᵀ := by rw [hD₁_sq]
          _ = Z₁ * D₁ * (D₁ * Z₁ᵀ) := by simp only [Matrix.mul_assoc]
      rw [h1]; dsimp only [H, G₁]
      rw [Matrix.add_mul]
      have ht1 : Z₁ᵀ * A₂⁻¹ * Z₁ * (Matrix.diagonal s₁ * Z₁ᵀ * A⁻¹) =
          Z₁ᵀ * A₂⁻¹ * (X₁ * X₁ᵀ) * A⁻¹ := by rw [← hX1X1]; simp only [Matrix.mul_assoc]
      have ht2 : Matrix.diagonal (fun j => (s₁ j)⁻¹) * (Matrix.diagonal s₁ * Z₁ᵀ * A⁻¹) =
          Z₁ᵀ * A₂⁻¹ * A₂ * A⁻¹ := by
        rw [← Matrix.mul_assoc (Matrix.diagonal _), ← Matrix.mul_assoc (Matrix.diagonal _), hinv_s,
          Matrix.one_mul, Matrix.mul_assoc Z₁ᵀ A₂⁻¹ A₂, hA₂_l, Matrix.mul_one]
      rw [ht1, ht2, ← Matrix.add_mul, ← Matrix.mul_add,
        show X₁ * X₁ᵀ + A₂ = A from add_comm _ _, Matrix.mul_assoc, hA_r, Matrix.mul_one]
    calc D₁ * X₁ᵀ * A⁻¹ = (H⁻¹ * H) * (D₁ * X₁ᵀ * A⁻¹) := by rw [hH_l, Matrix.one_mul]
      _ = H⁻¹ * (H * (D₁ * X₁ᵀ * A⁻¹)) := Matrix.mul_assoc _ _ _
      _ = H⁻¹ * Z₁ᵀ * A₂⁻¹ := by rw [hmul]; simp only [Matrix.mul_assoc]
  -- Rewrite trace as `tr(H⁻¹ G₂ H⁻¹)` with `G₂ = Z₁ᵀ A₂⁻² Z₁ ⪰ (2 n / (9 S_k²)) I_k`
  let G₂ : Matrix (Fin k) (Fin k) ℝ := Z₁ᵀ * (A₂⁻¹ * A₂⁻¹) * Z₁
  have htr_eq : Matrix.trace (A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹) =
      Matrix.trace (H⁻¹ * G₂ * H⁻¹) := by
    have hfac : (D₁ * X₁ᵀ * A⁻¹)ᵀ * (D₁ * X₁ᵀ * A⁻¹) = A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAinv_symm.eq,
        hD₁_tr, ← hD₁_sq]
      simp only [Matrix.mul_assoc]
    have hfac2 : (D₁ * X₁ᵀ * A⁻¹) * (D₁ * X₁ᵀ * A⁻¹)ᵀ = H⁻¹ * G₂ * H⁻¹ := by
      rw [hS_id, Matrix.transpose_mul, Matrix.transpose_mul, hA₂inv_symm.eq, Matrix.transpose_transpose,
        hHinv_symm.eq]
      dsimp only [G₂]; simp only [Matrix.mul_assoc]
    rw [← hfac, Matrix.trace_mul_comm, hfac2]
  have hG₂_lo : ∀ v : Fin k → ℝ,
      (2 * (n : ℝ) / (9 * S_k ^ 2)) * euclNormSq v ≤ dotProduct v (G₂.mulVec v) := fun v => by
    have hq : dotProduct v (G₂.mulVec v) = euclNormSq (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
      dsimp only [G₂]; rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec]
      change dotProduct (Z₁.mulVec v) (A₂⁻¹.mulVec (A₂⁻¹.mulVec (Z₁.mulVec v))) =
        dotProduct (A₂⁻¹.mulVec (Z₁.mulVec v)) (A₂⁻¹.mulVec (Z₁.mulVec v))
      rw [dotProduct_transpose_mulVec, hA₂inv_symm.eq]
    rw [hq]
    have h1 := hA₂inv_sq_lo (Z₁.mulVec v)
    rw [← quad_transpose_mul_eq Z₁ v] at h1
    have h3 := mul_le_mul_of_nonneg_left (hZ₁_lo v) (sq_nonneg (3 * S_k / 2)⁻¹)
    have hc : (3 * S_k / 2)⁻¹ ^ 2 * ((n : ℝ) / 2) = 2 * (n : ℝ) / (9 * S_k ^ 2) := by
      field_simp [hS_pos'.ne']; ring
    calc (2 * (n : ℝ) / (9 * S_k ^ 2)) * euclNormSq v
        = (3 * S_k / 2)⁻¹ ^ 2 * (((n : ℝ) / 2) * euclNormSq v) := by rw [← mul_assoc, hc]
      _ ≤ (3 * S_k / 2)⁻¹ ^ 2 * dotProduct v ((Z₁ᵀ * Z₁).mulVec v) := h3
      _ ≤ euclNormSq (A₂⁻¹.mulVec (Z₁.mulVec v)) := by
            have h2 := hA₂inv_sq_lo (Z₁.mulVec v); rwa [← quad_transpose_mul_eq Z₁ v] at h2
  rw [htr_eq]
  have htr_sum : Matrix.trace (H⁻¹ * G₂ * H⁻¹) =
      ∑ j : Fin k, dotProduct (H⁻¹.mulVec (Pi.single j 1)) (G₂.mulVec (H⁻¹.mulVec (Pi.single j 1))) := by
    change ∑ j : Fin k, (H⁻¹ * G₂ * H⁻¹) j j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : ∀ r, (H⁻¹.mulVec (Pi.single j 1)) r = H⁻¹ r j := fun r => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change ∑ b : Fin k, (∑ a : Fin k, H⁻¹ j a * G₂ a b) * H⁻¹ b j =
      ∑ a : Fin k, (H⁻¹.mulVec (Pi.single j 1)) a *
        ∑ b : Fin k, G₂ a b * (H⁻¹.mulVec (Pi.single j 1)) b
    simp_rw [hcol, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hHinv_symm.apply a j]; ring
  rw [htr_sum]
  calc (2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2
      = (2 * (n : ℝ) / (9 * S_k ^ 2)) * ∑ j : Fin k, (3 * (n : ℝ) / S_k + (s₁ j)⁻¹)⁻¹ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hd1 : 0 < 3 * s₁ j + S_k / (n : ℝ) := by have := hs₁ j; positivity
          have hd2 : 0 < 3 * (n : ℝ) / S_k + (s₁ j)⁻¹ := by have := hs₁ j; positivity
          field_simp [hn_pos.ne', hS_pos'.ne', (hs₁ j).ne', hd1.ne', hd2.ne']
    _ ≤ (2 * (n : ℝ) / (9 * S_k ^ 2)) * ∑ j : Fin k, euclNormSq (H⁻¹.mulVec (Pi.single j 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
          have hdiag_le : dotProduct (Pi.single j 1) (H.mulVec (Pi.single j 1)) ≤
              3 * (n : ℝ) / S_k + (s₁ j)⁻¹ := by
            dsimp only [H]; rw [Matrix.add_mulVec, dotProduct_add]
            have h1 := hG₁_hi (Pi.single j 1)
            have hnorm : euclNormSq (Pi.single j (1 : ℝ)) = 1 := by simp [euclNormSq, dotProduct, Pi.single_apply]
            have h2 : dotProduct (Pi.single j 1) ((Matrix.diagonal (fun i => (s₁ i)⁻¹)).mulVec (Pi.single j 1)) =
                (s₁ j)⁻¹ := by simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
            rw [hnorm, mul_one] at h1; linarith
          have hdiag_pos : 0 < dotProduct (Pi.single j 1) (H.mulVec (Pi.single j 1)) := by
            have h1 := hH_c (Pi.single j 1)
            have hnorm : euclNormSq (Pi.single j (1 : ℝ)) = 1 := by simp [euclNormSq, dotProduct, Pi.single_apply]
            rw [hnorm, mul_one] at h1; linarith
          have hinv_le := inv_anti₀ hdiag_pos hdiag_le
          have hlow := hinv_le.trans (pd_inv_diag_lower hH_symm hcH hH_c j)
          have hsq1 : (3 * (n : ℝ) / S_k + (s₁ j)⁻¹)⁻¹ ^ 2 ≤ (H⁻¹ j j) ^ 2 := by
            have heq_jj : dotProduct (Pi.single j 1) (H⁻¹.mulVec (Pi.single j 1)) = H⁻¹ j j := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            rw [heq_jj] at hlow
            exact pow_le_pow_left₀ (by have := hs₁ j; positivity) hlow 2
          have hsq2 : (H⁻¹ j j) ^ 2 ≤ euclNormSq (H⁻¹.mulVec (Pi.single j 1)) := by
            have hcol : H⁻¹.mulVec (Pi.single j 1) j = H⁻¹ j j := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            have hle : H⁻¹.mulVec (Pi.single j 1) j * H⁻¹.mulVec (Pi.single j 1) j ≤
                ∑ i : Fin k, H⁻¹.mulVec (Pi.single j 1) i * H⁻¹.mulVec (Pi.single j 1) i :=
              Finset.single_le_sum
                (f := fun i : Fin k => H⁻¹.mulVec (Pi.single j 1) i * H⁻¹.mulVec (Pi.single j 1) i)
                (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
            rw [hcol, ← sq] at hle; exact hle
          exact hsq1.trans hsq2
    _ = ∑ j : Fin k, (2 * (n : ℝ) / (9 * S_k ^ 2)) * euclNormSq (H⁻¹.mulVec (Pi.single j 1)) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin k, dotProduct (H⁻¹.mulVec (Pi.single j 1)) (G₂.mulVec (H⁻¹.mulVec (Pi.single j 1))) :=
          Finset.sum_le_sum fun j _ => hG₂_lo _

/-- **BLT Tail Variance Projection Lower Bound (`FULL_TARGET` / `EXACT_INSTANCE`)**:
With `P_W = I_n - Z₁ (Z₁ᵀ Z₁)⁻¹ Z₁ᵀ` (orthogonal projection onto `ker Z₁ᵀ`, trace `n - k`),
proves `tr(A⁻¹ X₂ Σ₂ X₂ᵀ A⁻¹) ≥ (4 / (9 S_k²)) tr(P_W X₂ Σ₂ X₂ᵀ P_W)`! -/
theorem blt_tail_trace_lower_bound {n k q : ℕ} (hn : 1 ≤ n)
    (s₁ : Fin k → ℝ) (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
    (4 / (9 * S_k ^ 2)) * Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) ≤
      Matrix.trace (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹) := by
  intro S_k D₁ D₂ X₁ X₂ A P_W
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set A₂ := X₂ * X₂ᵀ
  set M₂ := X₂ * Matrix.diagonal s₂ * X₂ᵀ
  set C := A⁻¹ * M₂ * A⁻¹
  have hA₂_symm : A₂.IsSymm := matrix_isSymm_mul_transpose X₂
  have hA_symm : A.IsSymm := by
    ext i j; simp [A, A₂, hA₂_symm.apply i j, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hA_pd : ∀ v : Fin n → ℝ, (S_k / 2) * euclNormSq v ≤ dotProduct v (A.mulVec v) := fun v => by
    have hnn : 0 ≤ dotProduct v ((X₁ * X₁ᵀ).mulVec v) := by
      rw [quad_mul_transpose_eq]; exact euclNormSq_nonneg _
    rw [Matrix.add_mulVec, dotProduct_add]; linarith [(hX₂_sw v).1]
  obtain ⟨_, hAinv_symm, hA_r, hA_l, _, _⟩ :=
    pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
  obtain ⟨_, _, hA₂_sq_hi⟩ := pd_inv_lower_and_norm_bounds hA₂_symm (by positivity : 0 < S_k / 2)
    (by positivity : 0 < 3 * S_k / 2) (fun v => (hX₂_sw v).1) (fun v => (hX₂_sw v).2)
  obtain ⟨_, hGinv_symm, _, hG_l, _, _⟩ :=
    pd_matrix_inv_exists (matrix_isSymm_transpose_mul Z₁) (by positivity : 0 < (n : ℝ) / 2) hZ₁_lo
  have hPW_symm : P_W.IsSymm := by
    dsimp only [P_W]; change (1 - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)ᵀ = _
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hGinv_symm.eq, Matrix.mul_assoc]
  have hPW_Z₁ : P_W * Z₁ = 0 := by
    dsimp only [P_W]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hG_l,
      Matrix.mul_one, sub_self]
  have hPW_idem : P_W * P_W = P_W := by
    dsimp only [P_W]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show P_W * Z₁ = 0 from hPW_Z₁]
    simp [P_W]
  have hPW_X₁ : P_W * X₁ = 0 := by dsimp only [X₁]; rw [← Matrix.mul_assoc, hPW_Z₁, Matrix.zero_mul]
  have hPW_A : P_W * A = P_W * A₂ := by
    dsimp only [A]; rw [Matrix.mul_add, ← Matrix.mul_assoc P_W X₁, hPW_X₁, Matrix.zero_mul, add_zero]
  have hA_PW : A * P_W = A₂ * P_W := by
    have := congrArg Matrix.transpose hPW_A
    simpa [Matrix.transpose_mul, hA_symm.eq, hA₂_symm.eq, hPW_symm.eq] using this
  have hPW_contr : ∀ u : Fin n → ℝ, euclNormSq (P_W.mulVec u) ≤ euclNormSq u := fun u => by
    have h1 : dotProduct (P_W.mulVec u) (P_W.mulVec u) = dotProduct u (P_W.mulVec u) := by
      rw [dotProduct_mulVec_transpose, hPW_symm.eq, Matrix.mulVec_mulVec, hPW_idem]
    have h2 : 0 ≤ dotProduct (u - P_W.mulVec u) (u - P_W.mulVec u) := euclNormSq_nonneg _
    have h3 : dotProduct (u - P_W.mulVec u) (u - P_W.mulVec u) =
        euclNormSq u - euclNormSq (P_W.mulVec u) := by
      simp only [euclNormSq, dotProduct_sub, sub_dotProduct]; linarith [h1, dotProduct_comm u (P_W.mulVec u)]
    linarith
  have hC_symm : C.IsSymm := by
    have hM2_symm : M₂.IsSymm := by
      have hDs : (Matrix.diagonal s₂)ᵀ = Matrix.diagonal s₂ := by
        ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      calc (X₂ * Matrix.diagonal s₂ * X₂ᵀ)ᵀ
          = (X₂ᵀ)ᵀ * (X₂ * Matrix.diagonal s₂)ᵀ := Matrix.transpose_mul _ _
        _ = X₂ * ((Matrix.diagonal s₂)ᵀ * X₂ᵀ) := by rw [Matrix.transpose_transpose, Matrix.transpose_mul]
        _ = X₂ * Matrix.diagonal s₂ * X₂ᵀ := by rw [hDs, ← Matrix.mul_assoc]
    dsimp only [C]; change (A⁻¹ * M₂ * A⁻¹)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hAinv_symm.eq, hM2_symm.eq]
    dsimp only [M₂]; simp only [Matrix.mul_assoc]
  have hC_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (C.mulVec v) := fun v => by
    have heq : dotProduct v (C.mulVec v) =
        dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec v)) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec v))) := by
      calc dotProduct v ((A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹).mulVec v)
          = dotProduct v (A⁻¹.mulVec (X₂.mulVec ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec v))))) := by
              simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = dotProduct (A⁻¹.mulVec v) (X₂.mulVec ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec v)))) := by
              rw [dotProduct_transpose_mulVec, hAinv_symm.eq]
        _ = dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec v)) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec v))) :=
              dotProduct_transpose_mulVec _ _ _
    rw [heq]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun j _ => by nlinarith [hs₂ j, mul_self_nonneg (X₂ᵀ.mulVec (A⁻¹.mulVec v) j)]
  have htr_id : Matrix.trace (P_W * M₂ * P_W) = Matrix.trace (C * (A₂ * P_W * A₂)) := by
    have hM₂_eq : M₂ = A * C * A := by
      dsimp only [C]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A A⁻¹, hA_r, Matrix.one_mul, hA_l, Matrix.mul_one]
    rw [hM₂_eq]
    calc Matrix.trace (P_W * (A * C * A) * P_W)
        = Matrix.trace ((P_W * A) * C * (A * P_W)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((P_W * A₂) * C * (A₂ * P_W)) := by rw [hPW_A, hA_PW]
      _ = Matrix.trace ((C * (A₂ * P_W)) * (P_W * A₂)) := by
            rw [Matrix.mul_assoc (P_W * A₂), Matrix.trace_mul_comm]
      _ = Matrix.trace (C * (A₂ * (P_W * P_W) * A₂)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (C * (A₂ * P_W * A₂)) := by rw [hPW_idem]
  rw [htr_id]
  obtain ⟨Q, μ, hQ1, hQ2, hspec⟩ := symm_spectral_decomp hC_symm
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i => by
    let v : Fin n → ℝ := Q.mulVec (Pi.single i 1)
    have hvv : dotProduct v v = 1 := by
      dsimp only [v]; rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hCv : C.mulVec v = μ i • v := symm_eigvec hQ2 hspec i
    have h := hC_psd v; rwa [hCv, dotProduct_smul, smul_eq_mul, hvv, mul_one] at h
  have htr_le : Matrix.trace (C * (A₂ * P_W * A₂)) ≤ (3 * S_k / 2) ^ 2 * Matrix.trace C := by
    have htrC : Matrix.trace C = ∑ i : Fin n, μ i := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.trace_diagonal]
    have htrProd : Matrix.trace (C * (A₂ * P_W * A₂)) =
        ∑ i : Fin n, μ i * dotProduct (Q.mulVec (Pi.single i 1)) ((A₂ * P_W * A₂).mulVec (Q.mulVec (Pi.single i 1))) := by
      rw [hspec]
      calc Matrix.trace (Q * Matrix.diagonal μ * Qᵀ * (A₂ * P_W * A₂))
          = Matrix.trace (Matrix.diagonal μ * (Qᵀ * (A₂ * P_W * A₂) * Q)) := by
              rw [Matrix.mul_assoc Q, Matrix.mul_assoc Q, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin n, μ i * (Qᵀ * (A₂ * P_W * A₂) * Q) i i := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
        _ = _ := Finset.sum_congr rfl fun i _ => by
              congr 1
              have hcol : ∀ r, Q.mulVec (Pi.single i 1) r = Q r i := fun r => by
                simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              have hcol_q : ∀ r, (Q.mulVec (Pi.single i 1)) r = Q r i := hcol
              change ∑ b : Fin n, (∑ a : Fin n, Qᵀ i a * (A₂ * P_W * A₂) a b) * Q b i =
                ∑ a : Fin n, (Q.mulVec (Pi.single i 1)) a *
                  ∑ b : Fin n, (A₂ * P_W * A₂) a b * (Q.mulVec (Pi.single i 1)) b
              simp_rw [hcol_q, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [htrProd, htrC, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set q_i := Q.mulVec (Pi.single i 1)
    have hqq : euclNormSq q_i = 1 := by
      change dotProduct q_i q_i = 1
      dsimp only [q_i]; rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hq_eq : dotProduct q_i ((A₂ * P_W * A₂).mulVec q_i) = euclNormSq (P_W.mulVec (A₂.mulVec q_i)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, hA₂_symm.eq]
      have h1 : dotProduct (A₂.mulVec q_i) (P_W.mulVec (A₂.mulVec q_i)) =
          dotProduct (A₂.mulVec q_i) ((P_W * P_Wᵀ).mulVec (A₂.mulVec q_i)) := by
        rw [hPW_symm.eq, hPW_idem]
      rw [h1, quad_mul_transpose_eq, hPW_symm.eq]
    have hbd : euclNormSq (P_W.mulVec (A₂.mulVec q_i)) ≤ (3 * S_k / 2) ^ 2 := by
      have h1 := (hPW_contr (A₂.mulVec q_i)).trans (hA₂_sq_hi q_i)
      rwa [hqq, mul_one] at h1
    rw [hq_eq, mul_comm ((3 * S_k / 2) ^ 2)]
    exact mul_le_mul_of_nonneg_left hbd (hμ_nn i)
  have hS_pos' : 0 < S_k := hS_pos
  have hcoef : (4 / (9 * S_k ^ 2)) * (3 * S_k / 2) ^ 2 = 1 := by field_simp [hS_pos'.ne']; ring
  calc (4 / (9 * S_k ^ 2)) * Matrix.trace (C * (A₂ * P_W * A₂))
      ≤ (4 / (9 * S_k ^ 2)) * ((3 * S_k / 2) ^ 2 * Matrix.trace C) :=
          mul_le_mul_of_nonneg_left htr_le (by positivity)
    _ = ((4 / (9 * S_k ^ 2)) * (3 * S_k / 2) ^ 2) * Matrix.trace C := by ring
    _ = Matrix.trace C := by rw [hcoef, one_mul]

/-- Lower tail of `tr(P_W X₂ Σ₂ X₂ᵀ P_W)` for any fixed rank-`d` orthogonal projection `P_W`. -/
private lemma proj_tail_trace_lower_tail {n q : ℕ} {P_W : Matrix (Fin n) (Fin n) ℝ}
    (hPW_symm : P_W.IsSymm) (hPW_idem : P_W * P_W = P_W)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ s_L : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (hsL : 0 ≤ s_L) {d : ℕ} (hd_tr : Matrix.trace P_W = (d : ℝ))
    (hQ_lb : 16 * L₂ ^ 2 * s_L ≤ (d : ℝ) * ∑ j : Fin q, s₂ j ^ 2) :
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    stdGaussMeasure (n * q) {z₂ : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z₂ * D₂
      Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) <
        ((d : ℝ) * ∑ j : Fin q, s₂ j ^ 2) / 2} ≤ ENNReal.ofReal (Real.exp (-s_L)) := by
  intro D₂
  obtain ⟨U, lam, hU1, hU2, hspec⟩ := symm_spectral_decomp hPW_symm
  have hlam_idem : ∀ i : Fin n, lam i * lam i = lam i := fun i => by
    have hdiag : Matrix.diagonal lam * Matrix.diagonal lam = Matrix.diagonal lam := by
      have h := congrArg (fun M => Uᵀ * M * U) hPW_idem
      rw [hspec] at h
      have hsimp : Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U = Matrix.diagonal lam := by
        calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
            = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      have hsimp2 : Uᵀ * (U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)) * U =
          Matrix.diagonal lam * Matrix.diagonal lam := by
        calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)) * U
            = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam * Matrix.diagonal lam := by
                rw [hU2, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      dsimp only at h; rw [hsimp, hsimp2] at h; exact h
    have hi := congrArg (fun M => M i i) hdiag
    simpa [Matrix.diagonal_mul_diagonal] using hi
  have hlam_nn : ∀ i : Fin n, 0 ≤ lam i := fun i => by nlinarith [hlam_idem i]
  have hlam_sum : ∑ i : Fin n, lam i = (d : ℝ) := by
    rw [← hd_tr, hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hlam_sq_sum : ∑ i : Fin n, lam i ^ 2 = (d : ℝ) := by
    rw [← hlam_sum]; exact Finset.sum_congr rfl fun i _ => by rw [sq, hlam_idem i]
  let T : (Fin (n * q) → ℝ) ≃ₗ[ℝ] (Fin (n * q) → ℝ) :=
    { toFun := fun z r => ∑ l : Fin n, U l (finProdFinEquiv.symm r).1 * z (finProdFinEquiv (l, (finProdFinEquiv.symm r).2))
      invFun := fun g r => ∑ l : Fin n, U (finProdFinEquiv.symm r).1 l * g (finProdFinEquiv (l, (finProdFinEquiv.symm r).2))
      map_add' := fun a b => funext fun r => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun r => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      left_inv := fun z => funext fun r => by
        dsimp only; simp only [Equiv.symm_apply_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have heq : ∀ l' : Fin n,
            ∑ l : Fin n, U (finProdFinEquiv.symm r).1 l * (U l' l * z (finProdFinEquiv (l', (finProdFinEquiv.symm r).2))) =
            (U * Uᵀ) (finProdFinEquiv.symm r).1 l' * z (finProdFinEquiv (l', (finProdFinEquiv.symm r).2)) := fun l' => by
          rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by
            simp only [Matrix.transpose_apply]; ring
        simp only [heq, hU1, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun g => funext fun r => by
        dsimp only; simp only [Equiv.symm_apply_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have heq : ∀ l' : Fin n,
            ∑ l : Fin n, U l (finProdFinEquiv.symm r).1 * (U l l' * g (finProdFinEquiv (l', (finProdFinEquiv.symm r).2))) =
            (Uᵀ * U) (finProdFinEquiv.symm r).1 l' * g (finProdFinEquiv (l', (finProdFinEquiv.symm r).2)) := fun l' => by
          rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by
            simp only [Matrix.transpose_apply]; ring
        simp only [heq, hU2, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Prod.mk.eta, Equiv.apply_symm_apply] }
  have hT_norm : ∀ z : Fin (n * q) → ℝ, sqNormVec (T z) = sqNormVec z := fun z => by
    change ∑ r : Fin (n * q), (T z r) ^ 2 = ∑ r : Fin (n * q), (z r) ^ 2
    rw [show (∑ r : Fin (n * q), (T z r) ^ 2) = ∑ p : Fin n × Fin q, (T z (finProdFinEquiv p)) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm,
      show (∑ r : Fin (n * q), (z r) ^ 2) = ∑ p : Fin n × Fin q, (z (finProdFinEquiv p)) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    let col : Fin n → ℝ := fun l => z (finProdFinEquiv (l, j))
    have h1 : ∀ i, T z (finProdFinEquiv (i, j)) = Uᵀ.mulVec col i := fun i => by
      change ∑ l : Fin n, U l (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
        z (finProdFinEquiv (l, (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)) = Uᵀ.mulVec col i
      rw [Equiv.symm_apply_apply]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, col]
    simp only [h1]
    change ∑ i : Fin n, (Uᵀ.mulVec col i) ^ 2 = ∑ i : Fin n, col i ^ 2
    have hdot : dotProduct (Uᵀ.mulVec col) (Uᵀ.mulVec col) = dotProduct col col := by
      change euclNormSq (Uᵀ.mulVec col) = dotProduct col col
      rw [← quad_mul_transpose_eq U col, hU1, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
  let w : Fin (n * q) → ℝ := fun r => lam (finProdFinEquiv.symm r).1 * s₂ (finProdFinEquiv.symm r).2 ^ 2
  have hw0 : ∀ r, 0 ≤ w r := fun r => mul_nonneg (hlam_nn _) (sq_nonneg _)
  have htr_rew : ∀ z₂ : Fin (n * q) → ℝ,
      let X₂ := matOfVec n q z₂ * D₂
      Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) =
        ∑ r : Fin (n * q), w r * (T z₂ r) ^ 2 := fun z₂ => by
    intro X₂
    have hmid : X₂ * Matrix.diagonal s₂ * X₂ᵀ = matOfVec n q z₂ * Matrix.diagonal (fun j => s₂ j ^ 2) * (matOfVec n q z₂)ᵀ := by
      dsimp only [X₂, D₂]
      have hDtr : (Matrix.diagonal (fun j => Real.sqrt (s₂ j)))ᵀ =
          Matrix.diagonal (fun j => Real.sqrt (s₂ j)) := by
        ext i j; by_cases h : i = j <;> simp [h, eq_comm]
      rw [Matrix.transpose_mul, hDtr]
      have hD3 : Matrix.diagonal (fun j => Real.sqrt (s₂ j)) * Matrix.diagonal s₂ *
          Matrix.diagonal (fun j => Real.sqrt (s₂ j)) = Matrix.diagonal (fun j => s₂ j ^ 2) := by
        ext i j; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
        split_ifs with h
        · calc Real.sqrt (s₂ i) * s₂ i * Real.sqrt (s₂ i)
              = (Real.sqrt (s₂ i) * Real.sqrt (s₂ i)) * s₂ i := by ring
            _ = s₂ i ^ 2 := by rw [Real.mul_self_sqrt (hs₂ i), sq]
        · rfl
      calc matOfVec n q z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j)) * Matrix.diagonal s₂ *
            (Matrix.diagonal (fun j => Real.sqrt (s₂ j)) * (matOfVec n q z₂)ᵀ)
          = matOfVec n q z₂ * (Matrix.diagonal (fun j => Real.sqrt (s₂ j)) * Matrix.diagonal s₂ *
            Matrix.diagonal (fun j => Real.sqrt (s₂ j))) * (matOfVec n q z₂)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hD3]
    rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc P_W P_W, hPW_idem]
    have hcyc : Matrix.trace (P_W * (matOfVec n q z₂ * Matrix.diagonal (fun j => s₂ j ^ 2) * (matOfVec n q z₂)ᵀ)) =
        Matrix.trace (Matrix.diagonal (fun j => s₂ j ^ 2) * ((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂)) := by
      calc Matrix.trace (P_W * (matOfVec n q z₂ * Matrix.diagonal (fun j => s₂ j ^ 2) * (matOfVec n q z₂)ᵀ))
          = Matrix.trace ((P_W * (matOfVec n q z₂ * Matrix.diagonal (fun j => s₂ j ^ 2))) * (matOfVec n q z₂)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((matOfVec n q z₂)ᵀ * (P_W * (matOfVec n q z₂ * Matrix.diagonal (fun j => s₂ j ^ 2)))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂) * Matrix.diagonal (fun j => s₂ j ^ 2)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal (fun j => s₂ j ^ 2) * ((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂)) :=
              Matrix.trace_mul_comm _ _
    rw [hcyc]
    have hlhs : Matrix.trace (Matrix.diagonal (fun j => s₂ j ^ 2) *
        ((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂)) =
        ∑ j : Fin q, s₂ j ^ 2 * ((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂) j j := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    have hrhs : ∑ r : Fin (n * q), w r * (T z₂ r) ^ 2 =
        ∑ j : Fin q, s₂ j ^ 2 * ∑ i : Fin n, lam i * (T z₂ (finProdFinEquiv (i, j))) ^ 2 := by
      rw [show (∑ r : Fin (n * q), w r * (T z₂ r) ^ 2) =
          ∑ p : Fin n × Fin q, w (finProdFinEquiv p) * (T z₂ (finProdFinEquiv p)) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Equiv.symm_apply_apply]; ring
    rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun j _ => ?_; congr 1
    let col : Fin n → ℝ := fun l => z₂ (finProdFinEquiv (l, j))
    have hjj : ((matOfVec n q z₂)ᵀ * P_W * matOfVec n q z₂) j j = dotProduct col (P_W.mulVec col) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, matOfVec, dotProduct, Matrix.mulVec, col,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hjj, hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTi : T z₂ (finProdFinEquiv (i, j)) = Uᵀ.mulVec col i := by
      change ∑ l : Fin n, U l (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
        z₂ (finProdFinEquiv (l, (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)) = Uᵀ.mulVec col i
      rw [Equiv.symm_apply_apply]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, col]
    rw [hTi]; ring
  have hSw : ∑ r : Fin (n * q), w r = (d : ℝ) * ∑ j : Fin q, s₂ j ^ 2 := by
    rw [show (∑ r : Fin (n * q), w r) = ∑ p : Fin n × Fin q, w (finProdFinEquiv p) from
      (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
    simp only [w, Equiv.symm_apply_apply, ← Finset.mul_sum, ← Finset.sum_mul, hlam_sum]
  have hQw : ∑ r : Fin (n * q), w r ^ 2 ≤ L₂ ^ 2 * ((d : ℝ) * ∑ j : Fin q, s₂ j ^ 2) := by
    rw [show (∑ r : Fin (n * q), w r ^ 2) = ∑ p : Fin n × Fin q, w (finProdFinEquiv p) ^ 2 from
      (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
    simp only [w, Equiv.symm_apply_apply, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hlam_sq_sum]
    have h4 : ∑ j : Fin q, (s₂ j ^ 2) ^ 2 ≤ L₂ ^ 2 * ∑ j : Fin q, s₂ j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hsq : s₂ j ^ 2 ≤ L₂ ^ 2 := pow_le_pow_left₀ (hs₂ j) (hs₂L j) 2
      nlinarith [sq_nonneg (s₂ j)]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hthr : ((d : ℝ) * ∑ j : Fin q, s₂ j ^ 2) / 2 ≤
      (∑ r : Fin (n * q), w r) - 2 * Real.sqrt ((∑ r : Fin (n * q), w r ^ 2) * s_L) := by
    rw [hSw]; set S := (d : ℝ) * ∑ j : Fin q, s₂ j ^ 2
    have hS_nn : 0 ≤ S := mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (∑ r : Fin (n * q), w r ^ 2) * s_L ≤ (S / 4) ^ 2 := by
      have : L₂ ^ 2 * s_L ≤ S / 16 := by linarith
      have : (∑ r : Fin (n * q), w r ^ 2) * s_L ≤ S * (L₂ ^ 2 * s_L) := by nlinarith [hQw]
      nlinarith
    have h2 : Real.sqrt ((∑ r : Fin (n * q), w r ^ 2) * s_L) ≤ S / 4 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ S / 4)]; exact Real.sqrt_le_sqrt h1
    linarith
  let E : Set (Fin (n * q) → ℝ) := {g |
    (∑ r : Fin (n * q), w r * g r ^ 2) - ∑ r : Fin (n * q), w r <
      -2 * Real.sqrt ((∑ r : Fin (n * q), w r ^ 2) * s_L)}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt
      ((Finset.measurable_sum _ fun r _ => measurable_const.mul ((measurable_pi_apply r).pow_const 2)).sub
        measurable_const) measurable_const
  have htail := stdGaussMeasure_weighted_chiSq_lower_tail w hw0 hsL
  calc stdGaussMeasure (n * q) {z₂ |
        Matrix.trace (P_W * ((matOfVec n q z₂ * D₂) * Matrix.diagonal s₂ * (matOfVec n q z₂ * D₂)ᵀ) * P_W) <
          ((d : ℝ) * ∑ j : Fin q, s₂ j ^ 2) / 2}
      ≤ stdGaussMeasure (n * q) (T ⁻¹' E) := measure_mono fun z₂ hz₂ => by
          simp only [Set.mem_setOf_eq, Set.mem_preimage, E] at hz₂ ⊢
          rw [htr_rew z₂] at hz₂; linarith
    _ = stdGaussMeasure (n * q) E := hmp.measure_preimage hE_meas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (Real.exp (-s_L)) := htail

set_option maxHeartbeats 800000 in
/-- **D54 Matching Two-Sided BLT Variance Lower Bound (`FULL_TARGET` / `EXACT_INSTANCE`)**:
On `(stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))`, proves that the **genuine
Lebesgue-integral conditional expected noise risk** `∫ ε, R(b^{(ε)}) ∂stdGaussMeasure n`
is lower-bounded by `Ω(σ² [k/n + (n - k)/R_k(Σ)])` with probability `≥ 1 - 2 e^{-s₁t} - 2 e^{-s₂t} - e^{-s_L}`! -/
theorem blt_finite_sample_variance_lower_bound {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    {σ s₁t s₂t s_L : ℝ} (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsL : 0 ≤ s_L)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hQ_lb : 16 * L₂ ^ 2 * s_L ≤ ((n - k : ℕ) : ℝ) * ∑ j : Fin q, s₂ j ^ 2) :
    let μ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) |
      let Z₁ := matOfVec n k p.1
      let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      σ ^ 2 * ((2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 +
        2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2)) ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L)) := by
  intro μ S_k Q_k D₁ D₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let G1 : Set (Fin (n * k) → ℝ) := {z₁ | ∀ v : Fin k → ℝ,
    ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ∧
    dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v}
  let G2a : Set (Fin (n * q) → ℝ) := {z₂ |
    let X₂ := matOfVec n q z₂ * D₂
    ∀ v : Fin n → ℝ,
      (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
      dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v}
  have hG1_bd : stdGaussMeasure (n * k) G1ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hw := D48WishartRidge.wishart_isotropic_opNorm_concentration hn hk hs₁t
    refine (measure_mono ?_).trans hw
    intro z₁ hz₁ hOp; apply hz₁; intro v
    set x₁ := (k : ℝ) * Real.log 9 + s₁t
    set ε₁ := 2 * (2 * Real.sqrt (x₁ / (n : ℝ)) + 2 * x₁ / (n : ℝ))
    have hε₁ : ε₁ ≤ 1 / 2 := by
      have hdiv : x₁ / (n : ℝ) ≤ 1 / 256 := by rw [div_le_iff₀ hn_pos]; dsimp only [x₁]; linarith
      have hsq : Real.sqrt (x₁ / (n : ℝ)) ≤ 1 / 16 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [ε₁]; rw [mul_div_assoc]; linarith
    have hcs : |dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v)| ≤
        ε₁ * euclNormSq v :=
      (abs_dotProduct_le_euclNorm_mul _ _).trans <|
        (mul_le_mul_of_nonneg_left (hOp v) (euclNorm_nonneg v)).trans_eq
          (by rw [← mul_left_comm, ← sq, euclNorm_sq])
    have hdiff : dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v) =
        (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) - euclNormSq v := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, D48WishartRidge.sampleCov,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
    rw [hdiff, abs_le] at hcs
    have hlo := mul_le_mul_of_nonneg_left (show (1 - ε₁) * euclNormSq v ≤
      (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) by linarith) hn_pos.le
    have hhi := mul_le_mul_of_nonneg_left (show
      (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤
      (1 + ε₁) * euclNormSq v by linarith) hn_pos.le
    rw [← mul_assoc (n : ℝ) (n : ℝ)⁻¹, mul_inv_cancel₀ hn_pos.ne', one_mul] at hlo hhi
    refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
    · rw [show (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((1 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (euclNormSq_nonneg v)) hn_pos.le
    · rw [show 3 * (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((3 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (euclNormSq_nonneg v)) hn_pos.le
  have hG2a_bd : stdGaussMeasure (n * q) G2aᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) :=
    weighted_wishart_row_gram_sandwich hn s₂ hL₂ hs₂ hs₂L hs₂t hrk
  have hM_Z₁ : ∀ i j, Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) => matOfVec n k p.1 i j :=
    fun _ _ => (measurable_pi_apply _).comp measurable_fst
  have hM_X₂ : ∀ i j, Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) => (matOfVec n q p.2 * D₂) i j :=
    fun i j => by
      simp only [Matrix.mul_apply, D₂, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact ((measurable_pi_apply _).comp measurable_snd).mul_const _
  have hM_Ginv := measurable_mat_inv
    (fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) => (matOfVec n k p.1)ᵀ * matOfVec n k p.1)
    (fun i j => by
      change Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) =>
        ∑ r : Fin n, matOfVec n k p.1 r i * matOfVec n k p.1 r j
      exact Finset.measurable_sum _ fun r _ => (hM_Z₁ r i).mul (hM_Z₁ r j))
  have hM_PW : ∀ i j, Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) =>
      ((1 : Matrix (Fin n) (Fin n) ℝ) - matOfVec n k p.1 * ((matOfVec n k p.1)ᵀ * matOfVec n k p.1)⁻¹ *
        (matOfVec n k p.1)ᵀ) i j := fun i j => by
    change Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) =>
      (1 : Matrix (Fin n) (Fin n) ℝ) i j -
        ∑ b : Fin k, (∑ a : Fin k, matOfVec n k p.1 i a * ((matOfVec n k p.1)ᵀ * matOfVec n k p.1)⁻¹ a b) *
          matOfVec n k p.1 j b
    exact measurable_const.sub (Finset.measurable_sum _ fun b _ =>
      (Finset.measurable_sum _ fun a _ => (hM_Z₁ i a).mul (hM_Ginv a b)).mul (hM_Z₁ j b))
  have hM_M₂ : ∀ i j, Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) =>
      ((matOfVec n q p.2 * D₂) * Matrix.diagonal s₂ * (matOfVec n q p.2 * D₂)ᵀ) i j := fun i j => by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.measurable_sum _ fun r _ => ((hM_X₂ i r).mul_const _).mul (hM_X₂ j r)
  have hG1_meas : MeasurableSet G1 := measurableSet_quad_sandwich
    (fun z₁ => (matOfVec n k z₁)ᵀ * matOfVec n k z₁)
    (fun i j => by
      change Measurable fun z₁ => ∑ r : Fin n, matOfVec n k z₁ r i * matOfVec n k z₁ r j
      exact Finset.measurable_sum _ fun r _ => (measurable_pi_apply _).mul (measurable_pi_apply _)) _ _
  let E_tail : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ)) := {p |
    p.1 ∈ G1 ∧
    let Z₁ := matOfVec n k p.1; let X₂ := matOfVec n q p.2 * D₂
    let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
    Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) < (((n - k : ℕ) : ℝ) * Q_k) / 2}
  have hEt_meas : MeasurableSet E_tail := by
    have hm_tr : Measurable fun p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) =>
        let Z₁ := matOfVec n k p.1; let X₂ := matOfVec n q p.2 * D₂
        let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
        Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun b _ =>
          (Finset.measurable_sum _ fun a _ => (hM_PW i a).mul (hM_M₂ a b)).mul (hM_PW b i)
    exact (hG1_meas.preimage measurable_fst).inter (measurableSet_lt hm_tr measurable_const)
  have hEt_bd : μ E_tail ≤ ENNReal.ofReal (Real.exp (-s_L)) := by
    rw [Measure.prod_apply hEt_meas]
    calc ∫⁻ z₁, stdGaussMeasure (n * q) {z₂ | (z₁, z₂) ∈ E_tail} ∂stdGaussMeasure (n * k)
        ≤ ∫⁻ _z₁, ENNReal.ofReal (Real.exp (-s_L)) ∂stdGaussMeasure (n * k) := by
            refine lintegral_mono fun z₁ => ?_
            by_cases h1 : z₁ ∈ G1
            · let Z₁ := matOfVec n k z₁
              let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
              obtain ⟨_, hGinv_symm, hG_r, hG_l, _, _⟩ :=
                pd_matrix_inv_exists (matrix_isSymm_transpose_mul Z₁) (by positivity : 0 < (n : ℝ) / 2)
                  (fun v => (h1 v).1)
              have hPW_symm : P_W.IsSymm := by
                dsimp only [P_W]; change (1 - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ)ᵀ = _
                rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
                  Matrix.transpose_mul, Matrix.transpose_transpose, hGinv_symm.eq, Matrix.mul_assoc]
              have hPW_Z₁ : P_W * Z₁ = 0 := by
                dsimp only [P_W]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
                  Matrix.mul_assoc, hG_l, Matrix.mul_one, sub_self]
              have hPW_idem : P_W * P_W = P_W := by
                dsimp only [P_W]
                rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                  show P_W * Z₁ = 0 from hPW_Z₁]; simp [P_W]
              have hPW_tr : Matrix.trace P_W = ((n - k : ℕ) : ℝ) := by
                dsimp only [P_W]
                rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
                  Matrix.trace_mul_comm, ← Matrix.mul_assoc, hG_r, Matrix.trace_one,
                  Fintype.card_fin, Nat.cast_sub hkn]
              have ht := proj_tail_trace_lower_tail hPW_symm hPW_idem s₂ hs₂ hL₂ hs₂L hsL hPW_tr hQ_lb
              refine (measure_mono fun z₂ hz₂ => hz₂.2).trans ht
            · simp [E_tail, h1]
      _ = ENNReal.ofReal (Real.exp (-s_L)) := by simp [lintegral_const, measure_univ]
  let E1 : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ)) := Prod.fst ⁻¹' G1ᶜ
  let E2a : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ)) := Prod.snd ⁻¹' G2aᶜ
  let Good := {p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) |
    let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
    let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    IsUnit A ∧
    σ ^ 2 * ((2 / (9 * (n : ℝ))) * ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 +
      2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2)) ≤
      ∫ ε : Fin n → ℝ,
        (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
         let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
         ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n}
  have hsub : Goodᶜ ⊆ E1 ∪ E2a ∪ E_tail := by
    intro p hp; by_contra hnone
    simp only [Set.mem_union, not_or, E1, E2a, Set.mem_preimage, Set.mem_compl_iff, not_not] at hnone
    obtain ⟨⟨h1, h2a⟩, het⟩ := hnone
    let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
    let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let P_W := (1 : Matrix (Fin n) (Fin n) ℝ) - Z₁ * (Z₁ᵀ * Z₁)⁻¹ * Z₁ᵀ
    have hA_symm : A.IsSymm := by
      ext i j; simp [A, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
    have hA_pd : ∀ v : Fin n → ℝ, (S_k / 2) * euclNormSq v ≤ dotProduct v (A.mulVec v) := fun v => by
      have hnn : 0 ≤ dotProduct v ((X₁ * X₁ᵀ).mulVec v) := by
        rw [quad_mul_transpose_eq]; exact euclNormSq_nonneg _
      rw [Matrix.add_mulVec, dotProduct_add]; linarith [(h2a v).1]
    obtain ⟨hunit, hAinv_symm, _, _, _, _⟩ := pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
    let B₁ := A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹
    let B₂ := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
    have hquad_id : ∀ ε : Fin n → ℝ,
        ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2 +
        ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2 =
        σ ^ 2 * dotProduct ε ((B₁ + B₂).mulVec ε) := fun ε => by
      have hq1 : ∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2 =
          σ ^ 2 * dotProduct ε (B₁.mulVec ε) := by
        have hstep : dotProduct ε (B₁.mulVec ε) =
            dotProduct (X₁ᵀ.mulVec (A⁻¹.mulVec ε)) ((Matrix.diagonal s₁).mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec ε))) := by
          calc dotProduct ε ((A⁻¹ * (X₁ * Matrix.diagonal s₁ * X₁ᵀ) * A⁻¹).mulVec ε)
              = dotProduct ε (A⁻¹.mulVec (X₁.mulVec ((Matrix.diagonal s₁).mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec ε))))) := by
                  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = dotProduct (A⁻¹.mulVec ε) (X₁.mulVec ((Matrix.diagonal s₁).mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec ε)))) := by
                  rw [dotProduct_transpose_mulVec, hAinv_symm.eq]
            _ = dotProduct (X₁ᵀ.mulVec (A⁻¹.mulVec ε)) ((Matrix.diagonal s₁).mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec ε))) :=
                  dotProduct_transpose_mulVec _ _ _
        rw [hstep]
        simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hq2 : ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2 =
          σ ^ 2 * dotProduct ε (B₂.mulVec ε) := by
        have hstep : dotProduct ε (B₂.mulVec ε) =
            dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec ε)) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec ε))) := by
          calc dotProduct ε ((A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹).mulVec ε)
              = dotProduct ε (A⁻¹.mulVec (X₂.mulVec ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec ε))))) := by
                  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
            _ = dotProduct (A⁻¹.mulVec ε) (X₂.mulVec ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec ε)))) := by
                  rw [dotProduct_transpose_mulVec, hAinv_symm.eq]
            _ = dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec ε)) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec ε))) :=
                  dotProduct_transpose_mulVec _ _ _
        rw [hstep]
        simp only [dotProduct, Matrix.mulVec_diagonal, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hq1, hq2, Matrix.add_mulVec, dotProduct_add]; ring
    have hint_eq : ∫ ε : Fin n → ℝ,
        (∑ j : Fin k, s₁ j * (X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2 +
         ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) j) ^ 2) ∂stdGaussMeasure n =
        σ ^ 2 * (Matrix.trace B₁ + Matrix.trace B₂) := by
      simp_rw [hquad_id]
      rw [integral_const_mul, integral_stdGauss_quadForm, Matrix.trace_add]
    have hsp := blt_spike_trace_lower_bound hn s₁ hs₁ s₂ Z₁ Z₂ (fun v => (h1 v).1) (fun v => (h1 v).2) h2a hS_pos
    have htl := blt_tail_trace_lower_bound hn s₁ s₂ hs₂ Z₁ Z₂ (fun v => (h1 v).1) h2a hS_pos
    have htr_ge : (((n - k : ℕ) : ℝ) * Q_k) / 2 ≤
        Matrix.trace (P_W * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * P_W) := by
      by_contra hlt; exact het ⟨h1, lt_of_not_ge hlt⟩
    have htl_bd : 2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2) ≤ Matrix.trace B₂ := by
      refine le_trans ?_ htl
      have : (4 / (9 * S_k ^ 2)) * ((((n - k : ℕ) : ℝ) * Q_k) / 2) =
          2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2) := by ring
      rw [← this]; exact mul_le_mul_of_nonneg_left htr_ge (by positivity)
    exact hp ⟨hunit, by rw [hint_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hsp htl_bd) (sq_nonneg σ)⟩
  have hE1_m : μ E1 ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hm : μ E1 = stdGaussMeasure (n * k) G1ᶜ := by
      dsimp only [μ]; rw [show E1 = G1ᶜ ×ˢ Set.univ by ext p; simp [E1], Measure.prod_prod, measure_univ, mul_one]
    exact hm ▸ hG1_bd
  have hE2a_m : μ E2a ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) := by
    have hm : μ E2a = stdGaussMeasure (n * q) G2aᶜ := by
      dsimp only [μ]; rw [show E2a = Set.univ ×ˢ G2aᶜ by ext p; simp [E2a], Measure.prod_prod, measure_univ, one_mul]
    exact hm ▸ hG2a_bd
  have hbad : μ Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L)) := by
    calc μ Goodᶜ
        ≤ μ (E1 ∪ E2a ∪ E_tail) := measure_mono hsub
      _ ≤ μ (E1 ∪ E2a) + μ E_tail := measure_union_le _ _
      _ ≤ (μ E1 + μ E2a) + μ E_tail := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) + ENNReal.ofReal (2 * Real.exp (-s₂t)) +
            ENNReal.ofReal (Real.exp (-s_L)) := add_le_add (add_le_add hE1_m hE2a_m) hEt_bd
      _ = ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hprob : (1 : ℝ≥0∞) ≤ μ Good + μ Goodᶜ :=
    (measure_univ (μ := μ)).symm.le.trans <|
      (Set.union_compl_self Good ▸ measure_union_le Good Goodᶜ)
  exact tsub_le_iff_right.mpr (hprob.trans (add_le_add le_rfl hbad))

/-- **High-Spike Corollary (`∀ j, S_k / n ≤ s₁_j`)**: clean `Ω(σ² (k/n + (n-k)/R_k(Σ)))` lower bound! -/
theorem blt_high_spike_variance_lower_bound {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (hspike : ∀ j : Fin k, (∑ i : Fin q, s₂ i) / (n : ℝ) ≤ s₁ j)
    {σ s₁t s₂t s_L : ℝ} (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsL : 0 ≤ s_L)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hQ_lb : 16 * L₂ ^ 2 * s_L ≤ ((n - k : ℕ) : ℝ) * ∑ j : Fin q, s₂ j ^ 2) :
    let μ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {p : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) |
      let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      σ ^ 2 * ((k : ℝ) / (72 * (n : ℝ)) + 2 * ((n - k : ℕ) : ℝ) * Q_k / (9 * S_k ^ 2)) ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec (σ • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 2 * Real.exp (-s₂t) + Real.exp (-s_L)) := by
  intro μ S_k Q_k D₁ D₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmain := blt_finite_sample_variance_lower_bound hn hk hkn s₁ hs₁ s₂ hs₂ hL₂ hs₂L
    hs₁t hs₂t hsL hn_spikes hrk hS_pos hQ_lb (σ := σ)
  refine hmain.trans (measure_mono fun p hp => ⟨hp.1, le_trans ?_ hp.2⟩)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (sq_nonneg σ)
  have hterm : ∀ j : Fin k, (1 / 16 : ℝ) ≤ (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 := fun j => by
    have hd : 0 < 3 * s₁ j + S_k / (n : ℝ) := by
      have := hs₁ j; have : 0 ≤ S_k := Finset.sum_nonneg fun i _ => hs₂ i; positivity
    have hq : (1 / 4 : ℝ) ≤ s₁ j / (3 * s₁ j + S_k / (n : ℝ)) := by
      rw [le_div_iff₀ hd]; linarith [hspike j]
    nlinarith
  have hsum : (k : ℝ) / 16 ≤ ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 := by
    calc (k : ℝ) / 16 = ∑ _j : Fin k, (1 / 16 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j : Fin k, (s₁ j / (3 * s₁ j + S_k / (n : ℝ))) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
  have : (k : ℝ) / (72 * (n : ℝ)) = (2 / (9 * (n : ℝ))) * ((k : ℝ) / 16) := by ring
  rw [this]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### 4. Concrete Two-Sided Full-Signal Witness (`n = 2000, k = 1, q = 2×10⁶`) -/

private lemma d54_witness_param (n k q : ℕ) (hn_eq : n = 2000) (hk_eq : k = 1) (hq_eq : q = 2000000) :
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let β₂ : Fin q → ℝ := fun _ => 1
    let μ₃ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let μ₂ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 13 * Real.exp (-4) ∧
    μ₃ {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 13} ≥
      ENNReal.ofReal (1 - 13 * Real.exp (-4)) ∧
    (0 : ℝ) < 1 - 5 * Real.exp (-2) ∧
    μ₂ {p | let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      (1 : ℝ) / 144000 + 1999 / 9000000 ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      ENNReal.ofReal (1 - 5 * Real.exp (-2)) := by
  intro s₁ s₂ β₁ β₂ μ₃ μ₂ D₁ D₂
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (7.3 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hexp4 : (50 : ℝ) < Real.exp 4 := by
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hlog9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)]
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  have hcard_q : ((Finset.univ : Finset (Fin q)).card : ℝ) = 2000000 := by
    rw [Finset.card_univ, Fintype.card_fin, hq_eq]; norm_num
  have hS_eq : ∑ j : Fin q, s₂ j = 1 := by
    calc ∑ j : Fin q, s₂ j = (Finset.univ : Finset (Fin q)).card • ((1 : ℝ) / 2000000) := Finset.sum_const _
      _ = ((Finset.univ : Finset (Fin q)).card : ℝ) * ((1 : ℝ) / 2000000) := nsmul_eq_mul _ _
      _ = 1 := by rw [hcard_q]; norm_num
  have hQ_eq : ∑ j : Fin q, s₂ j ^ 2 = 1 / 2000000 := by
    calc ∑ j : Fin q, s₂ j ^ 2 = ∑ _j : Fin q, (((1 : ℝ) / 2000000) ^ 2) := rfl
      _ = (Finset.univ : Finset (Fin q)).card • (((1 : ℝ) / 2000000) ^ 2) := Finset.sum_const _
      _ = ((Finset.univ : Finset (Fin q)).card : ℝ) * (((1 : ℝ) / 2000000) ^ 2) := nsmul_eq_mul _ _
      _ = 1 / 2000000 := by rw [hcard_q]; norm_num
  have htailE_eq : ∑ j : Fin q, s₂ j * β₂ j ^ 2 = 1 := by
    simpa [β₂] using hS_eq
  have hn_cast : (n : ℝ) = 2000 := by rw [hn_eq]; norm_num
  have hk_cast : (k : ℝ) = 1 := by rw [hk_eq]; norm_num
  have hnk_cast : ((n - k : ℕ) : ℝ) = 1999 := by rw [hn_eq, hk_eq]; norm_num
  have hsum_b : ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 = 1 := by
    have : ∀ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 = (1 : ℝ) := fun _ => by dsimp only [s₁, β₁]; norm_num
    simp [this, hk_cast]
  have hp1_pos : (0 : ℝ) < 1 - 13 * Real.exp (-4) := by
    rw [Real.exp_neg, show 13 * (Real.exp 4)⁻¹ = 13 / Real.exp 4 by ring, sub_pos,
      div_lt_one (Real.exp_pos _)]; linarith
  have hp2_pos : (0 : ℝ) < 1 - 5 * Real.exp (-2) := by
    rw [Real.exp_neg, show 5 * (Real.exp 2)⁻¹ = 5 / Real.exp 2 by ring, sub_pos,
      div_lt_one (Real.exp_pos _)]; linarith
  -- Upper bound (full signal `β₂ = 1`, `s = 4`)
  have hup := blt_full_signal_benign_overfitting (n := n) (k := k) (q := q) (by omega) (by omega)
    s₁ (fun _ => one_pos) s₂ (fun _ => by dsimp only [s₂]; norm_num)
    (L₂ := 1 / 2000000) (by norm_num) (fun _ => le_rfl) β₁ β₂ (σ := 1)
    (s₁t := 4) (s₂t := 4) (sε := 4) zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [hn_cast, hk_cast]; linarith only [hlog9])
    (by rw [hS_eq, hn_cast]; linarith only [hlog9])
    (by rw [hS_eq]; exact one_pos)
  have hup_prob : (1 : ℝ≥0∞) - ENNReal.ofReal (4 * Real.exp (-4) + 5 * Real.exp (-4) + 4 * Real.exp (-4)) =
      ENNReal.ofReal (1 - 13 * Real.exp (-4)) := by
    rw [show 4 * Real.exp (-4) + 5 * Real.exp (-4) + 4 * Real.exp (-4) = 13 * Real.exp (-4) by ring,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  have hup_res : μ₃ {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 13} ≥
      ENNReal.ofReal (1 - 13 * Real.exp (-4)) := by
    rw [← hup_prob]; refine hup.trans (measure_mono fun ω hω => ⟨hω.1, hω.2.1, hω.2.2.trans ?_⟩)
    dsimp only; rw [hS_eq, hQ_eq, hsum_b, htailE_eq, hn_cast, hk_cast]
    have hrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [one_mul, hrt4]; norm_num
  -- Lower bound (matching two-sided variance, `s = 2`)
  have hlo := blt_high_spike_variance_lower_bound (n := n) (k := k) (q := q) (by omega) (by omega) (by omega)
    s₁ (fun _ => one_pos) s₂ (fun _ => by dsimp only [s₂]; norm_num)
    (L₂ := 1 / 2000000) (by norm_num) (fun _ => le_rfl)
    (fun _ => by rw [hS_eq, hn_cast]; dsimp only [s₁]; norm_num)
    (σ := 1) (s₁t := 2) (s₂t := 2) (s_L := 2) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hn_cast, hk_cast]; linarith only [hlog9])
    (by rw [hS_eq, hn_cast]; linarith only [hlog9])
    (by rw [hS_eq]; exact one_pos)
    (by rw [hQ_eq, hnk_cast]; norm_num)
  have hlo_prob : (1 : ℝ≥0∞) - ENNReal.ofReal (2 * Real.exp (-2) + 2 * Real.exp (-2) + Real.exp (-2)) =
      ENNReal.ofReal (1 - 5 * Real.exp (-2)) := by
    rw [show 2 * Real.exp (-2) + 2 * Real.exp (-2) + Real.exp (-2) = 5 * Real.exp (-2) by ring,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  have hlo_res : μ₂ {p | let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      (1 : ℝ) / 144000 + 1999 / 9000000 ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      ENNReal.ofReal (1 - 5 * Real.exp (-2)) := by
    rw [← hlo_prob]; refine hlo.trans (measure_mono fun p hp => ⟨hp.1, le_trans ?_ hp.2⟩)
    dsimp only; rw [hS_eq, hQ_eq, hn_cast, hk_cast, hnk_cast]; norm_num
  exact ⟨hp1_pos, hup_res, hp2_pos, hlo_res⟩

/-- **D54 Concrete Two-Sided Full-Signal Witness**:
`n = 2000, k = 1, q = 2,000,000, s₁ = ![1], s₂ = fun _ => 1/(2×10⁶), β₁ = ![1], β₂ = fun _ => 1, σ = 1`:
1. Full-signal (`β₂ = 1`, tail energy `= 1`) exact interpolation of `2000` noisy labels with excess
   risk `≤ 13` w.p. `≥ 1 - 13 e^{-4} > 0`;
2. Matching expected noise variance lower bound `≥ 1/144000 + 1999/9000000` w.p. `≥ 1 - 5 e^{-2} > 0`! -/
theorem d54_full_signal_and_two_sided_blt_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let β₂ : Fin q → ℝ := fun _ => 1
    let μ₃ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let μ₂ := (stdGaussMeasure (n * k)).prod (stdGaussMeasure (n * q))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 13 * Real.exp (-4) ∧
    μ₃ {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + X₂.mulVec β₂ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y) - β₂
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 13} ≥
      ENNReal.ofReal (1 - 13 * Real.exp (-4)) ∧
    (0 : ℝ) < 1 - 5 * Real.exp (-2) ∧
    μ₂ {p | let Z₁ := matOfVec n k p.1; let Z₂ := matOfVec n q p.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      IsUnit A ∧
      (1 : ℝ) / 144000 + 1999 / 9000000 ≤
        ∫ ε : Fin n → ℝ,
          (let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec ((1 : ℝ) • ε))
           ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ∂stdGaussMeasure n} ≥
      ENNReal.ofReal (1 - 5 * Real.exp (-2)) :=
  d54_witness_param 2000 1 2000000 rfl rfl rfl

end TheoryLab.NNSubRiemannian.D54TwoSidedBLT
