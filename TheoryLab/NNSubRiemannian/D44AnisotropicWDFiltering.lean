import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O41MuonMultiStepTrajectories
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# D44 (`D × O` | `O15 × E07 × O41 × O45 × M31`):
# Anisotropic Shaped Weight Decay as Implicit Spectral Filtering,
# Exact `O41` Tail-Amplification Compensation & Early-vs.-Late SNR Crossover

Motivated by `P01` (`arXiv:2612.47176v1`, *Toner*), this module analyzes anisotropic shaped weight
decay `W (t + 1) = W t (I - ηλ R_b²) - η s O_t R_b` (`R_b = (C / c̄)^{-b}`) on a **spiked
signal+noise covariance** `C = ∑_{i ∈ S} λ_i q_i q_iᵀ + σ² P_⊥` (`0 < σ² < c̄`):

1. **Spiked Covariance Decomposition & Monotone Stability Window**
   (`spikedCov_eq_sum_add_proj`, `shaped_wd_monotone_cap_iff`):
   - Exact matrix identity `orthDiag Q c = ∑ i ∈ S, (sigEig i - σ²) • rankOne (q i) + σ² • I_n`;
   - Exact monotone stability equivalence for noise modes `r_noise = (σ² / c̄)^{-b} = (c̄ / σ²)^b`:
     `ηλ r_noise² < 1 ↔ b < log(1 / (ηλ)) / (2 log(c̄ / σ²))` (and `≤ 1 ↔ ≤`), while every mode
     with `c_i ≥ σ²` inherits stability automatically when `b ≥ 0`.

2. **Extra Noise Suppression & Steady-State SNR Amplification**
   (`shaped_wd_noise_suppression_and_snr`):
   Reusing `O45.anisotropic_shaped_wd_inverse_ball` directly:
   - Every noise mode `i ∈ Sᶜ` obeys `‖W_t q_i‖₂ ≤ (s / λ) (σ² / c̄)^b` (extra factor `(σ² / c̄)^b < 1`
     relative to isotropic MuonW's `s / λ`);
   - Full noise-subspace Frobenius-squared and output-space noise energy shrink by `(σ² / c̄)^{2b}`;
   - Steady-state signal-to-noise radius ratio jumps from `1` to `(c_i / σ²)^b` (and output-space
     SNR ratio jumps from `(c_i / σ²)^{1/2}` to `(c_i / σ²)^{b + 1/2}`).

3. **Exact `O41` Tail-Amplification Compensation & Stability Floor**
   (`shaped_wd_compensates_muon_tail_amplification`):
   Directly pairing with `O41.muon_spiked_tail_amplification` on `G = diag(1, ε, ..., ε)` (`0 < ε < 1`):
   - Complete cancellation `(σ² / c̄)^b ≤ ε` holds iff `b ≥ log(1 / ε) / log(c̄ / σ²)`;
   - This is compatible with the monotone shaped-WD window **if and only if `ηλ < ε²`**!
   - Universal stability floor: NO choice of `(b, σ², c̄)` inside `ηλ r² ≤ 1` can push the
     noise-mode equilibrium radius below **`s √(η / λ)`** (or **`s √(η / (2 λ))`** inside `ηλ r² ≤ 2`)!

4. **Early-Time Noise Inflation vs. Late-Time Suppression & Finite-Time SNR Reversal**
   (`shaped_wd_early_inflation_vs_late_suppression`):
   Sharp adversarial catch on the informal claim *"improves finite-time SNR"*:
   From `W₀ = 0` under worst-case aligned noise/signal, exact scalar recursion gives
   `w_t(r) = (s / (λ r)) (1 - (1 - ηλ r²)^t)`.
   - At **`t = 1`**, shaped WD (`r_noise > 1 > r_sig`) **strictly inflates** noise by `r_noise > 1`
     and **strictly lowers** SNR to `r_sig / r_noise < 1` (worse than isotropic MuonW's `1`!);
   - Beyond explicit finite crossover times `t > log(r / (r - 1)) / (ηλ)` (noise) and
     `t > log(r_noise / (r_noise - r_sig)) / (ηλ r_sig²)` (SNR), shaped WD **strictly beats**
     isotropic MuonW for ALL future `t : ℕ`!

5. **Implicit Spectral High-Pass Filter & Noise-Subspace Zero Invariance**
   (`shaped_wd_spectral_filter_and_subspace_invariance`):
   Exact filter profile `H_b(c) = (c / c̄)^b` (attenuating `< c̄`, fixing `c̄`, preserving `> c̄`,
   strictly monotone for `b > 0`), plus exact zero-leakage invariance on `Sᶜ`.

6. **Concrete `n = 4` Witness (`d44_anisotropic_wd_filtering_witness`)**:
   `C = diag(16, 16, 1, 1)`, `c̄ = 4`, `b = 1/2`, `η = 1/16`, `λ = 1`, `s = 1`, `ε = 1/2`:
   - `ηλ r_noise² = 1/4 < 1`, `ηλ = 1/16 < ε² = 1/4`, noise radius `1/2` vs `1`, signal radius
     `2` vs `1`, weight SNR `4`, output SNR `16`, monotone floor `1/4`;
   - Exact early-vs-late reversal: `t = 1` gives noise `1/8 > 1/16` & `SNR_1 = 1/4 < 1`, while
     `t = 30` gives noise `< w_{30}(1)` & `SNR_{30} > 1`!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.D44SpectralFilter

/-! ### 1. Spiked Covariance Decomposition & Monotone Stability Window -/

/-- Rank-1 outer product `v vᵀ`. -/
def rankOne {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v i * v j

/-- **D44 Theorem 1a (`spikedCov_eq_sum_add_proj`)**:
Any orthogonal-basis covariance with eigenvalues `sigEig i` on signal set `S` and uniform
noise variance `σ2` on `Sᶜ` equals `∑ i ∈ S, (sigEig i - σ2) • (q_i q_iᵀ) + σ2 • I_n`. -/
theorem spikedCov_eq_sum_add_proj {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (sigEig : Fin n → ℝ) (σ2 : ℝ)
    (hQ1 : Q * Qᵀ = 1) :
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    orthDiag Q (fun i => if i ∈ S then sigEig i else σ2) =
      (∑ i ∈ S, (sigEig i - σ2) • rankOne (q i)) + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro q
  ext a b
  have hQab : (∑ i : Fin n, Q a i * Q b i) = (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hQ1
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h
  have hL : orthDiag Q (fun i => if i ∈ S then sigEig i else σ2) a b =
      ∑ i : Fin n, (if i ∈ S then sigEig i else σ2) * (Q a i * Q b i) := by
    unfold orthDiag
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  have hR : ((∑ i ∈ S, (sigEig i - σ2) • rankOne (q i)) + σ2 • (1 : Matrix (Fin n) (Fin n) ℝ)) a b =
      (∑ i ∈ S, (sigEig i - σ2) * (Q a i * Q b i)) + σ2 * (∑ i : Fin n, Q a i * Q b i) := by
    simp [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, rankOne, q, hQab]
  rw [hL, hR, Finset.mul_sum,
    show (∑ i ∈ S, (sigEig i - σ2) * (Q a i * Q b i)) =
      ∑ i : Fin n, if i ∈ S then (sigEig i - σ2) * (Q a i * Q b i) else 0 by
        simp [Finset.sum_ite_mem],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [hi]; ring
  · simp [hi]

/-- **D44 Theorem 1b (`shaped_wd_monotone_cap_iff`)**:
For `0 < σ2 < cBar`, `0 < η`, `0 < lam`, and noise-mode scale `r_noise = (σ2 / cBar) ^ (-b)`:
1. `r_noise = (cBar / σ2) ^ b`;
2. `η * lam * r_noise ^ 2 < 1 ↔ b < log(1 / (η * lam)) / (2 * log(cBar / σ2))`
   (and `≤ 1 ↔ ≤`);
3. For `0 ≤ b` and any mode with `σ2 ≤ c_i`, `η * lam * ((c_i / cBar) ^ (-b)) ^ 2 ≤ η * lam * r_noise ^ 2`. -/
theorem shaped_wd_monotone_cap_iff {σ2 cBar η lam b : ℝ}
    (hσ : 0 < σ2) (hσc : σ2 < cBar) (hη : 0 < η) (hlam : 0 < lam) :
    let rNoise := (σ2 / cBar) ^ (-b)
    rNoise = (cBar / σ2) ^ b ∧
    (η * lam * rNoise ^ 2 < 1 ↔ b < Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2))) ∧
    (η * lam * rNoise ^ 2 ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2))) ∧
    (0 ≤ b → ∀ ci : ℝ, σ2 ≤ ci →
      η * lam * ((ci / cBar) ^ (-b)) ^ 2 ≤ η * lam * rNoise ^ 2) := by
  intro rNoise
  have hcBar : 0 < cBar := hσ.trans hσc
  have hratio_gt1 : 1 < cBar / σ2 := (one_lt_div hσ).mpr hσc
  have hratio_pos : 0 < cBar / σ2 := by linarith
  have hlog_pos : 0 < Real.log (cBar / σ2) := Real.log_pos hratio_gt1
  have h2log_pos : 0 < 2 * Real.log (cBar / σ2) := by linarith
  have hηl_pos : 0 < η * lam := mul_pos hη hlam
  have hr_eq : rNoise = (cBar / σ2) ^ b := by
    dsimp only [rNoise]
    rw [Real.rpow_neg (div_pos hσ hcBar).le, ← Real.inv_rpow (div_pos hσ hcBar).le, inv_div]
  have hr_sq : rNoise ^ 2 = (cBar / σ2) ^ (2 * b) := by
    rw [hr_eq, sq, ← Real.rpow_add hratio_pos]; congr 1; ring
  refine ⟨hr_eq, ?_, ?_, ?_⟩
  · rw [hr_sq, ← lt_div_iff₀' hηl_pos, lt_div_iff₀ h2log_pos]
    constructor
    · intro h
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hratio_pos (2 * b)) h
      rw [Real.log_rpow hratio_pos] at hlog; linarith
    · intro h
      have hexp := Real.exp_lt_exp.mpr (by linarith : 2 * b * Real.log (cBar / σ2) < Real.log (1 / (η * lam)))
      rw [Real.exp_log (div_pos one_pos hηl_pos)] at hexp
      simpa [Real.rpow_def_of_pos hratio_pos, mul_comm] using hexp
  · rw [hr_sq, ← le_div_iff₀' hηl_pos, le_div_iff₀ h2log_pos]
    constructor
    · intro h
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hratio_pos (2 * b)) h
      rw [Real.log_rpow hratio_pos] at hlog; linarith
    · intro h
      have hexp := Real.exp_le_exp.mpr (by linarith : 2 * b * Real.log (cBar / σ2) ≤ Real.log (1 / (η * lam)))
      rw [Real.exp_log (div_pos one_pos hηl_pos)] at hexp
      simpa [Real.rpow_def_of_pos hratio_pos, mul_comm] using hexp
  · intro hb ci hci
    have hci_pos : 0 < ci := hσ.trans_le hci
    have hle_base : cBar / ci ≤ cBar / σ2 := div_le_div_of_nonneg_left hcBar.le hσ hci
    have hri : (ci / cBar) ^ (-b) = (cBar / ci) ^ b := by
      rw [Real.rpow_neg (div_pos hci_pos hcBar).le, ← Real.inv_rpow (div_pos hci_pos hcBar).le, inv_div]
    rw [hri, hr_eq]
    have hpow : (cBar / ci) ^ b ≤ (cBar / σ2) ^ b :=
      Real.rpow_le_rpow (div_pos hcBar hci_pos).le hle_base hb
    have hsq : ((cBar / ci) ^ b) ^ 2 ≤ ((cBar / σ2) ^ b) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos (div_pos hcBar hci_pos) b).le hpow 2
    exact mul_le_mul_of_nonneg_left hsq hηl_pos.le

/-! ### 2. Extra Noise Suppression & Steady-State SNR Amplification -/

/-- **D44 Theorem 2 (`shaped_wd_noise_suppression_and_snr`)**:
On spiked covariance `C = orthDiag Q c` (`c_i = σ2` on `Sᶜ`, `0 < σ2 < cBar`, `0 < b`) inside the
monotone shaped-WD window `η * lam * (cBar / σ2)^{2b} ≤ 1`, reusing
`O45.anisotropic_shaped_wd_inverse_ball`:
1. Every noise mode `i ∉ S` stays within `(s / lam) * (σ2 / cBar)^b` (strictly `< s / lam` when `s > 0`);
2. Total noise-subspace squared Frobenius weight is bounded by `|Sᶜ| * (s / lam)² * (σ2 / cBar)^{2b}`
   (and output-space noise energy is bounded by `|Sᶜ| * σ2 * (s / lam)² * (σ2 / cBar)^{2b}`);
3. For any signal mode `i ∈ S` (`c_i > σ2`) and noise mode `j ∉ S`, steady-state weight-space
   SNR ratio equals `(c_i / σ2)^b > 1` (vs `1` for isotropic MuonW) and output-space SNR ratio
   equals `(c_i / σ2)^{b + 1/2}`! -/
theorem shaped_wd_noise_suppression_and_snr {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) (c : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {σ2 cBar b η lam s : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hσ : 0 < σ2) (hσc : σ2 < cBar) (hb : 0 < b)
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hc_pos : ∀ i, 0 < c i)
    (hnoise : ∀ i, i ∉ S → c i = σ2)
    (hcap : η * lam * (cBar / σ2) ^ (2 * b) ≤ 1)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t,
      let r : Fin n → ℝ := fun i => (c i / cBar) ^ (-b)
      W (t + 1) =
        W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r))
    (hinit : ∀ i, i ∉ S →
      vecNorm2 ((W 0 * orthDiag Q (fun j => (c j / cBar) ^ (-b))).mulVec (fun k => Q k i)) ≤ s / lam) :
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    let r : Fin n → ℝ := fun i => (c i / cBar) ^ (-b)
    (∀ i, i ∉ S → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤ (s / lam) * (σ2 / cBar) ^ b ∧
      (0 < s → (s / lam) * (σ2 / cBar) ^ b < s / lam)) ∧
    (∀ t : ℕ,
      (∑ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2) ≤
        (Sᶜ.card : ℝ) * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) ∧
      (∑ i ∈ Sᶜ, σ2 * vecNorm2 ((W t).mulVec (q i)) ^ 2) ≤
        (Sᶜ.card : ℝ) * σ2 * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b)) ∧
    (0 < s → ∀ i ∈ S, ∀ j, j ∉ S → σ2 < c i →
      (s / (lam * r i)) / (s / (lam * r j)) = (c i / σ2) ^ b ∧
      1 < (c i / σ2) ^ b ∧
      (Real.sqrt (c i) * (s / (lam * r i))) / (Real.sqrt σ2 * (s / (lam * r j))) =
        (c i / σ2) ^ (b + 1 / 2)) := by
  intro q r
  have hcBar : 0 < cBar := hσ.trans hσc
  have hr_pos : ∀ i, 0 < r i := fun i => Real.rpow_pos_of_pos (div_pos (hc_pos i) hcBar) (-b)
  have hO45 := anisotropic_shaped_wd_inverse_ball Q r W O hQ1 hQ2 hr_pos hη hlam hs hO hstep
  have hmode_bound : ∀ i, i ∉ S → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤ (s / lam) * (σ2 / cBar) ^ b := fun i hi t => by
    have hri_eq : r i = (cBar / σ2) ^ b := by
      dsimp only [r]; rw [hnoise i hi, Real.rpow_neg (div_pos hσ hcBar).le,
        ← Real.inv_rpow (div_pos hσ hcBar).le, inv_div]
    have hstab : η * lam * r i ^ 2 ≤ 1 := by
      have hsq : r i ^ 2 = (cBar / σ2) ^ (2 * b) := by
        rw [hri_eq, sq, ← Real.rpow_add (div_pos hcBar hσ)]; congr 1; ring
      rwa [hsq]
    have hball := hO45.2.1 i hstab (hinit i hi) t
    have hWR : vecNorm2 ((W t * orthDiag Q r).mulVec (q i)) =
        r i * vecNorm2 ((W t).mulVec (q i)) := by
      have hRq : (orthDiag Q r).mulVec (q i) = r i • q i := by
        have hQtq : Qᵀ.mulVec (q i) = Pi.single i (1 : ℝ) := by
          ext k
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hQ2
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q]
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
        have hDq : (Matrix.diagonal r).mulVec (Pi.single i (1 : ℝ)) = Pi.single i (r i) := by
          ext k; by_cases hk : k = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
        have hQq : Q.mulVec (Pi.single i (r i)) = r i • q i := by
          ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, q, mul_comm]
        change (Q * Matrix.diagonal r * Qᵀ).mulVec (q i) = r i • q i
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtq, hDq, hQq]
      rw [← Matrix.mulVec_mulVec, hRq, Matrix.mulVec_smul]
      unfold vecNorm2
      have hdp : dotProduct (r i • (W t).mulVec (q i)) (r i • (W t).mulVec (q i)) =
          r i ^ 2 * dotProduct ((W t).mulVec (q i)) ((W t).mulVec (q i)) := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hdp, Real.sqrt_mul (sq_nonneg (r i)), Real.sqrt_sq (hr_pos i).le]
    rw [hWR] at hball
    have hinv_r : (r i)⁻¹ = (σ2 / cBar) ^ b := by
      rw [hri_eq, ← Real.inv_rpow (div_pos hcBar hσ).le, inv_div]
    calc vecNorm2 ((W t).mulVec (q i))
        = (r i)⁻¹ * (r i * vecNorm2 ((W t).mulVec (q i))) := by
            rw [← mul_assoc, inv_mul_cancel₀ (hr_pos i).ne', one_mul]
      _ ≤ (r i)⁻¹ * (s / lam) := mul_le_mul_of_nonneg_left hball (inv_nonneg.mpr (hr_pos i).le)
      _ = (s / lam) * (σ2 / cBar) ^ b := by rw [hinv_r, mul_comm]
  have hfac_lt1 : (σ2 / cBar) ^ b < 1 := by
    have h1 : σ2 / cBar < 1 := (div_lt_one hcBar).mpr hσc
    exact Real.rpow_lt_one (div_pos hσ hcBar).le h1 hb
  refine ⟨fun i hi t => ⟨hmode_bound i hi t, fun hs_pos => by
      have hpos : 0 < s / lam := div_pos hs_pos hlam
      nlinarith⟩,
    fun t => ?_, ?_⟩
  · have hsq_le : ∀ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2 ≤
        (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) := fun i hi => by
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      have hm := hmode_bound i hi' t
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
      rw [mul_pow, show ((σ2 / cBar) ^ b) ^ 2 = (σ2 / cBar) ^ (2 * b) by
        rw [sq, ← Real.rpow_add (div_pos hσ hcBar)]; congr 1; ring] at hsq
      exact hsq
    have hsum1 : (∑ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2) ≤
        (Sᶜ.card : ℝ) * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) := by
      calc ∑ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2
          ≤ ∑ _i ∈ Sᶜ, (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) := Finset.sum_le_sum hsq_le
        _ = (Sᶜ.card : ℝ) * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    refine ⟨hsum1, ?_⟩
    rw [← Finset.mul_sum]
    calc σ2 * ∑ i ∈ Sᶜ, vecNorm2 ((W t).mulVec (q i)) ^ 2
        ≤ σ2 * ((Sᶜ.card : ℝ) * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b)) :=
            mul_le_mul_of_nonneg_left hsum1 hσ.le
      _ = (Sᶜ.card : ℝ) * σ2 * (s / lam) ^ 2 * (σ2 / cBar) ^ (2 * b) := by ring
  · intro hs_pos i _hi j hj hci
    have hci_pos : 0 < c i := hσ.trans hci
    have hratio : (s / (lam * r i)) / (s / (lam * r j)) = r j / r i := by
      field_simp [hs_pos.ne', hlam.ne', (hr_pos i).ne', (hr_pos j).ne']
    have hrr : r j / r i = (c i / σ2) ^ b := by
      dsimp only [r]
      rw [hnoise j hj, ← Real.div_rpow (div_pos hσ hcBar).le (div_pos hci_pos hcBar).le]
      rw [div_div_div_cancel_right₀ hcBar.ne', Real.rpow_neg (div_pos hσ hci_pos).le,
        ← Real.inv_rpow (div_pos hσ hci_pos).le, inv_div]
    have hgt1 : 1 < (c i / σ2) ^ b :=
      Real.one_lt_rpow ((one_lt_div hσ).mpr hci) hb
    have hsqrt_div : Real.sqrt (c i) / Real.sqrt σ2 = (c i / σ2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_div hci_pos.le, Real.sqrt_eq_rpow]
    refine ⟨hratio.trans hrr, hgt1, ?_⟩
    calc (Real.sqrt (c i) * (s / (lam * r i))) / (Real.sqrt σ2 * (s / (lam * r j)))
        = (Real.sqrt (c i) / Real.sqrt σ2) * ((s / (lam * r i)) / (s / (lam * r j))) := by ring
      _ = (c i / σ2) ^ ((1 : ℝ) / 2) * (c i / σ2) ^ b := by rw [hsqrt_div, hratio, hrr]
      _ = (c i / σ2) ^ (b + 1 / 2) := by rw [← Real.rpow_add (div_pos hci_pos hσ)]; congr 1; ring

/-! ### 3. Exact `O41` Tail-Amplification Compensation & Stability Floor -/

/-- **D44 Theorem 3 (`shaped_wd_compensates_muon_tail_amplification`)**:
Directly bridges `O41.muon_spiked_tail_amplification` on `G = diag(1, ε, ..., ε)` (`n ≥ 2, 0 < ε < 1`):
1. `O41` tail amplification holds (`1/ε ≤ Muon_ii / NormFrob_ii`);
2. Shaped-WD suppression `(σ2 / cBar)^b ≤ ε` holds **iff** `log(1/ε) / log(cBar/σ2) ≤ b`;
3. Complete cancellation is compatible with the monotone stability window **iff `η * lam < ε²`**;
4. Universal stability floor: for ANY `r > 0`, `η * lam * r² ≤ 1` forces
   `s * √(η / lam) ≤ s / (lam * r)` (and `η * lam * r² ≤ 2` forces
   `s * √(η / (2 * lam)) ≤ s / (lam * r)`), independent of `(b, σ2, cBar)`! -/
theorem shaped_wd_compensates_muon_tail_amplification {n : ℕ} (hn : 2 ≤ n)
    {ε σ2 cBar b η lam s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hσ : 0 < σ2) (hσc : σ2 < cBar)
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s) :
    let g : Fin n → ℝ := fun i => if i.val = 0 then 1 else ε
    let G : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal g
    (∀ i : Fin n, i.val ≠ 0 →
      1 / ε ≤ (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i i / (η • ((frobNorm G)⁻¹ • G)) i i) ∧
    ((σ2 / cBar) ^ b ≤ ε ↔ Real.log (1 / ε) / Real.log (cBar / σ2) ≤ b) ∧
    (Real.log (1 / ε) / Real.log (cBar / σ2) < Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2)) ↔
      η * lam < ε ^ 2) ∧
    (∀ r : ℝ, 0 < r → η * lam * r ^ 2 ≤ 1 → s * Real.sqrt (η / lam) ≤ s / (lam * r)) ∧
    (∀ r : ℝ, 0 < r → η * lam * r ^ 2 ≤ 2 → s * Real.sqrt (η / (2 * lam)) ≤ s / (lam * r)) := by
  intro g G
  have hcBar : 0 < cBar := hσ.trans hσc
  have hlog_pos : 0 < Real.log (cBar / σ2) := Real.log_pos ((one_lt_div hσ).mpr hσc)
  have hηl_pos : 0 < η * lam := mul_pos hη hlam
  have hO41 := O41Muon.muon_spiked_tail_amplification hn hε0 hε1 hη
  refine ⟨fun i hi => (hO41.2 i hi).2.2, ?_, ?_, ?_, ?_⟩
  · have hrewrite : (σ2 / cBar) ^ b ≤ ε ↔ (1 / ε) ≤ (cBar / σ2) ^ b := by
      have hpos : 0 < (σ2 / cBar) ^ b := Real.rpow_pos_of_pos (div_pos hσ hcBar) b
      have hinv : ((σ2 / cBar) ^ b)⁻¹ = (cBar / σ2) ^ b := by
        rw [← Real.inv_rpow (div_pos hσ hcBar).le, inv_div]
      rw [← hinv, one_div]
      exact ⟨fun h => inv_anti₀ hpos h, fun h => by
        simpa using inv_anti₀ (inv_pos.mpr hε0) h⟩
    rw [hrewrite, div_le_iff₀ hlog_pos]
    constructor
    · intro h
      have hlog := Real.log_le_log (div_pos one_pos hε0) h
      rwa [Real.log_rpow (div_pos hcBar hσ)] at hlog
    · intro h
      have hexp := Real.exp_le_exp.mpr h
      rw [Real.exp_log (div_pos one_pos hε0)] at hexp
      simpa [Real.rpow_def_of_pos (div_pos hcBar hσ), mul_comm] using hexp
  · have hsimp : Real.log (1 / ε) / Real.log (cBar / σ2) <
        Real.log (1 / (η * lam)) / (2 * Real.log (cBar / σ2)) ↔
        2 * Real.log (1 / ε) < Real.log (1 / (η * lam)) := by
      rw [div_lt_div_iff₀ hlog_pos (by linarith)]
      constructor <;> intro h <;> nlinarith
    rw [hsimp]
    have h2log : 2 * Real.log (1 / ε) = Real.log (1 / ε ^ 2) := by
      rw [show 1 / ε ^ 2 = (1 / ε) ^ 2 by ring, Real.log_pow]; norm_num
    rw [h2log]
    constructor
    · intro h
      have hlt : 1 / ε ^ 2 < 1 / (η * lam) :=
        (Real.log_lt_log_iff (div_pos one_pos (sq_pos_of_pos hε0)) (div_pos one_pos hηl_pos)).mp h
      exact (one_div_lt_one_div (sq_pos_of_pos hε0) hηl_pos).mp hlt
    · intro h
      have hlt : 1 / ε ^ 2 < 1 / (η * lam) :=
        (one_div_lt_one_div (sq_pos_of_pos hε0) hηl_pos).mpr h
      exact Real.log_lt_log (div_pos one_pos (sq_pos_of_pos hε0)) hlt
  · intro r hr hstab
    have hr_le : r ≤ 1 / Real.sqrt (η * lam) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hηl_pos)]
      have hsq : (r * Real.sqrt (η * lam)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hηl_pos.le]; linarith
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by norm_num))
    have hbase : Real.sqrt (η / lam) ≤ 1 / (lam * r) := by
      rw [le_div_iff₀ (mul_pos hlam hr)]
      have hmul : Real.sqrt (η / lam) * lam = Real.sqrt (η * lam) := by
        calc Real.sqrt (η / lam) * lam
            = Real.sqrt (η / lam) * Real.sqrt (lam ^ 2) := by rw [Real.sqrt_sq hlam.le]
          _ = Real.sqrt (η / lam * lam ^ 2) := (Real.sqrt_mul (div_pos hη hlam).le _).symm
          _ = Real.sqrt (η * lam) := by
                congr 1; rw [sq, ← mul_assoc, div_mul_cancel₀ _ hlam.ne']
      calc Real.sqrt (η / lam) * (lam * r)
          = r * Real.sqrt (η * lam) := by rw [← mul_assoc, hmul, mul_comm]
        _ ≤ 1 := by
            have := mul_le_mul_of_nonneg_right hr_le (Real.sqrt_nonneg (η * lam))
            rwa [one_div_mul_cancel (Real.sqrt_pos.mpr hηl_pos).ne'] at this
    calc s * Real.sqrt (η / lam) ≤ s * (1 / (lam * r)) := mul_le_mul_of_nonneg_left hbase hs
      _ = s / (lam * r) := by ring
  · intro r hr hstab
    have hbase : Real.sqrt (η / (2 * lam)) ≤ 1 / (lam * r) := by
      rw [le_div_iff₀ (mul_pos hlam hr)]
      have hsq : (Real.sqrt (η / (2 * lam)) * (lam * r)) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos hη (by linarith)).le]
        have : η / (2 * lam) * (lam * r) ^ 2 = η * lam * r ^ 2 / 2 := by
          field_simp [hlam.ne']
        rw [this]; linarith
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (by norm_num))
    calc s * Real.sqrt (η / (2 * lam)) ≤ s * (1 / (lam * r)) := mul_le_mul_of_nonneg_left hbase hs
      _ = s / (lam * r) := by ring

/-! ### 4. Early-Time Noise Inflation vs. Late-Time Suppression & SNR Reversal -/

/-- Exact scalar worst-case norm trajectory from `W₀ = 0` under shaped WD:
`w(0) = 0`, `w(t + 1) = (1 - a r²) w(t) + (a / lam) s r` (`a = η lam`). -/
noncomputable def modeNorm (a s lam r : ℝ) (t : ℕ) : ℝ :=
  (s / (lam * r)) * (1 - (1 - a * r ^ 2) ^ t)

/-- Exact recursion verification for `modeNorm`. -/
lemma modeNorm_rec {η lam s r : ℝ} (hlam : lam ≠ 0) (hr : r ≠ 0) :
    modeNorm (η * lam) s lam r 0 = 0 ∧
    ∀ t : ℕ, modeNorm (η * lam) s lam r (t + 1) =
      (1 - η * lam * r ^ 2) * modeNorm (η * lam) s lam r t + η * s * r := by
  refine ⟨by simp [modeNorm], fun t => ?_⟩
  unfold modeNorm
  rw [pow_succ]
  field_simp [hlam, hr]
  ring

/-- **D44 Theorem 4 (`shaped_wd_early_inflation_vs_late_suppression`)**:
Sharp finite-time dichotomy for `modeNorm` (from `W₀ = 0`, `a = η lam > 0, lam > 0, s > 0`):
1. **Early-time noise inflation (`t = 1`)**: for any `r > 1`, `modeNorm a s lam r 1 = r * modeNorm a s lam 1 1 > modeNorm a s lam 1 1`
   (and for `0 < r_sig < 1 < r_noise`, `SNR_1 = r_sig / r_noise < 1`);
2. **Late-time noise suppression**: for `r > 1` with `a * r² ≤ 1` and ALL `t : ℕ` with
   `log(r / (r - 1)) / a < t`, `modeNorm a s lam r t < modeNorm a s lam 1 t`;
3. **Late-time SNR reversal**: for `0 < r_sig < 1 < r_noise` with `a * r_noise² ≤ 1` and ALL `t : ℕ`
   with `log(r_noise / (r_noise - r_sig)) / (a * r_sig²) < t`,
   `modeNorm a s lam r_noise t < modeNorm a s lam r_sig t` (so `SNR_t > 1 = SNR_t(0)`)! -/
theorem shaped_wd_early_inflation_vs_late_suppression
    {η lam s r rSig rNoise : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hs : 0 < s) :
    let a := η * lam
    (1 < r →
      modeNorm a s lam r 1 = η * s * r ∧
      modeNorm a s lam 1 1 < modeNorm a s lam r 1 ∧
      modeNorm a s lam r 1 / modeNorm a s lam 1 1 = r) ∧
    (1 < r → a * r ^ 2 ≤ 1 → ∀ t : ℕ,
      Real.log (r / (r - 1)) / a < (t : ℝ) →
      modeNorm a s lam r t < modeNorm a s lam 1 t) ∧
    (0 < rSig → rSig < 1 → 1 < rNoise → a * rNoise ^ 2 ≤ 1 →
      modeNorm a s lam rSig 1 / modeNorm a s lam rNoise 1 = rSig / rNoise ∧
      modeNorm a s lam rSig 1 / modeNorm a s lam rNoise 1 < 1 ∧
      ∀ t : ℕ, Real.log (rNoise / (rNoise - rSig)) / (a * rSig ^ 2) < (t : ℝ) →
        modeNorm a s lam rNoise t < modeNorm a s lam rSig t) := by
  intro a
  have ha_pos : 0 < a := mul_pos hη hlam
  have hone_val : ∀ x : ℝ, x ≠ 0 → modeNorm a s lam x 1 = η * s * x := fun x hx => by
    unfold modeNorm; dsimp only [a]; field_simp [hlam.ne', hx]; ring
  have hmode_le_cap : ∀ x : ℝ, 0 < x → a * x ^ 2 ≤ 1 → ∀ t : ℕ,
      modeNorm a s lam x t ≤ s / (lam * x) := fun x hx hcap t => by
    unfold modeNorm
    have hpow_nn : 0 ≤ (1 - a * x ^ 2) ^ t := pow_nonneg (by linarith) t
    have hc_nn : 0 ≤ s / (lam * x) := (div_pos hs (mul_pos hlam hx)).le
    nlinarith
  have hpow_lt_exp : ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ t : ℕ,
      (1 - x) ^ t ≤ Real.exp (-(t : ℝ) * x) := fun x hx hx1 t => by
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    calc (1 - x) ^ t ≤ (Real.exp (-x)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
      _ = Real.exp ((t : ℝ) * (-x)) := (Real.exp_nat_mul (-x) t).symm
      _ = Real.exp (-(t : ℝ) * x) := by congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hr
    have hr_pos : 0 < r := by linarith
    have h1 : modeNorm a s lam r 1 = η * s * r := hone_val r hr_pos.ne'
    have h0 : modeNorm a s lam 1 1 = η * s := by simpa using hone_val 1 one_ne_zero
    refine ⟨h1, by rw [h1, h0]; nlinarith [mul_pos hη hs], ?_⟩
    rw [h1, h0]; field_simp [(mul_pos hη hs).ne']
  · intro hr hcap t ht
    have hr_pos : 0 < r := by linarith
    have hrm1_pos : 0 < r - 1 := by linarith
    have ha_le1 : a ≤ 1 := by
      have : 1 ≤ r ^ 2 := by nlinarith
      nlinarith
    have hupper := hmode_le_cap r hr_pos hcap t
    have hat : Real.log (r / (r - 1)) < (t : ℝ) * a := (div_lt_iff₀ ha_pos).mp ht
    have hexp_lt : Real.exp (-(t : ℝ) * a) < (r - 1) / r := by
      have h1 : Real.exp (-(t : ℝ) * a) < Real.exp (-Real.log (r / (r - 1))) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos hr_pos hrm1_pos), inv_div] at h1
      exact h1
    have hpow_lt : (1 - a) ^ t < 1 - 1 / r := by
      have h1 : 1 - 1 / r = (r - 1) / r := by field_simp [hr_pos.ne']
      rw [h1]
      exact (hpow_lt_exp a ha_pos ha_le1 t).trans_lt hexp_lt
    have hlow : s / (lam * r) < modeNorm a s lam 1 t := by
      unfold modeNorm
      have hs_lam : 0 < s / lam := div_pos hs hlam
      have hrew : s / (lam * r) = (s / lam) * (1 / r) := by field_simp [hlam.ne', hr_pos.ne']
      simp only [mul_one, one_pow]
      rw [hrew]
      nlinarith
    exact hupper.trans_lt hlow
  · intro hrs hrs1 hrn hcap
    have hrn_pos : 0 < rNoise := by linarith
    have hsig1 := hone_val rSig hrs.ne'
    have hnoi1 := hone_val rNoise hrn_pos.ne'
    refine ⟨by rw [hsig1, hnoi1]; field_simp [(mul_pos hη hs).ne'],
      by rw [hsig1, hnoi1, show η * s * rSig / (η * s * rNoise) = rSig / rNoise by
          field_simp [(mul_pos hη hs).ne']]; exact (div_lt_one hrn_pos).mpr (by linarith),
      fun t ht => ?_⟩
    have hdiff_pos : 0 < rNoise - rSig := by linarith
    have haSig_pos : 0 < a * rSig ^ 2 := mul_pos ha_pos (sq_pos_of_pos hrs)
    have haSig_le1 : a * rSig ^ 2 ≤ 1 := by
      have : rSig ^ 2 ≤ rNoise ^ 2 := by nlinarith
      nlinarith
    have hupper := hmode_le_cap rNoise hrn_pos hcap t
    have hat : Real.log (rNoise / (rNoise - rSig)) < (t : ℝ) * (a * rSig ^ 2) :=
      (div_lt_iff₀ haSig_pos).mp ht
    have hexp_lt : Real.exp (-(t : ℝ) * (a * rSig ^ 2)) < (rNoise - rSig) / rNoise := by
      have h1 : Real.exp (-(t : ℝ) * (a * rSig ^ 2)) < Real.exp (-Real.log (rNoise / (rNoise - rSig))) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (div_pos hrn_pos hdiff_pos), inv_div] at h1
      exact h1
    have hpow_lt : (1 - a * rSig ^ 2) ^ t < 1 - rSig / rNoise := by
      have h1 : 1 - rSig / rNoise = (rNoise - rSig) / rNoise := by field_simp [hrn_pos.ne']
      rw [h1]
      exact (hpow_lt_exp (a * rSig ^ 2) haSig_pos haSig_le1 t).trans_lt hexp_lt
    have hlow : s / (lam * rNoise) < modeNorm a s lam rSig t := by
      unfold modeNorm
      have hs_lamSig : 0 < s / (lam * rSig) := div_pos hs (mul_pos hlam hrs)
      have hrew : s / (lam * rNoise) = (s / (lam * rSig)) * (rSig / rNoise) := by
        field_simp [hlam.ne', hrs.ne', hrn_pos.ne']
      rw [hrew]
      nlinarith
    exact hupper.trans_lt hlow

/-! ### 5. Implicit Spectral High-Pass Filter & Zero-Leakage Subspace Invariance -/

/-- Exact steady-state spectral filter profile `H_b(c) = (c / cBar)^b`. -/
noncomputable def specFilter (cBar b c : ℝ) : ℝ := (c / cBar) ^ b

/-- **D44 Theorem 5 (`shaped_wd_spectral_filter_and_subspace_invariance`)**:
1. For `cBar > 0, b > 0`: `specFilter cBar b` attenuates `0 < c < cBar` (`< 1`), fixes `cBar`
   (`= 1`), amplifies/preserves `c > cBar` (`> 1`), is strictly increasing on `(0, ∞)`, and has
   exact contrast ratio `specFilter cBar b c₂ / specFilter cBar b c₁ = (c₂ / c₁)^b`;
2. Exact noise-subspace zero invariance: if `W 0` vanishes on `q_j` and updates `O t` vanish on
   `q_j` for all `t`, then `W t` vanishes on `q_j` for ALL `t : ℕ`! -/
theorem shaped_wd_spectral_filter_and_subspace_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {cBar b η lam s : ℝ} (hQ2 : Qᵀ * Q = 1) (hcBar : 0 < cBar) (hb : 0 < b)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    (∀ c, 0 < c → c < cBar → specFilter cBar b c < 1) ∧
    (specFilter cBar b cBar = 1) ∧
    (∀ c, cBar < c → 1 < specFilter cBar b c) ∧
    (∀ c₁ c₂, 0 < c₁ → c₁ < c₂ →
      specFilter cBar b c₁ < specFilter cBar b c₂ ∧
      specFilter cBar b c₂ / specFilter cBar b c₁ = (c₂ / c₁) ^ b) ∧
    (∀ j : Fin n,
      let q : Fin n → ℝ := fun k => Q k j
      (W 0).mulVec q = 0 → (∀ t, (O t).mulVec q = 0) → ∀ t : ℕ, (W t).mulVec q = 0) := by
  refine ⟨fun c hc hlt => Real.rpow_lt_one (div_pos hc hcBar).le ((div_lt_one hcBar).mpr hlt) hb,
    by unfold specFilter; rw [div_self hcBar.ne', Real.one_rpow],
    fun c hgt => Real.one_lt_rpow ((one_lt_div hcBar).mpr hgt) hb,
    fun c₁ c₂ hc₁ h12 => ⟨Real.rpow_lt_rpow (div_pos hc₁ hcBar).le
        (div_lt_div_of_pos_right h12 hcBar) hb, by
        unfold specFilter
        rw [← Real.div_rpow (div_pos (hc₁.trans h12) hcBar).le (div_pos hc₁ hcBar).le,
          div_div_div_cancel_right₀ hcBar.ne']⟩,
    fun j h0 hO0 t => ?_⟩
  let q : Fin n → ℝ := fun k => Q k j
  have hRq : ∀ d : Fin n → ℝ, (orthDiag Q d).mulVec q = d j • q := fun d => by
    have hQtq : Qᵀ.mulVec q = Pi.single j (1 : ℝ) := by
      ext k
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k j) hQ2
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
    have hDq : (Matrix.diagonal d).mulVec (Pi.single j (1 : ℝ)) = Pi.single j (d j) := by
      ext k; by_cases hk : k = j <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
    have hQq : Q.mulVec (Pi.single j (d j)) = d j • q := by
      ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, q, mul_comm]
    change (Q * Matrix.diagonal d * Qᵀ).mulVec q = d j • q
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtq, hDq, hQq]
  induction t with
  | zero => exact h0
  | succ t ih =>
      rw [hstep t, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hRq r, Matrix.mulVec_smul, hO0 t, smul_zero, smul_zero, sub_zero,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        hRq r, Matrix.mulVec_smul, hRq r, smul_smul, Matrix.mulVec_sub]
      simp only [Matrix.mulVec_smul, q, ih, smul_zero, sub_self]

/-! ### 6. Concrete `n = 4` Spiked-Covariance Witness -/

/-- **D44 Witness (`d44_anisotropic_wd_filtering_witness`)**:
`n = 4`, `C = diag(16, 16, 1, 1)`, `c̄ = 4`, `b = 1/2`, `η = 1/16`, `lam = 1`, `s = 1`, `ε = 1/2`:
1. `r_sig = 1/2`, `r_noise = 2`, monotone stability `η lam r_noise² = 1/4 < 1`;
2. `O41` compensation: `η lam = 1/16 < ε² = 1/4` and `(σ² / c̄)^b = 1/2 ≤ ε`;
3. Steady-state radii: noise `1/2` (vs isotropic `1`), signal `2` (vs `1`), weight SNR `4`,
   output SNR `16`, universal monotone floor `s √(η / lam) = 1/4`;
4. Exact early-vs-late reversal: at `t = 1`, noise `1/8 > 1/16` & `SNR_1 = 1/4 < 1`;
   at `t = 30`, noise `< modeNorm (1/16) 1 1 1 30` & `noise < signal` (`SNR_{30} > 1`)! -/
theorem d44_anisotropic_wd_filtering_witness :
    let σ2 : ℝ := 1
    let cBar : ℝ := 4
    let cSig : ℝ := 16
    let b : ℝ := 1 / 2
    let η : ℝ := 1 / 16
    let lam : ℝ := 1
    let s : ℝ := 1
    let ε : ℝ := 1 / 2
    let rSig := (cSig / cBar) ^ (-b)
    let rNoise := (σ2 / cBar) ^ (-b)
    (rSig = 1 / 2 ∧ rNoise = 2 ∧ η * lam * rNoise ^ 2 = 1 / 4) ∧
    (η * lam < ε ^ 2 ∧ (σ2 / cBar) ^ b = 1 / 2 ∧ (σ2 / cBar) ^ b ≤ ε) ∧
    (s / (lam * rNoise) = 1 / 2 ∧ s / (lam * rSig) = 2 ∧
      (s / (lam * rSig)) / (s / (lam * rNoise)) = 4 ∧
      (Real.sqrt cSig * (s / (lam * rSig))) / (Real.sqrt σ2 * (s / (lam * rNoise))) = 16 ∧
      s * Real.sqrt (η / lam) = 1 / 4) ∧
    (modeNorm (η * lam) s lam rNoise 1 = 1 / 8 ∧
      modeNorm (η * lam) s lam 1 1 = 1 / 16 ∧
      modeNorm (η * lam) s lam rSig 1 / modeNorm (η * lam) s lam rNoise 1 = 1 / 4 ∧
      modeNorm (η * lam) s lam rNoise 30 < modeNorm (η * lam) s lam 1 30 ∧
      modeNorm (η * lam) s lam rNoise 30 < modeNorm (η * lam) s lam rSig 30) := by
  intro σ2 cBar cSig b η lam s ε rSig rNoise
  have hrSig : rSig = 1 / 2 := by
    dsimp only [rSig, cSig, cBar, b]
    rw [show (16 : ℝ) / 4 = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrNoise : rNoise = 2 := by
    dsimp only [rNoise, σ2, cBar, b]
    rw [show (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsup : (σ2 / cBar) ^ b = 1 / 2 := by
    dsimp only [σ2, cBar, b]
    rw [show (1 : ℝ) / 4 = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16_inv : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow30_iso : (1 - (1 / 16 : ℝ)) ^ 30 < 1 / 2 := by
    have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    have h2 : (1 - (1 / 16 : ℝ)) ^ 30 ≤ Real.exp (-(30 / 16 : ℝ)) := by
      calc (1 - (1 / 16 : ℝ)) ^ 30 ≤ (Real.exp (-(1 / 16 : ℝ))) ^ 30 :=
              pow_le_pow_left₀ (by norm_num) h1 30
        _ = Real.exp ((30 : ℕ) * (-(1 / 16 : ℝ))) := (Real.exp_nat_mul _ 30).symm
        _ = Real.exp (-(30 / 16 : ℝ)) := by congr 1; norm_num
    have h3 : (2 : ℝ) < Real.exp (30 / 16 : ℝ) := by
      linarith [Real.add_one_le_exp (30 / 16 : ℝ)]
    have h4 : Real.exp (-(30 / 16 : ℝ)) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h3
    exact h2.trans_lt h4
  have hpow30_sig : (1 - (1 / 64 : ℝ)) ^ 30 < 3 / 4 := by
    have h1 : 1 - (1 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
    have h2 : (1 - (1 / 64 : ℝ)) ^ 30 ≤ Real.exp (-(30 / 64 : ℝ)) := by
      calc (1 - (1 / 64 : ℝ)) ^ 30 ≤ (Real.exp (-(1 / 64 : ℝ))) ^ 30 :=
              pow_le_pow_left₀ (by norm_num) h1 30
        _ = Real.exp ((30 : ℕ) * (-(1 / 64 : ℝ))) := (Real.exp_nat_mul _ 30).symm
        _ = Real.exp (-(30 / 64 : ℝ)) := by congr 1; norm_num
    have h3 : (4 / 3 : ℝ) < Real.exp (30 / 64 : ℝ) := by
      linarith [Real.add_one_le_exp (30 / 64 : ℝ)]
    have h4 : Real.exp (-(30 / 64 : ℝ)) < 3 / 4 := by
      rw [Real.exp_neg]
      have : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
      rw [this]
      exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr h3
    exact h2.trans_lt h4
  refine ⟨⟨hrSig, hrNoise, by rw [hrNoise]; dsimp only [η, lam]; norm_num⟩,
    ⟨by dsimp only [η, lam, ε]; norm_num, hsup, hsup.le⟩,
    ⟨by rw [hrNoise]; dsimp only [s, lam]; norm_num,
      by rw [hrSig]; dsimp only [s, lam]; norm_num,
      by rw [hrSig, hrNoise]; dsimp only [s, lam]; norm_num,
      by rw [hrSig, hrNoise]; dsimp only [cSig, σ2, s, lam]; rw [hsqrt16, Real.sqrt_one]; norm_num,
      by dsimp only [s, η, lam]; rw [div_one, hsqrt16_inv, one_mul]⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [modeNorm, hrNoise]; dsimp only [η, lam, s]; norm_num
  · simp [modeNorm]; dsimp only [η, lam, s]; norm_num
  · simp [modeNorm, hrSig, hrNoise]; dsimp only [η, lam, s]; norm_num
  · unfold modeNorm; rw [hrNoise]; dsimp only [η, lam, s]
    have hcap_n : (1 / 2 : ℝ) * (1 - (1 - (1 / 16 : ℝ) * 1 * 2 ^ 2) ^ 30) ≤ 1 / 2 := by
      have : 0 ≤ (1 - (1 / 16 : ℝ) * 1 * 2 ^ 2) ^ 30 := pow_nonneg (by norm_num) 30
      linarith
    have hlo_iso : (1 / 2 : ℝ) < 1 * (1 - (1 - (1 / 16 : ℝ) * 1 * 1 ^ 2) ^ 30) := by
      have : (1 - (1 / 16 : ℝ) * 1 * 1 ^ 2) ^ 30 = (1 - (1 / 16 : ℝ)) ^ 30 := by norm_num
      linarith
    norm_num at hcap_n hlo_iso ⊢
  · unfold modeNorm; rw [hrNoise, hrSig]; dsimp only [η, lam, s]
    have hcap_n : (1 / 2 : ℝ) * (1 - (1 - (1 / 16 : ℝ) * 1 * 2 ^ 2) ^ 30) ≤ 1 / 2 := by
      have : 0 ≤ (1 - (1 / 16 : ℝ) * 1 * 2 ^ 2) ^ 30 := pow_nonneg (by norm_num) 30
      linarith
    have hlo_sig : (1 / 2 : ℝ) < 2 * (1 - (1 - (1 / 16 : ℝ) * 1 * (1 / 2) ^ 2) ^ 30) := by
      have : (1 - (1 / 16 : ℝ) * 1 * (1 / 2) ^ 2) ^ 30 = (1 - (1 / 64 : ℝ)) ^ 30 := by norm_num
      linarith
    norm_num at hcap_n hlo_sig ⊢

end TheoryLab.NNSubRiemannian.D44SpectralFilter
