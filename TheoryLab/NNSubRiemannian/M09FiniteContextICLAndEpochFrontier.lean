import TheoryLab.NNSubRiemannian.M06InContextAndHierarchy
import TheoryLab.NNSubRiemannian.M08MultiEpochAndICLMetaGD

/-!
# M09 (`M06 × M08 × D04 × D05` | Deepens `M-4`, `M-5`):
# Finite-Context `Θ(1/n)` In-Context Learning Scaling Law & Multi-Epoch Marginal Efficiency Collapse

Directly builds on `M06.icl_anisotropic_gaussian_preconditioner` and `M08.effData` /
`M08.dataConstrainedLoss`:

1. **Exact Finite-Context `Θ(1/n)` In-Context Learning Scaling Law (`icl_optimal_risk_exact`,
   `icl_optimal_risk_scaling_and_monotone`, `icl_isotropic_closed_form`)**:
   Under `M06`'s exact anisotropic Gaussian task model (`Σ = diag(lam)`, `Σ_w = diag(tau)`,
   noise `σSq ≥ 0`, `trSW = ∑_k lam_k tau_k`), the exact minimum excess query risk achieved by
   `M06`'s optimal preconditioner `P*(n)` is:
     `R_ICL(n) = ∑_j lam_j * tau_j * (lam_j * tau_j + trSW + σSq) / ((n + 1) * lam_j * tau_j + trSW + σSq)`.
   (Note: corrects the informal draft formula which omitted `tau` and `d` from `trSW`!)
   - Strictly decreasing in prompt length `n` (`1 ≤ n₁ < n₂ → R_ICL(n₂) < R_ICL(n₁)`);
   - Exact **two-sided `Θ(1/n)` scaling law** for ALL `n ≥ 1`:
     `c_lo / n ≤ R_ICL(n) ≤ c_hi / n` with `c_hi = ∑_j (lam_j * tau_j + trSW + σSq)` and
     `c_lo = ∑_j lam_j * tau_j * (lam_j * tau_j + trSW + σSq) / (2 * lam_j * tau_j + trSW + σSq) > 0`;
   - Exact `Tendsto R_ICL atTop (𝓝 0)` and exact isotropic closed form
     `d * lam * tau * ((d + 1) * lam * tau + σSq) / ((n + d + 1) * lam * tau + σSq)`.

2. **Multi-Epoch Marginal Compute-Efficiency Collapse (`dataConstrainedLoss_epoch_efficiency`)**:
   For `M08.dataConstrainedLoss A B a b N D R_d R`:
   - Exact `C¹` epoch derivative:
     `∂_R L = -B * ((b - 1) / a) * (effData D R_d R)^{-(b - 1)/a - 1} * D * exp(-(R - 1)/R_d) < 0`;
   - Exact single-pass fresh-data derivative at `R = 1`:
     `∂_D L(R=1) = -B * ((b - 1) / a) * D^{-(b - 1)/a - 1}`;
   - Exact relative compute efficiency per token `(∂_R L / D) / ∂_D L(R=1) ≤ exp(-(R - 1)/R_d)` for
     ALL `R ≥ 1` (dropping strictly below `exp(-k)` once `R > 1 + k * R_d`, quantifying why repeating
     fixed data past `O(R_d)` epochs hits exponential diminishing returns!).

3. **Concrete Quantitative Witnesses (`icl_epoch_m09_witness`)**:
   - `d = 4` isotropic noiseless ICL (`lam = 1, tau = 1, σSq = 0`): `R_ICL(n) = 20 / (n + 5)`, giving
     `R_ICL(1) = 10/3`, `R_ICL(5) = 2`, `R_ICL(15) = 1`, `R_ICL(95) = 1/5`;
   - Multi-epoch collapse (`R_d = 4`): at `R = 1 + 4 k`, relative epoch efficiency is `≤ exp(-k)`
     (and at `R = 5`, strictly `< 1/2`).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Finite-Context `Θ(1/n)` ICL Scaling Law (`M06 × D05`) -/

section ICLScaling

/-- Closed-form minimum expected query excess risk of `M06`'s optimal 1-step linear-attention
preconditioner `P*(n)` under anisotropic Gaussian covariance `diag(lam)`, `diag(tau)`, noise `σSq`. -/
noncomputable def iclOptRisk {d : ℕ} (lam tau : Fin d → ℝ) (σSq : ℝ) (n : ℕ) : ℝ :=
  let trSW : ℝ := ∑ k : Fin d, lam k * tau k
  ∑ j : Fin d,
    lam j * tau j * (lam j * tau j + trSW + σSq) /
      (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)

/-- **M09 Theorem 1a (Exact Bridge to `M06.iclRisk` at Optimal Preconditioner `P*(n)`)**:
For ANY `d`, ANY positive `lam, tau`, ANY `σSq ≥ 0`, and ANY `n ≥ 1`, evaluating `M06.iclRisk` at
`M06`'s optimal diagonal preconditioner `P*(n)` yields EXACTLY `iclOptRisk lam tau σSq n`! -/
theorem icl_optimal_risk_exact {d : ℕ} (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) {n : ℕ} (hn : 0 < n) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let M : Matrix (Fin d) (Fin d) ℝ :=
      (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
        ((trSW + σSq) / (n : ℝ)) • SigmaM
    let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
    let pStar : Fin d → ℝ := fun j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    iclRisk SigmaM SigmaW M C (Matrix.diagonal pStar) = iclOptRisk lam tau σSq n := by
  intro SigmaM SigmaW trSW M C pStar
  have htr_nn : 0 ≤ trSW := Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (htau k).le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_pos : ∀ j : Fin d, 0 < ((n : ℝ) + 1) * lam j * tau j + trSW + σSq := fun j => by
    have := mul_pos (hlam j) (htau j); nlinarith
  have hM_eq : M = Matrix.diagonal (fun j =>
      (((n : ℝ) + 1) / (n : ℝ)) * (lam j * tau j * lam j) +
      ((trSW + σSq) / (n : ℝ)) * lam j) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [M, SigmaM, SigmaW, Matrix.diagonal_mul_diagonal]
    · simp [M, SigmaM, SigmaW, hij, Matrix.diagonal_mul_diagonal]
  have hC_eq : C = Matrix.diagonal (fun j => lam j * tau j) := by
    simp [C, SigmaM, SigmaW, Matrix.diagonal_mul_diagonal]
  have hPM_eq_C : Matrix.diagonal pStar * M = C := by
    rw [hM_eq, hC_eq, Matrix.diagonal_mul_diagonal]
    congr 1; ext j
    have hd := (hden_pos j).ne'
    dsimp only [pStar]
    have hfac : (((n : ℝ) + 1) / (n : ℝ)) * (lam j * tau j * lam j) +
        ((trSW + σSq) / (n : ℝ)) * lam j =
        (((n : ℝ) + 1) * lam j * tau j + trSW + σSq) * (lam j / (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    rw [hfac, div_mul_eq_mul_div, mul_assoc, div_eq_iff hd]
    field_simp [hn_pos.ne']
  unfold iclRisk iclOptRisk
  rw [hPM_eq_C, Matrix.diagonal_transpose pStar, hC_eq, Matrix.diagonal_transpose]
  have hsub1 : Matrix.diagonal (fun j => lam j * tau j) * Matrix.diagonal pStar -
      Matrix.diagonal pStar * Matrix.diagonal (fun j => lam j * tau j) = 0 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have : (fun j => lam j * tau j * pStar j) = (fun j => pStar j * (lam j * tau j)) := by
      ext j; ring
    rw [this, sub_self]
  rw [hsub1, zero_sub, add_comm]
  have hinner : Matrix.diagonal tau +
      -(Matrix.diagonal (fun j => lam j * tau j) * Matrix.diagonal pStar) =
      Matrix.diagonal (fun j => tau j - lam j * tau j * pStar j) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sub_eq_add_neg]
    · simp [hij]
  rw [show Matrix.diagonal tau +
      -(Matrix.diagonal (fun j => lam j * tau j) * Matrix.diagonal pStar) =
      Matrix.diagonal (fun j => tau j - lam j * tau j * pStar j) from hinner]
  rw [show SigmaM = Matrix.diagonal lam from rfl, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := (hden_pos j).ne'
  dsimp only [pStar, trSW] at hd ⊢
  generalize ∑ k : Fin d, lam k * tau k = S at hd ⊢
  rw [mul_sub, sub_eq_iff_eq_add,
    show lam j * (lam j * tau j * ((n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + S + σSq))) =
      lam j ^ 2 * tau j ^ 2 * (n : ℝ) / (((n : ℝ) + 1) * lam j * tau j + S + σSq) by ring,
    ← add_div, eq_div_iff hd]
  ring

/-- **M09 Theorem 1b (Strict Monotonicity, Two-Sided `Θ(1/n)` Scaling Law & Isotropic Form)**:
For ANY `d ≥ 1`, positive `lam, tau`, and `σSq ≥ 0`:
1. `0 < iclOptRisk lam tau σSq n` for all `n`;
2. Strict decrease: `n₁ < n₂ → iclOptRisk lam tau σSq n₂ < iclOptRisk lam tau σSq n₁`;
3. Two-sided `Θ(1/n)` scaling for ALL `n ≥ 1`: `c_lo / n ≤ R_ICL(n) ≤ c_hi / n` with `0 < c_lo`;
4. Exact limit `Tendsto (iclOptRisk lam tau σSq) atTop (𝓝 0)`. -/
theorem icl_optimal_risk_scaling_and_monotone {d : ℕ} (hd : 0 < d)
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let c_lo : ℝ := ∑ j : Fin d,
      lam j * tau j * (lam j * tau j + trSW + σSq) / (2 * lam j * tau j + trSW + σSq)
    let c_hi : ℝ := ∑ j : Fin d, (lam j * tau j + trSW + σSq)
    0 < c_lo ∧
    (∀ n : ℕ, 0 < iclOptRisk lam tau σSq n) ∧
    (∀ n₁ n₂ : ℕ, n₁ < n₂ → iclOptRisk lam tau σSq n₂ < iclOptRisk lam tau σSq n₁) ∧
    (∀ n : ℕ, 1 ≤ n → c_lo / (n : ℝ) ≤ iclOptRisk lam tau σSq n ∧
      iclOptRisk lam tau σSq n ≤ c_hi / (n : ℝ)) ∧
    Tendsto (iclOptRisk lam tau σSq) atTop (𝓝 0) := by
  intro trSW c_lo c_hi
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have htr_nn : 0 ≤ trSW := Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (htau k).le
  have hterm_pos : ∀ j : Fin d, 0 < lam j * tau j := fun j => mul_pos (hlam j) (htau j)
  have hclo_pos : 0 < c_lo :=
    Finset.sum_pos (fun j _ => by
      have hp := hterm_pos j
      exact div_pos (mul_pos hp (by linarith)) (by linarith)) Finset.univ_nonempty
  have hpos : ∀ n : ℕ, 0 < iclOptRisk lam tau σSq n := fun n =>
    Finset.sum_pos (fun j _ => by
      have hp := hterm_pos j
      exact div_pos (mul_pos hp (by linarith)) (by nlinarith)) Finset.univ_nonempty
  have hanti : ∀ n₁ n₂ : ℕ, n₁ < n₂ →
      iclOptRisk lam tau σSq n₂ < iclOptRisk lam tau σSq n₁ := fun n₁ n₂ hlt => by
    unfold iclOptRisk
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
    have hp := hterm_pos j
    have hn_lt : (n₁ : ℝ) < (n₂ : ℝ) := Nat.cast_lt.mpr hlt
    exact div_lt_div_of_pos_left (mul_pos hp (by linarith)) (by nlinarith) (by nlinarith)
  have hbounds : ∀ n : ℕ, 1 ≤ n → c_lo / (n : ℝ) ≤ iclOptRisk lam tau σSq n ∧
      iclOptRisk lam tau σSq n ≤ c_hi / (n : ℝ) := fun n hn => by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    constructor
    · dsimp only [c_lo]; unfold iclOptRisk
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := hterm_pos j
      have hd1 : 0 < (2 * lam j * tau j + trSW + σSq) * (n : ℝ) := mul_pos (by linarith) hn_pos
      have hd2 : 0 < ((n : ℝ) + 1) * lam j * tau j + trSW + σSq := by nlinarith
      rw [div_div]
      change lam j * tau j * (lam j * tau j + trSW + σSq) /
          ((2 * lam j * tau j + trSW + σSq) * (n : ℝ)) ≤
        lam j * tau j * (lam j * tau j + trSW + σSq) /
          (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
      rw [div_le_div_iff₀ hd1 hd2]
      have hnum_nn : 0 ≤ lam j * tau j * (lam j * tau j + trSW + σSq) :=
        mul_nonneg hp.le (by linarith)
      have hden_le : ((n : ℝ) + 1) * lam j * tau j + trSW + σSq ≤
          (2 * lam j * tau j + trSW + σSq) * (n : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_left hden_le hnum_nn
    · dsimp only [c_hi]; unfold iclOptRisk
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := hterm_pos j
      have hd2 : 0 < ((n : ℝ) + 1) * lam j * tau j + trSW + σSq := by nlinarith
      rw [div_le_div_iff₀ hd2 hn_pos]
      nlinarith
  have hlim : Tendsto (iclOptRisk lam tau σSq) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (hpos n).le)
      ((Filter.eventually_ge_atTop 1).mono fun n hn => (hbounds n hn).2) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c_hi
  exact ⟨hclo_pos, hpos, hanti, hbounds, hlim⟩

/-- Exact closed-form isotropic ICL excess risk:
`d * λ * τ * ((d + 1) * λ * τ + σ²) / ((n + d + 1) * λ * τ + σ²)`. -/
theorem icl_isotropic_closed_form {d : ℕ} (lam tau σSq : ℝ) (n : ℕ) :
    iclOptRisk (fun _ : Fin d => lam) (fun _ : Fin d => tau) σSq n =
      (d : ℝ) * lam * tau * (((d : ℝ) + 1) * lam * tau + σSq) /
        (((n : ℝ) + (d : ℝ) + 1) * lam * tau + σSq) := by
  unfold iclOptRisk
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ICLScaling

/-! ### 2. Multi-Epoch Marginal Compute-Efficiency Collapse (`M04 × M08`) -/

section EpochFrontier

/-- **M09 Theorem 2 (Exact Epoch Derivative & Exponential Marginal-Efficiency Collapse)**:
For `M08.dataConstrainedLoss A B a b N D R_d R` (`A, B, a, D, R_d > 0`, `b > 1`):
1. Exact derivative in epochs `R` at any `R ≥ 1`:
   `HasDerivAt (dataConstrainedLoss A B a b N D R_d) (-B * ((b - 1)/a) * (effData D R_d R)^{-(b-1)/a - 1} * D * exp(-(R - 1)/R_d)) R`;
2. Exact single-pass fresh-data derivative at `R = 1`:
   `HasDerivAt (fun D' => dataConstrainedLoss A B a b N D' R_d 1) (-B * ((b - 1)/a) * D^{-(b-1)/a - 1}) D`;
3. Exact relative compute-efficiency bound for ALL `R ≥ 1`:
   the loss saved per additional token of epoch repetition `|∂_R L| / D` divided by the loss saved
   per additional fresh token `|∂_D L(R=1)|` is **at most `exp(-(R - 1)/R_d)`** (and strictly less
   for all `R > 1`), collapsing exponentially past `O(R_d)` epochs! -/
theorem dataConstrainedLoss_epoch_efficiency {A B a b N D R_d : ℝ}
    (_hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b)
    (_hN : 0 < N) (hD : 0 < D) (hRd : 0 < R_d) :
    let α : ℝ := (b - 1) / a
    let dLdD1 : ℝ := B * α * D ^ (-α - 1)
    (∀ R : ℝ, 1 ≤ R →
      let dLdR : ℝ := B * α * (effData D R_d R) ^ (-α - 1) * (D * Real.exp (-(R - 1) / R_d))
      HasDerivAt (dataConstrainedLoss A B a b N D R_d) (-dLdR) R ∧
      (dLdR / D) / dLdD1 ≤ Real.exp (-(R - 1) / R_d) ∧
      (1 < R → (dLdR / D) / dLdD1 < Real.exp (-(R - 1) / R_d))) ∧
    HasDerivAt (fun D' => dataConstrainedLoss A B a b N D' R_d 1) (-dLdD1) D := by
  intro α dLdD1
  have hα_pos : 0 < α := div_pos (by linarith) ha
  have hprops := multiEpoch_effData_properties hD hRd
  have hD_deriv : HasDerivAt (fun D' => dataConstrainedLoss A B a b N D' R_d 1) (-dLdD1) D := by
    have heq : (fun D' => dataConstrainedLoss A B a b N D' R_d 1) =
        fun D' => A * N ^ (-(b - 1)) + B * D' ^ (-α) := by
      ext D'; unfold dataConstrainedLoss effData; simp only [sub_self, neg_zero, zero_div,
        Real.exp_zero, mul_zero, add_zero]; congr 3; dsimp only [α]; ring
    rw [heq]
    have hp := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl hD.ne')).const_mul B
    refine ((hasDerivAt_const D (A * N ^ (-(b - 1)))).add hp).congr_deriv ?_
    dsimp only [dLdD1]; ring
  refine ⟨fun R hR => ?_, hD_deriv⟩
  intro dLdR
  have heff_lo : D ≤ effData D R_d R := (hprops.2.2.2.1 R hR).1
  have heff_pos : 0 < effData D R_d R := lt_of_lt_of_le hD heff_lo
  have hR_deriv : HasDerivAt (dataConstrainedLoss A B a b N D R_d) (-dLdR) R := by
    have heq : dataConstrainedLoss A B a b N D R_d =
        fun r => A * N ^ (-(b - 1)) + B * (effData D R_d r) ^ (-α) := by
      ext r; unfold dataConstrainedLoss; congr 3; ring
    rw [heq]
    have hcomp := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl heff_pos.ne')).comp R
      (hprops.2.2.1 R)
    refine ((hasDerivAt_const R (A * N ^ (-(b - 1)))).add (hcomp.const_mul B)).congr_deriv ?_
    dsimp only [dLdR]; ring
  have hratio_eq : (dLdR / D) / dLdD1 =
      (effData D R_d R / D) ^ (-α - 1) * Real.exp (-(R - 1) / R_d) := by
    dsimp only [dLdR, dLdD1]
    have hBα : B * α ≠ 0 := (mul_pos hB hα_pos).ne'
    have hDpow : D ^ (-α - 1) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
    rw [Real.div_rpow heff_pos.le hD.le]
    field_simp [hBα, hD.ne', hDpow]
  have hratio_le : (dLdR / D) / dLdD1 ≤ Real.exp (-(R - 1) / R_d) := by
    rw [hratio_eq]
    have hbase : 1 ≤ effData D R_d R / D := (one_le_div hD).mpr heff_lo
    have hpow_le : (effData D R_d R / D) ^ (-α - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    nlinarith [Real.exp_pos (-(R - 1) / R_d)]
  have hratio_lt : 1 < R → (dLdR / D) / dLdD1 < Real.exp (-(R - 1) / R_d) := fun hR1 => by
    rw [hratio_eq]
    have hneg_lt : -(R - 1) / R_d < 0 := div_neg_of_neg_of_pos (by linarith) hRd
    have hexp_lt : Real.exp (-(R - 1) / R_d) < 1 := Real.exp_lt_one_iff.mpr hneg_lt
    have heff_gt : D < effData D R_d R := by
      unfold effData; nlinarith [mul_pos hRd hD]
    have hbase_gt : 1 < effData D R_d R / D := (one_lt_div hD).mpr heff_gt
    have hpow_lt : (effData D R_d R / D) ^ (-α - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hbase_gt (by linarith)
    nlinarith [Real.exp_pos (-(R - 1) / R_d)]
  exact ⟨hR_deriv, hratio_le, hratio_lt⟩

end EpochFrontier

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **M09 Concrete Witnesses**:
1. `d = 4` isotropic noiseless ICL (`lam = 1, tau = 1, σSq = 0`):
   `R_ICL(1) = 10/3`, `R_ICL(5) = 2`, `R_ICL(15) = 1`, `R_ICL(95) = 1/5`;
2. Multi-epoch collapse (`A = B = 1, a = 1, b = 2, N = D = 100, R_d = 4, R = 5`):
   marginal epoch-efficiency ratio is strictly `< exp(-1) < 1/2`! -/
theorem icl_epoch_m09_witness :
    (iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 1 = 10 / 3 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 5 = 2 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 15 = 1 ∧
     iclOptRisk (fun _ : Fin 4 => (1 : ℝ)) (fun _ : Fin 4 => (1 : ℝ)) 0 95 = 1 / 5) ∧
    (let α := ((2 : ℝ) - 1) / 1
     let dLdR := 1 * α * (effData 100 4 5) ^ (-α - 1) * (100 * Real.exp (-(5 - 1) / 4))
     let dLdD1 := 1 * α * (100 : ℝ) ^ (-α - 1)
     (dLdR / 100) / dLdD1 < 1 / 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [icl_isotropic_closed_form]; norm_num
  · rw [icl_isotropic_closed_form]; norm_num
  · rw [icl_isotropic_closed_form]; norm_num
  · rw [icl_isotropic_closed_form]; norm_num
  · have h := (dataConstrainedLoss_epoch_efficiency (A := 1) (B := 1) (a := 1) (b := 2)
      (N := 100) (D := 100) (R_d := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).1 5 (by norm_num)
    have hlt := h.2.2 (by norm_num)
    have hexp_lt : Real.exp (-(5 - 1 : ℝ) / 4) < 1 / 2 := by
      have : -(5 - 1 : ℝ) / 4 = -1 := by norm_num
      rw [this, Real.exp_neg]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h2 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) he
      simpa [one_div] using h2
    exact lt_trans hlt hexp_lt

end TheoryLab.NNSubRiemannian
