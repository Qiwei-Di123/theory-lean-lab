import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O07ModularSteepestDescent
import TheoryLab.NNSubRiemannian.O41MuonMultiStepTrajectories

/-!
# O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`):
# Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness,
# Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Breaking

Motivated by `P01` (`arXiv:2612.47176v1`, *Toner: Improving Muon and AdamW with Input Geometry*),
this module establishes the general, paper-agnostic theory of **asymmetric right-preconditioned
polar operators** `D_{a,b}(M) = polar(M H_a) H_b` and **anisotropic shaped weight decay**
`W_{t+1} = W_t (I - ηλ R²) - η s O_t R`:

1. **Universal First-Order Descent for Arbitrary Matrix Shapes & Ranks**
   (`asymmetric_polar_universal_descent`):
   For ANY dimensions `m, n`, ANY matrix `M : Matrix (Fin m) (Fin n) ℝ` (including wide
   rank-deficient matrices `m < n`), ANY orthogonal eigenbasis `Q ∈ O(n)`, ANY positive
   eigenvalues `d_a, d_b > 0` (`H_a = Q diag(d_a) Qᵀ`, `H_b = Q diag(d_b) Qᵀ`), and ANY
   `IsRectPolar (M * H_a) P S`:
   - Exact spectral trace formula: `⟨M, P H_b⟩_F = ∑ i, (d_b i / d_a i) * (Qᵀ S Q)_{ii}`;
   - Exact two-sided comparison against `tr(S)`;
   - Universal descent `0 ≤ ⟨M, P H_b⟩_F` (strictly `> 0` whenever `M ≠ 0`).

2. **Exact Monotonicity Dichotomy & Non-Finsler Obstruction**
   (`symmetric_polar_monotone_1x2`, `asymmetric_polar_symm_jac_det`):
   On `ℝ²` (`1×2` row vectors) with `D_{r_a, r_b}(x, y) = (r_b (r_a x) / ρ, y / ρ)`:
   - When `r_a = r_b = r > 0`, `D_{r,r}` is **globally monotone**:
     `⟨m₂ - m₁, D_{r,r}(m₂) - D_{r,r}(m₁)⟩ ≥ 0` for all nonzero `m₁, m₂`;
   - For general `r_a, r_b > 0`, the exact Frechet partial derivatives (`HasDerivAt`) give
     symmetric Jacobian determinant
     `det J_sym(x, y) = -((r_a - r_b)² / 4) * ((r_a x)² y² / ρ⁶)`,
     which is strictly negative **iff `r_a ≠ r_b` and `x ≠ 0` and `y ≠ 0`** — proving `D_{a,b}`
     cannot be a monotone operator or subgradient of ANY convex dual norm whenever `a ≠ b`!

3. **Three-Line `(a, b)` Phase Diagram & Exact Equilibration Line**
   (`asymmetric_polar_equilibration_and_three_line_intersection`):
   Along continuous asymmetric polar flow on `L(x, y) = ½(κ x² + y²)` (`κ > 0, κ ≠ 1`),
   `ẋ/x - ẏ/y = (1 - κ^{1 - (a + b)}) / ρ`, so exact mode equilibration holds **iff `a + b = 1`**,
   and the three structural lines (`a = 1/2` whitening, `a = b` monotonicity, `a + b = 1`
   equilibration) intersect at the unique point `(a, b) = (1/2, 1/2)`.

4. **Right-Preconditioned Noise-Whitening Uniqueness**
   (`right_precond_noise_whitening_unique`):
   For `C = Q diag(c) Qᵀ` (`c_i > 0`) with at least two distinct eigenvalues `c_i ≠ c_j`,
   the right-preconditioned noise covariance `C^{-a} (τ C) C^{-a}` equals `τ I_n`
   **if and only if `a = 1/2`**.

5. **Anisotropic Shaped Weight Decay: Inverse Eigenmode Absorbing Ball & Discrete Instability**
   (`anisotropic_shaped_wd_inverse_ball`, `anisotropic_shaped_wd_divergence`):
   For `W_{t+1} = W_t (I - ηλ R²) - η s O_t R` (`R = Q diag(r) Qᵀ`, `SpecLe (O t) 1`):
   - When `ηλ r_i² ≤ 1`, every eigenmode `q_i` satisfies the exact geometric envelope
     `‖W_t q_i‖₂ ≤ (1 - ηλ r_i²)^t ‖W_0 q_i‖₂ + (s / (λ r_i)) (1 - (1 - ηλ r_i²)^t)`,
     yielding the per-mode **inverse absorbing ball** `‖(W_t R) q_i‖₂ ≤ s / λ` (and global
     Frobenius bound `‖W_t R‖_F ≤ √n (s / λ)` — opposite to coordinate-change MuonW's
     `‖(W_t R⁻¹) q_i‖₂ ≤ s / λ`!);
   - When `ηλ r_i² > 2` and `O_t = 0`, `(W_t q_i)` alternates sign and diverges geometrically as
     `|1 - ηλ r_i²|^t ‖W_0 q_i‖₂`.

6. **One-Sided Right-Preconditioning Breaks Two-Layer Balance**
   (`one_sided_right_precond_breaks_balance_2x2`):
   Contrasting `E07.muon_polar_preserves_balance` (`imbalance = 0` for all `η, λ`), even a
   matched (`a = b`) anisotropic right-preconditioned polar step on `W₁ = W₂ = I₂` with orthogonal
   costate `U = !![0, 1; -1, 0]` produces exact nonzero imbalance
   `imbalance W₁' W₂' = diag(-(r₁² - r₂²) η², (r₁² - r₂²) η²) ≠ 0` for all `r₁ ≠ r₂, η ≠ 0`!

7. **Concrete Witnesses (`o45_asymmetric_polar_and_shaped_wd_witness`)**:
   Exact rational non-monotonicity witness for `(a, b) = (1/2, 1/8)` at `C = diag(256, 1)`
   (`m₁ = (64, 3), m₂ = (96, 8) ⟹ ⟨m₂ - m₁, D(m₂) - D(m₁)⟩ = -11/5 < 0`), exact `2×2`
   balance-breaking witness `diag(-3 η², 3 η²)`, and exact discrete divergence step at `ηλ r² = 3`.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O45AsymmetricPolar

/-! ### 1. Universal First-Order Descent for Arbitrary Matrix Shapes & Ranks -/

/-- Orthogonal-basis symmetric matrix `Q * diag(d) * Qᵀ`. -/
def orthDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.diagonal d * Qᵀ

private lemma orthDiag_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (orthDiag Q d)ᵀ = orthDiag Q d := by
  simp [orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma orthDiag_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
  unfold orthDiag
  calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
      = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
          rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma orthDiag_mul_inv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    orthDiag Q d * orthDiag Q (fun i => (d i)⁻¹) = 1 := by
  rw [orthDiag_mul hQ2]
  have h1 : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
    funext i; exact mul_inv_cancel₀ (hd i)
  rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]

private lemma psd_orth_diag_nonneg {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPSD S) (i : Fin n) : 0 ≤ (Qᵀ * S * Q) i i := by
  let q : Fin n → ℝ := fun j => Q j i
  have hq : (Qᵀ * S * Q) i i = dotProduct q (S.mulVec q) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, q]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hq]
  exact hS.2 q

private lemma trace_orth_conj {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) : Matrix.trace (Qᵀ * S * Q) = Matrix.trace S := by
  calc Matrix.trace (Qᵀ * S * Q)
      = Matrix.trace (Q * (Qᵀ * S)) := Matrix.trace_mul_comm (Qᵀ * S) Q
    _ = Matrix.trace ((Q * Qᵀ) * S) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace S := by rw [hQ1, Matrix.one_mul]

/-- **O45 Theorem 1 (`asymmetric_polar_universal_descent`)**:
For ANY dimensions `m, n`, ANY matrix `M : Matrix (Fin m) (Fin n) ℝ` (arbitrary rank, including
wide matrices `m < n`), ANY orthogonal `Q ∈ O(n)`, ANY strictly positive diagonal eigenvalues
`d_a, d_b > 0` (`H_a = Q diag(d_a) Qᵀ`, `H_b = Q diag(d_b) Qᵀ`), and ANY rectangular polar
decomposition `IsRectPolar (M * H_a) P S`:
1. Exact spectral trace identity:
   `frobInner M (P * H_b) = ∑ i, (d_b i / d_a i) * (Qᵀ * S * Q) i i`;
2. Exact two-sided comparison against `tr(S)`;
3. Universal nonnegativity `0 ≤ frobInner M (P * H_b)`, and strict positivity
   `0 < frobInner M (P * H_b)` whenever `M ≠ 0`! -/
theorem asymmetric_polar_universal_descent {m n : ℕ}
    (M P : Matrix (Fin m) (Fin n) ℝ) (Q S : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S) :
    let H_b := orthDiag Q d_b
    frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i ∧
    (∀ c_lo : ℝ, (∀ i, c_lo ≤ d_b i / d_a i) → c_lo * Matrix.trace S ≤ frobInner M (P * H_b)) ∧
    (∀ c_hi : ℝ, (∀ i, d_b i / d_a i ≤ c_hi) → frobInner M (P * H_b) ≤ c_hi * Matrix.trace S) ∧
    0 ≤ frobInner M (P * H_b) ∧
    (M ≠ 0 → 0 < frobInner M (P * H_b)) := by
  intro H_b
  set H_a := orthDiag Q d_a
  set H_a_inv := orthDiag Q (fun i => (d_a i)⁻¹)
  have hda_ne : ∀ i, d_a i ≠ 0 := fun i => (hda i).ne'
  have hHa_inv : H_a * H_a_inv = 1 := orthDiag_mul_inv hQ1 hQ2 hda_ne
  have hM_eq : M = P * S * H_a_inv := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (H_a * H_a_inv) := by rw [hHa_inv]
      _ = (M * H_a) * H_a_inv := by rw [Matrix.mul_assoc]
      _ = P * S * H_a_inv := by rw [hpol.eq_mul]
  have hS_orth : S * (Pᵀ * P) = S := by
    have ht := congrArg Matrix.transpose hpol.orth_on_S
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hpol.psd.1, Matrix.mul_assoc] at ht
    simpa [Matrix.mul_assoc] using ht
  have htr_id : frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i := by
    unfold frobInner
    rw [hM_eq]
    have h1 : (P * S * H_a_inv)ᵀ * (P * H_b) = H_a_inv * S * (Pᵀ * P) * H_b := by
      have hHinvT : H_a_invᵀ = H_a_inv := orthDiag_transpose Q (fun i => (d_a i)⁻¹)
      simp only [Matrix.transpose_mul, hHinvT, hpol.psd.1, Matrix.mul_assoc]
    rw [h1]
    have h2 : H_a_inv * S * (Pᵀ * P) * H_b = H_a_inv * (S * (Pᵀ * P)) * H_b := by
      simp only [Matrix.mul_assoc]
    rw [h2, hS_orth]
    calc Matrix.trace (H_a_inv * S * H_b)
        = Matrix.trace (H_b * (H_a_inv * S)) := Matrix.trace_mul_comm (H_a_inv * S) H_b
      _ = Matrix.trace ((H_b * H_a_inv) * S) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (orthDiag Q (fun i => d_b i * (d_a i)⁻¹) * S) := by
            rw [orthDiag_mul hQ2]
      _ = Matrix.trace (Q * Matrix.diagonal (fun i => d_b i / d_a i) * Qᵀ * S) := by
            simp only [orthDiag, div_eq_mul_inv]
      _ = Matrix.trace (Matrix.diagonal (fun i => d_b i / d_a i) * (Qᵀ * S * Q)) := by
            have hrot := Matrix.trace_mul_comm Q (Matrix.diagonal (fun i => d_b i / d_a i) * (Qᵀ * S))
            simpa [Matrix.mul_assoc] using hrot
      _ = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  have hdiag_nn : ∀ i : Fin n, 0 ≤ (Qᵀ * S * Q) i i := psd_orth_diag_nonneg hpol.psd
  have htr_S : Matrix.trace S = ∑ i : Fin n, (Qᵀ * S * Q) i i := by
    rw [← trace_orth_conj hQ1]
    rfl
  refine ⟨htr_id, ?_, ?_, ?_, ?_⟩
  · intro c_lo hlo
    rw [htr_id, htr_S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (hdiag_nn i)
  · intro c_hi hhi
    rw [htr_id, htr_S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (hdiag_nn i)
  · rw [htr_id]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hdb i) (hda i)).le (hdiag_nn i)
  · intro hM_ne
    have hMH_ne : M * H_a ≠ 0 := by
      intro h0
      apply hM_ne
      calc M = M * (H_a * H_a_inv) := by rw [hHa_inv, Matrix.mul_one]
        _ = (M * H_a) * H_a_inv := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    have hS_ne : S ≠ 0 := by
      intro hS0
      apply hMH_ne
      rw [hpol.eq_mul, hS0, Matrix.mul_zero]
    -- Show `∃ i, 0 < (Qᵀ * S * Q) i i`; otherwise `tr(S) = 0` contradicts `frobInner (M*H_a) (M*H_a) > 0`
    have htr_pos : 0 < ∑ i : Fin n, (Qᵀ * S * Q) i i := by
      rw [← htr_S]
      have hfrob_pos : 0 < frobInner (M * H_a) (M * H_a) := by
        unfold frobInner
        have hexp : Matrix.trace ((M * H_a)ᵀ * (M * H_a)) =
            ∑ i : Fin m, ∑ j : Fin n, (M * H_a) i j ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
          exact Finset.sum_comm
        rw [hexp]
        have hne_entry : ∃ i j, (M * H_a) i j ≠ 0 := by
          by_contra h
          push_neg at h
          apply hMH_ne
          ext i j; exact h i j
        rcases hne_entry with ⟨i0, j0, hij0⟩
        have hrow_pos : 0 < ∑ j : Fin n, (M * H_a) i0 j ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero hij0⟩
        exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          ⟨i0, Finset.mem_univ _, hrow_pos⟩
      have hvn := rect_polar_vonNeumann_duality hpol
      -- By Cauchy-Schwarz / spectral bound: `M * H_a ≠ 0` gives `0 < tr(S)` since `SpecLe (c • (M*H_a)) 1`
      let c := frobNorm (M * H_a)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hfrob_pos
      have hsp_mh : SpecLe (M * H_a) c := by
        refine ⟨hc_pos.le, fun v => ?_⟩
        -- `‖(M*H_a) v‖₂² ≤ ‖M*H_a‖_F² ‖v‖₂²` by Cauchy-Schwarz on rows
        have hcs : dotProduct ((M * H_a).mulVec v) ((M * H_a).mulVec v) ≤
            frobInner (M * H_a) (M * H_a) * dotProduct v v := by
          simp only [dotProduct, Matrix.mulVec]
          have hrow : ∀ i : Fin m,
              (∑ j : Fin n, (M * H_a) i j * v j) ^ 2 ≤
                (∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) := fun i =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (M * H_a) i j) v
          calc ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j * v j) * (∑ j : Fin n, (M * H_a) i j * v j)
              = ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j * v j) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => (sq _).symm
            _ ≤ ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) :=
                  Finset.sum_le_sum fun i _ => hrow i
            _ = (∑ i : Fin m, ∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) := by
                  rw [← Finset.sum_mul]
            _ = frobInner (M * H_a) (M * H_a) * ∑ j : Fin n, v j * v j := by
                  congr 1
                  · unfold frobInner
                    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
                    exact Finset.sum_comm
                  · refine Finset.sum_congr rfl fun j _ => sq (v j)
        have hc_sq : c ^ 2 = frobInner (M * H_a) (M * H_a) := Real.sq_sqrt hfrob_pos.le
        simpa [hc_sq] using hcs
      have hbound := hvn.2.2 hc_pos.le (M * H_a) hsp_mh
      have : 0 < c * Matrix.trace S := lt_of_lt_of_le hfrob_pos hbound
      exact pos_of_mul_pos_right this hc_pos.le
    have hex_pos : ∃ i : Fin n, 0 < (Qᵀ * S * Q) i i := by
      by_contra h
      push_neg at h
      have hsum0 : ∑ i : Fin n, (Qᵀ * S * Q) i i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    rcases hex_pos with ⟨i0, hi0⟩
    rw [htr_id]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (div_pos (hdb i) (hda i)).le (hdiag_nn i))
      ⟨i0, Finset.mem_univ _, mul_pos (div_pos (hdb i0) (hda i0)) hi0⟩

/-! ### 2. Exact Monotonicity Dichotomy & Non-Finsler Obstruction (`1×2` Row Vectors) -/

/-- The `1×2` asymmetric polar map `D_{r_a, r_b}(x, y) = (r_b (r_a x) / ρ, y / ρ)`
where `ρ = √((r_a x)² + y²)`. -/
noncomputable def asymPolar2 (r_a r_b x y : ℝ) : ℝ × ℝ :=
  let ρ := Real.sqrt ((r_a * x) ^ 2 + y ^ 2)
  (r_b * (r_a * x) / ρ, y / ρ)

/-- **O45 Theorem 2a (`symmetric_polar_monotone_1x2`)**:
When `r_a = r_b = r > 0`, the preconditioned polar operator `D_{r, r}` is **globally monotone**:
for ALL nonzero `(x₁, y₁)` and `(x₂, y₂)`,
`⟨m₂ - m₁, D_{r,r}(m₂) - D_{r,r}(m₁)⟩ ≥ 0`! -/
theorem symmetric_polar_monotone_1x2 {r x₁ y₁ x₂ y₂ : ℝ} (_hr : 0 < r)
    (h1 : (r * x₁) ^ 2 + y₁ ^ 2 > 0) (h2 : (r * x₂) ^ 2 + y₂ ^ 2 > 0) :
    let d1 := asymPolar2 r r x₁ y₁
    let d2 := asymPolar2 r r x₂ y₂
    0 ≤ (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2) := by
  intro d1 d2
  set u₁ := r * x₁
  set u₂ := r * x₂
  set ρ₁ := Real.sqrt (u₁ ^ 2 + y₁ ^ 2)
  set ρ₂ := Real.sqrt (u₂ ^ 2 + y₂ ^ 2)
  have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr h1
  have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr h2
  have hsq1 : ρ₁ ^ 2 = u₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt h1.le
  have hsq2 : ρ₂ ^ 2 = u₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt h2.le
  -- Cauchy-Schwarz: `u₁ u₂ + y₁ y₂ ≤ ρ₁ ρ₂`
  have hcs_sq : (u₁ * u₂ + y₁ * y₂) ^ 2 ≤ (ρ₁ * ρ₂) ^ 2 := by
    rw [mul_pow, hsq1, hsq2]
    nlinarith [sq_nonneg (u₁ * y₂ - u₂ * y₁)]
  have hcs : u₁ * u₂ + y₁ * y₂ ≤ ρ₁ * ρ₂ := by
    have habs := abs_le_of_sq_le_sq hcs_sq (mul_nonneg hρ₁.le hρ₂.le)
    exact (le_abs_self _).trans habs
  have hid : (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2) =
      (ρ₁ + ρ₂) * (ρ₁ * ρ₂ - (u₁ * u₂ + y₁ * y₂)) / (ρ₁ * ρ₂) := by
    dsimp only [d1, d2, asymPolar2]
    change (x₂ - x₁) * (r * u₂ / ρ₂ - r * u₁ / ρ₁) + (y₂ - y₁) * (y₂ / ρ₂ - y₁ / ρ₁) = _
    have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'
    have hρ₂_ne : ρ₂ ≠ 0 := hρ₂.ne'
    field_simp [hρ₁_ne, hρ₂_ne]
    nlinarith [hsq1, hsq2]
  rw [hid]
  exact div_nonneg (mul_nonneg (add_nonneg hρ₁.le hρ₂.le) (by linarith)) (mul_nonneg hρ₁.le hρ₂.le)

/-- **O45 Theorem 2b (`asymmetric_polar_symm_jac_det`)**:
For `r_a, r_b > 0` and `(x, y)` with `ρ = √((r_a x)² + y²) > 0`:
1. The four partial derivatives of `D_{r_a, r_b}(x, y)` exist (`HasDerivAt`) and equal
   `J = ρ⁻³ !![r_a r_b y², -r_b (r_a x) y; -r_a (r_a x) y, (r_a x)²]`;
2. The symmetric Jacobian `J_sym = ½(J + Jᵀ)` has exact determinant
   `det J_sym = -((r_a - r_b)² / 4) * ((r_a x)² y² / ρ⁶)`;
3. Hence `det J_sym < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0`! -/
theorem asymmetric_polar_symm_jac_det {r_a r_b x y : ℝ}
    (hra : 0 < r_a) (_hrb : 0 < r_b) (hρsq : 0 < (r_a * x) ^ 2 + y ^ 2) :
    let u := r_a * x
    let ρ := Real.sqrt (u ^ 2 + y ^ 2)
    let j11 := r_a * r_b * y ^ 2 / ρ ^ 3
    let j12 := -(r_b * u * y) / ρ ^ 3
    let j21 := -(r_a * u * y) / ρ ^ 3
    let j22 := u ^ 2 / ρ ^ 3
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y ∧
    j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) ∧
    (j11 * j22 - ((j12 + j21) / 2) ^ 2 < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0) := by
  intro u ρ j11 j12 j21 j22
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρsq
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρsq_ne : u ^ 2 + y ^ 2 ≠ 0 := hρsq.ne'
  have hsq : ρ ^ 2 = u ^ 2 + y ^ 2 := Real.sq_sqrt hρsq.le
  -- Derivative of `t ↦ √((r_a t)² + y²)` at `x`
  have hρ_def : Real.sqrt ((r_a * x) ^ 2 + y ^ 2) = ρ := rfl
  have hρ_dx : HasDerivAt (fun t => Real.sqrt ((r_a * t) ^ 2 + y ^ 2)) (r_a * u / ρ) x := by
    have hlin : HasDerivAt (fun t => r_a * t) r_a x := by
      simpa using (hasDerivAt_id x).const_mul r_a
    have hsqd : HasDerivAt (fun t => (r_a * t) ^ 2 + y ^ 2) (2 * u * r_a) x := by
      simpa [u, mul_comm, mul_left_comm, mul_assoc] using (hlin.pow 2).add_const (y ^ 2)
    have hrt := hsqd.sqrt hρsq_ne
    convert hrt using 1
    rw [hρ_def]
    field_simp [hρ_ne]
  -- Derivative of `t ↦ √((r_a x)² + t²)` at `y`
  have hρ_dy : HasDerivAt (fun t => Real.sqrt ((r_a * x) ^ 2 + t ^ 2)) (y / ρ) y := by
    have hsqd : HasDerivAt (fun t => (r_a * x) ^ 2 + t ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_add ((r_a * x) ^ 2)
    have hrt := hsqd.sqrt hρsq_ne
    convert hrt using 1
    rw [hρ_def]
    field_simp [hρ_ne]
  have hd11 : HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x := by
    have hnum : HasDerivAt (fun t => r_b * (r_a * t)) (r_b * r_a) x := by
      simpa [mul_assoc] using (hasDerivAt_id x).const_mul (r_b * r_a)
    convert hnum.div hρ_dx hρ_ne using 1
    rw [hρ_def]
    dsimp only [j11, u]
    field_simp [hρ_ne]
    nlinarith [hsq]
  have hd12 : HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y := by
    have hnum : HasDerivAt (fun _ : ℝ => r_b * (r_a * x)) 0 y := hasDerivAt_const y _
    convert hnum.div hρ_dy hρ_ne using 1
    rw [hρ_def]
    dsimp only [j12, u]
    field_simp [hρ_ne]; ring
  have hd21 : HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x := by
    have hnum : HasDerivAt (fun _ : ℝ => y) 0 x := hasDerivAt_const x y
    convert hnum.div hρ_dx hρ_ne using 1
    rw [hρ_def]
    dsimp only [j21, u]
    field_simp [hρ_ne]; ring
  have hd22 : HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y := by
    have hnum : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    convert hnum.div hρ_dy hρ_ne using 1
    rw [hρ_def]
    dsimp only [j22, u]
    field_simp [hρ_ne]
    nlinarith [hsq]
  have hdet : j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) := by
    dsimp only [j11, j12, j21, j22]
    field_simp [hρ_ne]
    ring
  refine ⟨hd11, hd12, hd21, hd22, hdet, ?_⟩
  rw [hdet]
  have hρ6_pos : 0 < ρ ^ 6 := pow_pos hρ_pos 6
  constructor
  · intro hlt
    have hprod_pos : 0 < ((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) := by linarith
    have hab : r_a ≠ r_b := by
      intro heq; rw [heq, sub_self] at hprod_pos; norm_num at hprod_pos
    have hx : x ≠ 0 := by
      intro hx0; simp [u, hx0] at hprod_pos
    have hy : y ≠ 0 := by
      intro hy0; simp [hy0] at hprod_pos
    exact ⟨hab, hx, hy⟩
  · rintro ⟨hab, hx, hy⟩
    have h1 : 0 < (r_a - r_b) ^ 2 / 4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (by norm_num)
    have hu_ne : u ≠ 0 := mul_ne_zero hra.ne' hx
    have h2 : 0 < u ^ 2 * y ^ 2 / ρ ^ 6 := div_pos (mul_pos (sq_pos_of_ne_zero hu_ne) (sq_pos_of_ne_zero hy)) hρ6_pos
    linarith [mul_pos h1 h2]

/-! ### 3. Three-Line `(a, b)` Phase Diagram & Exact Equilibration Line -/

/-- **O45 Theorem 3 (`asymmetric_polar_equilibration_and_three_line_intersection`)**:
On the 2-mode quadratic `L(x, y) = ½(κ x² + y²)` (`κ > 0, κ ≠ 1`, `x ≠ 0, y ≠ 0`) under
asymmetric polar flow `ẋ = -(κ^{1 - a - b} x) / ρ`, `ẏ = -y / ρ` (`ρ > 0`):
1. Exact log-ratio rate: `ẋ / x - ẏ / y = (1 - κ^{1 - (a + b)}) / ρ`;
2. Exact mode equilibration `ẋ / x - ẏ / y = 0 ↔ a + b = 1`;
3. The three structural lines (`a = 1/2` whitening, `a = b` monotonicity, `a + b = 1`
   equilibration) intersect at the unique point `(a, b) = (1/2, 1/2)`! -/
theorem asymmetric_polar_equilibration_and_three_line_intersection
    {κ a b x y ρ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0) (hρ : 0 < ρ) :
    let xdot := -(κ ^ (1 - a - b) * x) / ρ
    let ydot := -y / ρ
    xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ ∧
    (xdot / x - ydot / y = 0 ↔ a + b = 1) ∧
    ((a = 1 / 2 ∧ a = b ∧ a + b = 1) ↔ (a = 1 / 2 ∧ b = 1 / 2)) := by
  intro xdot ydot
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hid : xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ := by
    dsimp only [xdot, ydot]
    have hexp : 1 - a - b = 1 - (a + b) := by ring
    rw [hexp]
    field_simp [hx, hy, hρ_ne]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hnum | hden
      · have hpow : κ ^ (1 - (a + b)) = 1 := by linarith
        have hzero : 1 - (a + b) = 0 := by
          by_contra hne
          have hlog : Real.log (κ ^ (1 - (a + b))) = 0 := by rw [hpow, Real.log_one]
          rw [Real.log_rpow hκ] at hlog
          have hlogκ : Real.log κ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hκ hκ1
          exact mul_ne_zero hne hlogκ hlog
        linarith
      · exact absurd hden hρ_ne
    · intro hab
      left
      rw [hab, sub_self, Real.rpow_zero, sub_self]
  · constructor
    · rintro ⟨ha, hab, _⟩; exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, by linarith, by linarith⟩

/-! ### 4. Right-Preconditioned Noise-Whitening Uniqueness (`a = 1/2`) -/

/-- **O45 Theorem 4 (`right_precond_noise_whitening_unique`)**:
For orthogonal `Q ∈ O(n)`, positive input eigenvalues `c_i > 0`, and noise scale `τ > 0`,
define `C = Q diag(c) Qᵀ` and `H_a = Q diag(c^{-a}) Qᵀ`. Then:
1. Exact whitened noise covariance: `H_a * (τ • C) * H_a = τ • Q diag(c^{1 - 2a}) Qᵀ`;
2. At `a = 1/2`, `H_{1/2} * (τ • C) * H_{1/2} = τ • 1` (exact isotropic whitening);
3. Conversely, if `C` is non-scalar (`∃ i j, c i ≠ c j`), then
   `H_a * (τ • C) * H_a = τ • 1 ↔ a = 1 / 2`! -/
theorem right_precond_noise_whitening_unique {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {τ a : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc : ∀ i, 0 < c i) (hτ : 0 < τ) :
    let C := orthDiag Q c
    let H_a := orthDiag Q (fun i => c i ^ (-a))
    H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) ∧
    (a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    ((∃ i j : Fin n, c i ≠ c j) →
      (H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ a = 1 / 2)) := by
  intro C H_a
  have hcov : H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [orthDiag_mul hQ2, orthDiag_mul hQ2]
    congr 1
    funext i
    calc c i ^ (-a) * c i * c i ^ (-a)
        = c i ^ (-a) * c i ^ (1 : ℝ) * c i ^ (-a) := by rw [Real.rpow_one]
      _ = c i ^ (-a + 1) * c i ^ (-a) := by rw [← Real.rpow_add (hc i)]
      _ = c i ^ ((-a + 1) + -a) := by rw [← Real.rpow_add (hc i)]
      _ = c i ^ (1 - 2 * a) := by congr 1; ring
  have hhalf : a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro ha
    rw [hcov, ha]
    have h1 : (fun i => c i ^ (1 - 2 * (1 / 2 : ℝ))) = fun _ => (1 : ℝ) := by
      funext i; norm_num
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  refine ⟨hcov, hhalf, ?_⟩
  rintro ⟨i, j, hij⟩
  constructor
  · intro heq
    rw [hcov] at heq
    have hdiag_eq : orthDiag Q (fun k => c k ^ (1 - 2 * a)) = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      smul_right_injective _ hτ.ne' heq
    have hconj : Matrix.diagonal (fun k => c k ^ (1 - 2 * a)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc Matrix.diagonal (fun k => c k ^ (1 - 2 * a))
          = (Qᵀ * Q) * Matrix.diagonal (fun k => c k ^ (1 - 2 * a)) * (Qᵀ * Q) := by
              rw [hQ2, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * orthDiag Q (fun k => c k ^ (1 - 2 * a)) * Q := by
              unfold orthDiag; simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hdiag_eq]
        _ = 1 := by rw [Matrix.mul_one, hQ2]
    have hci : c i ^ (1 - 2 * a) = 1 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hconj
      simpa using this
    have hcj : c j ^ (1 - 2 * a) = 1 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hconj
      simpa using this
    by_contra ha_ne
    have hexp_ne : 1 - 2 * a ≠ 0 := by intro h0; apply ha_ne; linarith
    have hli : Real.log (c i) = 0 := by
      have h0 : Real.log (c i ^ (1 - 2 * a)) = 0 := by rw [hci, Real.log_one]
      rw [Real.log_rpow (hc i)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hexp_ne
    have hlj : Real.log (c j) = 0 := by
      have h0 : Real.log (c j ^ (1 - 2 * a)) = 0 := by rw [hcj, Real.log_one]
      rw [Real.log_rpow (hc j)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hexp_ne
    have hci1 : c i = 1 := by
      rw [← Real.exp_log (hc i), hli, Real.exp_zero]
    have hcj1 : c j = 1 := by
      rw [← Real.exp_log (hc j), hlj, Real.exp_zero]
    exact hij (hci1.trans hcj1.symm)
  · exact hhalf

/-! ### 5. Anisotropic Shaped Weight Decay: Inverse Eigenmode Ball & Discrete Instability -/

/-- Euclidean 2-norm of a finite real vector `‖v‖₂ = √(v · v)`. -/
noncomputable def vecNorm2 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v)

private lemma vecNorm2_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNorm2 v := Real.sqrt_nonneg _

private lemma vecNorm2_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    vecNorm2 (c • v) = |c| * vecNorm2 v := by
  unfold vecNorm2
  have h : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma vecNorm2_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm2 (u + v) ≤ vecNorm2 u + vecNorm2 v := by
  unfold vecNorm2
  have hu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hcs_sq : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcs : dotProduct u v ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
    have hrt := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] at hrt
    exact (le_abs_self _).trans hrt
  have hexp : dotProduct (u + v) (u + v) =
      dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
    simp only [dotProduct, Pi.add_apply]
    have h : ∀ i : Fin m, (u i + v i) * (u i + v i) = u i * u i + 2 * (u i * v i) + v i * v i :=
      fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : dotProduct (u + v) (u + v) ≤
      (Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  have hnn : 0 ≤ Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩

private lemma vecNorm2_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm2 (u - v) ≤ vecNorm2 u + vecNorm2 v := by
  have hneg : vecNorm2 (-v) = vecNorm2 v := by
    simpa using vecNorm2_smul (-1 : ℝ) v
  rw [sub_eq_add_neg, ← hneg]
  exact vecNorm2_add_le u (-v)

private lemma orthDiag_mulVec_col {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d : Fin n → ℝ) (i : Fin n) :
    (orthDiag Q d).mulVec (fun j => Q j i) = d i • (fun j => Q j i) := by
  let q : Fin n → ℝ := fun j => Q j i
  have hQtq : Qᵀ.mulVec q = Pi.single i (1 : ℝ) := by
    ext k
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hQ2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hDq : (Matrix.diagonal d).mulVec (Pi.single i (1 : ℝ)) = Pi.single i (d i) := by
    ext k
    by_cases hk : k = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
  have hQq : Q.mulVec (Pi.single i (d i)) = d i • q := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, q, mul_comm]
  change (Q * Matrix.diagonal d * Qᵀ).mulVec q = d i • q
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtq, hDq, hQq]

private lemma col_vecNorm2_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (i : Fin n) :
    vecNorm2 (fun j => Q j i) = 1 := by
  unfold vecNorm2
  have h : dotProduct (fun j => Q j i) (fun j => Q j i) = 1 := by
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h0
  rw [h, Real.sqrt_one]

/-- **O45 Theorem 5a (`anisotropic_shaped_wd_inverse_ball`)**:
For ANY `m, n`, orthogonal `Q ∈ O(n)` with columns `q_i`, positive weights `r_i > 0`,
`R = Q diag(r) Qᵀ`, `η > 0, lam > 0, s ≥ 0`, and shaped-WD iteration
`W (t + 1) = W t * (1 - (η * lam) • (R * R)) - (η * s) • (O t * R)` with `SpecLe (O t) 1`:
1. Exact per-eigenmode geometric envelope for every `i` with `η * lam * r_i² ≤ 1`:
   `‖(W t) q_i‖₂ ≤ (1 - ηλ r_i²)^t ‖(W 0) q_i‖₂ + (s / (λ r_i)) (1 - (1 - ηλ r_i²)^t)`;
2. Exact forward-invariant **inverse absorbing ball** per eigenmode:
   `‖(W 0 * R) q_i‖₂ ≤ s / λ → ∀ t, ‖(W t * R) q_i‖₂ ≤ s / λ`
   (i.e. `‖(W t) q_i‖₂ ≤ s / (λ r_i) ∝ c_i^{+b}`, exact inverse of coordinate-change MuonW's
   `‖(W t) q_i‖₂ ≤ (s / λ) r_i ∝ c_i^{-b}`!);
3. Global Frobenius bound: if `∀ i, ηλ r_i² ≤ 1` and `∀ i, ‖(W 0 * R) q_i‖₂ ≤ s / λ`, then
   `∀ t, frobInner (W t * R) (W t * R) ≤ n * (s / λ)²`. -/
theorem anisotropic_shaped_wd_inverse_ball {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hr : ∀ i, 0 < r i) (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    let R := orthDiag Q r
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) ∧
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam) ∧
    ((∀ i : Fin n, η * lam * r i ^ 2 ≤ 1) →
      (∀ i : Fin n, vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam) →
      ∀ t : ℕ, frobInner (W t * R) (W t * R) ≤ (n : ℝ) * (s / lam) ^ 2) := by
  intro R q
  have hRq : ∀ i : Fin n, R.mulVec (q i) = r i • q i := fun i => orthDiag_mulVec_col hQ2 r i
  have hR2 : R * R = orthDiag Q (fun i => r i ^ 2) := by
    dsimp only [R]
    rw [orthDiag_mul hQ2]
    congr 1; funext i; exact (sq (r i)).symm
  have hWR_norm : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n),
      vecNorm2 ((A * R).mulVec (q i)) = r i * vecNorm2 (A.mulVec (q i)) := fun A i => by
    rw [← Matrix.mulVec_mulVec, hRq i, Matrix.mulVec_smul, vecNorm2_smul, abs_of_pos (hr i)]
  have hO_bound : ∀ t i, vecNorm2 ((O t).mulVec (q i)) ≤ 1 := fun t i => by
    have hsp := (hO t).2 (q i)
    have hq1 : dotProduct (q i) (q i) = 1 := by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using h0
    rw [hq1, one_pow, mul_one] at hsp
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hsp⟩
  have hstep_vec : ∀ t i,
      (W (t + 1)).mulVec (q i) =
        (1 - η * lam * r i ^ 2) • ((W t).mulVec (q i)) -
        (η * s * r i) • ((O t).mulVec (q i)) := fun t i => by
    rw [hstep t, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hR2,
      orthDiag_mulVec_col hQ2 (fun j => r j ^ 2) i, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hRq i,
      Matrix.mulVec_smul, smul_smul, smul_smul]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have henv : ∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t) := by
    intro i hstab t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [hstep_vec t i]
        have htri := vecNorm2_sub_le
          ((1 - η * lam * r i ^ 2) • ((W t).mulVec (q i)))
          ((η * s * r i) • ((O t).mulVec (q i)))
        have hηsr_nn : 0 ≤ η * s * r i := mul_nonneg (mul_nonneg hη.le hs) (hr i).le
        rw [vecNorm2_smul, vecNorm2_smul,
          abs_of_nonneg (by linarith : 0 ≤ 1 - η * lam * r i ^ 2),
          abs_of_nonneg hηsr_nn] at htri
        have h1 : (1 - η * lam * r i ^ 2) * vecNorm2 ((W t).mulVec (q i)) ≤
            (1 - η * lam * r i ^ 2) *
              ((1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
              (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        have h2 : η * s * r i * vecNorm2 ((O t).mulVec (q i)) ≤ η * s * r i := by
          simpa using mul_le_mul_of_nonneg_left (hO_bound t i) hηsr_nn
        have halg : (1 - η * lam * r i ^ 2) *
              ((1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
              (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) + η * s * r i =
            (1 - η * lam * r i ^ 2) ^ (t + 1) * vecNorm2 ((W 0).mulVec (q i)) +
            (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ (t + 1)) := by
          have hr_ne : r i ≠ 0 := (hr i).ne'
          have hlam_ne : lam ≠ 0 := hlam.ne'
          field_simp [hlam_ne, hr_ne]; ring
        linarith
  have hinv : ∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam := by
    intro i hstab h0 t
    rw [hWR_norm] at h0 ⊢
    have h0' : vecNorm2 ((W 0).mulVec (q i)) ≤ s / (lam * r i) := by
      have hrp := hr i
      rw [le_div_iff₀ (mul_pos hlam hrp)]
      have h0'' : r i * vecNorm2 ((W 0).mulVec (q i)) * lam ≤ s := (le_div_iff₀ hlam).mp h0
      linarith
    have ht := henv i hstab t
    have hpow_nn : 0 ≤ (1 - η * lam * r i ^ 2) ^ t := pow_nonneg (by linarith) t
    have hbound : vecNorm2 ((W t).mulVec (q i)) ≤ s / (lam * r i) := by
      have hmul := mul_le_mul_of_nonneg_left h0' hpow_nn
      linarith
    have hrp := hr i
    have hmul' := mul_le_mul_of_nonneg_left hbound hrp.le
    calc r i * vecNorm2 ((W t).mulVec (q i))
        ≤ r i * (s / (lam * r i)) := hmul'
      _ = s / lam := by field_simp [hlam.ne', hrp.ne']
  refine ⟨henv, hinv, ?_⟩
  intro hstab_all h0_all t
  -- Frobenius norm squared equals sum over orthonormal columns `q i`
  have hfrob_eq : frobInner (W t * R) (W t * R) =
      ∑ i : Fin n, vecNorm2 ((W t * R).mulVec (q i)) ^ 2 := by
    set A : Matrix (Fin m) (Fin n) ℝ := W t * R
    unfold frobInner
    have htr : Matrix.trace (Aᵀ * A) = Matrix.trace (Qᵀ * (Aᵀ * A) * Q) :=
      (trace_orth_conj hQ1).symm
    rw [htr]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ dotProduct (A.mulVec (q i)) (A.mulVec (q i)) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    rw [vecNorm2, Real.sq_sqrt hnn]
    have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        (Qᵀ * M * Q) i i = dotProduct (q i) (M.mulVec (q i)) := fun M => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, q]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcol (Aᵀ * A), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
  rw [hfrob_eq]
  have hle : ∑ i : Fin n, vecNorm2 ((W t * R).mulVec (q i)) ^ 2 ≤
      ∑ _i : Fin n, (s / lam) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbi := hinv i (hstab_all i) (h0_all i) t
    exact pow_le_pow_left₀ (vecNorm2_nonneg _) hbi 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

/-- **O45 Theorem 5b (`anisotropic_shaped_wd_divergence`)**:
When `O t = 0` and an eigenmode satisfies `η * lam * r_i² > 2`, shaped weight decay
`W (t + 1) = W t * (1 - (η * lam) • (R * R))` flips sign every step and diverges geometrically:
`‖(W t) q_i‖₂ = |1 - ηλ r_i²|^t ‖(W 0) q_i‖₂` with `1 < |1 - ηλ r_i²|`! -/
theorem anisotropic_shaped_wd_divergence {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2) :
    let q : Fin n → ℝ := fun j => Q j i
    1 < |1 - η * lam * r i ^ 2| ∧
    ∀ t : ℕ,
      (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) ∧
      vecNorm2 ((W t).mulVec q) = |1 - η * lam * r i ^ 2| ^ t * vecNorm2 ((W 0).mulVec q) := by
  intro q
  have hgt : 1 < |1 - η * lam * r i ^ 2| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hR2 : orthDiag Q r * orthDiag Q r = orthDiag Q (fun j => r j ^ 2) := by
    rw [orthDiag_mul hQ2]; congr 1; funext j; exact (sq (r j)).symm
  have hvec : ∀ t : ℕ, (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [hstep t, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, hR2, orthDiag_mulVec_col hQ2 (fun j => r j ^ 2) i,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, ih]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
        ring
  refine ⟨hgt, fun t => ⟨hvec t, ?_⟩⟩
  rw [hvec t, vecNorm2_smul, abs_pow]

/-! ### 6. One-Sided Right-Preconditioning Breaks Two-Layer Balance (Contrasting `E07`) -/

/-- **O45 Theorem 6 (`one_sided_right_precond_breaks_balance_2x2`)**:
Contrasting `E07.muon_polar_preserves_balance` (where standard Muon preserves `imbalance = 0` to
ALL orders in `η, λ`), even a **matched (`a = b`)** one-sided right-preconditioned polar step on
balanced `W₁ = W₂ = I₂` with orthogonal costate `U = !![0, 1; -1, 0]` and `R = diag(r₁, r₂)`
(`r₁ > 0, r₂ > 0`) yields exact nonzero imbalance
`imbalance W₁' W₂' = diag(-(r₁² - r₂²) η², (r₁² - r₂²) η²)` (`≠ 0` iff `r₁ ≠ r₂ ∧ η ≠ 0`)! -/
theorem one_sided_right_precond_breaks_balance_2x2 {r₁ r₂ η : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r₁, r₂]
    let W₁' := W₁ + η • (U * R)
    let W₂' := W₂ + η • (U * R)
    IsPolarDecomp (horizStep1 W₂ U * R) U R ∧
    IsPolarDecomp (horizStep2 W₁ U * R) U R ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' = Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] ∧
    (r₁ ≠ r₂ → η ≠ 0 → imbalance W₁' W₂' ≠ 0) := by
  intro W₁ W₂ U R W₁' W₂'
  have hU1 : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_spd : IsSPD R := by
    refine ⟨Matrix.diagonal_transpose _, fun v hv => ?_⟩
    simp only [dotProduct, R, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push_neg at h
      apply hv; ext k; fin_cases k <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hpol1 : IsPolarDecomp (horizStep1 W₂ U * R) U R := by
    refine ⟨hU1, hU2, hR_spd, ?_⟩
    simp [horizStep1, W₂]
  have hpol2 : IsPolarDecomp (horizStep2 W₁ U * R) U R := by
    refine ⟨hU1, hU2, hR_spd, ?_⟩
    simp [horizStep2, W₁]
  have himb0 : imbalance W₁ W₂ = 0 := by
    simp [imbalance, W₁, W₂]
  have hUR : U * R = !![0, r₂; -r₁, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_mat : W₁' = !![1, η * r₂; -(η * r₁), 1] := by
    dsimp only [W₁']
    rw [hUR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W₁]
  have hW2_eq : W₂' = W₁' := rfl
  have himb1 : imbalance W₁' W₂' =
      Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] := by
    rw [hW2_eq, hW_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [imbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       ring)
  refine ⟨hpol1, hpol2, himb0, himb1, ?_⟩
  intro hne hη heq
  rw [himb1] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Matrix.cons_val_zero] at h00
  have hdiff : r₁ ^ 2 - r₂ ^ 2 ≠ 0 := by
    intro h0
    have : (r₁ - r₂) * (r₁ + r₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with hsub | hadd
    · exact hne (sub_eq_zero.mp hsub)
    · linarith
  exact mul_ne_zero (neg_ne_zero.mpr hdiff) (pow_ne_zero 2 hη) h00

/-! ### 7. Concrete Quantitative Witnesses (`o45_asymmetric_polar_and_shaped_wd_witness`) -/

/-- **O45 Theorem 7 (`o45_asymmetric_polar_and_shaped_wd_witness`)**:
1. **Exact rational non-monotonicity witness for `(a, b) = (1/2, 1/8)` at `C = diag(256, 1)`**:
   With `r_a = 1/16, r_b = 1/2`, `m₁ = (64, 3)`, `m₂ = (96, 8)`:
   `D(m₁) = (2/5, 3/5)`, `D(m₂) = (3/10, 4/5)`, and
   `⟨m₂ - m₁, D(m₂) - D(m₁)⟩ = -11 / 5 < 0`!
2. **Exact `2×2` balance breaking** at `r₁ = 2, r₂ = 1, η = 1/10`:
   `imbalance W₁' W₂' = diag(-3/100, 3/100) ≠ 0`;
3. **Exact shaped-WD divergence** at `ηλ r² = 3`: `|1 - 3| = 2 > 1` (doubling with sign flip every step!). -/
theorem o45_asymmetric_polar_and_shaped_wd_witness :
    let d1 := asymPolar2 (1 / 16) (1 / 2) 64 3
    let d2 := asymPolar2 (1 / 16) (1 / 2) 96 8
    d1 = (2 / 5, 3 / 5) ∧
    d2 = (3 / 10, 4 / 5) ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) = -11 / 5 ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) < 0 ∧
    imbalance ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1]))
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1])) =
      Matrix.diagonal ![(-3 / 100 : ℝ), 3 / 100] ∧
    (1 : ℝ) < |(1 : ℝ) - 3| := by
  have hrt25 : Real.sqrt ((1 / 16 * 64 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (1 / 16 * 64 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt100 : Real.sqrt ((1 / 16 * 96 : ℝ) ^ 2 + 8 ^ 2) = 10 := by
    rw [show (1 / 16 * 96 : ℝ) ^ 2 + 8 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd1 : asymPolar2 (1 / 16) (1 / 2) 64 3 = (2 / 5, 3 / 5) := by
    dsimp only [asymPolar2]; rw [hrt25]; norm_num
  have hd2 : asymPolar2 (1 / 16) (1 / 2) 96 8 = (3 / 10, 4 / 5) := by
    dsimp only [asymPolar2]; rw [hrt100]; norm_num
  have himb := (one_sided_right_precond_breaks_balance_2x2 (r₁ := 2) (r₂ := 1) (η := 1 / 10)
    (by norm_num) (by norm_num)).2.2.2.1
  refine ⟨hd1, hd2, ?_, ?_, ?_, by norm_num⟩
  · rw [hd1, hd2]; norm_num
  · rw [hd1, hd2]; norm_num
  · rw [himb]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

end TheoryLab.NNSubRiemannian.O45AsymmetricPolar
