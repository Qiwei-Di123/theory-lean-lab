import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O39HighDimEoSRotatingCurvature

/-!
# O43 (`O-2` | `O03 × O39 × C01`):
# General-Angle & Arbitrary-`d` Rotating-Eigenspace EoS Phase Diagrams
# and Exact Multi-Step Coupled Bilinear EoS Self-Stabilization

Closes both open gaps listed under `FRAMEWORK.md` **`O-2`** (*"open: general `d` / arbitrary-`ω`
rotating eigenspace EoS & multi-step coupled bilinear EoS convergence"*), directly reusing `O39`
(`rot2`, `diag2`, `monoMat`, `rotGDIter`, `rotating_gd_corotating_reduction`):

1. **Exact `2×2` Real Jury / Schur–Cohn & General-Angle `ω ∈ ℝ` Rotating-Eigenspace EoS**:
   - `mat2_pow_tendsto_zero_iff_jury`: Self-contained proof (zero spectral API boilerplate, via
     Cayley–Hamilton trigonometric / nilpotent / distinct-root closed forms) that for ANY real
     `2 × 2` matrix `M`, `(∀ x₀, ‖M^k x₀‖₂² → 0) ↔ |det M| < 1 ∧ |tr M| < 1 + det M`.
   - `rotating_eos_general_angle_iff`: Exact rotating-eigenbasis stability region for ALL
     `ω, η, λ₁, λ₂ ∈ ℝ`: `|d₁ d₂| < 1 ∧ |(d₁ + d₂) cos ω| < 1 + d₁ d₂` (`d_i = 1 - η λ_i`).
   - `rotating_eos_angle_monotonicity_and_opt`: Reducing `|cos ω|` monotonically enlarges the
     stability region; quarter-turn (`cos ω = 0`) maximizes the Jury margin and contains every
     other angle's stability region.
   - `rotating_eos_recovers_static_and_quarter_turn`: Exact reduction to `|d₁| < 1 ∧ |d₂| < 1`
     at `ω = 0` and `|d₁ d₂| < 1` at `ω = π/2`.

2. **Arbitrary-Dimension `d ≥ 1` Cyclic-Shift (`SO(d)`) Rotating-Eigenspace EoS**:
   - `signedCycShiftMat d` (`∈ SO(d)` for every `d ≥ 1`!), generalizing `O39`'s 2D `rot2 (π/2)`.
   - `cyclic_rotating_eos_iff`: Exact monodromy `M^d = ±(∏ d_i) • I_d` and complete geometric-mean
     trichotomy in `μ = ∏ |1 - η λ_i|` (`< 1` convergence, `= 1` period-`2d` norm preservation,
     `> 1` explosion) for ALL `d ≥ 1, η, λ`.
   - `cyclic_rotating_eos_super_deadbeat`: If ANY mode has `λ_i = 1`, `η = 1` achieves exact
     `d`-step deadbeat `x_d = 0` regardless of condition number `κ` and dimension `d ≥ 2`!

3. **Arbitrary-Dimension `d ≥ 1` Exact Coupled Bilinear EoS (`L(a, b) = ½ (⟪a, b⟫ - z)²`)**:
   - `hasDerivAt_bilinearVecLoss_a`, `hasDerivAt_bilinearVecLoss_b`: Exact `HasDerivAt` gradients.
   - `bilinearVec_exact_macro_step`: Exact closed 3D + hyperbolic `(α, β, P)` recurrence for ALL
     `d, η, z, a, b` (`α = ‖a + b‖₂² / 2, β = ‖a - b‖₂² / 2, P = α β, C = ‖a‖₂² - ‖b‖₂²`):
     `α' = (1 - η r)² α`, `β' = (1 + η r)² β`, `P' = (1 - η² r²)² P`, `C' = (1 - η² r²) C`,
     `S' = S + η r² (η S - 4) - 4 η z r`, `r' = (1 - η S) r + η² r² (r + z)`.
   - `bilinear_z0_eos_self_stabilization`: **Unconditional** global EoS self-stabilization for
     `z = 0`, ALL `d ≥ 1, η > 0, 0 < η S₀ < 4, r₀ ≠ 0`: monotone sharpness drop `S_{t+1} ≤ S_t`,
     bounded oscillation energy `∑ r_t² ≤ S₀ / (η (4 - η S₀))`, `r_t → 0`, `L → 0`,
     `S_t ↓ S_∞ ≤ 2/η` (or exact finite-step zero hit `∃ T, r_T = 0`), and strict discrete
     self-balancing `|C_{t+1}| < |C_t|` when `η S₀ < 2√2`.
   - `bilinear_z0_sharp_4_over_eta_boundary`: Exact `4/η` explosion threshold (`S_{t+1} > S_t`
     strictly whenever `η S_t > 4, r_t ≠ 0`, plus balanced `a₀ = b₀` exact trichotomy:
     `< 4/η` converges, `= 4/η` fixed point, `> 4/η` diverges to `+∞`).
   - `bilinear_z0_below_eos_contraction`: Strict 1-step residual contraction below `2/η`.
   - `bilinear_nonzero_target_hyperbolic_eos`: Exact hyperbolic Lyapunov `P_t ↓ P_∞` and
     self-stabilization `r_t → 0, S_t → 2√(P_∞ + z²) ≤ 2/η` for arbitrary `z > 0` whenever
     `η² r_t² ≤ c < 2` and `P_∞ > 0` (plus unconditional `P_t` descent and `|C_t|` shrinkage).

4. **Concrete Witness (`o43_rotating_and_bilinear_eos_witness`)**:
   - `κ = 5` 3-way angle separation (`ω = 0` vs `ω = π/3` vs `ω = π/2` at `η = 17/40` and `11/10`);
   - `d = 3, λ = (10, 1, 1), η = 1` exact 3-step deadbeat `x₃ = 0` (`5×` above static EoS `1/5`);
   - `d = 2, z = 0, η = 1/2, a₀ = (2, 1), b₀ = (1, -1)`: `S₀ = 7 ∈ (4, 8)` self-stabilizes to
     `S₃ < 1 < 4` and converges unconditionally (`r_t → 0, S_∞ ≤ 4`), vs balanced `4/η = 8` fixed
     point and `10 > 8` divergence;
   - `d = 2, z = 1, η = 1/2, a₀ = (2, 1), b₀ = (1/2, 1/5)`: `S₀ = 529/100 > 4`, exact monotone
     `P₂ < P₁ < P₀` and `C₂ < C₁ < C₀`.
-/

open scoped BigOperators Matrix
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O39

namespace TheoryLab.NNSubRiemannian.O43EoS

/-! ### 1. Exact `2×2` Real Jury / Schur–Cohn & General-Angle Rotating-Eigenspace EoS -/

private lemma normSq2_eq (v : Fin 2 → ℝ) : dotProduct v v = v 0 ^ 2 + v 1 ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two]; ring

private lemma normSq2_nonneg (v : Fin 2 → ℝ) : 0 ≤ dotProduct v v := by
  rw [normSq2_eq]; positivity

private lemma mat2_add_normSq_le (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    dotProduct ((A + B).mulVec v) ((A + B).mulVec v) ≤
      2 * dotProduct (A.mulVec v) (A.mulVec v) + 2 * dotProduct (B.mulVec v) (B.mulVec v) := by
  rw [Matrix.add_mulVec, normSq2_eq, normSq2_eq, normSq2_eq]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (A.mulVec v 0 - B.mulVec v 0), sq_nonneg (A.mulVec v 1 - B.mulVec v 1)]

private lemma mat2_smul_normSq (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    dotProduct ((c • A).mulVec v) ((c • A).mulVec v) = c ^ 2 * dotProduct (A.mulVec v) (A.mulVec v) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

private lemma mat2_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 2 = Matrix.trace M • M - Matrix.det M • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
      Matrix.det_fin_two] <;> ring

private lemma mat2_pow_complex_formula (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ht : (Matrix.trace M) ^ 2 < 4 * Matrix.det M) :
    let r := Real.sqrt (Matrix.det M)
    let θ := Real.arccos (Matrix.trace M / (2 * r))
    0 < r ∧ 0 < Real.sin θ ∧
    ∀ k : ℕ, M ^ k =
      r ^ k • ((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
        (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro r θ
  set t := Matrix.trace M
  set Δ := Matrix.det M
  have hΔ_pos : 0 < Δ := by nlinarith [sq_nonneg t]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ_pos
  have hr_sq : r ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  set c := t / (2 * r)
  have hc_sq_lt : c ^ 2 < 1 := by
    have h2r_pos : 0 < 2 * r := by linarith
    dsimp only [c]
    rw [div_pow, div_lt_one (by positivity)]
    have : (2 * r) ^ 2 = 4 * Δ := by rw [mul_pow, hr_sq]; norm_num
    linarith
  have hc_gt : -1 < c := by nlinarith
  have hc_lt : c < 1 := by nlinarith
  have hcos : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_lt.le
  have hsin_eq : Real.sin θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hsin_pos : 0 < Real.sin θ := by
    rw [hsin_eq]; exact Real.sqrt_pos.mpr (by linarith)
  have hCH : M ^ 2 = t • M - Δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := mat2_cayley_hamilton M
  refine ⟨hr_pos, hsin_pos, fun k => ?_⟩
  induction k with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.sin_zero, zero_div, zero_smul,
        zero_sub, neg_one_mul, Real.sin_neg, one_smul]
      rw [neg_div, neg_smul, neg_neg, div_self hsin_pos.ne', one_smul]
  | succ k ih =>
      rw [pow_succ, ih]
      have hM_mul : ((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
            (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * M =
          r • ((Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
            (Real.sin ((k : ℝ) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.one_mul, ← sq, hCH]
        have hsin_rec : 2 * Real.cos θ * Real.sin ((k : ℝ) * θ) - Real.sin (((k : ℝ) - 1) * θ) =
            Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
          have h1 : Real.sin (((k + 1 : ℕ) : ℝ) * θ) = Real.sin ((k : ℝ) * θ + θ) := by
            congr 1; push_cast; ring
          have h2 : Real.sin (((k : ℝ) - 1) * θ) = Real.sin ((k : ℝ) * θ - θ) := by
            congr 1; ring
          rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
        have hht : t = 2 * r * Real.cos θ := by
          rw [hcos]; dsimp only [c]; field_simp [hr_pos.ne']
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : (Real.sin ((k : ℝ) * θ) / Real.sin θ) * (r⁻¹ * (t * M i j - Δ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)) -
            (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) * M i j =
            ((2 * Real.cos θ * Real.sin ((k : ℝ) * θ) - Real.sin (((k : ℝ) - 1) * θ)) / Real.sin θ) * M i j -
            r * (Real.sin ((k : ℝ) * θ) / Real.sin θ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
          rw [hht, ← hr_sq]
          field_simp [hr_pos.ne', hsin_pos.ne']
          ring
        have h2 : r * ((Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) * (r⁻¹ * M i j) -
            (Real.sin ((k : ℝ) * θ) / Real.sin θ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) =
            (Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) * M i j -
            r * (Real.sin ((k : ℝ) * θ) / Real.sin θ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
          field_simp [hr_pos.ne', hsin_pos.ne']
        rw [h1, h2, hsin_rec]
      have hmul : (r ^ k • ((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
            (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) * M =
          r ^ (k + 1) • ((Real.sin (((k + 1 : ℕ) : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
            (Real.sin ((k : ℝ) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
        rw [Matrix.smul_mul, hM_mul, smul_smul, ← pow_succ]
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hmul

private lemma mat2_pow_double_formula (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ht : (Matrix.trace M) ^ 2 = 4 * Matrix.det M) :
    let lam := Matrix.trace M / 2
    let N := M - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ∀ k : ℕ, M ^ (k + 1) =
      lam ^ (k + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (((k + 1 : ℕ) : ℝ) * lam ^ k) • N := by
  intro lam N k
  have hN2 : N * N = 0 := by
    have hCH := mat2_cayley_hamilton M
    have hΔ : Matrix.det M = lam ^ 2 := by dsimp only [lam]; linarith
    dsimp only [N]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, ← sq, hCH, hΔ]
    have ht_eq : Matrix.trace M = 2 * lam := by dsimp only [lam]; ring
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, ht_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hMN : N * M = lam • N := by
    have hM_eq : M = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
      dsimp only [N]; abel
    calc N * M = N * (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N) := by rw [← hM_eq]
      _ = lam • (N * 1) + N * N := by rw [Matrix.mul_add, Matrix.mul_smul]
      _ = lam • N := by rw [Matrix.mul_one, hN2, add_zero]
  induction k with
  | zero =>
      simp only [zero_add, pow_one, pow_zero, mul_one, one_smul, Nat.cast_one, N]
      abel
  | succ k ih =>
      rw [pow_succ, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hMN,
        smul_smul]
      have hM_eq : M = lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
        dsimp only [N]; abel
      have hterm1 : lam ^ (k + 1) • M =
          lam ^ (k + 1) • (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N) := by
        rw [← hM_eq]
      rw [hterm1, smul_add, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring

private lemma mat2_pow_real_formula (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ht : 4 * Matrix.det M < (Matrix.trace M) ^ 2) :
    let δ := Real.sqrt ((Matrix.trace M) ^ 2 - 4 * Matrix.det M)
    let l1 := (Matrix.trace M + δ) / 2
    let l2 := (Matrix.trace M - δ) / 2
    l1 ≠ l2 ∧ l1 + l2 = Matrix.trace M ∧ l1 * l2 = Matrix.det M ∧
    ∀ k : ℕ, M ^ (k + 1) =
      ((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M -
        ((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro δ l1 l2
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
  have hδ_sq : δ ^ 2 = (Matrix.trace M) ^ 2 - 4 * Matrix.det M := Real.sq_sqrt (by linarith)
  have hdiff : l1 - l2 = δ := by dsimp only [l1, l2]; ring
  have hne : l1 ≠ l2 := by intro h; linarith
  have hsum : l1 + l2 = Matrix.trace M := by dsimp only [l1, l2]; ring
  have hprod : l1 * l2 = Matrix.det M := by dsimp only [l1, l2]; nlinarith
  have hCH : M ^ 2 = (l1 + l2) • M - (l1 * l2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsum, hprod]; exact mat2_cayley_hamilton M
  refine ⟨hne, hsum, hprod, fun k => ?_⟩
  induction k with
  | zero =>
      simp only [zero_add, pow_one, pow_zero, sub_self, mul_zero, zero_div, zero_smul, sub_zero]
      rw [div_self (sub_ne_zero.mpr hne), one_smul]
  | succ k ih =>
      rw [pow_succ, ih, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        ← sq, hCH]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [sub_ne_zero.mpr hne]
      ring

/-- **O43 Theorem 1a (Exact `2×2` Real Jury / Schur–Cohn Theorem)**:
For ANY real `2 × 2` matrix `M`, `M^k x₀ → 0` for all `x₀ ∈ ℝ²` if and only if
`|det M| < 1` and `|tr M| < 1 + det M`. -/
theorem mat2_pow_tendsto_zero_iff_jury (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun k => dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀))
      atTop (𝓝 0)) ↔
    |Matrix.det M| < 1 ∧ |Matrix.trace M| < 1 + Matrix.det M := by
  set t := Matrix.trace M
  set Δ := Matrix.det M
  constructor
  · intro hconv
    have hΔ_lt : |Δ| < 1 := by
      by_contra hge
      push_neg at hge
      let e0 : Fin 2 → ℝ := ![1, 0]
      let e1 : Fin 2 → ℝ := ![0, 1]
      have h0 : Tendsto (fun k => dotProduct ((M ^ k).mulVec e0) ((M ^ k).mulVec e0)) atTop (𝓝 0) :=
        hconv e0
      have h1 : Tendsto (fun k => dotProduct ((M ^ k).mulVec e1) ((M ^ k).mulVec e1)) atTop (𝓝 0) :=
        hconv e1
      have hprod_t : Tendsto (fun k =>
          dotProduct ((M ^ k).mulVec e0) ((M ^ k).mulVec e0) *
          dotProduct ((M ^ k).mulVec e1) ((M ^ k).mulVec e1)) atTop (𝓝 0) := by
        simpa using h0.mul h1
      have hhad : ∀ k : ℕ, (1 : ℝ) ≤
          dotProduct ((M ^ k).mulVec e0) ((M ^ k).mulVec e0) *
          dotProduct ((M ^ k).mulVec e1) ((M ^ k).mulVec e1) := by
        intro k
        have hdet_eq : Matrix.det (M ^ k) = Δ ^ k := by rw [Matrix.det_pow]
        have h1_le : (1 : ℝ) ≤ (Matrix.det (M ^ k)) ^ 2 := by
          rw [hdet_eq, ← sq_abs, abs_pow]
          have : (1 : ℝ) ≤ |Δ| ^ k := one_le_pow₀ hge
          nlinarith
        have hcs : (Matrix.det (M ^ k)) ^ 2 ≤
            dotProduct ((M ^ k).mulVec e0) ((M ^ k).mulVec e0) *
            dotProduct ((M ^ k).mulVec e1) ((M ^ k).mulVec e1) := by
          rw [Matrix.det_fin_two, normSq2_eq, normSq2_eq]
          have hv00 : (M ^ k).mulVec e0 0 = (M ^ k) 0 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0]
          have hv01 : (M ^ k).mulVec e0 1 = (M ^ k) 1 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e0]
          have hv10 : (M ^ k).mulVec e1 0 = (M ^ k) 0 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1]
          have hv11 : (M ^ k).mulVec e1 1 = (M ^ k) 1 1 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e1]
          rw [hv00, hv01, hv10, hv11]
          set a := (M ^ k) 0 0; set b := (M ^ k) 0 1
          set c := (M ^ k) 1 0; set d := (M ^ k) 1 1
          have hlag : (a ^ 2 + c ^ 2) * (b ^ 2 + d ^ 2) - (a * d - b * c) ^ 2 =
              (a * b + c * d) ^ 2 := by ring
          linarith [sq_nonneg (a * b + c * d)]
        linarith
      have hge1 : (1 : ℝ) ≤ 0 :=
        ge_of_tendsto hprod_t (Eventually.of_forall hhad)
      linarith
    have ht_lt : |t| < 1 + Δ := by
      by_contra hge
      push_neg at hge
      have hdisc_nn : 0 ≤ t ^ 2 - 4 * Δ := by
        have h1 : (1 + Δ) ^ 2 ≤ t ^ 2 := by
          have := sq_le_sq' (by linarith [abs_nonneg t, (abs_lt.mp hΔ_lt).1]) hge
          rwa [sq_abs] at this
        nlinarith [sq_nonneg (1 - Δ)]
      set δ := Real.sqrt (t ^ 2 - 4 * Δ)
      have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
      have hδ_sq : δ ^ 2 = t ^ 2 - 4 * Δ := Real.sq_sqrt hdisc_nn
      have hex_lam : ∃ lam : ℝ, lam ^ 2 - t * lam + Δ = 0 ∧ 1 ≤ |lam| := by
        rcases le_or_gt 0 t with ht0 | ht0
        · have ht_ge : 1 + Δ ≤ t := by rwa [abs_of_nonneg ht0] at hge
          have hδ_ge : |1 - Δ| ≤ δ := by
            have h1 : (1 - Δ) ^ 2 ≤ t ^ 2 - 4 * Δ := by nlinarith [abs_lt.mp hΔ_lt]
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
          have h1m : 1 - Δ ≤ δ := (le_abs_self _).trans hδ_ge
          refine ⟨(t + δ) / 2, by nlinarith, ?_⟩
          have hlam1 : 1 ≤ (t + δ) / 2 := by linarith
          exact hlam1.trans (le_abs_self _)
        · have ht_le : t ≤ -(1 + Δ) := by
            rw [abs_of_neg ht0] at hge; linarith
          have hδ_ge : |1 - Δ| ≤ δ := by
            have h1 : (1 - Δ) ^ 2 ≤ t ^ 2 - 4 * Δ := by nlinarith [abs_lt.mp hΔ_lt]
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
          have h1m : 1 - Δ ≤ δ := (le_abs_self _).trans hδ_ge
          refine ⟨(t - δ) / 2, by nlinarith, ?_⟩
          have hlam1 : (t - δ) / 2 ≤ -1 := by linarith
          rw [abs_of_nonpos (by linarith)]; linarith
      rcases hex_lam with ⟨lam, hchar, hlam_abs⟩
      have hdet0 : (M 0 0 - lam) * (M 1 1 - lam) - M 0 1 * M 1 0 = 0 := by
        have ht_e : t = M 0 0 + M 1 1 := by simp [t, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        have hΔ_e : Δ = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by simp [Δ, Matrix.det_fin_two]
        rw [ht_e, hΔ_e] at hchar; linarith
      have hex_eig : ∃ v : Fin 2 → ℝ, 0 < dotProduct v v ∧ M.mulVec v = lam • v := by
        by_cases h01 : M 0 1 ≠ 0
        · refine ⟨![M 0 1, lam - M 0 0], ?_, ?_⟩
          · rw [normSq2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            positivity
          · ext i; fin_cases i <;>
              simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
        · push_neg at h01
          by_cases h10 : M 1 0 ≠ 0
          · refine ⟨![lam - M 1 1, M 1 0], ?_, ?_⟩
            · rw [normSq2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
              positivity
            · ext i; fin_cases i
              · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
                change M 0 0 * (lam - M 1 1) + M 0 1 * M 1 0 = lam * (lam - M 1 1)
                rw [h01, zero_mul, add_zero]
                rw [h01, zero_mul, sub_zero] at hdet0
                have hfac : (M 0 0 - lam) * (lam - M 1 1) = 0 := by linarith
                linarith
              · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
          · push_neg at h10
            rw [h01, h10, mul_zero, sub_zero, mul_eq_zero] at hdet0
            rcases hdet0 with h00 | h11
            · refine ⟨![1, 0], by rw [normSq2_eq]; norm_num, ?_⟩
              ext i; fin_cases i <;>
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10] <;> linarith
            · refine ⟨![0, 1], by rw [normSq2_eq]; norm_num, ?_⟩
              ext i; fin_cases i <;>
                simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h10] <;> linarith
      rcases hex_eig with ⟨v, hv_pos, hv_eig⟩
      have hpow_eig : ∀ k : ℕ, (M ^ k).mulVec v = lam ^ k • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
              ← pow_succ]
      have hge_v : dotProduct v v ≤ 0 :=
        ge_of_tendsto (hconv v) (Eventually.of_forall fun k => by
          rw [hpow_eig k, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
          have h1 : 1 ≤ lam ^ k * lam ^ k := by
            rw [← mul_pow, ← sq, ← sq_abs]
            exact one_le_pow₀ (by nlinarith [abs_nonneg lam])
          nlinarith)
      linarith
    exact ⟨hΔ_lt, ht_lt⟩
  · rintro ⟨hΔ_lt, ht_lt⟩ x₀
    rcases lt_trichotomy (t ^ 2) (4 * Δ) with hlt | heq | hgt
    · -- Complex conjugate eigenvalues
      rcases mat2_pow_complex_formula M hlt with ⟨hr_pos, hsin_pos, hform⟩
      set r := Real.sqrt Δ
      set θ := Real.arccos (t / (2 * r))
      have hr_lt1 : r < 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg t]) (abs_lt.mp hΔ_lt).2
      have hC1 : ∀ k : ℕ,
          dotProduct ((M ^ k).mulVec x₀) ((M ^ k).mulVec x₀) ≤
          (r ^ 2) ^ k * ((2 / (Real.sin θ ^ 2 * r ^ 2)) * dotProduct (M.mulVec x₀) (M.mulVec x₀) +
            (2 / Real.sin θ ^ 2) * dotProduct x₀ x₀) := by
        intro k
        rw [hform k, mat2_smul_normSq, ← pow_mul, mul_comm k 2, pow_mul]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg r) k)
        have hsub :
            dotProduct ((((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
              (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec x₀)
              ((((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M) -
              (Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec x₀) ≤
            2 * dotProduct (((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M)).mulVec x₀)
              (((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M)).mulVec x₀) +
            2 * dotProduct ((-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀)
              ((-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀) := by
          simpa [sub_eq_add_neg] using
            mat2_add_normSq_le ((Real.sin ((k : ℝ) * θ) / Real.sin θ) • (r⁻¹ • M))
              (-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀
        refine hsub.trans ?_
        rw [mat2_smul_normSq, mat2_smul_normSq, mat2_smul_normSq, Matrix.one_mulVec]
        have hs1 : (Real.sin ((k : ℝ) * θ) / Real.sin θ) ^ 2 ≤ 1 / Real.sin θ ^ 2 := by
          rw [div_pow]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
        have hs2 : (-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ)) ^ 2 ≤ 1 / Real.sin θ ^ 2 := by
          rw [neg_sq, div_pow]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
        have ha : 0 ≤ dotProduct (M.mulVec x₀) (M.mulVec x₀) := normSq2_nonneg _
        have hb : 0 ≤ dotProduct x₀ x₀ := normSq2_nonneg _
        have hr2_inv : (r⁻¹) ^ 2 = (r ^ 2)⁻¹ := inv_pow r 2
        rw [hr2_inv]
        have hstep1 : 2 * ((Real.sin ((k : ℝ) * θ) / Real.sin θ) ^ 2 *
              ((r ^ 2)⁻¹ * dotProduct (M.mulVec x₀) (M.mulVec x₀))) ≤
            (2 / (Real.sin θ ^ 2 * r ^ 2)) * dotProduct (M.mulVec x₀) (M.mulVec x₀) := by
          calc 2 * ((Real.sin ((k : ℝ) * θ) / Real.sin θ) ^ 2 *
                  ((r ^ 2)⁻¹ * dotProduct (M.mulVec x₀) (M.mulVec x₀)))
              ≤ 2 * ((1 / Real.sin θ ^ 2) *
                  ((r ^ 2)⁻¹ * dotProduct (M.mulVec x₀) (M.mulVec x₀))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hs1 (mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) ha))
                  (by norm_num)
            _ = (2 / (Real.sin θ ^ 2 * r ^ 2)) * dotProduct (M.mulVec x₀) (M.mulVec x₀) := by
                field_simp [hsin_pos.ne', hr_pos.ne']
        have hstep2 : 2 * ((-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ)) ^ 2 * dotProduct x₀ x₀) ≤
            (2 / Real.sin θ ^ 2) * dotProduct x₀ x₀ := by
          calc 2 * ((-(Real.sin (((k : ℝ) - 1) * θ) / Real.sin θ)) ^ 2 * dotProduct x₀ x₀)
              ≤ 2 * ((1 / Real.sin θ ^ 2) * dotProduct x₀ x₀) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hb) (by norm_num)
            _ = (2 / Real.sin θ ^ 2) * dotProduct x₀ x₀ := by ring
        linarith
      have htop : Tendsto (fun k : ℕ =>
          (r ^ 2) ^ k * ((2 / (Real.sin θ ^ 2 * r ^ 2)) * dotProduct (M.mulVec x₀) (M.mulVec x₀) +
            (2 / Real.sin θ ^ 2) * dotProduct x₀ x₀)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith)).mul_const _
      exact squeeze_zero (fun k => normSq2_nonneg _) hC1 htop
    · -- Repeated real eigenvalue
      have hform := mat2_pow_double_formula M heq
      set lam := t / 2
      set N := M - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hlam_sq_lt : lam ^ 2 < 1 := by
        have hΔ_eq : Δ = lam ^ 2 := by dsimp only [lam]; linarith
        linarith [(abs_lt.mp hΔ_lt).2]
      have hbound : ∀ k : ℕ,
          dotProduct ((M ^ (k + 1)).mulVec x₀) ((M ^ (k + 1)).mulVec x₀) ≤
          2 * (lam ^ 2) ^ (k + 1) * dotProduct x₀ x₀ +
          2 * (((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ k) * dotProduct (N.mulVec x₀) (N.mulVec x₀) := by
        intro k
        rw [hform k]
        refine (mat2_add_normSq_le _ _ x₀).trans ?_
        rw [mat2_smul_normSq, mat2_smul_normSq, Matrix.one_mulVec]
        have hp1 : (lam ^ (k + 1)) ^ 2 = (lam ^ 2) ^ (k + 1) := by
          rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        have hp2 : (((k + 1 : ℕ) : ℝ) * lam ^ k) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        rw [hp1, hp2]; linarith
      have ht1 : Tendsto (fun k : ℕ => 2 * (lam ^ 2) ^ (k + 1) * dotProduct x₀ x₀) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ => (lam ^ 2) ^ (k + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg lam) hlam_sq_lt).comp
            (tendsto_add_atTop_nat 1)
        simpa using (h0.const_mul 2).mul_const (dotProduct x₀ x₀)
      have ht2 : Tendsto (fun k : ℕ =>
          2 * (((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ k) * dotProduct (N.mulVec x₀) (N.mulVec x₀))
          atTop (𝓝 0) := by
        have hk : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (lam ^ 2) ^ n) atTop (𝓝 0) :=
          tendsto_pow_const_mul_const_pow_of_lt_one 2 (sq_nonneg lam) hlam_sq_lt
        have hk_shift : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ (k + 1))
            atTop (𝓝 0) := hk.comp (tendsto_add_atTop_nat 1)
        rcases eq_or_lt_of_le (sq_nonneg lam) with hlam0 | hlam_pos
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with k hk1
          simp [← hlam0, zero_pow (by omega : k ≠ 0)]
        · have hscaled : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ k) atTop (𝓝 0) := by
            have := hk_shift.const_mul (lam ^ 2)⁻¹
            rw [mul_zero] at this
            exact this.congr fun k => by
              change (lam ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ (k + 1)) =
                ((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ k
              have : (lam ^ 2)⁻¹ * (((k + 1 : ℕ) : ℝ) ^ 2 * (lam ^ 2) ^ (k + 1)) =
                  ((k + 1 : ℕ) : ℝ) ^ 2 * ((lam ^ 2) ^ (k + 1) * (lam ^ 2)⁻¹) := by ring
              rw [this, pow_succ (lam ^ 2) k, mul_inv_cancel_right₀ hlam_pos.ne']
          simpa using (hscaled.const_mul 2).mul_const (dotProduct (N.mulVec x₀) (N.mulVec x₀))
      have hshift : Tendsto (fun k : ℕ =>
          dotProduct ((M ^ (k + 1)).mulVec x₀) ((M ^ (k + 1)).mulVec x₀)) atTop (𝓝 0) :=
        squeeze_zero (fun k => normSq2_nonneg _) hbound (by simpa using ht1.add ht2)
      exact (tendsto_add_atTop_iff_nat 1).mp hshift
    · -- Distinct real eigenvalues
      rcases mat2_pow_real_formula M hgt with ⟨hne, hsum, hprod, hform⟩
      set δ := Real.sqrt (t ^ 2 - 4 * Δ)
      set l1 := (t + δ) / 2
      set l2 := (t - δ) / 2
      have h1m : 0 < (1 - l1) * (1 - l2) := by
        have : (1 - l1) * (1 - l2) = 1 - t + Δ := by nlinarith
        linarith [(abs_lt.mp ht_lt).2]
      have h1p : 0 < (1 + l1) * (1 + l2) := by
        have : (1 + l1) * (1 + l2) = 1 + t + Δ := by nlinarith
        linarith [(abs_lt.mp ht_lt).1]
      have hl1_lt : |l1| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [(abs_lt.mp hΔ_lt).2]
      have hl2_lt : |l2| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [(abs_lt.mp hΔ_lt).2]
      have hl1_sq : l1 ^ 2 < 1 := by nlinarith [abs_lt.mp hl1_lt]
      have hl2_sq : l2 ^ 2 < 1 := by nlinarith [abs_lt.mp hl2_lt]
      have hd_ne : l1 - l2 ≠ 0 := sub_ne_zero.mpr hne
      have hbound : ∀ k : ℕ,
          dotProduct ((M ^ (k + 1)).mulVec x₀) ((M ^ (k + 1)).mulVec x₀) ≤
          (4 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1)) *
            dotProduct (M.mulVec x₀) (M.mulVec x₀) +
          (4 * Δ ^ 2 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k) *
            dotProduct x₀ x₀ := by
        intro k
        rw [hform k]
        have hsub :
            dotProduct ((((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M -
              ((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀)
              ((((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M -
              ((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀) ≤
            2 * dotProduct ((((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M).mulVec x₀)
              ((((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M).mulVec x₀) +
            2 * dotProduct ((-((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀)
              ((-((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec x₀) := by
          simpa [sub_eq_add_neg] using
            mat2_add_normSq_le (((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) • M)
              (-((l1 * l2 * (l1 ^ k - l2 ^ k)) / (l1 - l2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀
        refine hsub.trans ?_
        rw [mat2_smul_normSq, mat2_smul_normSq, Matrix.one_mulVec, hprod]
        have ha : 0 ≤ dotProduct (M.mulVec x₀) (M.mulVec x₀) := normSq2_nonneg _
        have hb : 0 ≤ dotProduct x₀ x₀ := normSq2_nonneg _
        have hc1 : 2 * ((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) ^ 2 ≤
            (4 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1)) := by
          have hp1 : (l1 ^ (k + 1)) ^ 2 = (l1 ^ 2) ^ (k + 1) := by
            rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
          have hp2 : (l2 ^ (k + 1)) ^ 2 = (l2 ^ 2) ^ (k + 1) := by
            rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
          rw [div_pow, show (4 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1)) =
            (4 * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1))) / (l1 - l2) ^ 2 by ring,
            ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (by rw [← hp1, ← hp2]; nlinarith [sq_nonneg (l1 ^ (k + 1) + l2 ^ (k + 1))])
            (sq_nonneg _)
        have hc2 : 2 * (-((Δ * (l1 ^ k - l2 ^ k)) / (l1 - l2))) ^ 2 ≤
            (4 * Δ ^ 2 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k) := by
          have hp1 : (l1 ^ k) ^ 2 = (l1 ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
          have hp2 : (l2 ^ k) ^ 2 = (l2 ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
          rw [neg_sq, div_pow, mul_pow,
            show (4 * Δ ^ 2 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k) =
            (4 * Δ ^ 2 * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k)) / (l1 - l2) ^ 2 by ring,
            ← mul_div_assoc]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [← hp1, ← hp2]
          have hsq2 : (l1 ^ k - l2 ^ k) ^ 2 ≤ 2 * ((l1 ^ k) ^ 2 + (l2 ^ k) ^ 2) := by
            nlinarith [sq_nonneg (l1 ^ k + l2 ^ k)]
          calc 2 * (Δ ^ 2 * (l1 ^ k - l2 ^ k) ^ 2)
              = (2 * Δ ^ 2) * (l1 ^ k - l2 ^ k) ^ 2 := by ring
            _ ≤ (2 * Δ ^ 2) * (2 * ((l1 ^ k) ^ 2 + (l2 ^ k) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq2 (by positivity)
            _ = 4 * Δ ^ 2 * ((l1 ^ k) ^ 2 + (l2 ^ k) ^ 2) := by ring
        calc 2 * (((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) ^ 2 * dotProduct (M.mulVec x₀) (M.mulVec x₀)) +
              2 * ((-((Δ * (l1 ^ k - l2 ^ k)) / (l1 - l2))) ^ 2 * dotProduct x₀ x₀)
            = (2 * ((l1 ^ (k + 1) - l2 ^ (k + 1)) / (l1 - l2)) ^ 2) * dotProduct (M.mulVec x₀) (M.mulVec x₀) +
              (2 * (-((Δ * (l1 ^ k - l2 ^ k)) / (l1 - l2))) ^ 2) * dotProduct x₀ x₀ := by ring
          _ ≤ (4 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1)) * dotProduct (M.mulVec x₀) (M.mulVec x₀) +
              (4 * Δ ^ 2 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k) * dotProduct x₀ x₀ :=
              add_le_add (mul_le_mul_of_nonneg_right hc1 ha) (mul_le_mul_of_nonneg_right hc2 hb)
      have ht1 : Tendsto (fun k : ℕ =>
          (4 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ (k + 1) + (l2 ^ 2) ^ (k + 1)) *
            dotProduct (M.mulVec x₀) (M.mulVec x₀)) atTop (𝓝 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg l1) hl1_sq).comp
          (tendsto_add_atTop_nat 1)
        have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg l2) hl2_sq).comp
          (tendsto_add_atTop_nat 1)
        have h := ((h1.add h2).const_mul (4 / (l1 - l2) ^ 2)).mul_const (dotProduct (M.mulVec x₀) (M.mulVec x₀))
        rwa [add_zero, mul_zero, zero_mul] at h
      have ht2 : Tendsto (fun k : ℕ =>
          (4 * Δ ^ 2 / (l1 - l2) ^ 2) * ((l1 ^ 2) ^ k + (l2 ^ 2) ^ k) *
            dotProduct x₀ x₀) atTop (𝓝 0) := by
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg l1) hl1_sq
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg l2) hl2_sq
        have h := ((h1.add h2).const_mul (4 * Δ ^ 2 / (l1 - l2) ^ 2)).mul_const (dotProduct x₀ x₀)
        rwa [add_zero, mul_zero, zero_mul] at h
      have hshift : Tendsto (fun k : ℕ =>
          dotProduct ((M ^ (k + 1)).mulVec x₀) ((M ^ (k + 1)).mulVec x₀)) atTop (𝓝 0) :=
        squeeze_zero (fun k => normSq2_nonneg _) hbound (by simpa using ht1.add ht2)
      exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- **O43 Theorem 1b (Exact General-Angle `ω ∈ ℝ` 2D Rotating-Eigenspace EoS Phase Diagram)**:
For ALL `ω, η, lam₁, lam₂ ∈ ℝ`, setting `d₁ = 1 - η lam₁, d₂ = 1 - η lam₂`:
`rotGDIter ω η lam₁ lam₂ x₀ → 0` for all `x₀ ∈ ℝ²` iff
`|d₁ d₂| < 1 ∧ |(d₁ + d₂) cos ω| < 1 + d₁ d₂`. -/
theorem rotating_eos_general_angle_iff (ω η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    let x := fun x₀ => rotGDIter ω η lam₁ lam₂ x₀
    Matrix.trace (monoMat ω η lam₁ lam₂) = (d₁ + d₂) * Real.cos ω ∧
    Matrix.det (monoMat ω η lam₁ lam₂) = d₁ * d₂ ∧
    ((∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ↔
      |d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω| < 1 + d₁ * d₂) := by
  intro d₁ d₂ x
  have htr : Matrix.trace (monoMat ω η lam₁ lam₂) = (d₁ + d₂) * Real.cos ω := by
    simp only [monoMat, rot2, diag2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_neg, Real.sin_neg]
    dsimp only [d₁, d₂]; ring
  have hdet : Matrix.det (monoMat ω η lam₁ lam₂) = d₁ * d₂ := by
    rw [monoMat, Matrix.det_mul]
    have hd1 : Matrix.det (rot2 (-ω)) = 1 := by
      simp only [rot2, Matrix.det_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.cos_neg, Real.sin_neg]
      have := Real.cos_sq_add_sin_sq ω; linarith
    have hd2 : Matrix.det (diag2 (1 - η * lam₁) (1 - η * lam₂)) = d₁ * d₂ := by
      simp [diag2, Matrix.det_fin_two, d₁, d₂]
    rw [hd1, hd2, one_mul]
  refine ⟨htr, hdet, ?_⟩
  have heq : (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (x x₀ t) (x x₀ t)) atTop (𝓝 0)) ↔
      (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t =>
        dotProduct (((monoMat ω η lam₁ lam₂) ^ t).mulVec x₀)
          (((monoMat ω η lam₁ lam₂) ^ t).mulVec x₀)) atTop (𝓝 0)) := by
    refine forall_congr' fun x₀ => ?_
    have hfun : (fun t => dotProduct (x x₀ t) (x x₀ t)) =
        (fun t => dotProduct (((monoMat ω η lam₁ lam₂) ^ t).mulVec x₀)
          (((monoMat ω η lam₁ lam₂) ^ t).mulVec x₀)) :=
      funext fun t => (rotating_gd_corotating_reduction ω η lam₁ lam₂ x₀ t).2
    rw [hfun]
  rw [heq, mat2_pow_tendsto_zero_iff_jury, hdet, htr]

/-- **O43 Theorem 1c (Monotonicity in `|cos ω|` & Quarter-Turn Optimality)**:
Decreasing `|cos ω|` monotonically enlarges the rotating-Eigenspace EoS stability region,
and `ω = π/2` (`cos ω = 0`) strictly contains every other angle's stability region. -/
theorem rotating_eos_angle_monotonicity_and_opt (ω₁ ω₂ η lam₁ lam₂ : ℝ)
    (hcos : |Real.cos ω₂| ≤ |Real.cos ω₁|) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₂| < 1 + d₁ * d₂)) ∧
    ((|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos ω₁| < 1 + d₁ * d₂) →
      |d₁ * d₂| < 1) ∧
    (|d₁ * d₂| < 1 ↔
      (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos (Real.pi / 2)| < 1 + d₁ * d₂)) := by
  intro d₁ d₂
  refine ⟨fun ⟨hd, ht⟩ => ⟨hd, ?_⟩, fun ⟨hd, _⟩ => hd, ?_⟩
  · rw [abs_mul] at ht ⊢
    exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans_lt ht
  · rw [Real.cos_pi_div_two, mul_zero, abs_zero]
    constructor
    · intro hd; exact ⟨hd, by linarith [(abs_lt.mp hd).1]⟩
    · exact And.left

/-- **O43 Theorem 1d (Exact Recovery of Static `ω = 0` EoS)**:
At `ω = 0`, the general Jury condition reduces identically to `|1 - η λ₁| < 1 ∧ |1 - η λ₂| < 1`. -/
theorem rotating_eos_recovers_static (η lam₁ lam₂ : ℝ) :
    let d₁ := 1 - η * lam₁
    let d₂ := 1 - η * lam₂
    (|d₁ * d₂| < 1 ∧ |(d₁ + d₂) * Real.cos 0| < 1 + d₁ * d₂) ↔ (|d₁| < 1 ∧ |d₂| < 1) := by
  intro d₁ d₂
  rw [Real.cos_zero, mul_one]
  constructor
  · rintro ⟨hd, ht⟩
    have h1m : 0 < (1 - d₁) * (1 - d₂) := by linarith [(abs_lt.mp ht).2]
    have h1p : 0 < (1 + d₁) * (1 + d₂) := by linarith [(abs_lt.mp ht).1]
    exact ⟨abs_lt.mpr ⟨by nlinarith [(abs_lt.mp hd).2], by nlinarith [(abs_lt.mp hd).2]⟩,
      abs_lt.mpr ⟨by nlinarith [(abs_lt.mp hd).2], by nlinarith [(abs_lt.mp hd).2]⟩⟩
  · rintro ⟨h1, h2⟩
    have h1' := abs_lt.mp h1
    have h2' := abs_lt.mp h2
    refine ⟨?_, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
    rw [abs_mul]; nlinarith [abs_nonneg d₁, abs_nonneg d₂]

/-! ### 2. Arbitrary-Dimension `d ≥ 1` Cyclic-Shift (`SO(d)`) Rotating-Eigenspace EoS -/

/-- Cyclic shift permutation `j ↦ j + 1 (mod d)` on `Fin d`. -/
def cycNext (d : ℕ) (hd : 0 < d) (j : Fin d) : Fin d :=
  ⟨(j.val + 1) % d, Nat.mod_lt _ hd⟩

/-- Signed cyclic-shift rotation matrix in `SO(d)` (flips sign on `j = 0` when `d` is even,
so at `d = 2` it matches `O39.rot2 (-π/2)` identically). -/
def signedCycShiftMat (d : ℕ) (hd : 0 < d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if i = cycNext d hd j then (if Even d ∧ j.val = 0 then (-1 : ℝ) else 1) else 0

private lemma add_mod_inj {d m a b : ℕ} (ha : a < d) (hb : b < d)
    (h : (a + m) % d = (b + m) % d) : a = b := by
  have h1 : (a + m) % d = (a + m % d) % d := by simp [Nat.add_mod]
  have h2 : (b + m) % d = (b + m % d) % d := by simp [Nat.add_mod]
  have h' : (a + m % d) % d = (b + m % d) % d := by rwa [← h1, ← h2]
  have hm : m % d < d := Nat.mod_lt m (by omega)
  have hwrap : ∀ x : ℕ, x < d → ¬ x + m % d < d → (x + m % d) % d = x + m % d - d := by
    intro x hx hge
    have hsub : x + m % d = (x + m % d - d) + d := by omega
    calc (x + m % d) % d = ((x + m % d - d) + d) % d := by rw [← hsub]
      _ = (x + m % d - d) % d := Nat.add_mod_right _ _
      _ = x + m % d - d := Nat.mod_eq_of_lt (by omega)
  by_cases ha' : a + m % d < d <;> by_cases hb' : b + m % d < d
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h'; omega
  · rw [Nat.mod_eq_of_lt ha', hwrap b hb hb'] at h'; omega
  · rw [hwrap a ha ha', Nat.mod_eq_of_lt hb'] at h'; omega
  · rw [hwrap a ha ha', hwrap b hb hb'] at h'; omega

lemma cycNext_inj {d : ℕ} (hd : 0 < d) : Function.Injective (cycNext d hd) := by
  intro a b hab
  have h := congrArg Fin.val hab
  dsimp only [cycNext] at h
  exact Fin.ext (add_mod_inj a.isLt b.isLt h)

/-- `signedCycShiftMat d` is orthogonal (`Pᵀ P = 1`). -/
lemma signedCycShiftMat_orth {d : ℕ} (hd : 0 < d) :
    (signedCycShiftMat d hd)ᵀ * signedCycShiftMat d hd = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedCycShiftMat, Matrix.of_apply,
    Matrix.one_apply]
  have hsum : ∑ k : Fin d,
      (if k = cycNext d hd i then (if Even d ∧ i.val = 0 then (-1 : ℝ) else 1) else 0) *
      (if k = cycNext d hd j then (if Even d ∧ j.val = 0 then (-1 : ℝ) else 1) else 0) =
      (if cycNext d hd i = cycNext d hd j then
        (if Even d ∧ i.val = 0 then (-1 : ℝ) else 1) *
        (if Even d ∧ j.val = 0 then (-1 : ℝ) else 1) else 0) := by
    rw [Finset.sum_eq_single (cycNext d hd i)]
    · by_cases h : cycNext d hd i = cycNext d hd j <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    by_cases he : Even d ∧ i.val = 0 <;> simp [he]
  · have hne : cycNext d hd i ≠ cycNext d hd j := fun h => hij (cycNext_inj hd h)
    simp [hij, hne]

/-- Cyclic-shift monodromy matrix `M_d = Pᵀ diag(1 - η λ_i)` for arbitrary `d ≥ 1`. -/
def cycMonoMat {d : ℕ} (hd : 0 < d) (η : ℝ) (lam : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (signedCycShiftMat d hd)ᵀ * Matrix.diagonal (fun i => 1 - η * lam i)

/-- **O43 Theorem 2a (Arbitrary-`d` Exact Cyclic-Shift Monodromy & Geometric-Mean EoS Trichotomy)**:
For ALL `d ≥ 1`, ALL `η : ℝ`, and ALL eigenvalue spectra `lam : Fin d → ℝ`, letting
`s = if Even d then -1 else 1` and `μ = ∏ i, |1 - η lam i|`:
1. `M_d^d = (s * ∏ i, (1 - η lam i)) • I_d`;
2. Exact block-norm law `‖M_d^{k d} x₀‖₂² = μ^{2k} ‖x₀‖₂²` for all `k, x₀`;
3. `μ < 1`: global geometric convergence `‖M_d^t x₀‖₂² → 0`;
4. `μ = 1`: exact norm preservation `‖M_d^{k d} x₀‖₂² = ‖x₀‖₂²` and `M_d^{2 d k} x₀ = x₀`;
5. `μ > 1`: geometric explosion `‖M_d^{k d} x₀‖₂² → +∞` for all `x₀ ≠ 0`. -/
theorem cyclic_rotating_eos_iff {d : ℕ} (hd : 0 < d) (η : ℝ) (lam : Fin d → ℝ) :
    let M := cycMonoMat hd η lam
    let s : ℝ := if Even d then -1 else 1
    let p : ℝ := ∏ i : Fin d, (1 - η * lam i)
    let μ : ℝ := ∏ i : Fin d, |1 - η * lam i|
    M ^ d = (s * p) • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    (∀ x₀ k, dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) =
      μ ^ (2 * k) * dotProduct x₀ x₀) ∧
    (μ < 1 → ∀ x₀, Tendsto (fun t => dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀))
      atTop (𝓝 0)) ∧
    (μ = 1 → ∀ x₀ k,
      dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) = dotProduct x₀ x₀ ∧
      (M ^ (2 * d * k)).mulVec x₀ = x₀) ∧
    (1 < μ → ∀ x₀, 0 < dotProduct x₀ x₀ →
      Tendsto (fun k => dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀))
        atTop atTop) := by
  intro M s p μ
  have hM_mulVec : ∀ (v : Fin d → ℝ) (i : Fin d),
      M.mulVec v i = (if Even d ∧ i.val = 0 then (-1 : ℝ) else 1) *
        ((1 - η * lam (cycNext d hd i)) * v (cycNext d hd i)) := by
    intro v i
    simp only [M, cycMonoMat, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, signedCycShiftMat, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (cycNext d hd i)]
    · rw [Finset.sum_eq_single (cycNext d hd i)]
      · simp only [↓reduceIte, mul_assoc]
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have h0 : ∀ l : Fin d,
          (if l = cycNext d hd i then (if Even d ∧ i.val = 0 then (-1 : ℝ) else 1) else 0) *
          (if l = j then 1 - η * lam l else 0) = 0 := by
        intro l
        by_cases hli : l = cycNext d hd i
        · subst hli; simp [hj.symm]
        · simp [hli]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Track M^m action explicitly
  let shift (m : ℕ) (i : Fin d) : Fin d := ⟨(i.val + m) % d, Nat.mod_lt _ hd⟩
  let sgn (i : Fin d) : ℝ := if Even d ∧ i.val = 0 then -1 else 1
  have hMk : ∀ (m : ℕ) (v : Fin d → ℝ) (i : Fin d),
      (M ^ m).mulVec v i =
        (∏ r ∈ Finset.range m, sgn (shift r i) * (1 - η * lam (shift (r + 1) i))) *
        v (shift m i) := by
    intro m
    induction m with
    | zero =>
        intro v i
        have hs0 : shift 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        simp [hs0]
    | succ m ih =>
        intro v i
        rw [pow_succ', ← Matrix.mulVec_mulVec, hM_mulVec, ih]
        have hsh : ∀ r : ℕ, shift r (cycNext d hd i) = shift (r + 1) i := by
          intro r; apply Fin.ext; dsimp only [shift, cycNext]
          rw [Nat.mod_add_mod]; congr 1; omega
        rw [Finset.prod_range_succ']
        have hprod_eq : ∏ r ∈ Finset.range m, sgn (shift r (cycNext d hd i)) *
              (1 - η * lam (shift (r + 1) (cycNext d hd i))) =
            ∏ r ∈ Finset.range m, sgn (shift (r + 1) i) * (1 - η * lam (shift (r + 2) i)) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [hsh r, hsh (r + 1)]
        have hv_eq : shift m (cycNext d hd i) = shift (m + 1) i := hsh m
        have h0_eq : shift 0 i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        have h1_eq : shift 1 i = cycNext d hd i := rfl
        rw [hprod_eq, hv_eq, h0_eq, h1_eq]
        dsimp only [sgn]; ring
  have hMd : M ^ d = (s * p) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have hv := hMk d (Pi.single j 1) i
    have hlhs : (M ^ d).mulVec (Pi.single j 1) i = (M ^ d) i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hlhs] at hv
    rw [hv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hshift_d : shift d i = i := by
      apply Fin.ext; dsimp only [shift]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hshift_d]
    have hbij : Function.Bijective (fun r : Fin d => shift r.val i) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      have h := congrArg Fin.val hab
      dsimp only [shift] at h
      rw [Nat.add_comm i.val a.val, Nat.add_comm i.val b.val] at h
      exact Fin.ext (add_mod_inj a.isLt b.isLt h)
    have hbij1 : Function.Bijective (fun r : Fin d => shift (r.val + 1) i) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro a b hab
      have h := congrArg Fin.val hab
      dsimp only [shift] at h
      rw [show i.val + (a.val + 1) = a.val + (i.val + 1) by omega,
          show i.val + (b.val + 1) = b.val + (i.val + 1) by omega] at h
      exact Fin.ext (add_mod_inj a.isLt b.isLt h)
    have hsgn_prod : ∏ r ∈ Finset.range d, sgn (shift r i) = s := by
      rw [← Fin.prod_univ_eq_prod_range]
      change ∏ r : Fin d, sgn (Equiv.ofBijective (fun r : Fin d => shift r.val i) hbij r) = s
      rw [Equiv.prod_comp (Equiv.ofBijective (fun r : Fin d => shift r.val i) hbij) sgn]
      dsimp only [sgn, s]
      let z : Fin d := ⟨0, hd⟩
      rw [Finset.prod_eq_single z]
      · by_cases he : Even d <;> simp [z, he]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlam_prod : ∏ r ∈ Finset.range d, (1 - η * lam (shift (r + 1) i)) = p := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Equiv.prod_comp (Equiv.ofBijective _ hbij1) (fun k => 1 - η * lam k)
    rw [Finset.prod_mul_distrib, hsgn_prod, hlam_prod]
    by_cases hij : i = j <;> simp [Pi.single_apply, hij]
  have hMkd : ∀ k : ℕ, M ^ (k * d) = (s * p) ^ k • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    intro k; rw [mul_comm, pow_mul, hMd, smul_pow, one_pow]
  have hμ_eq : |s * p| = μ := by
    rw [abs_mul]
    have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
    rw [hs_abs, one_mul, Finset.abs_prod]
  have hnorm_kd : ∀ x₀ k, dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀) =
      μ ^ (2 * k) * dotProduct x₀ x₀ := by
    intro x₀ k
    rw [hMkd k, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hpow : (s * p) ^ k * (s * p) ^ k = μ ^ (2 * k) := by
      rw [← mul_pow, ← sq, ← sq_abs, hμ_eq, ← pow_mul]
    rw [hpow]
  refine ⟨hMd, hnorm_kd, ?_, ?_, ?_⟩
  · intro hμ x₀
    have hμ_nn : 0 ≤ μ := Finset.prod_nonneg fun i _ => abs_nonneg _
    set C : ℝ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i : Fin d => (1 - η * lam i) ^ 2)
    have hC_ge0 : 0 ≤ C := (sq_nonneg _).trans (Finset.le_sup' (fun i : Fin d => (1 - η * lam i) ^ 2) (Finset.mem_univ ⟨0, hd⟩))
    set B : ℝ := max C 1
    have hB_ge1 : 1 ≤ B := le_max_right C 1
    have hM_step : ∀ v : Fin d → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ B * dotProduct v v := by
      intro v
      have hsum : dotProduct (M.mulVec v) (M.mulVec v) =
          ∑ i : Fin d, (1 - η * lam (cycNext d hd i)) ^ 2 * v (cycNext d hd i) ^ 2 := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hM_mulVec v i]
        by_cases he : Even d ∧ i.val = 0 <;> simp [he] <;> ring
      rw [hsum]
      calc ∑ i : Fin d, (1 - η * lam (cycNext d hd i)) ^ 2 * v (cycNext d hd i) ^ 2
          ≤ ∑ i : Fin d, B * v (cycNext d hd i) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact (Finset.le_sup' (fun k : Fin d => (1 - η * lam k) ^ 2)
              (Finset.mem_univ (cycNext d hd i))).trans (le_max_left C 1)
        _ = B * ∑ i : Fin d, v (cycNext d hd i) ^ 2 := (Finset.mul_sum ..).symm
        _ = B * dotProduct v v := by
            congr 1
            have hbij : Function.Bijective (cycNext d hd) :=
              (Fintype.bijective_iff_injective_and_card _).mpr ⟨cycNext_inj hd, rfl⟩
            change ∑ i : Fin d, v (Equiv.ofBijective (cycNext d hd) hbij i) ^ 2 = dotProduct v v
            rw [Equiv.sum_comp (Equiv.ofBijective (cycNext d hd) hbij) (fun k => v k ^ 2)]
            simp [dotProduct, sq]
    have hM_rem : ∀ r (v : Fin d → ℝ),
        dotProduct ((M ^ r).mulVec v) ((M ^ r).mulVec v) ≤ B ^ r * dotProduct v v := by
      intro r
      induction r with
      | zero => intro v; simp
      | succ r ih =>
          intro v; rw [pow_succ', ← Matrix.mulVec_mulVec]
          refine (hM_step _).trans ?_
          rw [pow_succ']
          exact (mul_le_mul_of_nonneg_left (ih v) (by linarith)).trans_eq (by ring)
    have hbound : ∀ t : ℕ,
        dotProduct ((M ^ t).mulVec x₀) ((M ^ t).mulVec x₀) ≤
        B ^ d * dotProduct x₀ x₀ * (μ ^ 2) ^ (t / d) := by
      intro t
      have hdecomp : t = t % d + (t / d) * d := (Nat.mod_add_div' t d).symm
      conv_lhs => rw [hdecomp, pow_add, ← Matrix.mulVec_mulVec]
      refine (hM_rem (t % d) _).trans ?_
      rw [hnorm_kd x₀ (t / d)]
      have hBr : B ^ (t % d) ≤ B ^ d :=
        pow_le_pow_right₀ hB_ge1 (Nat.mod_lt t hd).le
      have hpow : μ ^ (2 * (t / d)) = (μ ^ 2) ^ (t / d) := pow_mul μ 2 (t / d)
      rw [hpow]
      have hnn : 0 ≤ (μ ^ 2) ^ (t / d) * dotProduct x₀ x₀ :=
        mul_nonneg (pow_nonneg (sq_nonneg μ) _) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      calc B ^ (t % d) * ((μ ^ 2) ^ (t / d) * dotProduct x₀ x₀)
          ≤ B ^ d * ((μ ^ 2) ^ (t / d) * dotProduct x₀ x₀) :=
            mul_le_mul_of_nonneg_right hBr hnn
        _ = B ^ d * dotProduct x₀ x₀ * (μ ^ 2) ^ (t / d) := by ring
    have hdiv_top : Tendsto (fun t : ℕ => t / d) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b * d, fun t ht => by
        exact Nat.le_div_iff_mul_le hd |>.mpr ht⟩
    have htop : Tendsto (fun t : ℕ => B ^ d * dotProduct x₀ x₀ * (μ ^ 2) ^ (t / d)) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg μ) (by nlinarith)).comp hdiv_top
      simpa using hpow.const_mul (B ^ d * dotProduct x₀ x₀)
    exact squeeze_zero (fun t => Finset.sum_nonneg fun i _ => mul_self_nonneg _) hbound htop
  · intro hμ x₀ k
    refine ⟨by rw [hnorm_kd x₀ k, hμ, one_pow, one_mul], ?_⟩
    have hsq1 : (s * p) ^ 2 = 1 := by rw [← sq_abs, hμ_eq, hμ]; norm_num
    rw [show 2 * d * k = (2 * k) * d by ring, hMkd (2 * k), pow_mul, hsq1, one_pow, one_smul,
      Matrix.one_mulVec]
  · intro hμ x₀ hx₀
    have heq : (fun k => dotProduct ((M ^ (k * d)).mulVec x₀) ((M ^ (k * d)).mulVec x₀)) =
        (fun k => (μ ^ 2) ^ k * dotProduct x₀ x₀) :=
      funext fun k => by rw [hnorm_kd x₀ k, pow_mul]
    rw [heq]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)).atTop_mul_const hx₀

/-- **O43 Theorem 2b (Arbitrary-`d` Super-EoS Exact `d`-Step Deadbeat)**:
If ANY eigenmode satisfies `lam i₀ = 1`, then at `η = 1` (arbitrarily far above static EoS
`2 / max_i lam_i`!), cyclic-shift rotating-eigenbasis GD hits **`x_d = 0` identically**! -/
theorem cyclic_rotating_eos_super_deadbeat {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ)
    {i₀ : Fin d} (h1 : lam i₀ = 1) (x₀ : Fin d → ℝ) :
    (cycMonoMat hd 1 lam ^ d).mulVec x₀ = 0 := by
  have hMd := (cyclic_rotating_eos_iff hd 1 lam).1
  rw [hMd]
  have hp0 : ∏ i : Fin d, (1 - (1 : ℝ) * lam i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [h1]; ring)
  rw [hp0, mul_zero, zero_smul, Matrix.zero_mulVec]

/-! ### 3. Arbitrary-Dimension `d ≥ 1` Exact Coupled Bilinear EoS Dynamics -/

/-- Bilinear factorization loss `L(a, b) = ½ (⟪a, b⟫ - z)²` on `ℝ^d × ℝ^d`. -/
noncomputable def bilinearVecLoss {d : ℕ} (z : ℝ) (a b : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct a b - z) ^ 2

/-- Scalar residual `r = ⟪a, b⟫ - z`. -/
def bilinearRes {d : ℕ} (z : ℝ) (a b : Fin d → ℝ) : ℝ := dotProduct a b - z

/-- Gauss–Newton sharpness `S = ‖a‖₂² + ‖b‖₂²`. -/
def bilinearSharp {d : ℕ} (a b : Fin d → ℝ) : ℝ := dotProduct a a + dotProduct b b

/-- Layer imbalance `C = ‖a‖₂² - ‖b‖₂²`. -/
def bilinearImb {d : ℕ} (a b : Fin d → ℝ) : ℝ := dotProduct a a - dotProduct b b

/-- Diagonalized hyperbolic coordinates `α = ‖a + b‖₂² / 2`, `β = ‖a - b‖₂² / 2`. -/
noncomputable def bilinearAlpha {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  dotProduct (a + b) (a + b) / 2

noncomputable def bilinearBeta {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  dotProduct (a - b) (a - b) / 2

/-- One discrete GD step on `L(a, b) = ½ (⟪a, b⟫ - z)²`. -/
def bilinearVecStep {d : ℕ} (η z : ℝ) (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  let r := bilinearRes z p.1 p.2
  (p.1 - (η * r) • p.2, p.2 - (η * r) • p.1)

/-- `t`-step discrete GD trajectory on `L(a, b) = ½ (⟪a, b⟫ - z)²`. -/
def bilinearVecIter {d : ℕ} (η z : ℝ) (a₀ b₀ : Fin d → ℝ) : ℕ → (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (a₀, b₀)
  | t + 1 => bilinearVecStep η z (bilinearVecIter η z a₀ b₀ t)

/-- **O43 Theorem 3a (Exact `HasDerivAt` Gradients of `bilinearVecLoss`)**. -/
theorem hasDerivAt_bilinearVecLoss {d : ℕ} (z : ℝ) (a b : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s => bilinearVecLoss z (Function.update a i s) b)
      (bilinearRes z a b * b i) (a i) ∧
    HasDerivAt (fun s => bilinearVecLoss z a (Function.update b i s))
      (bilinearRes z a b * a i) (b i) := by
  constructor
  · have hlin : HasDerivAt (fun s => dotProduct (Function.update a i s) b - z) (b i) (a i) := by
      have heq : (fun s => dotProduct (Function.update a i s) b - z) =
          (fun s => (s - a i) * b i + (dotProduct a b - z)) := by
        ext s; simp only [dotProduct]
        have := Finset.add_sum_erase Finset.univ (fun j => Function.update a i s j * b j) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun j => a j * b j) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, Function.update a i s j * b j =
            ∑ j ∈ Finset.univ.erase i, a j * b j :=
          Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        simp only [Function.update_self] at this
        linarith
      rw [heq]
      simpa using (((hasDerivAt_id (a i)).sub_const (a i)).mul_const (b i)).add_const
        (dotProduct a b - z)
    have hsq := ((hlin.pow 2).const_mul (1 / 2 : ℝ))
    convert hsq using 1
    simp [bilinearRes]; ring
  · have hlin : HasDerivAt (fun s => dotProduct a (Function.update b i s) - z) (a i) (b i) := by
      have heq : (fun s => dotProduct a (Function.update b i s) - z) =
          (fun s => (s - b i) * a i + (dotProduct a b - z)) := by
        ext s; simp only [dotProduct]
        have := Finset.add_sum_erase Finset.univ (fun j => a j * Function.update b i s j) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun j => a j * b j) (Finset.mem_univ i)
        have hrest : ∑ j ∈ Finset.univ.erase i, a j * Function.update b i s j =
            ∑ j ∈ Finset.univ.erase i, a j * b j :=
          Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        simp only [Function.update_self] at this
        linarith
      rw [heq]
      simpa using (((hasDerivAt_id (b i)).sub_const (b i)).mul_const (a i)).add_const
        (dotProduct a b - z)
    have hsq := ((hlin.pow 2).const_mul (1 / 2 : ℝ))
    convert hsq using 1
    simp [bilinearRes]; ring

/-- **O43 Theorem 3b (Exact Closed Macroscopic & Hyperbolic Reduction, ALL `d ≥ 1`)**:
With zero approximation and zero dimension restriction, every GD step obeys:
1. `α' = (1 - η r)² α`, `β' = (1 + η r)² β`;
2. `P' = (1 - η² r²)² P` (`P = α β`);
3. `C' = (1 - η² r²) C` (exact discrete-time self-balancing!);
4. `S' = S + η r² (η S - 4) - 4 η z r`;
5. `r' = (1 - η S) r + η² r² (r + z)`;
6. Algebraic identities `S = α + β`, `2 (r + z) = α - β`, `S² = 4 P + 4 (r + z)²`, `2 |r + z| ≤ S`. -/
theorem bilinearVec_exact_macro_step {d : ℕ} (η z : ℝ) (a b : Fin d → ℝ) :
    let (a', b') := bilinearVecStep η z (a, b)
    let r := bilinearRes z a b
    let S := bilinearSharp a b
    let C := bilinearImb a b
    let α := bilinearAlpha a b
    let β := bilinearBeta a b
    bilinearAlpha a' b' = (1 - η * r) ^ 2 * α ∧
    bilinearBeta a' b' = (1 + η * r) ^ 2 * β ∧
    bilinearAlpha a' b' * bilinearBeta a' b' = (1 - η ^ 2 * r ^ 2) ^ 2 * (α * β) ∧
    bilinearImb a' b' = (1 - η ^ 2 * r ^ 2) * C ∧
    bilinearSharp a' b' = S + η * r ^ 2 * (η * S - 4) - 4 * η * z * r ∧
    bilinearRes z a' b' = (1 - η * S) * r + η ^ 2 * r ^ 2 * (r + z) ∧
    S = α + β ∧ 2 * (r + z) = α - β ∧ S ^ 2 = 4 * (α * β) + 4 * (r + z) ^ 2 ∧
    2 * |r + z| ≤ S := by
  dsimp only
  set p := bilinearVecStep η z (a, b)
  set r := bilinearRes z a b
  set S := bilinearSharp a b
  set C := bilinearImb a b
  set α := bilinearAlpha a b
  set β := bilinearBeta a b
  have hsum_eq : p.1 + p.2 = (1 - η * r) • (a + b) := by
    ext i; simp [p, bilinearVecStep, r]; ring
  have hdiff_eq : p.1 - p.2 = (1 + η * r) • (a - b) := by
    ext i; simp [p, bilinearVecStep, r]; ring
  have hα' : bilinearAlpha p.1 p.2 = (1 - η * r) ^ 2 * α := by
    dsimp only [α, bilinearAlpha]
    rw [hsum_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hβ' : bilinearBeta p.1 p.2 = (1 + η * r) ^ 2 * β := by
    dsimp only [β, bilinearBeta]
    rw [hdiff_eq, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hP' : bilinearAlpha p.1 p.2 * bilinearBeta p.1 p.2 = (1 - η ^ 2 * r ^ 2) ^ 2 * (α * β) := by
    rw [hα', hβ']; ring
  have hdot_ab : dotProduct a b = dotProduct b a := dotProduct_comm a b
  have hα_exp : α = (dotProduct a a + 2 * dotProduct a b + dotProduct b b) / 2 := by
    dsimp only [α, bilinearAlpha]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hdot_ab]; ring
  have hβ_exp : β = (dotProduct a a - 2 * dotProduct a b + dotProduct b b) / 2 := by
    dsimp only [β, bilinearBeta]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hdot_ab]; ring
  have hS_eq : S = α + β := by rw [hα_exp, hβ_exp]; dsimp only [S, bilinearSharp]; ring
  have hrz_eq : 2 * (r + z) = α - β := by rw [hα_exp, hβ_exp]; dsimp only [r, bilinearRes]; ring
  have hS_sq : S ^ 2 = 4 * (α * β) + 4 * (r + z) ^ 2 := by
    rw [hS_eq, ← show (2 * (r + z)) ^ 2 = 4 * (r + z) ^ 2 by ring, hrz_eq]; ring
  have hα_nn : 0 ≤ α := by
    dsimp only [α, bilinearAlpha]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
  have hβ_nn : 0 ≤ β := by
    dsimp only [β, bilinearBeta]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
  have h2abs : 2 * |r + z| ≤ S := by
    have : |2 * (r + z)| ≤ S := by
      rw [hrz_eq, hS_eq, abs_le]; constructor <;> linarith
    simpa [abs_mul] using this
  have hC' : bilinearImb p.1 p.2 = (1 - η ^ 2 * r ^ 2) * C := by
    dsimp only [C, bilinearImb]
    change dotProduct (a - (η * r) • b) (a - (η * r) • b) -
        dotProduct (b - (η * r) • a) (b - (η * r) • a) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hdot_ab]
    ring
  have hS' : bilinearSharp p.1 p.2 = S + η * r ^ 2 * (η * S - 4) - 4 * η * z * r := by
    have hSp : bilinearSharp p.1 p.2 = bilinearAlpha p.1 p.2 + bilinearBeta p.1 p.2 := by
      dsimp only [bilinearSharp, bilinearAlpha, bilinearBeta]
      rw [add_dotProduct, dotProduct_add, dotProduct_add,
        sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p.2 p.1]; ring
    rw [hSp, hα', hβ']
    calc (1 - η * r) ^ 2 * α + (1 + η * r) ^ 2 * β
        = (1 + η ^ 2 * r ^ 2) * (α + β) - 2 * η * r * (α - β) := by ring
      _ = (1 + η ^ 2 * r ^ 2) * S - 2 * η * r * (2 * (r + z)) := by rw [← hS_eq, ← hrz_eq]
      _ = S + η * r ^ 2 * (η * S - 4) - 4 * η * z * r := by ring
  have hr' : bilinearRes z p.1 p.2 = (1 - η * S) * r + η ^ 2 * r ^ 2 * (r + z) := by
    have h1 : 2 * (bilinearRes z p.1 p.2 + z) = bilinearAlpha p.1 p.2 - bilinearBeta p.1 p.2 := by
      dsimp only [bilinearRes, bilinearAlpha, bilinearBeta]
      rw [add_dotProduct, dotProduct_add, dotProduct_add,
        sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm p.2 p.1]; ring
    rw [hα', hβ'] at h1
    have h2 : 2 * (bilinearRes z p.1 p.2 + z) =
        (1 + η ^ 2 * r ^ 2) * (α - β) - 2 * η * r * (α + β) := by
      rw [h1]; ring
    rw [← hS_eq, ← hrz_eq] at h2
    linarith
  exact ⟨hα', hβ', hP', hC', hS', hr', hS_eq, hrz_eq, hS_sq, h2abs⟩

/-- **O43 Theorem 3c (Unconditional Global `z = 0` Bilinear EoS Self-Stabilization, ALL `d ≥ 1`)**:
For ALL `d ≥ 1`, ALL `η > 0`, and ALL `(a₀, b₀)` with `0 < η S₀ < 4` and `r₀ ≠ 0`:
1. Sharpness is monotonically non-increasing (`S_{t+1} ≤ S_t < 4/η`), strictly decreasing while `r_t ≠ 0`;
2. Total oscillation energy obeys `∑_{t<T} r_t² ≤ S₀ / (η (4 - η S₀))`;
3. Global convergence `r_t → 0` and `L(a_t, b_t) → 0`;
4. **Exact Edge of Stability**: `∃ S_∞ ∈ [0, 4/η), S_t → S_∞` and if `∀ t, r_t ≠ 0` then **`S_∞ ≤ 2/η`**!
5. **Strict discrete self-balancing**: if `η S₀ < 2√2`, then `|C_{t+1}| ≤ |C_t|` (strict when `r_t ≠ 0 ∧ C_t ≠ 0`). -/
theorem bilinear_z0_eos_self_stabilization {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) (_hS0_pos : 0 < bilinearSharp a₀ b₀)
    (hS0_lt : η * bilinearSharp a₀ b₀ < 4) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    (∀ t, 0 ≤ S t ∧ S (t + 1) ≤ S t ∧ (r t ≠ 0 → S (t + 1) < S t)) ∧
    (∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ S 0 / (η * (4 - η * S 0))) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun t => bilinearVecLoss 0 (traj t).1 (traj t).2) atTop (𝓝 0) ∧
    (∃ S_inf : ℝ, 0 ≤ S_inf ∧ S_inf ≤ S 0 ∧ Tendsto S atTop (𝓝 S_inf) ∧
      ((∀ t, r t ≠ 0) → S_inf ≤ 2 / η)) ∧
    (η * S 0 < 2 * Real.sqrt 2 →
      ∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|)) := by
  intro traj r S C
  have hS_nn : ∀ t, 0 ≤ S t := fun t =>
    add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hstep : ∀ t, S (t + 1) = S t + η * r t ^ 2 * (η * S t - 4) ∧
      r (t + 1) = (1 - η * S t + η ^ 2 * r t ^ 2) * r t ∧
      C (t + 1) = (1 - η ^ 2 * r t ^ 2) * C t ∧
      2 * |r t| ≤ S t := by
    intro t
    have hm := bilinearVec_exact_macro_step η 0 (traj t).1 (traj t).2
    refine ⟨by simpa [traj, bilinearVecIter, S, r] using hm.2.2.2.2.1,
      by have h := hm.2.2.2.2.2.1; change r (t + 1) = (1 - η * S t) * r t + η ^ 2 * r t ^ 2 * (r t + 0) at h; linarith,
      by simpa [traj, bilinearVecIter, C, r] using hm.2.2.2.1,
      by simpa [traj, bilinearVecIter, S, r] using hm.2.2.2.2.2.2.2.2.2⟩
  have hS0_eq : S 0 = bilinearSharp a₀ b₀ := rfl
  have hS0_lt' : η * S 0 < 4 := by rwa [hS0_eq]
  have hmono_le0 : ∀ t, S (t + 1) ≤ S t ∧ (r t ≠ 0 → S (t + 1) < S t) ∧ S t ≤ S 0 := by
    intro t
    induction t with
    | zero =>
        have hs := (hstep 0).1
        have hdrop : η * r 0 ^ 2 * (η * S 0 - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (sq_nonneg _)) (by linarith)
        refine ⟨by linarith, fun hr => ?_, le_rfl⟩
        have hlt : η * r 0 ^ 2 * (η * S 0 - 4) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hη (sq_pos_of_ne_zero hr)) (by linarith)
        linarith
    | succ t ih =>
        have hSt_lt : η * S (t + 1) < 4 := by nlinarith [ih.1, ih.2.2, hS0_lt']
        have hs := (hstep (t + 1)).1
        have hdrop : η * r (t + 1) ^ 2 * (η * S (t + 1) - 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (sq_nonneg _)) (by linarith)
        refine ⟨by linarith, fun hr => ?_, ih.1.trans ih.2.2⟩
        have hlt : η * r (t + 1) ^ 2 * (η * S (t + 1) - 4) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hη (sq_pos_of_ne_zero hr)) (by linarith)
        linarith
  have hmono_all : ∀ t, 0 ≤ S t ∧ S (t + 1) ≤ S t ∧ (r t ≠ 0 → S (t + 1) < S t) :=
    fun t => ⟨hS_nn t, (hmono_le0 t).1, (hmono_le0 t).2.1⟩
  have hanti : Antitone S := antitone_nat_of_succ_le fun t => (hmono_all t).2.1
  have hbdd : BddBelow (Set.range S) := ⟨0, fun _ ⟨t, ht⟩ => ht ▸ hS_nn t⟩
  have hS_tend : Tendsto S atTop (𝓝 (⨅ t, S t)) := tendsto_atTop_ciInf hanti hbdd
  set S_inf := ⨅ t, S t
  have hS_inf_nn : 0 ≤ S_inf := le_ciInf hS_nn
  have hS_inf_le0 : S_inf ≤ S 0 := ciInf_le hbdd 0
  have henergy : ∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ S 0 / (η * (4 - η * S 0)) := by
    intro T
    have hgap_pos : 0 < η * (4 - η * S 0) := mul_pos hη (by linarith)
    have htel : η * (4 - η * S 0) * ∑ t ∈ Finset.range T, r t ^ 2 ≤ S 0 - S T := by
      induction T with
      | zero => simp
      | succ T ih =>
          rw [Finset.sum_range_succ, mul_add]
          have h1 := (hstep T).1
          have h2 : η * S T ≤ η * S 0 := mul_le_mul_of_nonneg_left (hmono_le0 T).2.2 hη.le
          have h3 : η * (4 - η * S 0) * r T ^ 2 ≤ S T - S (T + 1) := by
            calc η * (4 - η * S 0) * r T ^ 2
                ≤ η * (4 - η * S T) * r T ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hη.le)
                    (sq_nonneg _)
              _ = S T - S (T + 1) := by rw [h1]; ring
          linarith
    rw [le_div_iff₀ hgap_pos]; linarith [hS_nn T]
  have hsum_bdd : Summable (fun t => r t ^ 2) :=
    summable_of_sum_range_le (fun t => sq_nonneg _) henergy
  have hr_sq_tend : Tendsto (fun t => r t ^ 2) atTop (𝓝 0) := hsum_bdd.tendsto_atTop_zero
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t => Real.sqrt (r t ^ 2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr_sq_tend
    exact hsq.congr fun t => Real.sqrt_sq_eq_abs (r t)
  have hL_tend : Tendsto (fun t => bilinearVecLoss 0 (traj t).1 (traj t).2) atTop (𝓝 0) := by
    have : (fun t => bilinearVecLoss 0 (traj t).1 (traj t).2) = fun t => (1 / 2 : ℝ) * r t ^ 2 :=
      funext fun t => rfl
    rw [this]; simpa using hr_sq_tend.const_mul (1 / 2 : ℝ)
  have hS_inf_le_eos : (∀ t, r t ≠ 0) → S_inf ≤ 2 / η := by
    intro hr_ne
    by_contra hgt
    push_neg at hgt
    set δ := S_inf - 2 / η
    have hδ_pos : 0 < δ := by linarith
    have hev : ∀ᶠ t in atTop, η ^ 2 * r t ^ 2 < η * δ := by
      have ht : Tendsto (fun t => η ^ 2 * r t ^ 2) atTop (𝓝 0) := by
        simpa using hr_sq_tend.const_mul (η ^ 2)
      exact ht.eventually (gt_mem_nhds (mul_pos hη hδ_pos))
    rcases eventually_atTop.mp hev with ⟨T, hT⟩
    have hgrow : ∀ k : ℕ, |r T| ≤ |r (T + k)| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          have hSt : S_inf ≤ S (T + k) := ciInf_le hbdd (T + k)
          have hsmall : η ^ 2 * r (T + k) ^ 2 < η * δ := hT (T + k) (by omega)
          have hfac : 1 - η * S (T + k) + η ^ 2 * r (T + k) ^ 2 < -1 := by
            have h1 : η * S_inf = 2 + η * δ := by dsimp only [δ]; field_simp [hη.ne']; ring
            nlinarith [mul_le_mul_of_nonneg_left hSt hη.le]
          have hstep_abs : |r (T + k)| ≤ |r (T + k + 1)| := by
            rw [(hstep (T + k)).2.1, abs_mul]
            have hf1 : 1 ≤ |1 - η * S (T + k) + η ^ 2 * r (T + k) ^ 2| := by
              rw [abs_of_neg (by linarith)]; linarith
            nlinarith [abs_nonneg (r (T + k))]
          exact ih.trans (by simpa [Nat.add_assoc] using hstep_abs)
    have habs0 : Tendsto (fun k => |r (k + T)|) atTop (𝓝 0) := by
      simpa [abs_zero] using hr_tend.abs.comp (tendsto_add_atTop_nat T)
    have hle0 : |r T| ≤ 0 := ge_of_tendsto habs0
      (Eventually.of_forall fun k => by simpa [Nat.add_comm] using hgrow k)
    exact hr_ne T (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
  have hC_bal : η * S 0 < 2 * Real.sqrt 2 →
      ∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|) := by
    intro hlt t
    have hSt_lt : η * S t < 2 * Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_left (hmono_le0 t).2.2 hη.le).trans_lt hlt
    have hr_sq_lt : η ^ 2 * r t ^ 2 < 2 := by
      have h1 : η * |r t| < Real.sqrt 2 := by
        have := (hstep t).2.2.2
        have h2 : η * (2 * |r t|) ≤ η * S t := mul_le_mul_of_nonneg_left this hη.le
        linarith
      have h2 := sq_lt_sq' (by linarith [mul_nonneg hη.le (abs_nonneg (r t)), Real.sqrt_nonneg 2]) h1
      rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)] at h2
      exact h2
    have hfac_le : |1 - η ^ 2 * r t ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (η * r t)]⟩
    refine ⟨?_, fun hr hC => ?_⟩
    · rw [(hstep t).2.2.1, abs_mul]
      exact (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)).trans_eq (one_mul _)
    · rw [(hstep t).2.2.1, abs_mul]
      have hfac_lt : |1 - η ^ 2 * r t ^ 2| < 1 :=
        abs_lt.mpr ⟨by linarith, by nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_ne_zero hr)]⟩
      exact (mul_lt_mul_of_pos_right hfac_lt (abs_pos.mpr hC)).trans_eq (one_mul _)
  exact ⟨hmono_all, henergy, hr_tend, hL_tend, ⟨S_inf, hS_inf_nn, hS_inf_le0, hS_tend, hS_inf_le_eos⟩, hC_bal⟩

/-- **O43 Theorem 3d (Exact `4/η` Explosion Threshold & Balanced Trichotomy, ALL `d ≥ 1`)**:
1. Whenever `η S_t > 4` and `r_t ≠ 0`, `S_{t+1} > S_t` strictly (sharpness cannot self-stabilize);
2. For any balanced point `a₀ = b₀` (`S₀ = 2 r₀ > 0`), `z = 0` obeys the exact trichotomy:
   `η S₀ < 4` → converges to `0`; `η S₀ = 4` → exact fixed point forever;
   `η S₀ > 4` → strict monotone divergence `r_t → +∞`! -/
theorem bilinear_z0_sharp_4_over_eta_boundary {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a₀ b₀ : Fin d → ℝ) :
    let traj := bilinearVecIter η 0 a₀ b₀
    let r := fun t => bilinearRes 0 (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    (∀ t, 4 < η * S t → r t ≠ 0 → S t < S (t + 1)) ∧
    (a₀ = b₀ → 0 < r 0 →
      (η * S 0 = 4 → ∀ t, r t = r 0 ∧ S t = 4 / η) ∧
      (4 < η * S 0 → (∀ t, r t < r (t + 1) ∧ S t < S (t + 1)) ∧
        Tendsto r atTop atTop)) := by
  intro traj r S
  have hS_inc : ∀ t, 4 < η * S t → r t ≠ 0 → S t < S (t + 1) := by
    intro t hgt hr
    have hm := (bilinearVec_exact_macro_step η 0 (traj t).1 (traj t).2).2.2.2.2.1
    change S (t + 1) = S t + η * r t ^ 2 * (η * S t - 4) - 4 * η * 0 * r t at hm
    have hpos : 0 < η * r t ^ 2 * (η * S t - 4) :=
      mul_pos (mul_pos hη (sq_pos_of_ne_zero hr)) (by linarith)
    linarith
  refine ⟨hS_inc, fun hab hr0 => ?_⟩
  have hbal : ∀ t, (traj t).1 = (traj t).2 := by
    intro t; induction t with
    | zero => exact hab
    | succ t ih =>
        dsimp only [traj, bilinearVecIter, bilinearVecStep]
        rw [ih]
  have hSr : ∀ t, S t = 2 * r t := by
    intro t
    have h := hbal t
    dsimp only [S, r, bilinearSharp, bilinearRes]
    rw [h]; ring
  have hrec : ∀ t, r (t + 1) = (1 - η * r t) ^ 2 * r t := by
    intro t
    have hm := (bilinearVec_exact_macro_step η 0 (traj t).1 (traj t).2).2.2.2.2.2.1
    change r (t + 1) = (1 - η * S t) * r t + η ^ 2 * r t ^ 2 * (r t + 0) at hm
    rw [hm, hSr t]; ring
  constructor
  · intro heq t
    induction t with
    | zero => exact ⟨rfl, by field_simp [hη.ne']; linarith⟩
    | succ t ih =>
        have hr_eq : r (t + 1) = r 0 := by
          rw [hrec t, ih.1]
          have : η * r 0 = 2 := by rw [hSr 0] at heq; linarith
          rw [this]; ring
        exact ⟨hr_eq, by rw [hSr (t + 1), hr_eq, ← hSr 0]; field_simp [hη.ne']; linarith⟩
  · intro hgt
    have hr0_gt : 2 < η * r 0 := by rw [hSr 0] at hgt; linarith
    set q := (η * r 0 - 1) ^ 2
    have hq_gt1 : 1 < q := by nlinarith
    have hmono : ∀ t, r 0 ≤ r t ∧ r t < r (t + 1) ∧ q * r t ≤ r (t + 1) := by
      intro t
      induction t with
      | zero =>
          have h1 : (1 - η * r 0) ^ 2 = q := by dsimp only [q]; ring
          refine ⟨le_rfl, ?_, by rw [hrec 0, h1]⟩
          rw [hrec 0, h1]; nlinarith
      | succ t ih =>
          have hge : η * r 0 ≤ η * r (t + 1) :=
            mul_le_mul_of_nonneg_left (ih.1.trans ih.2.1.le) hη.le
          have hf : q ≤ (1 - η * r (t + 1)) ^ 2 := by dsimp only [q]; nlinarith
          have hr_pos : 0 < r (t + 1) := hr0.trans_le (ih.1.trans ih.2.1.le)
          refine ⟨ih.1.trans ih.2.1.le, ?_, ?_⟩
          · rw [hrec (t + 1)]; nlinarith
          · rw [hrec (t + 1)]; nlinarith
    refine ⟨fun t => ⟨(hmono t).2.1, by rw [hSr t, hSr (t + 1)]; linarith [(hmono t).2.1]⟩, ?_⟩
    have hpow : ∀ t, q ^ t * r 0 ≤ r t := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
          rw [pow_succ', mul_assoc]
          calc q * (q ^ t * r 0) ≤ q * r t := mul_le_mul_of_nonneg_left ih (by linarith)
            _ ≤ r (t + 1) := (hmono t).2.2
    exact tendsto_atTop_mono hpow ((tendsto_pow_atTop_atTop_of_one_lt hq_gt1).atTop_mul_const hr0)

/-- **O43 Theorem 3e (Below-EoS Strict Contraction, `z = 0`, ALL `d ≥ 1`)**:
Whenever `0 < η S < 2`, `|r'| ≤ max((1 - η S / 2)², η S - 1) · |r| < |r|` (for `r ≠ 0`). -/
theorem bilinear_z0_below_eos_contraction {d : ℕ} {η : ℝ} (hη : 0 < η)
    (a b : Fin d → ℝ) (hS_pos : 0 < bilinearSharp a b) (hS_lt : η * bilinearSharp a b < 2) :
    let (a', b') := bilinearVecStep η 0 (a, b)
    let s := η * bilinearSharp a b
    let ρ := max ((1 - s / 2) ^ 2) (s - 1)
    ρ < 1 ∧ |bilinearRes 0 a' b'| ≤ ρ * |bilinearRes 0 a b| := by
  dsimp only
  set p := bilinearVecStep η 0 (a, b)
  set r := bilinearRes 0 a b
  set S := bilinearSharp a b
  set s := η * S
  set ρ := max ((1 - s / 2) ^ 2) (s - 1)
  have hm := bilinearVec_exact_macro_step η 0 a b
  have hs_pos : 0 < s := mul_pos hη hS_pos
  have hr' : bilinearRes 0 p.1 p.2 = (1 - s + η ^ 2 * r ^ 2) * r := by
    have h := hm.2.2.2.2.2.1
    change bilinearRes 0 p.1 p.2 = (1 - η * S) * r + η ^ 2 * r ^ 2 * (r + 0) at h
    dsimp only [s]; linarith
  have hu_le : η ^ 2 * r ^ 2 ≤ s ^ 2 / 4 := by
    have h2 : η * (2 * |r|) ≤ s := mul_le_mul_of_nonneg_left (by simpa using hm.2.2.2.2.2.2.2.2.2) hη.le
    have hsq : (η * (2 * |r|)) ^ 2 ≤ s ^ 2 := by nlinarith [mul_nonneg hη.le (abs_nonneg r)]
    rw [mul_pow, mul_pow, sq_abs] at hsq; linarith
  have hρ_lt : ρ < 1 := max_lt (by nlinarith) (by linarith)
  have hfac_abs : |1 - s + η ^ 2 * r ^ 2| ≤ ρ := by
    rw [abs_le]; constructor
    · have : -(s - 1) ≤ 1 - s + η ^ 2 * r ^ 2 := by nlinarith [sq_nonneg (η * r)]
      linarith [le_max_right ((1 - s / 2) ^ 2) (s - 1)]
    · have : 1 - s + η ^ 2 * r ^ 2 ≤ (1 - s / 2) ^ 2 := by nlinarith
      exact this.trans (le_max_left _ _)
  refine ⟨hρ_lt, ?_⟩
  rw [hr', abs_mul]
  exact mul_le_mul_of_nonneg_right hfac_abs (abs_nonneg r)

/-- **O43 Theorem 3f (General Nonzero-Target `z > 0` Hyperbolic EoS Self-Stabilization, ALL `d ≥ 1`)**:
1. Along any step with `η² r² < 2`, the hyperbolic invariant `P = α β` strictly decreases
   (when `r ≠ 0, P > 0`) and `|C|` strictly shrinks (when `r ≠ 0, C ≠ 0`);
2. Along any trajectory staying in `η² r_t² ≤ c < 2`: `P_t ↓ P_∞ ≥ 0`, and if `P_∞ > 0` then
   `r_t → 0`, `L → 0`, `S_t → 2 √(P_∞ + z²)`, and if `∀ t, r_t ≠ 0` then **`S_∞ ≤ 2/η`**! -/
theorem bilinear_nonzero_target_hyperbolic_eos {d : ℕ} {η z c : ℝ}
    (hη : 0 < η) (_hz : 0 ≤ z) (hc : c < 2)
    (a₀ b₀ : Fin d → ℝ)
    (hbnd : ∀ t, η ^ 2 * (bilinearRes z (bilinearVecIter η z a₀ b₀ t).1
      (bilinearVecIter η z a₀ b₀ t).2) ^ 2 ≤ c) :
    let traj := bilinearVecIter η z a₀ b₀
    let r := fun t => bilinearRes z (traj t).1 (traj t).2
    let S := fun t => bilinearSharp (traj t).1 (traj t).2
    let C := fun t => bilinearImb (traj t).1 (traj t).2
    let P := fun t => bilinearAlpha (traj t).1 (traj t).2 * bilinearBeta (traj t).1 (traj t).2
    (∀ t, 0 ≤ P t ∧ P (t + 1) ≤ P t ∧ (r t ≠ 0 → 0 < P t → P (t + 1) < P t)) ∧
    (∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|)) ∧
    ∃ P_inf : ℝ, 0 ≤ P_inf ∧ Tendsto P atTop (𝓝 P_inf) ∧
      (0 < P_inf →
        Tendsto r atTop (𝓝 0) ∧
        Tendsto S atTop (𝓝 (2 * Real.sqrt (P_inf + z ^ 2))) ∧
        ((∀ t, r t ≠ 0) → 2 * Real.sqrt (P_inf + z ^ 2) ≤ 2 / η)) := by
  intro traj r S C P
  have hP_nn : ∀ t, 0 ≤ P t := fun t =>
    mul_nonneg (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num))
      (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num))
  have hstep : ∀ t, P (t + 1) = (1 - η ^ 2 * r t ^ 2) ^ 2 * P t ∧
      C (t + 1) = (1 - η ^ 2 * r t ^ 2) * C t ∧
      r (t + 1) = (1 - η * S t + η ^ 2 * r t * (r t + z)) * r t ∧
      S t ^ 2 = 4 * P t + 4 * (r t + z) ^ 2 ∧
      0 ≤ S t := by
    intro t
    have hm := bilinearVec_exact_macro_step η z (traj t).1 (traj t).2
    refine ⟨by simpa [traj, bilinearVecIter, P, r] using hm.2.2.1,
      by simpa [traj, bilinearVecIter, C, r] using hm.2.2.2.1,
      by have h := hm.2.2.2.2.2.1; change r (t + 1) = (1 - η * S t) * r t + η ^ 2 * r t ^ 2 * (r t + z) at h; linarith,
      by simpa [traj, bilinearVecIter, S, P, r] using hm.2.2.2.2.2.2.2.2.1,
      add_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Finset.sum_nonneg fun i _ => mul_self_nonneg _)⟩
  have hP_mono : ∀ t, 0 ≤ P t ∧ P (t + 1) ≤ P t ∧ (r t ≠ 0 → 0 < P t → P (t + 1) < P t) := by
    intro t
    have hlt2 : η ^ 2 * r t ^ 2 < 2 := (hbnd t).trans_lt hc
    have hfac_le : (1 - η ^ 2 * r t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η * r t)]
    refine ⟨hP_nn t, by rw [(hstep t).1]; nlinarith [hP_nn t], fun hr hPt => ?_⟩
    rw [(hstep t).1]
    have hfac_lt : (1 - η ^ 2 * r t ^ 2) ^ 2 < 1 := by
      nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_ne_zero hr)]
    nlinarith
  have hC_mono : ∀ t, |C (t + 1)| ≤ |C t| ∧ (r t ≠ 0 → C t ≠ 0 → |C (t + 1)| < |C t|) := by
    intro t
    have hlt2 : η ^ 2 * r t ^ 2 < 2 := (hbnd t).trans_lt hc
    have hfac_le : |1 - η ^ 2 * r t ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (η * r t)]⟩
    refine ⟨?_, fun hr hCt => ?_⟩
    · rw [(hstep t).2.1, abs_mul]
      exact (mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)).trans_eq (one_mul _)
    · rw [(hstep t).2.1, abs_mul]
      have hfac_lt : |1 - η ^ 2 * r t ^ 2| < 1 :=
        abs_lt.mpr ⟨by linarith, by nlinarith [mul_pos (sq_pos_of_pos hη) (sq_pos_of_ne_zero hr)]⟩
      exact (mul_lt_mul_of_pos_right hfac_lt (abs_pos.mpr hCt)).trans_eq (one_mul _)
  have hanti : Antitone P := antitone_nat_of_succ_le fun t => (hP_mono t).2.1
  have hbdd : BddBelow (Set.range P) := ⟨0, fun _ ⟨t, ht⟩ => ht ▸ hP_nn t⟩
  set P_inf := ⨅ t, P t
  have hP_tend : Tendsto P atTop (𝓝 P_inf) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨hP_mono, hC_mono, P_inf, le_ciInf hP_nn, hP_tend, fun hP_pos => ?_⟩
  have hgap : ∀ t, (2 - c) * η ^ 2 * P_inf * r t ^ 2 ≤ P t - P (t + 1) := by
    intro t
    have h1 := (hstep t).1
    have hPt : P_inf ≤ P t := ciInf_le hbdd t
    have hbc : 2 - c ≤ 2 - η ^ 2 * r t ^ 2 := by linarith [hbnd t]
    have hsub : P t - P (t + 1) = η ^ 2 * r t ^ 2 * (2 - η ^ 2 * r t ^ 2) * P t := by
      rw [h1]; ring
    rw [hsub]
    have hnn : 0 ≤ η ^ 2 * r t ^ 2 := mul_nonneg (sq_nonneg η) (sq_nonneg _)
    calc (2 - c) * η ^ 2 * P_inf * r t ^ 2
        = η ^ 2 * r t ^ 2 * (2 - c) * P_inf := by ring
      _ ≤ η ^ 2 * r t ^ 2 * (2 - η ^ 2 * r t ^ 2) * P t :=
          mul_le_mul (mul_le_mul_of_nonneg_left hbc hnn) hPt hP_pos.le
            (mul_nonneg hnn (by linarith))
  have hden_pos : 0 < (2 - c) * η ^ 2 * P_inf :=
    mul_pos (mul_pos (by linarith) (sq_pos_of_pos hη)) hP_pos
  have henergy : ∀ T, ∑ t ∈ Finset.range T, r t ^ 2 ≤ P 0 / ((2 - c) * η ^ 2 * P_inf) := by
    intro T
    have htel : (2 - c) * η ^ 2 * P_inf * ∑ t ∈ Finset.range T, r t ^ 2 ≤ P 0 - P T := by
      induction T with
      | zero => simp
      | succ T ih => rw [Finset.sum_range_succ, mul_add]; linarith [hgap T]
    rw [le_div_iff₀ hden_pos]; linarith [hP_nn T]
  have hr_sq_tend : Tendsto (fun t => r t ^ 2) atTop (𝓝 0) :=
    (summable_of_sum_range_le (fun t => sq_nonneg _) henergy).tendsto_atTop_zero
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun t => Real.sqrt (r t ^ 2)) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hr_sq_tend
    exact hsq.congr fun t => Real.sqrt_sq_eq_abs (r t)
  set S_inf := 2 * Real.sqrt (P_inf + z ^ 2)
  have hS_tend : Tendsto S atTop (𝓝 S_inf) := by
    have harg : Tendsto (fun t => 4 * P t + 4 * (r t + z) ^ 2) atTop (𝓝 (4 * P_inf + 4 * z ^ 2)) := by
      have hrz : Tendsto (fun t => (r t + z) ^ 2) atTop (𝓝 (z ^ 2)) := by
        simpa using (hr_tend.add_const z).pow 2
      simpa using (hP_tend.const_mul 4).add (hrz.const_mul 4)
    have hsq : Tendsto (fun t => Real.sqrt (4 * P t + 4 * (r t + z) ^ 2)) atTop (𝓝 S_inf) := by
      have hval : Real.sqrt (4 * P_inf + 4 * z ^ 2) = S_inf := by
        rw [show 4 * P_inf + 4 * z ^ 2 = 2 ^ 2 * (P_inf + z ^ 2) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [← hval]
      exact (Real.continuous_sqrt.tendsto _).comp harg
    exact hsq.congr fun t => by rw [← (hstep t).2.2.2.1, Real.sqrt_sq (hstep t).2.2.2.2]
  have hS_le : (∀ t, r t ≠ 0) → S_inf ≤ 2 / η := by
    intro hr_ne
    by_contra hgt
    push_neg at hgt
    set δ := S_inf - 2 / η
    have hδ_pos : 0 < δ := by linarith
    have hmult_tend : Tendsto (fun t => 1 - η * S t + η ^ 2 * r t * (r t + z)) atTop
        (𝓝 (1 - η * S_inf)) := by
      have h1 : Tendsto (fun t => 1 - η * S t) atTop (𝓝 (1 - η * S_inf)) :=
        (hS_tend.const_mul η).const_sub 1
      have h2 : Tendsto (fun t => η ^ 2 * r t * (r t + z)) atTop (𝓝 0) := by
        simpa using (hr_tend.const_mul (η ^ 2)).mul (hr_tend.add_const z)
      simpa using h1.add h2
    have hlim_lt : 1 - η * S_inf < -1 := by
      have : η * S_inf = 2 + η * δ := by dsimp only [δ]; field_simp [hη.ne']; ring
      linarith [mul_pos hη hδ_pos]
    rcases eventually_atTop.mp (hmult_tend.eventually (gt_mem_nhds hlim_lt)) with ⟨T, hT⟩
    have hgrow : ∀ k : ℕ, |r T| ≤ |r (T + k)| := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          have hf : 1 - η * S (T + k) + η ^ 2 * r (T + k) * (r (T + k) + z) < -1 :=
            hT (T + k) (by omega)
          have hst : |r (T + k)| ≤ |r (T + k + 1)| := by
            rw [(hstep (T + k)).2.2.1, abs_mul]
            have hf1 : 1 ≤ |1 - η * S (T + k) + η ^ 2 * r (T + k) * (r (T + k) + z)| := by
              rw [abs_of_neg (by linarith)]; linarith
            nlinarith [abs_nonneg (r (T + k))]
          exact ih.trans (by simpa [Nat.add_assoc] using hst)
    have habs0 : Tendsto (fun k => |r (k + T)|) atTop (𝓝 0) := by
      simpa [abs_zero] using hr_tend.abs.comp (tendsto_add_atTop_nat T)
    have hle0 : |r T| ≤ 0 := ge_of_tendsto habs0
      (Eventually.of_forall fun k => by simpa [Nat.add_comm] using hgrow k)
    exact hr_ne T (abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _)))
  exact ⟨hr_tend, hS_tend, hS_le⟩

/-! ### 4. Concrete Multi-Regime Witness -/

/-- **O43 Concrete Witness (`o43_rotating_and_bilinear_eos_witness`)**:
1. **3-way rotating angle separation (`κ = 5`, `λ = (5, 1)`)**:
   - At `η = 17/40` (above static EoS `2/5`): `ω = 0` diverges, `ω = π/3` converges!
   - At `η = 11/10`: `ω = π/3` diverges, `ω = π/2` converges!
2. **3D cyclic-shift super-EoS deadbeat (`d = 3, λ = (10, 1, 1), η = 1`)**: `x₃ = 0` identically
   (`5×` above static EoS `1/5`!).
3. **Coupled bilinear `z = 0` EoS (`d = 2, η = 1/2, a₀ = (2, 1), b₀ = (1, -1)`)**:
   starts at `S₀ = 7 ∈ (4, 8)`, strictly drops `S₁ = 27/4 < 7`, `S₃ < 1 < 4`, and converges
   unconditionally (`r_t → 0, S_∞ ≤ 4` or `∃ T, r_T = 0`), contrasting with balanced `S₀ = 8` fixed
   point (`a₀ = b₀ = (2, 0)`) and `S₀ = 10 > 8` divergence (`a₀ = b₀ = (2, 1)`)!
4. **Coupled bilinear `z = 1` EoS (`d = 2, η = 1/2, a₀ = (2, 1), b₀ = (1/2, 1/5)`)**:
   starts at `S₀ = 529/100 > 4` with exact monotone `P₂ < P₁ < P₀` and `C₂ < C₁ < C₀`! -/
theorem o43_rotating_and_bilinear_eos_witness :
    -- (1) κ = 5, 3-way angle separation
    (¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter 0 (17/40) 5 1 x₀ t)
        (rotGDIter 0 (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (17/40) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     ¬ (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/3) (11/10) 5 1 x₀ t)) atTop (𝓝 0)) ∧
     (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => dotProduct (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)
        (rotGDIter (Real.pi/2) (11/10) 5 1 x₀ t)) atTop (𝓝 0))) ∧
    -- (2) 3D cyclic-shift super-EoS exact 3-step deadbeat (5× static EoS!)
    (∀ x₀ : Fin 3 → ℝ, (cycMonoMat (by decide : 0 < 3) 1 ![10, 1, 1] ^ 3).mulVec x₀ = 0) ∧
    -- (3) d = 2, z = 0 bilinear EoS self-stabilization vs sharp 4/η = 8 boundary
    (let tr := bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![1, -1]
     bilinearSharp (tr 0).1 (tr 0).2 = 7 ∧
     bilinearSharp (tr 1).1 (tr 1).2 = 27 / 4 ∧
     bilinearSharp (tr 3).1 (tr 3).2 < 1 ∧
     Tendsto (fun t => bilinearRes 0 (tr t).1 (tr t).2) atTop (𝓝 0) ∧
     (∀ t, bilinearSharp (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).1
       (bilinearVecIter (1/2) 0 (![2, 0] : Fin 2 → ℝ) ![2, 0] t).2 = 8) ∧
     Tendsto (fun t => bilinearRes 0 (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).1
       (bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![2, 1] t).2) atTop atTop) ∧
    -- (4) d = 2, z = 1 bilinear EoS: S₀ = 529/100 > 4, exact P₂ < P₁ < P₀ & C₂ < C₁ < C₀
    (let tr := bilinearVecIter (1/2) 1 (![2, 1] : Fin 2 → ℝ) ![1/2, 1/5]
     let P := fun t => bilinearAlpha (tr t).1 (tr t).2 * bilinearBeta (tr t).1 (tr t).2
     let C := fun t => bilinearImb (tr t).1 (tr t).2
     bilinearSharp (tr 0).1 (tr 0).2 = 529 / 100 ∧
     P 2 < P 1 ∧ P 1 < P 0 ∧ C 2 < C 1 ∧ C 1 < C 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [(rotating_eos_general_angle_iff 0 (17/40) 5 1).2.2]
    have hst := rotating_eos_recovers_static (17/40) 5 1
    dsimp only at hst
    rw [hst]; norm_num
  · rw [(rotating_eos_general_angle_iff (Real.pi/3) (17/40) 5 1).2.2, Real.cos_pi_div_three]
    norm_num
  · rw [(rotating_eos_general_angle_iff (Real.pi/3) (11/10) 5 1).2.2, Real.cos_pi_div_three]
    norm_num
  · rw [(rotating_eos_general_angle_iff (Real.pi/2) (11/10) 5 1).2.2, Real.cos_pi_div_two]
    norm_num
  · intro x₀
    exact cyclic_rotating_eos_super_deadbeat (by decide : 0 < 3) ![10, 1, 1]
      (i₀ := 1) (by simp) x₀
  · dsimp only
    have hS0 : bilinearSharp (![2, 1] : Fin 2 → ℝ) ![1, -1] = 7 := by
      simp [bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num
    have hstab := bilinear_z0_eos_self_stabilization (η := 1/2) (by norm_num)
      (![2, 1] : Fin 2 → ℝ) ![1, -1] (by rw [hS0]; norm_num) (by rw [hS0]; norm_num)
    have hbd_fix := (bilinear_z0_sharp_4_over_eta_boundary (η := 1/2) (by norm_num)
      (![2, 0] : Fin 2 → ℝ) ![2, 0]).2 rfl
      (by simp [bilinearVecIter, bilinearRes, dotProduct, Fin.sum_univ_two])
    have hbd_div := (bilinear_z0_sharp_4_over_eta_boundary (η := 1/2) (by norm_num)
      (![2, 1] : Fin 2 → ℝ) ![2, 1]).2 rfl
      (by simp [bilinearVecIter, bilinearRes, dotProduct, Fin.sum_univ_two]; norm_num)
    refine ⟨hS0, ?_, ?_, hstab.2.2.1, ?_, ?_⟩
    · simp only [bilinearVecIter, bilinearVecStep, bilinearSharp, bilinearRes, dotProduct,
        Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · set tr0 := bilinearVecIter (1/2) 0 (![2, 1] : Fin 2 → ℝ) ![1, -1]
      have hm0 := bilinearVec_exact_macro_step (1/2 : ℝ) 0 (tr0 0).1 (tr0 0).2
      have hm1 := bilinearVec_exact_macro_step (1/2 : ℝ) 0 (tr0 1).1 (tr0 1).2
      have hm2 := bilinearVec_exact_macro_step (1/2 : ℝ) 0 (tr0 2).1 (tr0 2).2
      dsimp only at hm0 hm1 hm2
      have hS0' : bilinearSharp (tr0 0).1 (tr0 0).2 = 7 := hS0
      have hr0 : bilinearRes 0 (tr0 0).1 (tr0 0).2 = 1 := by
        simp [tr0, bilinearVecIter, bilinearRes, dotProduct, Fin.sum_univ_two]; norm_num
      have hS1 : bilinearSharp (tr0 1).1 (tr0 1).2 = 27 / 4 := by
        have h : bilinearSharp (tr0 1).1 (tr0 1).2 = _ := hm0.2.2.2.2.1
        rw [h, hS0', hr0]; norm_num
      have hr1 : bilinearRes 0 (tr0 1).1 (tr0 1).2 = -9 / 4 := by
        have h : bilinearRes 0 (tr0 1).1 (tr0 1).2 = _ := hm0.2.2.2.2.2.1
        rw [h, hS0', hr0]; norm_num
      have hS2 : bilinearSharp (tr0 2).1 (tr0 2).2 = 1323 / 256 := by
        have h : bilinearSharp (tr0 2).1 (tr0 2).2 = _ := hm1.2.2.2.2.1
        rw [h, hS1, hr1]; norm_num
      have hr2 : bilinearRes 0 (tr0 2).1 (tr0 2).2 = 1278 / 512 := by
        have h : bilinearRes 0 (tr0 2).1 (tr0 2).2 = _ := hm1.2.2.2.2.2.1
        rw [h, hS1, hr1]; norm_num
      have hS3 : bilinearSharp (tr0 3).1 (tr0 3).2 < 1 := by
        have h : bilinearSharp (tr0 3).1 (tr0 3).2 = _ := hm2.2.2.2.2.1
        rw [h, hS2, hr2]; norm_num
      exact hS3
    · intro t
      have h := (hbd_fix.1 (by simp [bilinearVecIter, bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num) t).2
      linarith
    · exact (hbd_div.2 (by simp [bilinearVecIter, bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num)).2
  · dsimp only
    set tr := bilinearVecIter (1/2) 1 (![2, 1] : Fin 2 → ℝ) ![1/2, 1/5]
    have hS0 : bilinearSharp (tr 0).1 (tr 0).2 = 529 / 100 := by
      simp [tr, bilinearVecIter, bilinearSharp, dotProduct, Fin.sum_univ_two]; norm_num
    have hr0 : bilinearRes 1 (tr 0).1 (tr 0).2 = 1 / 5 := by
      simp [tr, bilinearVecIter, bilinearRes, dotProduct, Fin.sum_univ_two]
    have hC0 : bilinearImb (tr 0).1 (tr 0).2 = 471 / 100 := by
      simp [tr, bilinearVecIter, bilinearImb, dotProduct, Fin.sum_univ_two]; norm_num
    have hm0 := bilinearVec_exact_macro_step (1/2 : ℝ) 1 (tr 0).1 (tr 0).2
    have hm1 := bilinearVec_exact_macro_step (1/2 : ℝ) 1 (tr 1).1 (tr 1).2
    dsimp only at hm0 hm1
    set P0 := bilinearAlpha (tr 0).1 (tr 0).2 * bilinearBeta (tr 0).1 (tr 0).2
    set P1 := bilinearAlpha (tr 1).1 (tr 1).2 * bilinearBeta (tr 1).1 (tr 1).2
    set P2 := bilinearAlpha (tr 2).1 (tr 2).2 * bilinearBeta (tr 2).1 (tr 2).2
    set C0 := bilinearImb (tr 0).1 (tr 0).2
    set C1 := bilinearImb (tr 1).1 (tr 1).2
    set C2 := bilinearImb (tr 2).1 (tr 2).2
    have hP0_pos : 0 < P0 := by
      have hsq := hm0.2.2.2.2.2.2.2.2.1
      rw [hS0, hr0] at hsq; change (529 / 100 : ℝ) ^ 2 = 4 * P0 + 4 * (1 / 5 + 1) ^ 2 at hsq
      linarith
    have hP1 : P1 = (99 / 100) ^ 2 * P0 := by
      have h : P1 = _ := hm0.2.2.1
      rw [h, hr0]; change _ = (99 / 100 : ℝ) ^ 2 * P0; norm_num
    have hC1 : C1 = 99 / 100 * (471 / 100) := by
      have h : C1 = _ := hm0.2.2.2.1
      rw [h, hr0, hC0]; norm_num
    have hr1 : bilinearRes 1 (tr 1).1 (tr 1).2 = -317 / 1000 := by
      have h : bilinearRes 1 (tr 1).1 (tr 1).2 = _ := hm0.2.2.2.2.2.1
      rw [h, hS0, hr0]; norm_num
    have hP2 : P2 = (1 - (1/2 : ℝ) ^ 2 * (-317 / 1000) ^ 2) ^ 2 * P1 := by
      have h : P2 = _ := hm1.2.2.1
      rw [h, hr1]
    have hC2 : C2 = (1 - (1/2 : ℝ) ^ 2 * (-317 / 1000) ^ 2) * (99 / 100 * (471 / 100)) := by
      have h : C2 = _ := hm1.2.2.2.1
      rw [h, hr1, hC1]
    have hP1_pos : 0 < P1 := by rw [hP1]; positivity
    refine ⟨hS0, ?_, ?_, ?_, ?_⟩
    · rw [hP2]
      exact (mul_lt_mul_of_pos_right (by norm_num : (1 - (1/2 : ℝ) ^ 2 * (-317 / 1000) ^ 2) ^ 2 < 1)
        hP1_pos).trans_eq (one_mul P1)
    · rw [hP1]
      exact (mul_lt_mul_of_pos_right (by norm_num : (99 / 100 : ℝ) ^ 2 < 1)
        hP0_pos).trans_eq (one_mul P0)
    · rw [hC2, hC1]; norm_num
    · rw [hC1, hC0]; norm_num

end TheoryLab.NNSubRiemannian.O43EoS
