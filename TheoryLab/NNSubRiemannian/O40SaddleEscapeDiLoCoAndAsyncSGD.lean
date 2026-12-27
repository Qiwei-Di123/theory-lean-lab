import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# O40 (`O-9` | Level-2 Frontier: Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization):
# Strict-Saddle Perturbed-GD Escape, Local-SGD / DiLoCo Client-Drift Tradeoff,
# and Async-SGD Staleness Stability Boundaries (`2/λ → 1/λ → (√5-1)/(2λ)`)

First module in the Level-2 Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization frontier (`O-9`).
We prove six core theorems with zero `sorry` and zero custom axioms:

1. **`strict_saddle_trap_and_pgd_escape`**:
   - For any diagonalized (and orthogonally rotated `Uᵀ U = 1`) quadratic strict saddle
     `f(x) = ½ ∑ lam_i (Uᵀ x)_i²` with `lam 0 = -γ < 0`, `0 ≤ lam i ≤ L` (`i ≠ 0`),
     `L > 0`, `0 < η`, `η * L < 2`:
     - Deterministic GD initialized on the stable manifold (`(Uᵀ x₀) 0 = 0`) stays trapped forever
       (`(Uᵀ x_t) 0 = 0` and `f(x_t) ≥ 0` for all `t : ℕ`).
     - Any perturbation with `0 < r ≤ |(Uᵀ x₀) 0|` (`r ≤ R`) escapes to `|(Uᵀ x_T) 0| ≥ R` in
       exact minimal time `T = ⌈log(R / r) / log(1 + η γ)⌉₊`, satisfying:
       - `(T : ℝ) < log(R / r) / log(1 + η γ) + 1`,
       - `(T : ℝ) ≤ (2 / (η * γ)) * log(R / r) + 1` whenever `η * γ ≤ 1`,
       - minimality `(1 + η * γ)^(T - 1) < R / r` when `1 ≤ T`,
       - and unconditional net loss drop `f(x_T) ≤ f(x₀) - (γ / 2) * (R² - r²)` (even when
         `|(Uᵀ x₀) 0| > r`).

2. **`diloco_local_sgd_drift_tradeoff`**:
   - In ANY real inner product space `E`, for `M ≥ 1` workers running `H ≥ 1` local GD steps on
     heterogeneous quadratics `f_m(x) = ½ λ ‖x - x_m*‖²` (`λ > 0`, `0 < η`, `η * λ < 1`),
     with global optimum `x̄* = (1/M) ∑ x_m*` and heterogeneity `ζ² = (1/M) ∑ ‖x_m* - x̄*‖²`:
     - Exact worker trajectory `w_{m, h} = q^h x + (1 - q^h) x_m*` (`q = 1 - η * λ`).
     - Exact average-trajectory invariance `w̄_h = q^h x + (1 - q^h) x̄*` (independent of `ζ²`).
     - Exact client-drift variance `D_H = (1/M) ∑ ‖w_{m, H} - w̄_H‖² = (1 - q^H)² ζ²`, strictly
       increasing in `H` when `ζ² > 0`, and converging `D_H → ζ²` as `H → ∞`.
     - Exact Pythagorean global-loss drift penalty `(1/M) ∑ f̄(w_{m, H}) = f̄(w̄_H) + (λ / 2) D_H`.
     - Exact DiLoCo outer-step update `x' = x + α (w̄_H - x)`: error contracts as
       `‖x_R - x̄*‖ = |1 - α (1 - q^H)|^R ‖x₀ - x̄*‖`, converges iff `0 < α < 2 / (1 - q^H)`,
       and lands exactly on `x̄*` in 1 outer sync at `α* = 1 / (1 - (1 - η λ)^H)`.

3. **`async_sgd_tau0_and_tau1_iff`**:
   - `τ = 0` synchronous GD `x_{t+1} = (1 - s) x_t`: converges to `0` for all `x₀` iff `0 < s < 2`;
     exact period-2 cycle at `s = 2`; exponential blowup for `s > 2`.
   - `τ = 1` stale GD `x_{t+2} = x_{t+1} - s x_t`:
     - Exact quadratic Lyapunov scaling `Q(x_{t+1}, x_t) = s^t Q(x₁, x₀)` for
       `Q(u, v) = u² - u v + s v²`.
     - Complete stability characterization: `(∀ x₀ x₁, Tendsto x atTop (nhds 0)) ↔ 0 < s ∧ s < 1`.
     - Exact period-6 boundary cycle at `s = 1` (`x_{t+3} = -x_t`, `x_{t+6} = x_t`, minimal period `6`
       on `(1, 0)`).
     - Exponential blowup `x_t² + x_{t+1}² ≥ c s^t (x₀² + x₁²) → +∞` for every `s > 1` and
       `(x₀, x₁) ≠ (0, 0)`.

4. **`async_sgd_tau2_golden_ratio_iff`**:
   - `τ = 2` stale GD `x_{t+3} = x_{t+2} - s x_t`, critical golden-ratio value `s* = (√5 - 1) / 2`:
     - Exact algebraic factorization `r³ - r² + s* = (r + s*) (r² - (1 + s*) r + 1)`.
     - Complete stability characterization:
       `(∀ x₀ x₁ x₂, Tendsto x atTop (nhds 0)) ↔ 0 < s ∧ s < (√5 - 1) / 2`.
     - Exact period-10 boundary cycle `x_t = cos (t π / 5)` at `s = s*` (`x_{t+5} = -x_t`,
       `x_{t+10} = x_t`, minimal period `10`).
     - Unbounded / non-converging trajectory witness for every `s > s*`.
     - Strict staleness boundary shrinkage chain `s* < 1 < 2`.

5. **`quartic_strict_saddle_nonconvex_bonus`**:
   - Genuine non-convex double-well saddle `g(x, y) = -(γ/2) x² + (1/4) x⁴ + (L/2) y²` (`γ > 0`,
     `L > 0`, `0 < η`, `η * L < 2`, `η * γ ≤ 1/3`): global minima `(±√γ, 0)` with value `-γ²/4`,
     deterministic GD trapped on `{x = 0}` with `g ≥ 0` forever, while any nonzero `0 < |x₀| < √γ`
     grows strictly until overshooting into the strictly negative-loss basin `g < 0`!

6. **`saddle_diloco_async_o40_witness`**:
   - Concrete witnesses: strict saddle (`γ = 1, L = 2, η = 1/2, r = 1/10, R = 1, T = 6`),
     DiLoCo (`λ = 1, η = 1/2, ζ² = 4`: `D₁ = 1, D₂ = 9/4, D₃ = 49/16`, `α* = 4/3` at `H = 2`),
     Async `τ = 1` period-6 orbit `(1, 0, -1, -1, 0, 1)` at `s = 1`, `τ = 2` golden-ratio
     factorization & period-10 cycle at `s* = (√5 - 1)/2`, and `1/2 < s* < 1 < 2`.
-/

namespace TheoryLab.NNSubRiemannian.O40

open Filter Topology

/-! ### Part 1: Strict-Saddle Trap vs. Perturbed-GD Exponential Escape -/

noncomputable def diagSaddleLoss {n : ℕ} (lam v : Fin (n + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (n + 1), lam i * (v i) ^ 2

def diagSaddleStep {n : ℕ} (η : ℝ) (lam v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => (1 - η * lam i) * v i

noncomputable def orthSaddleLoss {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  diagSaddleLoss lam (U.transpose.mulVec x)

def orthSaddleStep {n : ℕ} (η : ℝ) (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => x i - η * (U.mulVec (fun j => lam j * (U.transpose.mulVec x) j)) i

private lemma diagSaddleStep_iter {n : ℕ} (η : ℝ) (lam v : Fin (n + 1) → ℝ) (t : ℕ) :
    (diagSaddleStep η lam)^[t] v = fun i => (1 - η * lam i) ^ t * v i := by
  induction t with
  | zero => ext i; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    simp [diagSaddleStep, pow_succ]
    ring

private lemma orthSaddleStep_conj {n : ℕ} (η : ℝ) (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.transpose * U = 1)
    (x : Fin (n + 1) → ℝ) :
    U.transpose.mulVec (orthSaddleStep η lam U x) =
      diagSaddleStep η lam (U.transpose.mulVec x) := by
  have hvec : orthSaddleStep η lam U x =
      x - η • U.mulVec (fun j => lam j * (U.transpose.mulVec x) j) := by
    ext i; simp [orthSaddleStep, Pi.sub_apply, Pi.smul_apply]
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  ext i
  simp [diagSaddleStep, Pi.sub_apply, Pi.smul_apply]
  ring

private lemma orthSaddleStep_iter_conj {n : ℕ} (η : ℝ) (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.transpose * U = 1)
    (x : Fin (n + 1) → ℝ) (t : ℕ) :
    U.transpose.mulVec ((orthSaddleStep η lam U)^[t] x) =
      fun i => (1 - η * lam i) ^ t * (U.transpose.mulVec x) i := by
  rw [← diagSaddleStep_iter]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', orthSaddleStep_conj _ _ _ hU, ih]

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : x / (1 + x) ≤ Real.log (1 + x) := by
    have hEq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [hpos.ne']
      ring
    linarith
  have h3 : x / 2 ≤ x / (1 + x) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  exact le_trans h3 h2

theorem strict_saddle_trap_and_pgd_escape {n : ℕ} (lam : Fin (n + 1) → ℝ)
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hU : U.transpose * U = 1)
    (γ L η r R : ℝ) (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2)
    (hlam0 : lam 0 = -γ) (hlam_pos : ∀ i : Fin (n + 1), i ≠ 0 → 0 ≤ lam i ∧ lam i ≤ L)
    (hr : 0 < r) (hrR : r ≤ R) :
    -- (a) Deterministic GD on the stable manifold stays trapped forever with nonnegative loss
    (∀ x₀ : Fin (n + 1) → ℝ, (U.transpose.mulVec x₀) 0 = 0 →
      ∀ t : ℕ,
        (U.transpose.mulVec ((orthSaddleStep η lam U)^[t] x₀)) 0 = 0 ∧
        0 ≤ orthSaddleLoss lam U ((orthSaddleStep η lam U)^[t] x₀)) ∧
    -- (b) Perturbed GD escapes exponentially in exact minimal time with unconditional loss drop
    (let T : ℕ := Nat.ceil (Real.log (R / r) / Real.log (1 + η * γ))
     (T : ℝ) < Real.log (R / r) / Real.log (1 + η * γ) + 1 ∧
     (η * γ ≤ 1 → (T : ℝ) ≤ (2 / (η * γ)) * Real.log (R / r) + 1) ∧
     (1 ≤ T → (1 + η * γ) ^ (T - 1) < R / r) ∧
     ∀ x₀ : Fin (n + 1) → ℝ, r ≤ |(U.transpose.mulVec x₀) 0| →
       R ≤ |(U.transpose.mulVec ((orthSaddleStep η lam U)^[T] x₀)) 0| ∧
       orthSaddleLoss lam U ((orthSaddleStep η lam U)^[T] x₀) ≤
         orthSaddleLoss lam U x₀ - (γ / 2) * (R ^ 2 - r ^ 2)) := by
  have _ := hL
  have h1ηg_gt1 : 1 < 1 + η * γ := by nlinarith
  have h1ηg_pos : 0 < 1 + η * γ := by linarith
  have hlog_pos : 0 < Real.log (1 + η * γ) := Real.log_pos h1ηg_gt1
  have hRr_ge1 : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have hlogRr_nonneg : 0 ≤ Real.log (R / r) := Real.log_nonneg hRr_ge1
  constructor
  · intro x₀ hx₀ t
    have hconj := orthSaddleStep_iter_conj η lam U hU x₀ t
    refine ⟨?_, ?_⟩
    · rw [hconj]; dsimp only; rw [hx₀, mul_zero]
    · unfold orthSaddleLoss diagSaddleLoss
      rw [hconj]
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : i = 0
      · subst hi; simp [hx₀]
      · exact mul_nonneg (hlam_pos i hi).1 (sq_nonneg _)
  · dsimp only
    set T : ℕ := Nat.ceil (Real.log (R / r) / Real.log (1 + η * γ))
    have hq_nonneg : 0 ≤ Real.log (R / r) / Real.log (1 + η * γ) :=
      div_nonneg hlogRr_nonneg hlog_pos.le
    have hT_lt : (T : ℝ) < Real.log (R / r) / Real.log (1 + η * γ) + 1 :=
      Nat.ceil_lt_add_one hq_nonneg
    have hpow_ge : R / r ≤ (1 + η * γ) ^ T := by
      have hceil : Real.log (R / r) / Real.log (1 + η * γ) ≤ (T : ℝ) := Nat.le_ceil _
      have hmul : Real.log (R / r) ≤ (T : ℝ) * Real.log (1 + η * γ) := by
        rwa [div_le_iff₀ hlog_pos] at hceil
      rw [← Real.log_pow] at hmul
      exact (Real.log_le_log_iff (div_pos (lt_of_lt_of_le hr hrR) hr)
        (pow_pos h1ηg_pos T)).mp hmul
    refine ⟨hT_lt, ?_, ?_, ?_⟩
    · intro hηg1
      have hhalf : (η * γ) / 2 ≤ Real.log (1 + η * γ) := half_le_log_one_add (by nlinarith) hηg1
      have hdiv : Real.log (R / r) / Real.log (1 + η * γ) ≤
          (2 / (η * γ)) * Real.log (R / r) := by
        have hEq : (2 / (η * γ)) * Real.log (R / r) = Real.log (R / r) / ((η * γ) / 2) := by
          field_simp [(by nlinarith : (η * γ) ≠ 0)]
        rw [hEq]
        exact div_le_div_of_nonneg_left hlogRr_nonneg (by nlinarith) hhalf
      linarith
    · intro hT1
      have hlt : ((T - 1 : ℕ) : ℝ) < Real.log (R / r) / Real.log (1 + η * γ) := by
        have := Nat.lt_ceil.mp (Nat.sub_lt hT1 (by norm_num : 0 < 1))
        exact this
      have hmul : ((T - 1 : ℕ) : ℝ) * Real.log (1 + η * γ) < Real.log (R / r) :=
        (lt_div_iff₀ hlog_pos).mp hlt
      rw [← Real.log_pow] at hmul
      exact (Real.log_lt_log_iff (pow_pos h1ηg_pos (T - 1))
        (div_pos (lt_of_lt_of_le hr hrR) hr)).mp hmul
    · intro x₀ hx₀
      set v₀ := U.transpose.mulVec x₀
      have hconj := orthSaddleStep_iter_conj η lam U hU x₀ T
      have hcoef0 : 1 - η * lam 0 = 1 + η * γ := by rw [hlam0]; ring
      constructor
      · rw [hconj]
        dsimp only
        rw [hcoef0, abs_mul, abs_of_pos (pow_pos h1ηg_pos T)]
        calc R = (R / r) * r := by field_simp [hr.ne']
          _ ≤ (1 + η * γ) ^ T * |v₀ 0| :=
              mul_le_mul hpow_ge hx₀ hr.le (pow_nonneg h1ηg_pos.le T)
      · unfold orthSaddleLoss diagSaddleLoss
        rw [hconj]
        change (1 / 2 : ℝ) * ∑ i : Fin (n + 1), lam i * ((1 - η * lam i) ^ T * v₀ i) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin (n + 1), lam i * (v₀ i) ^ 2 - (γ / 2) * (R ^ 2 - r ^ 2)
        have hsplit_lhs := Fin.sum_univ_succ (fun i : Fin (n + 1) =>
          lam i * ((1 - η * lam i) ^ T * v₀ i) ^ 2)
        have hsplit_rhs := Fin.sum_univ_succ (fun i : Fin (n + 1) =>
          lam i * (v₀ i) ^ 2)
        rw [hsplit_lhs, hsplit_rhs]
        have htail : ∑ i : Fin n, lam i.succ * ((1 - η * lam i.succ) ^ T * v₀ i.succ) ^ 2 ≤
            ∑ i : Fin n, lam i.succ * (v₀ i.succ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hlam_pos i.succ (Fin.succ_ne_zero i)
          have habs : |1 - η * lam i.succ| ≤ 1 := by
            rw [abs_le]; constructor <;> nlinarith
          have hpow1 : ((1 - η * lam i.succ) ^ T) ^ 2 ≤ 1 := by
            have h1 : |(1 - η * lam i.succ) ^ T| ≤ 1 := by
              rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) habs
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) h1
          have hsq : ((1 - η * lam i.succ) ^ T * v₀ i.succ) ^ 2 ≤ (v₀ i.succ) ^ 2 := by
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) hpow1
          exact mul_le_mul_of_nonneg_left hsq hi.1
        have hhead : lam 0 * ((1 - η * lam 0) ^ T * v₀ 0) ^ 2 ≤
            lam 0 * (v₀ 0) ^ 2 - γ * (R ^ 2 - r ^ 2) := by
          rw [hcoef0, hlam0, mul_pow]
          have hRr_pos : 0 < R / r := div_pos (lt_of_lt_of_le hr hrR) hr
          have hsq_pow : (R / r) ^ 2 ≤ ((1 + η * γ) ^ T) ^ 2 :=
            pow_le_pow_left₀ hRr_pos.le hpow_ge 2
          have hsq_v : r ^ 2 ≤ (v₀ 0) ^ 2 := by
            have := mul_le_mul hx₀ hx₀ hr.le (abs_nonneg _)
            simpa [sq, sq_abs] using this
          have hdiff : R ^ 2 - r ^ 2 ≤ (((1 + η * γ) ^ T) ^ 2 - 1) * (v₀ 0) ^ 2 := by
            have h1 : (R / r) ^ 2 - 1 ≤ ((1 + η * γ) ^ T) ^ 2 - 1 := by linarith
            have h2 : 0 ≤ (R / r) ^ 2 - 1 := by
              have := one_le_pow₀ hRr_ge1 (n := 2); linarith
            have h3 : ((R / r) ^ 2 - 1) * r ^ 2 = R ^ 2 - r ^ 2 := by
              field_simp [hr.ne']
            calc R ^ 2 - r ^ 2 = ((R / r) ^ 2 - 1) * r ^ 2 := h3.symm
              _ ≤ (((1 + η * γ) ^ T) ^ 2 - 1) * (v₀ 0) ^ 2 :=
                  mul_le_mul h1 hsq_v (sq_nonneg r) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hdiff hγ.le
          linarith
        linarith

/-! ### Part 2: Local-SGD / DiLoCo Exact Communication-Drift Tradeoff -/

section DiLoCo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def localQuadStep (η lam : ℝ) (xStar w : E) : E :=
  w - (η * lam) • (w - xStar)

noncomputable def workerMean {M : ℕ} (w : Fin M → E) : E :=
  (1 / (M : ℝ)) • ∑ m : Fin M, w m

noncomputable def workerDisp {M : ℕ} (w : Fin M → E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, ‖w m - workerMean w‖ ^ 2

noncomputable def globalQuadLoss {M : ℕ} (lam : ℝ) (xStar : Fin M → E) (x : E) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (lam / 2) * ‖x - xStar m‖ ^ 2

private lemma localQuadStep_iter (η lam : ℝ) (xStar x : E) (h : ℕ) :
    (localQuadStep η lam xStar)^[h] x =
      (1 - η * lam) ^ h • x + (1 - (1 - η * lam) ^ h) • xStar := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, localQuadStep]
    have hEq : (1 - η * lam) ^ h • x + (1 - (1 - η * lam) ^ h) • xStar -
        (η * lam) • ((1 - η * lam) ^ h • x + (1 - (1 - η * lam) ^ h) • xStar - xStar) =
        (1 - η * lam) ^ (h + 1) • x + (1 - (1 - η * lam) ^ (h + 1)) • xStar := by
      have h1 : (1 - η * lam) ^ h • x + (1 - (1 - η * lam) ^ h) • xStar - xStar =
          (1 - η * lam) ^ h • x - (1 - η * lam) ^ h • xStar := by
        rw [sub_smul, one_smul]; abel
      rw [h1, smul_sub, smul_smul, smul_smul]
      rw [show (1 - η * lam) ^ (h + 1) = (1 - η * lam) ^ h - η * lam * (1 - η * lam) ^ h by
            rw [pow_succ]; ring]
      rw [show (1 - ((1 - η * lam) ^ h - η * lam * (1 - η * lam) ^ h)) =
            (1 - (1 - η * lam) ^ h) + η * lam * (1 - η * lam) ^ h by ring]
      module
    exact hEq

theorem diloco_local_sgd_drift_tradeoff {M : ℕ} (hM : 0 < M)
    (lam η : ℝ) (hlam : 0 < lam) (hη : 0 < η) (hηlam : η * lam < 1)
    (xStar : Fin M → E) (x₀ : E) :
    let q : ℝ := 1 - η * lam
    let xBar : E := workerMean xStar
    let ζ2 : ℝ := workerDisp xStar
    let w : ℕ → Fin M → E := fun h m => (localQuadStep η lam (xStar m))^[h] x₀
    let wBar : ℕ → E := fun h => workerMean (w h)
    let D : ℕ → ℝ := fun h => workerDisp (w h)
    -- (a) Exact worker closed form & average-trajectory invariance
    (∀ h m, w h m = q ^ h • x₀ + (1 - q ^ h) • xStar m) ∧
    (∀ h, wBar h = q ^ h • x₀ + (1 - q ^ h) • xBar) ∧
    -- (b) Exact client-drift variance formula, strict monotonicity (when ζ² > 0) & limit ζ²
    (∀ h, D h = (1 - q ^ h) ^ 2 * ζ2) ∧
    (0 < ζ2 → ∀ h₁ h₂ : ℕ, h₁ < h₂ → D h₁ < D h₂) ∧
    Tendsto D atTop (nhds ζ2) ∧
    -- (c) Exact Pythagorean global-loss drift penalty
    (∀ H : ℕ, (1 / (M : ℝ)) * ∑ m : Fin M, globalQuadLoss lam xStar (w H m) =
      globalQuadLoss lam xStar (wBar H) + (lam / 2) * D H) ∧
    -- (d) Exact DiLoCo outer-step contraction, convergence iff & 1-sync exact landing
    (∀ H : ℕ, 1 ≤ H →
      let sH : ℝ := 1 - q ^ H
      let outerStep : ℝ → E → E := fun α x =>
        x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x)
      (∀ α x, outerStep α x - xBar = (1 - α * sH) • (x - xBar)) ∧
      (∀ α : ℝ, ∀ R : ℕ,
        ‖(outerStep α)^[R] x₀ - xBar‖ = |1 - α * sH| ^ R * ‖x₀ - xBar‖) ∧
      (∀ α : ℝ, |1 - α * sH| < 1 ↔ 0 < α ∧ α < 2 / sH) ∧
      (outerStep (1 / sH) x₀ = xBar)) := by
  dsimp only
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set q : ℝ := 1 - η * lam
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by nlinarith
  have hw : ∀ h m, (localQuadStep η lam (xStar m))^[h] x₀ =
      q ^ h • x₀ + (1 - q ^ h) • xStar m := fun h m => localQuadStep_iter η lam (xStar m) x₀ h
  have hmean_lin : ∀ (h : ℕ) (x : E),
      workerMean (fun m => (localQuadStep η lam (xStar m))^[h] x) =
        q ^ h • x + (1 - q ^ h) • workerMean xStar := by
    intro h x
    unfold workerMean
    have hsum : ∑ m : Fin M, (localQuadStep η lam (xStar m))^[h] x =
        (M : ℝ) • (q ^ h • x) + (1 - q ^ h) • ∑ m : Fin M, xStar m := by
      simp_rw [localQuadStep_iter]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M, ← Finset.smul_sum]
    rw [hsum, smul_add, smul_smul, smul_smul]
    have h1 : (1 / (M : ℝ)) * (M : ℝ) = 1 := by field_simp [hMne]
    rw [h1, one_mul, smul_smul, mul_comm (1 / (M : ℝ)) (1 - q ^ h), ← smul_smul]
  have hD : ∀ h, workerDisp (fun m => (localQuadStep η lam (xStar m))^[h] x₀) =
      (1 - q ^ h) ^ 2 * workerDisp xStar := by
    intro h
    unfold workerDisp
    have hsub : ∀ m : Fin M,
        (localQuadStep η lam (xStar m))^[h] x₀ -
          workerMean (fun k => (localQuadStep η lam (xStar k))^[h] x₀) =
          (1 - q ^ h) • (xStar m - workerMean xStar) := by
      intro m
      rw [hw h m, hmean_lin h x₀, smul_sub]
      abel
    simp_rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    ring
  refine ⟨hw, fun h => hmean_lin h x₀, hD, ?_, ?_, ?_, ?_⟩
  · intro hζ h₁ h₂ hlt
    rw [hD h₁, hD h₂]
    have hpow_lt : q ^ h₂ < q ^ h₁ := pow_lt_pow_right_of_lt_one₀ hq0 hq1 hlt
    have h1 : 0 ≤ 1 - q ^ h₁ := by linarith [pow_le_one₀ hq0.le hq1.le (n := h₁)]
    have h2 : 1 - q ^ h₁ < 1 - q ^ h₂ := by linarith
    have hsq : (1 - q ^ h₁) ^ 2 < (1 - q ^ h₂) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hsq hζ
  · simp_rw [hD]
    have hpow_lim : Tendsto (fun h : ℕ => q ^ h) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h1 : Tendsto (fun h : ℕ => (1 - q ^ h) ^ 2 * workerDisp xStar) atTop
        (nhds ((1 - 0) ^ 2 * workerDisp xStar)) :=
      ((tendsto_const_nhds.sub hpow_lim).pow 2).mul_const _
    simpa using h1
  · intro H
    set wH : Fin M → E := fun m => (localQuadStep η lam (xStar m))^[H] x₀
    set mH : E := workerMean wH
    set xB : E := workerMean xStar
    have hpyth_vec : ∀ (u : Fin M → E) (z : E),
        (1 / (M : ℝ)) * ∑ m : Fin M, ‖u m - z‖ ^ 2 =
          ‖workerMean u - z‖ ^ 2 + workerDisp u := by
      intro u z
      have hterm : ∀ m : Fin M,
          ‖u m - z‖ ^ 2 = ‖workerMean u - z‖ ^ 2 + ‖u m - workerMean u‖ ^ 2 +
            2 * inner ℝ (workerMean u - z) (u m - workerMean u) := by
        intro m
        have hEq : u m - z = (workerMean u - z) + (u m - workerMean u) := by abel
        rw [hEq, norm_add_sq_real]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum]
      have hzero : ∑ m : Fin M, (u m - workerMean u) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        unfold workerMean
        rw [← Nat.cast_smul_eq_nsmul ℝ M, smul_smul]
        have : (M : ℝ) * (1 / (M : ℝ)) = 1 := by field_simp [hMne]
        rw [this, one_smul, sub_self]
      rw [hzero, inner_zero_right, mul_zero, add_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold workerDisp
      field_simp [hMne]
    have hG : ∀ x : E,
        globalQuadLoss lam xStar x = (lam / 2) * (‖x - xB‖ ^ 2 + workerDisp xStar) := by
      intro x
      unfold globalQuadLoss
      rw [← Finset.mul_sum]
      have hsym : ∑ m : Fin M, ‖x - xStar m‖ ^ 2 = ∑ m : Fin M, ‖xStar m - x‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro m _; rw [norm_sub_rev]
      rw [hsym, show (1 / (M : ℝ)) * (lam / 2 * ∑ m : Fin M, ‖xStar m - x‖ ^ 2) =
            (lam / 2) * ((1 / (M : ℝ)) * ∑ m : Fin M, ‖xStar m - x‖ ^ 2) by ring]
      rw [hpyth_vec xStar x, norm_sub_rev xB x]
    simp_rw [hG]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hshift := hpyth_vec wH xB
    rw [show (1 / (M : ℝ)) * ((lam / 2) * (∑ m : Fin M, ‖wH m - xB‖ ^ 2 +
            (M : ℝ) * workerDisp xStar)) =
          (lam / 2) * ((1 / (M : ℝ)) * ∑ m : Fin M, ‖wH m - xB‖ ^ 2 + workerDisp xStar) by
        field_simp [hMne]]
    rw [hshift]
    ring
  · intro H hH
    set sH : ℝ := 1 - q ^ H
    have hsH_pos : 0 < sH := by
      have : q ^ H < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      linarith
    have houter : ∀ α x,
        x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x) -
          workerMean xStar = (1 - α * sH) • (x - workerMean xStar) := by
      intro α x
      rw [hmean_lin H x]
      dsimp only [sH]; module
    refine ⟨houter, ?_, ?_, ?_⟩
    · intro α R
      set step : E → E := fun x =>
        x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x)
      have hiter : step^[R] x₀ - workerMean xStar = (1 - α * sH) ^ R • (x₀ - workerMean xStar) := by
        induction R with
        | zero => simp
        | succ R ih =>
          rw [Function.iterate_succ_apply', houter α (step^[R] x₀), ih, smul_smul, pow_succ']
      rw [show (fun x => x + α • (workerMean (fun m => (localQuadStep η lam (xStar m))^[H] x) - x))^[R] x₀ =
            step^[R] x₀ from rfl, hiter, norm_smul, Real.norm_eq_abs, abs_pow]
    · intro α
      rw [abs_lt]
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · nlinarith
        · rw [lt_div_iff₀ hsH_pos]; linarith
      · intro ⟨h1, h2⟩
        rw [lt_div_iff₀ hsH_pos] at h2
        constructor <;> nlinarith
    · have h := houter (1 / sH) x₀
      have hzero : 1 - (1 / sH) * sH = 0 := by field_simp [hsH_pos.ne']; ring
      rw [hzero, zero_smul] at h
      exact sub_eq_zero.mp h

end DiLoCo

/-! ### Part 3: Async-SGD Staleness Stability Boundaries (`τ = 0` and `τ = 1`) -/

def stale1Rec (s : ℝ) (x₀ x₁ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | t + 2 => stale1Rec s x₀ x₁ (t + 1) - s * stale1Rec s x₀ x₁ t

def stale1Quad (s u v : ℝ) : ℝ := u ^ 2 - u * v + s * v ^ 2

private lemma stale1Quad_step (s x₀ x₁ : ℝ) (t : ℕ) :
    stale1Quad s (stale1Rec s x₀ x₁ (t + 2)) (stale1Rec s x₀ x₁ (t + 1)) =
      s * stale1Quad s (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t) := by
  simp only [stale1Quad, stale1Rec]
  ring

private lemma stale1Quad_iter (s x₀ x₁ : ℝ) (t : ℕ) :
    stale1Quad s (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t) =
      s ^ t * stale1Quad s x₁ x₀ := by
  induction t with
  | zero => simp [stale1Rec]
  | succ t ih =>
    rw [stale1Quad_step, ih, pow_succ']
    ring

private lemma stale1Quad_bounds {s : ℝ} (hs : 1 / 4 < s) (u v : ℝ) :
    ((s - 1 / 4) / (2 * (s + 1))) * (u ^ 2 + v ^ 2) ≤ stale1Quad s u v ∧
    stale1Quad s u v ≤ (2 * s + 2) * (u ^ 2 + v ^ 2) := by
  unfold stale1Quad
  constructor
  · set ε : ℝ := (s - 1 / 4) / (2 * (s + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have h1ε_pos : 0 < 1 - ε := by
      dsimp only [ε]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hdet : 0 ≤ (1 - ε) * (s - ε) - 1 / 4 := by
      have hmul : ε * (s + 1) = (s - 1 / 4) / 2 := by
        dsimp only [ε]; field_simp [(by linarith : s + 1 ≠ 0)]
      nlinarith [sq_nonneg ε]
    have hsq : (1 - ε) * (u ^ 2 - u * v + s * v ^ 2 - ε * (u ^ 2 + v ^ 2)) =
        ((1 - ε) * u - v / 2) ^ 2 + ((1 - ε) * (s - ε) - 1 / 4) * v ^ 2 := by ring
    have hnn : 0 ≤ (1 - ε) * (u ^ 2 - u * v + s * v ^ 2 - ε * (u ^ 2 + v ^ 2)) := by
      rw [hsq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    nlinarith
  · nlinarith [sq_nonneg (u + v)]

private lemma tendsto_nat_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun t : ℕ => (t : ℝ) * r ^ t) atTop (nhds 0) := by
  by_cases hr : r = 0
  · subst hr
    have h : (fun t : ℕ => (t : ℝ) * (0 : ℝ) ^ t) = fun _ => 0 := by
      ext t; cases t <;> simp
    rw [h]; exact tendsto_const_nhds
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    set δ : ℝ := (1 - r) / (2 * r)
    have hδ : 0 < δ := div_pos (by linarith) (by linarith)
    have hmid_lt : (1 + r) / 2 < 1 := by linarith
    have hmid_nn : 0 ≤ (1 + r) / 2 := by linarith
    refine squeeze_zero (fun t => mul_nonneg (Nat.cast_nonneg t) (pow_nonneg hr0 t)) ?_
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hmid_nn hmid_lt).const_mul δ⁻¹)
    intro t
    have hbern : 1 + (t : ℝ) * δ ≤ (1 + δ) ^ t := one_add_mul_le_pow (by linarith) t
    have hprod : (1 + δ) * r = (1 + r) / 2 := by
      dsimp only [δ]; field_simp [hrpos.ne']; ring
    have h1 : (t : ℝ) * δ * r ^ t ≤ ((1 + r) / 2) ^ t := by
      calc (t : ℝ) * δ * r ^ t ≤ (1 + δ) ^ t * r ^ t :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr0 t)
        _ = ((1 + δ) * r) ^ t := (mul_pow _ _ _).symm
        _ = ((1 + r) / 2) ^ t := by rw [hprod]
    calc (t : ℝ) * r ^ t = δ⁻¹ * ((t : ℝ) * δ * r ^ t) := by field_simp [hδ.ne']
      _ ≤ δ⁻¹ * ((1 + r) / 2) ^ t := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

theorem async_sgd_tau0_and_tau1_iff (s : ℝ) :
    -- (a) τ = 0 synchronous GD: stability iff 0 < s < 2
    ((∀ x₀ : ℝ, Tendsto (fun t : ℕ => (1 - s) ^ t * x₀) atTop (nhds 0)) ↔ 0 < s ∧ s < 2) ∧
    (s = 2 → ∀ t : ℕ, (1 - s) ^ t = (-1 : ℝ) ^ t) ∧
    (2 < s → ∀ x₀ : ℝ, x₀ ≠ 0 → Tendsto (fun t : ℕ => |(1 - s) ^ t * x₀|) atTop atTop) ∧
    -- (b) τ = 1 stale GD: exact Lyapunov scaling, stability iff 0 < s < 1, period-6 at s = 1 & blowup for s > 1
    (∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Quad s (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t) =
        s ^ t * stale1Quad s x₁ x₀) ∧
    ((∀ x₀ x₁ : ℝ, Tendsto (stale1Rec s x₀ x₁) atTop (nhds 0)) ↔ 0 < s ∧ s < 1) ∧
    (s = 1 → ∀ x₀ x₁ : ℝ, ∀ t : ℕ,
      stale1Rec s x₀ x₁ (t + 3) = -stale1Rec s x₀ x₁ t ∧
      stale1Rec s x₀ x₁ (t + 6) = stale1Rec s x₀ x₁ t) ∧
    (1 < s → ∀ x₀ x₁ : ℝ, (x₀ ≠ 0 ∨ x₁ ≠ 0) →
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ,
        c * s ^ t ≤ (stale1Rec s x₀ x₁ t) ^ 2 + (stale1Rec s x₀ x₁ (t + 1)) ^ 2) := by
  refine ⟨?_, ?_, ?_, stale1Quad_iter s, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := h 1
      simp only [mul_one] at h1
      by_contra hnot
      have hge1 : 1 ≤ |1 - s| := by
        by_contra hlt; push_neg at hlt; rw [abs_lt] at hlt; exact hnot ⟨by linarith, by linarith⟩
      have habs := h1.abs
      simp only [abs_zero] at habs
      have hlt1 : ∀ᶠ t : ℕ in atTop, |(1 - s) ^ t| < 1 :=
        habs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      rcases hlt1.exists with ⟨t, ht⟩
      rw [abs_pow] at ht
      linarith [one_le_pow₀ hge1 (n := t)]
    · intro ⟨hs0, hs2⟩ x₀
      have habs : |1 - s| < 1 := by rw [abs_lt]; constructor <;> linarith
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const x₀
  · intro hs; subst hs; intro t; norm_num
  · intro hs2 x₀ hx₀
    have hgt1 : 1 < s - 1 := by linarith
    have heq : (fun t : ℕ => |(1 - s) ^ t * x₀|) = fun t => (s - 1) ^ t * |x₀| := by
      ext t; rw [abs_mul, abs_pow, show |1 - s| = s - 1 by rw [abs_of_neg (by linarith)]; ring]
    rw [heq]
    exact Tendsto.atTop_mul_const (abs_pos.mpr hx₀) (tendsto_pow_atTop_atTop_of_one_lt hgt1)
  · constructor
    · intro h
      constructor
      · by_contra hs0
        push_neg at hs0
        have hge : ∀ t : ℕ, 1 ≤ stale1Rec s 1 1 t ∧ 1 ≤ stale1Rec s 1 1 (t + 1) := by
          intro t
          induction t with
          | zero => simp [stale1Rec]
          | succ t ih =>
            refine ⟨ih.2, ?_⟩
            simp only [stale1Rec]
            nlinarith [ih.1, ih.2]
        have hlt := (h 1 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
        rcases hlt.exists with ⟨t, ht⟩
        linarith [(hge t).1]
      · by_contra hs1
        push_neg at hs1
        have hs_gt : 1 / 4 < s := by linarith
        have hhi_pos : 0 < 2 * s + 2 := by linarith
        have hQ0 : 0 < stale1Quad s 0 1 := by unfold stale1Quad; linarith
        set δ : ℝ := stale1Quad s 0 1 / (2 * s + 2)
        have hδ : 0 < δ := div_pos hQ0 hhi_pos
        have hbnd : ∀ t : ℕ,
            δ * s ^ t ≤ (stale1Rec s 1 0 (t + 1)) ^ 2 + (stale1Rec s 1 0 t) ^ 2 := by
          intro t
          have hb := (stale1Quad_bounds hs_gt (stale1Rec s 1 0 (t + 1)) (stale1Rec s 1 0 t)).2
          rw [stale1Quad_iter] at hb
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ hhi_pos]
          linarith
        have hzero : Tendsto (fun t : ℕ =>
            (stale1Rec s 1 0 (t + 1)) ^ 2 + (stale1Rec s 1 0 t) ^ 2) atTop (nhds 0) := by
          have h1 := ((h 1 0).comp (tendsto_add_atTop_nat 1)).pow 2
          have h2 := (h 1 0).pow 2
          simpa using h1.add h2
        rcases (hzero.eventually (gt_mem_nhds hδ)).exists with ⟨t, ht⟩
        have h1 : δ ≤ δ * s ^ t := le_mul_of_one_le_right hδ.le (one_le_pow₀ hs1)
        linarith [hbnd t]
    · intro ⟨hs0, hs1⟩ x₀ x₁
      by_cases hq : s ≤ 1 / 4
      · -- Real roots (0 < r_- ≤ r_+ < 1)
        have hdisc_nn : 0 ≤ 1 - 4 * s := by linarith
        by_cases heq : s = 1 / 4
        · subst heq
          have hclosed : ∀ t : ℕ,
              stale1Rec (1 / 4) x₀ x₁ t = (x₀ + (2 * x₁ - x₀) * (t : ℝ)) * (1 / 2 : ℝ) ^ t := by
            intro t
            induction t using Nat.strong_induction_on with
            | _ t ih =>
              match t with
              | 0 => simp [stale1Rec]
              | 1 => simp [stale1Rec]; ring
              | t + 2 =>
                rw [stale1Rec, ih (t + 1) (by omega), ih t (by omega)]
                push_cast [pow_succ]
                ring
          have hEq : stale1Rec (1 / 4) x₀ x₁ = fun t : ℕ =>
              x₀ * (1 / 2 : ℝ) ^ t + (2 * x₁ - x₀) * ((t : ℝ) * (1 / 2 : ℝ) ^ t) := by
            ext t; rw [hclosed]; ring
          rw [hEq]
          have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul x₀
          have h2 := (tendsto_nat_mul_pow_zero (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (2 * x₁ - x₀)
          simpa using h1.add h2
        · have hdisc_pos : 0 < 1 - 4 * s := by
            have : s < 1 / 4 := lt_of_le_of_ne hq heq
            linarith
          set d : ℝ := Real.sqrt (1 - 4 * s)
          have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
          have hd_sq : d ^ 2 = 1 - 4 * s := Real.sq_sqrt hdisc_nn
          have hd_lt1 : d < 1 := by nlinarith
          set r₁ : ℝ := (1 + d) / 2
          set r₂ : ℝ := (1 - d) / 2
          have hr1_0 : 0 ≤ r₁ := by dsimp only [r₁]; linarith
          have hr1_1 : r₁ < 1 := by dsimp only [r₁]; linarith
          have hr2_0 : 0 ≤ r₂ := by dsimp only [r₂]; linarith
          have hr2_1 : r₂ < 1 := by dsimp only [r₂]; linarith
          have hdiff : r₁ - r₂ = d := by dsimp only [r₁, r₂]; ring
          set a₁ : ℝ := (x₁ - r₂ * x₀) / d
          set a₂ : ℝ := (r₁ * x₀ - x₁) / d
          have hclosed : ∀ t : ℕ, stale1Rec s x₀ x₁ t = a₁ * r₁ ^ t + a₂ * r₂ ^ t := by
            intro t
            induction t using Nat.strong_induction_on with
            | _ t ih =>
              match t with
              | 0 =>
                simp only [stale1Rec, pow_zero, mul_one, a₁, a₂]
                field_simp [hd_pos.ne']; rw [← hdiff]; ring
              | 1 =>
                simp only [stale1Rec, pow_one, a₁, a₂]
                field_simp [hd_pos.ne']; rw [← hdiff]; ring
              | t + 2 =>
                rw [stale1Rec, ih (t + 1) (by omega), ih t (by omega)]
                have hr1_eq : r₁ ^ 2 = r₁ - s := by dsimp only [r₁]; nlinarith [hd_sq]
                have hr2_eq : r₂ ^ 2 = r₂ - s := by dsimp only [r₂]; nlinarith [hd_sq]
                calc a₁ * r₁ ^ (t + 1) + a₂ * r₂ ^ (t + 1) - s * (a₁ * r₁ ^ t + a₂ * r₂ ^ t)
                    = a₁ * r₁ ^ t * (r₁ - s) + a₂ * r₂ ^ t * (r₂ - s) := by ring
                  _ = a₁ * r₁ ^ t * r₁ ^ 2 + a₂ * r₂ ^ t * r₂ ^ 2 := by rw [hr1_eq, hr2_eq]
                  _ = a₁ * r₁ ^ (t + 2) + a₂ * r₂ ^ (t + 2) := by ring
          have hEq : stale1Rec s x₀ x₁ = fun t => a₁ * r₁ ^ t + a₂ * r₂ ^ t := funext hclosed
          rw [hEq]
          have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr1_0 hr1_1).const_mul a₁
          have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_0 hr2_1).const_mul a₂
          simpa using h1.add h2
      · -- Complex conjugate regime (1/4 < s < 1): Lyapunov squeeze!
        push_neg at hq
        have hlo_pos : 0 < (s - 1 / 4) / (2 * (s + 1)) := div_pos (by linarith) (by linarith)
        have hsq_lim : Tendsto (fun t : ℕ => (stale1Rec s x₀ x₁ t) ^ 2) atTop (nhds 0) := by
          have htop : Tendsto (fun t : ℕ =>
              (((s - 1 / 4) / (2 * (s + 1)))⁻¹ * stale1Quad s x₁ x₀) * s ^ t) atTop (nhds 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).const_mul
              (((s - 1 / 4) / (2 * (s + 1)))⁻¹ * stale1Quad s x₁ x₀)
          refine squeeze_zero (fun t => sq_nonneg _) ?_ htop
          intro t
          have hb := (stale1Quad_bounds hq (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t)).1
          rw [stale1Quad_iter] at hb
          have h1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hlo_pos.le)
          rw [← mul_assoc, inv_mul_cancel₀ hlo_pos.ne', one_mul] at h1
          have h2 : (stale1Rec s x₀ x₁ t) ^ 2 ≤
              (stale1Rec s x₀ x₁ (t + 1)) ^ 2 + (stale1Rec s x₀ x₁ t) ^ 2 := by
            linarith [sq_nonneg (stale1Rec s x₀ x₁ (t + 1))]
          linarith
        have habs_lim : Tendsto (fun t : ℕ => |stale1Rec s x₀ x₁ t|) atTop (nhds 0) := by
          have := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
          simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
        exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_lim
  · intro hs; subst hs; intro x₀ x₁ t
    have h3 : ∀ k : ℕ, stale1Rec 1 x₀ x₁ (k + 3) = -stale1Rec 1 x₀ x₁ k := by
      intro k
      rw [show k + 3 = (k + 1) + 2 by omega, stale1Rec, stale1Rec]
      ring
    exact ⟨h3 t, by rw [show t + 6 = (t + 3) + 3 by omega, h3 (t + 3), h3 t, neg_neg]⟩
  · intro hs1 x₀ x₁ hnz
    have hs_gt : 1 / 4 < s := by linarith
    have hQ0_pos : 0 < stale1Quad s x₁ x₀ := by
      have hlo := (stale1Quad_bounds hs_gt x₁ x₀).1
      have hlo_pos : 0 < (s - 1 / 4) / (2 * (s + 1)) := div_pos (by linarith) (by linarith)
      have hsq_pos : 0 < x₁ ^ 2 + x₀ ^ 2 := by
        rcases hnz with h | h <;> positivity
      exact lt_of_lt_of_le (mul_pos hlo_pos hsq_pos) hlo
    have hhi_pos : 0 < 2 * s + 2 := by linarith
    refine ⟨stale1Quad s x₁ x₀ / (2 * s + 2), div_pos hQ0_pos hhi_pos, ?_⟩
    intro t
    have hb := (stale1Quad_bounds hs_gt (stale1Rec s x₀ x₁ (t + 1)) (stale1Rec s x₀ x₁ t)).2
    rw [stale1Quad_iter] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hhi_pos]
    linarith

/-! ### Part 4: Async-SGD `τ = 2` Golden-Ratio Stability Boundary (`(√5 - 1)/2`) -/

noncomputable def goldenCrit : ℝ := (Real.sqrt 5 - 1) / 2

def stale2Rec (s x₀ x₁ x₂ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | t + 3 => stale2Rec s x₀ x₁ x₂ (t + 2) - s * stale2Rec s x₀ x₁ x₂ t

private lemma goldenCrit_sq_add : goldenCrit ^ 2 + goldenCrit = 1 := by
  unfold goldenCrit
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma goldenCrit_bounds : 1 / 2 < goldenCrit ∧ goldenCrit < 1 := by
  unfold goldenCrit
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma lt_goldenCrit_iff_sq_add_lt {s : ℝ} (hs : 0 < s) :
    s < goldenCrit ↔ s ^ 2 + s < 1 := by
  unfold goldenCrit
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma goldenCrit_lt_iff_one_lt_sq_add {s : ℝ} (hs : 0 < s) :
    goldenCrit < s ↔ 1 < s ^ 2 + s := by
  unfold goldenCrit
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = goldenCrit / 2 := by
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos θ
  have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
    rw [show 3 * θ = 2 * Real.pi - 2 * θ by dsimp only [θ]; ring]
    exact Real.cos_two_pi_sub (2 * θ)
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfact : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
  have hc_lt1 : c < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, by linarith⟩ hθ_pos
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 :=
    (mul_eq_zero.mp hfact).resolve_left (by linarith)
  unfold goldenCrit
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

private lemma cubic_rec_tendsto_zero_of_distinct (s : ℝ) (x : ℕ → ℝ)
    (hrec : ∀ t : ℕ, x (t + 3) = x (t + 2) - s * x t)
    (r₁ r₂ r₃ : ℂ) (hr : ∀ r ∈ ({r₁, r₂, r₃} : Set ℂ), r ^ 3 - r ^ 2 + (s : ℂ) = 0)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hn1 : ‖r₁‖ < 1) (hn2 : ‖r₂‖ < 1) (hn3 : ‖r₃‖ < 1) :
    Tendsto x atTop (nhds 0) := by
  have hd12 : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd13 : r₁ - r₃ ≠ 0 := sub_ne_zero.mpr h13
  have hd21 : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd23 : r₂ - r₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd31 : r₃ - r₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have hd32 : r₃ - r₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  set z0 : ℂ := (x 0 : ℂ)
  set z1 : ℂ := (x 1 : ℂ)
  set z2 : ℂ := (x 2 : ℂ)
  set a₁ : ℂ := (z2 - (r₂ + r₃) * z1 + r₂ * r₃ * z0) / ((r₁ - r₂) * (r₁ - r₃))
  set a₂ : ℂ := (z2 - (r₁ + r₃) * z1 + r₁ * r₃ * z0) / ((r₂ - r₁) * (r₂ - r₃))
  set a₃ : ℂ := (z2 - (r₁ + r₂) * z1 + r₁ * r₂ * z0) / ((r₃ - r₁) * (r₃ - r₂))
  have hclosed : ∀ t : ℕ, (x t : ℂ) = a₁ * r₁ ^ t + a₂ * r₂ ^ t + a₃ * r₃ ^ t := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      match t with
      | 0 =>
        simp only [pow_zero, mul_one, a₁, a₂, a₃]
        field_simp [hd12, hd13, hd21, hd23, hd31, hd32]
        ring
      | 1 =>
        simp only [pow_one, a₁, a₂, a₃]
        field_simp [hd12, hd13, hd21, hd23, hd31, hd32]
        ring
      | 2 =>
        simp only [a₁, a₂, a₃]
        field_simp [hd12, hd13, hd21, hd23, hd31, hd32]
        ring
      | t + 3 =>
        have hrc : (x (t + 3) : ℂ) = (x (t + 2) : ℂ) - (s : ℂ) * (x t : ℂ) := by
          exact_mod_cast hrec t
        rw [hrc, ih (t + 2) (by omega), ih t (by omega)]
        have hp1 : r₁ ^ 3 = r₁ ^ 2 - (s : ℂ) := by
          have := hr r₁ (by simp); linear_combination this
        have hp2 : r₂ ^ 3 = r₂ ^ 2 - (s : ℂ) := by
          have := hr r₂ (by simp); linear_combination this
        have hp3 : r₃ ^ 3 = r₃ ^ 2 - (s : ℂ) := by
          have := hr r₃ (by simp); linear_combination this
        calc (a₁ * r₁ ^ (t + 2) + a₂ * r₂ ^ (t + 2) + a₃ * r₃ ^ (t + 2)) -
              (s : ℂ) * (a₁ * r₁ ^ t + a₂ * r₂ ^ t + a₃ * r₃ ^ t)
            = a₁ * r₁ ^ t * (r₁ ^ 2 - (s : ℂ)) + a₂ * r₂ ^ t * (r₂ ^ 2 - (s : ℂ)) +
              a₃ * r₃ ^ t * (r₃ ^ 2 - (s : ℂ)) := by ring
          _ = a₁ * r₁ ^ t * r₁ ^ 3 + a₂ * r₂ ^ t * r₂ ^ 3 + a₃ * r₃ ^ t * r₃ ^ 3 := by
              rw [hp1, hp2, hp3]
          _ = a₁ * r₁ ^ (t + 3) + a₂ * r₂ ^ (t + 3) + a₃ * r₃ ^ (t + 3) := by ring
  have hc_lim : Tendsto (fun t : ℕ => (x t : ℂ)) atTop (nhds 0) := by
    have hEq : (fun t : ℕ => (x t : ℂ)) = fun t => a₁ * r₁ ^ t + a₂ * r₂ ^ t + a₃ * r₃ ^ t :=
      funext hclosed
    rw [hEq]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn1).const_mul a₁
    have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn2).const_mul a₂
    have h3 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn3).const_mul a₃
    simpa using (h1.add h2).add h3
  have hre := (Complex.continuous_re.tendsto 0).comp hc_lim
  simpa using hre

private lemma cubic_pos_of_ge_one {s u : ℝ} (hs0 : 0 < s) (hs1 : s < goldenCrit) (hu : 1 ≤ u) :
    0 < u ^ 3 - s * u - s ^ 2 := by
  have hg1 : 0 < 1 - s - s ^ 2 := by linarith [(lt_goldenCrit_iff_sq_add_lt hs0).mp hs1]
  have hs_lt1 : s < 1 := lt_trans hs1 goldenCrit_bounds.2
  have hid : u ^ 3 - s * u - s ^ 2 = (1 - s - s ^ 2) + (u - 1) * (u ^ 2 + u + 1 - s) := by ring
  rw [hid]
  exact add_pos_of_pos_of_nonneg hg1 (mul_nonneg (by linarith) (by nlinarith))

private lemma exists_unstable_stale2_seq {s : ℝ} (hs : goldenCrit < s) :
    ∃ x₀ x₁ x₂ : ℝ, ¬ Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0) := by
  have hs0 : 0 < s := lt_trans (lt_trans (by norm_num) goldenCrit_bounds.1) hs
  have hg1 : 1 - s - s ^ 2 < 0 := by linarith [(goldenCrit_lt_iff_one_lt_sq_add hs0).mp hs]
  have hgM : 0 < (1 + s) ^ 3 - s * (1 + s) - s ^ 2 := by nlinarith
  have hcont : ContinuousOn (fun u : ℝ => u ^ 3 - s * u - s ^ 2) (Set.Icc 1 (1 + s)) :=
    (by continuity : Continuous (fun u : ℝ => u ^ 3 - s * u - s ^ 2)).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (1 ^ 3 - s * 1 - s ^ 2) ((1 + s) ^ 3 - s * (1 + s) - s ^ 2) :=
    ⟨by linarith, hgM.le⟩
  rcases intermediate_value_Icc (by linarith : (1 : ℝ) ≤ 1 + s) hcont hmem with ⟨u, huI, hu_eq⟩
  have hu_gt1 : 1 < u := by
    by_contra hle
    have hu1 : u = 1 := le_antisymm (not_lt.mp hle) huI.1
    subst hu1; linarith
  have hu_pos : 0 < u := by linarith
  -- Factor r³ - r² + s = (r + s/u)(r² - (u²/s) r + u)
  set px : ℝ := u ^ 2 / (2 * s)
  have hpx_pos : 0 < px := div_pos (sq_pos_of_pos hu_pos) (by linarith)
  by_cases hdisc : u ≤ px ^ 2
  · -- Real root r = px + √(px² - u) > 1
    set r : ℝ := px + Real.sqrt (px ^ 2 - u)
    have hr_sq : r ^ 2 - 2 * px * r + u = 0 := by
      have hsq : Real.sqrt (px ^ 2 - u) ^ 2 = px ^ 2 - u := Real.sq_sqrt (by linarith)
      dsimp only [r]; nlinarith
    have hr_root : r ^ 3 - r ^ 2 + s = 0 := by
      have hfact : r ^ 3 - r ^ 2 + s = (r + s / u) * (r ^ 2 - 2 * px * r + u) := by
        dsimp only [px]; field_simp [hu_pos.ne', hs0.ne']; linear_combination r ^ 2 * hu_eq
      rw [hfact, hr_sq, mul_zero]
    have hr_gt1 : 1 < r := by
      have hnn : 0 ≤ Real.sqrt (px ^ 2 - u) := Real.sqrt_nonneg _
      have hpx_gt1 : 1 < px := by nlinarith
      linarith
    have hclosed : ∀ t : ℕ, stale2Rec s 1 r (r ^ 2) t = r ^ t := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        match t with
        | 0 => simp [stale2Rec]
        | 1 => simp [stale2Rec]
        | 2 => simp [stale2Rec]
        | t + 3 =>
          rw [stale2Rec, ih (t + 2) (by omega), ih t (by omega)]
          have hp : r ^ 3 = r ^ 2 - s := by linarith
          calc r ^ (t + 2) - s * r ^ t = r ^ t * (r ^ 2 - s) := by ring
            _ = r ^ t * r ^ 3 := by rw [hp]
            _ = r ^ (t + 3) := by ring
    refine ⟨1, r, r ^ 2, ?_⟩
    intro hlim
    rw [show stale2Rec s 1 r (r ^ 2) = fun t => r ^ t from funext hclosed] at hlim
    rcases (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists with ⟨t, ht⟩
    linarith [one_le_pow₀ hr_gt1.le (n := t)]
  · -- Complex conjugate root r = px + i √(u - px²), ‖r‖² = u > 1
    push_neg at hdisc
    set py : ℝ := Real.sqrt (u - px ^ 2)
    have hpy_pos : 0 < py := Real.sqrt_pos.mpr (by linarith)
    have hpy_sq : py ^ 2 = u - px ^ 2 := Real.sq_sqrt (by linarith)
    set r : ℂ := ⟨px, py⟩
    have hr_normSq : r.re ^ 2 + r.im ^ 2 = u := by dsimp only [r]; linarith [hpy_sq]
    have hr_quad : r ^ 2 - (2 * px : ℂ) * r + (u : ℂ) = 0 := by
      apply Complex.ext <;> simp [r, pow_two] <;> nlinarith [hpy_sq]
    have hr_root : r ^ 3 - r ^ 2 + (s : ℂ) = 0 := by
      have hfact : r ^ 3 - r ^ 2 + (s : ℂ) =
          (r + (s / u : ℂ)) * (r ^ 2 - (2 * px : ℂ) * r + (u : ℂ)) := by
        have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
        have huc_eq : (u : ℂ) ^ 3 - (s : ℂ) * (u : ℂ) - (s : ℂ) ^ 2 = 0 := by
          exact_mod_cast hu_eq
        dsimp only [px]
        push_cast
        field_simp [huc, hsc]
        linear_combination r ^ 2 * huc_eq
      rw [hfact, hr_quad, mul_zero]
    have hclosed : ∀ t : ℕ, stale2Rec s 1 (r.re) ((r ^ 2).re) t = (r ^ t).re := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        match t with
        | 0 => simp [stale2Rec]
        | 1 => simp [stale2Rec]
        | 2 => simp [stale2Rec]
        | t + 3 =>
          rw [stale2Rec, ih (t + 2) (by omega), ih t (by omega)]
          have hp : r ^ 3 = r ^ 2 - (s : ℂ) := by linear_combination hr_root
          have hc : r ^ (t + 3) = r ^ (t + 2) - (s : ℂ) * r ^ t := by
            calc r ^ (t + 3) = r ^ t * r ^ 3 := by ring
              _ = r ^ t * (r ^ 2 - (s : ℂ)) := by rw [hp]
              _ = r ^ (t + 2) - (s : ℂ) * r ^ t := by ring
          have hre := congrArg Complex.re hc
          simpa [Complex.sub_re, Complex.mul_re] using hre.symm
    refine ⟨1, r.re, (r ^ 2).re, ?_⟩
    intro hlim
    have hre_lim : Tendsto (fun t : ℕ => (r ^ t).re) atTop (nhds 0) := by
      simpa [funext hclosed] using hlim
    have him_eq : ∀ t : ℕ, (r ^ t).im = (px * (r ^ t).re - (r ^ (t + 1)).re) / py := by
      intro t
      have hmul : (r ^ (t + 1)).re = px * (r ^ t).re - py * (r ^ t).im := by
        rw [pow_succ, Complex.mul_re]; dsimp only [r]; ring
      field_simp [hpy_pos.ne']
      linarith
    have him_lim : Tendsto (fun t : ℕ => (r ^ t).im) atTop (nhds 0) := by
      rw [funext him_eq]
      have h1 := hre_lim.const_mul px
      have h2 := hre_lim.comp (tendsto_add_atTop_nat 1)
      simpa using (h1.sub h2).div_const py
    have hns_lim : Tendsto (fun t : ℕ => (r ^ t).re ^ 2 + (r ^ t).im ^ 2) atTop (nhds 0) := by
      simpa using (hre_lim.pow 2).add (him_lim.pow 2)
    have hns_eq : ∀ t : ℕ, (r ^ t).re ^ 2 + (r ^ t).im ^ 2 = u ^ t := by
      intro t
      have h1 : (r ^ t).re ^ 2 + (r ^ t).im ^ 2 = ‖r ^ t‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [h1, norm_pow, ← pow_mul, mul_comm t 2, pow_mul,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [← sq, hr_normSq]
    rw [funext hns_eq] at hns_lim
    rcases (hns_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists with ⟨t, ht⟩
    linarith [one_le_pow₀ hu_gt1.le (n := t)]

set_option maxHeartbeats 400000 in
theorem async_sgd_tau2_golden_ratio_iff (s : ℝ) :
    -- (a) Exact golden-ratio cubic factorization at s* = (√5 - 1)/2
    (∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
      (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1)) ∧
    -- (b) Complete τ = 2 stability characterization: iff 0 < s < (√5 - 1)/2
    ((∀ x₀ x₁ x₂ : ℝ, Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ↔
      0 < s ∧ s < goldenCrit) ∧
    -- (c) Exact period-10 boundary cycle cos(tπ/5) at s = s* with minimal period 10
    (let x : ℕ → ℝ := fun t => Real.cos ((t : ℝ) * Real.pi / 5)
     (∀ t : ℕ, x (t + 3) = x (t + 2) - goldenCrit * x t) ∧
     (∀ t : ℕ, x (t + 5) = -x t ∧ x (t + 10) = x t) ∧
     (∀ k : ℕ, 1 ≤ k → k < 10 → x k ≠ x 0)) ∧
    -- (d) Non-converging trajectory exists for every s > s*
    (goldenCrit < s → ∃ x₀ x₁ x₂ : ℝ, ¬ Tendsto (stale2Rec s x₀ x₁ x₂) atTop (nhds 0)) ∧
    -- (e) Strict staleness stability boundary shrinkage chain
    (goldenCrit < 1 ∧ (1 : ℝ) < 2) := by
  refine ⟨?_, ?_, ?_, exists_unstable_stale2_seq, goldenCrit_bounds.2, by norm_num⟩
  · intro r
    linear_combination r * goldenCrit_sq_add
  · constructor
    · intro h
      constructor
      · by_contra hs0
        push_neg at hs0
        have hge : ∀ t : ℕ,
            1 ≤ stale2Rec s 1 1 1 t ∧ 1 ≤ stale2Rec s 1 1 1 (t + 1) ∧
            1 ≤ stale2Rec s 1 1 1 (t + 2) := by
          intro t
          induction t with
          | zero => simp [stale2Rec]
          | succ t ih =>
            refine ⟨ih.2.1, ih.2.2, ?_⟩
            simp only [stale2Rec]
            nlinarith [ih.1, ih.2.2]
        rcases ((h 1 1 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists with ⟨t, ht⟩
        linarith [(hge t).1]
      · by_contra hge
        push_neg at hge
        by_cases heq : s = goldenCrit
        · subst heq
          have hcos_rec : ∀ t : ℕ,
              Real.cos ((t + 3 : ℕ) * Real.pi / 5) =
                Real.cos ((t + 2 : ℕ) * Real.pi / 5) - goldenCrit * Real.cos (t * Real.pi / 5) := by
            intro t
            have h3 : ((t + 3 : ℕ) : ℝ) * Real.pi / 5 =
                (t : ℝ) * Real.pi / 5 + 3 * Real.pi / 5 := by push_cast; ring
            have h2 : ((t + 2 : ℕ) : ℝ) * Real.pi / 5 =
                (t : ℝ) * Real.pi / 5 + 2 * Real.pi / 5 := by push_cast; ring
            rw [h3, h2, Real.cos_add, Real.cos_add]
            have hsin : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
              rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring]
              exact Real.sin_pi_sub _
            have hcos : Real.cos (3 * Real.pi / 5) = -Real.cos (2 * Real.pi / 5) := by
              rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring]
              exact Real.cos_pi_sub _
            rw [hsin, hcos, cos_two_pi_div_five]
            ring
          have hEq : ∀ t : ℕ,
              stale2Rec goldenCrit 1 (Real.cos (Real.pi / 5)) (Real.cos (2 * Real.pi / 5)) t =
                Real.cos ((t : ℝ) * Real.pi / 5) := by
            intro t
            induction t using Nat.strong_induction_on with
            | _ t ih =>
              match t with
              | 0 => simp [stale2Rec]
              | 1 => simp [stale2Rec]
              | 2 => simp [stale2Rec]
              | t + 3 =>
                rw [stale2Rec, ih (t + 2) (by omega), ih t (by omega), ← hcos_rec t]
          have hlim := h 1 (Real.cos (Real.pi / 5)) (Real.cos (2 * Real.pi / 5))
          rw [funext hEq] at hlim
          rcases Filter.eventually_atTop.mp
            (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))) with ⟨N, hN⟩
          have hval := hN (10 * N) (by omega)
          have hcos1 : Real.cos (((10 * N : ℕ) : ℝ) * Real.pi / 5) = 1 := by
            rw [show ((10 * N : ℕ) : ℝ) * Real.pi / 5 = (N : ℝ) * (2 * Real.pi) by push_cast; ring]
            exact Real.cos_nat_mul_two_pi N
          linarith
        · rcases exists_unstable_stale2_seq (lt_of_le_of_ne hge (Ne.symm heq)) with ⟨x₀, x₁, x₂, hbad⟩
          exact hbad (h x₀ x₁ x₂)
    · intro ⟨hs0, hs1⟩ x₀ x₁ x₂
      have hs_lt1 : s < 1 := lt_trans hs1 goldenCrit_bounds.2
      -- Find negative real root c ∈ (-1, 0) via IVT
      have hPneg : (-1 : ℝ) ^ 3 - (-1 : ℝ) ^ 2 + s < 0 := by linarith
      have hP0 : 0 < (0 : ℝ) ^ 3 - (0 : ℝ) ^ 2 + s := by linarith
      have hcont : ContinuousOn (fun r : ℝ => r ^ 3 - r ^ 2 + s) (Set.Icc (-1) 0) :=
        (by continuity : Continuous (fun r : ℝ => r ^ 3 - r ^ 2 + s)).continuousOn
      rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont
        ⟨hPneg.le, hP0.le⟩ with ⟨c, hcI, hc_eq⟩
      have hc_gt : -1 < c := by
        by_contra hle; have hEq : c = -1 := le_antisymm (not_lt.mp hle) hcI.1; subst hEq; linarith
      have hc_lt0 : c < 0 := by
        by_contra hge; have hEq : c = 0 := le_antisymm hcI.2 (not_lt.mp hge); subst hEq; linarith
      have hc_ne : c ≠ 0 := hc_lt0.ne
      have hce : c ^ 3 - c ^ 2 + s = 0 := hc_eq
      have hfact : ∀ r : ℝ, r ^ 3 - r ^ 2 + s = (r - c) * (r ^ 2 + (c - 1) * r + (-s / c)) := by
        intro r; field_simp [hc_ne]; linear_combination r * hce
      set p : ℝ := 1 - c
      set q : ℝ := -s / c
      have hp_pos : 0 < p := by dsimp only [p]; linarith
      have hq_pos : 0 < q := div_pos_of_neg_of_neg (by linarith) hc_lt0
      set disc : ℝ := p ^ 2 - 4 * q
      have hrec : ∀ t : ℕ, stale2Rec s x₀ x₁ x₂ (t + 3) =
          stale2Rec s x₀ x₁ x₂ (t + 2) - s * stale2Rec s x₀ x₁ x₂ t := fun _ => rfl
      by_cases hd0 : disc = 0
      · -- Double positive real root r₀ = p / 2 ∈ (0, 1)
        set r₀ : ℝ := p / 2
        have hr0_pos : 0 < r₀ := by dsimp only [r₀]; linarith
        have hr0_quad : r₀ ^ 2 + (c - 1) * r₀ + q = 0 := by dsimp only [r₀, p, disc] at *; linear_combination -(1 / 4 : ℝ) * hd0
        have hr0_root : r₀ ^ 3 - r₀ ^ 2 + s = 0 := by rw [hfact r₀, hr0_quad, mul_zero]
        have hr0_lt1 : r₀ < 1 := by
          by_contra hge; push_neg at hge
          have : 0 ≤ r₀ ^ 2 * (r₀ - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          linarith [hr0_root]
        have hd_ne : c - r₀ ≠ 0 := by linarith
        have hr0_deriv : 3 * r₀ ^ 2 - 2 * r₀ = 0 := by
          have hq_eq : q = r₀ ^ 2 := by dsimp only [r₀, p, disc] at *; nlinarith
          have hc_eq' : c = 1 - 2 * r₀ := by dsimp only [r₀, p]; ring
          have hs_eq' : s = -c * r₀ ^ 2 := by
            have h1 : -s / c = r₀ ^ 2 := hq_eq
            field_simp [hc_ne] at h1
            linarith
          nlinarith [hr0_root, hc_eq', hs_eq', hr0_pos]
        set a₃ : ℝ := (x₂ - 2 * r₀ * x₁ + r₀ ^ 2 * x₀) / (c - r₀) ^ 2
        set a₁ : ℝ := x₀ - a₃
        set a₂ : ℝ := (x₁ - a₃ * c) / r₀ - a₁
        have hclosed : ∀ t : ℕ,
            stale2Rec s x₀ x₁ x₂ t = (a₁ + a₂ * (t : ℝ)) * r₀ ^ t + a₃ * c ^ t := by
          intro t
          induction t using Nat.strong_induction_on with
          | _ t ih =>
            match t with
            | 0 => simp [stale2Rec, a₁]
            | 1 => simp [stale2Rec, a₂]; field_simp [hr0_pos.ne']; ring
            | 2 =>
              simp only [stale2Rec, Nat.cast_ofNat, a₂, a₁, a₃]
              field_simp [hr0_pos.ne', hd_ne]; ring
            | t + 3 =>
              rw [stale2Rec, ih (t + 2) (by omega), ih t (by omega)]
              have hp0 : r₀ ^ 3 = r₀ ^ 2 - s := by linarith
              have hpc : c ^ 3 = c ^ 2 - s := by linarith
              push_cast
              calc ((a₁ + a₂ * ((t : ℝ) + 2)) * r₀ ^ (t + 2) + a₃ * c ^ (t + 2)) -
                    s * ((a₁ + a₂ * (t : ℝ)) * r₀ ^ t + a₃ * c ^ t)
                  = (a₁ + a₂ * (t : ℝ)) * r₀ ^ t * (r₀ ^ 2 - s) +
                    a₂ * r₀ ^ t * (2 * r₀ ^ 2) + a₃ * c ^ t * (c ^ 2 - s) := by ring
                _ = (a₁ + a₂ * (t : ℝ)) * r₀ ^ t * r₀ ^ 3 +
                    a₂ * r₀ ^ t * (3 * r₀ ^ 3) + a₃ * c ^ t * c ^ 3 := by
                    have h23 : 2 * r₀ ^ 2 = 3 * r₀ ^ 3 := by linear_combination -r₀ * hr0_deriv
                    rw [h23, ← hp0, ← hpc]
                _ = (a₁ + a₂ * ((t : ℝ) + 3)) * r₀ ^ (t + 3) + a₃ * c ^ (t + 3) := by ring
        rw [funext hclosed]
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0_pos.le hr0_lt1).const_mul a₁
        have h2 := (tendsto_nat_mul_pow_zero hr0_pos.le hr0_lt1).const_mul a₂
        have hc_abs : |c| < 1 := by rw [abs_lt]; constructor <;> linarith
        have h3 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc_abs).const_mul a₃
        have hEq : (fun t : ℕ => (a₁ + a₂ * (t : ℝ)) * r₀ ^ t + a₃ * c ^ t) =
            fun t : ℕ => a₁ * r₀ ^ t + a₂ * ((t : ℝ) * r₀ ^ t) + a₃ * c ^ t := by ext t; ring
        rw [hEq]
        simpa using (h1.add h2).add h3
      · by_cases hd_pos : 0 < disc
        · -- 3 distinct real roots in (-1, 1)
          set d : ℝ := Real.sqrt disc
          have hd_gt : 0 < d := Real.sqrt_pos.mpr hd_pos
          have hd_sq : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hd_pos.le
          set r₁ : ℝ := (p + d) / 2
          set r₂ : ℝ := (p - d) / 2
          have hr1_quad : r₁ ^ 2 + (c - 1) * r₁ + q = 0 := by
            dsimp only [r₁, p]; linear_combination (1 / 4 : ℝ) * hd_sq
          have hr2_quad : r₂ ^ 2 + (c - 1) * r₂ + q = 0 := by
            dsimp only [r₂, p]; linear_combination (1 / 4 : ℝ) * hd_sq
          have hr1_root : r₁ ^ 3 - r₁ ^ 2 + s = 0 := by rw [hfact r₁, hr1_quad, mul_zero]
          have hr2_root : r₂ ^ 3 - r₂ ^ 2 + s = 0 := by rw [hfact r₂, hr2_quad, mul_zero]
          have hr1_pos : 0 < r₁ := by dsimp only [r₁]; linarith
          have hr2_pos : 0 < r₂ := by
            have hprod : r₁ * r₂ = q := by
              dsimp only [r₁, r₂]
              calc (p + d) / 2 * ((p - d) / 2) = (p ^ 2 - d ^ 2) / 4 := by ring
                _ = q := by rw [hd_sq]; ring
            exact (mul_pos_iff_of_pos_left hr1_pos).mp (hprod.symm ▸ hq_pos)
          have hr1_lt1 : r₁ < 1 := by
            by_contra hge; push_neg at hge
            have : 0 ≤ r₁ ^ 2 * (r₁ - 1) := mul_nonneg (sq_nonneg _) (by linarith)
            linarith [hr1_root]
          have hr2_lt1 : r₂ < 1 := by
            by_contra hge; push_neg at hge
            have : 0 ≤ r₂ ^ 2 * (r₂ - 1) := mul_nonneg (sq_nonneg _) (by linarith)
            linarith [hr2_root]
          exact cubic_rec_tendsto_zero_of_distinct s _ hrec (r₁ : ℂ) (r₂ : ℂ) (c : ℂ)
            (by
              intro r hr
              rcases hr with rfl | rfl | rfl
              · exact_mod_cast hr1_root
              · exact_mod_cast hr2_root
              · exact_mod_cast hc_eq)
            (by exact_mod_cast (by dsimp only [r₁, r₂]; linarith : r₁ ≠ r₂))
            (by exact_mod_cast (by linarith : r₁ ≠ c))
            (by exact_mod_cast (by linarith : r₂ ≠ c))
            (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1_pos]; exact hr1_lt1)
            (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2_pos]; exact hr2_lt1)
            (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hc_gt, lt_trans hc_lt0 zero_lt_one⟩)
        · -- Complex conjugate roots with ‖r‖² = q < 1
          have hd_neg : disc < 0 := lt_of_le_of_ne (not_lt.mp hd_pos) hd0
          set y : ℝ := Real.sqrt (-disc) / 2
          have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
          have hy_sq : y ^ 2 = q - (p / 2) ^ 2 := by
            dsimp only [y, disc]
            have hsr := Real.sq_sqrt (by linarith : 0 ≤ -(p ^ 2 - 4 * q))
            linear_combination (1 / 4 : ℝ) * hsr
          set r₁ : ℂ := ⟨p / 2, y⟩
          set r₂ : ℂ := ⟨p / 2, -y⟩
          have hr1_quad : r₁ ^ 2 + ((c - 1 : ℝ) : ℂ) * r₁ + (q : ℂ) = 0 := by
            apply Complex.ext
            · simp [r₁, pow_two]; dsimp only [p] at *; linear_combination -hy_sq
            · simp [r₁, pow_two]; dsimp only [p]; ring
          have hr2_quad : r₂ ^ 2 + ((c - 1 : ℝ) : ℂ) * r₂ + (q : ℂ) = 0 := by
            apply Complex.ext
            · simp [r₂, pow_two]; dsimp only [p] at *; linear_combination -hy_sq
            · simp [r₂, pow_two]; dsimp only [p]; ring
          have hfactC : ∀ r : ℂ, r ^ 3 - r ^ 2 + (s : ℂ) =
              (r - (c : ℂ)) * (r ^ 2 + ((c - 1 : ℝ) : ℂ) * r + (q : ℂ)) := by
            intro r
            have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
            have hce : (c : ℂ) ^ 3 - (c : ℂ) ^ 2 + (s : ℂ) = 0 := by exact_mod_cast hc_eq
            dsimp only [q]; push_cast; field_simp [hcc]; linear_combination r * hce
          have hq_eq : q ^ 3 - s * q - s ^ 2 = 0 := by
            dsimp only [q]; field_simp [hc_ne]; linear_combination -s ^ 2 * hce
          have hq_lt1 : q < 1 := by
            by_contra hge; push_neg at hge
            linarith [cubic_pos_of_ge_one hs0 hs1 hge]
          have hnorm_lt : ∀ r : ℂ, r.re ^ 2 + r.im ^ 2 = q → ‖r‖ < 1 := by
            intro r hns
            have hsq : ‖r‖ ^ 2 < 1 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simpa [← sq] using lt_of_eq_of_lt hns hq_lt1
            nlinarith [norm_nonneg r]
          exact cubic_rec_tendsto_zero_of_distinct s _ hrec r₁ r₂ (c : ℂ)
            (by
              intro r hr
              rcases hr with rfl | rfl | rfl
              · rw [hfactC, hr1_quad, mul_zero]
              · rw [hfactC, hr2_quad, mul_zero]
              · exact_mod_cast hc_eq)
            (by intro h; have := congrArg Complex.im h; simp [r₁, r₂] at this; linarith [hy_pos])
            (by intro h; have := congrArg Complex.im h; simp [r₁] at this; exact hy_pos.ne' this)
            (by intro h; have := congrArg Complex.im h; simp [r₂] at this; exact hy_pos.ne' this)
            (hnorm_lt r₁ (by simp [r₁]; linarith [hy_sq]))
            (hnorm_lt r₂ (by simp [r₂]; linarith [hy_sq]))
            (by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hc_gt, lt_trans hc_lt0 zero_lt_one⟩)
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have h3 : ((t + 3 : ℕ) : ℝ) * Real.pi / 5 =
          (t : ℝ) * Real.pi / 5 + 3 * Real.pi / 5 := by push_cast; ring
      have h2 : ((t + 2 : ℕ) : ℝ) * Real.pi / 5 =
          (t : ℝ) * Real.pi / 5 + 2 * Real.pi / 5 := by push_cast; ring
      rw [h3, h2, Real.cos_add, Real.cos_add]
      have hsin : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
        rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring]
        exact Real.sin_pi_sub _
      have hcos : Real.cos (3 * Real.pi / 5) = -Real.cos (2 * Real.pi / 5) := by
        rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring]
        exact Real.cos_pi_sub _
      rw [hsin, hcos, cos_two_pi_div_five]
      ring
    · intro t
      constructor
      · rw [show ((t + 5 : ℕ) : ℝ) * Real.pi / 5 = (t : ℝ) * Real.pi / 5 + Real.pi by
              push_cast; ring, Real.cos_add_pi]
      · rw [show ((t + 10 : ℕ) : ℝ) * Real.pi / 5 = (t : ℝ) * Real.pi / 5 + 2 * Real.pi by
              push_cast; ring, Real.cos_add_two_pi]
    · intro k hk1 hk10
      simp only [Nat.cast_zero, zero_mul, zero_div, Real.cos_zero]
      have hpi := Real.pi_pos
      have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi / 5 := by positivity
      by_cases h5 : k ≤ 5
      · have hle : (k : ℝ) * Real.pi / 5 ≤ Real.pi := by
          have : (k : ℝ) ≤ 5 := by exact_mod_cast h5
          nlinarith
        rw [← Real.cos_zero]; exact (Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hk_pos.le, hle⟩ hk_pos).ne
      · have hk' : (10 - k : ℕ) ≤ 5 := by omega
        have hk'_pos : (0 : ℝ) < ((10 - k : ℕ) : ℝ) * Real.pi / 5 := by
          have : (0 : ℝ) < ((10 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 10 - k)
          positivity
        have hk'_le : ((10 - k : ℕ) : ℝ) * Real.pi / 5 ≤ Real.pi := by
          have : ((10 - k : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hk'
          nlinarith
        have heq : Real.cos ((k : ℝ) * Real.pi / 5) =
            Real.cos (((10 - k : ℕ) : ℝ) * Real.pi / 5) := by
          rw [show (k : ℝ) * Real.pi / 5 = 2 * Real.pi - ((10 - k : ℕ) : ℝ) * Real.pi / 5 by
                have hk_cast : ((10 - k : ℕ) : ℝ) = 10 - (k : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; norm_num
                rw [hk_cast]; ring]
          exact Real.cos_two_pi_sub _
        rw [heq]
        rw [← Real.cos_zero]; exact (Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hk'_pos.le, hk'_le⟩ hk'_pos).ne

/-! ### Part 5: Non-Convex Quartic Double-Well Strict Saddle Bonus -/

noncomputable def quarticSaddleLoss (γ L x y : ℝ) : ℝ :=
  -(γ / 2) * x ^ 2 + (1 / 4 : ℝ) * x ^ 4 + (L / 2) * y ^ 2

def quarticSaddleStep (η γ L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - η * (-γ * p.1 + p.1 ^ 3), (1 - η * L) * p.2)

theorem quartic_strict_saddle_nonconvex_bonus (γ L η : ℝ)
    (hγ : 0 < γ) (hL : 0 < L) (hη : 0 < η) (hηL : η * L < 2) (hηγ : η * γ ≤ 1 / 3) :
    -- (a) Global minima at (±√γ, 0) with strictly negative value -γ²/4
    (∀ x y : ℝ, -γ ^ 2 / 4 ≤ quarticSaddleLoss γ L x y) ∧
    quarticSaddleLoss γ L (Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    quarticSaddleLoss γ L (-Real.sqrt γ) 0 = -γ ^ 2 / 4 ∧
    -- (b) Deterministic GD on {x = 0} stays trapped forever with nonnegative loss
    (∀ y₀ : ℝ, ∀ t : ℕ,
      ((quarticSaddleStep η γ L)^[t] (0, y₀)).1 = 0 ∧
      0 ≤ quarticSaddleLoss γ L ((quarticSaddleStep η γ L)^[t] (0, y₀)).1
        ((quarticSaddleStep η γ L)^[t] (0, y₀)).2) ∧
    -- (c) Any nonzero 0 < |x₀| < √γ strictly amplifies and enters the negative-loss basin x² < 2γ
    (∀ x₀ y₀ : ℝ, 0 < |x₀| → |x₀| < Real.sqrt γ →
      let p₁ := quarticSaddleStep η γ L (x₀, y₀)
      |x₀| < |p₁.1| ∧ p₁.1 ^ 2 < 2 * γ ∧
      (y₀ = 0 → quarticSaddleLoss γ L p₁.1 p₁.2 < 0)) := by
  have _ := hηL
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold quarticSaddleLoss
    nlinarith [sq_nonneg (x ^ 2 - γ), sq_nonneg y]
  · unfold quarticSaddleLoss; nlinarith [hsqγ]
  · unfold quarticSaddleLoss; nlinarith [hsqγ]
  · intro y₀ t
    have hiter : (quarticSaddleStep η γ L)^[t] (0, y₀) = (0, (1 - η * L) ^ t * y₀) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, quarticSaddleStep]
        simp [pow_succ]; ring
    rw [hiter]
    exact ⟨rfl, by
      unfold quarticSaddleLoss
      have hterm := mul_nonneg (div_nonneg hL.le (by norm_num : (0 : ℝ) ≤ 2))
        (sq_nonneg ((1 - η * L) ^ t * y₀))
      linarith⟩
  · intro x₀ y₀ hx0 hxlt
    dsimp only [quarticSaddleStep]
    have hxsq_pos : 0 < x₀ ^ 2 := by
      simpa [sq_abs] using sq_pos_of_pos hx0
    have hxsq_lt : x₀ ^ 2 < γ := by
      have := mul_self_lt_mul_self (abs_nonneg x₀) hxlt
      have h1 : x₀ ^ 2 < Real.sqrt γ ^ 2 := by simpa [sq, sq_abs] using this
      rwa [hsqγ] at h1
    have hfac : x₀ - η * (-γ * x₀ + x₀ ^ 3) = x₀ * (1 + η * (γ - x₀ ^ 2)) := by ring
    rw [hfac]
    have hmul_gt1 : 1 < 1 + η * (γ - x₀ ^ 2) := by nlinarith
    have hmul_le : 1 + η * (γ - x₀ ^ 2) ≤ 4 / 3 := by nlinarith
    have hsq_le : (1 + η * (γ - x₀ ^ 2)) ^ 2 ≤ 16 / 9 := by nlinarith
    have hp_lt : (x₀ * (1 + η * (γ - x₀ ^ 2))) ^ 2 < 2 * γ := by
      rw [mul_pow]
      have h1 : x₀ ^ 2 * (1 + η * (γ - x₀ ^ 2)) ^ 2 ≤ x₀ ^ 2 * (16 / 9) :=
        mul_le_mul_of_nonneg_left hsq_le hxsq_pos.le
      linarith
    refine ⟨?_, hp_lt, ?_⟩
    · rw [abs_mul, abs_of_pos (show 0 < 1 + η * (γ - x₀ ^ 2) by linarith)]
      exact lt_mul_of_one_lt_right hx0 hmul_gt1
    · intro hy0; subst hy0
      unfold quarticSaddleLoss
      set z : ℝ := x₀ * (1 + η * (γ - x₀ ^ 2))
      have hz_pos : 0 < z ^ 2 := by
        dsimp only [z]; rw [mul_pow]; exact mul_pos hxsq_pos (by nlinarith)
      have hEq : -(γ / 2) * z ^ 2 + (1 / 4 : ℝ) * z ^ 4 = -(1 / 4 : ℝ) * z ^ 2 * (2 * γ - z ^ 2) := by
        ring
      have h2 : 0 < z ^ 2 * (2 * γ - z ^ 2) := mul_pos hz_pos (by linarith)
      linarith

/-! ### Part 6: Concrete Numerical Witnesses -/

theorem saddle_diloco_async_o40_witness :
    -- (a) Strict saddle (γ = 1, L = 2, η = 1/2, r = 1/10, R = 1, T = 6)
    (let lam : Fin 2 → ℝ := ![-1, 2]
     let x₀ : Fin 2 → ℝ := ![1 / 10, 1]
     orthSaddleLoss lam 1 ((orthSaddleStep (1 / 2) lam 1)^[6] x₀) ≤
       orthSaddleLoss lam 1 x₀ - 99 / 200 ∧
     1 ≤ |(1 + (1 / 2 : ℝ) * 1) ^ 6 * (1 / 10 : ℝ)|) ∧
    -- (b) DiLoCo (λ = 1, η = 1/2, ζ² = 4): D₁ = 1, D₂ = 9/4, D₃ = 49/16, α* = 4/3 at H = 2
    (let xStar : Fin 2 → ℝ := ![2, -2]
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[1] (0 : ℝ)) = 1 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[2] (0 : ℝ)) = 9 / 4 ∧
     workerDisp (fun m => (localQuadStep (1 / 2) 1 (xStar m))^[3] (0 : ℝ)) = 49 / 16 ∧
     (1 / (1 - (1 - (1 / 2 : ℝ) * 1) ^ 2) : ℝ) = 4 / 3) ∧
    -- (c) Async-SGD τ = 1 period-6 orbit at s = 1
    (stale1Rec 1 1 0 0 = 1 ∧ stale1Rec 1 1 0 1 = 0 ∧ stale1Rec 1 1 0 2 = -1 ∧
     stale1Rec 1 1 0 3 = -1 ∧ stale1Rec 1 1 0 4 = 0 ∧ stale1Rec 1 1 0 5 = 1 ∧
     stale1Rec 1 1 0 6 = 1) ∧
    -- (d) Async-SGD τ = 2 golden-ratio boundary shrinkage & factorization
    (1 / 2 < goldenCrit ∧ goldenCrit < 1 ∧ (1 : ℝ) < 2 ∧
     ∀ r : ℝ, r ^ 3 - r ^ 2 + goldenCrit =
       (r + goldenCrit) * (r ^ 2 - (1 + goldenCrit) * r + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    constructor
    · have hconj := orthSaddleStep_iter_conj (1 / 2) ![-1, 2] (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (by simp) ![1 / 10, 1] 6
      unfold orthSaddleLoss diagSaddleLoss
      rw [hconj, Matrix.transpose_one, Matrix.one_mulVec]
      simp [Fin.sum_univ_two]; norm_num
    · norm_num
  · dsimp only
    have hD : ∀ h : ℕ, workerDisp (fun m => (localQuadStep (1 / 2) 1 (![2, -2] m))^[h] (0 : ℝ)) =
        (1 - (1 / 2 : ℝ) ^ h) ^ 2 * 4 := by
      intro h
      have h0 := (diloco_local_sgd_drift_tradeoff (M := 2) (by norm_num) 1 (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (![2, -2] : Fin 2 → ℝ) (0 : ℝ)).2.2.1 h
      have hζ : workerDisp (![2, -2] : Fin 2 → ℝ) = 4 := by
        unfold workerDisp workerMean
        simp [Fin.sum_univ_two]; norm_num
      rw [hζ] at h0
      norm_num at h0
      exact h0
    refine ⟨?_, ?_, ?_, by norm_num⟩
    · rw [hD 1]; norm_num
    · rw [hD 2]; norm_num
    · rw [hD 3]; norm_num
  · have h0 : stale1Rec 1 1 0 0 = 1 := rfl
    have h1 : stale1Rec 1 1 0 1 = 0 := rfl
    have h2 : stale1Rec 1 1 0 2 = -1 := by simp [stale1Rec]
    have h3 : stale1Rec 1 1 0 3 = -1 := by simp [stale1Rec]
    have h4 : stale1Rec 1 1 0 4 = 0 := by
      change stale1Rec 1 1 0 3 - 1 * stale1Rec 1 1 0 2 = 0; rw [h3, h2]; ring
    have h5 : stale1Rec 1 1 0 5 = 1 := by
      change stale1Rec 1 1 0 4 - 1 * stale1Rec 1 1 0 3 = 1; rw [h4, h3]; ring
    have h6 : stale1Rec 1 1 0 6 = 1 := by
      change stale1Rec 1 1 0 5 - 1 * stale1Rec 1 1 0 4 = 1; rw [h5, h4]; ring
    exact ⟨h0, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨goldenCrit_bounds.1, goldenCrit_bounds.2, by norm_num, ?_⟩
    exact (async_sgd_tau2_golden_ratio_iff goldenCrit).1

end TheoryLab.NNSubRiemannian.O40
