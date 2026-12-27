import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# O44 (`O-9` | Level-2 Deepening toward `✅ SOLID`): Hessian-Lipschitz Coupled Saddle Escape,
# Heterogeneous Non-Scalar Matrix Local-SGD Bias & Random-Delay Async-SGD Moment Separation

Deepens the **Level-2 Non-Convex Saddle Escape, Perturbed GD & Distributed Optimization (`O-9`)**
frontier (**206th Lean file in `TheoryLab`!**), resolving all three gaps beyond `O40`:

1. **`pgd_hessian_lipschitz_coupling_escape`**:
   - Jin et al. (2017) coupled-sequence escape mechanism in arbitrary `n`-D `Fin n → ℝ` (splitting
     escape coordinate `u = w 0` and orthogonal block `v = (w j)_{j ≠ 0}`) for any `ρ`-Hessian-Lipschitz
     non-convex objective around a strict saddle (`H 0 = -γ < 0`, orthogonal eigenvalues `λ_j ∈ [0, 1/η]`).
   - Exact invariant-cone induction `‖v_t‖_∞ ≤ u_t` (using `sup`-norm on orthogonal coords — zero `√2`
     overhead!): under `ρ S ≤ γ / 4`, proves exponential growth `u_t ≥ (1 + η γ / 2)^t r_0`!
   - Exact stuck-region escape: within `T` steps satisfying `2 S < (1 + η γ / 2)^T r_0` (explicitly
     `⌈log(2 S / r_0) / log(1 + η γ / 2)⌉₊`), at least one of `{x_t, x'_t}` MUST exit the ball `B(x_0, S)`.
   - Exact Cauchy–Schwarz Improve-or-Localize loss-drop guarantee: whenever `f(x_{t+1}) ≤ f(x_t) - (η/2) ‖∇f(x_t)‖₂²`,
     exiting `‖x_t - x_0‖₂ > S` forces strict loss decrease `f(x_0) - f(x_t) > S² / (2 η T)`!
   - Also verifies directly that the 2D nonlinear cubic saddle `f(x, y) = -(γ/2) x² + (λ/2) y² + (ρ/6) x³ + (ρ/2) x y²`
     satisfies the exact `ρ`-Hessian-Lipschitz nonlinear residual bound.

2. **`heterogeneous_matrix_local_sgd_exact_bias`**:
   - Arbitrary `M ≥ 1` clients and arbitrary dimension `n` with **heterogeneous, possibly non-commuting
     matrices** `H_m ∈ ℝ^{n×n}` and distinct client optima `x_m^* ∈ ℝ^n`, quadratic loss
     `f_m(x) = ½ (x - x_m^*)ᵀ H_m (x - x_m^*)`.
   - Exact `H`-step local GD matrix unrolling `x_m(H) - x_m^* = (I - η H_m)^H (x_0 - x_m^*)` and exact
     fixed-point condition `∑_m (I - (I - η H_m)^H) (x_0 - x_m^*) = 0`.
   - Exact **`H = 1` unbiasedness**: recovers the true global optimum `(∑ H_m) x_0 = ∑ H_m x_m^*`
     identically for ANY heterogeneous non-commuting `H_m`.
   - Exact **`H = 2` objective-inconsistency bias**:
     `(∑_m H_m) (x_0 - x^*) = (η / 2) ∑_m H_m² (x_0 - x_m^*)`, vanishing when `H_m` are identical
     or `x_m^*` agree, yet strictly nonzero in general!
   - Exact **`H → ∞` FedAvg collapse**: whenever `(I - η H_m)^H → 0`, the effective operator
     converges to `M I_n` and the fixed point converges to the **unweighted client mean**
     `x̄^* = (1/M) ∑_m x_m^*`, NOT the Hessian-weighted global optimum `x^*`!

3. **`random_delay_async_sgd_moment_stability`**:
   - Random-delay Async-SGD `x_{t+1} = x_t - η (λ x_{t - D_t} + ξ_t)` with binary delay `D_t ∈ {0, 1}`
     (`P(D_t = 1) = q ∈ [0, 1]`, `a = η λ > 0`, zero-mean noise `𝔼[ξ_t²] = σ²`).
   - Exact mean-matrix recursion `M(a, q) = ![![1 - a(1-q), -a q], ![1, 0]]` and exact closed-form
     mean-square `(S_t, C_t, d_t)` recursions.
   - Exact closed-form steady-state variance `S* = η² σ² (1 + q a) / (a (2 - a - q a²))`:
     proves `q a² + a < 2` is **strictly necessary** for ANY nonnegative steady-state variance (`σ > 0`),
     exact sharp threshold `a_MS(q) = (-1 + √(1 + 8q)) / (2q)` strictly decreasing from `2 → 1`,
     and strict variance inflation in `q` (`q₁ < q₂ ⇒ S*(a, q₁) < S*(a, q₂)`).
   - Exact global finite-time Lyapunov contraction `V_t = S_t + ((1 - a) / a) d_t` for `0 < a < 1`
     and `q a² + a < 1` (`V_{t+1} ≤ ρ V_t + η² σ² / a` with `ρ = max(1 - a + q a², q a² / (1 - a)) < 1`).
   - **Mean vs. Mean-Square Stability Separation**: at `q = 1/2, a = 8/5`, the expected trajectory
     contracts geometrically (`V_mean(M v) ≤ (9/10) V_mean(v) → 0`), **yet** `2 - a - q a² = -22/25 < 0`,
     so mean-square variance diverges (no bounded nonnegative steady state exists)!

4. **`saddle_localsgd_async_o44_witness`**:
   - Concrete witnesses for all three theorems: 2D cubic-saddle Hessian-Lipschitz residual & coupled
     escape (`γ = 1, ρ = 1, η = 1/4, S = 1/4`), `2×2` heterogeneous non-scalar Local-SGD (`H_0 = diag(2,1),
     H_1 = diag(1,2), x_0^* = (1,0), x_1^* = (0,0)` showing `x* = (2/3, 0)`, `x_fixed(2) = (4/7, 0) ≠ x*`,
     `x_fixed(∞) = (1/2, 0)`), and `q = 1/2, a = 8/5` Async-SGD mean-vs-mean-square separation vs
     `q = 1/2, a = 1/2` steady variance `(20/11) η² σ² > (4/3) η² σ²`!
-/

open BigOperators Filter Matrix
open scoped Topology

namespace TheoryLab.NNSubRiemannian.O44

noncomputable section

/-! ### Part 1: Jin et al. (2017) Hessian-Lipschitz Coupled Saddle Escape -/

def supNormVec {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |v i|)

private lemma supNormVec_le_iff {n : ℕ} (hn : 0 < n) {v : Fin n → ℝ} {M : ℝ} :
    supNormVec hn v ≤ M ↔ ∀ i : Fin n, |v i| ≤ M := by
  unfold supNormVec
  rw [Finset.sup'_le_iff]; simp

/-- **Theorem 1 (`O-9`)**: Jin et al. (2017) Hessian-Lipschitz coupled-sequence strict-saddle
escape in arbitrary `n + 1` dimensions (`Fin (n + 1) → ℝ`), invariant cone `supNorm(v_t) ≤ u_t`,
exponential escape within `⌈log(2 S / r_0) / log(1 + η γ / 2)⌉₊` steps, Cauchy–Schwarz
Improve-or-Localize loss-drop bound `S² / (2 η T)`, and exact 2D nonlinear cubic-saddle
Hessian-Lipschitz verification. -/
theorem pgd_hessian_lipschitz_coupling_escape :
    -- (1) Coupled-sequence invariant cone & exponential escape in Fin (n + 1) → ℝ
    (∀ (n : ℕ) (η γ ρ S r0 : ℝ) (lam : Fin n → ℝ)
      (x x' δ : ℕ → Fin (n + 1) → ℝ),
      0 < η → 0 < γ → 0 ≤ ρ → 0 < S → 0 < r0 →
      ρ * S ≤ γ / 4 →
      (∀ j : Fin n, 0 ≤ lam j ∧ η * lam j ≤ 1) →
      (x' 0 0 - x 0 0 = r0) →
      (∀ j : Fin n, x' 0 j.succ - x 0 j.succ = 0) →
      (∀ t : ℕ, x' (t + 1) 0 - x (t + 1) 0 =
        (1 + η * γ) * (x' t 0 - x t 0) - η * δ t 0) →
      (∀ t : ℕ, ∀ j : Fin n, x' (t + 1) j.succ - x (t + 1) j.succ =
        (1 - η * lam j) * (x' t j.succ - x t j.succ) - η * δ t j.succ) →
      (∀ t : ℕ,
        supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i) ≤ S →
        supNormVec (Nat.succ_pos n) (δ t) ≤
          ρ * S * supNormVec (Nat.succ_pos n) (fun i => x' t i - x t i)) →
      ∀ T : ℕ, 2 * S < (1 + η * γ / 2) ^ T * r0 →
        (∃ t ≤ T, S < supNormVec (Nat.succ_pos n) (fun i => x t i - x 0 i) ∨
          S < supNormVec (Nat.succ_pos n) (fun i => x' t i - x 0 i))) ∧
    -- (2) Explicit ceiling escape time bound
    (∀ (η γ S r0 : ℝ), 0 < η → 0 < γ → 0 < S → 0 < r0 →
      let T : ℕ := Nat.ceil (Real.log (2 * S / r0) / Real.log (1 + η * γ / 2)) + 1
      2 * S < (1 + η * γ / 2) ^ T * r0) ∧
    -- (3) Cauchy-Schwarz Improve-or-Localize: exiting Euclidean radius S forces S²/(2ηT) loss drop
    (∀ (m : ℕ) (η S : ℝ) (f : ℕ → ℝ) (g : ℕ → Fin m → ℝ) (x : ℕ → Fin m → ℝ) (T : ℕ),
      0 < η → 0 < S → 0 < T →
      (∀ t < T, ∀ i : Fin m, x (t + 1) i = x t i - η * g t i) →
      (∀ t < T, f (t + 1) ≤ f t - (η / 2) * ∑ i : Fin m, (g t i) ^ 2) →
      S ^ 2 < ∑ i : Fin m, (x T i - x 0 i) ^ 2 →
      S ^ 2 / (2 * η * (T : ℝ)) < f 0 - f T) ∧
    -- (4) Exact 2D nonlinear cubic-saddle Hessian-Lipschitz residual check
    (∀ (γ lam ρ : ℝ), 0 ≤ ρ →
      let δ := fun (z z' : Fin 2 → ℝ) (i : Fin 2) =>
        match i with
        | ⟨0, _⟩ => (ρ / 2) * ((z' 0 ^ 2 + z' 1 ^ 2) - (z 0 ^ 2 + z 1 ^ 2))
        | ⟨1, _⟩ => ρ * (z' 0 * z' 1 - z 0 * z 1)
      ∀ (z z' : Fin 2 → ℝ) (S : ℝ),
        supNormVec (by norm_num) z ≤ S → supNormVec (by norm_num) z' ≤ S →
        ∀ i : Fin 2, |δ z z' i| ≤ 2 * ρ * S * supNormVec (by norm_num) (fun k => z' k - z k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n η γ ρ S r0 lam x x' δ hη hγ hρ hS hr0 hρS hlam hu0 hv0 hrec0 hrecj hδ T hbig
    by_contra hstay
    push_neg at hstay
    set w := fun t i => x' t i - x t i
    have hcone : ∀ t ≤ T, (1 + η * γ / 2) ^ t * r0 ≤ w t 0 ∧
        ∀ j : Fin n, |w t j.succ| ≤ w t 0 := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨by simp [w, hu0], fun j => ?_⟩
        simp [w, hu0, hv0 j, hr0.le]
      | succ t ih =>
        have ih' := ih (Nat.le_of_succ_le ht)
        have hu_pos : 0 ≤ w t 0 := le_trans (by positivity) ih'.1
        have hw_sup : supNormVec (Nat.succ_pos n) (w t) ≤ w t 0 := by
          rw [supNormVec_le_iff]
          intro i
          refine Fin.cases ?_ ?_ i
          · rw [abs_of_nonneg hu_pos]
          · exact ih'.2
        have hδ_le : supNormVec (Nat.succ_pos n) (δ t) ≤ (γ / 4) * w t 0 := by
          have hs := hstay t (Nat.le_of_succ_le ht)
          calc supNormVec (Nat.succ_pos n) (δ t)
              ≤ ρ * S * supNormVec (Nat.succ_pos n) (w t) := hδ t hs.1 hs.2
            _ ≤ (γ / 4) * w t 0 :=
                mul_le_mul hρS hw_sup (le_trans (abs_nonneg _)
                  (Finset.le_sup' (fun k => |w t k|) (Finset.mem_univ 0))) (by linarith)
        have hδ0 : |δ t 0| ≤ (γ / 4) * w t 0 :=
          le_trans (Finset.le_sup' (fun k => |δ t k|) (Finset.mem_univ 0)) hδ_le
        have hu_step : (1 + η * γ / 2) * w t 0 ≤ w (t + 1) 0 := by
          have h1 : w (t + 1) 0 = (1 + η * γ) * w t 0 - η * δ t 0 := hrec0 t
          have h2 : δ t 0 ≤ (γ / 4) * w t 0 := (abs_le.mp hδ0).2
          rw [h1]
          have h3 : η * δ t 0 ≤ η * ((γ / 4) * w t 0) := mul_le_mul_of_nonneg_left h2 hη.le
          have h4 : 0 ≤ η * γ * w t 0 := mul_nonneg (mul_nonneg hη.le hγ.le) hu_pos
          linarith
        refine ⟨?_, ?_⟩
        · rw [pow_succ']
          calc (1 + η * γ / 2) * (1 + η * γ / 2) ^ t * r0
              = (1 + η * γ / 2) * ((1 + η * γ / 2) ^ t * r0) := by ring
            _ ≤ (1 + η * γ / 2) * w t 0 := mul_le_mul_of_nonneg_left ih'.1 (by positivity)
            _ ≤ w (t + 1) 0 := hu_step
        · intro j
          have hδj : |δ t j.succ| ≤ (γ / 4) * w t 0 :=
            le_trans (Finset.le_sup' (fun k => |δ t k|) (Finset.mem_univ j.succ)) hδ_le
          have hc0 : 0 ≤ 1 - η * lam j := by linarith [(hlam j).2]
          have hc1 : 1 - η * lam j ≤ 1 := by nlinarith [(hlam j).1]
          have hstepj : w (t + 1) j.succ = (1 - η * lam j) * w t j.succ - η * δ t j.succ := hrecj t j
          calc |w (t + 1) j.succ|
              = |(1 - η * lam j) * w t j.succ - η * δ t j.succ| := by rw [hstepj]
            _ ≤ |(1 - η * lam j) * w t j.succ| + |η * δ t j.succ| := abs_sub _ _
            _ = (1 - η * lam j) * |w t j.succ| + η * |δ t j.succ| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_pos hη]
            _ ≤ 1 * w t 0 + η * ((γ / 4) * w t 0) :=
                add_le_add (mul_le_mul hc1 (ih'.2 j) (abs_nonneg _) zero_le_one)
                  (mul_le_mul_of_nonneg_left hδj hη.le)
            _ ≤ (1 + η * γ / 2) * w t 0 := by
                have h4 : 0 ≤ η * γ * w t 0 := mul_nonneg (mul_nonneg hη.le hγ.le) hu_pos
                linarith
            _ ≤ w (t + 1) 0 := hu_step
    have hT := (hcone T le_rfl).1
    have htri : w T 0 ≤ supNormVec (Nat.succ_pos n) (fun i => x T i - x 0 i) +
        supNormVec (Nat.succ_pos n) (fun i => x' T i - x 0 i) := by
      have h1 : |x T 0 - x 0 0| ≤ supNormVec (Nat.succ_pos n) (fun i => x T i - x 0 i) :=
        Finset.le_sup' (fun k => |x T k - x 0 k|) (Finset.mem_univ 0)
      have h2 : |x' T 0 - x 0 0| ≤ supNormVec (Nat.succ_pos n) (fun i => x' T i - x 0 i) :=
        Finset.le_sup' (fun k => |x' T k - x 0 k|) (Finset.mem_univ 0)
      change x' T 0 - x T 0 ≤ _
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    have hsT := hstay T le_rfl
    linarith
  · intro η γ S r0 hη hγ hS hr0
    intro T
    have hbase_gt1 : 1 < 1 + η * γ / 2 := by linarith [mul_pos hη hγ]
    have hlog_pos : 0 < Real.log (1 + η * γ / 2) := Real.log_pos hbase_gt1
    have hT_gt : Real.log (2 * S / r0) / Real.log (1 + η * γ / 2) < (T : ℝ) := by
      dsimp only [T]; push_cast
      linarith [Nat.le_ceil (Real.log (2 * S / r0) / Real.log (1 + η * γ / 2))]
    have hlog_lt : Real.log (2 * S / r0) < (T : ℝ) * Real.log (1 + η * γ / 2) :=
      (div_lt_iff₀ hlog_pos).mp hT_gt
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity), show (T : ℝ) * Real.log (1 + η * γ / 2) =
      Real.log ((1 + η * γ / 2) ^ T) from (Real.log_pow _ _).symm,
      Real.exp_log (by positivity)] at hexp
    exact (div_lt_iff₀ hr0).mp hexp
  · intro m η S f g x T hη hS hT hx hf hdist
    have htele : ∀ i : Fin m, x T i - x 0 i = -η * ∑ t ∈ Finset.range T, g t i := by
      intro i
      have hsum : ∀ k ≤ T, x k i - x 0 i = -η * ∑ t ∈ Finset.range k, g t i := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, hx k (Nat.lt_of_succ_le hk)]
          linarith [ih (Nat.le_of_succ_le hk)]
      exact hsum T le_rfl
    have hcs_i : ∀ i : Fin m, (∑ t ∈ Finset.range T, g t i) ^ 2 ≤
        (T : ℝ) * ∑ t ∈ Finset.range T, (g t i) ^ 2 := by
      intro i
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ => (1 : ℝ)) (fun t => g t i)
      simpa [Finset.sum_const, nsmul_eq_mul] using h
    have hsum_dist : ∑ i : Fin m, (x T i - x 0 i) ^ 2 ≤
        η ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T, ∑ i : Fin m, (g t i) ^ 2 := by
      calc ∑ i : Fin m, (x T i - x 0 i) ^ 2
          = η ^ 2 * ∑ i : Fin m, (∑ t ∈ Finset.range T, g t i) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [htele i]; ring
        _ ≤ η ^ 2 * ∑ i : Fin m, (T : ℝ) * ∑ t ∈ Finset.range T, (g t i) ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hcs_i i) (sq_nonneg η)
        _ = η ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T, ∑ i : Fin m, (g t i) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]; ring
    have hdrop : (η / 2) * ∑ t ∈ Finset.range T, ∑ i : Fin m, (g t i) ^ 2 ≤ f 0 - f T := by
      have hsum : ∀ k ≤ T, (η / 2) * ∑ t ∈ Finset.range k, ∑ i : Fin m, (g t i) ^ 2 ≤ f 0 - f k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := hf k (Nat.lt_of_succ_le hk)
          linarith
      exact hsum T le_rfl
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_lt_iff₀ (by positivity : 0 < 2 * η * (T : ℝ))]
    calc S ^ 2 < ∑ i : Fin m, (x T i - x 0 i) ^ 2 := hdist
      _ ≤ η ^ 2 * (T : ℝ) * ∑ t ∈ Finset.range T, ∑ i : Fin m, (g t i) ^ 2 := hsum_dist
      _ = ((η / 2) * ∑ t ∈ Finset.range T, ∑ i : Fin m, (g t i) ^ 2) * (2 * η * (T : ℝ)) := by ring
      _ ≤ (f 0 - f T) * (2 * η * (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hdrop (by positivity)
  · intro _ _ ρ hρ δ z z' S hz hz' i
    have h0 : |z 0| ≤ S := le_trans (Finset.le_sup' (fun k => |z k|) (Finset.mem_univ 0)) hz
    have h1 : |z 1| ≤ S := le_trans (Finset.le_sup' (fun k => |z k|) (Finset.mem_univ 1)) hz
    have h0' : |z' 0| ≤ S := le_trans (Finset.le_sup' (fun k => |z' k|) (Finset.mem_univ 0)) hz'
    have h1' : |z' 1| ≤ S := le_trans (Finset.le_sup' (fun k => |z' k|) (Finset.mem_univ 1)) hz'
    set d := supNormVec (by norm_num) (fun k : Fin 2 => z' k - z k)
    have hd0 : |z' 0 - z 0| ≤ d := Finset.le_sup' (fun k => |z' k - z k|) (Finset.mem_univ 0)
    have hd1 : |z' 1 - z 1| ≤ d := Finset.le_sup' (fun k => |z' k - z k|) (Finset.mem_univ 1)
    have hS_nn : 0 ≤ S := le_trans (abs_nonneg _) h0
    fin_cases i
    · dsimp only [δ]
      have hfac : (z' 0 ^ 2 + z' 1 ^ 2) - (z 0 ^ 2 + z 1 ^ 2) =
          (z' 0 + z 0) * (z' 0 - z 0) + (z' 1 + z 1) * (z' 1 - z 1) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ / 2)]
      have ht := abs_add_le ((z' 0 + z 0) * (z' 0 - z 0)) ((z' 1 + z 1) * (z' 1 - z 1))
      rw [abs_mul, abs_mul] at ht
      have hs0 : |z' 0 + z 0| ≤ 2 * S := by linarith [abs_add_le (z' 0) (z 0)]
      have hs1 : |z' 1 + z 1| ≤ 2 * S := by linarith [abs_add_le (z' 1) (z 1)]
      calc (ρ / 2) * |(z' 0 + z 0) * (z' 0 - z 0) + (z' 1 + z 1) * (z' 1 - z 1)|
          ≤ (ρ / 2) * (|z' 0 + z 0| * |z' 0 - z 0| + |z' 1 + z 1| * |z' 1 - z 1|) :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ ≤ (ρ / 2) * ((2 * S) * d + (2 * S) * d) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hs0 hd0 (abs_nonneg _) (by positivity))
              (mul_le_mul hs1 hd1 (abs_nonneg _) (by positivity))) (by positivity)
        _ = 2 * ρ * S * d := by ring
    · dsimp only [δ]
      have hfac : z' 0 * z' 1 - z 0 * z 1 = z' 0 * (z' 1 - z 1) + z 1 * (z' 0 - z 0) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hρ]
      have ht := abs_add_le (z' 0 * (z' 1 - z 1)) (z 1 * (z' 0 - z 0))
      rw [abs_mul, abs_mul] at ht
      calc ρ * |z' 0 * (z' 1 - z 1) + z 1 * (z' 0 - z 0)|
          ≤ ρ * (|z' 0| * |z' 1 - z 1| + |z 1| * |z' 0 - z 0|) :=
            mul_le_mul_of_nonneg_left ht hρ
        _ ≤ ρ * (S * d + S * d) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul h0' hd1 (abs_nonneg _) hS_nn)
              (mul_le_mul h1 hd0 (abs_nonneg _) hS_nn)) hρ
        _ = 2 * ρ * S * d := by ring

/-! ### Part 2: Heterogeneous Non-Scalar Matrix Local-SGD / DiLoCo Exact Bias -/

def localStep {n : ℕ} (η : ℝ) (Hm : Matrix (Fin n) (Fin n) ℝ) (xm x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - η * Matrix.mulVec Hm (fun j => x j - xm j) i

def effOp {M n : ℕ} (η : ℝ) (Hmat : Fin M → Matrix (Fin n) (Fin n) ℝ) (H : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ m : Fin M, (1 - (1 - η • Hmat m) ^ H)

/-- **Theorem 2 (`O-9`)**: Exact matrix-level heterogeneous Local-SGD / FedAvg / DiLoCo bias
for arbitrary `M ≥ 1` clients and arbitrary (possibly non-commuting!) `n × n` matrices `H_m`:
exact `H`-step unrolling, exact `H = 1` unbiasedness, exact `H = 2` objective-inconsistency
formula `(∑ H_m)(x₀ - x*) = (η/2) ∑ H_m²(x₀ - x_m*)`, and exact `H → ∞` FedAvg collapse to the
unweighted client mean `(1/M) ∑ x_m*` (not the Hessian-weighted global optimum!). -/
theorem heterogeneous_matrix_local_sgd_exact_bias {M n : ℕ} (hM : 0 < M)
    (η : ℝ) (Hmat : Fin M → Matrix (Fin n) (Fin n) ℝ) (xOpt : Fin M → Fin n → ℝ) :
    let Hsum : Matrix (Fin n) (Fin n) ℝ := ∑ m : Fin M, Hmat m
    let rhsSum : Fin n → ℝ := ∑ m : Fin M, Matrix.mulVec (Hmat m) (xOpt m)
    -- (1) Exact H-step matrix unrolling (arbitrary non-commuting H_m!)
    (∀ (m : Fin M) (H : ℕ) (x0 : Fin n → ℝ),
      (localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m =
        Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m)) ∧
    -- (2) Exact sync-round average fixed-point characterization
    (∀ (H : ℕ) (x0 : Fin n → ℝ),
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 = x0) ↔
        Matrix.mulVec (effOp η Hmat H) x0 =
          ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m)) ∧
    -- (3) H = 1 exact unbiasedness for ALL heterogeneous non-commuting H_m
    (η ≠ 0 → ∀ x0 : Fin n → ℝ,
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[1] x0 = x0) ↔
        Matrix.mulVec Hsum x0 = rhsSum) ∧
    -- (4) H = 2 exact objective-inconsistency bias equation
    (η ≠ 0 → ∀ (x0 xStar : Fin n → ℝ),
      Matrix.mulVec Hsum xStar = rhsSum →
      ((M : ℝ)⁻¹ • ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[2] x0 = x0) →
      Matrix.mulVec Hsum (x0 - xStar) =
        (η / 2) • ∑ m : Fin M, Matrix.mulVec (Hmat m * Hmat m) (x0 - xOpt m)) ∧
    -- (5) H → ∞ FedAvg collapse: if (I - η H_m)^H → 0 entrywise, fixed-point limit is mean(xOpt)
    (∀ (m : Fin M) (i j : Fin n),
      Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0) →
      Tendsto (fun H : ℕ => (1 - (1 - η • Hmat m) ^ H) i j) atTop (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) ∧
    ((∀ (m : Fin M) (i j : Fin n),
        Tendsto (fun H : ℕ => ((1 - η • Hmat m) ^ H) i j) atTop (𝓝 0)) →
      ∀ (x0 : Fin n → ℝ) (i : Fin n),
        Tendsto (fun H : ℕ => (∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 i) / (M : ℝ))
          atTop (𝓝 ((∑ m : Fin M, xOpt m i) / (M : ℝ)))) := by
  intro Hsum rhsSum
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hunroll : ∀ (m : Fin M) (H : ℕ) (x0 : Fin n → ℝ),
      (localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m =
        Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m) := by
    intro m H x0
    induction H with
    | zero => simp
    | succ H ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      ext i
      have h1 : localStep η (Hmat m) (xOpt m) ((localStep η (Hmat m) (xOpt m))^[H] x0) i - xOpt m i =
          Matrix.mulVec (1 - η • Hmat m) ((localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m) i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        show (localStep η (Hmat m) (xOpt m))^[H] x0 i -
            η * (Hmat m *ᵥ ((localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m)) i - xOpt m i =
          (localStep η (Hmat m) (xOpt m))^[H] x0 i - xOpt m i -
            η * (Hmat m *ᵥ ((localStep η (Hmat m) (xOpt m))^[H] x0 - xOpt m)) i
        ring
      change localStep η (Hmat m) (xOpt m) ((localStep η (Hmat m) (xOpt m))^[H] x0) i - xOpt m i = _
      rw [h1, ih, Matrix.mulVec_mulVec]
  have hsum_step : ∀ (H : ℕ) (x0 : Fin n → ℝ),
      ∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 - (M : ℝ) • x0 =
        (∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m)) -
          Matrix.mulVec (effOp η Hmat H) x0 := by
    intro H x0
    ext i
    have hpt : ∀ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0 i - x0 i =
        Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m) i -
          Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) x0 i := by
      intro m
      have hm : (localStep η (Hmat m) (xOpt m))^[H] x0 i - xOpt m i =
          Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m) i :=
        congrFun (hunroll m H x0) i
      have hrhs : Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m) i -
            Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) x0 i =
          Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m - x0) i := by
        rw [Matrix.mulVec_sub]; rfl
      have hsub : Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m - x0) i =
          (xOpt m i - x0 i) - Matrix.mulVec ((1 - η • Hmat m) ^ H) (xOpt m - x0) i := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
      have hneg : Matrix.mulVec ((1 - η • Hmat m) ^ H) (xOpt m - x0) i =
          -Matrix.mulVec ((1 - η • Hmat m) ^ H) (x0 - xOpt m) i := by
        rw [show xOpt m - x0 = -(x0 - xOpt m) by abel, Matrix.mulVec_neg]; rfl
      linarith [hm, hrhs, hsub, hneg]
    calc (∑ m : Fin M, (localStep η (Hmat m) (xOpt m))^[H] x0) i - ((M : ℝ) • x0) i
        = ∑ m : Fin M, ((localStep η (Hmat m) (xOpt m))^[H] x0 i - x0 i) := by
            simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ m : Fin M, (Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m) i -
            Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) x0 i) :=
            Finset.sum_congr rfl fun m _ => hpt m
      _ = (∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ H) (xOpt m)) i -
            Matrix.mulVec (effOp η Hmat H) x0 i := by
            unfold effOp
            rw [Matrix.sum_mulVec]
            simp only [Finset.sum_sub_distrib, Finset.sum_apply]
  have havg_iff : ∀ (v : Fin n → ℝ) (x0 : Fin n → ℝ),
      (M : ℝ)⁻¹ • v = x0 ↔ v - (M : ℝ) • x0 = 0 := fun v x0 => by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      have hmul := congrArg (fun t => (M : ℝ) * t) hi
      dsimp only at hmul
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at hmul
      linarith
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi ⊢
      have hmul : v i = (M : ℝ) * x0 i := by linarith
      rw [hmul, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
  refine ⟨hunroll, ?_, ?_, ?_, ?_, ?_⟩
  · intro H x0
    rw [havg_iff, hsum_step H x0, sub_eq_zero, eq_comm]
  · intro hη x0
    have heff1 : effOp η Hmat 1 = η • Hsum := by
      unfold effOp Hsum
      simp [Finset.smul_sum]
    have hrhs1 : ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ 1) (xOpt m) = η • rhsSum := by
      unfold rhsSum
      simp [Finset.smul_sum, Matrix.smul_mulVec]
    rw [havg_iff, hsum_step 1 x0, heff1, hrhs1, Matrix.smul_mulVec, sub_eq_zero]
    constructor
    · intro heq
      ext i; have hi := congrFun heq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hη hi.symm
    · intro heq; rw [heq]
  · intro hη x0 xStar hxStar hfp
    have h0 := (havg_iff _ x0).mp hfp
    rw [hsum_step 2 x0] at h0
    have heq := (sub_eq_zero.mp h0).symm
    have hsq_id : ∀ m : Fin M, 1 - (1 - η • Hmat m) ^ 2 =
        (2 * η) • Hmat m - (η ^ 2) • (Hmat m * Hmat m) := by
      intro m
      rw [sq]
      ext i j
      simp [sub_mul, mul_sub]
      ring
    have hdiff_eq : ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ 2) (x0 - xOpt m) = 0 := by
      have hsplit : ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ 2) (x0 - xOpt m) =
          Matrix.mulVec (effOp η Hmat 2) x0 -
            ∑ m : Fin M, Matrix.mulVec (1 - (1 - η • Hmat m) ^ 2) (xOpt m) := by
        simp only [Matrix.mulVec_sub, Finset.sum_sub_distrib]
        unfold effOp
        rw [Matrix.sum_mulVec]
      rw [hsplit, heq, sub_self]
    have hexpand : (2 * η) • (∑ m : Fin M, Matrix.mulVec (Hmat m) (x0 - xOpt m)) -
        (η ^ 2) • (∑ m : Fin M, Matrix.mulVec (Hmat m * Hmat m) (x0 - xOpt m)) = 0 := by
      rw [← hdiff_eq]
      simp only [hsq_id, Matrix.sub_mulVec, Matrix.smul_mulVec, Finset.sum_sub_distrib, Finset.smul_sum]
    have hlhs_eq : ∑ m : Fin M, Matrix.mulVec (Hmat m) (x0 - xOpt m) =
        Matrix.mulVec Hsum (x0 - xStar) := by
      simp only [Matrix.mulVec_sub, Finset.sum_sub_distrib]
      rw [← Matrix.sum_mulVec]
      change Hsum *ᵥ x0 - rhsSum = Hsum *ᵥ x0 - Hsum *ᵥ xStar
      rw [hxStar]
    rw [hlhs_eq] at hexpand
    ext i
    have hi := congrFun hexpand i
    simp at hi ⊢
    have hmul : η * (2 * Matrix.mulVec Hsum (x0 - xStar) i -
        η * ∑ m : Fin M, Matrix.mulVec (Hmat m * Hmat m) (x0 - xOpt m) i) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hη
    linarith
  · intro m i j hlim
    simpa using tendsto_const_nhds.sub hlim
  · intro hlim x0 i
    have hclient : ∀ m : Fin M,
        Tendsto (fun H : ℕ => (localStep η (Hmat m) (xOpt m))^[H] x0 i) atTop (𝓝 (xOpt m i)) := by
      intro m
      have heq : (fun H : ℕ => (localStep η (Hmat m) (xOpt m))^[H] x0 i) =
          fun H => xOpt m i + ∑ j : Fin n, ((1 - η • Hmat m) ^ H) i j * (x0 j - xOpt m j) := by
        ext H
        have hm := congrFun (hunroll m H x0) i
        simp [Matrix.mulVec, dotProduct] at hm
        linarith
      rw [heq]
      have hsum0 : Tendsto (fun H : ℕ => ∑ j : Fin n, ((1 - η • Hmat m) ^ H) i j * (x0 j - xOpt m j))
          atTop (𝓝 0) := by
        simpa using tendsto_finset_sum Finset.univ fun j _ =>
          (hlim m i j).mul_const (x0 j - xOpt m j)
      simpa using tendsto_const_nhds.add hsum0
    exact (tendsto_finset_sum Finset.univ fun m _ => hclient m).div_const (M : ℝ)

/-! ### Part 3: Random-Delay Async-SGD Moment Stability & Mean-vs-MS Separation -/

def asyncMeanMat (a q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 - a * (1 - q), -(a * q)], ![1, 0]]

def asyncVarStep (a q noiseVar S Sp C : ℝ) : ℝ :=
  ((1 - q) * (1 - a) ^ 2 + q) * S + q * a ^ 2 * Sp - 2 * q * a * C + noiseVar

def asyncCovStep (a q S C : ℝ) : ℝ :=
  (1 - a * (1 - q)) * S - q * a * C

def asyncDiffStep (a q noiseVar S Sp : ℝ) : ℝ :=
  (1 - q) * a ^ 2 * S + q * a ^ 2 * Sp + noiseVar

def asyncSteadyVar (a q noiseVar : ℝ) : ℝ :=
  noiseVar * (1 + q * a) / (a * (2 - a - q * a ^ 2))

def asyncMSThresh (q : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 8 * q)) / (2 * q)

/-- **Theorem 3 (`O-9`)**: Random-delay binary Async-SGD (`D_t ∈ {0, 1}`, `P(D_t = 1) = q ∈ [0, 1]`,
`a = η λ > 0`): exact closed-form steady-state variance `η² σ² (1 + q a) / (a (2 - a - q a²))`,
exact necessity `q a² + a < 2` & sharp threshold `a_MS(q)` decreasing from `2 → 1`, strict variance
inflation in `q`, exact Lyapunov contraction `V_t = S_t + ((1 - a)/a) d_t` for `q a² + a < 1`,
and sharp **mean vs. mean-square stability separation** at `q = 1/2, a = 8/5`! -/
theorem random_delay_async_sgd_moment_stability :
    -- (1) Exact steady-state variance & strict necessity of q a² + a < 2
    (∀ (a q noiseVar S C : ℝ), 0 < a → 0 ≤ q → q ≤ 1 → 0 < noiseVar →
      S = asyncVarStep a q noiseVar S S C →
      C = asyncCovStep a q S C →
      (S * (a * (2 - a - q * a ^ 2) / (1 + q * a)) = noiseVar) ∧
      (0 ≤ S → q * a ^ 2 + a < 2 ∧ S = asyncSteadyVar a q noiseVar)) ∧
    -- (2) Exact sharp threshold a_MS(q) satisfies q a² + a = 2, lies in [1, 2), strictly decreases
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      let aStar := asyncMSThresh q
      q * aStar ^ 2 + aStar = 2 ∧ 1 ≤ aStar ∧ aStar < 2 ∧
      (∀ a : ℝ, 0 < a → (q * a ^ 2 + a < 2 ↔ a < aStar))) ∧
    (asyncMSThresh 1 = 1 ∧
      ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < q₂ → q₂ ≤ 1 → asyncMSThresh q₂ < asyncMSThresh q₁) ∧
    -- (3) Strict steady-state variance inflation with delay probability q
    (∀ (a q₁ q₂ noiseVar : ℝ), 0 < a → 0 < noiseVar →
      0 ≤ q₁ → q₁ < q₂ → q₂ ≤ 1 → q₂ * a ^ 2 + a < 2 →
      asyncSteadyVar a q₁ noiseVar < asyncSteadyVar a q₂ noiseVar) ∧
    -- (4) Exact finite-time Lyapunov contraction V_t = S_t + ((1 - a)/a) d_t for q a² + a < 1
    (∀ (a q noiseVar : ℝ) (S d : ℕ → ℝ),
      0 < a → a < 1 → 0 ≤ q → q ≤ 1 → q * a ^ 2 + a < 1 → 0 ≤ noiseVar →
      (∀ t : ℕ, 0 ≤ S t) → (∀ t : ℕ, 0 ≤ d t) →
      (∀ t : ℕ, S (t + 2) = (1 - a * (2 - a - q + q * a)) * S (t + 1) -
        q * a * (1 - a) * S t + q * a * d (t + 1) + noiseVar) →
      (∀ t : ℕ, d (t + 2) = (1 - q) * a ^ 2 * S (t + 1) + q * a ^ 2 * S t + noiseVar) →
      let c := (1 - a) / a
      let ρ := max (1 - a) (q * a ^ 2 / (1 - a))
      let V := fun t => S t + c * d t
      0 < ρ ∧ ρ < 1 ∧
      (∀ t : ℕ, V (t + 2) ≤ ρ * V (t + 1) + noiseVar / a) ∧
      (∀ t : ℕ, V (t + 1) ≤ ρ ^ t * V 1 + noiseVar / (a * (1 - ρ)))) ∧
    -- (5) Mean-vs-Mean-Square Separation at q = 1/2, a = 8/5: mean contracts (9/10), MS diverges!
    (let M := asyncMeanMat (8 / 5) (1 / 2)
     let Vm := fun v : Fin 2 → ℝ => 25 * v 0 ^ 2 - 4 * v 0 * v 1 + 20 * v 1 ^ 2
     (∀ v : Fin 2 → ℝ, 0 ≤ Vm v ∧ (Vm v = 0 ↔ v = 0)) ∧
     (∀ v : Fin 2 → ℝ, Vm (Matrix.mulVec M v) ≤ (9 / 10) * Vm v) ∧
     (2 - (8 / 5 : ℝ) - (1 / 2) * (8 / 5) ^ 2 < 0) ∧
     (∀ (noiseVar S C : ℝ), 0 < noiseVar → 0 ≤ S →
       ¬(S = asyncVarStep (8 / 5) (1 / 2) noiseVar S S C ∧
         C = asyncCovStep (8 / 5) (1 / 2) S C))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a q nv S C ha hq0 _ hnv hS hC
    have hden_pos : 0 < 1 + q * a := by positivity
    have hC_eq : C = (1 - a * (1 - q)) / (1 + q * a) * S := by
      unfold asyncCovStep at hC
      rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
      linarith
    have hmaster : S * (a * (2 - a - q * a ^ 2) / (1 + q * a)) = nv := by
      unfold asyncVarStep at hS
      rw [hC_eq] at hS
      field_simp [hden_pos.ne'] at hS ⊢
      linarith
    refine ⟨hmaster, fun hS_nn => ?_⟩
    have hpos : 0 < a * (2 - a - q * a ^ 2) / (1 + q * a) := by
      by_contra hle; push_neg at hle
      have := mul_nonpos_of_nonneg_of_nonpos hS_nn hle
      linarith
    have h2 : 0 < 2 - a - q * a ^ 2 := by
      have := (div_pos_iff_of_pos_right hden_pos).mp hpos
      nlinarith
    refine ⟨by linarith, ?_⟩
    unfold asyncSteadyVar
    have hne : a * (2 - a - q * a ^ 2) ≠ 0 := (mul_pos ha h2).ne'
    rw [eq_div_iff hne]
    field_simp [hden_pos.ne'] at hmaster
    linear_combination hmaster
  · intro q hq0 hq1
    intro aStar
    have hdisc : 0 < 1 + 8 * q := by linarith
    have hsq : (Real.sqrt (1 + 8 * q)) ^ 2 = 1 + 8 * q := Real.sq_sqrt hdisc.le
    have hquad : q * aStar ^ 2 + aStar = 2 := by
      dsimp only [aStar, asyncMSThresh]
      field_simp [hq0.ne']
      rw [show 1 + q * 8 = 1 + 8 * q by ring]
      linear_combination hsq
    have ha_pos : 0 < aStar := by
      dsimp only [aStar, asyncMSThresh]
      have : 1 < Real.sqrt (1 + 8 * q) := (Real.lt_sqrt zero_le_one).mpr (by norm_num; linarith [hq0])
      exact div_pos (by linarith) (by linarith)
    have ha_ge1 : 1 ≤ aStar := by
      by_contra hlt; push_neg at hlt
      nlinarith [mul_le_mul_of_nonneg_right hq1 (sq_nonneg aStar)]
    have ha_lt2 : aStar < 2 := by
      by_contra hge; push_neg at hge
      have : 0 < q * aStar ^ 2 := mul_pos hq0 (sq_pos_of_pos ha_pos)
      linarith
    refine ⟨hquad, ha_ge1, ha_lt2, fun a ha => ?_⟩
    have hfac : q * a ^ 2 + a - 2 = (a - aStar) * (q * (a + aStar) + 1) := by linarith [hquad]
    have hpos_f : 0 < q * (a + aStar) + 1 := by positivity
    constructor
    · intro hlt; nlinarith
    · intro hlt; nlinarith
  · constructor
    · unfold asyncMSThresh; norm_num
    · intro q₁ q₂ hq1 hq12 hq2
      have hquad1 : q₁ * (asyncMSThresh q₁) ^ 2 + asyncMSThresh q₁ = 2 := by
        unfold asyncMSThresh
        have hsq : (Real.sqrt (1 + 8 * q₁)) ^ 2 = 1 + 8 * q₁ := Real.sq_sqrt (by linarith)
        field_simp [hq1.ne']; rw [show 1 + q₁ * 8 = 1 + 8 * q₁ by ring]; linear_combination hsq
      have hquad2 : q₂ * (asyncMSThresh q₂) ^ 2 + asyncMSThresh q₂ = 2 := by
        unfold asyncMSThresh
        have hsq : (Real.sqrt (1 + 8 * q₂)) ^ 2 = 1 + 8 * q₂ := Real.sq_sqrt (by linarith)
        field_simp [(lt_trans hq1 hq12).ne']; rw [show 1 + q₂ * 8 = 1 + 8 * q₂ by ring]; linear_combination hsq
      have hpos1 : 0 < asyncMSThresh q₁ := by
        unfold asyncMSThresh
        have : 1 < Real.sqrt (1 + 8 * q₁) := (Real.lt_sqrt zero_le_one).mpr (by norm_num; linarith [hq1])
        exact div_pos (by linarith) (by linarith)
      have hpos2 : 0 < asyncMSThresh q₂ := by
        unfold asyncMSThresh
        have : 1 < Real.sqrt (1 + 8 * q₂) := (Real.lt_sqrt zero_le_one).mpr (by norm_num; linarith [hq1, hq12])
        exact div_pos (by linarith) (by linarith [hq1, hq12])
      by_contra hle; push_neg at hle
      have hdiff : (asyncMSThresh q₁ - asyncMSThresh q₂) *
          (q₁ * (asyncMSThresh q₁ + asyncMSThresh q₂) + 1) =
          (q₂ - q₁) * (asyncMSThresh q₂) ^ 2 := by linarith
      have hl : (asyncMSThresh q₁ - asyncMSThresh q₂) *
          (q₁ * (asyncMSThresh q₁ + asyncMSThresh q₂) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hr : 0 < (q₂ - q₁) * (asyncMSThresh q₂) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos hpos2)
      linarith
  · intro a q₁ q₂ nv ha hnv hq1 hq12 _ hstab2
    unfold asyncSteadyVar
    have hnum_lt : nv * (1 + q₁ * a) < nv * (1 + q₂ * a) :=
      mul_lt_mul_of_pos_left (by linarith [mul_lt_mul_of_pos_right hq12 ha]) hnv
    have hden2_pos : 0 < a * (2 - a - q₂ * a ^ 2) := mul_pos ha (by linarith)
    have hden_lt : a * (2 - a - q₂ * a ^ 2) < a * (2 - a - q₁ * a ^ 2) := by
      have : q₁ * a ^ 2 < q₂ * a ^ 2 := mul_lt_mul_of_pos_right hq12 (sq_pos_of_pos ha)
      nlinarith
    have hden1_pos : 0 < a * (2 - a - q₁ * a ^ 2) := lt_trans hden2_pos hden_lt
    rw [div_lt_div_iff₀ hden1_pos hden2_pos]
    nlinarith [hnum_lt, hden_lt, hden2_pos, hnv]
  · intro a q nv S d ha0 ha1 hq0 hq1 hstab hnv hSnn hdnn hSrec hdrec
    intro c ρ V
    have hc_pos : 0 < c := div_pos (by linarith) ha0
    have hρ1_pos : 0 < 1 - a := by linarith
    have hρ1_lt1 : 1 - a < 1 := by linarith
    have hρ2_lt1 : q * a ^ 2 / (1 - a) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hρ1_pos (le_max_left _ _)
    have hρ_lt1 : ρ < 1 := max_lt hρ1_lt1 hρ2_lt1
    have hstep : ∀ t : ℕ, V (t + 2) ≤ ρ * V (t + 1) + nv / a := by
      intro t
      dsimp only [V]
      rw [hSrec t, hdrec t]
      have hcancel : -q * a * (1 - a) + c * (q * a ^ 2) = 0 := by
        dsimp only [c]; field_simp [ha0.ne']; ring
      have hcoeffS : 1 - a * (2 - a - q + q * a) + c * ((1 - q) * a ^ 2) = 1 - a := by
        dsimp only [c]; field_simp [ha0.ne']; ring
      have hcoeffd : q * a = (q * a ^ 2 / (1 - a)) * c := by
        dsimp only [c]; field_simp [ha0.ne', (show 1 - a ≠ 0 by linarith)]
      have hnv_eq : nv + c * nv = nv / a := by
        dsimp only [c]; field_simp [ha0.ne']; ring
      have heq : (1 - a * (2 - a - q + q * a)) * S (t + 1) - q * a * (1 - a) * S t +
          q * a * d (t + 1) + nv + c * ((1 - q) * a ^ 2 * S (t + 1) + q * a ^ 2 * S t + nv) =
          (1 - a) * S (t + 1) + (q * a ^ 2 / (1 - a)) * (c * d (t + 1)) + nv / a := by
        have h1 : (-q * a * (1 - a) + c * (q * a ^ 2)) * S t = 0 := by rw [hcancel, zero_mul]
        have h2 : (1 - a * (2 - a - q + q * a) + c * ((1 - q) * a ^ 2)) * S (t + 1) =
            (1 - a) * S (t + 1) := by rw [hcoeffS]
        have h3 : q * a * d (t + 1) = (q * a ^ 2 / (1 - a)) * (c * d (t + 1)) := by
          rw [hcoeffd]; ring
        linarith
      rw [heq]
      have hleS : (1 - a) * S (t + 1) ≤ ρ * S (t + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hSnn (t + 1))
      have hled : (q * a ^ 2 / (1 - a)) * (c * d (t + 1)) ≤ ρ * (c * d (t + 1)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hc_pos.le (hdnn (t + 1)))
      linarith
    refine ⟨hρ_pos, hρ_lt1, hstep, fun t => ?_⟩
    have hunroll : ∀ k : ℕ, V (k + 1) ≤ ρ ^ k * V 1 + (∑ j ∈ Finset.range k, ρ ^ j) * (nv / a) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsum_eq : ρ * ∑ j ∈ Finset.range k, ρ ^ j = ∑ j ∈ Finset.range k, ρ ^ (j + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (pow_succ' ρ j).symm
        calc V (k + 2) ≤ ρ * V (k + 1) + nv / a := hstep k
          _ ≤ ρ * (ρ ^ k * V 1 + (∑ j ∈ Finset.range k, ρ ^ j) * (nv / a)) + nv / a :=
              add_le_add (mul_le_mul_of_nonneg_left ih hρ_pos.le) le_rfl
          _ = (ρ * ρ ^ k) * V 1 + (1 + ρ * ∑ j ∈ Finset.range k, ρ ^ j) * (nv / a) := by ring
          _ = ρ ^ (k + 1) * V 1 + (∑ j ∈ Finset.range (k + 1), ρ ^ j) * (nv / a) := by
              rw [← pow_succ', hsum_eq, Finset.sum_range_succ']; simp [add_comm]
    have hgeom : ∑ j ∈ Finset.range t, ρ ^ j ≤ 1 / (1 - ρ) := by
      have hg := geom_sum_mul ρ t
      have h1ρ : 0 < 1 - ρ := by linarith
      have heq : ∑ j ∈ Finset.range t, ρ ^ j = (1 - ρ ^ t) / (1 - ρ) := by
        field_simp [h1ρ.ne']; linarith
      rw [heq]; exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ_pos.le t]) h1ρ.le
    calc V (t + 1) ≤ ρ ^ t * V 1 + (∑ j ∈ Finset.range t, ρ ^ j) * (nv / a) := hunroll t
      _ ≤ ρ ^ t * V 1 + (1 / (1 - ρ)) * (nv / a) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hgeom (div_nonneg hnv ha0.le))
      _ = ρ ^ t * V 1 + nv / (a * (1 - ρ)) := by
          field_simp [ha0.ne', (show 1 - ρ ≠ 0 by linarith)]
  · intro M Vm
    refine ⟨fun v => ?_, fun v => ?_, by norm_num, ?_⟩
    · dsimp only [Vm]
      refine ⟨by nlinarith [sq_nonneg (5 * v 0 - (2 / 5) * v 1), sq_nonneg (v 1)], ?_⟩
      constructor
      · intro h0
        have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (5 * v 0 - (2 / 5) * v 1)]
        have hv0 : v 0 = 0 := by nlinarith
        ext i; fin_cases i <;> assumption
      · intro hv; subst hv; norm_num
    · dsimp only [Vm, M, asyncMeanMat]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 0 + (3 / 10) * v 1)]
    · intro nv S C hnv hSnn ⟨hS, hC⟩
      have hden_pos : 0 < 1 + (1 / 2 : ℝ) * (8 / 5) := by norm_num
      have hC_eq : C = (1 - (8 / 5) * (1 - 1 / 2)) / (1 + (1 / 2) * (8 / 5)) * S := by
        unfold asyncCovStep at hC
        rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
        linarith
      unfold asyncVarStep at hS
      rw [hC_eq] at hS
      norm_num at hS
      linarith

/-! ### Part 4: Concrete Witnesses (`O44`) -/

/-- **Theorem 4 (`O-9` Witnesses)**:
- 2D coupled saddle escape (`γ = 1, ρ = 1, η = 1/4, S = 1/4, r_0 = 1/16`): exact `ρ S = γ/4`,
  growth rate `9/8`, escape within `T = 18` steps (`(9/8)^18 · (1/16) > 1/2`), and exact 2D cubic
  saddle residual bound.
- Heterogeneous `2×2` Local-SGD (`H_0 = diag(2, 1), H_1 = diag(1, 2), x_0^* = (1, 0), x_1^* = (0, 0)`):
  global optimum `x* = (2/3, 0)`, `H = 1` recovers `(2/3, 0)` exactly, `H = 2` (`η = 1/2`) shifts to
  `(4/7, 0) ≠ (2/3, 0)` (exact bias `-2/21`!), while `H → ∞` FedAvg collapses to `(1/2, 0) ≠ (2/3, 0)`!
- Random-delay Async-SGD (`q = 1/2`): sharp threshold `a_MS(1/2) = √5 - 1 ≈ 1.236`, at `a = 1/2`
  exact steady variance `S* = (20/11) nv > (4/3) nv` (zero-delay baseline), and at `a = 8/5` mean
  contracts (`9/10`) while MS diverges! -/
theorem saddle_localsgd_async_o44_witness :
    -- Saddle escape growth witness
    ((1 : ℝ) * (1 / 4) ≤ 1 / 4 ∧ 2 * (1 / 4 : ℝ) < (1 + (1 / 4) * 1 / 2) ^ 18 * (1 / 16)) ∧
    -- Heterogeneous 2×2 Local-SGD witness: H=1 exact (2/3,0), H=2 biased (4/7,0), H→∞ (1/2,0)
    (let Hmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
       ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2]]
     let xOpt : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
     Matrix.mulVec (∑ m : Fin 2, Hmat m) ![2 / 3, 0] =
       ∑ m : Fin 2, Matrix.mulVec (Hmat m) (xOpt m) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[1] ![2 / 3, 0] = ![2 / 3, 0]) ∧
     ((2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[2] ![4 / 7, 0] = ![4 / 7, 0]) ∧
     (4 / 7 : ℝ) ≠ 2 / 3 ∧
     (1 / 2 : ℝ) ≠ 2 / 3) ∧
    -- Random-delay Async-SGD witness
    (asyncMSThresh (1 / 2) = Real.sqrt 5 - 1 ∧
     asyncSteadyVar (1 / 2) (1 / 2) 1 = 20 / 11 ∧
     asyncSteadyVar (1 / 2) 0 1 = 4 / 3 ∧
     (4 / 3 : ℝ) < 20 / 11) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · dsimp only
    let Hmat : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![2, 1], Matrix.diagonal ![1, 2]]
    let xOpt : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    have hglob : Matrix.mulVec (∑ m : Fin 2, Hmat m) ![2 / 3, 0] =
        ∑ m : Fin 2, Matrix.mulVec (Hmat m) (xOpt m) := by
      ext i; fin_cases i <;>
        (simp [Hmat, xOpt, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.diagonal]; try norm_num)
    have hloc := heterogeneous_matrix_local_sgd_exact_bias (by norm_num) (1 / 2) Hmat xOpt
    have hH1 : (2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[1] ![2 / 3, 0] =
        ![2 / 3, 0] :=
      (hloc.2.2.1 (by norm_num) ![2 / 3, 0]).mpr hglob
    have hH2 : (2 : ℝ)⁻¹ • ∑ m : Fin 2, (localStep (1 / 2) (Hmat m) (xOpt m))^[2] ![4 / 7, 0] =
        ![4 / 7, 0] := by
      ext i; fin_cases i <;>
        simp [localStep, Hmat, xOpt, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.diagonal,
          Function.iterate_succ_apply'] <;> norm_num
    exact ⟨hglob, hH1, hH2, by norm_num, by norm_num⟩
  · refine ⟨?_, ?_, ?_, by norm_num⟩
    · unfold asyncMSThresh; norm_num; ring
    · unfold asyncSteadyVar; norm_num
    · unfold asyncSteadyVar; norm_num

end

end TheoryLab.NNSubRiemannian.O44
