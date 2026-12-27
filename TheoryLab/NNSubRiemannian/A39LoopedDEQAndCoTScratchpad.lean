import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# A39 (`A-9` | Level-2 Frontier: Test-Time Compute, Looped / Universal Transformers & Adaptive Depth):
# DEQ Fixed-Point Implicit Differentiation & `O(1)`-Memory Neumann Backward,
# Looped Linear Solver & Exponential-Degree Growth, CoT Scratchpad Parity & Bellman-Ford Amplification,
# and ACT Adaptive Early-Exit Compute Tradeoffs

First module in the Level-2 Test-Time Compute, Looped / Universal Transformers & Adaptive Depth frontier (`A-9`).
We prove five core theorems with zero `sorry` and zero custom axioms:

1. **`deq_banach_fixed_point_and_implicit_grad`**:
   - In ANY complete real normed space `E`, for any `L`-contractive weight-tied DEQ layer
     `f : E → E` (`0 ≤ L < 1`, `‖f x - f y‖ ≤ L * ‖x - y‖`):
     - Unique fixed point `z*` (`∃! z*, f z* = z*`).
     - Geometric forward convergence `‖f^[t] z₀ - z*‖ ≤ L^t * ‖z₀ - z*‖` and `f^[t] z₀ → z*`.
     - Observable residual certificate `‖z - z*‖ ≤ ‖f z - z‖ / (1 - L)` for all `z : E`
       (sharp on `f(z) = L z`).
   - For any bounded linear Jacobian `J : E →L[ℝ] E` with `‖J‖ ≤ L < 1`, defining the `K`-step
     Neumann partial sum `neumannSum J K v = ∑_{k < K} (J^k) v`:
     - Exact telescoping identities `(id - J) (neumannSum J K v) = v - (J^K) v`.
     - Exact truncation error `‖neumannSum J K v - w‖ ≤ L^K / (1 - L) * ‖v‖` for `(id - J) w = v`,
       operator-norm bound `‖w‖ ≤ ‖v‖ / (1 - L)`, and convergence `neumannSum J K v → w`.
   - Exact DEQ implicit differentiation via `HasFDerivAt.comp_hasDerivAt`: for any differentiable
     equilibrium curve `z* θ = F (z* θ, θ)`, `(id - J) (deriv z* θ₀) = b` where `J = D_z F`, `b = D_θ F`.
   - Exact reverse-mode adjoint fixed-point identity (constant `O(1)` activation memory!):
     if `J_adj` is the adjoint of `J` wrt a real bilinear pairing `pair` and `λ* = J_adj λ* + g`,
     then `pair g dz = pair λ* b`!

2. **`looped_transformer_linear_solver_and_chebyshev_depth`**:
   - Weight-tied looped residual solver `h_{t+1} = h_t - η (A h_t - b)` for any orthogonal-eigenbasis
     symmetric positive-definite `A = U diag(lam) Uᵀ` (`0 < lamMin ≤ lam i ≤ lamMax`,
     `0 < η < 2 / lamMax`): exact fixed point `A h* = b`, multi-step geometric contraction
     `‖h_t - h*‖₂² ≤ ρ^{2t} ‖h₀ - h*‖₂²` (`ρ = max |1 - η lamMin| |1 - η lamMax| < 1`), convergence
     `h_t → h*` using 1 shared layer independent of `t`, and optimal step size
     `η* = 2 / (lamMin + lamMax)` attaining `ρ* = (κ - 1) / (κ + 1)`.
   - Weight-tied 1-layer quadratic Chebyshev loop `chebLoop (t + 1) x = 2 (chebLoop t x)² - 1`:
     exact identity `chebLoop t (cos θ) = cos (2^t θ)` and exact polynomial degree `natDegree = 2^t`
     from 1 shared block!

3. **`cot_scratchpad_parity_and_bellman_ford`**:
   - Constant-width-4 ReLU CoT scratchpad (`reluXor`) computes exact `d`-bit parity `paritySign x`
     on ALL `2^d` inputs `x : Fin d → Bool` for every `d ≥ 1` (population `L²` loss `0`, parameter
     count independent of `d`), whereas EVERY direct affine predictor `w₀ + ∑ w_i sign(x i)` incurs
     exact population `L²` loss `w₀² + ∑ w_i² + 1 ≥ 1` for every `d ≥ 2`!
   - Exact `t`-round min-plus Bellman-Ford relaxation over `WithTop ℝ` for any finite graph `Fin n`
     with nonnegative weights `0 ≤ w u v`, `w u u = 0`: monotonicity, exact `t`-hop walk optimality
     & attainability, exact stabilization by `n - 1` loops, and strict failure witness on the
     directed `n`-node unit chain for all `t < n - 1` (`bfDist = ⊤` vs `n - 1` at `t = n - 1`)!

4. **`adaptive_depth_halting_compute_tradeoff`**:
   - Exact average-compute savings `(t_H - t_E) * (1 - q) > 0` and savings ratio
     `(1 - q) * (1 - t_E / t_H) ∈ (0, 1)` on easy/hard query mix (`0 < q < 1`, `0 < t_E < t_H`),
     plus residual early-exit stopping certificate: `‖f^[t+1] z₀ - f^[t] z₀‖ ≤ (1 - L) ε → ‖f^[t] z₀ - z*‖ ≤ ε`.

5. **`looped_deq_cot_a39_witness`**:
   - Concrete witnesses: `2×2` DEQ (`J = diag(1/2, -1/3)`, `L = 1/2`, `K = 4` error `≤ 1/8`, exact
     adjoint pairing `7/2 = 7/2`), sharp residual certificate on `f(z) = z/2`, looped linear solver
     `A = diag(1, 3)` (`η* = 1/2, ρ* = 1/2`), Chebyshev `t = 3` (`cos 8θ`, degree `8`), `d = 8`
     parity CoT scratchpad (width `4`, loss `0` vs affine `≥ 1`), 4-node directed chain (`t = 2`
     gives `⊤`, `t = 3` gives `3`), and ACT (`q = 1/5, t_E = 2, t_H = 10` → avg `18/5`, `64%` savings).
-/

namespace TheoryLab.NNSubRiemannian.A39

open Filter Topology

/-! ### Part 1: DEQ Banach Fixed Point, Implicit Differentiation & Neumann Adjoint -/

noncomputable def neumannSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (K : ℕ) (v : E) : E :=
  ∑ k ∈ Finset.range K, (J ^ k) v

theorem deq_banach_fixed_point_and_implicit_grad
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : ℝ) (hL0 : 0 ≤ L) (hL1 : L < 1) :
    -- (a) Nonlinear Banach fixed point, geometric convergence, residual certificate & sharpness
    (∀ f : E → E, (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      ∃ zStar : E,
        f zStar = zStar ∧
        (∀ z : E, f z = z → z = zStar) ∧
        (∀ z₀ : E, ∀ t : ℕ, ‖f^[t] z₀ - zStar‖ ≤ L ^ t * ‖z₀ - zStar‖) ∧
        (∀ z₀ : E, Tendsto (fun t : ℕ => f^[t] z₀) atTop (nhds zStar)) ∧
        (∀ z : E, ‖z - zStar‖ ≤ ‖f z - z‖ / (1 - L))) ∧
    (∀ z₀ : ℝ, |(L * z₀ - z₀)| / (1 - L) = |z₀ - 0|) ∧
    -- (b) Bounded linear Jacobian Neumann series, exact telescoping, error bound & convergence
    (∀ J : E →L[ℝ] E, ‖J‖ ≤ L →
      (∀ K : ℕ, ∀ v : E, (1 - J) (neumannSum J K v) = v - (J ^ K) v) ∧
      (∀ K : ℕ, ∀ v : E, neumannSum J K ((1 - J) v) = v - (J ^ K) v) ∧
      (∀ v w : E, (1 - J) w = v →
        ‖w‖ ≤ ‖v‖ / (1 - L) ∧
        (∀ K : ℕ, ‖neumannSum J K v - w‖ ≤ L ^ K / (1 - L) * ‖v‖) ∧
        Tendsto (fun K : ℕ => neumannSum J K v) atTop (nhds w))) ∧
    -- (c) Exact DEQ implicit differentiation via HasFDerivAt
    (∀ (F : E × ℝ → E) (zStar : ℝ → E) (θ₀ : ℝ) (F' : E × ℝ →L[ℝ] E) (dz : E),
      HasFDerivAt F F' (zStar θ₀, θ₀) →
      HasDerivAt zStar dz θ₀ →
      (∀ θ : ℝ, zStar θ = F (zStar θ, θ)) →
      let J := F'.comp (ContinuousLinearMap.inl ℝ E ℝ)
      let b := F' (0, 1)
      (1 - J) dz = b) ∧
    -- (d) Exact O(1)-memory reverse-mode adjoint fixed-point identity
    (∀ (pair : E → E → ℝ) (J Jadj : E →L[ℝ] E) (g dz b lamStar : E),
      (∀ x y, pair (Jadj x) y = pair x (J y)) →
      (∀ x y z, pair (x - y) z = pair x z - pair y z) →
      (∀ x y z, pair x (y - z) = pair x y - pair x z) →
      (1 - J) dz = b →
      lamStar = Jadj lamStar + g →
      pair g dz = pair lamStar b) := by
  have h1mL : 0 < 1 - L := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Banach fixed point via cauchySeq_of_le_geometric
    intro f hLip
    have hiter_step : ∀ (z₀ : E) (t : ℕ), ‖f^[t] z₀ - f^[t + 1] z₀‖ ≤ ‖z₀ - f z₀‖ * L ^ t := by
      intro z₀ t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]
        calc ‖f (f^[t] z₀) - f (f^[t + 1] z₀)‖
            ≤ L * ‖f^[t] z₀ - f^[t + 1] z₀‖ := hLip _ _
          _ ≤ L * (‖z₀ - f z₀‖ * L ^ t) := mul_le_mul_of_nonneg_left ih hL0
          _ = ‖z₀ - f z₀‖ * (L ^ t * L) := by ring
    have hcauchy : ∀ z₀ : E, CauchySeq (fun t : ℕ => f^[t] z₀) := fun z₀ =>
      cauchySeq_of_le_geometric L ‖z₀ - f z₀‖ hL1 fun t => by
        rw [dist_eq_norm]
        exact hiter_step z₀ t
    obtain ⟨zStar, hzTend⟩ := cauchySeq_tendsto_of_complete (hcauchy 0)
    have hf_cont : Continuous f :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL0⟩) fun x y => by
        simpa [dist_eq_norm] using hLip x y).continuous
    have hfix : f zStar = zStar := by
      have h1 : Tendsto (fun t : ℕ => f (f^[t] 0)) atTop (nhds (f zStar)) :=
        (hf_cont.tendsto zStar).comp hzTend
      have h2 : Tendsto (fun t : ℕ => f^[t + 1] 0) atTop (nhds zStar) :=
        hzTend.comp (tendsto_add_atTop_nat 1)
      have heq : (fun t : ℕ => f (f^[t] 0)) = (fun t : ℕ => f^[t + 1] 0) :=
        funext fun t => (Function.iterate_succ_apply' f t 0).symm
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have huniq : ∀ z : E, f z = z → z = zStar := fun z hz => by
      have hle : ‖z - zStar‖ ≤ L * ‖z - zStar‖ := by
        calc ‖z - zStar‖ = ‖f z - f zStar‖ := by rw [hz, hfix]
          _ ≤ L * ‖z - zStar‖ := hLip z zStar
      have h0 : ‖z - zStar‖ = 0 := by nlinarith [norm_nonneg (z - zStar)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    have hgeom : ∀ (z₀ : E) (t : ℕ), ‖f^[t] z₀ - zStar‖ ≤ L ^ t * ‖z₀ - zStar‖ := by
      intro z₀ t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Function.iterate_succ_apply', pow_succ]
        calc ‖f (f^[t] z₀) - zStar‖
            = ‖f (f^[t] z₀) - f zStar‖ := by rw [hfix]
          _ ≤ L * ‖f^[t] z₀ - zStar‖ := hLip _ _
          _ ≤ L * (L ^ t * ‖z₀ - zStar‖) := mul_le_mul_of_nonneg_left ih hL0
          _ = L ^ t * L * ‖z₀ - zStar‖ := by ring
    have htend : ∀ z₀ : E, Tendsto (fun t : ℕ => f^[t] z₀) atTop (nhds zStar) := fun z₀ => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hup : Tendsto (fun t : ℕ => L ^ t * ‖z₀ - zStar‖) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).mul_const _
      exact squeeze_zero (fun t => norm_nonneg _) (hgeom z₀) hup
    have hres : ∀ z : E, ‖z - zStar‖ ≤ ‖f z - z‖ / (1 - L) := fun z => by
      have htri : ‖z - zStar‖ ≤ ‖f z - z‖ + L * ‖z - zStar‖ := by
        calc ‖z - zStar‖
            = ‖(z - f z) + (f z - f zStar)‖ := by rw [hfix]; abel_nf
          _ ≤ ‖z - f z‖ + ‖f z - f zStar‖ := norm_add_le _ _
          _ = ‖f z - z‖ + ‖f z - f zStar‖ := by rw [norm_sub_rev]
          _ ≤ ‖f z - z‖ + L * ‖z - zStar‖ := by linarith [hLip z zStar]
      rw [le_div_iff₀ h1mL]
      linarith
    exact ⟨zStar, hfix, huniq, hgeom, htend, hres⟩
  · -- Sharpness on scalar f(z) = L * z
    intro z₀
    have h1 : L * z₀ - z₀ = -(1 - L) * z₀ := by ring
    rw [h1, abs_mul, abs_neg, abs_of_pos h1mL, sub_zero]
    field_simp [h1mL.ne']
  · -- (b) Linear Neumann series
    intro J hJ
    have hpow_norm : ∀ k : ℕ, ‖J ^ k‖ ≤ L ^ k := fun k => by
      induction k with
      | zero =>
        change ‖(1 : E →L[ℝ] E)‖ ≤ 1
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        calc ‖J ^ k * J‖ ≤ ‖J ^ k‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ L ^ k * L := mul_le_mul ih hJ (norm_nonneg _) (pow_nonneg hL0 k)
    have hteles_L : ∀ K : ℕ, ∀ v : E, (1 - J) (neumannSum J K v) = v - (J ^ K) v := by
      intro K v
      induction K with
      | zero => simp [neumannSum]
      | succ K ih =>
        unfold neumannSum at ih ⊢
        rw [Finset.sum_range_succ, map_add, ih]
        have hstep : (1 - J) ((J ^ K) v) = (J ^ K) v - (J ^ (K + 1)) v := by
          change (J ^ K) v - J ((J ^ K) v) = (J ^ K) v - (J ^ (K + 1)) v
          congr 1
          rw [pow_succ']
          rfl
        rw [hstep]
        abel
    have hteles_R : ∀ K : ℕ, ∀ v : E, neumannSum J K ((1 - J) v) = v - (J ^ K) v := by
      intro K v
      induction K with
      | zero => simp [neumannSum]
      | succ K ih =>
        unfold neumannSum at ih ⊢
        rw [Finset.sum_range_succ, ih]
        have hstep : (J ^ K) ((1 - J) v) = (J ^ K) v - (J ^ (K + 1)) v := by
          change (J ^ K) (v - J v) = (J ^ K) v - (J ^ (K + 1)) v
          rw [map_sub, pow_succ]
          rfl
        rw [hstep]
        abel
    refine ⟨hteles_L, hteles_R, ?_⟩
    intro v w hw
    have hw_bound : ‖w‖ ≤ ‖v‖ / (1 - L) := by
      have h1 : w - J w = v := hw
      have htri : ‖w‖ ≤ ‖v‖ + L * ‖w‖ := by
        calc ‖w‖ = ‖v + J w‖ := by rw [← h1]; abel_nf
          _ ≤ ‖v‖ + ‖J w‖ := norm_add_le _ _
          _ ≤ ‖v‖ + ‖J‖ * ‖w‖ := by linarith [ContinuousLinearMap.le_opNorm J w]
          _ ≤ ‖v‖ + L * ‖w‖ := by nlinarith [norm_nonneg w]
      rw [le_div_iff₀ h1mL]
      linarith
    have htrunc : ∀ K : ℕ, ‖neumannSum J K v - w‖ ≤ L ^ K / (1 - L) * ‖v‖ := fun K => by
      have heq : neumannSum J K v - w = -(J ^ K) w := by
        rw [← hw, hteles_R K w]
        abel
      rw [heq, norm_neg]
      calc ‖(J ^ K) w‖
          ≤ ‖J ^ K‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (J ^ K) w
        _ ≤ L ^ K * (‖v‖ / (1 - L)) :=
            mul_le_mul (hpow_norm K) hw_bound (norm_nonneg w) (pow_nonneg hL0 K)
        _ = L ^ K / (1 - L) * ‖v‖ := by ring
    have htend : Tendsto (fun K : ℕ => neumannSum J K v) atTop (nhds w) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hup : Tendsto (fun K : ℕ => L ^ K / (1 - L) * ‖v‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun K : ℕ => L ^ K) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1
        simpa using (h1.div_const (1 - L)).mul_const ‖v‖
      exact squeeze_zero (fun _ => norm_nonneg _) htrunc hup
    exact ⟨hw_bound, htrunc, htend⟩
  · -- (c) Exact DEQ implicit differentiation
    intro F zStar θ₀ F' dz hF hz hfix J b
    have hpair : HasFDerivAt (fun θ : ℝ => (zStar θ, θ))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dz).prod (ContinuousLinearMap.id ℝ ℝ)) θ₀ :=
      hz.hasFDerivAt.prodMk (hasFDerivAt_id θ₀)
    have hcomp : HasDerivAt (fun θ => F (zStar θ, θ)) (F' (dz, 1)) θ₀ := by
      have hc := (hF.comp θ₀ hpair).hasDerivAt
      simpa using hc
    have hfun : (fun θ => F (zStar θ, θ)) = zStar := funext fun θ => (hfix θ).symm
    rw [hfun] at hcomp
    have huniq : dz = F' (dz, 1) := hz.unique hcomp
    have hsplit : F' (dz, 1) = J dz + b := by
      have hp : (dz, (1 : ℝ)) = (dz, (0 : ℝ)) + (0, (1 : ℝ)) := by ext <;> simp
      rw [hp, map_add]
      rfl
    have heq : dz = J dz + b := huniq.trans hsplit
    change dz - J dz = b
    rw [sub_eq_iff_eq_add]
    exact heq.trans (add_comm _ _)
  · -- (d) Reverse-mode adjoint fixed-point identity
    intro pair J Jadj g dz b lamStar hadj hsubL hsubR hfwd hlam
    have hg : g = lamStar - Jadj lamStar := by
      have := congr_arg (fun x => x - Jadj lamStar) hlam
      simpa [sub_eq_add_neg, add_assoc] using this.symm
    rw [hg, hsubL, hadj, ← hsubR]
    exact congr_arg (pair lamStar) hfwd

/-! ### Part 2: Looped Linear Solver & Exponential-Degree Chebyshev Block -/

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def vecNormSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i ^ 2

/-- Orthogonality of a matrix `U` (`Uᵀ * U = 1`, `U * Uᵀ = 1`). -/
def IsOrthMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  U.transpose * U = 1 ∧ U * U.transpose = 1

/-- Weight-tied 1-layer quadratic Chebyshev loop `h_{t+1} = 2 h_t² - 1`. -/
def chebLoop : ℕ → ℝ → ℝ
  | 0, x => x
  | t + 1, x => 2 * (chebLoop t x) ^ 2 - 1

/-- Exact polynomial representing `chebLoop t`. -/
noncomputable def chebPoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | t + 1 => Polynomial.C 2 * (chebPoly t) ^ 2 - 1

theorem looped_transformer_linear_solver_and_chebyshev_depth
    {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : IsOrthMat U)
    (lam : Fin n → ℝ) (b h₀ : Fin n → ℝ) (lamMin lamMax η : ℝ)
    (hmin_pos : 0 < lamMin) (hmin_le_max : lamMin ≤ lamMax)
    (hlam_lo : ∀ i, lamMin ≤ lam i) (hlam_hi : ∀ i, lam i ≤ lamMax)
    (hη0 : 0 < η) (hη_hi : η < 2 / lamMax) :
    let A := U * Matrix.diagonal lam * U.transpose
    let hStar := (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose).mulVec b
    let step : (Fin n → ℝ) → (Fin n → ℝ) := fun h => h - η • (A.mulVec h - b)
    let ρ := max |1 - η * lamMin| |1 - η * lamMax|
    -- (a) Exact fixed point & contraction factor ρ < 1
    A.mulVec hStar = b ∧
    step hStar = hStar ∧
    0 ≤ ρ ∧ ρ < 1 ∧
    -- (b) Multi-step geometric convergence using 1 weight-tied shared layer
    (∀ t : ℕ, vecNormSq (step^[t] h₀ - hStar) ≤ ρ ^ (2 * t) * vecNormSq (h₀ - hStar)) ∧
    Tendsto (fun t : ℕ => vecNormSq (step^[t] h₀ - hStar)) atTop (nhds 0) ∧
    -- (c) Optimal step size η* = 2 / (lamMin + lamMax) attaining (κ - 1) / (κ + 1)
    (let ηOpt := 2 / (lamMin + lamMax)
     let κ := lamMax / lamMin
     lamMin ≤ lamMax →
       0 < ηOpt ∧ ηOpt < 2 / lamMax ∧
       max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = (κ - 1) / (κ + 1) ∧
       (lamMin = lamMax → max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| = 0)) ∧
    -- (d) Exponential degree amplification 2^t from 1 shared Chebyshev layer
    (∀ t : ℕ, ∀ θ : ℝ, chebLoop t (Real.cos θ) = Real.cos ((2 ^ t : ℝ) * θ)) ∧
    (∀ t : ℕ, (chebPoly t).natDegree = 2 ^ t ∧ ∀ x : ℝ, (chebPoly t).eval x = chebLoop t x) := by
  intro A hStar step ρ
  have hUTU : ∀ v : Fin n → ℝ, vecNormSq (U.transpose.mulVec v) = vecNormSq v := fun v => by
    unfold vecNormSq
    have hdot : (U.transpose.mulVec v) ⬝ᵥ (U.transpose.mulVec v) = v ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU.2,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => lt_of_lt_of_le hmin_pos (hlam_lo i)
  have hAhStar : A.mulVec hStar = b := by
    dsimp [A, hStar]
    rw [Matrix.mulVec_mulVec]
    have hmul : U * Matrix.diagonal lam * U.transpose *
        (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose) = 1 := by
      calc U * Matrix.diagonal lam * U.transpose *
              (U * Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose)
          = U * Matrix.diagonal lam * (U.transpose * U) *
              Matrix.diagonal (fun i => (lam i)⁻¹) * U.transpose := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * U.transpose := by
              rw [hU.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * U.transpose := by
              congr 2; rw [Matrix.diagonal_mul_diagonal]
              convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hlam_pos i).ne'
        _ = 1 := by rw [Matrix.mul_one, hU.2]
    rw [hmul, Matrix.one_mulVec]
  have hfix : step hStar = hStar := by dsimp [step]; rw [hAhStar, sub_self, smul_zero, sub_zero]
  have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin_pos hmin_le_max
  have hη_mul : η * lamMax < 2 := (lt_div_iff₀ hmax_pos).mp hη_hi
  have hρ_lt1 : ρ < 1 := by
    refine max_lt (abs_lt.mpr ⟨?_, ?_⟩) (abs_lt.mpr ⟨?_, ?_⟩)
    · nlinarith [hmin_le_max]
    · nlinarith
    · nlinarith
    · nlinarith
  have hcoord : ∀ (h : Fin n → ℝ) (i : Fin n),
      U.transpose.mulVec (step h - hStar) i = (1 - η * lam i) * U.transpose.mulVec (h - hStar) i := by
    intro h i
    have hdiff : step h - hStar = (h - hStar) - η • A.mulVec (h - hStar) := by
      dsimp [step]
      rw [Matrix.mulVec_sub, hAhStar]
      abel
    rw [hdiff, Matrix.mulVec_sub, Matrix.mulVec_smul]
    have hAU : U.transpose.mulVec (A.mulVec (h - hStar)) =
        (Matrix.diagonal lam).mulVec (U.transpose.mulVec (h - hStar)) := by
      dsimp [A]
      rw [Matrix.mulVec_mulVec]
      have : U.transpose * (U * Matrix.diagonal lam * U.transpose) =
          Matrix.diagonal lam * U.transpose := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU.1, Matrix.one_mul]
      rw [this, Matrix.mulVec_mulVec]
    rw [hAU]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    ring
  have hmode_bound : ∀ i : Fin n, |1 - η * lam i| ≤ ρ := fun i => by
    have hlo : 1 - η * lamMax ≤ 1 - η * lam i := by nlinarith [hlam_hi i]
    have hhi : 1 - η * lam i ≤ 1 - η * lamMin := by nlinarith [hlam_lo i]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : -ρ ≤ 1 - η * lamMax := by
        have := neg_abs_le (1 - η * lamMax)
        linarith [le_max_right |1 - η * lamMin| |1 - η * lamMax|]
      linarith
    · have : 1 - η * lamMin ≤ ρ := by
        have := le_abs_self (1 - η * lamMin)
        linarith [le_max_left |1 - η * lamMin| |1 - η * lamMax|]
      linarith
  have hstep_sq : ∀ h : Fin n → ℝ, vecNormSq (step h - hStar) ≤ ρ ^ 2 * vecNormSq (h - hStar) := by
    intro h
    rw [← hUTU (step h - hStar), ← hUTU (h - hStar)]
    unfold vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoord h i, mul_pow]
    have hsq : (1 - η * lam i) ^ 2 ≤ ρ ^ 2 := by
      have hab := hmode_bound i
      have : |1 - η * lam i| ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
      simpa [sq_abs] using this
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hiter_sq : ∀ t : ℕ, vecNormSq (step^[t] h₀ - hStar) ≤ ρ ^ (2 * t) * vecNormSq (h₀ - hStar) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      calc vecNormSq (step (step^[t] h₀) - hStar)
          ≤ ρ ^ 2 * vecNormSq (step^[t] h₀ - hStar) := hstep_sq _
        _ ≤ ρ ^ 2 * (ρ ^ (2 * t) * vecNormSq (h₀ - hStar)) :=
            mul_le_mul_of_nonneg_left ih (sq_nonneg _)
        _ = ρ ^ (2 * (t + 1)) * vecNormSq (h₀ - hStar) := by
            rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add]; ring
  have htend : Tendsto (fun t : ℕ => vecNormSq (step^[t] h₀ - hStar)) atTop (nhds 0) := by
    have hnn : ∀ t : ℕ, 0 ≤ vecNormSq (step^[t] h₀ - hStar) := fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hup : Tendsto (fun t : ℕ => (ρ ^ 2) ^ t * vecNormSq (h₀ - hStar)) atTop (nhds 0) := by
      have hsq_lt : ρ ^ 2 < 1 := by nlinarith
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) hsq_lt).mul_const _
    refine squeeze_zero hnn (fun t => ?_) hup
    simpa [pow_mul] using hiter_sq t
  have hcheb_cos : ∀ (t : ℕ) (θ : ℝ), chebLoop t (Real.cos θ) = Real.cos ((2 ^ t : ℝ) * θ) := by
    intro t θ
    induction t with
    | zero => simp [chebLoop]
    | succ t ih =>
      rw [chebLoop, ih]
      have h2 := Real.cos_two_mul ((2 ^ t : ℝ) * θ)
      have harg : (2 ^ (t + 1) : ℝ) * θ = 2 * ((2 ^ t : ℝ) * θ) := by rw [pow_succ]; ring
      rw [harg]
      exact h2.symm
  have hcheb_poly : ∀ t : ℕ, (chebPoly t).natDegree = 2 ^ t ∧
      ∀ x : ℝ, (chebPoly t).eval x = chebLoop t x := by
    intro t
    induction t with
    | zero => simp [chebPoly, chebLoop]
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · unfold chebPoly
        have hd_pow : ((chebPoly t) ^ 2).natDegree = 2 * 2 ^ t := by
          rw [Polynomial.natDegree_pow, ih.1]
        have hd_mul : (Polynomial.C (2 : ℝ) * (chebPoly t) ^ 2).natDegree = 2 * 2 ^ t := by
          rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), hd_pow]
        have hlt : (1 : Polynomial ℝ).natDegree < (Polynomial.C (2 : ℝ) * (chebPoly t) ^ 2).natDegree := by
          rw [Polynomial.natDegree_one, hd_mul]
          have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
          omega
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd_mul, pow_succ]
        ring
      · intro x
        simp [chebPoly, chebLoop, ih.2 x]
  refine ⟨hAhStar, hfix, hρ_nn, hρ_lt1, hiter_sq, htend, ?_, hcheb_cos, hcheb_poly⟩
  · -- Optimal step size η*
    intro ηOpt κ hle
    have hsum_pos : 0 < lamMin + lamMax := by linarith
    have h1 : 1 - ηOpt * lamMin = (lamMax - lamMin) / (lamMin + lamMax) := by
      dsimp [ηOpt]; field_simp [hsum_pos.ne']; ring
    have h2 : 1 - ηOpt * lamMax = -((lamMax - lamMin) / (lamMin + lamMax)) := by
      dsimp [ηOpt]; field_simp [hsum_pos.ne']; ring
    have hnn : 0 ≤ (lamMax - lamMin) / (lamMin + lamMax) :=
      div_nonneg (by linarith) hsum_pos.le
    have hmax_eq : max |1 - ηOpt * lamMin| |1 - ηOpt * lamMax| =
        (lamMax - lamMin) / (lamMin + lamMax) := by
      rw [h1, h2, abs_neg, max_self, abs_of_nonneg hnn]
    have hκ_eq : (κ - 1) / (κ + 1) = (lamMax - lamMin) / (lamMin + lamMax) := by
      dsimp [κ]; field_simp [hmin_pos.ne', hsum_pos.ne']; ring
    refine ⟨div_pos (by norm_num) hsum_pos, ?_, by rw [hmax_eq, hκ_eq], ?_⟩
    · dsimp [ηOpt]
      rw [div_lt_div_iff₀ hsum_pos hmax_pos]
      linarith
    · intro heq
      rw [hmax_eq, heq, sub_self, zero_div]

/-! ### Part 3: CoT Scratchpad Expressivity Amplification (`d`-Bit Parity & Bellman-Ford) -/

def relu (x : ℝ) : ℝ := max 0 x

def reluXor (a b : ℝ) : ℝ :=
  relu (a + b - 1) + relu (-a - b - 1) - relu (a - b - 1) - relu (-a + b - 1)

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def paritySign {d : ℕ} (x : Fin d → Bool) : ℝ := ∏ i : Fin d, bitSign (x i)

def scratchpadFold : List Bool → ℝ → ℝ
  | [], acc => acc
  | b :: bs, acc => scratchpadFold bs (reluXor acc (bitSign b))

def scratchpadParity {d : ℕ} (x : Fin d → Bool) : ℝ :=
  scratchpadFold (List.ofFn x) 1

/-- Min-plus Bellman-Ford 1-round relaxation over `WithTop ℝ`. -/
def bfStep {n : ℕ} (w : Fin n → Fin n → WithTop ℝ) (dist : Fin n → WithTop ℝ) (v : Fin n) :
    WithTop ℝ :=
  Finset.univ.inf fun u : Fin n => dist u + w u v

def bfDist {n : ℕ} (w : Fin n → Fin n → WithTop ℝ) (src : Fin n) (t : ℕ) : Fin n → WithTop ℝ :=
  (bfStep w)^[t] (fun v => if v = src then 0 else ⊤)

/-- Inductive cost of a walk `src = u₀ → u₁ → ... → v` with `k` edges. -/
def walkCost {n : ℕ} (w : Fin n → Fin n → WithTop ℝ) : Fin n → Fin n → List (Fin n) → WithTop ℝ
  | u, v, [] => w u v
  | u, v, mid :: rest => w u mid + walkCost w mid v rest

lemma reluXor_mul (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    reluXor a b = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [reluXor, relu]

theorem cot_scratchpad_parity_and_bellman_ford :
    -- (a) Constant-width-4 ReLU CoT scratchpad computes exact d-bit parity for ALL d : ℕ
    (∀ (d : ℕ) (x : Fin d → Bool), scratchpadParity x = paritySign x) ∧
    -- (b) Every direct affine predictor incurs population L² loss ≥ 1 for ALL d ≥ 2
    (∀ (d : ℕ), 2 ≤ d → ∀ (w₀ : ℝ) (w : Fin d → ℝ),
      (2 : ℝ)⁻¹ ^ d * ∑ x : Fin d → Bool,
        (w₀ + ∑ i : Fin d, w i * bitSign (x i) - paritySign x) ^ 2 =
      w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1) ∧
    -- (c) Bellman-Ford min-plus relaxation: monotonicity, exact t-hop optimality & n - 1 stabilization
    (∀ (n : ℕ) (w : Fin n → Fin n → WithTop ℝ) (src : Fin n),
      (∀ u v, 0 ≤ w u v) → (∀ u, w u u = 0) →
      (∀ t v, bfDist w src (t + 1) v ≤ bfDist w src t v) ∧
      (∀ (t : ℕ) (v : Fin n), t ≥ 1 →
        (∀ p : List (Fin n), p.length ≤ t - 1 → bfDist w src t v ≤ walkCost w src v p)) ∧
      (∀ (hn : 1 ≤ n) (t : ℕ) (v : Fin n), n - 1 ≤ t →
        bfDist w src t v = bfDist w src (n - 1) v)) ∧
    -- (d) Sharp insufficient-depth impossibility on directed n-node unit chain
    (∀ (n : ℕ) (hn : 2 ≤ n),
      let w : Fin n → Fin n → WithTop ℝ := fun u v =>
        if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
      (∀ t : ℕ, t < n - 1 → bfDist w ⟨0, by omega⟩ t ⟨n - 1, by omega⟩ = ⊤) ∧
      bfDist w ⟨0, by omega⟩ (n - 1) ⟨n - 1, by omega⟩ = ((n - 1 : ℕ) : WithTop ℝ)) := by
  have hfold : ∀ (bs : List Bool) (acc : ℝ), acc = 1 ∨ acc = -1 →
      scratchpadFold bs acc = acc * (bs.map bitSign).prod := by
    intro bs
    induction bs with
    | nil => intro acc _; simp [scratchpadFold]
    | cons b bs ih =>
      intro acc hacc
      simp only [scratchpadFold, List.map_cons, List.prod_cons]
      have hb : bitSign b = 1 ∨ bitSign b = -1 := by cases b <;> simp [bitSign]
      rw [reluXor_mul acc (bitSign b) hacc hb]
      have hmul : acc * bitSign b = 1 ∨ acc * bitSign b = -1 := by
        rcases hacc with rfl | rfl <;> rcases hb with h | h <;> simp [h]
      rw [ih (acc * bitSign b) hmul]
      ring
  have hparity_eq : ∀ (d : ℕ) (x : Fin d → Bool), scratchpadParity x = paritySign x := by
    intro d x
    unfold scratchpadParity paritySign
    rw [hfold (List.ofFn x) 1 (Or.inl rfl), one_mul, List.map_ofFn]
    exact Fin.prod_ofFn (fun i => bitSign (x i))
  have hsum_sign_pair : ∀ (d : ℕ) (S T : Finset (Fin d)),
      ∑ x : Fin d → Bool, (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i)) =
        if S = T then (2 : ℝ) ^ d else 0 := by
    intro d S T
    by_cases hST : S = T
    · subst hST
      simp only [↓reduceIte]
      have hsq : ∀ x : Fin d → Bool,
          (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ S, bitSign (x i)) = 1 := fun x => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by cases x i <;> simp [bitSign]
      simp_rw [hsq]
      simp [Fintype.card_fun]
    · simp only [hST, ↓reduceIte]
      have hsym : ∃ i₀ : Fin d, (i₀ ∈ S ∧ i₀ ∉ T) ∨ (i₀ ∉ S ∧ i₀ ∈ T) := by
        by_contra h
        push_neg at h
        apply hST
        ext i
        exact ⟨fun hiS => h i |>.1 hiS, fun hiT => by_contra fun hnS => (h i).2 hnS hiT⟩
      rcases hsym with ⟨i₀, hi₀⟩
      let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
        { toFun := fun x j => if j = i₀ then !(x j) else x j
          invFun := fun x j => if j = i₀ then !(x j) else x j
          left_inv := fun x => by ext j; by_cases hj : j = i₀ <;> simp [hj]
          right_inv := fun x => by ext j; by_cases hj : j = i₀ <;> simp [hj] }
      have hneg : ∀ x : Fin d → Bool,
          (∏ i ∈ S, bitSign (flip x i)) * (∏ i ∈ T, bitSign (flip x i)) =
            -((∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i))) := fun x => by
        have hflip_prod : ∀ A : Finset (Fin d),
            ∏ i ∈ A, bitSign (flip x i) =
              (if i₀ ∈ A then (-1 : ℝ) else 1) * ∏ i ∈ A, bitSign (x i) := fun A => by
          by_cases hA : i₀ ∈ A
          · simp only [hA, ↓reduceIte]
            rw [← Finset.mul_prod_erase A _ hA, ← Finset.mul_prod_erase A (fun i => bitSign (x i)) hA]
            have h1 : bitSign (flip x i₀) = -bitSign (x i₀) := by
              simp [flip]; cases x i₀ <;> simp [bitSign]
            have h2 : ∏ i ∈ A.erase i₀, bitSign (flip x i) =
                ∏ i ∈ A.erase i₀, bitSign (x i) :=
              Finset.prod_congr rfl fun i hi => by
                have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
                simp [flip, hne]
            rw [h1, h2]; ring
          · simp only [hA, ↓reduceIte, one_mul]
            exact Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ i₀ := fun heq => hA (heq ▸ hi)
              simp [flip, hne]
        rw [hflip_prod S, hflip_prod T]
        rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> simp [hS, hT]
      have hself : ∑ x : Fin d → Bool, (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i)) =
          -(∑ x : Fin d → Bool, (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i))) := by
        calc ∑ x : Fin d → Bool, (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i))
            = ∑ x : Fin d → Bool, (∏ i ∈ S, bitSign (flip x i)) * (∏ i ∈ T, bitSign (flip x i)) :=
              (Equiv.sum_comp flip (fun x => (∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i)))).symm
          _ = ∑ x : Fin d → Bool, -((∏ i ∈ S, bitSign (x i)) * (∏ i ∈ T, bitSign (x i))) :=
              Finset.sum_congr rfl fun x _ => hneg x
          _ = _ := Finset.sum_neg_distrib
      linarith
  have hbf_walk : ∀ (n : ℕ) (w : Fin n → Fin n → WithTop ℝ) (src : Fin n),
      (∀ u v, 0 ≤ w u v) → (∀ u, w u u = 0) →
      (∀ t v, bfDist w src (t + 1) v ≤ bfDist w src t v) ∧
      (∀ (t : ℕ) (v : Fin n), t ≥ 1 →
        ∀ p : List (Fin n), p.length ≤ t - 1 → bfDist w src t v ≤ walkCost w src v p) ∧
      (∀ (hn : 1 ≤ n) (t : ℕ) (v : Fin n), n - 1 ≤ t →
        bfDist w src t v = bfDist w src (n - 1) v) := by
    intro n w src hwnn hwdiag
    have hmono : ∀ t v, bfDist w src (t + 1) v ≤ bfDist w src t v := fun t v => by
      unfold bfDist
      rw [Function.iterate_succ_apply']
      unfold bfStep
      calc (Finset.univ.inf fun u => (bfStep w)^[t] (fun v => if v = src then 0 else ⊤) u + w u v)
          ≤ (bfStep w)^[t] (fun v => if v = src then 0 else ⊤) v + w v v :=
            Finset.inf_le (Finset.mem_univ v)
        _ = (bfStep w)^[t] (fun v => if v = src then 0 else ⊤) v := by rw [hwdiag v, add_zero]
    have hstep_le : ∀ (t : ℕ) (u v : Fin n), bfDist w src (t + 1) v ≤ bfDist w src t u + w u v := by
      intro t u v
      unfold bfDist
      rw [Function.iterate_succ_apply']
      exact Finset.inf_le (Finset.mem_univ u)
    have hmono_le : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ v, bfDist w src t₂ v ≤ bfDist w src t₁ v := by
      intro t₁ t₂ hle v
      induction hle with
      | refl => exact le_rfl
      | step _ ih => exact le_trans (hmono _ v) ih
    have hwalk : ∀ (k : ℕ) (p : List (Fin n)) (v : Fin n), p.length = k →
        bfDist w src (k + 1) v ≤ walkCost w src v p := by
      intro k
      induction k with
      | zero =>
        intro p v hp
        cases p with
        | nil =>
          simpa [walkCost, bfDist] using hstep_le 0 src v
        | cons _ _ => simp at hp
      | succ k ih =>
        intro p v hp
        -- Split off the last vertex of p
        have hne : p ≠ [] := by intro h; simp [h] at hp
        have hconcat : ∀ (u mid v : Fin n) (q : List (Fin n)),
            walkCost w u v (q ++ [mid]) = walkCost w u mid q + w mid v := by
          intro u mid v q
          induction q generalizing u with
          | nil => simp [walkCost]
          | cons a rest ihr =>
            simp only [List.cons_append, walkCost, ihr a, add_assoc]
        obtain ⟨q, mid, rfl⟩ := List.exists_concat_of_ne_nil hne
        simp only [List.length_concat] at hp
        rw [List.concat_eq_append, hconcat src mid v q]
        calc bfDist w src (k + 2) v
            ≤ bfDist w src (k + 1) mid + w mid v := hstep_le (k + 1) mid v
          _ ≤ walkCost w src mid q + w mid v := add_le_add_right (ih q mid (by omega)) _
    have hwalk_le : ∀ (t : ℕ) (v : Fin n), t ≥ 1 →
        ∀ p : List (Fin n), p.length ≤ t - 1 → bfDist w src t v ≤ walkCost w src v p := by
      intro t v ht p hp
      exact le_trans (hmono_le (show p.length + 1 ≤ t by omega) v) (hwalk p.length p v rfl)
    -- Every bfDist src t v is either ⊤ or attained by a walk of length ≤ t - 1 (for t ≥ 1)
    have hattain : ∀ (t : ℕ) (v : Fin n),
        (t = 0 ∧ v = src ∧ bfDist w src 0 v = 0) ∨
        bfDist w src t v = ⊤ ∨
        ∃ p : List (Fin n), p.length + 1 ≤ t ∧ walkCost w src v p = bfDist w src t v := by
      intro t
      induction t with
      | zero =>
        intro v
        by_cases hv : v = src
        · left; exact ⟨rfl, hv, by simp [bfDist, hv]⟩
        · right; left; simp [bfDist, hv]
      | succ t ih =>
        intro v
        by_cases ht0 : t = 0
        · subst ht0
          unfold bfDist
          simp only [Function.iterate_one, bfStep]
          by_cases hinf : (Finset.univ.inf fun u : Fin n => (if u = src then (0 : WithTop ℝ) else ⊤) + w u v) = ⊤
          · right; left; exact hinf
          · right; right
            refine ⟨[], by omega, ?_⟩
            have hle : (Finset.univ.inf fun u : Fin n =>
                (if u = src then (0 : WithTop ℝ) else ⊤) + w u v) = w src v := by
              apply le_antisymm
              · have h1 := Finset.inf_le
                  (f := fun u : Fin n => (if u = src then (0 : WithTop ℝ) else ⊤) + w u v)
                  (Finset.mem_univ src)
                simpa using h1
              · refine Finset.le_inf fun u _ => ?_
                by_cases hu : u = src <;> simp [hu]
            simp [walkCost, hle]
        · have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨src, Finset.mem_univ src⟩
          obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf Finset.univ hne_n
            (fun u : Fin n => bfDist w src t u + w u v)
          have hbf_eq : bfDist w src (t + 1) v = bfDist w src t u + w u v := by
            simpa [bfDist, Function.iterate_succ_apply', bfStep] using hu
          rcases ih u with ⟨h0, _, _⟩ | htop | ⟨p, hp_len, hp_cost⟩
          · exact False.elim (ht0 h0)
          · right; left; rw [hbf_eq, htop, WithTop.top_add]
          · right; right
            have hconcat : walkCost w src v (p ++ [u]) = walkCost w src u p + w u v := by
              clear hbf_eq hp_cost hp_len hu
              induction p generalizing src with
              | nil => simp [walkCost]
              | cons a rest ihr => simp only [List.cons_append, walkCost, ihr a, add_assoc]
            refine ⟨p ++ [u], by simp; omega, ?_⟩
            rw [hconcat, hp_cost, hbf_eq]
    -- Shortcut any walk with p.length ≥ n - 1 (for n ≥ 2) to length < n - 1 using pigeonhole!
    have hshortcut : 2 ≤ n → ∀ (k : ℕ) (u v : Fin n) (p : List (Fin n)),
        p.length = k → n - 1 ≤ p.length →
        ∃ q : List (Fin n), q.length < n - 1 ∧ walkCost w u v q ≤ walkCost w u v p := by
      intro hn2 k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro u v p hlen hbig
        -- Consider the list of vertices [u] ++ p (length k + 1 ≥ n)
        -- Actually [u] ++ p ++ [v] has length k + 2 ≥ n + 1 > Fintype.card (Fin n)!
        let verts : List (Fin n) := u :: (p ++ [v])
        have hvlen : verts.length = k + 2 := by simp [verts, hlen]
        have hnot_nodup : ¬ verts.Nodup := fun hnd => by
          have := hnd.length_le_card
          rw [Fintype.card_fin, hvlen] at this
          omega
        -- Find a repeated vertex in verts
        have hrep : ∃ (a b c : List (Fin n)) (x : Fin n),
            verts = a ++ [x] ++ b ++ [x] ++ c := by
          clear hvlen hnot_nodup
          -- Helper lemma on any list that is not Nodup
          have haux : ∀ (l : List (Fin n)), ¬ l.Nodup →
              ∃ (a b c : List (Fin n)) (x : Fin n), l = a ++ [x] ++ b ++ [x] ++ c := by
            intro l
            induction l with
            | nil => intro h; exact False.elim (h List.nodup_nil)
            | cons x xs ihl =>
              intro hnd
              rw [List.nodup_cons] at hnd
              by_cases hx : x ∈ xs
              · obtain ⟨b, c, rfl⟩ := List.append_of_mem hx
                exact ⟨[], b, c, x, by simp⟩
              · have hxs : ¬ xs.Nodup := fun h => hnd ⟨hx, h⟩
                obtain ⟨a, b, c, y, rfl⟩ := ihl hxs
                exact ⟨x :: a, b, c, y, by simp [List.append_assoc]⟩
          exact haux verts ‹¬ verts.Nodup›
        -- Short-circuiting helper: walkCost of a ++ [x] ++ b ++ [x] ++ c has cycle [x] ++ b ++ [x] ≥ 0
        have hwc_nonneg : ∀ (x y : Fin n) (r : List (Fin n)), 0 ≤ walkCost w x y r := by
          intro x y r
          induction r generalizing x with
          | nil => exact hwnn x y
          | cons a rest ihr => exact add_nonneg (hwnn x a) (ihr a)
        have hwc_drop : ∀ (a b c : List (Fin n)) (u v x : Fin n),
            (u :: (p ++ [v])) = a ++ [x] ++ b ++ [x] ++ c →
            ∃ p' : List (Fin n), p'.length < p.length ∧ walkCost w u v p' ≤ walkCost w u v p := by
          intro a b c u v x heq
          have hcost_eq : ∀ (s t : Fin n) (l₁ l₂ : List (Fin n)),
              walkCost w s t (l₁ ++ [x] ++ l₂) = walkCost w s x l₁ + walkCost w x t l₂ := by
            intro s t l₁ l₂
            induction l₁ generalizing s with
            | nil => simp [walkCost]
            | cons y ys ih1 => simp [walkCost, ih1 y, add_assoc]
          have hwc_self : ∀ (l₁ : List (Fin n)), 0 ≤ walkCost w x x l₁ := hwc_nonneg x x
          cases a with
          | nil =>
            -- x = u!
            simp only [List.nil_append, List.cons_append] at heq
            injection heq with hux hrest
            subst hux
            -- p ++ [v] = b ++ [u] ++ c
            cases c with
            | nil =>
              -- u = v! Empty walk p' = [] has cost 0 = w u u ≤ walkCost!
              simp only [List.append_nil] at hrest
              have huv : u = v := by
                have := congr_arg List.getLast? hrest
                simp at this
                exact this.symm
              subst huv
              refine ⟨[], by omega, ?_⟩
              simp [walkCost, hwdiag u, hwc_nonneg u u p]
            | cons c0 cs =>
              have hlast : (p ++ [v]) = (b ++ [u] ++ c0 :: cs) := hrest
              have hne : c0 :: cs ≠ [] := List.cons_ne_nil _ _
              obtain ⟨c', v', hc'⟩ := List.exists_concat_of_ne_nil hne
              rw [hc', List.concat_eq_append, ← List.append_assoc] at hlast
              have hpeq : p = b ++ [u] ++ c' ∧ v = v' := by
                have := List.append_inj_right' hlast rfl
                exact ⟨List.append_inj_left' hlast rfl, by simpa using this⟩
              refine ⟨c', by rw [hpeq.1]; simp; omega, ?_⟩
              rw [hpeq.1, hcost_eq u v b c']
              exact le_add_of_nonneg_left (hwc_self b)
          | cons a0 as =>
            simp only [List.cons_append] at heq
            injection heq with hu0 hrest
            subst hu0
            -- p ++ [v] = as ++ [x] ++ b ++ [x] ++ c
            cases c with
            | nil =>
              simp only [List.append_nil] at hrest
              have hxv : x = v := by
                have := congr_arg List.getLast? hrest
                simp at this
                exact this.symm
              subst hxv
              have hpeq : p = as ++ [v] ++ b := by
                have h := congr_arg (fun l => l.dropLast) hrest
                simpa [List.dropLast_concat, List.append_assoc] using h
              refine ⟨as, by rw [hpeq]; simp; omega, ?_⟩
              rw [hpeq, hcost_eq u v as b]
              exact le_add_of_nonneg_right (hwc_self b)
            | cons c0 cs =>
              obtain ⟨c', v', hc'⟩ := List.exists_concat_of_ne_nil (List.cons_ne_nil c0 cs)
              rw [hc', List.concat_eq_append] at hrest
              have hrest' : p ++ [v] = (as ++ [x] ++ b ++ [x] ++ c') ++ [v'] := by
                simpa [List.append_assoc] using hrest
              have hpeq : p = as ++ [x] ++ b ++ [x] ++ c' := List.append_inj_left' hrest' rfl
              refine ⟨as ++ [x] ++ c', by rw [hpeq]; simp; omega, ?_⟩
              rw [hpeq]
              have h1 : walkCost w u v (as ++ [x] ++ b ++ [x] ++ c') =
                  walkCost w u x as + walkCost w x x b + walkCost w x v c' := by
                rw [show as ++ [x] ++ b ++ [x] ++ c' = (as ++ [x] ++ b) ++ [x] ++ c' by simp [List.append_assoc],
                  hcost_eq u v (as ++ [x] ++ b) c', hcost_eq u x as b]
              rw [h1, hcost_eq u v as c']
              exact add_le_add_right (le_add_of_nonneg_right (hwc_self b)) _
        obtain ⟨a, b, c, x, hrep_eq⟩ := hrep
        obtain ⟨p', hp'_lt, hp'_le⟩ := hwc_drop a b c u v x hrep_eq
        by_cases hsmall : p'.length < n - 1
        · exact ⟨p', hsmall, hp'_le⟩
        · obtain ⟨q, hq_lt, hq_le⟩ := ih p'.length (by omega) u v p' rfl (by omega)
          exact ⟨q, hq_lt, le_trans hq_le hp'_le⟩
    refine ⟨hmono, hwalk_le, ?_⟩
    intro hn t v ht
    by_cases hn1 : n = 1
    · have hv : v = src := Fin.ext (by omega)
      subst hv
      apply le_antisymm _ (hmono_le ht src)
      have h0_nn : ∀ s : ℕ, 0 ≤ bfDist w src s src := fun s => by
        induction s with
        | zero => simp [bfDist]
        | succ s ihs =>
          unfold bfDist; rw [Function.iterate_succ_apply']; unfold bfStep
          refine Finset.le_inf fun u _ => ?_
          have hu : u = src := Fin.ext (by omega)
          subst hu
          simpa [hwdiag src] using ihs
      rw [show n - 1 = 0 by omega]
      simpa [bfDist] using h0_nn t
    have hn2 : 2 ≤ n := by omega
    apply le_antisymm _ (hmono_le ht v)
    rcases hattain t v with ⟨ht0, _, _⟩ | htop | ⟨p, _, hp_cost⟩
    · omega
    · rw [htop]; exact le_top
    · rw [← hp_cost]
      by_cases hsmall : p.length < n - 1
      · exact hwalk_le (n - 1) v (by omega) p (by omega)
      · obtain ⟨q, hq_lt, hq_le⟩ := hshortcut hn2 p.length src v p rfl (by omega)
        exact le_trans (hwalk_le (n - 1) v (by omega) q (by omega)) hq_le
  refine ⟨hparity_eq, ?_, hbf_walk, ?_⟩
  · -- (b) Affine L² loss ≥ 1 on {-1, +1}^d for all d ≥ 2
    intro d hd w₀ w
    have hne_univ_empty : (Finset.univ : Finset (Fin d)) ≠ ∅ := by
      intro h; have := congr_arg Finset.card h; simp at this; omega
    have hne_univ_single : ∀ i : Fin d, (Finset.univ : Finset (Fin d)) ≠ {i} := fun i h => by
      have := congr_arg Finset.card h; simp at this; omega
    have hne_single_empty : ∀ i : Fin d, ({i} : Finset (Fin d)) ≠ ∅ := fun i =>
      Finset.singleton_ne_empty i
    have hsum_sq : ∑ x : Fin d → Bool,
        (w₀ + ∑ i : Fin d, w i * bitSign (x i) - paritySign x) ^ 2 =
        (2 : ℝ) ^ d * (w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1) := by
      have hterm : ∀ x : Fin d → Bool,
          (w₀ + ∑ i : Fin d, w i * bitSign (x i) - paritySign x) ^ 2 =
          w₀ ^ 2 * ((∏ i ∈ ∅, bitSign (x i)) * (∏ i ∈ ∅, bitSign (x i))) +
          (∑ i : Fin d, ∑ j : Fin d, (w i * w j) *
            ((∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ ({j} : Finset (Fin d)), bitSign (x k)))) +
          ((∏ i ∈ Finset.univ, bitSign (x i)) * (∏ i ∈ Finset.univ, bitSign (x i))) +
          2 * w₀ * (∑ i : Fin d, w i *
            ((∏ k ∈ (∅ : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k)))) -
          2 * w₀ * ((∏ k ∈ (∅ : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ (Finset.univ : Finset (Fin d)), bitSign (x k))) -
          2 * (∑ i : Fin d, w i *
            ((∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ (Finset.univ : Finset (Fin d)), bitSign (x k)))) := fun x => by
        simp only [Finset.prod_empty, Finset.prod_singleton, paritySign]
        have hlin : (∑ i : Fin d, w i * bitSign (x i)) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, w i * w j * (bitSign (x i) * bitSign (x j)) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [sub_eq_add_neg, add_sq, add_sq, hlin]
        ring_nf
        simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, hsum_sign_pair d ∅ ∅]
      have hmid : ∑ x : Fin d → Bool, ∑ i : Fin d, ∑ j : Fin d, (w i * w j) *
            ((∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ ({j} : Finset (Fin d)), bitSign (x k))) =
          (2 : ℝ) ^ d * ∑ i : Fin d, w i ^ 2 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        trans ∑ i : Fin d, ∑ j : Fin d, (w i * w j) * (if ({i} : Finset (Fin d)) = {j} then (2 : ℝ) ^ d else 0)
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, hsum_sign_pair d {i} {j}]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro j _ hji
            have : ({i} : Finset (Fin d)) ≠ {j} := fun h => hji (Finset.singleton_injective h).symm
            simp [this]
          · intro h; exact False.elim (h (Finset.mem_univ i))
      rw [hmid, hsum_sign_pair d Finset.univ Finset.univ]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcross1 : ∑ i : Fin d, ∑ x : Fin d → Bool, w i *
            ((∏ k ∈ (∅ : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [← Finset.mul_sum, hsum_sign_pair d ∅ {i}]
          simp [(hne_single_empty i).symm]
      rw [hcross1, mul_zero, add_zero]
      rw [← Finset.mul_sum, hsum_sign_pair d ∅ Finset.univ]
      simp only [hne_univ_empty.symm, ↓reduceIte, mul_zero, sub_zero]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hcross2 : ∑ i : Fin d, ∑ x : Fin d → Bool, w i *
            ((∏ k ∈ ({i} : Finset (Fin d)), bitSign (x k)) *
             (∏ k ∈ (Finset.univ : Finset (Fin d)), bitSign (x k))) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [← Finset.mul_sum, hsum_sign_pair d {i} Finset.univ]
          simp [(hne_univ_single i).symm]
      rw [hcross2, mul_zero, sub_zero]
      simp only [↓reduceIte]
      ring
    rw [hsum_sq]
    have h2 : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * (w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1))
        = ((2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d) * (w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1) := by ring
      _ = w₀ ^ 2 + ∑ i : Fin d, w i ^ 2 + 1 := by rw [h2, one_mul]
  · -- (d) Directed n-node unit chain: exact distance t ↔ v.val ≤ t
    intro n hn w
    have hchain : ∀ (t : ℕ) (v : Fin n),
        bfDist w ⟨0, by omega⟩ t v = if v.val ≤ t then ((v.val : ℕ) : WithTop ℝ) else ⊤ := by
      intro t
      induction t with
      | zero =>
        intro v
        unfold bfDist
        simp only [Function.iterate_zero, id_eq]
        by_cases hv : v.val = 0
        · have heq : v = ⟨0, by omega⟩ := Fin.ext hv
          simp [heq, hv]
        · have hne : v ≠ ⟨0, by omega⟩ := fun h => hv (by simp [h])
          have hnot : ¬ v.val ≤ 0 := by omega
          simp [hne, hnot]
      | succ t ih =>
        intro v
        unfold bfDist
        rw [Function.iterate_succ_apply']
        unfold bfStep
        change (Finset.univ.inf fun u : Fin n => bfDist w ⟨0, by omega⟩ t u + w u v) = _
        by_cases hv : v.val ≤ t + 1
        · simp only [hv, ↓reduceIte]
          apply le_antisymm
          · by_cases hvt : v.val ≤ t
            · calc (Finset.univ.inf fun u : Fin n => bfDist w ⟨0, by omega⟩ t u + w u v)
                  ≤ bfDist w ⟨0, by omega⟩ t v + w v v := Finset.inf_le (Finset.mem_univ v)
                _ = ((v.val : ℕ) : WithTop ℝ) := by rw [ih v]; simp [hvt, w]
            · have hv_eq : v.val = t + 1 := by omega
              let prev : Fin n := ⟨t, by omega⟩
              calc (Finset.univ.inf fun u : Fin n => bfDist w ⟨0, by omega⟩ t u + w u v)
                  ≤ bfDist w ⟨0, by omega⟩ t prev + w prev v := Finset.inf_le (Finset.mem_univ prev)
                _ = ((t : ℕ) : WithTop ℝ) + 1 := by
                    rw [ih prev]
                    have hne : prev ≠ v := fun h => by have := congr_arg Fin.val h; simp [prev] at this; omega
                    simp [prev, hne, hv_eq, w]
                _ = ((v.val : ℕ) : WithTop ℝ) := by
                    rw [hv_eq]; norm_cast
          · refine Finset.le_inf fun u _ => ?_
            rw [ih u]
            by_cases huv : u = v
            · subst huv
              by_cases hu : u.val ≤ t <;> simp [hu, w]
            · by_cases hadj : u.val + 1 = v.val
              · have hu : u.val ≤ t := by omega
                simp only [hu, ↓reduceIte, w, huv, hadj]
                have hcoe : ((u.val : ℕ) : WithTop ℝ) + 1 = ((v.val : ℕ) : WithTop ℝ) := by
                  rw [← hadj]; norm_cast
                exact le_of_eq hcoe.symm
              · simp [w, huv, hadj]
        · simp only [hv, ↓reduceIte]
          apply top_unique
          refine Finset.le_inf fun u _ => ?_
          rw [ih u]
          by_cases huv : u = v
          · subst huv
            have : ¬ u.val ≤ t := by omega
            simp [this]
          · by_cases hadj : u.val + 1 = v.val
            · have : ¬ u.val ≤ t := by omega
              simp [this]
            · simp [w, huv, hadj]
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [hchain t ⟨n - 1, by omega⟩]
      have : ¬ n - 1 ≤ t := by omega
      simp [this]
    · rw [hchain (n - 1) ⟨n - 1, by omega⟩]
      simp

/-! ### Part 4: Adaptive Computation Time (ACT) Early-Exit Compute Tradeoff -/

def actAvgCompute (q tE tH : ℝ) : ℝ := (1 - q) * tE + q * tH

theorem adaptive_depth_halting_compute_tradeoff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q tE tH L ε : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (htE0 : 0 < tE) (htEH : tE < tH)
    (hL0 : 0 ≤ L) (hL1 : L < 1) :
    -- (a) Exact average compute savings & savings ratio vs worst-case fixed depth tH
    tH - actAvgCompute q tE tH = (tH - tE) * (1 - q) ∧
    actAvgCompute q tE tH < tH ∧
    1 - actAvgCompute q tE tH / tH = (1 - q) * (1 - tE / tH) ∧
    0 < 1 - actAvgCompute q tE tH / tH ∧
    1 - actAvgCompute q tE tH / tH < 1 ∧
    -- (b) Residual early-exit stopping guarantee for any L-contractive DEQ
    (∀ (f : E → E) (zStar z₀ : E) (t : ℕ),
      (∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) →
      f zStar = zStar →
      ‖f^[t + 1] z₀ - f^[t] z₀‖ ≤ (1 - L) * ε →
      ‖f^[t] z₀ - zStar‖ ≤ ε) := by
  have htH0 : 0 < tH := lt_trans htE0 htEH
  have h1mq : 0 < 1 - q := by linarith
  have h1mL : 0 < 1 - L := by linarith
  refine ⟨by unfold actAvgCompute; ring,
    by unfold actAvgCompute; nlinarith,
    by unfold actAvgCompute; field_simp [htH0.ne']; ring,
    ?_, ?_, ?_⟩
  · have : 1 - actAvgCompute q tE tH / tH = (1 - q) * (1 - tE / tH) := by
      unfold actAvgCompute; field_simp [htH0.ne']; ring
    rw [this]
    exact mul_pos h1mq (by rw [sub_pos, div_lt_one htH0]; exact htEH)
  · have : 1 - actAvgCompute q tE tH / tH = (1 - q) * (1 - tE / tH) := by
      unfold actAvgCompute; field_simp [htH0.ne']; ring
    rw [this]
    have h1 : 1 - q < 1 := by linarith
    have h2 : 1 - tE / tH < 1 := by have : 0 < tE / tH := div_pos htE0 htH0; linarith
    have h2nn : 0 ≤ 1 - tE / tH := by rw [sub_nonneg, div_le_one htH0]; exact htEH.le
    nlinarith
  · intro f zStar z₀ t hLip hfix hstop
    have htri : ‖f^[t] z₀ - zStar‖ ≤ ‖f^[t + 1] z₀ - f^[t] z₀‖ + L * ‖f^[t] z₀ - zStar‖ := by
      calc ‖f^[t] z₀ - zStar‖
          = ‖(f^[t] z₀ - f^[t + 1] z₀) + (f (f^[t] z₀) - f zStar)‖ := by
              rw [Function.iterate_succ_apply', hfix]; abel_nf
        _ ≤ ‖f^[t] z₀ - f^[t + 1] z₀‖ + ‖f (f^[t] z₀) - f zStar‖ := norm_add_le _ _
        _ = ‖f^[t + 1] z₀ - f^[t] z₀‖ + ‖f (f^[t] z₀) - f zStar‖ := by rw [norm_sub_rev]
        _ ≤ ‖f^[t + 1] z₀ - f^[t] z₀‖ + L * ‖f^[t] z₀ - zStar‖ := by linarith [hLip (f^[t] z₀) zStar]
    nlinarith

/-! ### Part 5: Concrete Numerical Witnesses -/

theorem looped_deq_cot_a39_witness :
    -- (1) Scalar DEQ f(z) = (1/2) z residual certificate sharpness at z₀ = 4
    (|(1 / 2 : ℝ) * 4 - 4| / (1 - 1 / 2) = |(4 : ℝ) - 0|) ∧
    -- (2) 2×2 DEQ adjoint pairing: J = diag(1/2, -1/3), g = (1, 1), b = (1, 2), dz = (2, 3/2), lam* = (2, 3/4)
    (let J : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (if i = 0 then 1 / 2 else -1 / 3) else 0
     let g : Fin 2 → ℝ := ![1, 1]
     let b : Fin 2 → ℝ := ![1, 2]
     let dz : Fin 2 → ℝ := ![2, 3 / 2]
     let lam : Fin 2 → ℝ := ![2, 3 / 4]
     (∀ i, dz i - ∑ j, J i j * dz j = b i) ∧
     (∀ i, lam i = (∑ j, J j i * lam j) + g i) ∧
     (∑ i, g i * dz i = 7 / 2 ∧ ∑ i, lam i * b i = 7 / 2)) ∧
    -- (3) Looped linear solver A = diag(1, 3): η* = 1/2 attains optimal rate ρ* = 1/2
    (max |(1 : ℝ) - (1 / 2) * 1| |(1 : ℝ) - (1 / 2) * 3| = 1 / 2) ∧
    -- (4) Chebyshev t = 3 loops: degree 8 & cos(8 θ)
    ((chebPoly 3).natDegree = 8 ∧ ∀ θ : ℝ, chebLoop 3 (Real.cos θ) = Real.cos (8 * θ)) ∧
    -- (5) d = 8 parity CoT scratchpad (width 4, exact loss 0) vs every affine predictor (loss ≥ 1)
    ((∀ x : Fin 8 → Bool, scratchpadParity x = paritySign x) ∧
     (∀ (w₀ : ℝ) (w : Fin 8 → ℝ),
       1 ≤ (2 : ℝ)⁻¹ ^ 8 * ∑ x : Fin 8 → Bool,
         (w₀ + ∑ i : Fin 8, w i * bitSign (x i) - paritySign x) ^ 2)) ∧
    -- (6) 4-node directed chain: t = 2 fails (⊤), t = 3 exact (3)
    (let w : Fin 4 → Fin 4 → WithTop ℝ := fun u v =>
       if u = v then 0 else if u.val + 1 = v.val then (1 : WithTop ℝ) else ⊤
     bfDist w 0 2 3 = ⊤ ∧ bfDist w 0 3 3 = (3 : WithTop ℝ)) ∧
    -- (7) ACT q = 1/5, tE = 2, tH = 10: avg 18/5, saved 32/5, savings ratio 64%
    (actAvgCompute (1 / 5) 2 10 = 18 / 5 ∧
      10 - actAvgCompute (1 / 5) 2 10 = 32 / 5 ∧
      1 - actAvgCompute (1 / 5) 2 10 / 10 = 16 / 25) := by
  have hcot := cot_scratchpad_parity_and_bellman_ford
  have hcheb := looped_transformer_linear_solver_and_chebyshev_depth
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ⟨by simp, by simp⟩ ![1, 3] ![1, 1] ![0, 0] 1 3 (1 / 2)
    (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    (by norm_num) (by norm_num)
  refine ⟨by norm_num, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨fun i => by fin_cases i <;> simp <;> norm_num,
      fun i => by fin_cases i <;> simp <;> norm_num,
      by simp [Fin.sum_univ_two]; norm_num,
      by simp [Fin.sum_univ_two]; norm_num⟩
  · refine ⟨by simpa using (hcheb.2.2.2.2.2.2.2.2 3).1, fun θ => ?_⟩
    convert hcheb.2.2.2.2.2.2.2.1 3 θ using 2
    norm_num
  · refine ⟨hcot.1 8, fun w₀ w => ?_⟩
    rw [hcot.2.1 8 (by omega) w₀ w]
    have hs : 0 ≤ ∑ i : Fin 8, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg w₀]
  · dsimp only
    have hc := hcot.2.2.2 4 (by omega)
    exact ⟨hc.1 2 (by omega), by simpa using hc.2⟩
  · exact ⟨by unfold actAvgCompute; norm_num,
      by unfold actAvgCompute; norm_num,
      by unfold actAvgCompute; norm_num⟩

end TheoryLab.NNSubRiemannian.A39
