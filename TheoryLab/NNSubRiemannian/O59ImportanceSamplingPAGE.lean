import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O49NonQuadraticCriticalBatch
import TheoryLab.NNSubRiemannian.O56ImportanceSamplingSVRG

/-!
# O59 (`O-4` | `O56 × O49`):
# Optimal Importance-Sampling `PAGE` (`O(n + √n L̄ / ε)` Non-Convex Stationary &
# Single-Loop `μ`-PL Linear Convergence, `n^{1/6}` Separation vs. `SVRG`, and `q = 0` Necessity)

Closes the optimal variance-reduction gap in `FRAMEWORK.md` **`O-4`**, upgrading `O56`'s
restarted `SVRG` (`O(n + n^{2/3} L̄ / ε)` and `O((n + n^{2/3} κ̄) log(1/ε))`) to **importance-
weighted `PAGE`** (ProbAbilistic Gradient Estimator, Li–Bao–Zhang–Richtárik ICML 2021) on any
real inner product space `E` and any finite sum `f(x) = (1/n) ∑_{i<n} f_i(x)`:

1. **Weighted i.i.d. Mini-Batch Expectations (`batchExpect`)**:
   - Exact finite product-law expectation over all `n^b` batches `S : Fin b → Fin n` drawn from
     `p^⊗b` (`IsProbVec p`), zero measure-theory overhead.
   - `batchExpect_coord`, `batchExpect_pair_inner` (basis-free, valid in any infinite-dimensional
     inner product space `E`), `batchExpect_centered_inner_zero`, and exact `1/b` variance law
     `batchExpect_batchMean_norm_sq`.

2. **Importance-Weighted `PAGE` Estimator & Exact One-Step Recursion**:
   - State `(x_t, g_t) ∈ E × E`, `x_{t+1} = x_t - η • g_t`; with probability `q ∈ (0, 1]` refresh
     `g_{t+1} = ∇f(x_{t+1})`, and with probability `1 - q` take the recursive importance-weighted
     mini-batch SARAH update `g_t + (1/b) ∑_{j<b} (n p_{S_j})⁻¹ • (∇f_{S_j}(x_{t+1}) - ∇f_{S_j}(x_t))`.
   - `page_descent_lemma` (Li et al. Lemma 2), `pageUpdate_error_var_exact` & `page_step_error_var_le`
     (`≤ (1 - q) ‖g - ∇f(x)‖² + ((1 - q)/b) L_eff² ‖x' - x‖²`), reusing `O56.leffSq` and
     `O56.importance_estimator_unbiased`.

3. **Optimal Non-Convex Stationary Convergence & Oracle Complexity**:
   - Exact recursion `pageSumExpect` / `pageIterExpect` over all `(1 + n^b)^T` stochastic paths.
   - `page_nonconvex_stationary_rate`: for ALL `n, b, T ≥ 1`, `0 < q ≤ 1`,
     `0 < η ≤ 1 / (L_f + √((1 - q)/(q b)) L_eff)` (no `L_f ≤ L_eff` needed!):
     `𝔼[(1/T) ∑_{t<T} ‖∇f(x_t)‖²] ≤ 2 (f(x₀) - f_*) / (η T)`.
   - `page_optimal_oracle_complexity`: setting `b = ⌈√n⌉`, `q = b / (n + b)` yields constant step
     size `η ≥ 1 / (L_f + L_eff)` and total expected component gradients
     `≤ n + 3 (√n + 1) (2 (L_f + L_eff) Δ₀ / ε + 1) = O(n + √n L̄ Δ₀ / ε)` under `p* = L_i / ∑ L_j`.

4. **Single-Loop Non-Convex `μ`-PL Linear Convergence (NO Restarts!) & `q = 1` GD Reduction**:
   - `page_nonconvex_pl_global_linear_conv`: for ALL `T : ℕ` (no convexity, no `σ² = 0`, no
     restarts!), with `η ≤ 1 / (L_f + √(2(1-q)/(qb)) L_eff)` and `ρ = max (1 - η μ) (1 - q/2) < 1`:
     `𝔼[f(x_T) - f_*] ≤ ρ^T (f(x₀) - f_*) → 0`.
   - `page_pl_optimal_oracle_complexity`: explicit `O((n + √n κ_eff) log(Δ₀/ε))` gradient bound
     at `b = ⌈√n⌉`, `q = b / (n + b)`, `η = 1 / (L_f + √2 L_eff)`.
   - `page_q_one_eq_gd`: exact reduction to deterministic gradient descent at `q = 1`.

5. **Strict Separations & `q = 0` Necessity Counterexample**:
   - `page_optimal_importance_vs_uniform`: `p* = L_i / ∑ L_j` strictly enlarges `pageOptEta` and
     `pagePLEta` over uniform sampling whenever `L` is non-constant.
   - `page_vs_svrg_complexity_separation`: exact `n^{1/6}` speedup factor (`n^{2/3} κ / (√n κ)`),
     unbounded as `n → ∞`.
   - `page_q_zero_nonconv_counterexample`: on the 1D strongly convex quadratic `f(x) = x²/2`
     (`f₀(x) = x², f₁(x) = 0`), setting `q = 0` with exact init `g₀ = ∇f(x₀)` gives
     `𝔼[(g_t - x_t)²] ≥ η² x₀² > 0` for all `t ≥ 1` and proves `¬ Tendsto (fun t => 𝔼[f(x_t)]) → 0`
     for ALL `η > 0, x₀ ≠ 0`.

6. **Concrete Witnesses (`o59_importance_page_witness`)**:
   - Reuses `O56`'s non-convex, non-interpolated (`σ² = 1 > 0`!), unequal-smoothness (`L = ![27, 3]`)
     objective: single-loop `IS-PAGE` at `b = 1, q = 1/2, η = 1/37` gives `𝔼[f(x_T)] ≤ (994/999)^T f(x₀) → 0`
     (vs. `q = 1` GD `η = 1/15, ρ = 80/81`), strictly beats uniform `IS-PAGE` step size, plus
     `n = 10⁶` (`b = 1000`) exact `10×` `PAGE`-vs-`SVRG` separation and `q = 0` failure at `x₀ = 1`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian.O49NonQuadCritBatch
open TheoryLab.NNSubRiemannian.O56ImportanceSVRG

namespace TheoryLab.NNSubRiemannian.O59ImportancePAGE

/-! ### 1. Weighted i.i.d. Mini-Batch Expectations (`batchExpect`) -/

/-- Product probability weight of an ordered mini-batch `S : Fin b → Fin n` under `p`. -/
def batchWeight {n b : ℕ} (p : Fin n → ℝ) (S : Fin b → Fin n) : ℝ :=
  ∏ j : Fin b, p (S j)

/-- Exact expectation over all `n^b` i.i.d. mini-batches drawn from `p^⊗b`. -/
def batchExpect {n b : ℕ} (p : Fin n → ℝ) (φ : (Fin b → Fin n) → ℝ) : ℝ :=
  ∑ S : Fin b → Fin n, batchWeight p S * φ S

/-- Mini-batch average of vector values indexed by `S : Fin b → Fin n`. -/
noncomputable def batchMean {E : Type*} [AddCommMonoid E] [Module ℝ E] {n b : ℕ}
    (v : Fin n → E) (S : Fin b → Fin n) : E :=
  (b : ℝ)⁻¹ • ∑ j : Fin b, v (S j)

lemma batchWeight_nonneg {n b : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (S : Fin b → Fin n) : 0 ≤ batchWeight p S :=
  Finset.prod_nonneg fun j _ => hp (S j)

lemma sum_batchWeight_eq_one {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) :
    ∑ S : Fin b → Fin n, batchWeight p S = 1 := by
  unfold batchWeight
  rw [← Fintype.prod_sum (fun (_ : Fin b) (i : Fin n) => p i)]
  simp [hp.2]

lemma batchExpect_const {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (c : ℝ) :
    batchExpect (b := b) p (fun _ => c) = c := by
  unfold batchExpect
  rw [← Finset.sum_mul, sum_batchWeight_eq_one hp, one_mul]

lemma batchExpect_mono {n b : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {φ₁ φ₂ : (Fin b → Fin n) → ℝ} (h : ∀ S, φ₁ S ≤ φ₂ S) :
    batchExpect p φ₁ ≤ batchExpect p φ₂ :=
  Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (batchWeight_nonneg hp S)

lemma batchExpect_add {n b : ℕ} (p : Fin n → ℝ) (φ₁ φ₂ : (Fin b → Fin n) → ℝ) :
    batchExpect p (fun S => φ₁ S + φ₂ S) = batchExpect p φ₁ + batchExpect p φ₂ := by
  unfold batchExpect; simp only [mul_add, Finset.sum_add_distrib]

lemma batchExpect_sub {n b : ℕ} (p : Fin n → ℝ) (φ₁ φ₂ : (Fin b → Fin n) → ℝ) :
    batchExpect p (fun S => φ₁ S - φ₂ S) = batchExpect p φ₁ - batchExpect p φ₂ := by
  unfold batchExpect; simp only [mul_sub, Finset.sum_sub_distrib]

lemma batchExpect_const_mul {n b : ℕ} (p : Fin n → ℝ) (c : ℝ)
    (φ : (Fin b → Fin n) → ℝ) :
    batchExpect p (fun S => c * φ S) = c * batchExpect p φ := by
  unfold batchExpect; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

lemma batchExpect_sum {n b : ℕ} {ι : Type*} (s : Finset ι) (p : Fin n → ℝ)
    (φ : ι → (Fin b → Fin n) → ℝ) :
    batchExpect p (fun S => ∑ r ∈ s, φ r S) = ∑ r ∈ s, batchExpect p (φ r) := by
  unfold batchExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Single-coordinate marginal identity for i.i.d. mini-batches. -/
lemma batchExpect_coord {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (j : Fin b) (ψ : Fin n → ℝ) :
    batchExpect p (fun S : Fin b → Fin n => ψ (S j)) = wExpect p ψ := by
  have hterm : ∀ S : Fin b → Fin n,
      batchWeight p S * ψ (S j) =
        ∏ k : Fin b, (if k = j then p (S k) * ψ (S k) else p (S k)) := fun S => by
    unfold batchWeight
    calc (∏ k : Fin b, p (S k)) * ψ (S j)
        = (∏ k ∈ Finset.univ.erase j, p (S k)) * p (S j) * ψ (S j) := by
            rw [← Finset.prod_erase_mul Finset.univ (fun k => p (S k)) (Finset.mem_univ j)]
      _ = (∏ k ∈ Finset.univ.erase j, p (S k)) * (p (S j) * ψ (S j)) := by ring
      _ = (∏ k ∈ Finset.univ.erase j, (if k = j then p (S k) * ψ (S k) else p (S k))) *
            (if j = j then p (S j) * ψ (S j) else p (S j)) := by
            rw [if_pos rfl]
            congr 1
            exact Finset.prod_congr rfl fun k hk => (if_neg (Finset.ne_of_mem_erase hk)).symm
      _ = ∏ k : Fin b, (if k = j then p (S k) * ψ (S k) else p (S k)) :=
            Finset.prod_erase_mul Finset.univ
              (fun k => if k = j then p (S k) * ψ (S k) else p (S k)) (Finset.mem_univ j)
  unfold batchExpect
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : Fin b) (i : Fin n) => if k = j then p i * ψ i else p i)]
  have hfac : ∀ k : Fin b,
      (∑ i : Fin n, if k = j then p i * ψ i else p i) =
        if k = j then wExpect p ψ else 1 := fun k => by
    by_cases hkj : k = j
    · simp [hkj, wExpect]
    · simp [hkj, hp.2]
  simp_rw [hfac]
  simp [Finset.prod_ite_eq']

/-- Off-diagonal inner-product cancellation for centered i.i.d. draws in ANY real inner product
space `E` (basis-free via `Fin.insertNth` coordinate splitting). -/
lemma batchExpect_pair_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) {u : Fin n → E}
    (hu : wExpectVec p u = 0) {j k : Fin b} (hjk : j ≠ k) :
    batchExpect p (fun S : Fin b → Fin n => inner ℝ (u (S j)) (u (S k))) = 0 := by
  cases b with
  | zero => exact Fin.elim0 j
  | succ m =>
      let e : Fin n × (Fin m → Fin n) ≃ (Fin (m + 1) → Fin n) :=
        { toFun := fun q => Fin.insertNth k q.1 q.2
          invFun := fun S => (S k, fun r => S (k.succAbove r))
          left_inv := fun q => by
            ext
            · simp [Fin.insertNth_apply_same]
            · simp [Fin.insertNth_apply_succAbove]
          right_inv := fun S => by
            ext l
            by_cases hlk : l = k
            · subst hlk; simp [Fin.insertNth_apply_same]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlk
              simp [Fin.insertNth_apply_succAbove] }
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      have hwt : ∀ (a : Fin n) (T : Fin m → Fin n),
          batchWeight p (e (a, T)) = p a * batchWeight p T := fun a T => by
        unfold batchWeight
        rw [Fin.prod_univ_succAbove _ k]
        simp [e, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      unfold batchExpect
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp_rw [hwt]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun T _ => ?_
      have hval : ∀ a : Fin n,
          p a * batchWeight p T * inner ℝ (u (e (a, T) j)) (u (e (a, T) k)) =
            batchWeight p T * (p a * inner ℝ (u (T r)) (u a)) := fun a => by
        have ej : e (a, T) j = T r := by
          rw [← hr]; simp [e, Fin.insertNth_apply_succAbove]
        have ek : e (a, T) k = a := by simp [e, Fin.insertNth_apply_same]
        rw [ej, ek]; ring
      simp_rw [hval]
      rw [← Finset.mul_sum]
      have hinner : ∑ a : Fin n, p a * inner ℝ (u (T r)) (u a) = 0 := by
        calc ∑ a : Fin n, p a * inner ℝ (u (T r)) (u a)
            = ∑ a : Fin n, inner ℝ (u (T r)) (p a • u a) :=
                Finset.sum_congr rfl fun a _ => (real_inner_smul_right _ _ _).symm
          _ = inner ℝ (u (T r)) (∑ a : Fin n, p a • u a) := (inner_sum _ _ _).symm
          _ = inner ℝ (u (T r)) (wExpectVec p u) := rfl
          _ = 0 := by rw [hu, inner_zero_right]
      rw [hinner, mul_zero]

/-- Exact `1/b` variance law for centered i.i.d. mini-batches drawn from `p^⊗b`. -/
lemma batchExpect_batchMean_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    {u : Fin n → E} (hu : wExpectVec p u = 0) :
    batchExpect (b := b) p (fun S => ‖batchMean u S‖ ^ 2) =
      (b : ℝ)⁻¹ * wExpect p (fun i => ‖u i‖ ^ 2) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hexp : ∀ S : Fin b → Fin n,
      ‖batchMean u S‖ ^ 2 =
        ((b : ℝ)⁻¹) ^ 2 * ∑ j : Fin b, ∑ k : Fin b, inner ℝ (u (S j)) (u (S k)) := fun S => by
    unfold batchMean
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun j _ => inner_sum _ _ _
  calc batchExpect (b := b) p (fun S => ‖batchMean u S‖ ^ 2)
      = ((b : ℝ)⁻¹) ^ 2 *
          batchExpect (b := b) p (fun S => ∑ j : Fin b, ∑ k : Fin b, inner ℝ (u (S j)) (u (S k))) := by
          rw [← batchExpect_const_mul]
          unfold batchExpect
          exact Finset.sum_congr rfl fun S _ => by dsimp only; rw [hexp S]
    _ = ((b : ℝ)⁻¹) ^ 2 *
          ∑ j : Fin b, ∑ k : Fin b,
            batchExpect (b := b) p (fun S => inner ℝ (u (S j)) (u (S k))) := by
          congr 1
          rw [batchExpect_sum]
          exact Finset.sum_congr rfl fun j _ => batchExpect_sum _ _ _
    _ = ((b : ℝ)⁻¹) ^ 2 *
          ∑ j : Fin b, wExpect p (fun i => ‖u i‖ ^ 2) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · simpa only [real_inner_self_eq_norm_sq] using
              batchExpect_coord hp j (fun i => ‖u i‖ ^ 2)
          · intro k _ hkj
            exact batchExpect_pair_inner hp hu hkj.symm
          · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * wExpect p (fun i => ‖u i‖ ^ 2)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (b : ℝ)⁻¹ * wExpect p (fun i => ‖u i‖ ^ 2) := by field_simp [hb_pos.ne']

/-- Zero cross-term identity for centered i.i.d. mini-batches against any fixed vector `c`. -/
lemma batchExpect_centered_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) {u : Fin n → E}
    (hu : wExpectVec p u = 0) (c : E) :
    batchExpect (b := b) p (fun S => inner ℝ c (batchMean u S)) = 0 := by
  have hexp : ∀ S : Fin b → Fin n,
      inner ℝ c (batchMean u S) = (b : ℝ)⁻¹ * ∑ j : Fin b, inner ℝ c (u (S j)) := fun S => by
    unfold batchMean
    rw [real_inner_smul_right, inner_sum]
  calc batchExpect (b := b) p (fun S => inner ℝ c (batchMean u S))
      = (b : ℝ)⁻¹ * batchExpect (b := b) p (fun S => ∑ j : Fin b, inner ℝ c (u (S j))) := by
          rw [← batchExpect_const_mul]
          unfold batchExpect
          exact Finset.sum_congr rfl fun S _ => by dsimp only; rw [hexp S]
    _ = (b : ℝ)⁻¹ * ∑ j : Fin b, batchExpect (b := b) p (fun S => inner ℝ c (u (S j))) := by
          congr 1; exact batchExpect_sum _ _ _
    _ = (b : ℝ)⁻¹ * ∑ _j : Fin b, wExpect p (fun i => inner ℝ c (u i)) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => batchExpect_coord hp j (fun i => inner ℝ c (u i))
    _ = 0 := by
          have h0 : wExpect p (fun i => inner ℝ c (u i)) = 0 := by
            have := wExpect_inner_right p u c
            rw [hu, inner_zero_left] at this
            simpa only [real_inner_comm] using this
          simp [h0]

/-! ### 2. Importance-Weighted `PAGE` Estimator, Descent & One-Step Variance Recursion -/

section PAGETheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Importance-weighted component gradient difference `(n p_i)⁻¹ • (∇f_i(x') - ∇f_i(x))`. -/
noncomputable def pageDiff {n : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (x x' : E) (i : Fin n) : E :=
  ((n : ℝ) * p i)⁻¹ • (grad i x' - grad i x)

/-- Recursive mini-batch `IS-PAGE` gradient update (when not refreshing). -/
noncomputable def pageUpdate {n b : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (x x' g : E) (S : Fin b → Fin n) : E :=
  g + batchMean (pageDiff p grad x x') S

/-- Exact one-step `IS-PAGE` expectation operator on state `(x, g) ∈ E × E`. -/
noncomputable def pageStepExpect {n : ℕ} (b : ℕ) (q : ℝ) (p : Fin n → ℝ)
    (grad : Fin n → E → E) (η : ℝ) (φ : E × E → ℝ) (s : E × E) : ℝ :=
  let x' := s.1 - η • s.2
  q * φ (x', empMean (fun i => grad i x')) +
    (1 - q) * batchExpect (b := b) p (fun S => φ (x', pageUpdate p grad s.1 x' s.2 S))

/-- Exact `T`-step iterate expectation `𝔼[φ(x_T, g_T)]` over all `(1 + n^b)^T` trajectories. -/
noncomputable def pageIterExpect {n : ℕ} (b : ℕ) (q : ℝ) (p : Fin n → ℝ)
    (grad : Fin n → E → E) (η : ℝ) : ℕ → (E × E → ℝ) → E × E → ℝ
  | 0, φ, s => φ s
  | T + 1, φ, s => pageStepExpect b q p grad η (pageIterExpect b q p grad η T φ) s

/-- Exact `T`-step cumulative expectation `𝔼[∑_{t=0}^{T-1} φ(x_t, g_t)]`. -/
noncomputable def pageSumExpect {n : ℕ} (b : ℕ) (q : ℝ) (p : Fin n → ℝ)
    (grad : Fin n → E → E) (η : ℝ) : ℕ → (E × E → ℝ) → E × E → ℝ
  | 0, _, _ => 0
  | T + 1, φ, s => φ s + pageStepExpect b q p grad η (pageSumExpect b q p grad η T φ) s

lemma pageStepExpect_mono {n b : ℕ} {q : ℝ} {p : Fin n → ℝ} (grad : Fin n → E → E) (η : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : ∀ i, 0 ≤ p i)
    {φ₁ φ₂ : E × E → ℝ} (h : ∀ s, φ₁ s ≤ φ₂ s) (s : E × E) :
    pageStepExpect b q p grad η φ₁ s ≤ pageStepExpect b q p grad η φ₂ s := by
  unfold pageStepExpect
  have h1 : q * φ₁ (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) ≤
      q * φ₂ (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) :=
    mul_le_mul_of_nonneg_left (h _) hq0
  have h2 : (1 - q) * batchExpect (b := b) p
        (fun S => φ₁ (s.1 - η • s.2, pageUpdate p grad s.1 (s.1 - η • s.2) s.2 S)) ≤
      (1 - q) * batchExpect (b := b) p
        (fun S => φ₂ (s.1 - η • s.2, pageUpdate p grad s.1 (s.1 - η • s.2) s.2 S)) :=
    mul_le_mul_of_nonneg_left (batchExpect_mono hp fun S => h _) (sub_nonneg.mpr hq1)
  linarith

lemma pageStepExpect_add {n b : ℕ} (q : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E) (η : ℝ)
    (φ₁ φ₂ : E × E → ℝ) (s : E × E) :
    pageStepExpect b q p grad η (fun z => φ₁ z + φ₂ z) s =
      pageStepExpect b q p grad η φ₁ s + pageStepExpect b q p grad η φ₂ s := by
  unfold pageStepExpect; dsimp only; rw [batchExpect_add]; ring

lemma pageStepExpect_const_mul {n b : ℕ} (q : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E) (η : ℝ)
    (c : ℝ) (φ : E × E → ℝ) (s : E × E) :
    pageStepExpect b q p grad η (fun z => c * φ z) s =
      c * pageStepExpect b q p grad η φ s := by
  unfold pageStepExpect; dsimp only; rw [batchExpect_const_mul]; ring

lemma pageStepExpect_fst {n b : ℕ} (q : ℝ) {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (η : ℝ) (ψ : E → ℝ) (s : E × E) :
    pageStepExpect b q p grad η (fun z => ψ z.1) s = ψ (s.1 - η • s.2) := by
  unfold pageStepExpect; dsimp only
  rw [batchExpect_const (b := b) hp]
  ring

lemma pageIterExpect_mono {n b : ℕ} {q : ℝ} {p : Fin n → ℝ} (grad : Fin n → E → E) (η : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : ∀ i, 0 ≤ p i)
    {φ₁ φ₂ : E × E → ℝ} (h : ∀ s, φ₁ s ≤ φ₂ s) :
    ∀ T s, pageIterExpect b q p grad η T φ₁ s ≤ pageIterExpect b q p grad η T φ₂ s
  | 0, s => h s
  | T + 1, s => pageStepExpect_mono grad η hq0 hq1 hp (pageIterExpect_mono grad η hq0 hq1 hp h T) s

lemma pageIterExpect_nonneg {n b : ℕ} {q : ℝ} {p : Fin n → ℝ} (grad : Fin n → E → E) (η : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp : ∀ i, 0 ≤ p i)
    {φ : E × E → ℝ} (h : ∀ s, 0 ≤ φ s) :
    ∀ T s, 0 ≤ pageIterExpect b q p grad η T φ s
  | 0, s => h s
  | T + 1, s => by
      have ih := pageIterExpect_nonneg (b := b) grad η hq0 hq1 hp h T
      unfold pageIterExpect pageStepExpect; dsimp only
      have h1 : 0 ≤ q * pageIterExpect b q p grad η T φ
          (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) :=
        mul_nonneg hq0 (ih _)
      have h2 : 0 ≤ (1 - q) * batchExpect (b := b) p
          (fun S => pageIterExpect b q p grad η T φ
            (s.1 - η • s.2, pageUpdate p grad s.1 (s.1 - η • s.2) s.2 S)) :=
        mul_nonneg (sub_nonneg.mpr hq1)
          (Finset.sum_nonneg fun S _ => mul_nonneg (batchWeight_nonneg hp S) (ih _))
      linarith

lemma pageIterExpect_step_comp {n b : ℕ} (q : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E) (η : ℝ)
    (φ : E × E → ℝ) :
    ∀ T s, pageIterExpect b q p grad η T (pageStepExpect b q p grad η φ) s =
      pageIterExpect b q p grad η (T + 1) φ s
  | 0, _ => rfl
  | T + 1, s => by
      simp only [pageIterExpect]
      congr 1; funext s'
      exact pageIterExpect_step_comp q p grad η φ T s'

lemma pageIterExpect_add {n b : ℕ} (q : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E) (η : ℝ)
    (φ₁ φ₂ : E × E → ℝ) :
    ∀ T s, pageIterExpect b q p grad η T (fun z => φ₁ z + φ₂ z) s =
      pageIterExpect b q p grad η T φ₁ s + pageIterExpect b q p grad η T φ₂ s
  | 0, _ => rfl
  | T + 1, s => by
      simp only [pageIterExpect]
      have hfun : pageIterExpect b q p grad η T (fun z => φ₁ z + φ₂ z) =
          fun z => pageIterExpect b q p grad η T φ₁ z + pageIterExpect b q p grad η T φ₂ z :=
        funext fun z => pageIterExpect_add q p grad η φ₁ φ₂ T z
      rw [hfun, pageStepExpect_add]

lemma pageIterExpect_const_mul {n b : ℕ} (q : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E) (η : ℝ)
    (c : ℝ) (φ : E × E → ℝ) :
    ∀ T s, pageIterExpect b q p grad η T (fun z => c * φ z) s =
      c * pageIterExpect b q p grad η T φ s
  | 0, _ => rfl
  | T + 1, s => by
      simp only [pageIterExpect]
      have hfun : pageIterExpect b q p grad η T (fun z => c * φ z) =
          fun z => c * pageIterExpect b q p grad η T φ z :=
        funext fun z => pageIterExpect_const_mul q p grad η c φ T z
      rw [hfun, pageStepExpect_const_mul]

/-- Unbiasedness of `pageDiff` for the full gradient difference `∇f(x') - ∇f(x)`. -/
lemma pageDiff_unbiased {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (x x' : E) :
    wExpectVec p (pageDiff p grad x x') =
      empMean (fun i => grad i x') - empMean (fun i => grad i x) := by
  have h := importance_estimator_unbiased (fun i => (hp.1 i).ne') (fun i => grad i x' - grad i x)
  unfold pageDiff; rw [h]
  unfold empMean
  rw [← smul_sub, Finset.sum_sub_distrib]

/-- Variance bound for `pageDiff` in terms of `O56.leffSq`. -/
lemma pageDiff_var_le {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (L : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i)) (x x' : E) :
    wExpect p (fun i => ‖pageDiff p grad x x' i -
        (empMean (fun j => grad j x') - empMean (fun j => grad j x))‖ ^ 2) ≤
      leffSq n p L * ‖x' - x‖ ^ 2 := by
  have hmean := pageDiff_unbiased hp grad x x'
  rw [← hmean, wExpect_var_eq hp]
  have hdrop : wExpect p (fun i => ‖pageDiff p grad x x' i‖ ^ 2) -
        ‖wExpectVec p (pageDiff p grad x x')‖ ^ 2 ≤
      wExpect p (fun i => ‖pageDiff p grad x x' i‖ ^ 2) := by
    linarith [sq_nonneg ‖wExpectVec p (pageDiff p grad x x')‖]
  refine hdrop.trans ?_
  calc wExpect p (fun i => ‖pageDiff p grad x x' i‖ ^ 2)
      = ∑ i : Fin n, p i * (((n : ℝ) * p i)⁻¹ ^ 2 * ‖grad i x' - grad i x‖ ^ 2) := by
          unfold wExpect pageDiff
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          have hnn : 0 ≤ ((n : ℝ) * p i)⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hp.1 i).le)
          rw [norm_smul, Real.norm_of_nonneg hnn, mul_pow]
    _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ‖grad i x' - grad i x‖ ^ 2 / p i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpne : p i ≠ 0 := (hp.1 i).ne'
          field_simp [hpne]
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (L i ^ 2 * ‖x' - x‖ ^ 2) / p i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
          refine div_le_div_of_nonneg_right ?_ (hp.1 i).le
          have hl := hLip i x' x
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
          simpa only [mul_pow] using hsq
    _ = leffSq n p L * ‖x' - x‖ ^ 2 := by
          unfold leffSq
          rw [mul_assoc, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact error-variance recursion for the non-refresh `IS-PAGE` mini-batch update. -/
theorem pageUpdate_error_var_exact {n b : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    (grad : Fin n → E → E) (x x' g : E) :
    let μ := empMean (fun i => grad i x') - empMean (fun i => grad i x)
    batchExpect (b := b) p (fun S => ‖pageUpdate p grad x x' g S - empMean (fun i => grad i x')‖ ^ 2) =
      ‖g - empMean (fun i => grad i x)‖ ^ 2 +
        (b : ℝ)⁻¹ * wExpect p (fun i => ‖pageDiff p grad x x' i - μ‖ ^ 2) := by
  intro μ
  let e : E := g - empMean (fun i => grad i x)
  let u : Fin n → E := fun i => pageDiff p grad x x' i - μ
  have hu : wExpectVec p u = 0 := by
    unfold wExpectVec
    have hsub : ∑ i : Fin n, p i • (pageDiff p grad x x' i - μ) =
        wExpectVec p (pageDiff p grad x x') - (∑ i : Fin n, p i) • μ := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]; rfl
    rw [hsub, hp.2, one_smul, pageDiff_unbiased hp grad x x', sub_self]
  have hrew : ∀ S : Fin b → Fin n,
      pageUpdate p grad x x' g S - empMean (fun i => grad i x') = e + batchMean u S := fun S => by
    have hbm : batchMean u S = batchMean (pageDiff p grad x x') S - μ := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
      unfold batchMean
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ b μ, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
    rw [hbm]; unfold pageUpdate; dsimp only [e, μ]; abel
  calc batchExpect (b := b) p (fun S => ‖pageUpdate p grad x x' g S - empMean (fun i => grad i x')‖ ^ 2)
      = batchExpect (b := b) p (fun S => ‖e‖ ^ 2 + 2 * inner ℝ e (batchMean u S) +
          ‖batchMean u S‖ ^ 2) := by
          unfold batchExpect
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only; rw [hrew S, norm_add_sq_real]
    _ = ‖e‖ ^ 2 + 2 * batchExpect (b := b) p (fun S => inner ℝ e (batchMean u S)) +
          batchExpect (b := b) p (fun S => ‖batchMean u S‖ ^ 2) := by
          rw [batchExpect_add, batchExpect_add, batchExpect_const (b := b) hp,
            batchExpect_const_mul]
    _ = ‖e‖ ^ 2 + (b : ℝ)⁻¹ * wExpect p (fun i => ‖u i‖ ^ 2) := by
          rw [batchExpect_centered_inner_zero hp hu e, batchExpect_batchMean_norm_sq hp hb hu]
          ring

/-- **Deterministic `PAGE` Descent Lemma** (Li et al. 2021, Lemma 2): exact for ANY `L_f`-smooth
function, ANY step size `η > 0`, and ANY gradient proxy `g`. -/
lemma page_descent_lemma {f : E → ℝ} {gFull : E → E} {L_f fStar η : ℝ}
    (hSmooth : IsLSmooth L_f f gFull) (hη : 0 < η) (x g : E) :
    let x' := x - η • g
    f x' - fStar ≤ (f x - fStar) - (η / 2) * ‖gFull x‖ ^ 2 -
      (1 / (2 * η) - L_f / 2) * ‖x' - x‖ ^ 2 + (η / 2) * ‖g - gFull x‖ ^ 2 := by
  intro x'
  have hs := hSmooth x x'
  have hdx : x' - x = -(η • g) := by dsimp only [x']; abel
  have hnorm_dx : ‖x' - x‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hdx, norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
  have hpol : -inner ℝ (gFull x) g =
      -(1 / 2 : ℝ) * ‖gFull x‖ ^ 2 - (1 / 2 : ℝ) * ‖g‖ ^ 2 + (1 / 2 : ℝ) * ‖g - gFull x‖ ^ 2 := by
    have := norm_sub_sq_real g (gFull x)
    rw [real_inner_comm] at this
    linarith
  have hlin : inner ℝ (gFull x) (x' - x) = -η * inner ℝ (gFull x) g := by
    rw [hdx, inner_neg_right, real_inner_smul_right]; ring
  rw [hlin, hnorm_dx] at hs
  have hmul : (1 / (2 * η) - L_f / 2) * (η ^ 2 * ‖g‖ ^ 2) =
      (η / 2 - L_f * η ^ 2 / 2) * ‖g‖ ^ 2 := by
    field_simp [hη.ne']
  rw [hnorm_dx, hmul]
  nlinarith

/-- **One-Step `IS-PAGE` Variance Recursion** (Li et al. 2021, Lemma 3, importance-weighted). -/
lemma page_step_error_var_le {n b : ℕ} {q : ℝ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (grad : Fin n → E → E) (L : Fin n → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i)) (η : ℝ) (x g : E) :
    let x' := x - η • g
    pageStepExpect b q p grad η (fun s => ‖s.2 - empMean (fun i => grad i s.1)‖ ^ 2) (x, g) ≤
      (1 - q) * ‖g - empMean (fun i => grad i x)‖ ^ 2 +
        ((1 - q) / (b : ℝ)) * leffSq n p L * ‖x' - x‖ ^ 2 := by
  intro x'
  unfold pageStepExpect; dsimp only
  have h0 : ‖empMean (fun i => grad i x') - empMean (fun i => grad i x')‖ ^ 2 = 0 := by
    simp
  rw [show q * ‖empMean (fun i => grad i x') - empMean (fun i => grad i x')‖ ^ 2 = 0 by
    rw [h0, mul_zero], zero_add]
  have hv := pageUpdate_error_var_exact hp hb grad x x' g
  have hd := pageDiff_var_le hp grad L hL hLip x x'
  have hb_inv_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  have hinner : batchExpect (b := b) p
        (fun S => ‖pageUpdate p grad x x' g S - empMean (fun i => grad i x')‖ ^ 2) ≤
      ‖g - empMean (fun i => grad i x)‖ ^ 2 + (b : ℝ)⁻¹ * (leffSq n p L * ‖x' - x‖ ^ 2) := by
    rw [hv]; linarith [mul_le_mul_of_nonneg_left hd hb_inv_nn]
  have := mul_le_mul_of_nonneg_left hinner (sub_nonneg.mpr hq1)
  rw [div_eq_mul_inv]
  linarith

/-- Sharp 2-line quadratic step-size check: `η ≤ 1 / (A + B) ⇒ A η + B² η² ≤ 1`. -/
lemma page_stepsize_quad_le {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : 0 < A + B) (hη : 0 < η) (hη_le : η ≤ 1 / (A + B)) :
    A * η + B ^ 2 * η ^ 2 ≤ 1 := by
  have hsum : (A + B) * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hη_le hAB.le
    rw [mul_one_div_cancel hAB.ne'] at this
    linarith
  have hBη_nn : 0 ≤ B * η := mul_nonneg hB hη.le
  have hBη_le : B * η ≤ 1 := by nlinarith
  nlinarith

/-! ### 3. Optimal Non-Convex Stationary Convergence & `O(n + √n L̄ / ε)` Complexity -/

/-- Optimal `IS-PAGE` step size for non-convex stationary convergence. -/
noncomputable def pageOptEta (L_f L_eff q : ℝ) (b : ℕ) : ℝ :=
  1 / (L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * L_eff)

/-- Optimal `IS-PAGE` step size for single-loop non-convex `μ`-PL linear convergence. -/
noncomputable def pagePLEta (L_f L_eff q : ℝ) (b : ℕ) : ℝ :=
  1 / (L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * L_eff)

/-- Expected component-gradient evaluations per `IS-PAGE` step (`q n + (1 - q) (2 b)`). -/
def pageOraclePerStep (n b : ℕ) (q : ℝ) : ℝ :=
  q * (n : ℝ) + (1 - q) * (2 * (b : ℝ))

/-- One-step `IS-PAGE` Lyapunov descent inequality for `Φ = (f - f_*) + (η / (2 q)) ‖e‖²`. -/
lemma page_onestep_lyapunov {n b : ℕ} {q : ℝ} {p : Fin n → ℝ} (hp : IsProbVec p) (hb : 1 ≤ b)
    (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hη_pos : 0 < η) (hden_pos : 0 < L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pageOptEta L_f (leff n p L) q b) (x g : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    let Φ := fun s : E × E => (f s.1 - fStar) + (η / (2 * q)) * ‖s.2 - gFull s.1‖ ^ 2
    (η / 2) * ‖gFull x‖ ^ 2 + pageStepExpect b q p grad η Φ (x, g) ≤ Φ (x, g) := by
  intro gFull Φ
  have hdesc := page_descent_lemma (fStar := fStar) hSmooth hη_pos x g
  have hvar := page_step_error_var_le hp hb hq0.le hq1 grad L hL hLip η x g
  have hvar_mul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ η / (2 * q))
  have hA : 0 ≤ L_f := hLf
  have hB_nn : 0 ≤ Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hquad : L_f * η + (Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L) ^ 2 * η ^ 2 ≤ 1 :=
    page_stepsize_quad_le hA hB_nn hden_pos hη_pos hη_le
  have hBsq : (Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L) ^ 2 =
      ((1 - q) / (q * (b : ℝ))) * leffSq n p L := by
    rw [mul_pow, Real.sq_sqrt (by
      exact div_nonneg (sub_nonneg.mpr hq1) (mul_nonneg hq0.le (Nat.cast_nonneg b))),
      leff_sq (fun i => (hp.1 i).le) L]
  rw [hBsq] at hquad
  have hcoeff : 1 / (2 * η) - L_f / 2 -
      (η / (2 * q)) * (((1 - q) / (b : ℝ)) * leffSq n p L) ≥ 0 := by
    have hrew : 1 / (2 * η) - L_f / 2 - (η / (2 * q)) * (((1 - q) / (b : ℝ)) * leffSq n p L) =
        (1 - (L_f * η + ((1 - q) / (q * (b : ℝ))) * leffSq n p L * η ^ 2)) / (2 * η) := by
      field_simp [hη_pos.ne', hq0.ne', (Nat.cast_pos.mpr hb).ne']
      ring
    rw [hrew]
    exact div_nonneg (by linarith) (by positivity)
  have hdx_drop : 0 ≤ (1 / (2 * η) - L_f / 2 -
      (η / (2 * q)) * (((1 - q) / (b : ℝ)) * leffSq n p L)) * ‖(x - η • g) - x‖ ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  have he_cancel : (η / 2) + (η / (2 * q)) * (1 - q) = η / (2 * q) := by
    field_simp [hq0.ne']; ring
  dsimp only [Φ]
  rw [pageStepExpect_add, pageStepExpect_fst q hp grad η (fun y => f y - fStar) (x, g),
    pageStepExpect_const_mul]
  dsimp only [gFull] at hdesc ⊢
  nlinarith

/-- **Optimal Non-Convex `IS-PAGE` Stationary Convergence** (Li et al. 2021, Theorem 1,
generalized to arbitrary importance distribution `p` and any `E`):
for ALL `n, b, T ≥ 1`, `0 < q ≤ 1`, and `0 < η ≤ pageOptEta L_f (leff n p L) q b`,
`𝔼[(1/T) ∑_{t<T} ‖∇f(x_t)‖²] ≤ 2 (f(x₀) - f_*) / (η T)` (zero `L_f ≤ L_eff` assumption!). -/
theorem page_nonconvex_stationary_rate {n b T : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hT : 1 ≤ T) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x)
    (hη_pos : 0 < η) (hden_pos : 0 < L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pageOptEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤
      2 * (f x0 - fStar) / (η * (T : ℝ)) := by
  intro gFull
  let Φ : E × E → ℝ := fun s => (f s.1 - fStar) + (η / (2 * q)) * ‖s.2 - gFull s.1‖ ^ 2
  have htel : ∀ t : ℕ, ∀ s : E × E,
      (η / 2) * pageSumExpect b q p grad η t (fun z => ‖gFull z.1‖ ^ 2) s +
        pageIterExpect b q p grad η t Φ s ≤ Φ s := by
    intro t
    induction t with
    | zero => intro s; simp [pageSumExpect, pageIterExpect]
    | succ t ih =>
        intro s
        have hstep := pageStepExpect_mono (b := b) grad η hq0.le hq1 (fun i => (hp.1 i).le) ih s
        rw [pageStepExpect_add, pageStepExpect_const_mul] at hstep
        have hone := page_onestep_lyapunov (fStar := fStar) hp hb hq0 hq1 hL hLip hLf hSmooth
          hη_pos hden_pos hη_le s.1 s.2
        simp only [pageSumExpect, pageIterExpect]
        linarith
  have hΦ_nn : ∀ s : E × E, 0 ≤ Φ s := fun s =>
    add_nonneg (sub_nonneg.mpr (hlb s.1)) (mul_nonneg (by positivity) (sq_nonneg _))
  have hend_nn : 0 ≤ pageIterExpect b q p grad η T Φ (x0, gFull x0) :=
    pageIterExpect_nonneg grad η hq0.le hq1 (fun i => (hp.1 i).le) hΦ_nn T (x0, gFull x0)
  have hsum_le : (η / 2) * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤
      f x0 - fStar := by
    have ht := htel T (x0, gFull x0)
    have hΦ0 : Φ (x0, gFull x0) = f x0 - fStar := by simp [Φ]
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [le_div_iff₀ (mul_pos hη_pos hT_pos)]
  calc (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) *
        (η * (T : ℝ))
      = 2 * ((η / 2) * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0)) := by
          field_simp [hT_pos.ne']
    _ ≤ 2 * (f x0 - fStar) := by linarith

/-- **Optimal Finite-Sum Non-Convex `IS-PAGE` Oracle Complexity (`O(n + √n (L_f + L_eff) Δ₀ / ε)`)**:
choosing `b = ⌈√n⌉` and `q = b / (n + b)` yields constant step size `η = 1 / (L_f + L_eff)`,
per-step expected cost `≤ 3 (√n + 1)`, and exact non-asymptotic gradient complexity! -/
theorem page_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hlb : ∀ x : E, fStar ≤ f x) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hgap_pos : 0 < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + L_eff)
    let T := Nat.ceil (2 * (L_f + L_eff) * (f x0 - fStar) / ε)
    let gFull := fun y => empMean (fun i => grad i y)
    1 ≤ b ∧ 0 < q ∧ q < 1 ∧ η ≤ pageOptEta L_f L_eff q b ∧
    pageOraclePerStep n b q ≤ 3 * (Real.sqrt (n : ℝ) + 1) ∧
    (T : ℝ)⁻¹ * pageSumExpect b q p grad η T (fun s => ‖gFull s.1‖ ^ 2) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) * (2 * (L_f + L_eff) * (f x0 - fStar) / ε + 1) := by
  intro b q L_eff η T gFull
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqn_le_b : Real.sqrt (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ge1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ (b : ℝ) := hsqn_ge1.trans hsqn_le_b
    exact_mod_cast this
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
  have hb_lt : (b : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by
    dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  have hratio : (1 - q) / (q * (b : ℝ)) = (n : ℝ) / (b : ℝ) ^ 2 := by
    dsimp only [q]; field_simp [hb_pos.ne', (show (n : ℝ) + (b : ℝ) ≠ 0 by positivity)]; ring
  have hratio_le1 : (1 - q) / (q * (b : ℝ)) ≤ 1 := by
    rw [hratio, div_le_one (by positivity)]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqn_le_b 2
    rw [Real.sq_sqrt hn_pos.le] at this; exact this
  have hsqrt_le1 : Real.sqrt ((1 - q) / (q * (b : ℝ))) ≤ 1 :=
    (Real.sqrt_le_sqrt hratio_le1).trans_eq Real.sqrt_one
  have hden_pos : 0 < L_f + Real.sqrt ((1 - q) / (q * (b : ℝ))) * L_eff := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have : 0 < Real.sqrt ((1 - q) / (q * (b : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hη_le : η ≤ pageOptEta L_f L_eff q b := by
    dsimp only [η, pageOptEta]
    exact one_div_le_one_div_of_le hden_pos (by nlinarith)
  have horacle_le : pageOraclePerStep n b q ≤ 3 * (Real.sqrt (n : ℝ) + 1) := by
    have heq : pageOraclePerStep n b q = 3 * (n : ℝ) * (b : ℝ) / ((n : ℝ) + (b : ℝ)) := by
      unfold pageOraclePerStep; dsimp only [q]
      field_simp [(show (n : ℝ) + (b : ℝ) ≠ 0 by positivity)]; ring
    rw [heq]
    have hle3b : 3 * (n : ℝ) * (b : ℝ) / ((n : ℝ) + (b : ℝ)) ≤ 3 * (b : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hsum_pos : 0 < L_f + L_eff := by linarith
  have hT_arg_pos : 0 < 2 * (L_f + L_eff) * (f x0 - fStar) / ε := by positivity
  have hT_ge1 : 1 ≤ T := Nat.ceil_pos.mpr hT_arg_pos
  have hT_ge : 2 * (L_f + L_eff) * (f x0 - fStar) / ε ≤ (T : ℝ) := Nat.le_ceil _
  have hT_lt : (T : ℝ) < 2 * (L_f + L_eff) * (f x0 - fStar) / ε + 1 :=
    Nat.ceil_lt_add_one hT_arg_pos.le
  have hrate := page_nonconvex_stationary_rate (fStar := fStar) hp hb_ge1 hT_ge1 hq0 hq1.le
    hL hLip hLf hSmooth hlb (by dsimp only [η]; positivity) hden_pos hη_le x0
  have hrate_le_eps : 2 * (f x0 - fStar) / (η * (T : ℝ)) ≤ ε := by
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
    rw [div_le_iff₀ (mul_pos hη_pos hT_pos)]
    have hmul : 2 * (L_f + L_eff) * (f x0 - fStar) ≤ (T : ℝ) * ε :=
      (div_le_iff₀ hε).mp hT_ge
    dsimp only [η]
    calc 2 * (f x0 - fStar) = (2 * (L_f + L_eff) * (f x0 - fStar)) / (L_f + L_eff) := by
            field_simp [hsum_pos.ne']
      _ ≤ ((T : ℝ) * ε) / (L_f + L_eff) := div_le_div_of_nonneg_right hmul hsum_pos.le
      _ = ε * (1 / (L_f + L_eff) * (T : ℝ)) := by ring
  have htot_le : (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) * (2 * (L_f + L_eff) * (f x0 - fStar) / ε + 1) := by
    have hor_nn : 0 ≤ pageOraclePerStep n b q := by
      unfold pageOraclePerStep
      exact add_nonneg (mul_nonneg hq0.le hn_pos.le)
        (mul_nonneg (sub_nonneg.mpr hq1.le) (by positivity))
    have h1 := mul_le_mul_of_nonneg_left horacle_le (Nat.cast_nonneg T)
    have h2 := mul_le_mul_of_nonneg_right hT_lt.le (by positivity : 0 ≤ 3 * (Real.sqrt (n : ℝ) + 1))
    linarith
  exact ⟨hb_ge1, hq0, hq1, hη_le, horacle_le, hrate.trans hrate_le_eps, htot_le⟩

/-! ### 4. Direct Single-Loop Non-Convex `μ`-PL Linear Convergence (No Restarts!) -/

/-- One-step contraction of `Φ_PL = (f - f_*) + (η / q) ‖e‖²` under `μ`-PL (no convexity,
no interpolation `σ² = 0`, no restarts!). -/
lemma page_nonconvex_pl_onestep_contraction {n b : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hη_pos : 0 < η)
    (hden_pos : 0 < L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pagePLEta L_f (leff n p L) q b) (x g : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    let Φ := fun s : E × E => (f s.1 - fStar) + (η / q) * ‖s.2 - gFull s.1‖ ^ 2
    let ρ := max (1 - η * μ) (1 - q / 2)
    1 / 2 ≤ ρ ∧ ρ < 1 ∧ pageStepExpect b q p grad η Φ (x, g) ≤ ρ * Φ (x, g) := by
  intro gFull Φ ρ
  have hρ_lo : 1 / 2 ≤ ρ := by
    have : (1 / 2 : ℝ) ≤ 1 - q / 2 := by linarith
    exact this.trans (le_max_right _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by nlinarith) (by linarith)
  have hdesc := page_descent_lemma (fStar := fStar) hSmooth hη_pos x g
  have hpl_x := hPL.2 x
  have hvar := page_step_error_var_le hp hb hq0.le hq1 grad L hL hLip η x g
  have hvar_mul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ η / q)
  have hB_nn : 0 ≤ Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hquad : L_f * η + (Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L) ^ 2 * η ^ 2 ≤ 1 :=
    page_stepsize_quad_le hLf hB_nn hden_pos hη_pos hη_le
  have hBsq : (Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L) ^ 2 =
      (2 * (1 - q) / (q * (b : ℝ))) * leffSq n p L := by
    rw [mul_pow, Real.sq_sqrt (by
      exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hq1))
        (mul_nonneg hq0.le (Nat.cast_nonneg b))),
      leff_sq (fun i => (hp.1 i).le) L]
  rw [hBsq] at hquad
  have hcoeff : 0 ≤ 1 / (2 * η) - L_f / 2 -
      (η / q) * (((1 - q) / (b : ℝ)) * leffSq n p L) := by
    have hrew : 1 / (2 * η) - L_f / 2 - (η / q) * (((1 - q) / (b : ℝ)) * leffSq n p L) =
        (1 - (L_f * η + (2 * (1 - q) / (q * (b : ℝ))) * leffSq n p L * η ^ 2)) / (2 * η) := by
      field_simp [hη_pos.ne', hq0.ne', (Nat.cast_pos.mpr hb).ne']
      ring
    rw [hrew]
    exact div_nonneg (by linarith) (by positivity)
  have hdx_drop : 0 ≤ (1 / (2 * η) - L_f / 2 -
      (η / q) * (((1 - q) / (b : ℝ)) * leffSq n p L)) * ‖(x - η • g) - x‖ ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  have he_coeff : η / 2 + (η / q) * (1 - q) = (1 - q / 2) * (η / q) := by
    field_simp [hq0.ne']; ring
  have hgap_nn : 0 ≤ f x - fStar := sub_nonneg.mpr (hPL.1 x)
  have he_nn : 0 ≤ (η / q) * ‖g - gFull x‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  refine ⟨hρ_lo, hρ_lt1, ?_⟩
  dsimp only [Φ]
  rw [pageStepExpect_add, pageStepExpect_fst q hp grad η (fun y => f y - fStar) (x, g),
    pageStepExpect_const_mul]
  dsimp only [gFull] at hdesc hpl_x he_nn ⊢
  have hstep1 : (f (x - η • g) - fStar) +
      (η / q) * pageStepExpect b q p grad η
        (fun s => ‖s.2 - empMean (fun i => grad i s.1)‖ ^ 2) (x, g) ≤
      (1 - η * μ) * (f x - fStar) + (1 - q / 2) * ((η / q) * ‖g - empMean (fun i => grad i x)‖ ^ 2) := by
    nlinarith
  have hstep2 : (1 - η * μ) * (f x - fStar) ≤ ρ * (f x - fStar) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hgap_nn
  have hstep3 : (1 - q / 2) * ((η / q) * ‖g - empMean (fun i => grad i x)‖ ^ 2) ≤
      ρ * ((η / q) * ‖g - empMean (fun i => grad i x)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) he_nn
  linarith

/-- **Global Linear Convergence of Single-Loop `IS-PAGE` on Non-Convex `μ`-PL Finite Sums**:
for ALL `T : ℕ`, NO restarts, NO convexity, NO `σ² = 0` interpolation assumption! -/
theorem page_nonconvex_pl_global_linear_conv {n b : ℕ} {q : ℝ} {p : Fin n → ℝ}
    (hp : IsProbVec p) (hb : 1 ≤ b) (hq0 : 0 < q) (hq1 : q ≤ 1)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar η : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hη_pos : 0 < η)
    (hden_pos : 0 < L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * leff n p L)
    (hη_le : η ≤ pagePLEta L_f (leff n p L) q b) (x0 : E) :
    let gFull := fun y => empMean (fun i => grad i y)
    let ρ := max (1 - η * μ) (1 - q / 2)
    1 / 2 ≤ ρ ∧ ρ < 1 ∧
    (∀ T : ℕ,
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤
        ρ ^ T * (f x0 - fStar)) ∧
    Tendsto (fun T : ℕ =>
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)) atTop (𝓝 0) := by
  intro gFull ρ
  let Φ : E × E → ℝ := fun s => (f s.1 - fStar) + (η / q) * ‖s.2 - gFull s.1‖ ^ 2
  have hone := fun x g => page_nonconvex_pl_onestep_contraction hp hb hq0 hq1 hL hLip hLf hSmooth
    hPL hμ hη_pos hden_pos hη_le x g
  have hρ_lo : 1 / 2 ≤ ρ := (hone x0 (gFull x0)).1
  have hρ_lt1 : ρ < 1 := (hone x0 (gFull x0)).2.1
  have hΦ_ind : ∀ T : ℕ, ∀ s : E × E, pageIterExpect b q p grad η T Φ s ≤ ρ ^ T * Φ s := by
    intro T
    induction T with
    | zero => intro s; simp [pageIterExpect]
    | succ T ih =>
        intro s
        have h1 := pageIterExpect_mono (b := b) grad η hq0.le hq1 (fun i => (hp.1 i).le)
          (fun z => (hone z.1 z.2).2.2) T s
        rw [pageIterExpect_step_comp, pageIterExpect_const_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left (ih s) (by linarith : 0 ≤ ρ)
        calc pageIterExpect b q p grad η (T + 1) Φ s
            ≤ ρ * pageIterExpect b q p grad η T Φ s := h1
          _ ≤ ρ * (ρ ^ T * Φ s) := h2
          _ = ρ ^ (T + 1) * Φ s := by ring
  have hgap_bound : ∀ T : ℕ,
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤
        ρ ^ T * (f x0 - fStar) := fun T => by
    have hle : ∀ s : E × E, f s.1 - fStar ≤ Φ s := fun s => by
      dsimp only [Φ]; linarith [mul_nonneg (by positivity : 0 ≤ η / q) (sq_nonneg ‖s.2 - gFull s.1‖)]
    calc pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)
        ≤ pageIterExpect b q p grad η T Φ (x0, gFull x0) :=
            pageIterExpect_mono grad η hq0.le hq1 (fun i => (hp.1 i).le) hle T (x0, gFull x0)
      _ ≤ ρ ^ T * Φ (x0, gFull x0) := hΦ_ind T (x0, gFull x0)
      _ = ρ ^ T * (f x0 - fStar) := by simp [Φ]
  have htend : Tendsto (fun T : ℕ =>
      pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)) atTop (𝓝 0) :=
    squeeze_zero
      (fun T => pageIterExpect_nonneg grad η hq0.le hq1 (fun i => (hp.1 i).le)
        (fun s => sub_nonneg.mpr (hPL.1 s.1)) T (x0, gFull x0))
      hgap_bound
      (by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ ρ) hρ_lt1).mul_const
            (f x0 - fStar))
  exact ⟨hρ_lo, hρ_lt1, hgap_bound, htend⟩

/-- **Optimal `μ`-PL `IS-PAGE` Oracle Complexity (`O((n + √n κ_eff) log(Δ₀ / ε))`)**:
with `b = ⌈√n⌉`, `q = b / (n + b)`, `η = 1 / (L_f + √2 L_eff)` (no restarts!). -/
theorem page_pl_optimal_oracle_complexity {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar ε : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun i => grad i x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun i => grad i x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hε : 0 < ε) (x0 : E)
    (hε_lt : ε < f x0 - fStar) :
    let b := Nat.ceil (Real.sqrt (n : ℝ))
    let q := (b : ℝ) / ((n : ℝ) + (b : ℝ))
    let L_eff := leff n p L
    let η := 1 / (L_f + Real.sqrt 2 * L_eff)
    let κ_eff := (L_f + Real.sqrt 2 * L_eff) / μ
    let T := Nat.ceil ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε))
    let gFull := fun y => empMean (fun i => grad i y)
    pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤ ε ∧
    (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) *
        ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) + 1) := by
  intro b q L_eff η κ_eff T gFull
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqn_le_b : Real.sqrt (n : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ge1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ (b : ℝ) := hsqn_ge1.trans hsqn_le_b; exact_mod_cast this
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_ge1
  have hb_lt : (b : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; rw [div_lt_one (by positivity)]; linarith
  have hratio : 2 * (1 - q) / (q * (b : ℝ)) = 2 * (n : ℝ) / (b : ℝ) ^ 2 := by
    dsimp only [q]; field_simp [hb_pos.ne', (show (n : ℝ) + (b : ℝ) ≠ 0 by positivity)]; ring
  have hratio_le2 : 2 * (1 - q) / (q * (b : ℝ)) ≤ 2 := by
    rw [hratio, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqn_le_b 2
    rw [Real.sq_sqrt hn_pos.le] at this; linarith
  have hsqrt_le : Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt hratio_le2
  have hden_pos : 0 < L_f + Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) * L_eff := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have : 0 < Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le : η ≤ pagePLEta L_f L_eff q b := by
    dsimp only [η, pagePLEta]
    exact one_div_le_one_div_of_le hden_pos (by nlinarith)
  have hconv := page_nonconvex_pl_global_linear_conv hp hb_ge1 hq0 hq1.le hL hLip hLf hSmooth
    hPL hμ hη_pos hden_pos hη_le x0
  set ρ := max (1 - η * μ) (1 - q / 2)
  set r := min (η * μ) (q / 2)
  have hρ_eq : ρ = 1 - r := by
    dsimp only [ρ, r]
    rcases le_total (η * μ) (q / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  have hr_pos : 0 < r := lt_min (mul_pos hη_pos hμ) (by positivity)
  have hnb_le : (n : ℝ) / (b : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ hb_pos]
    have := mul_le_mul_of_nonneg_left hsqn_le_b (Real.sqrt_nonneg (n : ℝ))
    rw [← sq, Real.sq_sqrt hn_pos.le] at this; exact this
  have hinv_r : r⁻¹ ≤ κ_eff + 2 * Real.sqrt (n : ℝ) + 2 := by
    have h1 : (η * μ)⁻¹ = κ_eff := by
      dsimp only [η, κ_eff]; field_simp [hμ.ne', (show L_f + Real.sqrt 2 * L_eff ≠ 0 by positivity)]
    have h2 : (q / 2)⁻¹ ≤ 2 * Real.sqrt (n : ℝ) + 2 := by
      have heq : (q / 2)⁻¹ = 2 * ((n : ℝ) / (b : ℝ)) + 2 := by
        dsimp only [q]; field_simp [hb_pos.ne', (show (n : ℝ) + (b : ℝ) ≠ 0 by positivity)]
      rw [heq]; linarith
    have hκ_nn : 0 ≤ κ_eff := by dsimp only [κ_eff]; positivity
    dsimp only [r]
    rcases le_total (η * μ) (q / 2) with h | h
    · rw [min_eq_left h, h1]; linarith [Real.sqrt_nonneg (n : ℝ)]
    · rw [min_eq_right h]; linarith
  have hΔ_pos : 0 < f x0 - fStar := hε.trans hε_lt
  have hlog_pos : 0 < Real.log ((f x0 - fStar) / ε) :=
    Real.log_pos ((one_lt_div hε).mpr hε_lt)
  have hT_ge : (κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) ≤ (T : ℝ) :=
    Nat.le_ceil _
  have hT_lt : (T : ℝ) <
      (κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hTr_ge : Real.log ((f x0 - fStar) / ε) ≤ (T : ℝ) * r := by
    calc Real.log ((f x0 - fStar) / ε)
        = (r⁻¹ * Real.log ((f x0 - fStar) / ε)) * r := by field_simp [hr_pos.ne']
      _ ≤ ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε)) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_r hlog_pos.le) hr_pos.le
      _ ≤ (T : ℝ) * r := mul_le_mul_of_nonneg_right hT_ge hr_pos.le
  have hρ_pow : ρ ^ T ≤ Real.exp (-(T : ℝ) * r) := by
    have hρ_nn : 0 ≤ ρ := by linarith [hconv.1]
    have hle : ρ ≤ Real.exp (-r) := by rw [hρ_eq]; linarith [Real.add_one_le_exp (-r)]
    calc ρ ^ T ≤ (Real.exp (-r)) ^ T := pow_le_pow_left₀ hρ_nn hle T
      _ = Real.exp ((T : ℝ) * (-r)) := (Real.exp_nat_mul (-r) T).symm
      _ = Real.exp (-(T : ℝ) * r) := by ring_nf
  have hgap_le_eps : pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0) ≤ ε := by
    calc pageIterExpect b q p grad η T (fun s => f s.1 - fStar) (x0, gFull x0)
        ≤ ρ ^ T * (f x0 - fStar) := hconv.2.2.1 T
      _ ≤ Real.exp (-(T : ℝ) * r) * (f x0 - fStar) :=
            mul_le_mul_of_nonneg_right hρ_pow hΔ_pos.le
      _ ≤ Real.exp (-Real.log ((f x0 - fStar) / ε)) * (f x0 - fStar) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hΔ_pos.le
      _ = ε := by
            rw [Real.exp_neg, Real.exp_log (div_pos hΔ_pos hε)]
            field_simp [hΔ_pos.ne', hε.ne']
  have horacle_le : pageOraclePerStep n b q ≤ 3 * (Real.sqrt (n : ℝ) + 1) := by
    have heq : pageOraclePerStep n b q = 3 * (n : ℝ) * (b : ℝ) / ((n : ℝ) + (b : ℝ)) := by
      unfold pageOraclePerStep; dsimp only [q]
      field_simp [(show (n : ℝ) + (b : ℝ) ≠ 0 by positivity)]; ring
    rw [heq]
    have hle3b : 3 * (n : ℝ) * (b : ℝ) / ((n : ℝ) + (b : ℝ)) ≤ 3 * (b : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have htot_le : (n : ℝ) + (T : ℝ) * pageOraclePerStep n b q ≤
      (n : ℝ) + 3 * (Real.sqrt (n : ℝ) + 1) *
        ((κ_eff + 2 * Real.sqrt (n : ℝ) + 2) * Real.log ((f x0 - fStar) / ε) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left horacle_le (Nat.cast_nonneg T)
    have h2 := mul_le_mul_of_nonneg_right hT_lt.le (by positivity : 0 ≤ 3 * (Real.sqrt (n : ℝ) + 1))
    linarith
  exact ⟨hgap_le_eps, htot_le⟩

/-- **Exact `q = 1` Full-Batch Gradient Descent Reduction**: zero `L_eff` dependence! -/
theorem page_q_one_eq_gd {n b : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (L_f L_eff η : ℝ) (φ : E × E → ℝ) (s : E × E) :
    pageStepExpect b 1 p grad η φ s =
      φ (s.1 - η • s.2, empMean (fun i => grad i (s.1 - η • s.2))) ∧
    pageOptEta L_f L_eff 1 b = 1 / L_f ∧
    pagePLEta L_f L_eff 1 b = 1 / L_f := by
  refine ⟨by simp [pageStepExpect], by simp [pageOptEta], by simp [pagePLEta]⟩

end PAGETheory

/-! ### 5. Importance-Sampling Advantage, `SVRG`-vs-`PAGE` Separation & `q = 0` Counterexample -/

/-- **Strict Importance-Sampling Advantage in `IS-PAGE`**: whenever `L` is non-constant and
`0 < q < 1`, `p* = L_i / ∑ L_j` strictly lowers `L_eff` and strictly enlarges BOTH `pageOptEta`
and `pagePLEta` relative to uniform sampling `unifProb n`. -/
theorem page_optimal_importance_vs_uniform {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) (hne : ∃ i j : Fin n, L i ≠ L j)
    {L_f q : ℝ} (hLf : 0 ≤ L_f) (hq0 : 0 < q) (hq1 : q < 1) :
    let pOpt := optProb L
    let pUnif := unifProb n
    leff n pOpt L < leff n pUnif L ∧
    pageOptEta L_f (leff n pUnif L) q b < pageOptEta L_f (leff n pOpt L) q b ∧
    pagePLEta L_f (leff n pUnif L) q b < pagePLEta L_f (leff n pOpt L) q b := by
  intro pOpt pUnif
  have hopt := optimal_smoothness_importance_prob hn L hL
  have hsq_lt : leffSq n pOpt L < leffSq n pUnif L := hopt.2.2.2.2.2 hne
  have hL_lt : leff n pOpt L < leff n pUnif L :=
    Real.sqrt_lt_sqrt (leffSq_nonneg (fun i => (hopt.1.1 i).le) L) hsq_lt
  have hLopt_pos : 0 < leff n pOpt L := by
    rw [hopt.2.2.1]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
      (Finset.sum_pos (fun i _ => hL i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  have hc1_pos : 0 < Real.sqrt ((1 - q) / (q * (b : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hq1) (mul_pos hq0 (Nat.cast_pos.mpr hb)))
  have hc2_pos : 0 < Real.sqrt (2 * (1 - q) / (q * (b : ℝ))) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (sub_pos.mpr hq1))
      (mul_pos hq0 (Nat.cast_pos.mpr hb)))
  have hη1 : pageOptEta L_f (leff n pUnif L) q b < pageOptEta L_f (leff n pOpt L) q b := by
    unfold pageOptEta
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hη2 : pagePLEta L_f (leff n pUnif L) q b < pagePLEta L_f (leff n pOpt L) q b := by
    unfold pagePLEta
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact ⟨hL_lt, hη1, hη2⟩

/-- **Exact `n^{1/6}` Asymptotic Speedup of `PAGE` (`√n κ`) over `SVRG` (`n^{2/3} κ`)**:
strict for all `n ≥ 2, κ > 0`, with ratio `n^{1/6} → +∞`! -/
theorem page_vs_svrg_complexity_separation {κ : ℝ} (hκ : 0 < κ) :
    (∀ n : ℕ, 2 ≤ n →
      Real.sqrt (n : ℝ) * κ < (n : ℝ) ^ ((2 : ℝ) / 3) * κ ∧
      ((n : ℝ) ^ ((2 : ℝ) / 3) * κ) / (Real.sqrt (n : ℝ) * κ) = (n : ℝ) ^ ((1 : ℝ) / 6)) ∧
    (∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧ C * (Real.sqrt (n : ℝ) * κ) < (n : ℝ) ^ ((2 : ℝ) / 3) * κ) := by
  have hratio : ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) ^ ((2 : ℝ) / 3) * κ) / (Real.sqrt (n : ℝ) * κ) = (n : ℝ) ^ ((1 : ℝ) / 6) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.sqrt_eq_rpow, mul_div_mul_right _ _ hκ.ne', ← Real.rpow_sub hn_pos]
    norm_num
  refine ⟨fun n hn => ?_, fun C => ?_⟩
  · have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hr := hratio n hn
    have hpow_gt1 : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 6) :=
      Real.one_lt_rpow hn_gt1 (by norm_num)
    have hden_pos : 0 < Real.sqrt (n : ℝ) * κ := by
      have : (0 : ℝ) < (n : ℝ) := by linarith
      positivity
    refine ⟨?_, hr⟩
    have := (one_lt_div hden_pos).mp (by rw [hr]; exact hpow_gt1)
    linarith
  · let M : ℝ := max 1 C
    let m : ℕ := Nat.ceil M
    let n : ℕ := max 2 (m ^ 6 + 1)
    refine ⟨n, le_max_left _ _, ?_⟩
    have hn2 : 2 ≤ n := le_max_left _ _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hC_le_m : C ≤ (m : ℝ) := (le_max_right 1 C).trans (Nat.le_ceil M)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm6_lt : ((m : ℝ) ^ (6 : ℕ)) < (n : ℝ) := by
      have : m ^ 6 < n := lt_of_lt_of_le (Nat.lt_succ_self (m ^ 6)) (le_max_right _ _)
      exact_mod_cast this
    have hM_lt : (m : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 : ((m : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) < (n : ℝ) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (by positivity) hm6_lt (by norm_num)
      have h2 : ((m : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_nn]; norm_num
      linarith
    have hC_lt : C < (n : ℝ) ^ ((1 : ℝ) / 6) := hC_le_m.trans_lt hM_lt
    have hden_pos : 0 < Real.sqrt (n : ℝ) * κ := by positivity
    rw [← hratio n hn2, lt_div_iff₀ hden_pos] at hC_lt
    exact hC_lt

/-- **Sharpness Counterexample (`q = 0` Refresh Necessity)**: on the 1D strongly convex quadratic
`f(x) = x²/2` (`f₀(x) = x², f₁(x) = 0`), running `IS-PAGE` with `q = 0` (`b = 1`, uniform `p`),
even from exact full-gradient initialization `g₀ = ∇f(x₀)`, causes `𝔼[(g_t - x_t)²] ≥ η² x₀² > 0`
for ALL `t ≥ 1` and prevents `𝔼[f(x_t)] → 0` for ALL `η > 0` and ALL `x₀ ≠ 0`! -/
theorem page_q_zero_nonconv_counterexample {η x0 : ℝ} (hη : 0 < η) (hx0 : x0 ≠ 0) :
    let f : ℝ → ℝ := fun x => x ^ 2 / 2
    let gComp : Fin 2 → ℝ → ℝ := ![fun x => 2 * x, fun _ => 0]
    let p : Fin 2 → ℝ := unifProb 2
    (∀ t : ℕ, η ^ 2 * x0 ^ 2 ≤
      pageIterExpect 1 0 p gComp η (t + 1) (fun s => (s.2 - s.1) ^ 2) (x0, x0)) ∧
    ¬ Tendsto (fun t : ℕ => pageIterExpect 1 0 p gComp η t (fun s => f s.1) (x0, x0))
        atTop (𝓝 0) := by
  intro f gComp p
  have hp : IsProbVec p := isProbVec_unifProb (by norm_num)
  have hstep_err : ∀ s : ℝ × ℝ,
      pageStepExpect 1 0 p gComp η (fun z => (z.2 - z.1) ^ 2) s =
        (s.2 - s.1) ^ 2 + η ^ 2 * s.2 ^ 2 := fun s => by
    unfold pageStepExpect batchExpect batchWeight pageUpdate batchMean pageDiff p unifProb
    have heq : ∑ S : Fin 1 → Fin 2, (∏ _j : Fin 1, ((2 : ℕ) : ℝ)⁻¹) *
        ((s.2 + ((1 : ℕ) : ℝ)⁻¹ • ∑ j : Fin 1,
          (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)⁻¹)⁻¹ • (gComp (S j) (s.1 - η • s.2) - gComp (S j) s.1)) -
          (s.1 - η • s.2)) ^ 2 =
        (s.2 - s.1) ^ 2 + η ^ 2 * s.2 ^ 2 := by
      let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
        { toFun := fun i _ => i
          invFun := fun S => S 0
          left_inv := fun _ => rfl
          right_inv := fun S => funext fun j => by fin_cases j; rfl }
      rw [← e.sum_comp, Fin.sum_univ_two]
      simp [e, gComp, smul_eq_mul]
      ring
    simpa only [zero_mul, zero_add, sub_zero, one_mul] using heq
  have hmono_err : ∀ s : ℝ × ℝ,
      (s.2 - s.1) ^ 2 ≤ pageStepExpect 1 0 p gComp η (fun z => (z.2 - z.1) ^ 2) s := fun s => by
    rw [hstep_err s]; nlinarith [sq_nonneg (η * s.2)]
  have herr_lb : ∀ t : ℕ, η ^ 2 * x0 ^ 2 ≤
      pageIterExpect 1 0 p gComp η (t + 1) (fun s => (s.2 - s.1) ^ 2) (x0, x0) := by
    intro t
    induction t with
    | zero =>
        change η ^ 2 * x0 ^ 2 ≤ pageStepExpect 1 0 p gComp η (fun z => (z.2 - z.1) ^ 2) (x0, x0)
        rw [hstep_err (x0, x0)]; ring_nf; rfl
    | succ t ih =>
        have hstep := pageIterExpect_mono (b := 1) gComp η le_rfl (by norm_num) (fun i => (hp.1 i).le)
          hmono_err (t + 1) (x0, x0)
        rw [pageIterExpect_step_comp] at hstep
        linarith
  refine ⟨herr_lb, ?_⟩
  intro htend
  have hpt_bd : ∀ s : ℝ × ℝ,
      (s.2 - s.1) ^ 2 ≤ (4 * (1 - η) ^ 2 / η ^ 2) * f s.1 +
        (4 / η ^ 2) * pageStepExpect 1 0 p gComp η (fun z => f z.1) s := fun s => by
    rw [pageStepExpect_fst 0 hp gComp η f s]
    dsimp only [f]
    have hmul : η ^ 2 * (s.2 - s.1) ^ 2 ≤ 2 * (1 - η) ^ 2 * s.1 ^ 2 + 2 * (s.1 - η * s.2) ^ 2 := by
      nlinarith [sq_nonneg ((1 - η) * s.1 + (s.1 - η * s.2))]
    have hrew : (4 * (1 - η) ^ 2 / η ^ 2) * (s.1 ^ 2 / 2) +
        (4 / η ^ 2) * ((s.1 - η * s.2) ^ 2 / 2) =
        (2 * (1 - η) ^ 2 * s.1 ^ 2 + 2 * (s.1 - η * s.2) ^ 2) / η ^ 2 := by
      field_simp [hη.ne']; ring
    change (s.2 - s.1) ^ 2 ≤ (4 * (1 - η) ^ 2 / η ^ 2) * (s.1 ^ 2 / 2) +
      (4 / η ^ 2) * ((s.1 - η * s.2) ^ 2 / 2)
    rw [hrew, le_div_iff₀ (sq_pos_of_pos hη)]
    linarith
  have hsum_bd : ∀ t : ℕ, η ^ 2 * x0 ^ 2 ≤
      (4 * (1 - η) ^ 2 / η ^ 2) * pageIterExpect 1 0 p gComp η (t + 1) (fun s => f s.1) (x0, x0) +
        (4 / η ^ 2) * pageIterExpect 1 0 p gComp η (t + 2) (fun s => f s.1) (x0, x0) := fun t => by
    have h1 := pageIterExpect_mono (b := 1) gComp η le_rfl (by norm_num) (fun i => (hp.1 i).le)
      hpt_bd (t + 1) (x0, x0)
    rw [pageIterExpect_add, pageIterExpect_const_mul, pageIterExpect_const_mul,
      pageIterExpect_step_comp] at h1
    linarith [herr_lb t]
  have ht1 : Tendsto (fun t : ℕ => pageIterExpect 1 0 p gComp η (t + 1) (fun s => f s.1) (x0, x0))
      atTop (𝓝 0) := htend.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun t : ℕ => pageIterExpect 1 0 p gComp η (t + 2) (fun s => f s.1) (x0, x0))
      atTop (𝓝 0) := htend.comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun t : ℕ =>
      (4 * (1 - η) ^ 2 / η ^ 2) * pageIterExpect 1 0 p gComp η (t + 1) (fun s => f s.1) (x0, x0) +
        (4 / η ^ 2) * pageIterExpect 1 0 p gComp η (t + 2) (fun s => f s.1) (x0, x0))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ht1.const_mul (4 * (1 - η) ^ 2 / η ^ 2)).add (ht2.const_mul (4 / η ^ 2))
  have hpos : 0 < η ^ 2 * x0 ^ 2 := by positivity
  have hge0 : η ^ 2 * x0 ^ 2 ≤ 0 := ge_of_tendsto' hlim hsum_bd
  linarith

/-! ### 6. Concrete Witnesses (`o59_importance_page_witness`) -/

/-- **O59 Concrete Witnesses**:
1. Reuses `O56`'s non-convex, **non-interpolated (`empVar = 1 > 0`!)**, unequal-smoothness
   (`n = 2, L = ![27, 3]`) finite sum `f(x) = 5 * nonconvexPLObj x` (`L_f = 15, μ = 5/27`):
   - `pOpt = optProb ![27, 3]` attains `L_eff = 15 < L_rms` and strictly enlarges `pagePLEta` over
     uniform sampling at `b = 1, q = 1/2`.
   - Single-loop `IS-PAGE` (NO restarts!) at rational step size `η = 1/37` converges globally:
     `𝔼[f(x_T)] ≤ (994/999)^T * f(x₀) → 0` (zero noise floor despite `σ² = 1 > 0`!).
   - Exact `q = 1` GD reduction converges at `η = 1/15` with factor `80/81`.
2. **`n = 10⁶` (`b = 1000`) `PAGE`-vs-`SVRG` Separation**: `√(10⁶) = 1000` vs `(10⁶)^{2/3} = 10000`
   (exact `10×` speedup factor!).
3. **`q = 0` Failure Witness**: at `x₀ = 1, η = 1/2` on `f(x) = x²/2`, `𝔼[(g_t - x_t)²] ≥ 1/4`
   for all `t ≥ 1` and `𝔼[f(x_t)]` does NOT converge to `0`. -/
theorem o59_importance_page_witness :
    let f : ℝ → ℝ := fun x => 5 * nonconvexPLObj x
    let gComp : Fin 2 → ℝ → ℝ :=
      ![fun x => 9 * nonconvexPLGrad x + 1, fun x => nonconvexPLGrad x - 1]
    let Lnc : Fin 2 → ℝ := ![27, 3]
    let pOpt : Fin 2 → ℝ := optProb Lnc
    empVar (fun i => gComp i 0) = 1 ∧
    leff 2 pOpt Lnc = 15 ∧
    pagePLEta 15 (leff 2 (unifProb 2) Lnc) (1 / 2) 1 <
      pagePLEta 15 (leff 2 pOpt Lnc) (1 / 2) 1 ∧
    (∀ x0 : ℝ,
      (∀ T : ℕ, pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0)) ≤ (994 / 999 : ℝ) ^ T * f x0) ∧
      Tendsto (fun T : ℕ => pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0))) atTop (𝓝 0)) ∧
    (∀ x0 : ℝ, ∀ T : ℕ,
      pageIterExpect 1 1 pOpt gComp (1 / 15) T (fun s => f s.1)
        (x0, empMean (fun i => gComp i x0)) ≤ (80 / 81 : ℝ) ^ T * f x0) ∧
    (Real.sqrt (1000000 : ℝ) = 1000 ∧ (1000000 : ℝ) ^ ((2 : ℝ) / 3) = 10000 ∧
      ((1000000 : ℝ) ^ ((2 : ℝ) / 3) * 1) / (Real.sqrt (1000000 : ℝ) * 1) = 10) ∧
    ((∀ t : ℕ, (1 / 4 : ℝ) ≤
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) (t + 1)
          (fun s => (s.2 - s.1) ^ 2) (1, 1)) ∧
      ¬ Tendsto (fun t : ℕ =>
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) t
          (fun s => s.1 ^ 2 / 2) (1, 1)) atTop (𝓝 0)) := by
  intro f gComp Lnc pOpt
  have hLnc_pos : ∀ i : Fin 2, 0 < Lnc i := fun i => by fin_cases i <;> norm_num [Lnc]
  have hopt := optimal_smoothness_importance_prob (n := 2) (by norm_num) Lnc hLnc_pos
  have hleff : leff 2 pOpt Lnc = 15 := by
    dsimp only [pOpt]; rw [hopt.2.2.1, Fin.sum_univ_two]; norm_num [Lnc]
  have hvar0 : empVar (fun i => gComp i 0) = 1 := by
    have hg0 : nonconvexPLGrad 0 = 0 := by simp [nonconvexPLGrad]
    have hm : empMean (fun i => gComp i 0) = 0 := by
      unfold empMean; rw [Fin.sum_univ_two]; simp [gComp, hg0]
    unfold empVar; rw [hm, Fin.sum_univ_two]; simp [gComp, hg0]; norm_num
  have hstep_adv : pagePLEta 15 (leff 2 (unifProb 2) Lnc) (1 / 2) 1 <
      pagePLEta 15 (leff 2 pOpt Lnc) (1 / 2) 1 :=
    (page_optimal_importance_vs_uniform (n := 2) (b := 1) (by norm_num) (by norm_num) Lnc hLnc_pos
      ⟨0, 1, by norm_num [Lnc]⟩ (L_f := 15) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2.2
  have hbase := nonconvexPLObj_smooth_and_pl
  have hmean_eq : (fun x : ℝ => empMean (fun j => gComp j x)) = fun x => 5 * nonconvexPLGrad x := by
    funext x; unfold empMean; rw [Fin.sum_univ_two]; simp [gComp]; ring
  have hLip : ∀ i : Fin 2, IsGradLip (Lnc i) (gComp i) := by
    have hgrad_lip : IsGradLip 3 nonconvexPLGrad := fun x y => by
      exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := nonconvexPLGrad) (f' := fun t => 1 + 2 * Real.cos (2 * t))
        (s := Set.univ) (C := 3)
        (fun t _ => (hasDerivAt_nonconvexPLGrad t).hasDerivWithinAt)
        (fun t _ => by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t)])
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
    intro i; fin_cases i
    · intro x y
      change ‖(9 * nonconvexPLGrad x + 1) - (9 * nonconvexPLGrad y + 1)‖ ≤ 27 * ‖x - y‖
      rw [show (9 * nonconvexPLGrad x + 1) - (9 * nonconvexPLGrad y + 1) =
          9 * (nonconvexPLGrad x - nonconvexPLGrad y) by ring, norm_mul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
      linarith [hgrad_lip x y]
    · intro x y
      change ‖(nonconvexPLGrad x - 1) - (nonconvexPLGrad y - 1)‖ ≤ 3 * ‖x - y‖
      rw [show (nonconvexPLGrad x - 1) - (nonconvexPLGrad y - 1) =
          nonconvexPLGrad x - nonconvexPLGrad y by ring]
      exact hgrad_lip x y
  have hSmooth : IsLSmooth 15 f (fun x => empMean (fun j => gComp j x)) := by
    rw [hmean_eq]; intro x y
    have h := hbase.1 x y
    have h1 : inner ℝ (5 * nonconvexPLGrad x) (y - x) = 5 * inner ℝ (nonconvexPLGrad x) (y - x) := by
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [h1]; dsimp only [f]; linarith
  have hPL : IsMuPL (5 / 27 : ℝ) 0 f (fun x => empMean (fun j => gComp j x)) := by
    rw [hmean_eq]
    refine ⟨fun x => by dsimp only [f]; linarith [hbase.2.1 x], fun x => ?_⟩
    have h := hbase.2.2 x
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), mul_pow]
    dsimp only [f]; linarith
  have hconv_half : ∀ x0 : ℝ,
      (∀ T : ℕ, pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0)) ≤ (994 / 999 : ℝ) ^ T * f x0) ∧
      Tendsto (fun T : ℕ => pageIterExpect 1 (1 / 2) pOpt gComp (1 / 37) T (fun s => f s.1)
          (x0, empMean (fun i => gComp i x0))) atTop (𝓝 0) := fun x0 => by
    have hsqrt2 : Real.sqrt 2 * 15 ≤ 22 := by
      have : (Real.sqrt 2 * 15) ^ 2 ≤ 22 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have harg : 2 * (1 - (1 / 2 : ℝ)) / ((1 / 2 : ℝ) * (1 : ℕ)) = 2 := by norm_num
    have hη_le : (1 / 37 : ℝ) ≤ pagePLEta 15 (leff 2 pOpt Lnc) (1 / 2) 1 := by
      unfold pagePLEta
      rw [harg, hleff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h := page_nonconvex_pl_global_linear_conv (b := 1) (q := 1 / 2) (η := 1 / 37)
      hopt.1 (by norm_num) (by norm_num) (by norm_num) (fun i => (hLnc_pos i).le) hLip
      (by norm_num : (0 : ℝ) ≤ 15) hSmooth hPL (by norm_num : (0 : ℝ) < 5 / 27)
      (by norm_num) (by rw [harg, hleff]; positivity) hη_le x0
    have hρ : max (1 - (1 / 37 : ℝ) * (5 / 27)) (1 - (1 / 2 : ℝ) / 2) = 994 / 999 := by norm_num
    exact ⟨fun T => by simpa only [sub_zero, hρ] using h.2.2.1 T,
      by simpa only [sub_zero] using h.2.2.2⟩
  have hconv_gd : ∀ x0 : ℝ, ∀ T : ℕ,
      pageIterExpect 1 1 pOpt gComp (1 / 15) T (fun s => f s.1)
        (x0, empMean (fun i => gComp i x0)) ≤ (80 / 81 : ℝ) ^ T * f x0 := fun x0 T => by
    have h := page_nonconvex_pl_global_linear_conv (b := 1) (q := 1) (η := 1 / 15)
      hopt.1 (by norm_num) (by norm_num) le_rfl (fun i => (hLnc_pos i).le) hLip
      (by norm_num : (0 : ℝ) ≤ 15) hSmooth hPL (by norm_num : (0 : ℝ) < 5 / 27)
      (by norm_num) (by simp) (by simp [pagePLEta]) x0
    have hρ : max (1 - (1 / 15 : ℝ) * (5 / 27)) (1 - (1 : ℝ) / 2) = 80 / 81 := by norm_num
    simpa only [sub_zero, hρ] using h.2.2.1 T
  have h10x : Real.sqrt (1000000 : ℝ) = 1000 ∧ (1000000 : ℝ) ^ ((2 : ℝ) / 3) = 10000 ∧
      ((1000000 : ℝ) ^ ((2 : ℝ) / 3) * 1) / (Real.sqrt (1000000 : ℝ) * 1) = 10 := by
    have hsq : Real.sqrt (1000000 : ℝ) = 1000 := by
      rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrp : (1000000 : ℝ) ^ ((2 : ℝ) / 3) = 10000 := by
      rw [show (1000000 : ℝ) = (100 : ℝ) ^ (3 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact ⟨hsq, hrp, by rw [hsq, hrp]; norm_num⟩
  have hq0 := page_q_zero_nonconv_counterexample (η := 1 / 2) (x0 := 1) (by norm_num) (by norm_num)
  have hq0' : (∀ t : ℕ, (1 / 4 : ℝ) ≤
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) (t + 1)
          (fun s => (s.2 - s.1) ^ 2) (1, 1)) ∧
      ¬ Tendsto (fun t : ℕ =>
        pageIterExpect 1 0 (unifProb 2) ![fun x => 2 * x, fun _ => 0] (1 / 2) t
          (fun s => s.1 ^ 2 / 2) (1, 1)) atTop (𝓝 0) := by
    simpa only [show (1 / 2 : ℝ) ^ 2 * 1 ^ 2 = 1 / 4 by norm_num] using hq0
  exact ⟨hvar0, hleff, hstep_adv, hconv_half, hconv_gd, h10x, hq0'⟩

end TheoryLab.NNSubRiemannian.O59ImportancePAGE
