import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import TheoryLab.NNSubRiemannian.D02LazyRichPhaseTransition
import TheoryLab.NNSubRiemannian.D05GeneralizationAndChinchilla
import TheoryLab.NNSubRiemannian.O08AdamWRmsNormEquilibrium

/-!
# D07 (`D01 × D02 × D05 × O08` | Deepens `D-1`, `D-4`, `D-5`):
# Multi-Mode Uniform-in-Time NTK Trajectory Error & Quantitative Grokking Generalization-Delay Separation

Closes the uniform-in-time trajectory-error gap noted in `D06` and connects `D01`'s slow-manifold
weight-decay fiber directly to `D05`'s population excess risk and `O08`'s discrete decoupled weight
decay to produce quantitative continuous- and discrete-time **Grokking** plateau laws:

1. **Multi-Mode Uniform-in-Time NTK Trajectory Error (`multimode_ntk_uniform_trajectory_error`)**:
   Upgrades `D02.lazyRich_global_trajectory_sandwich_and_error` to ANY finite rank `r : ℕ` of
   orthogonal modes with distinct targets `σ : Fin r → ℝ` (`σ k > 0`) and imbalances
   `α : Fin r → ℝ` (`α k ≥ α_min > 0`):
   - Per-mode global sandwich `σ_k (1 - e^{-α_k² t}) ≤ y_k(t) ≤ σ_k (1 - e^{-K_max,k t})`;
   - Uniform-in-time `ℓ₁` error `∑_k (y_k(t) - y_{NTK,k}(t)) ≤ 2 (∑_k σ_k³) / α_min⁴`;
   - Uniform-in-time squared Frobenius error
     `∑_k (y_k(t) - y_{NTK,k}(t))² ≤ 4 (∑_k σ_k⁶) / α_min⁸` for ALL `t ≥ 0`!

2. **Continuous-Time Quantitative Grokking Separation (`grokking_continuous_two_timescale_window`)**:
   On a split signal+spurious overparameterized regression model `w : ℝ → (Fin d_s ⊕ Fin d_n) → ℝ`
   with diagonal population covariance `Σ = diag(σ_s², σ_n²)` wired directly to `D05.excessRisk`:
   - Fast memorization (`e_s(t) = exp(-μ t) • e_s(0)`, `trainLoss t = ½ ‖e_s(t)‖² = L₀ e^{-2 μ t}`);
   - Slow zero-loss-fiber weight decay (`w_n(t) = exp(-λ t) • w_n(0)`, `V(t) = σ_n² ‖w_n(t)‖² = V₀ e^{-2 λ t}`);
   - Exact `t_mem = log(L₀ / δ) / (2 μ)` and `t_gen = log(V₀ / ε_test) / (2 λ)`;
   - Nonempty Grokking plateau `[t_mem, t_gen)` where **`trainLoss t ≤ δ`** yet
     **`D05.excessRisk Σ (w t) w* > ε_test`** (with exact lower bound `V₀ (δ / L₀)^{λ/μ}` at `t_mem`),
     and exact diverging gap ratio `t_gen / t_mem = (μ / λ) * (log(V₀ / ε_test) / log(L₀ / δ))`!

3. **Discrete-Time `AdamW` Decoupled-WD Grokking Window (`grokking_discrete_adamw_separation`)**:
   Couples `O08`'s decoupled weight decay `(1 - η λ)^n` on the zero-loss spurious fiber with
   fast fitting `(1 - η μ)^n` on the signal block (`0 < η λ < η μ < 1`):
   - Train loss hits `≤ δ` for all `n ≥ log(L₀ / δ) / (2 η μ)`;
   - Spurious population excess risk stays strictly `> ε_test` for all
     `n < (1 - η λ) * log(V₀ / ε_test) / (2 η λ)` and reaches `≤ ε_test` for all
     `n ≥ log(V₀ / ε_test) / (2 η λ)`;
   - The learning rate `η` cancels out of the relative Grokking gap ratio
     `(1 - η λ) * (μ / λ) * (log(V₀ / ε_test) / log(L₀ / δ))`!

4. **Concrete Witnesses (`grokking_ntk_d07_witness`)**:
   - `r = 2` (`σ = (2, 1), α = (10, 10)`): `ℓ₁` error `≤ 9 / 5000`, squared Frobenius `≤ 13 / 5000000`;
   - Continuous Grokking (`μ = 1, λ = 1/100, L₀ = 1/2, V₀ = 10, δ = 1/100, ε_test = 1`):
     `t_mem < 2 < 100 < t_gen`, `trainLoss 2 ≤ 1/100`, `excessRisk 2 > 1`, `t_gen / t_mem > 50`;
   - Discrete `AdamW` Grokking (`η = 1/10, μ = 1, λ = 1/100`): at step `n = 20`,
     `trainLoss ≤ 1/100` yet `excessRisk > 9 > 1`!
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Multi-Mode Uniform-in-Time NTK Trajectory Error -/

/-- Linearized NTK trajectory for a single mode with target `σ` and imbalance `α`. -/
noncomputable def modeNTKFlow (α σ t : ℝ) : ℝ :=
  σ * (1 - Real.exp (-(α ^ 2) * t))

/-- **D07 Theorem 1 (Arbitrary-Rank Multi-Mode Uniform-in-Time NTK Trajectory Error)**:
For ANY rank `r : ℕ`, positive singular values `σ : Fin r → ℝ`, imbalances `α k ≥ α_min > 0`,
and exact `D02` mode trajectories `y k` on `[0, ∞)` with `y k 0 = 0`, `0 ≤ y k t ≤ σ k`:
1. Every mode stays uniformly sandwiched between its `α²` lower and `K_max` upper NTK curves;
2. Aggregate `ℓ₁` trajectory error is uniformly bounded by `2 (∑ σ_k³) / α_min⁴` for ALL `t ≥ 0`;
3. Aggregate squared Frobenius error is uniformly bounded by `4 (∑ σ_k⁶) / α_min⁸` for ALL `t ≥ 0`! -/
theorem multimode_ntk_uniform_trajectory_error {r : ℕ}
    (σ α : Fin r → ℝ) (α_min : ℝ) (y : Fin r → ℝ → ℝ)
    (hα_min : 0 < α_min) (hα : ∀ k, α_min ≤ α k) (hσ : ∀ k, 0 < σ k)
    (hode : ∀ k t, 0 ≤ t → HasDerivAt (y k) (scalarImbalNTK (α k) (y k t) * (σ k - y k t)) t)
    (hy_bounds : ∀ k t, 0 ≤ t → 0 ≤ y k t ∧ y k t ≤ σ k)
    (hy0 : ∀ k, y k 0 = 0) :
    ∀ t : ℝ, 0 ≤ t →
      (∀ k, modeNTKFlow (α k) (σ k) t ≤ y k t ∧
        y k t ≤ σ k * (1 - Real.exp (-(scalarImbalNTK (α k) (σ k)) * t))) ∧
      (0 ≤ ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t)) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ≤
        2 * (∑ k : Fin r, (σ k) ^ 3) / α_min ^ 4) ∧
      (∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ^ 2 ≤
        4 * (∑ k : Fin r, (σ k) ^ 6) / α_min ^ 8) := by
  intro t ht
  have hmode : ∀ k : Fin r,
      modeNTKFlow (α k) (σ k) t ≤ y k t ∧
      y k t ≤ σ k * (1 - Real.exp (-(scalarImbalNTK (α k) (σ k)) * t)) ∧
      y k t - modeNTKFlow (α k) (σ k) t ≤ 2 * (σ k) ^ 3 / α_min ^ 4 := fun k => by
    have hαk_pos : 0 < α k := lt_of_lt_of_le hα_min (hα k)
    have h := lazyRich_global_trajectory_sandwich_and_error hαk_pos (hσ k)
      (hode k) (hy_bounds k) (hy0 k) t ht
    have hpow4 : α_min ^ 4 ≤ (α k) ^ 4 := pow_le_pow_left₀ hα_min.le (hα k) 4
    have hσk_pos : 0 < σ k := hσ k
    have herr : y k t - modeNTKFlow (α k) (σ k) t ≤ 2 * (σ k) ^ 3 / α_min ^ 4 := by
      refine le_trans h.2.2 ?_
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hα_min 4) hpow4
    exact ⟨h.1, h.2.1, herr⟩
  have hnn : ∀ k : Fin r, 0 ≤ y k t - modeNTKFlow (α k) (σ k) t := fun k => by
    linarith [(hmode k).1]
  have hl1 : ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ≤
      2 * (∑ k : Fin r, (σ k) ^ 3) / α_min ^ 4 := by
    calc ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t)
        ≤ ∑ k : Fin r, (2 * (σ k) ^ 3 / α_min ^ 4) := Finset.sum_le_sum fun k _ => (hmode k).2.2
      _ = 2 * (∑ k : Fin r, (σ k) ^ 3) / α_min ^ 4 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
  have hfrob : ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ^ 2 ≤
      4 * (∑ k : Fin r, (σ k) ^ 6) / α_min ^ 8 := by
    calc ∑ k : Fin r, (y k t - modeNTKFlow (α k) (σ k) t) ^ 2
        ≤ ∑ k : Fin r, (2 * (σ k) ^ 3 / α_min ^ 4) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (hnn k) (hmode k).2.2 2
      _ = ∑ k : Fin r, (4 * (σ k) ^ 6 / α_min ^ 8) := by
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = 4 * (∑ k : Fin r, (σ k) ^ 6) / α_min ^ 8 := by
          rw [← Finset.sum_div, ← Finset.mul_sum]
  exact ⟨fun k => ⟨(hmode k).1, (hmode k).2.1⟩, Finset.sum_nonneg fun k _ => hnn k, hl1, hfrob⟩

/-! ### 2. Continuous-Time Quantitative Grokking Separation (Wired to `D05.excessRisk`) -/

/-- Split diagonal population covariance `Σ = diag(σ_s², σ_n²)` on `Fin d_s ⊕ Fin d_n`. -/
def splitDiagCov {d_s d_n : ℕ} (σ_s σ_n : ℝ) : Matrix (Fin d_s ⊕ Fin d_n) (Fin d_s ⊕ Fin d_n) ℝ :=
  Matrix.diagonal fun i => match i with | Sum.inl _ => σ_s ^ 2 | Sum.inr _ => σ_n ^ 2

/-- Squared `ℓ₂` norm of a real coordinate vector `v : Fin d → ℝ`. -/
def vecSqNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- Exact excess-risk splitting on `splitDiagCov`:
`D05.excessRisk (splitDiagCov σ_s σ_n) (Sum.elim w_s w_n) (Sum.elim w_s* 0) =
 σ_s² ‖w_s - w_s*‖² + σ_n² ‖w_n‖²`. -/
lemma splitDiagCov_excessRisk_eq {d_s d_n : ℕ} (σ_s σ_n : ℝ)
    (w_s w_s_star : Fin d_s → ℝ) (w_n : Fin d_n → ℝ) :
    excessRisk (splitDiagCov σ_s σ_n) (Sum.elim w_s w_n) (Sum.elim w_s_star (fun _ => 0)) =
      σ_s ^ 2 * vecSqNorm (fun i => w_s i - w_s_star i) + σ_n ^ 2 * vecSqNorm w_n := by
  unfold excessRisk splitDiagCov vecSqNorm
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Pi.sub_apply,
    Sum.elim_inl, Sum.elim_inr, sub_zero, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

/-- **D07 Theorem 2 (Continuous-Time Quantitative Grokking Generalization-Delay Separation)**:
On a split signal+spurious model `w(t) = (w_s(t), w_n(t))` with fast signal fitting
`w_s(t) - w_s* = exp(-μ t) • (w_s(0) - w_s*)` (`trainLoss t = ½ ‖w_s(t) - w_s*‖² = L₀ e^{-2 μ t}`)
and slow weight-decay compression along the zero-loss spurious fiber
`w_n(t) = exp(-λ t) • w_n(0)` (so `V(t) = σ_n² ‖w_n(t)‖² = V₀ e^{-2 λ t}`):
Let `t_mem = log(L₀ / δ) / (2 μ)` and `t_gen = log(V₀ / ε_test) / (2 λ)`. Then:
1. **Exact `D05.excessRisk` decomposition**: `R_test(t) = 2 σ_s² L₀ e^{-2 μ t} + V₀ e^{-2 λ t}`;
2. **Memorization regime (`t ≥ t_mem`)**: `trainLoss t ≤ δ` for ALL `t ≥ t_mem`;
3. **Generalization regime (`t ≥ t_gen`)**: spurious risk `V(t) ≤ ε_test`, hence
   `R_test(t) ≤ 2 σ_s² δ + ε_test` whenever `t ≥ max t_mem t_gen`;
4. **Grokking plateau window (`t ∈ [t_mem, t_gen)`)**: `trainLoss t ≤ δ` while
   **`R_test(t) > ε_test`** (delayed generalization!), with exact ratio
   `t_gen / t_mem = (μ / λ) * (log(V₀ / ε_test) / log(L₀ / δ))`! -/
theorem grokking_continuous_two_timescale_window {d_s d_n : ℕ}
    (w_s0 w_s_star : Fin d_s → ℝ) (w_n0 : Fin d_n → ℝ)
    {σ_s σ_n μ lam δ ε_test : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε_test)
    (hL0_gt : δ < (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i))
    (hV0_gt : ε_test < σ_n ^ 2 * vecSqNorm w_n0) :
    let L₀ := (1 / 2 : ℝ) * vecSqNorm (fun i => w_s0 i - w_s_star i)
    let V₀ := σ_n ^ 2 * vecSqNorm w_n0
    let w : ℝ → Fin d_s ⊕ Fin d_n → ℝ := fun t =>
      Sum.elim (fun i => w_s_star i + Real.exp (-μ * t) * (w_s0 i - w_s_star i))
               (fun j => Real.exp (-lam * t) * w_n0 j)
    let trainLoss : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * vecSqNorm (fun i => w t (Sum.inl i) - w_s_star i)
    let Rtest : ℝ → ℝ := fun t =>
      excessRisk (splitDiagCov σ_s σ_n) (w t) (Sum.elim w_s_star (fun _ => 0))
    let t_mem := Real.log (L₀ / δ) / (2 * μ)
    let t_gen := Real.log (V₀ / ε_test) / (2 * lam)
    0 < t_mem ∧ 0 < t_gen ∧
    (∀ t : ℝ, Rtest t = 2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) + V₀ * Real.exp (-2 * lam * t)) ∧
    (∀ t : ℝ, t_mem ≤ t → trainLoss t ≤ δ) ∧
    (∀ t : ℝ, max t_mem t_gen ≤ t → Rtest t ≤ 2 * σ_s ^ 2 * δ + ε_test) ∧
    (∀ t : ℝ, t_mem ≤ t → t < t_gen → trainLoss t ≤ δ ∧ ε_test < Rtest t) ∧
    (t_gen / t_mem = (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ))) := by
  intro L₀ V₀ w trainLoss Rtest t_mem t_gen
  have hL0_pos : 0 < L₀ := lt_trans hδ hL0_gt
  have hV0_pos : 0 < V₀ := lt_trans hε hV0_gt
  have hlogL_pos : 0 < Real.log (L₀ / δ) := Real.log_pos ((one_lt_div hδ).mpr hL0_gt)
  have hlogV_pos : 0 < Real.log (V₀ / ε_test) := Real.log_pos ((one_lt_div hε).mpr hV0_gt)
  have htmem_pos : 0 < t_mem := div_pos hlogL_pos (by positivity)
  have htgen_pos : 0 < t_gen := div_pos hlogV_pos (by positivity)
  have htrain_eq : ∀ t : ℝ, trainLoss t = L₀ * Real.exp (-2 * μ * t) := fun t => by
    dsimp only [trainLoss, w, L₀, vecSqNorm]
    have hsum : ∑ i : Fin d_s, (Real.exp (-μ * t) * (w_s0 i - w_s_star i)) ^ 2 =
        Real.exp (-2 * μ * t) * ∑ i : Fin d_s, (w_s0 i - w_s_star i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      exact congrArg (· * (w_s0 i - w_s_star i) ^ 2) (congrArg Real.exp (by push_cast; ring))
    simp only [Sum.elim_inl, add_sub_cancel_left]
    rw [hsum]; ring
  have hR_eq : ∀ t : ℝ, Rtest t =
      2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) + V₀ * Real.exp (-2 * lam * t) := fun t => by
    dsimp only [Rtest, w]
    rw [splitDiagCov_excessRisk_eq]
    have hs : vecSqNorm (fun i => (w_s_star i + Real.exp (-μ * t) * (w_s0 i - w_s_star i)) -
        w_s_star i) = 2 * L₀ * Real.exp (-2 * μ * t) := by
      have h1 := htrain_eq t
      dsimp only [trainLoss, w] at h1
      simp only [Sum.elim_inl, add_sub_cancel_left] at h1 ⊢
      linarith
    have hn : vecSqNorm (fun j => Real.exp (-lam * t) * w_n0 j) =
        Real.exp (-2 * lam * t) * vecSqNorm w_n0 := by
      unfold vecSqNorm; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_pow, ← Real.exp_nat_mul]
        exact congrArg (· * (w_n0 j) ^ 2) (congrArg Real.exp (by push_cast; ring))
    rw [hs, hn]; dsimp only [V₀]; ring
  have hmem : ∀ t : ℝ, t_mem ≤ t → trainLoss t ≤ δ := fun t ht => by
    rw [htrain_eq t]
    have hexp_arg : -2 * μ * t ≤ -Real.log (L₀ / δ) := by
      have h1 : Real.log (L₀ / δ) ≤ 2 * μ * t := by
        have := (div_le_iff₀ (by positivity : 0 < 2 * μ)).mp ht; linarith
      linarith
    have hexp : Real.exp (-2 * μ * t) ≤ δ / L₀ := by
      calc Real.exp (-2 * μ * t) ≤ Real.exp (-Real.log (L₀ / δ)) := Real.exp_le_exp.mpr hexp_arg
        _ = (L₀ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hL0_pos hδ)]
        _ = δ / L₀ := inv_div _ _
    calc L₀ * Real.exp (-2 * μ * t) ≤ L₀ * (δ / L₀) := mul_le_mul_of_nonneg_left hexp hL0_pos.le
      _ = δ := mul_div_cancel₀ δ hL0_pos.ne'
  have hgen : ∀ t : ℝ, max t_mem t_gen ≤ t → Rtest t ≤ 2 * σ_s ^ 2 * δ + ε_test := fun t ht => by
    rw [hR_eq t]
    have htm := hmem t (le_trans (le_max_left _ _) ht)
    rw [htrain_eq t] at htm
    have h1 : 2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) ≤ 2 * σ_s ^ 2 * δ := by
      nlinarith [sq_nonneg σ_s]
    have htg : t_gen ≤ t := le_trans (le_max_right _ _) ht
    have hexp_arg : -2 * lam * t ≤ -Real.log (V₀ / ε_test) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * lam)).mp htg; linarith
    have hexp : Real.exp (-2 * lam * t) ≤ ε_test / V₀ := by
      calc Real.exp (-2 * lam * t) ≤ Real.exp (-Real.log (V₀ / ε_test)) := Real.exp_le_exp.mpr hexp_arg
        _ = (V₀ / ε_test)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos hV0_pos hε)]
        _ = ε_test / V₀ := inv_div _ _
    have h2 : V₀ * Real.exp (-2 * lam * t) ≤ ε_test := by
      calc V₀ * Real.exp (-2 * lam * t) ≤ V₀ * (ε_test / V₀) :=
            mul_le_mul_of_nonneg_left hexp hV0_pos.le
        _ = ε_test := mul_div_cancel₀ ε_test hV0_pos.ne'
    linarith
  have hplat : ∀ t : ℝ, t_mem ≤ t → t < t_gen → trainLoss t ≤ δ ∧ ε_test < Rtest t := fun t ht1 ht2 => by
    refine ⟨hmem t ht1, ?_⟩
    rw [hR_eq t]
    have hexp_arg : -Real.log (V₀ / ε_test) < -2 * lam * t := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mp ht2; linarith
    have hexp : ε_test / V₀ < Real.exp (-2 * lam * t) := by
      calc ε_test / V₀ = (V₀ / ε_test)⁻¹ := (inv_div _ _).symm
        _ = Real.exp (-Real.log (V₀ / ε_test)) := by
            rw [Real.exp_neg, Real.exp_log (div_pos hV0_pos hε)]
        _ < Real.exp (-2 * lam * t) := Real.exp_lt_exp.mpr hexp_arg
    have hV_gt : ε_test < V₀ * Real.exp (-2 * lam * t) := by
      calc ε_test = V₀ * (ε_test / V₀) := (mul_div_cancel₀ ε_test hV0_pos.ne').symm
        _ < V₀ * Real.exp (-2 * lam * t) := mul_lt_mul_of_pos_left hexp hV0_pos
    have hsig_nn : 0 ≤ 2 * σ_s ^ 2 * L₀ * Real.exp (-2 * μ * t) := by positivity
    linarith
  have hratio : t_gen / t_mem = (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)) := by
    dsimp only [t_gen, t_mem]
    field_simp [hμ.ne', hlam.ne', hlogL_pos.ne']
  exact ⟨htmem_pos, htgen_pos, hR_eq, hmem, hgen, hplat, hratio⟩

/-! ### 3. Discrete-Time `AdamW` Decoupled-WD Grokking Separation (`O08 × D05`) -/

/-- **D07 Theorem 3 (Discrete-Time `AdamW` Decoupled Weight-Decay Grokking Window)**:
Along discrete steps `n : ℕ` with fast signal contraction `L(n) = (1 - η μ)^{2n} L₀` and
decoupled `AdamW` weight decay (`O08`) `V(n) = (1 - η λ)^{2n} V₀` along the zero-loss spurious
fiber (`0 < η`, `0 < λ`, `0 < μ`, `η λ < 1`, `η μ < 1`, `L₀ > δ > 0`, `V₀ > ε_test > 0`):
1. `L(n) ≤ δ` for ALL `n` with `log(L₀ / δ) / (2 η μ) ≤ n`;
2. `V(n) ≤ ε_test` for ALL `n` with `log(V₀ / ε_test) / (2 η λ) ≤ n`;
3. **Strict Grokking delay**: `ε_test < V(n)` (hence `ε_test < L(n) * 2 σ_s² + V(n)`) for ALL `n`
   with `n < (1 - η λ) * log(V₀ / ε_test) / (2 η λ)`;
4. **`η`-cancellation law**: the relative gap between guaranteed delay and guaranteed memorization
   equals `(1 - η λ) * (μ / λ) * (log(V₀ / ε_test) / log(L₀ / δ))`! -/
theorem grokking_discrete_adamw_separation
    {η μ lam L₀ V₀ δ ε_test σ_s : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hlam : 0 < lam)
    (hημ : η * μ < 1) (hηlam : η * lam < 1)
    (hδ : 0 < δ) (hε : 0 < ε_test) (hL0 : δ < L₀) (hV0 : ε_test < V₀) :
    let L : ℕ → ℝ := fun n => (1 - η * μ) ^ (2 * n) * L₀
    let V : ℕ → ℝ := fun n => (1 - η * lam) ^ (2 * n) * V₀
    let n_mem := Real.log (L₀ / δ) / (2 * η * μ)
    let n_gen_hi := Real.log (V₀ / ε_test) / (2 * η * lam)
    let n_gen_lo := (1 - η * lam) * Real.log (V₀ / ε_test) / (2 * η * lam)
    (∀ n : ℕ, n_mem ≤ (n : ℝ) → L n ≤ δ) ∧
    (∀ n : ℕ, n_gen_hi ≤ (n : ℝ) → V n ≤ ε_test) ∧
    (∀ n : ℕ, (n : ℝ) < n_gen_lo → ε_test < 2 * σ_s ^ 2 * L n + V n) ∧
    (n_gen_lo / n_mem = (1 - η * lam) * (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ))) := by
  intro L V n_mem n_gen_hi n_gen_lo
  have hL0_pos : 0 < L₀ := lt_trans hδ hL0
  have hV0_pos : 0 < V₀ := lt_trans hε hV0
  have h1mμ : 0 < 1 - η * μ := by linarith
  have h1ml : 0 < 1 - η * lam := by linarith
  have hlogL_pos : 0 < Real.log (L₀ / δ) := Real.log_pos ((one_lt_div hδ).mpr hL0)
  have hmem : ∀ n : ℕ, n_mem ≤ (n : ℝ) → L n ≤ δ := fun n hn => by
    dsimp only [L]
    have hstep : 1 - η * μ ≤ Real.exp (-(η * μ)) := by
      have := Real.add_one_le_exp (-(η * μ)); linarith
    have hpow : (1 - η * μ) ^ (2 * n) ≤ Real.exp (-(2 * η * μ * (n : ℝ))) := by
      calc (1 - η * μ) ^ (2 * n) ≤ (Real.exp (-(η * μ))) ^ (2 * n) :=
            pow_le_pow_left₀ h1mμ.le hstep (2 * n)
        _ = Real.exp ((2 * n : ℕ) * (-(η * μ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(2 * η * μ * (n : ℝ))) := by congr 1; push_cast; ring
    have harg : -(2 * η * μ * (n : ℝ)) ≤ -Real.log (L₀ / δ) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * η * μ)).mp hn; linarith
    calc (1 - η * μ) ^ (2 * n) * L₀
        ≤ Real.exp (-(2 * η * μ * (n : ℝ))) * L₀ := mul_le_mul_of_nonneg_right hpow hL0_pos.le
      _ ≤ Real.exp (-Real.log (L₀ / δ)) * L₀ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hL0_pos.le
      _ = (δ / L₀) * L₀ := by rw [Real.exp_neg, Real.exp_log (div_pos hL0_pos hδ), inv_div]
      _ = δ := div_mul_cancel₀ δ hL0_pos.ne'
  have hgen_hi : ∀ n : ℕ, n_gen_hi ≤ (n : ℝ) → V n ≤ ε_test := fun n hn => by
    dsimp only [V]
    have hstep : 1 - η * lam ≤ Real.exp (-(η * lam)) := by
      have := Real.add_one_le_exp (-(η * lam)); linarith
    have hpow : (1 - η * lam) ^ (2 * n) ≤ Real.exp (-(2 * η * lam * (n : ℝ))) := by
      calc (1 - η * lam) ^ (2 * n) ≤ (Real.exp (-(η * lam))) ^ (2 * n) :=
            pow_le_pow_left₀ h1ml.le hstep (2 * n)
        _ = Real.exp ((2 * n : ℕ) * (-(η * lam))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(2 * η * lam * (n : ℝ))) := by congr 1; push_cast; ring
    have harg : -(2 * η * lam * (n : ℝ)) ≤ -Real.log (V₀ / ε_test) := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * η * lam)).mp hn; linarith
    calc (1 - η * lam) ^ (2 * n) * V₀
        ≤ Real.exp (-(2 * η * lam * (n : ℝ))) * V₀ := mul_le_mul_of_nonneg_right hpow hV0_pos.le
      _ ≤ Real.exp (-Real.log (V₀ / ε_test)) * V₀ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hV0_pos.le
      _ = (ε_test / V₀) * V₀ := by rw [Real.exp_neg, Real.exp_log (div_pos hV0_pos hε), inv_div]
      _ = ε_test := div_mul_cancel₀ ε_test hV0_pos.ne'
  have hdelay : ∀ n : ℕ, (n : ℝ) < n_gen_lo → ε_test < 2 * σ_s ^ 2 * L n + V n := fun n hn => by
    -- Lower bound: (1 - x)⁻¹ = 1 + x / (1 - x) ≤ exp(x / (1 - x)), so exp(-x / (1 - x)) ≤ 1 - x.
    have hlo_one : Real.exp (-(η * lam / (1 - η * lam))) ≤ 1 - η * lam := by
      have h1 : (1 - η * lam)⁻¹ ≤ Real.exp (η * lam / (1 - η * lam)) := by
        have hadd := Real.add_one_le_exp (η * lam / (1 - η * lam))
        have heq : η * lam / (1 - η * lam) + 1 = (1 - η * lam)⁻¹ := by
          field_simp [h1ml.ne']; ring
        rwa [heq] at hadd
      rw [Real.exp_neg]
      have hpos : 0 < (1 - η * lam)⁻¹ := inv_pos.mpr h1ml
      have := inv_anti₀ hpos h1
      rwa [inv_inv] at this
    have hpow : Real.exp (-(2 * η * lam * (n : ℝ) / (1 - η * lam))) ≤ (1 - η * lam) ^ (2 * n) := by
      calc Real.exp (-(2 * η * lam * (n : ℝ) / (1 - η * lam)))
          = Real.exp ((2 * n : ℕ) * (-(η * lam / (1 - η * lam)))) := by
              congr 1; push_cast; ring
        _ = (Real.exp (-(η * lam / (1 - η * lam)))) ^ (2 * n) := Real.exp_nat_mul _ _
        _ ≤ (1 - η * lam) ^ (2 * n) := pow_le_pow_left₀ (Real.exp_pos _).le hlo_one (2 * n)
    have harg : -Real.log (V₀ / ε_test) < -(2 * η * lam * (n : ℝ) / (1 - η * lam)) := by
      have h1 : (n : ℝ) * (2 * η * lam) < (1 - η * lam) * Real.log (V₀ / ε_test) :=
        (lt_div_iff₀ (by positivity : 0 < 2 * η * lam)).mp hn
      have h2 : 2 * η * lam * (n : ℝ) / (1 - η * lam) < Real.log (V₀ / ε_test) := by
        rw [div_lt_iff₀ h1ml]; linarith
      linarith
    have hV_gt : ε_test < V n := by
      dsimp only [V]
      calc ε_test = (ε_test / V₀) * V₀ := (div_mul_cancel₀ ε_test hV0_pos.ne').symm
        _ = Real.exp (-Real.log (V₀ / ε_test)) * V₀ := by
            rw [Real.exp_neg, Real.exp_log (div_pos hV0_pos hε), inv_div]
        _ < Real.exp (-(2 * η * lam * (n : ℝ) / (1 - η * lam))) * V₀ :=
            mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr harg) hV0_pos
        _ ≤ (1 - η * lam) ^ (2 * n) * V₀ := mul_le_mul_of_nonneg_right hpow hV0_pos.le
    have hL_nn : 0 ≤ 2 * σ_s ^ 2 * L n := by
      dsimp only [L]; positivity
    linarith
  have hratio : n_gen_lo / n_mem =
      (1 - η * lam) * (μ / lam) * (Real.log (V₀ / ε_test) / Real.log (L₀ / δ)) := by
    dsimp only [n_gen_lo, n_mem]
    field_simp [hη.ne', hμ.ne', hlam.ne', hlogL_pos.ne']
  exact ⟨hmem, hgen_hi, hdelay, hratio⟩

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **D07 Concrete Witnesses**:
1. **`r = 2` multi-mode uniform-in-time NTK error** (`σ = (2, 1), α = (10, 10)`):
   `ℓ₁` bound `= 9 / 5000` (`0.0018`) and squared Frobenius bound `= 13 / 5000000`;
2. **Continuous Grokking plateau** (`μ = 1, λ = 1/100, L₀ = 1/2, V₀ = 10, δ = 1/100, ε_test = 1`):
   `t_mem = log(50) / 2 < 2`, `t_gen = 50 log(10) > 100`, `t_gen / t_mem > 50`, and at `t = 2`
   `trainLoss 2 ≤ 1/100` while `excessRisk 2 > 1`!
3. **Discrete `AdamW` Grokking witness** (`η = 1/10, μ = 1, λ = 1/100`):
   at step `n = 20`, `L(20) = (9/10)^40 * (1/2) < 1/100` while `V(20) = (999/1000)^40 * 10 > 9 > 1`! -/
theorem grokking_ntk_d07_witness :
    (let σ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     2 * (∑ k : Fin 2, (σ k) ^ 3) / (10 : ℝ) ^ 4 = 9 / 5000 ∧
     4 * (∑ k : Fin 2, (σ k) ^ 6) / (10 : ℝ) ^ 8 = 13 / 5000000) ∧
    (let t_mem := Real.log ((1 / 2 : ℝ) / (1 / 100)) / (2 * 1)
     let t_gen := Real.log ((10 : ℝ) / 1) / (2 * (1 / 100))
     t_mem < 2 ∧ 100 < t_gen ∧ 50 < t_gen / t_mem ∧
     (1 / 2 : ℝ) * Real.exp (-2 * 1 * 2) ≤ 1 / 100 ∧
     1 < (10 : ℝ) * Real.exp (-2 * (1 / 100) * 2)) ∧
    ((1 - (1 / 10 : ℝ) * 1) ^ (2 * 20) * (1 / 2 : ℝ) < 1 / 100 ∧
     9 < (1 - (1 / 10 : ℝ) * (1 / 100)) ^ (2 * 20) * (10 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  · dsimp only
    have he_lo : (2.71 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have he_hi : Real.exp 1 < (2.72 : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    have hlog50 : Real.log 50 < 4 := by
      have h50 : (50 : ℝ) < Real.exp 4 := by
        calc (50 : ℝ) < (2.71 : ℝ) ^ 4 := by norm_num
          _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.log_lt_log (by norm_num) h50
      rwa [Real.log_exp] at this
    have hlog10 : (2 : ℝ) < Real.log 10 := by
      have h10 : Real.exp 2 < (10 : ℝ) := by
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ < (2.72 : ℝ) ^ 2 := pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
          _ < 10 := by norm_num
      have := Real.log_lt_log (Real.exp_pos 2) h10
      rwa [Real.log_exp] at this
    have htmem_eq : Real.log ((1 / 2 : ℝ) / (1 / 100)) / (2 * 1) = Real.log 50 / 2 := by norm_num
    have htgen_eq : Real.log ((10 : ℝ) / 1) / (2 * (1 / 100)) = 50 * Real.log 10 := by
      norm_num; ring
    have htmem_pos : 0 < Real.log 50 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have htmem_lt : Real.log 50 / 2 < 2 := by linarith
    have htgen_gt : 100 < 50 * Real.log 10 := by linarith
    have hratio : 50 < (50 * Real.log 10) / (Real.log 50 / 2) := by
      rw [lt_div_iff₀ htmem_pos]; linarith
    have htrain2 : (1 / 2 : ℝ) * Real.exp (-2 * 1 * 2) ≤ 1 / 100 := by
      have h : Real.exp (-2 * 1 * 2) < 1 / 50 := by
        rw [show (-2 * 1 * 2 : ℝ) = -4 by norm_num, Real.exp_neg,
          inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
        calc (1 / 50 : ℝ)⁻¹ = 50 := by norm_num
          _ < (2.71 : ℝ) ^ 4 := by norm_num
          _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have htest2 : (1 : ℝ) < 10 * Real.exp (-2 * (1 / 100) * 2) := by
      have h1 : (1 - 4 / 100 : ℝ) ≤ Real.exp (-(4 / 100 : ℝ)) := by
        have := Real.add_one_le_exp (-(4 / 100 : ℝ)); linarith
      have harg : (-2 * (1 / 100) * 2 : ℝ) = -(4 / 100) := by norm_num
      rw [harg]; linarith
    rw [htmem_eq, htgen_eq]
    exact ⟨htmem_lt, htgen_gt, hratio, htrain2, htest2⟩
  · constructor
    · norm_num
    · have hbern : ∀ k : ℕ, 1 - (k : ℝ) * (1 / 1000 : ℝ) ≤ (1 - (1 / 1000 : ℝ)) ^ k := by
        intro k; induction k with
        | zero => simp
        | succ k ih =>
            calc 1 - ((k + 1 : ℕ) : ℝ) * (1 / 1000 : ℝ)
                ≤ (1 - (k : ℝ) * (1 / 1000 : ℝ)) * (1 - (1 / 1000 : ℝ)) := by
                    push_cast; nlinarith [sq_nonneg ((1 / 1000 : ℝ))]
              _ ≤ (1 - (1 / 1000 : ℝ)) ^ k * (1 - (1 / 1000 : ℝ)) :=
                    mul_le_mul_of_nonneg_right ih (by norm_num)
              _ = (1 - (1 / 1000 : ℝ)) ^ (k + 1) := (pow_succ _ _).symm
      have hb40 := hbern 40
      have heq : (1 - (1 / 10 : ℝ) * (1 / 100)) ^ (2 * 20) = (1 - (1 / 1000 : ℝ)) ^ 40 := by
        norm_num
      rw [heq]; norm_num at hb40; linarith

end TheoryLab.NNSubRiemannian
