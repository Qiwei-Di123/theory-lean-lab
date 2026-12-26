import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O08AdamWRmsNormEquilibrium

/-!
# D09 (`D04 × D05 × O01 × M04` | Deepens `D-3`, `D-4`, `D-5`):
# `SWA` vs. `EMA` Variance-Reduction Crossover & Exact Optimal Ridge Double-Descent Suppression

Formalizes two core generalization & late-stage dynamics laws bridging `O01`/`O08` and `D04`/`D05`:

1. **`SWA` vs. `EMA` Finite-Sample Noise-Variance Reduction & Crossover (`uncorrelated_linear_var`,
   `swa_vs_ema_variance_crossover`, `ar1_bias_variance_exact`)**:
   - Over ANY finite weighted probability ensemble `(S, p)` (`p ≥ 0, ∑ p = 1`) and `K` pairwise
     uncorrelated zero-mean shocks `ξ_k` of variance `σ²`, proves the exact linear-combination
     variance law `Var(∑_{k<K} w_k ξ_k) = (∑_{k<K} w_k²) σ²`.
   - Specializes to uniform tail-averaging (`SWA`, Izmailov et al. 2018): exact variance `σ² / K`.
   - Specializes to zero-initialized `EMA` (`O08.emaIter β 0`): exact variance
     `((1 - β) / (1 + β)) * (1 - β^{2K}) * σ²`, strictly below the asymptotic floor
     `((1 - β) / (1 + β)) * σ²` for `0 < β < 1` and converging to it as `K → ∞`.
   - Proves the exact effective-window crossover: `σ² / K < ((1 - β) / (1 + β)) σ² ↔ (1 + β)/(1 - β) < K`.
   - Proves the exact contractive `AR(1)` / noisy-GD bias-variance decomposition
     `Var(w_K - w*) = (1 - α)^{2K} (w₀ - w*)² + (α / (2 - α)) (1 - (1 - α)^{2K}) σ²`
     directly reusing `O08.emaIter`.

2. **Exact Spectral Ridge Optimal Regularization & Double-Descent Suppression (`ridgeRisk_hasDerivAt`,
   `ridgeRisk_global_opt_identity`, `ridgeRisk_anisotropic_beats_interp`)**:
   - On ANY finite orthogonal eigenbasis `(s_k > 0, b_k² ≥ 0)` with noise variance `σ² ≥ 0`,
     analyzes exact Ridge risk `R_ridge(λ) = ∑_k (λ² b_k² + σ² s_k) / (s_k + λ)²`.
   - Proves exact closed-form derivative `R_ridge'(λ) = 2 ∑_k s_k (λ b_k² - σ²) / (s_k + λ)³`,
     giving `R_ridge'(0) = -2 σ² ∑_k 1 / s_k² < 0` whenever `σ² > 0` and `d > 0` (any sufficiently
     small `λ > 0` strictly improves over unregularized min-norm interpolation!).
   - Proves the exact algebraic global-optimality identity per mode:
     `modeRidgeRisk s bsq σsq lam - (σsq * bsq) / (s * bsq + σsq) = s * (lam * bsq - σsq)² / ((s + lam)² * (s * bsq + σsq))`.
   - Deduces that for isotropic signal energy `b_k² = b² > 0`, **`λ* = σ² / b²`** is the **unique**
     global minimizer over `[0, ∞)` (completely independent of the eigenvalues `s_k`!), uniformly
     bounded by `∑_k b²` even as `s_k → 0⁺` (eliminating the `1/s_k` double-descent blow-up of
     `λ = 0` interpolation!), and strictly beating both `R_ridge(0)` and `R_ridge(∞)`.

3. **Concrete Quantitative Witnesses (`swa_ridge_d09_witness`)**:
   - `β = 99/100` (`(1 + β)/(1 - β) = 199`): exact crossover between `K = 100` (`SWA > EMA floor`)
     and `K = 200` (`SWA < EMA floor`);
   - `d = 2` ill-conditioned spectrum `s = (1, 1/100), b² = 1, σ² = 1/4`: unregularized interpolation
     `R(0) = 101/4 = 25.25` vs. optimal Ridge `R(1/4) = 151/130 < 2` (`> 20×` suppression!).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `SWA` vs. `EMA` Finite-Sample Noise-Variance Reduction & Crossover -/

section SWAVsEMA

/-- Ensemble second moment `∑_ω p_ω X_ω²` (variance when `X` has zero ensemble mean). -/
def ensVar {S : Type*} [Fintype S] (p : S → ℝ) (X : S → ℝ) : ℝ :=
  ∑ ω : S, p ω * (X ω) ^ 2

/-- Uniform tail-average (`SWA` / Polyak–Ruppert averaging) over `K` iterates. -/
noncomputable def swaAvg (g : ℕ → ℝ) (K : ℕ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, g k

/-- Asymptotic `EMA` variance-reduction factor `(1 - β) / (1 + β)`. -/
noncomputable def emaVarFactor (β : ℝ) : ℝ :=
  (1 - β) / (1 + β)

/-- Exact finite-horizon `EMA` variance-reduction factor `((1 - β) / (1 + β)) * (1 - β^{2K})`. -/
noncomputable def emaVarFactorFinite (β : ℝ) (K : ℕ) : ℝ :=
  emaVarFactor β * (1 - β ^ (2 * K))

/-- **D09 Lemma 1a (Exact Variance of Uncorrelated Linear Combinations)**:
For any finite weighted ensemble `(S, p)` and pairwise uncorrelated shocks `ξ_k` with variance `σsq`,
`ensVar p (fun ω => ∑_{k < K} w_k ξ_k ω) = (∑_{k < K} w_k²) * σsq`. -/
theorem uncorrelated_linear_var {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) (σsq : ℝ) (K : ℕ) (w : ℕ → ℝ)
    (hvar : ∀ k, k < K → ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i < K → j < K → i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ensVar p (fun ω => ∑ k ∈ Finset.range K, w k * ξ k ω) =
      (∑ k ∈ Finset.range K, (w k) ^ 2) * σsq := by
  unfold ensVar
  have hexp : ∀ ω : S, p ω * (∑ k ∈ Finset.range K, w k * ξ k ω) ^ 2 =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (w i * w j) * (p ω * (ξ i ω * ξ j ω)) := fun ω => by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc ∑ i ∈ Finset.range K, ∑ ω : S, ∑ j ∈ Finset.range K,
          (w i * w j) * (p ω * (ξ i ω * ξ j ω))
      = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          (w i * w j) * (∑ ω : S, p ω * (ξ i ω * ξ j ω)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i ∈ Finset.range K, (w i) ^ 2 * σsq := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiK : i < K := Finset.mem_range.mp hi
            rw [← Finset.add_sum_erase _ _ hi]
            have hrest : ∑ j ∈ (Finset.range K).erase i,
                (w i * w j) * (∑ ω : S, p ω * (ξ i ω * ξ j ω)) = 0 :=
              Finset.sum_eq_zero fun j hj => by
                have hji : j ≠ i := Finset.ne_of_mem_erase hj
                have hjK : j < K := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
                rw [hcov i j hiK hjK hji.symm, mul_zero]
            rw [hrest, add_zero]
            have hdiag : ∑ ω : S, p ω * (ξ i ω * ξ i ω) = σsq := by
              have hv := hvar i hiK
              unfold ensVar at hv
              simpa only [sq] using hv
            rw [hdiag]; ring
    _ = (∑ i ∈ Finset.range K, (w i) ^ 2) * σsq := (Finset.sum_mul _ _ _).symm

/-- Exact squared-weight sum of zero-initialized `EMA`:
`(1 - β)² ∑_{k < K} β^{2(K-1-k)} = ((1 - β) / (1 + β)) * (1 - β^{2K})`. -/
lemma ema_weight_sq_sum {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 - β) * β ^ (K - 1 - k)) ^ 2 = emaVarFactorFinite β K := by
  have hterm : ∀ k ∈ Finset.range K,
      ((1 - β) * β ^ (K - 1 - k)) ^ 2 = (1 - β) ^ 2 * (β ^ 2) ^ (K - 1 - k) := fun k _ => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (K - 1 - k)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrev : ∑ k ∈ Finset.range K, (β ^ 2) ^ (K - 1 - k) = ∑ j ∈ Finset.range K, (β ^ 2) ^ j := by
    refine Finset.sum_bij (fun k _ => K - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; dsimp only at heq; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨K - 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro k _; rfl
  have hβsq_lt : β ^ 2 < 1 := by nlinarith
  have hne : β ^ 2 - 1 ≠ 0 := by linarith
  have h1p : 1 + β ≠ 0 := by linarith
  rw [hrev, geom_sum_eq (ne_of_lt hβsq_lt)]
  unfold emaVarFactorFinite emaVarFactor
  rw [← pow_mul]
  field_simp [hne, h1p]
  ring

/-- **D09 Theorem 1b (`SWA` vs. `EMA` Exact Variance Reduction & Effective-Window Crossover)**:
For `0 ≤ β < 1`, `σsq ≥ 0`, and uncorrelated variance-`σsq` shocks:
1. Exact `SWA` variance for `K ≥ 1`: `σsq / K`;
2. Exact zero-init `EMA` (`O08.emaIter β 0`) variance: `((1 - β) / (1 + β)) * (1 - β^{2K}) * σsq`,
   bounded `≤ emaVarFactor β * σsq` (strictly `<` when `0 < β, 0 < σsq`);
3. Asymptotic `EMA` variance limit: `→ ((1 - β) / (1 + β)) * σsq` as `K → ∞`;
4. Exact crossover (`σsq > 0, K ≥ 1`): `σsq / K < emaVarFactor β * σsq ↔ (1 + β) / (1 - β) < K`! -/
theorem swa_vs_ema_variance_crossover {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {β σsq : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hσ : 0 ≤ σsq)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    (∀ K : ℕ, 1 ≤ K →
      ensVar p (fun ω => swaAvg (fun k => ξ k ω) K) = σsq / (K : ℝ)) ∧
    (∀ K : ℕ,
      ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) K) = emaVarFactorFinite β K * σsq ∧
      emaVarFactorFinite β K * σsq ≤ emaVarFactor β * σsq ∧
      (0 < β → 0 < σsq → emaVarFactorFinite β K * σsq < emaVarFactor β * σsq)) ∧
    Tendsto (fun K : ℕ => emaVarFactorFinite β K * σsq) atTop (nhds (emaVarFactor β * σsq)) ∧
    (0 < σsq → ∀ K : ℕ, 1 ≤ K →
      (σsq / (K : ℝ) < emaVarFactor β * σsq ↔ (1 + β) / (1 - β) < (K : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : (fun ω => swaAvg (fun k => ξ k ω) K) =
        fun ω => ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ * ξ k ω := by
      ext ω; unfold swaAvg; rw [Finset.mul_sum]
    rw [hrew, uncorrelated_linear_var p ξ σsq K (fun _ => (K : ℝ)⁻¹)
      (fun k _ => hvar k) (fun i j _ _ hij => hcov i j hij)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow]
    field_simp [hKpos.ne']
  · intro K
    have hrew : (fun ω => emaIter β 0 (fun k => ξ k ω) K) =
        fun ω => ∑ k ∈ Finset.range K, ((1 - β) * β ^ (K - 1 - k)) * ξ k ω := by
      ext ω
      rw [emaIter_zero_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have heq : ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) K) =
        emaVarFactorFinite β K * σsq := by
      rw [hrew, uncorrelated_linear_var p ξ σsq K (fun k => (1 - β) * β ^ (K - 1 - k))
        (fun k _ => hvar k) (fun i j _ _ hij => hcov i j hij), ema_weight_sq_sum hβ0 hβ1 K]
    have hfac_pos : 0 < emaVarFactor β := div_pos (by linarith) (by linarith)
    have hpow_nn : 0 ≤ β ^ (2 * K) := pow_nonneg hβ0 _
    have hle : emaVarFactorFinite β K * σsq ≤ emaVarFactor β * σsq := by
      unfold emaVarFactorFinite
      have h1 : emaVarFactor β * (1 - β ^ (2 * K)) ≤ emaVarFactor β * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hfac_pos.le
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 hσ
    have hlt : 0 < β → 0 < σsq → emaVarFactorFinite β K * σsq < emaVarFactor β * σsq := by
      intro hβp hσp
      unfold emaVarFactorFinite
      have h1 : emaVarFactor β * (1 - β ^ (2 * K)) < emaVarFactor β * 1 :=
        mul_lt_mul_of_pos_left (by linarith [pow_pos hβp (2 * K)]) hfac_pos
      rw [mul_one] at h1
      exact mul_lt_mul_of_pos_right h1 hσp
    exact ⟨heq, hle, hlt⟩
  · have hβsq_nn : 0 ≤ β ^ 2 := sq_nonneg β
    have hβsq_lt : β ^ 2 < 1 := by nlinarith
    have hpow : Tendsto (fun K : ℕ => β ^ (2 * K)) atTop (nhds 0) := by
      have hfn : (fun K : ℕ => β ^ (2 * K)) = fun K : ℕ => (β ^ 2) ^ K := by
        ext K; rw [pow_mul]
      rw [hfn]; exact tendsto_pow_atTop_nhds_zero_of_lt_one hβsq_nn hβsq_lt
    have hsub : Tendsto (fun K : ℕ => 1 - β ^ (2 * K)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    simp only [sub_zero] at hsub
    have hmul := (hsub.const_mul (emaVarFactor β)).mul_const σsq
    simpa [emaVarFactorFinite] using hmul
  · intro hσp K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1m : 0 < 1 - β := by linarith
    have h1p : 0 < 1 + β := by linarith
    unfold emaVarFactor
    constructor
    · intro h
      have hcancel : (K : ℝ)⁻¹ < (1 - β) / (1 + β) := by
        have h' : σsq * (K : ℝ)⁻¹ < σsq * ((1 - β) / (1 + β)) := by
          calc σsq * (K : ℝ)⁻¹ = σsq / (K : ℝ) := by ring
            _ < (1 - β) / (1 + β) * σsq := h
            _ = σsq * ((1 - β) / (1 + β)) := by ring
        exact lt_of_mul_lt_mul_left h' hσp.le
      rw [inv_lt_comm₀ hKpos (div_pos h1m h1p)] at hcancel
      rwa [inv_div] at hcancel
    · intro h
      rw [← inv_div (1 - β) (1 + β)] at h
      have hcancel : (K : ℝ)⁻¹ < (1 - β) / (1 + β) := by
        rw [inv_lt_comm₀ hKpos (div_pos h1m h1p)]
        exact h
      calc σsq / (K : ℝ) = (K : ℝ)⁻¹ * σsq := by ring
        _ < (1 - β) / (1 + β) * σsq := mul_lt_mul_of_pos_right hcancel hσp

/-- Contractive `AR(1)` / noisy-GD recursion `w_{k+1} = (1 - α) w_k + α (w* + ξ_k)`. -/
def ar1Iter (α wstar : ℝ) (ξ : ℕ → ℝ) (w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | k + 1 => (1 - α) * ar1Iter α wstar ξ w₀ k + α * (wstar + ξ k)

/-- **D09 Theorem 1c (Exact `AR(1)` / Noisy-GD Bias-Variance Decomposition via `O08.emaIter`)**:
For `0 < α ≤ 1`, zero-mean uncorrelated noise shocks `ξ_k` of variance `σsq`, and ANY `K : ℕ`:
1. `w_K - w* = (1 - α)^K (w₀ - w*) + emaIter (1 - α) 0 ξ K`;
2. Exact MSE = `(1 - α)^{2K} (w₀ - w*)² + (α / (2 - α)) * (1 - (1 - α)^{2K}) * σsq`! -/
theorem ar1_bias_variance_exact {S : Type*} [Fintype S] (p : S → ℝ)
    (ξ : ℕ → S → ℝ) {α σsq : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (wstar w₀ : ℝ)
    (hpsum : ∑ ω : S, p ω = 1)
    (hmean : ∀ k, ∑ ω : S, p ω * ξ k ω = 0)
    (hvar : ∀ k, ensVar p (ξ k) = σsq)
    (hcov : ∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) :
    ∀ K : ℕ,
      (∀ ω, ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar =
        (1 - α) ^ K * (w₀ - wstar) + emaIter (1 - α) 0 (fun k => ξ k ω) K) ∧
      ensVar p (fun ω => ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar) =
        (1 - α) ^ (2 * K) * (w₀ - wstar) ^ 2 +
          (α / (2 - α)) * (1 - (1 - α) ^ (2 * K)) * σsq := by
  have hdev : ∀ (ω : S) (K : ℕ),
      ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar =
        (1 - α) ^ K * (w₀ - wstar) + emaIter (1 - α) 0 (fun k => ξ k ω) K := by
    intro ω K
    induction K with
    | zero => simp [ar1Iter, emaIter]
    | succ K ih =>
        rw [ar1Iter, emaIter]
        have hstep : (1 - α) * ar1Iter α wstar (fun k => ξ k ω) w₀ K + α * (wstar + ξ K ω) - wstar =
            (1 - α) * (ar1Iter α wstar (fun k => ξ k ω) w₀ K - wstar) + α * ξ K ω := by ring
        rw [hstep, ih, pow_succ']
        ring
  intro K
  refine ⟨fun ω => hdev ω K, ?_⟩
  have hcross : ∑ ω : S, p ω * emaIter (1 - α) 0 (fun k => ξ k ω) K = 0 := by
    simp_rw [emaIter_zero_eq_sum]
    have hrew : ∀ ω : S, p ω * ((1 - (1 - α)) * ∑ k ∈ Finset.range K, (1 - α) ^ (K - 1 - k) * ξ k ω) =
        ∑ k ∈ Finset.range K, (α * (1 - α) ^ (K - 1 - k)) * (p ω * ξ k ω) := fun ω => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => by
      rw [← Finset.mul_sum, hmean k, mul_zero]
  have hema_var : ensVar p (fun ω => emaIter (1 - α) 0 (fun k => ξ k ω) K) =
      (α / (2 - α)) * (1 - (1 - α) ^ (2 * K)) * σsq := by
    have hrew : (fun ω => emaIter (1 - α) 0 (fun k => ξ k ω) K) =
        fun ω => ∑ k ∈ Finset.range K, ((1 - (1 - α)) * (1 - α) ^ (K - 1 - k)) * ξ k ω := by
      ext ω; rw [emaIter_zero_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, uncorrelated_linear_var p ξ σsq K
      (fun k => (1 - (1 - α)) * (1 - α) ^ (K - 1 - k))
      (fun k _ => hvar k) (fun i j _ _ hij => hcov i j hij),
      ema_weight_sq_sum (by linarith) (by linarith) K]
    unfold emaVarFactorFinite emaVarFactor
    congr 2; congr 1 <;> ring
  unfold ensVar at hema_var ⊢
  simp_rw [hdev]
  have hsq : ∀ ω : S,
      p ω * ((1 - α) ^ K * (w₀ - wstar) + emaIter (1 - α) 0 (fun k => ξ k ω) K) ^ 2 =
      ((1 - α) ^ (2 * K) * (w₀ - wstar) ^ 2) * p ω +
      (2 * ((1 - α) ^ K * (w₀ - wstar))) * (p ω * emaIter (1 - α) 0 (fun k => ξ k ω) K) +
      p ω * (emaIter (1 - α) 0 (fun k => ξ k ω) K) ^ 2 := fun ω => by
    rw [mul_comm 2 K, pow_mul]; ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpsum, hcross, hema_var]
  ring

end SWAVsEMA

/-! ### 2. Exact Spectral Ridge Optimal Regularization & Double-Descent Suppression -/

section SpectralRidge

/-- Per-mode Ridge excess risk `(λ² b² + σ² s) / (s + λ)²` on eigenvalue `s`, signal energy `b²`. -/
noncomputable def modeRidgeRisk (s bsq σsq lam : ℝ) : ℝ :=
  (lam ^ 2 * bsq + σsq * s) / (s + lam) ^ 2

/-- Finite-dimensional spectral Ridge excess risk `∑_k (λ² b_k² + σ² s_k) / (s_k + λ)²`. -/
noncomputable def ridgeRisk {d : ℕ} (s bsq : Fin d → ℝ) (σsq lam : ℝ) : ℝ :=
  ∑ k : Fin d, modeRidgeRisk (s k) (bsq k) σsq lam

/-- **D09 Theorem 2a (Exact Modewise & Spectral Ridge Derivative + Global-Optimality Identity)**:
For any `s > 0`, `bsq ≥ 0`, `σsq ≥ 0`, and `s + lam ≠ 0` (with `s * bsq + σsq > 0`):
1. Exact derivative: `d/dλ modeRidgeRisk s bsq σsq λ = 2 * s * (λ * bsq - σsq) / (s + λ)³`;
2. Exact algebraic optimality gap:
   `modeRidgeRisk s bsq σsq λ - (σsq * bsq) / (s * bsq + σsq) = s * (λ * bsq - σsq)² / ((s + λ)² * (s * bsq + σsq))`! -/
theorem modeRidgeRisk_deriv_and_opt_gap {s bsq σsq lam : ℝ}
    (hs : 0 < s) (hden : s + lam ≠ 0) :
    HasDerivAt (modeRidgeRisk s bsq σsq) (2 * s * (lam * bsq - σsq) / (s + lam) ^ 3) lam ∧
    (0 < s * bsq + σsq →
      modeRidgeRisk s bsq σsq lam - (σsq * bsq) / (s * bsq + σsq) =
        s * (lam * bsq - σsq) ^ 2 / ((s + lam) ^ 2 * (s * bsq + σsq))) := by
  constructor
  · unfold modeRidgeRisk
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * bsq + σsq * s) (2 * lam * bsq) lam := by
      have h1 := ((hasDerivAt_pow 2 lam).mul_const bsq).add_const (σsq * s)
      exact h1.congr_deriv (by ring)
    have hden_d : HasDerivAt (fun t : ℝ => (s + t) ^ 2) (2 * (s + lam)) lam := by
      have hlin : HasDerivAt (fun t : ℝ => s + t) 1 lam := (hasDerivAt_id lam).const_add s
      exact ((hasDerivAt_pow 2 (s + lam)).comp lam hlin).congr_deriv (by ring)
    have hq := hnum.div hden_d (pow_ne_zero 2 hden)
    refine hq.congr_deriv ?_
    field_simp [hden]
    ring
  · intro hpos
    unfold modeRidgeRisk
    have hne : s * bsq + σsq ≠ 0 := hpos.ne'
    have hne' : bsq * s + σsq ≠ 0 := by linarith
    field_simp [hden, hne, hne']
    ring

/-- **D09 Theorem 2b (General Anisotropic Strict Improvement Over Interpolation & Isotropic Unique Global Optimum)**:
1. **Anisotropic (`b_k²` arbitrary!)**: whenever `d > 0`, `σsq > 0`, and `∀ k, 0 < s k`,
   `ridgeRisk` is differentiable at `lam = 0` with strictly negative slope
   `R_ridge'(0) = -2 * σsq * ∑_k 1 / s_k² < 0` (so small `λ > 0` strictly beats min-norm interpolation!),
   and obeys the universal lower bound `∑_k (σsq * b_k²) / (s_k * b_k² + σsq) ≤ R_ridge(λ)` for all `λ ≥ 0`;
2. **Uniform signal energy `b_k² = b² > 0` (`λ* = σ² / b²` independent of spectrum `s_k`!)**:
   - `λ* = σsq / bsq` achieves exact risk `∑_k (σsq * bsq) / (s_k * bsq + σsq)`;
   - **Unique global minimizer** over ALL `lam ≥ 0`: `R_ridge(λ*) ≤ R_ridge(λ)`, strictly `<` for `λ ≠ λ*`;
   - **Double-descent suppression**: uniformly bounded `R_ridge(λ*) < ∑_k bsq` even as `s_k → 0⁺`
     (whereas `R_ridge(0) = ∑_k σsq / s_k → +∞`!), and strictly `< R_ridge(0)` whenever `σsq > 0`! -/
theorem ridgeRisk_opt_and_double_descent_suppression {d : ℕ} (hd : 0 < d)
    (s bsq : Fin d → ℝ) {σsq : ℝ} (hs : ∀ k, 0 < s k) (hσ : 0 ≤ σsq) :
    (HasDerivAt (ridgeRisk s bsq σsq)
      (-2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2) 0 ∧
      (0 < σsq → -2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2 < 0)) ∧
    (∀ lam : ℝ, 0 ≤ lam → (∀ k, 0 < s k * bsq k + σsq) →
      ∑ k : Fin d, (σsq * bsq k) / (s k * bsq k + σsq) ≤ ridgeRisk s bsq σsq lam) ∧
    (∀ b : ℝ, 0 < b → 0 < σsq →
      let R := ridgeRisk s (fun _ => b) σsq
      let lamStar := σsq / b
      (R lamStar = ∑ k : Fin d, (σsq * b) / (s k * b + σsq)) ∧
      (∀ lam : ℝ, 0 ≤ lam → R lamStar ≤ R lam ∧ (lam ≠ lamStar → R lamStar < R lam)) ∧
      (R lamStar < R 0) ∧
      (R lamStar < ∑ _k : Fin d, b)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · have hsum_d : HasDerivAt (ridgeRisk s bsq σsq)
        (∑ k : Fin d, 2 * s k * (0 * bsq k - σsq) / (s k + 0) ^ 3) 0 := by
      unfold ridgeRisk
      exact HasDerivAt.fun_sum fun k _ =>
        (modeRidgeRisk_deriv_and_opt_gap (hs k) (by linarith [hs k])).1
    have hsimp : ∑ k : Fin d, 2 * s k * (0 * bsq k - σsq) / (s k + 0) ^ 3 =
        -2 * σsq * ∑ k : Fin d, (s k)⁻¹ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := (hs k).ne'
      field_simp [hk]; ring
    rw [hsimp] at hsum_d
    refine ⟨hsum_d, fun hσp => ?_⟩
    have hsp : 0 < ∑ k : Fin d, (s k)⁻¹ ^ 2 :=
      Finset.sum_pos (fun k _ => sq_pos_of_pos (inv_pos.mpr (hs k))) Finset.univ_nonempty
    nlinarith
  · intro lam hlam hpos
    unfold ridgeRisk
    refine Finset.sum_le_sum fun k _ => ?_
    have hgap := (modeRidgeRisk_deriv_and_opt_gap (s := s k) (bsq := bsq k) (σsq := σsq)
      (lam := lam) (hs k) (by linarith [hs k])).2 (hpos k)
    have hnn : 0 ≤ s k * (lam * bsq k - σsq) ^ 2 / ((s k + lam) ^ 2 * (s k * bsq k + σsq)) :=
      div_nonneg (mul_nonneg (hs k).le (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (hpos k).le)
    linarith
  · intro b hb hσp R lamStar
    have hden_k : ∀ k : Fin d, 0 < s k * b + σsq := fun k => by nlinarith [hs k]
    have hopt_val : R lamStar = ∑ k : Fin d, (σsq * b) / (s k * b + σsq) := by
      unfold R ridgeRisk
      refine Finset.sum_congr rfl fun k _ => ?_
      have hlam_nn : 0 ≤ lamStar := div_nonneg hσp.le hb.le
      have hgap := (modeRidgeRisk_deriv_and_opt_gap (s := s k) (bsq := b) (σsq := σsq)
        (lam := lamStar) (hs k) (by linarith [hs k])).2 (hden_k k)
      have hz : lamStar * b - σsq = 0 := by dsimp only [lamStar]; field_simp [hb.ne']; ring
      rw [hz] at hgap; simp at hgap; linarith
    have hmin : ∀ lam : ℝ, 0 ≤ lam → R lamStar ≤ R lam ∧ (lam ≠ lamStar → R lamStar < R lam) := by
      intro lam hlam
      have hdiff : R lam - R lamStar =
          ∑ k : Fin d, s k * (lam * b - σsq) ^ 2 / ((s k + lam) ^ 2 * (s k * b + σsq)) := by
        rw [hopt_val]; unfold R ridgeRisk; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ =>
          (modeRidgeRisk_deriv_and_opt_gap (hs k) (by linarith [hs k])).2 (hden_k k)
      have hnn : 0 ≤ R lam - R lamStar := by
        rw [hdiff]
        exact Finset.sum_nonneg fun k _ =>
          div_nonneg (mul_nonneg (hs k).le (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (hden_k k).le)
      refine ⟨by linarith, fun hne => ?_⟩
      have hlin_ne : lam * b - σsq ≠ 0 := by
        intro hz
        apply hne
        dsimp only [lamStar]
        field_simp [hb.ne']
        linarith
      have hpos : 0 < R lam - R lamStar := by
        rw [hdiff]
        refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
        exact div_pos (mul_pos (hs k) (sq_pos_of_ne_zero hlin_ne))
          (mul_pos (sq_pos_of_ne_zero (by linarith [hs k])) (hden_k k))
      linarith
    have hlt0 : R lamStar < R 0 := (hmin 0 le_rfl).2 (ne_of_lt (div_pos hσp hb))
    have hlt_inf : R lamStar < ∑ _k : Fin d, b := by
      rw [hopt_val]
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
      rw [div_lt_iff₀ (hden_k k)]
      nlinarith [hs k, sq_pos_of_pos hb]
    exact ⟨hopt_val, hmin, hlt0, hlt_inf⟩

end SpectralRidge

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **D09 Concrete Witnesses**:
1. **`β = 99/100` `SWA` vs. `EMA` crossover (`(1 + β) / (1 - β) = 199`)**:
   - At `K = 100`, `EMA` asymptotic floor beats `SWA`: `emaVarFactor (99/100) < 1/100`;
   - At `K = 200`, `SWA` beats `EMA` asymptotic floor: `1/200 < emaVarFactor (99/100)`!
2. **`d = 2` ill-conditioned double-descent suppression** (`s = (1, 1/100), b = 1, σ² = 1/4`):
   - Unregularized min-norm interpolation blows up to `R(0) = 101/4 = 25.25`;
   - Optimal Ridge `λ* = 1/4` collapses risk to `R(1/4) = 151/130 < 2` (**`> 20×` suppression**)! -/
theorem swa_ridge_d09_witness :
    ((1 + (99 / 100 : ℝ)) / (1 - 99 / 100) = 199 ∧
     emaVarFactor (99 / 100) < (1 / 100 : ℝ) ∧
     (1 / 200 : ℝ) < emaVarFactor (99 / 100)) ∧
    (let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 1 / 100
     let R := ridgeRisk s (fun _ => 1) (1 / 4)
     R 0 = 101 / 4 ∧
     R (1 / 4) = 151 / 130 ∧
     R (1 / 4) < 2 ∧
     20 * R (1 / 4) < R 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩ <;> unfold emaVarFactor <;> norm_num
  · dsimp only
    let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 1 / 100
    have hR0 : ridgeRisk s (fun _ => 1) (1 / 4) 0 = 101 / 4 := by
      unfold ridgeRisk modeRidgeRisk; rw [Fin.sum_univ_two]; norm_num [s]
    have hRopt : ridgeRisk s (fun _ => 1) (1 / 4) (1 / 4) = 151 / 130 := by
      unfold ridgeRisk modeRidgeRisk; rw [Fin.sum_univ_two]; norm_num [s]
    exact ⟨hR0, hRopt, by rw [hRopt]; norm_num, by rw [hR0, hRopt]; norm_num⟩

end TheoryLab.NNSubRiemannian
