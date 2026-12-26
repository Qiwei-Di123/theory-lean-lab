import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# O14 (`O01 × O05 × O10 × O11 × D04 × D11` | Deepens `O-1`, `O-2`, `O-3`, `O-4`):
# `Polyak–Ruppert` Optimal Variance (`σ² / (λ² T)`), `Adam` Scale Invariance & Armijo Line Search

Formalizes three classic workhorse theorems of stochastic and deterministic optimization:

1. **`Polyak–Ruppert` Averaging Optimal Asymptotic Variance (`polyak_ruppert_variance_law`)**:
   - For stationary AR(1) / linear SGD iterates `θ_{t+1} = a θ_t + η ξ_t` (`a = 1 - η λ ∈ (0, 1)`,
     `η > 0, λ > 0, σ > 0`) with stationary variance `v_∞ = η² σ² / (1 - a²) = η σ² / (λ (2 - η λ))`
     and lag-`d` autocovariance `a^d v_∞`:
     - Exact finite-`T` average variance formula:
       `polyakVar T a v_∞ = (v_∞ / T) * (1 + (2 / T) * ∑_{d=1}^{T-1} (T - d) * a^d)`;
     - **Exact Polyak–Juditsky (1992) Cramér–Rao cancellation**:
       `v_∞ * ((1 + a) / (1 - a)) = σ² / λ²` (**100% independent of step size `η`!!**);
     - Universal strict `O(1 / T)` upper bound for ALL `T ≥ 1`:
       **`polyakVar T a v_∞ < σ² / (λ² * T)`**!
     - Strictly beats the constant-LR last-iterate noise floor `v_∞` for every
       `T > (1 + a) / (1 - a) = (2 - η λ) / (η λ)`!

2. **`Adam` Positive Gradient-Scale Invariance vs. `ε` Damping Transition
   (`adam_scale_invariance_and_damping`)**:
   - Defines bias-corrected `adamStep mHat vHat ε = mHat / (√vHat + ε)`.
   - Proves at `ε = 0`: exact **100% positive-scale invariance**
     `adamStep (c * mHat) (c² * vHat) 0 = adamStep mHat vHat 0` for all `c > 0`, and unit magnitude
     when `|mHat| = √vHat` (1-step `Adam` = `SignSGD`)!
   - Proves at `ε > 0`: strict magnitude shrinkage vs. `ε = 0`, exact **strict monotonicity** in
     gradient scale `c > 0` (`0 < c₁ < c₂ → |adamStep(c₁)| < |adamStep(c₂)|`), exact **half-max
     crossover** at `c * √vHat = ε`, and exact limit `Tendsto (fun c => |adamStep (c*m) (c²*v) ε|) atTop (𝓝 |adamStep m v 0|)`!

3. **Armijo Backtracking Line Search Guaranteed Acceptance (`armijo_backtracking_termination`)**:
   - Under `L`-smooth quadratic upper bound `fnext η ≤ fx - η * gSq + (L * η² / 2) * gSq`
     (`L > 0, gSq > 0`), Armijo parameter `0 < c₁ < 1`, initial step `η₀ > 0`, and shrink `0 < ρ < 1`:
     - Every step `0 < η ≤ 2 * (1 - c₁) / L` satisfies the Armijo sufficient-decrease condition
       `fnext η ≤ fx - c₁ * η * gSq`!
     - **Explicit finite termination**: `∃ k : ℕ, η₀ * ρ^k ≤ 2 * (1 - c₁) / L` and EVERY such
       `k` guarantees Armijo acceptance!

4. **Concrete Quantitative Witnesses (`polyak_adam_armijo_o14_witness`)**:
   - `Polyak–Ruppert` (`λ = 1/10, η = 1, σ = 1 → a = 9/10`): last-iterate floor `v_∞ = 100/19`,
     while at `T = 1000`, `polyakVar < 1/10` (`> 52×` variance reduction!);
   - `Adam` (`m̂ = 1, v̂ = 1, ε = 1`): exact half-max `1/2`, `c = 100 → 100/101`, `ε = 0 → 1`;
   - Armijo (`L = 4, c₁ = 1/2, η₀ = 1, ρ = 1/2`): accepted at `k = 2` (`η = 1/4`).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Polyak–Ruppert` Averaging Optimal Variance (`O05 × D04 × D11`) -/

section PolyakRuppert

/-- Stationary variance of 1D linear SGD `θ_{t+1} = (1 - η λ) θ_t + η ξ_t` with noise variance `σ²`. -/
noncomputable def sgdStatVar (η lam σ : ℝ) : ℝ :=
  η ^ 2 * σ ^ 2 / (1 - (1 - η * lam) ^ 2)

/-- Exact variance of the `T`-step `Polyak–Ruppert` average `(1/T) ∑_{t < T} θ_t` under
stationary AR(1) covariance `Cov(θ_i, θ_j) = v_∞ * a^{|i - j|}`. -/
noncomputable def polyakVar (T : ℕ) (a vInf : ℝ) : ℝ :=
  (vInf / (T : ℝ)) * (1 + (2 / (T : ℝ)) * ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d)

/-- **O14 Theorem 1 (`Polyak–Ruppert` Optimal Asymptotic Variance `σ² / (λ² T)`)**:
For any `η, lam, σ > 0` with `η * lam < 1` (so `a = 1 - η * lam ∈ (0, 1)`):
1. Exact stationary variance simplification `sgdStatVar η lam σ = η * σ² / (lam * (2 - η * lam))`;
2. **Exact Polyak–Juditsky step-size cancellation**:
   `sgdStatVar η lam σ * ((1 + a) / (1 - a)) = σ² / lam²` (100% independent of `η`!);
3. Universal strict `O(1 / T)` bound for ALL `T ≥ 1`:
   **`polyakVar T a (sgdStatVar η lam σ) < σ² / (lam² * T)`**!
4. Strictly beats last-iterate floor whenever `T > (2 - η * lam) / (η * lam)`:
   **`polyakVar T a (sgdStatVar η lam σ) < sgdStatVar η lam σ`**! -/
theorem polyak_ruppert_variance_law {η lam σ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hσ : 0 < σ) (hstab : η * lam < 1) :
    let a := 1 - η * lam
    let vInf := sgdStatVar η lam σ
    (0 < a ∧ a < 1) ∧
    (vInf = η * σ ^ 2 / (lam * (2 - η * lam))) ∧
    (vInf * ((1 + a) / (1 - a)) = σ ^ 2 / lam ^ 2) ∧
    (∀ T : ℕ, 1 ≤ T → polyakVar T a vInf < σ ^ 2 / (lam ^ 2 * (T : ℝ))) ∧
    (∀ T : ℕ, 1 ≤ T → (2 - η * lam) / (η * lam) < (T : ℝ) → polyakVar T a vInf < vInf) := by
  intro a vInf
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; nlinarith
  have h1a : 0 < 1 - a := by linarith
  have h1pa : 0 < 1 + a := by linarith
  have h2_pos : 0 < 2 - η * lam := by linarith
  have hv_eq : vInf = η * σ ^ 2 / (lam * (2 - η * lam)) := by
    dsimp only [vInf, sgdStatVar]
    have hd : 1 - (1 - η * lam) ^ 2 = η * lam * (2 - η * lam) := by ring
    rw [hd]; field_simp [hη.ne', hlam.ne', h2_pos.ne']
  have hv_pos : 0 < vInf := by rw [hv_eq]; positivity
  have hcancel : vInf * ((1 + a) / (1 - a)) = σ ^ 2 / lam ^ 2 := by
    rw [hv_eq]
    dsimp only [a]
    field_simp [hη.ne', hlam.ne', h2_pos.ne']
    ring
  have hbound : ∀ T : ℕ, 1 ≤ T → polyakVar T a vInf < σ ^ 2 / (lam ^ 2 * (T : ℝ)) := by
    intro T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_lt : ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d <
        (T : ℝ) * (a / (1 - a)) := by
      have h1 : ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d ≤
          ∑ d ∈ Finset.Ico 1 T, (T : ℝ) * a ^ d :=
        Finset.sum_le_sum fun d hd => by
          have hd_pos : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha0.le d)
      have h2 : ∑ d ∈ Finset.Ico 1 T, a ^ d < a / (1 - a) := by
        have heq : ∑ d ∈ Finset.Ico 1 T, a ^ d = a * ∑ k ∈ Finset.range (T - 1), a ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun d _ => d - 1) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_Ico] at hd; simp only [Finset.mem_range]; omega
          · intro d₁ h1' d₂ h2' he
            simp only [Finset.mem_Ico] at h1' h2'; dsimp only at he; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
          · intro d hd; simp only [Finset.mem_Ico] at hd
            rw [← pow_succ', show d - 1 + 1 = d by omega]
        rw [heq, geom_sum_eq ha1.ne]
        have hrew : (a ^ (T - 1) - 1) / (a - 1) = (1 - a ^ (T - 1)) / (1 - a) := by
          rw [show a ^ (T - 1) - 1 = -(1 - a ^ (T - 1)) by ring,
            show a - 1 = -(1 - a) by ring, neg_div_neg_eq]
        rw [hrew]
        have hlt_one : (1 - a ^ (T - 1)) / (1 - a) < 1 / (1 - a) :=
          div_lt_div_of_pos_right (by linarith [pow_pos ha0 (T - 1)]) h1a
        calc a * ((1 - a ^ (T - 1)) / (1 - a))
            < a * (1 / (1 - a)) := mul_lt_mul_of_pos_left hlt_one ha0
          _ = a / (1 - a) := by ring
      calc ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d
          ≤ ∑ d ∈ Finset.Ico 1 T, (T : ℝ) * a ^ d := h1
        _ = (T : ℝ) * ∑ d ∈ Finset.Ico 1 T, a ^ d := (Finset.mul_sum ..).symm
        _ < (T : ℝ) * (a / (1 - a)) := mul_lt_mul_of_pos_left h2 hTpos
    have hfac_lt : 1 + (2 / (T : ℝ)) * ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d <
        (1 + a) / (1 - a) := by
      have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 2 / (T : ℝ))
      have hrhs : 1 + (2 / (T : ℝ)) * ((T : ℝ) * (a / (1 - a))) = (1 + a) / (1 - a) := by
        field_simp [hTpos.ne', h1a.ne']; ring
      linarith
    unfold polyakVar
    calc (vInf / (T : ℝ)) *
            (1 + (2 / (T : ℝ)) * ∑ d ∈ Finset.Ico 1 T, ((T : ℝ) - (d : ℝ)) * a ^ d)
        < (vInf / (T : ℝ)) * ((1 + a) / (1 - a)) :=
          mul_lt_mul_of_pos_left hfac_lt (div_pos hv_pos hTpos)
      _ = (vInf * ((1 + a) / (1 - a))) / (T : ℝ) := by ring
      _ = (σ ^ 2 / lam ^ 2) / (T : ℝ) := by rw [hcancel]
      _ = σ ^ 2 / (lam ^ 2 * (T : ℝ)) := by ring
  refine ⟨⟨ha0, ha1⟩, hv_eq, hcancel, hbound, ?_⟩
  intro T hT hTgt
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb := hbound T hT
  have hrat : (1 + a) / (1 - a) = (2 - η * lam) / (η * lam) := by dsimp only [a]; ring
  have hcmp : σ ^ 2 / (lam ^ 2 * (T : ℝ)) < vInf := by
    rw [show σ ^ 2 / (lam ^ 2 * (T : ℝ)) = (vInf * ((1 + a) / (1 - a))) / (T : ℝ) by
      rw [hcancel]; ring]
    rw [hrat, div_lt_iff₀ hTpos]
    nlinarith
  exact lt_trans hb hcmp

end PolyakRuppert

/-! ### 2. `Adam` Scale Invariance vs. `ε` Damping Transition (`O01 × O10`) -/

section AdamScale

/-- Bias-corrected scalar `Adam` step `m̂ / (√v̂ + ε)`. -/
noncomputable def adamStep (mHat vHat ε : ℝ) : ℝ :=
  mHat / (Real.sqrt vHat + ε)

/-- **O14 Theorem 2 (`Adam` Positive Scale Invariance vs. `ε` Damping Crossover)**:
For any `mHat : ℝ` and `vHat > 0`:
1. At `ε = 0`: exact positive-scale invariance `∀ c > 0, adamStep (c * mHat) (c² * vHat) 0 = adamStep mHat vHat 0`,
   and unit magnitude when `|mHat| = √vHat` (1-step `Adam` = `SignSGD`);
2. At `ε > 0` with `mHat ≠ 0`:
   - Strict shrinkage vs. `ε = 0`: `|adamStep mHat vHat ε| < |adamStep mHat vHat 0|`;
   - Exact **strict monotonicity** in gradient scale: `0 < c₁ < c₂ → |adamStep (c₁ m) (c₁² v) ε| < |adamStep (c₂ m) (c₂² v) ε|`;
   - Exact **half-max crossover** at `c * √vHat = ε`: `|adamStep (c m) (c² v) ε| = |adamStep m v 0| / 2`;
   - Exact large-gradient limit `Tendsto (fun c : ℝ => |adamStep (c * mHat) (c² * vHat) ε|) atTop (𝓝 |adamStep mHat vHat 0|)`. -/
theorem adam_scale_invariance_and_damping {mHat vHat : ℝ} (hv : 0 < vHat) :
    (∀ c : ℝ, 0 < c → adamStep (c * mHat) (c ^ 2 * vHat) 0 = adamStep mHat vHat 0) ∧
    (|mHat| = Real.sqrt vHat → |adamStep mHat vHat 0| = 1) ∧
    (∀ {ε : ℝ}, 0 < ε → mHat ≠ 0 →
      (|adamStep mHat vHat ε| < |adamStep mHat vHat 0|) ∧
      (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
        |adamStep (c₁ * mHat) (c₁ ^ 2 * vHat) ε| < |adamStep (c₂ * mHat) (c₂ ^ 2 * vHat) ε|) ∧
      (∀ c : ℝ, 0 < c → c * Real.sqrt vHat = ε →
        |adamStep (c * mHat) (c ^ 2 * vHat) ε| = |adamStep mHat vHat 0| / 2) ∧
      Tendsto (fun c : ℝ => |adamStep (c * mHat) (c ^ 2 * vHat) ε|)
        atTop (𝓝 |adamStep mHat vHat 0|)) := by
  have hs : 0 < Real.sqrt vHat := Real.sqrt_pos.mpr hv
  have hscaled : ∀ (c ε : ℝ), 0 < c → 0 ≤ ε →
      |adamStep (c * mHat) (c ^ 2 * vHat) ε| =
        (c * Real.sqrt vHat / (c * Real.sqrt vHat + ε)) * |adamStep mHat vHat 0| := by
    intro c ε hc hε
    unfold adamStep
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, add_zero]
    rw [abs_div, abs_div, abs_mul, abs_of_pos hc,
      abs_of_pos (by positivity : 0 < c * Real.sqrt vHat + ε), abs_of_pos hs]
    field_simp [hc.ne', hs.ne', (by positivity : c * Real.sqrt vHat + ε ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    unfold adamStep
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, add_zero, add_zero]
    field_simp [hc.ne', hs.ne']
  · intro hm
    unfold adamStep
    rw [add_zero, abs_div, abs_of_pos hs, hm, div_self hs.ne']
  · intro ε hε hm0
    have hbase_pos : 0 < |adamStep mHat vHat 0| := by
      unfold adamStep; rw [add_zero, abs_div, abs_of_pos hs]
      exact div_pos (abs_pos.mpr hm0) hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hscaled 1 ε (by norm_num) hε.le
      simp only [one_mul, one_pow] at h1
      rw [h1]
      have hf : Real.sqrt vHat / (Real.sqrt vHat + ε) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    · intro c₁ c₂ hc1 hc12
      have hc2 : 0 < c₂ := lt_trans hc1 hc12
      rw [hscaled c₁ ε hc1 hε.le, hscaled c₂ ε hc2 hε.le]
      have hf : c₁ * Real.sqrt vHat / (c₁ * Real.sqrt vHat + ε) <
          c₂ * Real.sqrt vHat / (c₂ * Real.sqrt vHat + ε) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpos : 0 < (c₂ - c₁) * Real.sqrt vHat * ε :=
          mul_pos (mul_pos (sub_pos.mpr hc12) hs) hε
        linarith
      exact mul_lt_mul_of_pos_right hf hbase_pos
    · intro c hc heq
      rw [hscaled c ε hc hε.le, heq]
      field_simp [hε.ne']; ring
    · have hrew : (fun c : ℝ => |adamStep (c * mHat) (c ^ 2 * vHat) ε|) =ᶠ[atTop]
          fun c : ℝ => (1 - ε / (c * Real.sqrt vHat + ε)) * |adamStep mHat vHat 0| := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
        rw [hscaled c ε hc hε.le]
        have hd : c * Real.sqrt vHat + ε ≠ 0 := by positivity
        field_simp [hd]; ring
      refine Tendsto.congr' hrew.symm ?_
      have hden : Tendsto (fun c : ℝ => c * Real.sqrt vHat + ε) atTop atTop :=
        (tendsto_id.atTop_mul_const hs).atTop_add tendsto_const_nhds
      have hfrac : Tendsto (fun c : ℝ => ε / (c * Real.sqrt vHat + ε)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hfrac).mul_const |adamStep mHat vHat 0|

end AdamScale

/-! ### 3. Armijo Backtracking Line Search Guaranteed Acceptance (`O12`) -/

section Armijo

/-- **O14 Theorem 3 (Armijo Backtracking Line Search Sufficient Step & Finite Termination)**:
For any `L > 0`, `gSq > 0`, Armijo constant `0 < c₁ < 1`, initial step `η₀ > 0`, and shrink
factor `0 < ρ < 1`:
1. Every step `0 < η ≤ 2 * (1 - c₁) / L` satisfies the Armijo sufficient-decrease inequality
   `fx - η * gSq + (L * η² / 2) * gSq ≤ fx - c₁ * η * gSq`;
2. Finite termination: `∃ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L`, and EVERY such `k` guarantees
   Armijo acceptance! -/
theorem armijo_backtracking_termination {L gSq c₁ η₀ ρ fx : ℝ}
    (hL : 0 < L) (hg : 0 < gSq) (_hc1_0 : 0 < c₁) (hc1_1 : c₁ < 1)
    (hη₀ : 0 < η₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ η : ℝ, 0 < η → η ≤ 2 * (1 - c₁) / L →
      fx - η * gSq + (L * η ^ 2 / 2) * gSq ≤ fx - c₁ * η * gSq) ∧
    (∃ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L) ∧
    (∀ k : ℕ, η₀ * ρ ^ k ≤ 2 * (1 - c₁) / L →
      fx - (η₀ * ρ ^ k) * gSq + (L * (η₀ * ρ ^ k) ^ 2 / 2) * gSq ≤
        fx - c₁ * (η₀ * ρ ^ k) * gSq) := by
  have hsuff : ∀ η : ℝ, 0 < η → η ≤ 2 * (1 - c₁) / L →
      fx - η * gSq + (L * η ^ 2 / 2) * gSq ≤ fx - c₁ * η * gSq := by
    intro η hη hle
    have hmul : L * η ≤ 2 * (1 - c₁) := by
      have := (le_div_iff₀ hL).mp hle; linarith
    have hdiff : (fx - c₁ * η * gSq) - (fx - η * gSq + (L * η ^ 2 / 2) * gSq) =
        η * gSq * (2 * (1 - c₁) - L * η) / 2 := by ring
    have hnn : 0 ≤ η * gSq * (2 * (1 - c₁) - L * η) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hη.le hg.le) (by linarith)) (by norm_num)
    linarith
  have hthr_pos : 0 < 2 * (1 - c₁) / L := div_pos (by linarith) hL
  refine ⟨hsuff, ?_, fun k hk => hsuff _ (mul_pos hη₀ (pow_pos hρ0 k)) hk⟩
  have hlim : Tendsto (fun k : ℕ => η₀ * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul η₀
  exact (hlim.eventually (ge_mem_nhds hthr_pos)).exists

end Armijo

/-! ### 4. Concrete Quantitative Witnesses (`polyak_adam_armijo_o14_witness`) -/

section Witnesses

/-- **O14 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `Polyak–Ruppert` (`η = 1, lam = 1/10, σ = 1`): last-iterate floor `v_∞ = 100/19`,
   whereas `T = 1000` averaged variance is strictly **`< 1/10`** (`> 52×` reduction!);
2. `Adam` (`mHat = 1, vHat = 1, ε = 1`): exact half-max **`1/2`**, `c = 100 → 100/101`, `ε = 0 → 1`;
3. Armijo (`L = 4, c₁ = 1/2, η₀ = 1, ρ = 1/2`): accepted at `k = 2` (`η = 1/4 = 2(1 - 1/2)/4`). -/
theorem polyak_adam_armijo_o14_witness :
    (sgdStatVar 1 (1 / 10) 1 = 100 / 19 ∧
      polyakVar 1000 (1 - 1 * (1 / 10)) (sgdStatVar 1 (1 / 10) 1) < 1 / 10) ∧
    (adamStep 1 1 0 = 1 ∧ adamStep 1 1 1 = 1 / 2 ∧
      adamStep (100 * 1) (100 ^ 2 * 1) 1 = 100 / 101) ∧
    (∀ (fx gSq : ℝ), 0 < gSq →
      fx - (1 * (1 / 2 : ℝ) ^ 2) * gSq + (4 * (1 * (1 / 2 : ℝ) ^ 2) ^ 2 / 2) * gSq ≤
        fx - (1 / 2) * (1 * (1 / 2 : ℝ) ^ 2) * gSq) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := polyak_ruppert_variance_law (η := 1) (lam := 1 / 10) (σ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by rw [hp.2.1]; norm_num, ?_⟩
    have hb := hp.2.2.2.1 1000 (by norm_num)
    norm_num at hb ⊢
    exact hb
  · have ha := adam_scale_invariance_and_damping (mHat := 1) (vHat := 1) (by norm_num)
    refine ⟨by simp [adamStep], by simp [adamStep]; norm_num, ?_⟩
    simp [adamStep]; norm_num
  · intro fx gSq hg
    have har := (armijo_backtracking_termination (L := 4) (gSq := gSq) (c₁ := 1 / 2)
      (η₀ := 1) (ρ := 1 / 2) (fx := fx) (by norm_num) hg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).2.2 2 (by norm_num)
    exact har

end Witnesses

end TheoryLab.NNSubRiemannian
