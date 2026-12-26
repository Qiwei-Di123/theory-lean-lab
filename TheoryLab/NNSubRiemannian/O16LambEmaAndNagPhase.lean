import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O06MomentumEoSAndFlatness
import TheoryLab.NNSubRiemannian.O11LionNesterovAndHybridBudget
import TheoryLab.NNSubRiemannian.D09SWARidgeDoubleDescent

/-!
# O16 (`O01 × O06 × O10 × O11 × D09` | Deepens `O-2`, `O-3`, `O-4`, `O-5`):
# `LAMB` Layerwise Trust Ratio, `EMA` Bias-Correction Exactness & `NAG` vs. `Heavy-Ball` Critical-Step Phase Margin

Formalizes three tightly interconnected optimizer theorems coupling Finsler trust-ratio scaling,
stateful exponential moving averages, and second-order momentum phase damping:

1. **`LAMB` (You et al. 2019) Layerwise Trust-Ratio Scaling Law (`lamb_trust_ratio_scaling`, `lamb_wd_orthogonal_norm_sq`)**:
   - Over ANY real normed space `E`, for layer weight `w ≠ 0`, update `u ≠ 0`, and `η ≥ 0`:
     - Defines `lambTrustRatio w u = ‖w‖ / ‖u‖`, `lambStep η w u = (η * lambTrustRatio w u) • u`,
       and capped versions `lambCappedTrust M w u = min (‖w‖ / ‖u‖) M`, `lambCappedStep`.
     - Proves exact step norm `‖lambStep η w u‖ = η * ‖w‖`, exact relative step size
       **`‖lambStep η w u‖ / ‖w‖ = η`**, and exact positive-rescaling invariance
       `∀ c > 0, lambStep η w (c • u) = lambStep η w u`.
     - Proves capped trust-ratio bounds for any `M > 0`: `0 < r_cap ≤ M`,
       `‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖)`, relative step `≤ η` with equality iff
       `‖w‖ ≤ M * ‖u‖`.
     - Over ANY real inner-product space `E`, proves the exact decoupled-WD Pythagorean identity
       `⟪w, u⟫_ℝ = 0 → ‖(1 - η * lam) • w - lambStep η w u‖² = ((1 - η * lam)² + η²) * ‖w‖²`.

2. **`EMA` Exponential Bias-Correction Exactness & Finite-`t` Variance (`ema_bias_correction_and_variance`)**:
   - Reuses `O01.emaIter`, `O08.emaIter_zero_eq_sum`, `O10.emaIter_zero_const`, and `D09`'s
     `ensVar`, `uncorrelated_linear_var`, `emaVarFactor`, `emaVarFactorFinite`, `ema_weight_sq_sum`.
   - For ANY `0 ≤ β < 1` and `t ≥ 1`:
     - Exact constant-signal closed form `emaIter β 0 (fun _ => g) t = (1 - β^t) * g` and exact
       unbiasedness `emaIter β 0 (fun _ => g) t / (1 - β^t) = g` (for all `g : ℝ`);
     - Exact bias-corrected variance contraction factor:
       **`emaVarFactorFinite β t / (1 - β^t)² = ((1 - β) / (1 + β)) * ((1 + β^t) / (1 - β^t))`**,
       matched to the exact ensemble variance of `m̂_t = emaIter β 0 ξ t / (1 - β^t)` on
       uncorrelated variance-`σsq` shocks;
     - Exact bounds `emaVarFactor β ≤ v̂_t ≤ 1` (strict for `0 < β` and `t ≥ 2`), strict monotone
       decrease in `t` for `0 < β < 1`, and exact asymptotic limit `v̂_t → (1 - β) / (1 + β)`!

3. **`Nesterov` (`NAG`) vs. `Heavy-Ball` Critical-Step Phase Margin (`nag_vs_heavyball_critical_step`)**:
   - Reuses `O11.nagCharPoly` and `O06.hbCharPoly` at critical step size `s = η * lam = 1`
     (`0 < β < 1`):
     - `NAG` exhibits exact deadbeat collapse: `nagCharPoly β 1 z = z²`, discriminant `0`,
       unique complex root `z = 0`, and exact finite-time annihilation `x (t + 2) = 0`;
     - `Heavy-Ball` is strictly underdamped for ALL `0 < β < 1`: discriminant `β(β - 4) < 0`,
       every complex root has `μ.im ≠ 0` and exact modulus `‖μ‖ = √β`, giving strict spectral-radius
       separation **`0 < √β < 1`**, and literal overshoot `x 2 = -β ≠ 0` from `(x 0, x 1) = (1, 0)`;
     - Bonus general-`s` `NAG` discriminant factorization:
       `((1 - s)(1 + β))² - 4β(1 - s) = (1 - s)((1 - s)(1 + β)² - 4β)`, strictly `> 0` for `s > 1`.

4. **Concrete Quantitative Witnesses (`lamb_ema_nag_o16_witness`)**:
   - `LAMB` on `ℝ²` (`w = (3, 4)`, `u = (6, -8)`, `η = 1/10`, cap `M = 1/4`);
   - `EMA` at `β = 9/10` (`t = 1` gives `10×` correction and variance factor `1`; `t = 10` gives
     exact `10^10 / 6513215599` and `(10^10 + 9^10) / (19 * (10^10 - 9^10)) ∈ (1/19, 1)`);
   - `NAG` vs. `Heavy-Ball` at `β = 9/10, s = 1` (`0` vs. `√(9/10)`, `Δ_HB = -279/100 < 0`, `x 2 = -9/10`).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LAMB` Layerwise Trust-Ratio Scaling Law (`O01 × O07 × O15`) -/

section LambTrustRatio

/-- Uncapped `LAMB` layerwise trust ratio `r(w, u) = ‖w‖ / ‖u‖`. -/
noncomputable def lambTrustRatio {E : Type*} [NormedAddCommGroup E] (w u : E) : ℝ :=
  ‖w‖ / ‖u‖

/-- Capped `LAMB` trust ratio `min (‖w‖ / ‖u‖) M`. -/
noncomputable def lambCappedTrust {E : Type*} [NormedAddCommGroup E] (M : ℝ) (w u : E) : ℝ :=
  min (lambTrustRatio w u) M

/-- Uncapped `LAMB` update vector `η * (‖w‖ / ‖u‖) • u`. -/
noncomputable def lambStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ) (w u : E) : E :=
  (η * lambTrustRatio w u) • u

/-- Capped `LAMB` update vector `η * min (‖w‖ / ‖u‖) M • u`. -/
noncomputable def lambCappedStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η M : ℝ) (w u : E) : E :=
  (η * lambCappedTrust M w u) • u

/-- **O16 Theorem 1a (`LAMB` Layerwise Trust-Ratio Scaling, Scale Invariance & Cap Bounds)**:
Over ANY real normed space `E`, for `η ≥ 0`, `w ≠ 0`, and `u ≠ 0`:
1. `0 < lambTrustRatio w u`;
2. Exact norm `‖lambStep η w u‖ = η * ‖w‖` and exact relative step `‖lambStep η w u‖ / ‖w‖ = η`;
3. Exact positive-rescaling invariance: `∀ c > 0, lambStep η w (c • u) = lambStep η w u`;
4. For any cap `M > 0`: `0 < r_cap ≤ M`, `‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖)`,
   `‖lambCappedStep η M w u‖ ≤ η * ‖w‖`, `‖lambCappedStep η M w u‖ ≤ η * M * ‖u‖`, and
   `‖lambCappedStep η M w u‖ / ‖w‖ ≤ η` (with equality iff `η = 0 ∨ ‖w‖ ≤ M * ‖u‖`). -/
theorem lamb_trust_ratio_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w u : E} {η : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) :
    0 < lambTrustRatio w u ∧
    ‖lambStep η w u‖ = η * ‖w‖ ∧
    ‖lambStep η w u‖ / ‖w‖ = η ∧
    (∀ c : ℝ, 0 < c → lambStep η w (c • u) = lambStep η w u) ∧
    (∀ M : ℝ, 0 < M →
      0 < lambCappedTrust M w u ∧
      lambCappedTrust M w u ≤ M ∧
      ‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖) ∧
      ‖lambCappedStep η M w u‖ ≤ η * ‖w‖ ∧
      ‖lambCappedStep η M w u‖ ≤ η * M * ‖u‖ ∧
      ‖lambCappedStep η M w u‖ / ‖w‖ ≤ η ∧
      (‖lambCappedStep η M w u‖ / ‖w‖ = η ↔ η = 0 ∨ ‖w‖ ≤ M * ‖u‖)) := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hr_pos : 0 < lambTrustRatio w u := div_pos hw_pos hu_pos
  have hnorm : ‖lambStep η w u‖ = η * ‖w‖ := by
    unfold lambStep
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη hr_pos.le)]
    unfold lambTrustRatio
    field_simp [hu_pos.ne']
  have hrel : ‖lambStep η w u‖ / ‖w‖ = η := by
    rw [hnorm]; field_simp [hw_pos.ne']
  refine ⟨hr_pos, hnorm, hrel, ?_, ?_⟩
  · intro c hc
    unfold lambStep lambTrustRatio
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp [hc.ne', hu_pos.ne']
  · intro M hM
    have hcap_pos : 0 < lambCappedTrust M w u := lt_min hr_pos hM
    have hcap_le : lambCappedTrust M w u ≤ M := min_le_right _ _
    have hcap_norm : ‖lambCappedStep η M w u‖ = η * min ‖w‖ (M * ‖u‖) := by
      unfold lambCappedStep
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hη hcap_pos.le)]
      unfold lambCappedTrust lambTrustRatio
      rw [mul_assoc, min_mul_of_nonneg _ _ hu_pos.le, div_mul_cancel₀ _ hu_pos.ne']
    have hle_w : ‖lambCappedStep η M w u‖ ≤ η * ‖w‖ := by
      rw [hcap_norm]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hη
    have hle_Mu : ‖lambCappedStep η M w u‖ ≤ η * M * ‖u‖ := by
      rw [hcap_norm, mul_assoc]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hη
    have hrel_le : ‖lambCappedStep η M w u‖ / ‖w‖ ≤ η := by
      rw [div_le_iff₀ hw_pos]; exact hle_w
    have hrel_eq : ‖lambCappedStep η M w u‖ / ‖w‖ = η ↔ η = 0 ∨ ‖w‖ ≤ M * ‖u‖ := by
      rw [hcap_norm, div_eq_iff hw_pos.ne']
      constructor
      · intro heq
        by_cases hη0 : η = 0
        · exact Or.inl hη0
        · right
          have hmin_eq : min ‖w‖ (M * ‖u‖) = ‖w‖ :=
            mul_left_cancel₀ hη0 heq
          exact min_eq_left_iff.mp hmin_eq
      · rintro (rfl | hle)
        · ring
        · rw [min_eq_left hle]
    exact ⟨hcap_pos, hcap_le, hcap_norm, hle_w, hle_Mu, hrel_le, hrel_eq⟩

/-- **O16 Theorem 1b (`LAMB` + Decoupled Weight Decay Tangential Pythagorean Identity)**:
Over ANY real inner-product space `E`, if the update `u ≠ 0` is tangent (`⟪w, u⟫_ℝ = 0`, as in
`RMSNorm`/`LayerNorm` radial-fiber geometry `C03`/`E04`), then a decoupled weight-decay `LAMB` step
`w' = (1 - η * lam) • w - lambStep η w u` obeys the exact norm recursion
`‖w'‖² = ((1 - η * lam)² + η²) * ‖w‖²`! -/
theorem lamb_wd_orthogonal_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w u : E} {η lam : ℝ} (hη : 0 ≤ η) (hw : w ≠ 0) (hu : u ≠ 0) (horth : inner ℝ w u = 0) :
    ‖(1 - η * lam) • w - lambStep η w u‖ ^ 2 = ((1 - η * lam) ^ 2 + η ^ 2) * ‖w‖ ^ 2 := by
  have hinner : inner ℝ ((1 - η * lam) • w) (lambStep η w u) = 0 := by
    unfold lambStep
    rw [inner_smul_left, inner_smul_right, horth]
    simp
  rw [norm_sub_sq_real, hinner]
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [(lamb_trust_ratio_scaling hη hw hu).2.1]
  ring

end LambTrustRatio

/-! ### 2. `EMA` Exponential Bias-Correction Exactness & Finite-`t` Variance (`O01 × O10 × D09`) -/

section EmaBiasCorrection

/-- Exact bias-corrected finite-`t` `EMA` variance factor:
`((1 - β) / (1 + β)) * ((1 + β^t) / (1 - β^t))`. -/
noncomputable def emaBiasCorrVarFactor (β : ℝ) (t : ℕ) : ℝ :=
  emaVarFactor β * ((1 + β ^ t) / (1 - β ^ t))

/-- **O16 Theorem 2 (`EMA` Bias-Correction Exactness, Finite-`t` Variance Contraction & Monotonicity)**:
Reusing `O01.emaIter`, `O08.emaIter_zero_eq_sum`, `O10.emaIter_zero_const`, and `D09`'s
`emaVarFactor`, `emaVarFactorFinite`, `ema_weight_sq_sum`, `ensVar`, and `uncorrelated_linear_var`:
For ANY `0 ≤ β < 1` and `t ≥ 1`:
1. Exact constant-signal closed form `emaIter β 0 (fun _ => g) t = (1 - β^t) * g` and exact
   unbiasedness `emaIter β 0 (fun _ => g) t / (1 - β^t) = g` for all `g : ℝ`;
2. Exact algebraic factorization:
   `emaVarFactorFinite β t / (1 - β^t)² = emaBiasCorrVarFactor β t`;
3. Exact ensemble variance of the bias-corrected estimator `m̂_t = emaIter β 0 ξ t / (1 - β^t)` on
   uncorrelated variance-`σsq` shocks: `ensVar p m̂_t = emaBiasCorrVarFactor β t * σsq`;
4. Exact bounds `emaVarFactor β ≤ emaBiasCorrVarFactor β t ≤ 1` (strict lower bound when `0 < β`,
   strict upper bound when `0 < β` and `2 ≤ t`, and exact equality `= 1` at `t = 1`);
5. Strict monotone variance decrease `emaBiasCorrVarFactor β (t + 1) < emaBiasCorrVarFactor β t`
   when `0 < β`;
6. Exact asymptotic limit `Tendsto (emaBiasCorrVarFactor β) atTop (nhds (emaVarFactor β))`. -/
theorem ema_bias_correction_and_variance {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (∀ t : ℕ, ∀ g : ℝ, emaIter β 0 (fun _ => g) t = (1 - β ^ t) * g) ∧
    (∀ t : ℕ, 1 ≤ t → ∀ g : ℝ, emaIter β 0 (fun _ => g) t / (1 - β ^ t) = g) ∧
    (∀ t : ℕ, 1 ≤ t → emaVarFactorFinite β t / (1 - β ^ t) ^ 2 = emaBiasCorrVarFactor β t) ∧
    (∀ {S : Type*} [Fintype S] (p : S → ℝ) (ξ : ℕ → S → ℝ) {σsq : ℝ},
      (∀ k, ensVar p (ξ k) = σsq) →
      (∀ i j, i ≠ j → ∑ ω : S, p ω * (ξ i ω * ξ j ω) = 0) →
      ∀ t : ℕ, 1 ≤ t →
        ensVar p (fun ω => emaIter β 0 (fun k => ξ k ω) t / (1 - β ^ t)) =
          emaBiasCorrVarFactor β t * σsq) ∧
    (emaBiasCorrVarFactor β 1 = 1) ∧
    (∀ t : ℕ, 1 ≤ t →
      emaVarFactor β ≤ emaBiasCorrVarFactor β t ∧
      emaBiasCorrVarFactor β t ≤ 1 ∧
      (0 < β → emaVarFactor β < emaBiasCorrVarFactor β t) ∧
      (0 < β → 2 ≤ t → emaBiasCorrVarFactor β t < 1)) ∧
    (0 < β → ∀ t : ℕ, 1 ≤ t → emaBiasCorrVarFactor β (t + 1) < emaBiasCorrVarFactor β t) ∧
    Tendsto (fun t : ℕ => emaBiasCorrVarFactor β t) atTop (nhds (emaVarFactor β)) := by
  have h1mb_pos : 0 < 1 - β := by linarith
  have h1pb_pos : 0 < 1 + β := by linarith
  have hfac_pos : 0 < emaVarFactor β := div_pos h1mb_pos h1pb_pos
  have hden_pos : ∀ t : ℕ, 1 ≤ t → 0 < 1 - β ^ t := fun t ht => by
    have : β ^ t < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    linarith
  have hfactor : ∀ t : ℕ, 1 ≤ t →
      emaVarFactorFinite β t / (1 - β ^ t) ^ 2 = emaBiasCorrVarFactor β t := by
    intro t ht
    have hd : (1 - β ^ t) ≠ 0 := (hden_pos t ht).ne'
    unfold emaVarFactorFinite emaBiasCorrVarFactor
    have hsq : 1 - β ^ (2 * t) = (1 - β ^ t) * (1 + β ^ t) := by
      rw [mul_comm 2 t, pow_mul]; ring
    rw [hsq]
    field_simp [hd]
  refine ⟨?_, ?_, hfactor, ?_, ?_, ?_, ?_, ?_⟩
  · intro t g
    exact emaIter_zero_const β g (ne_of_lt hβ1) t
  · intro t ht g
    rw [emaIter_zero_const β g (ne_of_lt hβ1) t]
    exact mul_div_cancel_left₀ g (hden_pos t ht).ne'
  · intro S _ p ξ σsq hvar hcov t ht
    have hd : (1 - β ^ t) ≠ 0 := (hden_pos t ht).ne'
    have hrew : (fun ω => emaIter β 0 (fun k => ξ k ω) t / (1 - β ^ t)) =
        fun ω => ∑ k ∈ Finset.range t, ((1 - β) * β ^ (t - 1 - k) / (1 - β ^ t)) * ξ k ω := by
      ext ω
      rw [emaIter_zero_eq_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, uncorrelated_linear_var p ξ σsq t
      (fun k => (1 - β) * β ^ (t - 1 - k) / (1 - β ^ t))
      (fun k _ => hvar k) (fun i j _ _ hij => hcov i j hij)]
    have hsum_div :
        ∑ k ∈ Finset.range t, ((1 - β) * β ^ (t - 1 - k) / (1 - β ^ t)) ^ 2 =
          (∑ k ∈ Finset.range t, ((1 - β) * β ^ (t - 1 - k)) ^ 2) / (1 - β ^ t) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => div_pow _ _ 2
    rw [hsum_div, ema_weight_sq_sum hβ0 hβ1 t, hfactor t ht]
  · unfold emaBiasCorrVarFactor emaVarFactor
    simp only [pow_one]
    field_simp [h1mb_pos.ne', h1pb_pos.ne']
  · intro t ht
    have hd : 0 < 1 - β ^ t := hden_pos t ht
    have hbt_nn : 0 ≤ β ^ t := pow_nonneg hβ0 t
    have hratio_ge1 : 1 ≤ (1 + β ^ t) / (1 - β ^ t) := by
      rw [one_le_div hd]; linarith
    have hlo : emaVarFactor β ≤ emaBiasCorrVarFactor β t := by
      unfold emaBiasCorrVarFactor
      simpa using mul_le_mul_of_nonneg_left hratio_ge1 hfac_pos.le
    have hbt_le : β ^ t ≤ β := by
      simpa [pow_one] using pow_le_pow_of_le_one hβ0 hβ1.le ht
    have hhi : emaBiasCorrVarFactor β t ≤ 1 := by
      unfold emaBiasCorrVarFactor emaVarFactor
      have hden_all : 0 < (1 + β) * (1 - β ^ t) := mul_pos h1pb_pos hd
      rw [div_mul_div_comm, div_le_one hden_all]
      nlinarith
    refine ⟨hlo, hhi, ?_, ?_⟩
    · intro hβp
      unfold emaBiasCorrVarFactor
      have hratio_gt1 : 1 < (1 + β ^ t) / (1 - β ^ t) := by
        rw [one_lt_div hd]; linarith [pow_pos hβp t]
      simpa using mul_lt_mul_of_pos_left hratio_gt1 hfac_pos
    · intro hβp ht2
      unfold emaBiasCorrVarFactor emaVarFactor
      have hbt_lt : β ^ t < β := by
        simpa [pow_one] using pow_lt_pow_right_of_lt_one₀ hβp hβ1 (by omega : 1 < t)
      have hden_all : 0 < (1 + β) * (1 - β ^ t) := mul_pos h1pb_pos hd
      rw [div_mul_div_comm, div_lt_one hden_all]
      nlinarith
  · intro hβp t ht
    unfold emaBiasCorrVarFactor
    refine mul_lt_mul_of_pos_left ?_ hfac_pos
    have hd1 : 0 < 1 - β ^ (t + 1) := hden_pos (t + 1) (by omega)
    have hd2 : 0 < 1 - β ^ t := hden_pos t ht
    have hpow_lt : β ^ (t + 1) < β ^ t := pow_lt_pow_right_of_lt_one₀ hβp hβ1 (by omega)
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  · have hpow0 : Tendsto (fun t : ℕ => β ^ t) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
    have hnum : Tendsto (fun t : ℕ => 1 + β ^ t) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hpow0
    have hden : Tendsto (fun t : ℕ => 1 - β ^ t) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hpow0
    have hquot : Tendsto (fun t : ℕ => (1 + β ^ t) / (1 - β ^ t)) atTop (nhds ((1 + 0) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    have hmul : Tendsto (fun t : ℕ => emaVarFactor β * ((1 + β ^ t) / (1 - β ^ t))) atTop
        (nhds (emaVarFactor β * ((1 + 0) / (1 - 0)))) :=
      tendsto_const_nhds.mul hquot
    simpa [emaBiasCorrVarFactor] using hmul

end EmaBiasCorrection

/-! ### 3. `Nesterov` (`NAG`) vs. `Heavy-Ball` Critical-Step Phase Margin (`O03 × O06 × O11 × O15`) -/

section NagVsHeavyBall

/-- **O16 Theorem 3 (`NAG` Deadbeat Collapse vs. `Heavy-Ball` Underdamped Oscillation at `η λ = 1`)**:
Reusing `O11.nagCharPoly` and `O06.hbCharPoly`, for ANY momentum `0 < β < 1`:
1. At `s = η * lam = 1`, `NAG` collapses to `z²`:
   - `∀ z : ℝ, nagCharPoly β 1 z = z²`;
   - Discriminant `= 0`, unique complex root `z = 0`;
   - Exact finite-time deadbeat trajectory: `x (t + 2) = 0` for all `t : ℕ`;
2. At `s = η * lam = 1`, `Heavy-Ball` is strictly underdamped (guaranteed complex ringing):
   - Discriminant `β² - 4β = β(β - 4) < 0`;
   - Every complex root `μ` of `hbCharPoly β 1 μ = 0` satisfies `μ.im ≠ 0` and exact modulus `‖μ‖ = √β`;
3. Strict spectral-radius separation: **`0 < √β ∧ √β < 1`**;
4. Literal overshoot witness at `x 0 = 1, x 1 = 0`: `Heavy-Ball` yields **`x 2 = -β ≠ 0`**
   (whereas `NAG` yields `x 2 = 0`);
5. General-`s` `NAG` discriminant factorization:
   `((1 - s)(1 + β))² - 4β(1 - s) = (1 - s)((1 - s)(1 + β)² - 4β)`, strictly `> 0` whenever `s > 1`. -/
theorem nag_vs_heavyball_critical_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ z : ℝ, nagCharPoly β 1 z = z ^ 2) ∧
    (((1 - (1 : ℝ)) * (1 + β)) ^ 2 - 4 * (β * (1 - 1)) = 0) ∧
    (∀ z : ℂ, z ^ 2 - (((1 - (1 : ℝ)) * (1 + β) : ℝ) : ℂ) * z + ((β * (1 - 1) : ℝ) : ℂ) = 0 →
      z = 0) ∧
    (∀ x : ℕ → ℝ,
      (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + β) * x (t + 1) - β * (1 - 1) * x t) →
      ∀ t : ℕ, x (t + 2) = 0) ∧
    (β ^ 2 - 4 * β = β * (β - 4) ∧ β ^ 2 - 4 * β < 0) ∧
    (∀ μ : ℂ, hbCharPoly β 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt β) ∧
    (0 < Real.sqrt β ∧ Real.sqrt β < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
      (∀ t : ℕ, x (t + 2) = (1 + β - 1) * x (t + 1) - β * x t) →
      x 2 = -β ∧ x 2 ≠ 0) ∧
    (∀ s : ℝ,
      ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s)) = (1 - s) * ((1 - s) * (1 + β) ^ 2 - 4 * β) ∧
      (1 < s → 0 < ((1 - s) * (1 + β)) ^ 2 - 4 * (β * (1 - s)))) := by
  refine ⟨?_, by norm_num, ?_, ?_, ⟨by ring, by nlinarith⟩, ?_, ?_, ?_, ?_⟩
  · intro z; unfold nagCharPoly; ring
  · intro z hz
    have hsq : z ^ 2 = 0 := by simpa using hz
    exact pow_eq_zero_iff (by norm_num) |>.mp hsq
  · intro x hrec t
    rw [hrec t]; ring
  · intro μ hμ
    unfold hbCharPoly at hμ
    have hsimp : μ ^ 2 - (β : ℂ) * μ + (β : ℂ) = 0 := by
      have : ((1 + β - 1 : ℝ) : ℂ) = (β : ℂ) := by push_cast; ring
      rwa [this] at hμ
    have him : μ.im ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re hsimp
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, h0, mul_zero, Complex.zero_re] at hre
      nlinarith [sq_nonneg (μ.re - β / 2)]
    have him_eq : 2 * μ.re - β = 0 := by
      have hi := congrArg Complex.im hsimp
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at hi
      have hfac : μ.im * (2 * μ.re - β) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left him
    have hre_eq : μ.re ^ 2 - μ.im ^ 2 - β * μ.re + β = 0 := by
      have hr := congrArg Complex.re hsimp
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hr
      linarith
    have hnsq : ‖μ‖ ^ 2 = β := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    have hnorm : ‖μ‖ = Real.sqrt β := by
      rw [← Real.sqrt_sq (norm_nonneg μ), hnsq]
    exact ⟨him, hnorm⟩
  · refine ⟨Real.sqrt_pos.mpr hβ0, ?_⟩
    calc Real.sqrt β < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ0.le hβ1
      _ = 1 := Real.sqrt_one
  · intro x hx0 hx1 hrec
    have hx2 : x 2 = -β := by
      have h := hrec 0; simp [hx0, hx1] at h; linarith
    exact ⟨hx2, by linarith⟩
  · intro s
    refine ⟨by ring, fun hs => ?_⟩
    have h1 : 1 - s < 0 := by linarith
    have h2 : (1 - s) * (1 + β) ^ 2 - 4 * β < 0 := by nlinarith [sq_nonneg (1 + β)]
    nlinarith

end NagVsHeavyBall

/-! ### 4. Concrete Quantitative Witnesses (`lamb_ema_nag_o16_witness`) -/

section Witnesses

/-- **O16 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `LAMB` on `ℝ²` (`w = (3, 4)`, `u = (6, -8)`, `η = 1/10`): trust ratio `1/2`, exact relative step
   `1/10`, scaling invariance at `c = 7`, capped trust at `M = 1/4` gives norm `1/4` (rel step `1/20 < 1/10`);
2. `EMA` at `β = 9/10`: `t = 1` gives `10×` bias-correction factor and variance factor `1`;
   `t = 10` gives exact bias-correction factor `10^10 / 6513215599` and bias-corrected variance factor
   `(10^10 + 9^10) / (19 * (10^10 - 9^10))` strictly in `(1/19, 1)`;
3. `NAG` vs. `Heavy-Ball` at `β = 9/10, s = 1`: `NAG` root `0` & `x 2 = 0`, `Heavy-Ball`
   discriminant `-279/100 < 0`, root modulus `√(9/10) ∈ (0, 1)`, and overshoot `x 2 = -9/10 ≠ 0`. -/
theorem lamb_ema_nag_o16_witness :
    (let w : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![3, 4]
     let u : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![6, -8]
     lambTrustRatio w u = 1 / 2 ∧
     ‖lambStep (1 / 10) w u‖ / ‖w‖ = 1 / 10 ∧
     lambStep (1 / 10) w ((7 : ℝ) • u) = lambStep (1 / 10) w u ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ = 1 / 4 ∧
     ‖lambCappedStep (1 / 10) (1 / 4) w u‖ / ‖w‖ = 1 / 20) ∧
    (1 / (1 - (9 / 10 : ℝ) ^ 1) = 10 ∧
     emaBiasCorrVarFactor (9 / 10) 1 = 1 ∧
     1 / (1 - (9 / 10 : ℝ) ^ 10) = (10 : ℝ) ^ 10 / 6513215599 ∧
     emaBiasCorrVarFactor (9 / 10) 10 =
       ((10 : ℝ) ^ 10 + 9 ^ 10) / (19 * ((10 : ℝ) ^ 10 - 9 ^ 10)) ∧
     (1 / 19 : ℝ) < emaBiasCorrVarFactor (9 / 10) 10 ∧
     emaBiasCorrVarFactor (9 / 10) 10 < 1) ∧
    ((9 / 10 : ℝ) ^ 2 - 4 * (9 / 10) = -279 / 100 ∧
     (∀ μ : ℂ, hbCharPoly (9 / 10) 1 μ = 0 → μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt (9 / 10)) ∧
     (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 0 →
       (∀ t : ℕ, x (t + 2) = (1 + (9 / 10) - 1) * x (t + 1) - (9 / 10) * x t) →
       x 2 = -(9 / 10)) ∧
     (∀ x : ℕ → ℝ,
       (∀ t : ℕ, x (t + 2) = (1 - 1) * (1 + (9 / 10)) * x (t + 1) - (9 / 10) * (1 - 1) * x t) →
       x 2 = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w u
    have hw_norm : ‖w‖ = 5 := by
      have hsq : ‖w‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [w, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg w]
    have hu_norm : ‖u‖ = 10 := by
      have hsq : ‖u‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [u, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg u]
    have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm; norm_num at hw_norm
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hL := lamb_trust_ratio_scaling (η := 1 / 10) (by norm_num) hw_ne hu_ne
    have hcap := hL.2.2.2.2 (1 / 4) (by norm_num)
    have hcap_norm : ‖lambCappedStep (1 / 10) (1 / 4) w u‖ = 1 / 4 := by
      rw [hcap.2.2.1, hw_norm, hu_norm]; norm_num
    refine ⟨by unfold lambTrustRatio; rw [hw_norm, hu_norm]; norm_num, hL.2.2.1,
      hL.2.2.2.1 7 (by norm_num), hcap_norm, by rw [hcap_norm, hw_norm]; norm_num⟩
  · have hE := ema_bias_correction_and_variance.{0} (β := 9 / 10) (by norm_num) (by norm_num)
    have hbnd := hE.2.2.2.2.2.1 10 (by norm_num)
    have hfac_val : emaVarFactor (9 / 10) = 1 / 19 := by unfold emaVarFactor; norm_num
    refine ⟨by norm_num, hE.2.2.2.2.1, by norm_num, ?_, ?_, hbnd.2.2.2 (by norm_num) (by norm_num)⟩
    · unfold emaBiasCorrVarFactor emaVarFactor; norm_num
    · rw [← hfac_val]; exact hbnd.2.2.1 (by norm_num)
  · have hN := nag_vs_heavyball_critical_step (β := 9 / 10) (by norm_num) (by norm_num)
    refine ⟨by norm_num, hN.2.2.2.2.2.1,
      fun x h0 h1 hrec => (hN.2.2.2.2.2.2.2.1 x h0 h1 hrec).1,
      fun x hrec => hN.2.2.2.1 x hrec 0⟩

end Witnesses

end TheoryLab.NNSubRiemannian
