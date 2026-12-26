import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# D14 (`D01 × D04 × D06 × D11 × O14` | Deepens `D-1`, `D-3`, `D-4`, `D-5`):
# Linear Cooldown Variance Law, Spectral-Bias Time Ratio & Model-Soup Diversity Gain

Formalizes three foundational training-dynamics theorems covering cooldown schedules,
frequency/spectral convergence separation, and weight-space ensemble averaging:

1. **Linear-Decay Cooldown Exact Sum & Variance Ratio (`linear_cooldown_variance_law`)**:
   - Defines `linCooldown η0 T t = η0 * (1 - t / T)`.
   - For ALL `η0 > 0` and `T ≥ 1`:
     - Exact step-size sum: `∑_{t=0}^{T-1} η_t = η0 * (T + 1) / 2`;
     - Exact squared sum: `∑_{t=0}^{T-1} η_t² = η0² * (T + 1) * (2T + 1) / (6T)`;
     - Exact variance-to-progress² ratio:
       `(∑ η_t²) / (∑ η_t)² = 2 * (2T + 1) / (3 * T * (T + 1))`,
       satisfying `ratio < 4 / (3T)` for all `T ≥ 1` and `1 / T < ratio` for all `T ≥ 2`
       (compared to constant LR's `1 / T`);
     - Exact final-step variance: `(linCooldown η0 T (T - 1))² = η0² / T²` (`O(1/T²)` decay!).

2. **Exact Spectral-Bias Time-to-Accuracy Separation (`spectral_bias_time_ratio`)**:
   - Defines `modeResidual r0 lam t = r0 * exp (-lam * t)`.
   - For ALL `0 < ε < r0` and `0 < lamJ < lamK`:
     - Hitting times `tM lam = log(r0 / ε) / lam` satisfy `0 < tM lamK < tM lamJ`;
     - Exact hitting `modeResidual r0 lam (tM lam) = ε` and strict drop for `t > tM lam`;
     - Exact timescale ratio: `tM lamJ / tM lamK = lamK / lamJ > 1`;
     - Strict residual ordering for ALL `t > 0`: `modeResidual r0 lamK t < modeResidual r0 lamJ t`.

3. **Model-Soup / Ensemble Averaging Exact Pythagorean Diversity Gain (`model_soup_diversity_gain`)**:
   - Over ANY real vector space `E` and ANY real inner product space `F`, ANY linear map
     `A : E →ₗ[ℝ] F`, target `b : F`, weights `p : Fin M → ℝ` (`p_m ≥ 0`, `∑ p_m = 1`),
     and models `w : Fin M → E` with soup `wBar = ∑ p_m • w_m`:
     - Exact bias-diversity decomposition:
       `∑ p_m ‖A w_m - b‖² - ‖A wBar - b‖² = ∑ p_m ‖A w_m - A wBar‖²`;
     - Universal Jensen dominance: `‖A wBar - b‖² ≤ ∑ p_m ‖A w_m - b‖²`;
     - Strict risk improvement whenever some `p_m > 0` has `A w_m ≠ A wBar`.

4. **Concrete Quantitative Witnesses (`cooldown_spectral_soup_d14_witness`)**:
   - Linear cooldown `η0 = 1, T = 10`: `∑ η_t = 11/2`, `∑ η_t² = 77/20`, ratio `7/55 ∈ (1/10, 2/15)`,
     and final step variance `1/100`;
   - Spectral bias `r0 = e², ε = 1, lamK = 4, lamJ = 1`: `tK = 1/2`, `tJ = 2`, exact `4×` gap;
   - Model soup on `ℝ²` (`A = id, b = 0, w = (e_0, e_1), p = (1/2, 1/2)`):
     weighted individual MSE `1` → soup MSE `1/2`, exact gain **`1/2 > 0`**!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Linear-Decay Cooldown Exact Sum & Variance Ratio (`D04 × D11 × O14`) -/

section LinearCooldown

/-- Linear-decay cooldown schedule `η_t = η0 * (1 - t / T)`. -/
noncomputable def linCooldown (η0 : ℝ) (T t : ℕ) : ℝ :=
  η0 * (1 - (t : ℝ) / (T : ℝ))

private lemma sum_range_cast (n : ℕ) :
    ∑ t ∈ Finset.range n, (t : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma sum_range_cast_sq (n : ℕ) :
    ∑ t ∈ Finset.range n, (t : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

/-- **D14 Theorem 1 (Linear-Decay Cooldown Exact Sum, Variance Ratio & `O(1/T²)` Final Variance)**:
For ALL `η0 > 0` and `T ≥ 1`:
1. `∑_{t=0}^{T-1} η_t = η0 * (T + 1) / 2`;
2. `∑_{t=0}^{T-1} η_t² = η0² * (T + 1) * (2T + 1) / (6T)`;
3. `(∑ η_t²) / (∑ η_t)² = 2 * (2T + 1) / (3 * T * (T + 1))`, strictly `< 4 / (3T)` for all `T ≥ 1`
   and strictly `> 1 / T` for all `T ≥ 2`;
4. `(linCooldown η0 T (T - 1))² = η0² / T²`. -/
theorem linear_cooldown_variance_law {η0 : ℝ} (hη0 : 0 < η0) {T : ℕ} (hT : 1 ≤ T) :
    let S1 := ∑ t ∈ Finset.range T, linCooldown η0 T t
    let S2 := ∑ t ∈ Finset.range T, linCooldown η0 T t ^ 2
    S1 = η0 * ((T : ℝ) + 1) / 2 ∧
    S2 = η0 ^ 2 * (((T : ℝ) + 1) * (2 * (T : ℝ) + 1)) / (6 * (T : ℝ)) ∧
    S2 / S1 ^ 2 = 2 * (2 * (T : ℝ) + 1) / (3 * (T : ℝ) * ((T : ℝ) + 1)) ∧
    S2 / S1 ^ 2 < 4 / (3 * (T : ℝ)) ∧
    (2 ≤ T → 1 / (T : ℝ) < S2 / S1 ^ 2) ∧
    linCooldown η0 T (T - 1) ^ 2 = η0 ^ 2 / (T : ℝ) ^ 2 := by
  intro S1 S2
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hS1 : S1 = η0 * ((T : ℝ) + 1) / 2 := by
    dsimp only [S1, linCooldown]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, sum_range_cast]
    field_simp [hT_ne]; ring
  have hS2 : S2 = η0 ^ 2 * (((T : ℝ) + 1) * (2 * (T : ℝ) + 1)) / (6 * (T : ℝ)) := by
    dsimp only [S2, linCooldown]
    have hrew : ∀ t ∈ Finset.range T,
        (η0 * (1 - (t : ℝ) / (T : ℝ))) ^ 2 =
          η0 ^ 2 * (1 - (2 / (T : ℝ)) * (t : ℝ) + (1 / (T : ℝ) ^ 2) * (t : ℝ) ^ 2) := by
      intro t _; field_simp [hT_ne]; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_range_cast, sum_range_cast_sq]
    field_simp [hT_ne]; ring
  have hratio : S2 / S1 ^ 2 = 2 * (2 * (T : ℝ) + 1) / (3 * (T : ℝ) * ((T : ℝ) + 1)) := by
    rw [hS1, hS2]
    have hTp1 : (T : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hT_ne, hη0.ne', hTp1]; ring
  refine ⟨hS1, hS2, hratio, ?_, ?_, ?_⟩
  · rw [hratio]
    have hden1 : 0 < 3 * (T : ℝ) * ((T : ℝ) + 1) := by positivity
    have hden2 : 0 < 3 * (T : ℝ) := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  · intro hT2
    rw [hratio]
    have hTr : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hden2 : 0 < 3 * (T : ℝ) * ((T : ℝ) + 1) := by positivity
    rw [div_lt_div_iff₀ hT_pos hden2]
    nlinarith
  · unfold linCooldown
    rw [Nat.cast_sub hT, Nat.cast_one]
    field_simp [hT_ne]; ring

end LinearCooldown

/-! ### 2. Exact Spectral-Bias Time-to-Accuracy Separation (`D01 × D06`) -/

section SpectralBias

/-- Exponential residual decay `r_m(t) = r0 * exp (-lam * t)` along an eigenmode `lam`. -/
noncomputable def modeResidual (r0 lam t : ℝ) : ℝ :=
  r0 * Real.exp (-lam * t)

/-- **D14 Theorem 2 (Exact Spectral-Bias Hitting Time & Ratio Separation)**:
For ALL `0 < ε < r0` and `0 < lamJ < lamK`, with `tM lam = log(r0 / ε) / lam`:
1. `0 < tM lamK ∧ tM lamK < tM lamJ`;
2. Exact hitting: `modeResidual r0 lamK (tM lamK) = ε` and `modeResidual r0 lamJ (tM lamJ) = ε`;
3. Strict decay past hitting: `∀ t > tM lamK, modeResidual r0 lamK t < ε`;
4. Exact ratio separation: `tM lamJ / tM lamK = lamK / lamJ ∧ 1 < lamK / lamJ`;
5. Strict residual gap for all positive times: `∀ t > 0, modeResidual r0 lamK t < modeResidual r0 lamJ t`. -/
theorem spectral_bias_time_ratio {r0 ε lamJ lamK : ℝ}
    (hε : 0 < ε) (hr : ε < r0) (hlamJ : 0 < lamJ) (hlam : lamJ < lamK) :
    let tK := Real.log (r0 / ε) / lamK
    let tJ := Real.log (r0 / ε) / lamJ
    (0 < tK ∧ tK < tJ) ∧
    (modeResidual r0 lamK tK = ε ∧ modeResidual r0 lamJ tJ = ε) ∧
    (∀ t : ℝ, tK < t → modeResidual r0 lamK t < ε) ∧
    (tJ / tK = lamK / lamJ ∧ 1 < lamK / lamJ) ∧
    (∀ t : ℝ, 0 < t → modeResidual r0 lamK t < modeResidual r0 lamJ t) := by
  intro tK tJ
  have hr0 : 0 < r0 := lt_trans hε hr
  have hlamK : 0 < lamK := lt_trans hlamJ hlam
  have hratio_gt1 : 1 < r0 / ε := (one_lt_div hε).mpr hr
  have hlog_pos : 0 < Real.log (r0 / ε) := Real.log_pos hratio_gt1
  have hit : ∀ lam : ℝ, 0 < lam → modeResidual r0 lam (Real.log (r0 / ε) / lam) = ε := by
    intro lam hlp
    unfold modeResidual
    have hmul : -lam * (Real.log (r0 / ε) / lam) = -Real.log (r0 / ε) := by
      field_simp [hlp.ne']
    rw [hmul, Real.exp_neg, Real.exp_log (div_pos hr0 hε)]
    field_simp [hr0.ne', hε.ne']
  have hitK := hit lamK hlamK
  have hitJ := hit lamJ hlamJ
  refine ⟨⟨div_pos hlog_pos hlamK, div_lt_div_of_pos_left hlog_pos hlamJ hlam⟩,
    ⟨hitK, hitJ⟩, ?_, ?_, ?_⟩
  · intro t ht
    calc modeResidual r0 lamK t
        = r0 * Real.exp (-lamK * t) := rfl
      _ < r0 * Real.exp (-lamK * tK) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hr0
      _ = ε := hitK
  · refine ⟨?_, (one_lt_div hlamJ).mpr hlam⟩
    dsimp only [tK, tJ]
    field_simp [hlog_pos.ne', hlamJ.ne', hlamK.ne']
  · intro t ht
    unfold modeResidual
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hr0

end SpectralBias

/-! ### 3. Model-Soup / Ensemble Averaging Exact Pythagorean Diversity Gain (`D04 × D12`) -/

section ModelSoup

/-- **D14 Theorem 3 (Model-Soup / Ensemble Averaging Exact Pythagorean Diversity Gain)**:
Over ANY real vector space `E` and real inner product space `F`, for ANY linear map
`A : E →ₗ[ℝ] F`, target `b : F`, convex weights `p : Fin M → ℝ` (`p_m ≥ 0`, `∑ p_m = 1`),
and ensemble members `w : Fin M → E` with soup `wBar = ∑ p_m • w_m`:
1. Exact bias-diversity identity:
   `∑ m, p m * ‖A (w m) - b‖² - ‖A wBar - b‖² = ∑ m, p m * ‖A (w m) - A wBar‖²`;
2. Universal Jensen dominance: `‖A wBar - b‖² ≤ ∑ m, p m * ‖A (w m) - b‖²`;
3. Strict improvement under disagreement:
   `(∃ m, 0 < p m ∧ A (w m) ≠ A wBar) → ‖A wBar - b‖² < ∑ m, p m * ‖A (w m) - b‖²`. -/
theorem model_soup_diversity_gain {E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {M : ℕ} (A : E →ₗ[ℝ] F) (b : F) (p : Fin M → ℝ) (w : Fin M → E)
    (hp_nn : ∀ m, 0 ≤ p m) (hp_sum : ∑ m : Fin M, p m = 1) :
    let wBar : E := ∑ m : Fin M, p m • w m
    (∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2 - ‖A wBar - b‖ ^ 2 =
      ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2) ∧
    (‖A wBar - b‖ ^ 2 ≤ ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2) ∧
    ((∃ m : Fin M, 0 < p m ∧ A (w m) ≠ A wBar) →
      ‖A wBar - b‖ ^ 2 < ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2) := by
  intro wBar
  have hAwBar : A wBar = ∑ m : Fin M, p m • A (w m) := by
    dsimp only [wBar]; simp [map_sum, map_smul]
  have hzero : ∑ m : Fin M, p m • (A (w m) - A wBar) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum, one_smul, hAwBar, sub_self]
  have hcross : ∑ m : Fin M, p m * inner ℝ (A (w m) - A wBar) (A wBar - b) = 0 := by
    calc ∑ m : Fin M, p m * inner ℝ (A (w m) - A wBar) (A wBar - b)
        = ∑ m : Fin M, inner ℝ (p m • (A (w m) - A wBar)) (A wBar - b) :=
            Finset.sum_congr rfl fun m _ => (real_inner_smul_left _ _ _).symm
      _ = inner ℝ (∑ m : Fin M, p m • (A (w m) - A wBar)) (A wBar - b) :=
            (sum_inner _ _ _).symm
      _ = 0 := by rw [hzero, inner_zero_left]
  have hexpand : ∀ m : Fin M,
      ‖A (w m) - b‖ ^ 2 =
        ‖A (w m) - A wBar‖ ^ 2 +
        2 * inner ℝ (A (w m) - A wBar) (A wBar - b) +
        ‖A wBar - b‖ ^ 2 := by
    intro m
    have hsplit : A (w m) - b = (A (w m) - A wBar) + (A wBar - b) := by abel
    rw [hsplit, norm_add_sq_real]
  have hsum_eq :
      ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2 =
        ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2 + ‖A wBar - b‖ ^ 2 := by
    have h1 : ∑ m : Fin M, p m * ‖A (w m) - b‖ ^ 2 =
        (∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2) +
        2 * (∑ m : Fin M, p m * inner ℝ (A (w m) - A wBar) (A wBar - b)) +
        (∑ m : Fin M, p m) * ‖A wBar - b‖ ^ 2 := by
      simp_rw [hexpand, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h1, hcross, hp_sum]; ring
  have hdiv_nn : 0 ≤ ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2 :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hp_nn m) (sq_nonneg _)
  refine ⟨by linarith [hsum_eq], by linarith [hsum_eq, hdiv_nn], ?_⟩
  rintro ⟨m0, hm0_pos, hne⟩
  have hterm_pos : 0 < p m0 * ‖A (w m0) - A wBar‖ ^ 2 :=
    mul_pos hm0_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hdiv_pos : 0 < ∑ m : Fin M, p m * ‖A (w m) - A wBar‖ ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum
      (f := fun m => p m * ‖A (w m) - A wBar‖ ^ 2)
      (fun m _ => mul_nonneg (hp_nn m) (sq_nonneg _)) (Finset.mem_univ m0))
  linarith [hsum_eq, hdiv_pos]

end ModelSoup

/-! ### 4. Concrete Quantitative Witnesses (`cooldown_spectral_soup_d14_witness`) -/

section Witnesses

/-- **D14 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Linear cooldown `η0 = 1, T = 10`: `∑ η_t = 11/2`, `∑ η_t² = 77/20`, ratio `7/55 ∈ (1/10, 2/15)`,
   and final-step variance `η_9² = 1/100`;
2. Spectral bias `r0 = e², ε = 1, lamK = 4, lamJ = 1`: `tK = 1/2`, `tJ = 2`, exact `4×` ratio;
3. Model soup on `ℝ²` (`A = id, b = 0, w = (e₀, e₁), p = (1/2, 1/2)`):
   weighted individual MSE `1` vs. soup MSE `1/2`, exact Pythagorean gain `1/2 > 0`! -/
theorem cooldown_spectral_soup_d14_witness :
    (let S1 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t
     let S2 := ∑ t ∈ Finset.range 10, linCooldown 1 10 t ^ 2
     S1 = 11 / 2 ∧ S2 = 77 / 20 ∧ S2 / S1 ^ 2 = 7 / 55 ∧
     1 / 10 < S2 / S1 ^ 2 ∧ S2 / S1 ^ 2 < 2 / 15 ∧
     linCooldown 1 10 9 ^ 2 = 1 / 100) ∧
    (let tK := Real.log (Real.exp 2 / 1) / 4
     let tJ := Real.log (Real.exp 2 / 1) / 1
     tK = 1 / 2 ∧ tJ = 2 ∧ tJ / tK = 4 ∧
     modeResidual (Real.exp 2) 4 tK = 1 ∧ modeResidual (Real.exp 2) 1 tJ = 1) ∧
    (let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
     let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
     let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e1]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let wBar := ∑ m : Fin 2, p m • w m
     ∑ m : Fin 2, p m * ‖w m‖ ^ 2 = 1 ∧ ‖wBar‖ ^ 2 = 1 / 2 ∧
     ‖wBar‖ ^ 2 < ∑ m : Fin 2, p m * ‖w m‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S1 S2
    have hcd := linear_cooldown_variance_law (η0 := 1) (by norm_num) (T := 10) (by norm_num)
    have hS1 : S1 = 11 / 2 := by dsimp only [S1]; rw [hcd.1]; norm_num
    have hS2 : S2 = 77 / 20 := by dsimp only [S2]; rw [hcd.2.1]; norm_num
    have hrat : S2 / S1 ^ 2 = 7 / 55 := by rw [hS1, hS2]; norm_num
    have hfin : linCooldown 1 10 9 ^ 2 = 1 / 100 := by
      have h := hcd.2.2.2.2.2; norm_num at h; exact h
    exact ⟨hS1, hS2, hrat, by rw [hrat]; norm_num, by rw [hrat]; norm_num, hfin⟩
  · intro tK tJ
    have hlt : (1 : ℝ) < Real.exp 2 := by
      have := Real.exp_lt_exp.mpr (show (0 : ℝ) < 2 by norm_num)
      rwa [Real.exp_zero] at this
    have hsb := spectral_bias_time_ratio (r0 := Real.exp 2) (ε := 1) (lamJ := 1) (lamK := 4)
      (by norm_num) hlt (by norm_num) (by norm_num)
    have htK : tK = 1 / 2 := by dsimp only [tK]; rw [div_one, Real.log_exp]; norm_num
    have htJ : tJ = 2 := by dsimp only [tJ]; rw [div_one, div_one, Real.log_exp]
    exact ⟨htK, htJ, by rw [htK, htJ]; norm_num, hsb.2.1.1, hsb.2.1.2⟩
  · intro e0 e1 w p wBar
    have hp_nn : ∀ m : Fin 2, 0 ≤ p m := by intro m; fin_cases m <;> norm_num [p]
    have hp_sum : ∑ m : Fin 2, p m = 1 := by simp [p, Fin.sum_univ_two]; norm_num
    have hne : w 0 ≠ wBar := by
      intro heq
      have h0 : (w 0) 0 = wBar 0 := congr_arg (fun v => v 0) heq
      simp [w, wBar, p, e0, e1, Fin.sum_univ_two] at h0
    have hms := model_soup_diversity_gain (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
      0 p w hp_nn hp_sum
    have hsum1 : ∑ m : Fin 2, p m * ‖w m‖ ^ 2 = 1 := by
      simp [w, p, e0, e1, Fin.sum_univ_two, EuclideanSpace.norm_single]
      norm_num
    have hbar_sq : ‖wBar‖ ^ 2 = 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, wBar, p, e0, e1, Fin.sum_univ_two]
      norm_num
    have hlt := hms.2.2 ⟨0, by norm_num [p], hne⟩
    simp only [LinearMap.id_apply, sub_zero] at hlt
    exact ⟨hsum1, hbar_sq, hlt⟩

end Witnesses

end TheoryLab.NNSubRiemannian
