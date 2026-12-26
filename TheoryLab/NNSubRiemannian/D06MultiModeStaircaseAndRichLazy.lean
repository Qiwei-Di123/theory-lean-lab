import TheoryLab.NNSubRiemannian.D01LongTimeDynamics
import TheoryLab.NNSubRiemannian.D02LazyRichPhaseTransition

/-!
# D06 (`D01 × D02` | Upgrades `D-1 → ✅`): Multi-Mode Staircase Learning, Sequential Plateaus & Multi-Mode Rich-vs-Lazy Phase Separation

Upgrades **`D01`** and **`D02`** from single scalar modes to **arbitrary finite rank `r` multi-mode
systems** (diagonalized singular values `σ : Fin r → ℝ`, orthogonal feature subspaces):

1. **Multi-Mode Global Logistic Solution & Monotonic Squared-Loss Staircase
   (`multimode_logistic_loss_global`, `multimode_staircase_plateau_separation`)**:
   - For ANY rank `r : ℕ`, positive singular values `σ : Fin r → ℝ`, and initializations
     `0 < ε_k < σ_k`: every mode `y_k(t) = logisticFlow (σ k) (ε k) t` stays in `(0, σ_k)` and
     solves `ẏ_k = 2 y_k (σ_k - y_k)` globally; total squared Frobenius loss
     `L(t) = ½ ∑_k (σ_k - y_k(t))²` has exact dissipation `-2 ∑_k y_k(t) (σ_k - y_k(t))² ≤ 0`
     and converges to `0`.
   - **Exact Sequential Plateau Separation Window**: for any mode pair with `4 σ_j ≤ σ_i`,
     `0 < ε < σ_j / 2`, and `ε ≤ σ_j² / (σ_i + 2 σ_j)` (note Lean caught that `ε ≤ σ_j² / σ_i`
     fails at the boundary due to the `-2 ε σ_j` cross term!), at `t_mid = log((σ_i - ε) / ε) / σ_i`
     strong mode `i` hits **exact `σ_i - ε`** while weak mode `j` stays strictly **`< σ_j / 2`**.
2. **Multi-Mode Global Rich-vs-Lazy Phase Separation (`multimode_lazyRich_separation`)**:
   For ANY rank `r ≥ 1` with per-mode imbalances `α_k ≥ α_min > 0` (Lazy) or `0 < α_k ≤ α_max` (Rich)
   and targets `σ_k > 0`:
   - **Lazy Relative NTK Drift**:
     `∑_k (K_{α_k}(σ_k) - K_{α_k}(0)) / (∑_k K_{α_k}(0)) < 2 (∑_k σ_k²) / α_min⁴`;
   - **Lazy Parameter Travel**:
     `∑_k ‖Δθ_k(∞)‖² < (2 / α_min²) * ∑_k σ_k²`;
   - **Rich Absolute NTK Jump**:
     `2 (∑_k σ_k) - r * α_max² < ∑_k (K_{α_k}(σ_k) - K_{α_k}(0))`;
   - **Rich Nuclear-Norm Convergence**:
     `2 ∑_k σ_k < ∑_k (w_{1,k}*² + w_{2,k}*²) < 2 ∑_k σ_k + r * α_max²`.
3. **Concrete `r = 2` Witnesses (`multimode_staircase_d06_witness`)**:
   - `r = 2` singular values `σ = (4, 1)` (`ε = 1/100`): at `t_mid = log(399)/4`, mode `4` hits
     exact `399/100` while mode `1` stays `< 1/2`;
   - `r = 2` Lazy (`α = 10`) relative NTK drift `< 34 / 10000` vs. Rich (`α = 1/10`) absolute NTK
     growth `> 998 / 100`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Multi-Mode Logistic Matrix-Factorization Dynamics & Sequential Plateau Window -/

/-- Total multi-mode squared Frobenius loss `L(t) = ½ ∑_k (σ_k - y_k(t))²`. -/
noncomputable def multiModeLoss {r : ℕ} (σ ε : Fin r → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin r, (σ k - logisticFlow (σ k) (ε k) t) ^ 2

/-- **D06 Theorem 1a (Global Multi-Mode Logistic Solution & Monotonic Squared-Loss Dissipation)**:
For ANY rank `r : ℕ`, targets `σ : Fin r → ℝ`, and initializations `0 < ε_k < σ_k`:
1. Every mode stays strictly inside `(0, σ_k)` and solves `ẏ_k = 2 y_k (σ_k - y_k)` globally;
2. Total squared loss `L(t)` has exact derivative `-2 ∑_k y_k(t) (σ_k - y_k(t))² ≤ 0` for ALL `t`;
3. Global convergence `Tendsto (multiModeLoss σ ε) atTop (𝓝 0)`! -/
theorem multimode_logistic_loss_global {r : ℕ} (σ ε : Fin r → ℝ)
    (hε : ∀ k, 0 < ε k) (hε_lt : ∀ k, ε k < σ k) :
    (∀ k t, 0 < logisticFlow (σ k) (ε k) t ∧ logisticFlow (σ k) (ε k) t < σ k) ∧
    (∀ t : ℝ, HasDerivAt (multiModeLoss σ ε)
      (-2 * ∑ k : Fin r, logisticFlow (σ k) (ε k) t *
        (σ k - logisticFlow (σ k) (ε k) t) ^ 2) t) ∧
    Tendsto (multiModeLoss σ ε) atTop (𝓝 0) := by
  have hmode := fun k => depth2_logistic_exact_timescale (hε k) (hε_lt k)
  refine ⟨fun k t => (hmode k).2.1 t, fun t => ?_, ?_⟩
  · unfold multiModeLoss
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => by
      have hd : HasDerivAt (fun s => σ k - logisticFlow (σ k) (ε k) s)
          (0 - 2 * logisticFlow (σ k) (ε k) t * (σ k - logisticFlow (σ k) (ε k) t)) t :=
        (hasDerivAt_const t (σ k)).sub ((hmode k).2.2.1 t)
      exact hd.pow 2
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · have hmode0 : ∀ k : Fin r,
        Tendsto (fun t => (σ k - logisticFlow (σ k) (ε k) t) ^ 2) atTop (𝓝 0) := fun k => by
      have hσ_pos : 0 < σ k := lt_trans (hε k) (hε_lt k)
      have hneg : Tendsto (fun t : ℝ => -(2 * σ k * t)) atTop atBot := by
        have h1 : Tendsto (fun t : ℝ => (2 * σ k) * t) atTop atTop :=
          tendsto_id.const_mul_atTop (by positivity)
        exact tendsto_neg_atTop_atBot.comp h1
      have hden : Tendsto (fun t : ℝ => ε k + (σ k - ε k) * Real.exp (-(2 * σ k * t)))
          atTop (𝓝 (ε k)) := by
        simpa using tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp hneg).const_mul (σ k - ε k))
      have hy : Tendsto (logisticFlow (σ k) (ε k)) atTop (𝓝 (σ k)) := by
        have hq := (tendsto_const_nhds (x := σ k * ε k)).div hden (hε k).ne'
        have heq : σ k * ε k / ε k = σ k := mul_div_cancel_right₀ (σ k) (hε k).ne'
        rw [heq] at hq
        exact hq
      have hsub : Tendsto (fun t => σ k - logisticFlow (σ k) (ε k) t) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := σ k)).sub hy
      simpa using hsub.pow 2
    have hsum0 : Tendsto (fun t => ∑ k : Fin r, (σ k - logisticFlow (σ k) (ε k) t) ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ fun k _ => hmode0 k
    have hmul := hsum0.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hmul
    exact hmul

/-- **D06 Theorem 1b (Exact Multi-Mode Sequential Staircase Plateau Separation)**:
Given any ordered pair of modes `σ_i > σ_j > 0` initialized at small `0 < ε < σ_j / 2`, evaluate at
`t_mid := log((σ_i - ε) / ε) / σ_i` (twice the half-height time of mode `i`):
1. Mode `i` has **already reached near convergence**:
   `logisticFlow σ_i ε t_mid = σ_i - ε` (exact closed form!);
2. Meanwhile, if `σ_i ≥ 4 σ_j` and `ε ≤ σ_j² / (σ_i + 2 σ_j)` (note Lean caught that
   `ε ≤ σ_j² / σ_i` alone fails at `ε = σ_j² / σ_i` due to the `-2 ε σ_j` cross term!), weak mode
   `j` stays strictly **below half height**: `logisticFlow σ_j ε t_mid < σ_j / 2`! -/
theorem multimode_staircase_plateau_separation {σ_i σ_j ε : ℝ}
    (hε : 0 < ε) (hσ_j : 0 < σ_j) (hε_half : ε < σ_j / 2)
    (hgap : 4 * σ_j ≤ σ_i) (hε_small : ε ≤ σ_j ^ 2 / (σ_i + 2 * σ_j)) :
    let t_mid := Real.log ((σ_i - ε) / ε) / σ_i
    (logisticFlow σ_i ε t_mid = σ_i - ε) ∧
    (logisticFlow σ_j ε t_mid < σ_j / 2) := by
  intro t_mid
  have hσ_i_pos : 0 < σ_i := by linarith
  have hsub_i : 0 < σ_i - ε := by linarith
  have hsub_j : 0 < σ_j - ε := by linarith
  have hratio_i_pos : 0 < (σ_i - ε) / ε := div_pos hsub_i hε
  have hexp_i : Real.exp (-(2 * σ_i * t_mid)) = (ε / (σ_i - ε)) ^ 2 := by
    have harg : -(2 * σ_i * t_mid) = -((2 : ℕ) * Real.log ((σ_i - ε) / ε)) := by
      dsimp only [t_mid]; field_simp [hσ_i_pos.ne']; push_cast; ring
    rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hratio_i_pos, ← inv_pow, inv_div]
  constructor
  · unfold logisticFlow
    rw [hexp_i]
    have hden_pos : 0 < ε + (σ_i - ε) * (ε / (σ_i - ε)) ^ 2 := by positivity
    rw [div_eq_iff hden_pos.ne']
    field_simp [hsub_i.ne']
    ring
  · unfold logisticFlow
    have hexp_j : Real.exp (-(2 * σ_j * t_mid)) =
        (((σ_i - ε) / ε) ^ (2 * σ_j / σ_i))⁻¹ := by
      have harg : -(2 * σ_j * t_mid) = -(Real.log ((σ_i - ε) / ε) * (2 * σ_j / σ_i)) := by
        dsimp only [t_mid]; field_simp [hσ_i_pos.ne']
      rw [harg, Real.exp_neg, ← Real.rpow_def_of_pos hratio_i_pos]
    rw [hexp_j]
    have hrpow_pos : 0 < ((σ_i - ε) / ε) ^ (2 * σ_j / σ_i) := Real.rpow_pos_of_pos hratio_i_pos _
    have hrpow_lt : ((σ_i - ε) / ε) ^ (2 * σ_j / σ_i) < (σ_j - ε) / ε := by
      have hexp_le : 2 * σ_j / σ_i ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hσ_i_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hbase_ge1 : 1 ≤ (σ_i - ε) / ε := by
        rw [one_le_div hε]; linarith
      have h1 : ((σ_i - ε) / ε) ^ (2 * σ_j / σ_i) ≤ ((σ_i - ε) / ε) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le
      have h2 : ((σ_i - ε) / ε) ^ (1 / 2 : ℝ) = Real.sqrt ((σ_i - ε) / ε) :=
        (Real.sqrt_eq_rpow _).symm
      have hsq_lt : (σ_i - ε) / ε < ((σ_j - ε) / ε) ^ 2 := by
        rw [div_pow, div_lt_div_iff₀ hε (sq_pos_of_pos hε)]
        have hdenom_pos : 0 < σ_i + 2 * σ_j := by linarith
        have hε_le : ε * (σ_i + 2 * σ_j) ≤ σ_j ^ 2 := (le_div_iff₀ hdenom_pos).mp hε_small
        nlinarith [sq_pos_of_pos hε]
      have hsqrt_lt : Real.sqrt ((σ_i - ε) / ε) < (σ_j - ε) / ε := by
        have h := Real.sqrt_lt_sqrt hratio_i_pos.le hsq_lt
        rwa [Real.sqrt_sq (div_pos hsub_j hε).le] at h
      linarith
    have hden_pos : 0 < ε + (σ_j - ε) * (((σ_i - ε) / ε) ^ (2 * σ_j / σ_i))⁻¹ := by positivity
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    have hgt : ε < (σ_j - ε) * (((σ_i - ε) / ε) ^ (2 * σ_j / σ_i))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hrpow_pos, mul_comm]
      exact (lt_div_iff₀ hε).mp hrpow_lt
    nlinarith

/-! ### 2. Multi-Mode Global Rich-vs-Lazy Phase Separation (`r ≥ 1` Modes) -/

/-- **D06 Theorem 2 (Multi-Mode Global Rich-vs-Lazy NTK Drift & Travel Dichotomy)**:
For ANY rank `r ≥ 1`, positive targets `σ : Fin r → ℝ`, and per-mode imbalances `α : Fin r → ℝ`:
1. **Lazy (`α_min ≤ α_k`)**:
   - Aggregate relative NTK drift:
     `∑ (K_{α_k}(σ_k) - K_{α_k}(0)) / (∑ K_{α_k}(0)) < 2 (∑ σ_k²) / α_min⁴`;
   - Aggregate parameter travel: `∑ ‖Δθ_k(∞)‖² < (2 / α_min²) ∑ σ_k²`.
2. **Rich (`0 < α_k ≤ α_max`)**:
   - Aggregate NTK growth: `2 ∑ σ_k - r * α_max² < ∑ (K_{α_k}(σ_k) - K_{α_k}(0))`;
   - Aggregate nuclear-norm convergence:
     `2 ∑ σ_k < ∑ (w_{1,k}*² + w_{2,k}*²) < 2 ∑ σ_k + r * α_max²`! -/
theorem multimode_lazyRich_separation {r : ℕ} (hr : 0 < r)
    (σ α : Fin r → ℝ) (hσ : ∀ k, 0 < σ k) (hα : ∀ k, 0 < α k) :
    (∀ {α_min : ℝ}, 0 < α_min → (∀ k, α_min ≤ α k) →
      (∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0)) /
          (∑ k : Fin r, scalarImbalNTK (α k) 0) <
        2 * (∑ k : Fin r, (σ k) ^ 2) / α_min ^ 4 ∧
      (∑ k : Fin r,
        ((Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) - α k) ^ 2 +
         (Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2)) ^ 2)) <
        (2 / α_min ^ 2) * ∑ k : Fin r, (σ k) ^ 2) ∧
    (∀ {α_max : ℝ}, (∀ k, α k ≤ α_max) →
      2 * (∑ k : Fin r, σ k) - (r : ℝ) * α_max ^ 2 <
        ∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0) ∧
      2 * (∑ k : Fin r, σ k) <
        ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) ∧
      ∑ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
           Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2) <
        2 * (∑ k : Fin r, σ k) + (r : ℝ) * α_max ^ 2) := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨?_, ?_⟩
  · intro α_min hmin hge
    have hK0_eq : ∀ k : Fin r, scalarImbalNTK (α k) 0 = (α k) ^ 2 := fun k =>
      (lazyRich_global_ntk_drift_bounds (hα k) (hσ k)).1
    have hsum_K0_pos : 0 < ∑ k : Fin r, scalarImbalNTK (α k) 0 :=
      Finset.sum_pos (fun k _ => by rw [hK0_eq k]; exact sq_pos_of_pos (hα k)) Finset.univ_nonempty
    constructor
    · rw [div_lt_iff₀ hsum_K0_pos]
      have hterm : ∀ k : Fin r,
          scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0 <
            2 * (σ k) ^ 2 / α_min ^ 4 * scalarImbalNTK (α k) 0 := fun k => by
        have h := (lazyRich_global_ntk_drift_bounds (hα k) (hσ k)).2.2.1.2
        have hK0_pos : 0 < scalarImbalNTK (α k) 0 := by rw [hK0_eq k]; exact sq_pos_of_pos (hα k)
        have h1 : scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0 <
            2 * (σ k) ^ 2 / (α k) ^ 4 * scalarImbalNTK (α k) 0 :=
          (div_lt_iff₀ hK0_pos).mp h
        have hpow : α_min ^ 4 ≤ (α k) ^ 4 := pow_le_pow_left₀ hmin.le (hge k) 4
        have hdiv : 2 * (σ k) ^ 2 / (α k) ^ 4 ≤ 2 * (σ k) ^ 2 / α_min ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        have hmul := mul_le_mul_of_nonneg_right hdiv hK0_pos.le
        linarith
      calc ∑ k : Fin r, (scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0)
          < ∑ k : Fin r, 2 * (σ k) ^ 2 / α_min ^ 4 * scalarImbalNTK (α k) 0 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hterm k
        _ ≤ ∑ k : Fin r, (2 * (∑ j : Fin r, (σ j) ^ 2) / α_min ^ 4) *
              scalarImbalNTK (α k) 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hle : (σ k) ^ 2 ≤ ∑ j : Fin r, (σ j) ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (σ j)) (Finset.mem_univ k)
            have hK0_nn : 0 ≤ scalarImbalNTK (α k) 0 := by rw [hK0_eq k]; positivity
            refine mul_le_mul_of_nonneg_right ?_ hK0_nn
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (∑ j : Fin r, (σ j) ^ 2) / α_min ^ 4 *
              ∑ k : Fin r, scalarImbalNTK (α k) 0 := (Finset.mul_sum _ _ _).symm
    · have hterm : ∀ k : Fin r,
          (Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) - α k) ^ 2 +
            (Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2)) ^ 2 <
          (2 / α_min ^ 2) * (σ k) ^ 2 := fun k => by
        have ht := (lazyRich_global_parameter_travel_dichotomy (hα k) (hσ k)).2.2.2.2.1
        have hpow : α_min ^ 2 ≤ (α k) ^ 2 := pow_le_pow_left₀ hmin.le (hge k) 2
        have hdiv : 2 * (σ k) ^ 2 / (α k) ^ 2 ≤ 2 * (σ k) ^ 2 / α_min ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        linarith [show 2 * (σ k) ^ 2 / α_min ^ 2 = (2 / α_min ^ 2) * (σ k) ^ 2 by ring]
      calc _ < ∑ k : Fin r, (2 / α_min ^ 2) * (σ k) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hterm k
        _ = (2 / α_min ^ 2) * ∑ k : Fin r, (σ k) ^ 2 := (Finset.mul_sum _ _ _).symm
  · intro α_max hle
    have hK0_eq : ∀ k : Fin r, scalarImbalNTK (α k) 0 = (α k) ^ 2 := fun k =>
      (lazyRich_global_ntk_drift_bounds (hα k) (hσ k)).1
    have hsq_le : ∀ k : Fin r, (α k) ^ 2 ≤ α_max ^ 2 := fun k =>
      pow_le_pow_left₀ (hα k).le (hle k) 2
    refine ⟨?_, ?_, ?_⟩
    · have hterm : ∀ k : Fin r,
          2 * σ k - α_max ^ 2 < scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0 := fun k => by
        have hlo := (lazyRich_global_ntk_drift_bounds (hα k) (hσ k)).2.2.2
        have hK0_pos : 0 < scalarImbalNTK (α k) 0 := by rw [hK0_eq k]; exact sq_pos_of_pos (hα k)
        have h1 : (2 * σ k / (α k) ^ 2 - 1) * scalarImbalNTK (α k) 0 <
            scalarImbalNTK (α k) (σ k) - scalarImbalNTK (α k) 0 :=
          (lt_div_iff₀ hK0_pos).mp hlo
        rw [hK0_eq k] at h1 ⊢
        have hcancel : (2 * σ k / (α k) ^ 2 - 1) * (α k) ^ 2 = 2 * σ k - (α k) ^ 2 := by
          field_simp [(hα k).ne']
        rw [hcancel] at h1
        linarith [hsq_le k]
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hterm k
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      exact hsum
    · have hterm : ∀ k : Fin r,
          2 * σ k < Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
            Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2 := fun k =>
        (lazyRich_global_parameter_travel_dichotomy (hα k) (hσ k)).2.2.2.2.2.1
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hterm k
      rwa [← Finset.mul_sum] at hsum
    · have hterm : ∀ k : Fin r,
          Real.sqrt ((scalarImbalNTK (α k) (σ k) + (α k) ^ 2) / 2) ^ 2 +
            Real.sqrt ((scalarImbalNTK (α k) (σ k) - (α k) ^ 2) / 2) ^ 2 <
          2 * σ k + α_max ^ 2 := fun k => by
        have hhi := (lazyRich_global_parameter_travel_dichotomy (hα k) (hσ k)).2.2.2.2.2.2
        linarith [hsq_le k]
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hterm k
      have hrhs : ∑ k : Fin r, (2 * σ k + α_max ^ 2) =
          2 * (∑ k : Fin r, σ k) + (r : ℝ) * α_max ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      linarith

/-! ### 3. Concrete `r = 2` Multi-Mode Witnesses -/

/-- **D06 Concrete `r = 2` Multi-Mode Witnesses**:
1. **Staircase (`σ = (4, 1), ε = 1/100`)**: at `t_mid = log(399)/4`, strong mode `4` hits
   **exact `4 - 1/100 = 3.99`** while weak mode `1` is still strictly **`< 1/2`**!
2. **Lazy (`α = 10`) vs. Rich (`α = 1/10`) on `σ = (4, 1)`**:
   - Lazy relative NTK drift across both modes is `< 34 / 10000 = 0.0034` and travel `< 34 / 100`;
   - Rich absolute NTK growth across both modes is `> 10 - 2/100 = 9.98`! -/
theorem multimode_staircase_d06_witness :
    (let t_mid := Real.log ((4 - (1 / 100 : ℝ)) / (1 / 100 : ℝ)) / 4
     logisticFlow 4 (1 / 100) t_mid = 399 / 100 ∧
     logisticFlow 1 (1 / 100) t_mid < 1 / 2) ∧
    (let σ : Fin 2 → ℝ := ![4, 1]
     let αL : Fin 2 → ℝ := ![10, 10]
     let αR : Fin 2 → ℝ := ![1 / 10, 1 / 10]
     (∑ k : Fin 2, (scalarImbalNTK (αL k) (σ k) - scalarImbalNTK (αL k) 0)) /
         (∑ k : Fin 2, scalarImbalNTK (αL k) 0) < 34 / 10000 ∧
     (998 / 100 : ℝ) <
       ∑ k : Fin 2, (scalarImbalNTK (αR k) (σ k) - scalarImbalNTK (αR k) 0)) := by
  constructor
  · intro t_mid
    have hsep := multimode_staircase_plateau_separation (σ_i := 4) (σ_j := 1) (ε := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨?_, hsep.2⟩
    have hexp : Real.exp (-(2 * (4 : ℝ) * t_mid)) = ((1 / 100 : ℝ) / (399 / 100 : ℝ)) ^ 2 := by
      have harg : -(2 * (4 : ℝ) * t_mid) = -((2 : ℕ) * Real.log (399 : ℝ)) := by
        dsimp only [t_mid]; norm_num; ring
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 399)]
      norm_num
    unfold logisticFlow
    rw [hexp]; norm_num
  · intro σ αL αR
    have hσ : ∀ k : Fin 2, 0 < σ k := fun k => by fin_cases k <;> norm_num [σ]
    have hαL : ∀ k : Fin 2, 0 < αL k := fun k => by fin_cases k <;> norm_num [αL]
    have hαR : ∀ k : Fin 2, 0 < αR k := fun k => by fin_cases k <;> norm_num [αR]
    have hL := (multimode_lazyRich_separation (by norm_num : 0 < 2) σ αL hσ hαL).1
      (α_min := 10) (by norm_num) (fun k => by fin_cases k <;> norm_num [αL]) |>.1
    have hR := (multimode_lazyRich_separation (by norm_num : 0 < 2) σ αR hσ hαR).2
      (α_max := 1 / 10) (fun k => by fin_cases k <;> norm_num [αR]) |>.1
    refine ⟨?_, ?_⟩
    · have hc : 2 * (∑ k : Fin 2, (σ k) ^ 2) / (10 : ℝ) ^ 4 = 34 / 10000 := by
        rw [Fin.sum_univ_two]; norm_num [σ]
      rwa [hc] at hL
    · have hc : 2 * (∑ k : Fin 2, σ k) - ((2 : ℕ) : ℝ) * (1 / 10 : ℝ) ^ 2 = 998 / 100 := by
        rw [Fin.sum_univ_two]; norm_num [σ]
      rwa [hc] at hR

end TheoryLab.NNSubRiemannian
