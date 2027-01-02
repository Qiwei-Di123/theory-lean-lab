import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O61MomentumFiniteNSMuon
import TheoryLab.NNSubRiemannian.O63BiasCorrectedAdamWLastIterate

/-!
# O64 (`O-5` × `O-3` | `O61 × O62 × O63`):
# Stochastic Kingma–Ba Bias-Corrected `AdamW`: Unconditional `β₁ = β₂` Box Invariance,
# `expProd` Last-Iterate Variance–Bias Decomposition (`ZERO` Floor at `σ = 0`),
# `β₁ = β₂ = 0` Persistent Bias, and `β₁ = β₂ → 1⁻` Noise-Induced Fixed-Point Shift

Upgrades `O62` and `O63` (deterministic Kingma–Ba bias-corrected `AdamW`) to stochastic
conditionally-unbiased gradient oracles `gSt t w ω = g w + ξ t w ω` on `O61.prodProb`:

1. **Universal Bias-Correction Decay Bound (`one_sub_bcGamma_le`)**:
   For ALL `β ∈ [0, 1)` and ALL `t : ℕ`,
   `1 - bcGamma β t = (1 - β) / (1 - β^(t+1)) ≤ (1 - β) + 1 / (t + 1)`
   (via Bernoulli's inequality on `(1 / β)^(t+1) = (1 + (1 - β) / β)^(t+1)`).

2. **Pathwise Equal-`β` Stochastic Box Invariance (`bcAdamWStoch_equal_beta_box_invariant`)**:
   For ALL `d, β ∈ [0, 1), lam > 0, εa > 0, 0 < η ≤ 1/lam`, and ANY stochastic oracle satisfying
   `|gSt t w ω_t i| ≤ Gs` on `[-R, R]^d` where `|w₀ i| ≤ R` and `Gs / (lam * (Gs + εa)) ≤ R < 1/lam`,
   every sample path obeys `|m̂_{t+1} i| ≤ √v̂_{t+1} i ≤ Gs` and stays inside `[-R, R]^d` forever
   (no `Ecap`, no `Φ(w_t) ≤ Ecap`, no `hη_step` needed!).

3. **Stochastic Last-Iterate Variance–Bias Decomposition (`bcAdamWStoch_last_iterate_rate`)**:
   Reusing `O63`'s `adamwObj`, `adamwPsi`, and box-local `μ`-PL on `[-R, R]^d`, with
   `F_s = (Φ(w_s) - Φ_*) + Am ‖e^M_s‖² + Av ‖e^V_s‖² + 2 Cq η³ ‖qPrev_s‖²` and
   `ρ = max (1 - η μ cpsi / 2) (1 - (1 - β) / 2)`:
   - Exact finite-horizon bound from `s = 0` with `B_noise(k) = 0` identically at `σ = 0`
     (recovering `O63` linear convergence!).
   - Clean tail bound for all `t₀ ≤ T` with `β^(t₀+1) ≤ 1/2` and `η μ cpsi ≤ 1 - β`:
     `𝔼[Φ(w_T) - Φ_*] ≤ ρ^(T - t₀) 𝔼[F_{t₀}]`
     `+ (96 Kδ / (μ cpsi εa²)) (1 - β) σ²`
     `+ (96 Kδ / (μ cpsi εa⁴)) ((1 - β) (Gs + G)² σ² + σ⁴)`.
     Notice the exact structural separation: the first-moment noise floor `O((1 - β) σ²)` vanishes
     as `β → 1⁻`, while the second-moment variance bias `𝔼[ξ²]` enters as an `O(σ⁴)` term!

4. **Two-Sided Sharp Separation Theorems**:
   - `bcAdamWStoch_zero_beta_persistent_bias`: on `d = 1, L(w) = ½ w², λ = 1, εa = 1`,
     `p = ![3/4, 1/4], ξ = ![1, -3], w₀ = 0, β₁ = β₂ = 0`, for ALL `0 < η ≤ 1/1000` and
     `5 / η ≤ T`: `𝔼[w_T] ≤ -1/13` and `𝔼[L(w_T)] ≥ 1/338` (never converges to `w* = 0`!).
   - `bcAdamWStoch_symmetric_noise_fixed_point_shift`: on `d = 1, L(w) = ½ (w - 1)², λ = 1, εa = 1`
     with symmetric noise `ξ = ±3` (`σ = 3`), even in the exact `β₁ = β₂ → 1⁻, η → 0⁺` limit
     (`m̂ = g(w), v̂ = g(w)² + 9`), the decoupled-weight-decay equilibrium `w_σ^*` obeys
     `0 < w_σ^* < 1/4 < 1/3 < w_0^* < 1/2` — proving the `σ`-bias floor for general `g(w*) ≠ 0`
     is mathematically irreducible!
-/

open scoped BigOperators
open Real Filter Topology Set
open O46AdamW
open TheoryLab.NNSubRiemannian.O61MomFiniteNS
open TheoryLab.NNSubRiemannian.O62BCAdamW
open TheoryLab.NNSubRiemannian.O63BCAdamWLastIterate

namespace TheoryLab.NNSubRiemannian.O64StochBCAdamW

/-! ### 1. Universal Bias-Correction Bound & Sharp Young Inequalities -/

private lemma one_add_mul_le_pow_o64 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 + ((k + 1 : ℕ) : ℝ) * x ≤ (1 + (k : ℝ) * x) * (1 + x) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) * x ^ 2 by positivity]
    exact h2.trans h1

/-- Universal bias-correction decay bound:
`1 - bcGamma β t ≤ (1 - β) + 1 / (t + 1)` for ALL `β ∈ [0, 1)` and ALL `t : ℕ`. -/
theorem one_sub_bcGamma_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    1 - bcGamma β t ≤ (1 - β) + 1 / ((t : ℝ) + 1) := by
  rw [one_sub_bcGamma hβ0 hβ1 t]
  have hd : 0 < 1 - β ^ (t + 1) := one_sub_pow_succ_pos hβ0 hβ1 t
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  by_cases hz : β = 0
  · subst hz; simp; positivity
  · have hβp : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hz)
    have hbern : 1 + ((t + 1 : ℕ) : ℝ) * (1 - β) ≤ (1 / β) ^ (t + 1) := by
      have h1 := one_add_mul_le_pow_o64 (div_nonneg (sub_nonneg.mpr hβ1.le) hβp.le) (t + 1)
      rw [show 1 + (1 - β) / β = 1 / β by field_simp [hβp.ne']; ring] at h1
      have h2 : (1 - β) ≤ (1 - β) / β :=
        (le_div_iff₀ hβp).mpr (by nlinarith)
      exact le_trans (by nlinarith [show (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by positivity]) h1
    have hprod : (1 + ((t : ℝ) + 1) * (1 - β)) * β ^ (t + 1) ≤ 1 := by
      have hpow_pos : 0 < β ^ (t + 1) := pow_pos hβp (t + 1)
      have hmul := mul_le_mul_of_nonneg_right hbern hpow_pos.le
      have hcancel : (1 / β) ^ (t + 1) * β ^ (t + 1) = 1 := by
        rw [← mul_pow, one_div_mul_cancel hβp.ne', one_pow]
      rw [hcancel] at hmul
      simpa [Nat.cast_add, Nat.cast_one] using hmul
    rw [div_le_iff₀ hd]
    have hrew : ((1 - β) + 1 / ((t : ℝ) + 1)) * (1 - β ^ (t + 1)) - (1 - β) =
        (1 - (1 + ((t : ℝ) + 1) * (1 - β)) * β ^ (t + 1)) / ((t : ℝ) + 1) := by
      field_simp [ht.ne']; ring
    linarith [div_nonneg (sub_nonneg.mpr hprod) ht.le]

/-- Sharp Young bound for first-moment recursion: for ALL `0 ≤ γ ≤ β < 1`,
`γ² ‖a + b‖² ≤ β ‖a‖² + (1 / (1 - β)) ‖b‖²`. -/
lemma gamma_sq_add_le {d : ℕ} {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β) (hβ1 : β < 1)
    (a b : Fin d → ℝ) :
    γ ^ 2 * vecNormSq (a + b) ≤ β * vecNormSq a + (1 / (1 - β)) * vecNormSq b := by
  have h1γ : 0 < 1 - γ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have h1 : γ ^ 2 * vecNormSq (a + b) ≤ γ * vecNormSq a + (γ ^ 2 / (1 - γ)) * vecNormSq b := by
    simp only [vecNormSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ γ * ((1 - γ) * a i - γ * b i) ^ 2 / (1 - γ) :=
      div_nonneg (mul_nonneg hγ0 (sq_nonneg _)) h1γ.le
    have heq : γ * a i ^ 2 + γ ^ 2 / (1 - γ) * b i ^ 2 - γ ^ 2 * (a i + b i) ^ 2 =
        γ * ((1 - γ) * a i - γ * b i) ^ 2 / (1 - γ) := by
      field_simp [h1γ.ne']; ring
    linarith
  have hcoef : γ ^ 2 / (1 - γ) ≤ 1 / (1 - β) := by
    have hγ2 : γ ^ 2 ≤ 1 := by nlinarith
    calc γ ^ 2 / (1 - γ) ≤ 1 / (1 - γ) := div_le_div_of_nonneg_right hγ2 h1γ.le
      _ ≤ 1 / (1 - β) := div_le_div_of_nonneg_left zero_le_one h1β (by linarith)
  have hna := vecNormSq_nonneg a
  have hnb := vecNormSq_nonneg b
  nlinarith

/-- Sharp Young bound for second-moment recursion: for ALL `0 ≤ γ ≤ β < 1`,
`(γ (1 + γ) / 2) ‖a + b‖² ≤ β ‖a‖² + (2 / (1 - β)) ‖b‖²`. -/
lemma gamma_half_add_le {d : ℕ} {γ β : ℝ} (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β) (hβ1 : β < 1)
    (a b : Fin d → ℝ) :
    (γ * (1 + γ) / 2) * vecNormSq (a + b) ≤
      β * vecNormSq a + (2 / (1 - β)) * vecNormSq b := by
  have h1γ : 0 < 1 - γ := by linarith
  have h1β : 0 < 1 - β := by linarith
  have h1 : (γ * (1 + γ) / 2) * vecNormSq (a + b) ≤
      γ * vecNormSq a + (γ * (1 + γ) / (1 - γ)) * vecNormSq b := by
    simp only [vecNormSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ γ * ((1 - γ) * a i - (1 + γ) * b i) ^ 2 / (2 * (1 - γ)) :=
      div_nonneg (mul_nonneg hγ0 (sq_nonneg _)) (by positivity)
    have heq : γ * a i ^ 2 + γ * (1 + γ) / (1 - γ) * b i ^ 2 -
        γ * (1 + γ) / 2 * (a i + b i) ^ 2 =
        γ * ((1 - γ) * a i - (1 + γ) * b i) ^ 2 / (2 * (1 - γ)) := by
      field_simp [h1γ.ne']; ring
    linarith
  have hcoef : γ * (1 + γ) / (1 - γ) ≤ 2 / (1 - β) := by
    have hnum : γ * (1 + γ) ≤ 2 := by nlinarith
    calc γ * (1 + γ) / (1 - γ) ≤ 2 / (1 - γ) := div_le_div_of_nonneg_right hnum h1γ.le
      _ ≤ 2 / (1 - β) := div_le_div_of_nonneg_left (by norm_num) h1β (by linarith)
  have hna := vecNormSq_nonneg a
  have hnb := vecNormSq_nonneg b
  nlinarith

/-! ### 2. Stochastic Bias-Corrected `AdamW` Trajectory & Causality -/

/-- Exact stochastic trajectory of Kingma–Ba bias-corrected `AdamW` driven by `ω : Fin T → Ω`. -/
noncomputable def bcAdamWStochTraj {d : ℕ} {Ω : Type*} {T : ℕ}
    (β₁ β₂ η lam εa : ℝ)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) : ℕ → AdamWState d
  | 0 => ⟨w₀, 0, 0⟩
  | t + 1 =>
    let st := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω t
    if h : t < T then
      bcAdamWStepAt β₁ β₂ η lam εa t st (gSt t st.w (ω ⟨t, h⟩))
    else st

/-- Causality: state at time `k ≤ t` does not depend on noise sample `ω_t`. -/
lemma bcAdamWStochTraj_indep_ge {d : ℕ} {Ω : Type*} {T : ℕ}
    (β₁ β₂ η lam εa : ℝ)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    {t : ℕ} (ht : t < T) {k : ℕ} (hkt : k ≤ t) (ω : Fin T → Ω) (j : Ω) :
    bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ (Function.update ω ⟨t, ht⟩ j) k =
      bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω k := by
  induction k with
  | zero => rfl
  | succ s ih =>
    have hsT : s < T := lt_of_lt_of_le (Nat.lt_succ_self s) (le_trans hkt ht.le)
    have hne : (⟨s, hsT⟩ : Fin T) ≠ ⟨t, ht⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [bcAdamWStochTraj, hsT, ↓reduceDIte]
    rw [ih (by omega), Function.update_of_ne hne]

/-- Exact equal-`β` Cauchy–Schwarz bound `|m̂_t i| ≤ √v̂_t i` along ANY stochastic sequence. -/
lemma bcAdamWStoch_equal_beta_cs {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    0 ≤ (tr t).v i ∧ ((tr t).m i) ^ 2 ≤ (1 - β ^ t) * (tr t).v i := by
  intro tr
  induction t with
  | zero => simp [tr, bcAdamWStochTraj]
  | succ s ih =>
    obtain ⟨hv_nn, hm_sq⟩ := ih (by omega)
    have hsT : s < T := by omega
    have hst : tr (s + 1) =
        bcAdamWStepAt β β η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
      simp [tr, bcAdamWStochTraj, hsT]
    set gt := gSt s (tr s).w (ω ⟨s, hsT⟩) i
    have h1β : 0 ≤ 1 - β := by linarith
    have hps_nn : 0 ≤ 1 - β ^ s := by linarith [pow_le_one₀ hβ0 hβ1.le (n := s)]
    rw [hst]; dsimp only [bcAdamWStepAt]
    constructor
    · exact add_nonneg (mul_nonneg hβ0 hv_nn) (mul_nonneg h1β (sq_nonneg gt))
    · have hcs : (β * (tr s).m i + (1 - β) * gt) ^ 2 ≤
          (β * (1 - β ^ s) + (1 - β)) * (β * (tr s).v i + (1 - β) * gt ^ 2) := by
        have h1 : (β * (tr s).m i + (1 - β) * gt) ^ 2 ≤
            (β * (1 - β ^ s) + (1 - β)) *
              (β * ((tr s).m i ^ 2 / (1 - β ^ s)) + (1 - β) * gt ^ 2) := by
          by_cases hs0 : 1 - β ^ s = 0
          · have hm0 : (tr s).m i = 0 := by nlinarith
            simp only [hs0, mul_zero, zero_add, hm0, div_zero]
            nlinarith [sq_nonneg gt]
          · have hpos : 0 < 1 - β ^ s := lt_of_le_of_ne hps_nn (Ne.symm hs0)
            have hdiff : (β * (1 - β ^ s) + (1 - β)) *
                (β * ((tr s).m i ^ 2 / (1 - β ^ s)) + (1 - β) * gt ^ 2) -
                (β * (tr s).m i + (1 - β) * gt) ^ 2 =
                β * (1 - β) * ((tr s).m i - (1 - β ^ s) * gt) ^ 2 / (1 - β ^ s) := by
              field_simp [hpos.ne']; ring
            have hrhs : 0 ≤ β * (1 - β) * ((tr s).m i - (1 - β ^ s) * gt) ^ 2 / (1 - β ^ s) := by
              positivity
            linarith
        have h2 : β * ((tr s).m i ^ 2 / (1 - β ^ s)) ≤ β * (tr s).v i := by
          by_cases hs0 : 1 - β ^ s = 0
          · simp only [hs0, div_zero, mul_zero]; exact mul_nonneg hβ0 hv_nn
          · have hpos : 0 < 1 - β ^ s := lt_of_le_of_ne hps_nn (Ne.symm hs0)
            exact mul_le_mul_of_nonneg_left
              ((div_le_iff₀ hpos).mpr (hm_sq.trans_eq (mul_comm _ _))) hβ0
        have hc_nn : 0 ≤ β * (1 - β ^ s) + (1 - β) := by positivity
        nlinarith
      rw [show β * (1 - β ^ s) + (1 - β) = 1 - β ^ (s + 1) by rw [pow_succ]; ring] at hcs
      exact hcs

/-- **Pathwise Equal-`β` Stochastic Box Invariance (`∀ ω`, zero `Ecap`, zero `hη_step`!)**:
If `|w₀ i| ≤ R`, `Gs / (lam * (Gs + εa)) ≤ R < 1 / lam`, `0 < η ≤ 1 / lam`, and
`|gSt t w j i| ≤ Gs` for all `w ∈ [-R, R]^d`, then EVERY sample path obeys `|w_t i| ≤ R`,
`|m̂_t i| ≤ Gs`, `0 ≤ v̂_t i ≤ Gs²`, and `|m̂_t i / (√v̂_t i + εa)| ≤ Gs / (Gs + εa) < 1`. -/
theorem bcAdamWStoch_equal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa Gs R : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β tr t i| ≤ Gs ∧
      0 ≤ bcVHat β tr t i ∧ bcVHat β tr t i ≤ Gs ^ 2 := by
  intro tr t
  induction t with
  | zero =>
    intro _ i; simp [tr, bcAdamWStochTraj, bcMHat, bcVHat, hw₀ i, hGs]
  | succ s ih =>
    intro hsT_le i
    have hsT : s < T := by omega
    have hws_R : ∀ k, |(tr s).w k| ≤ R := fun k => (ih (by omega) k).1
    have h1β : 0 ≤ 1 - β := by linarith
    have hd_succ : 0 < 1 - β ^ (s + 1) := one_sub_pow_succ_pos hβ0 hβ1 s
    have hmv_bd : ∀ k,
        |bcMHat β tr (s + 1) k| ≤ Gs ∧
        0 ≤ bcVHat β tr (s + 1) k ∧ bcVHat β tr (s + 1) k ≤ Gs ^ 2 := fun k => by
      have hg_k : |gSt s (tr s).w (ω ⟨s, hsT⟩) k| ≤ Gs := hg_bd s (tr s).w (ω ⟨s, hsT⟩) hws_R k
      have hm_prev : |(tr s).m k| ≤ (1 - β ^ s) * Gs := by
        cases s with
        | zero => simp [tr, bcAdamWStochTraj]
        | succ n =>
          have hd_n := one_sub_pow_succ_pos hβ0 hβ1 n
          have h := (ih (by omega) k).2.1
          simp only [bcMHat, abs_div, abs_of_pos hd_n] at h
          exact ((div_le_iff₀ hd_n).mp h).trans_eq (mul_comm _ _)
      have hv_prev : 0 ≤ (tr s).v k ∧ (tr s).v k ≤ (1 - β ^ s) * Gs ^ 2 := by
        cases s with
        | zero => simp [tr, bcAdamWStochTraj]
        | succ n =>
          have hd_n := one_sub_pow_succ_pos hβ0 hβ1 n
          have h0 := (ih (by omega) k).2.2.1
          have h1 := (ih (by omega) k).2.2.2
          simp only [bcVHat] at h0 h1
          exact ⟨by have := mul_nonneg h0 hd_n.le; rwa [div_mul_cancel₀ _ hd_n.ne'] at this,
                 ((div_le_iff₀ hd_n).mp h1).trans_eq (mul_comm _ _)⟩
      have hst : tr (s + 1) =
          bcAdamWStepAt β β η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      have hm_next : |(tr (s + 1)).m k| ≤ (1 - β ^ (s + 1)) * Gs := by
        rw [hst]; dsimp only [bcAdamWStepAt]
        calc |β * (tr s).m k + (1 - β) * gSt s (tr s).w (ω ⟨s, hsT⟩) k|
            ≤ β * |(tr s).m k| + (1 - β) * |gSt s (tr s).w (ω ⟨s, hsT⟩) k| := by
              have := abs_add_le (β * (tr s).m k) ((1 - β) * gSt s (tr s).w (ω ⟨s, hsT⟩) k)
              rwa [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg h1β] at this
          _ ≤ β * ((1 - β ^ s) * Gs) + (1 - β) * Gs :=
              add_le_add (mul_le_mul_of_nonneg_left hm_prev hβ0) (mul_le_mul_of_nonneg_left hg_k h1β)
          _ = (1 - β ^ (s + 1)) * Gs := by rw [pow_succ]; ring
      have hv_next : 0 ≤ (tr (s + 1)).v k ∧ (tr (s + 1)).v k ≤ (1 - β ^ (s + 1)) * Gs ^ 2 := by
        rw [hst]; dsimp only [bcAdamWStepAt]
        have hgsq : gSt s (tr s).w (ω ⟨s, hsT⟩) k ^ 2 ≤ Gs ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg_k 2
        exact ⟨add_nonneg (mul_nonneg hβ0 hv_prev.1) (mul_nonneg h1β (sq_nonneg _)), by
          calc β * (tr s).v k + (1 - β) * gSt s (tr s).w (ω ⟨s, hsT⟩) k ^ 2
              ≤ β * ((1 - β ^ s) * Gs ^ 2) + (1 - β) * Gs ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hv_prev.2 hβ0) (mul_le_mul_of_nonneg_left hgsq h1β)
            _ = (1 - β ^ (s + 1)) * Gs ^ 2 := by rw [pow_succ]; ring⟩
      refine ⟨?_, div_nonneg hv_next.1 hd_succ.le,
        (div_le_iff₀ hd_succ).mpr (hv_next.2.trans_eq (mul_comm _ _))⟩
      simp only [bcMHat, abs_div, abs_of_pos hd_succ]
      exact (div_le_iff₀ hd_succ).mpr (hm_next.trans_eq (mul_comm _ _))
    have hcs := bcAdamWStoch_equal_beta_cs (η := η) (lam := lam) (εa := εa) hβ0 hβ1 gSt w₀ ω (s + 1) hsT_le i
    have hm_le_sq : |bcMHat β tr (s + 1) i| ≤ Real.sqrt (bcVHat β tr (s + 1) i) := by
      have hsq : bcMHat β tr (s + 1) i ^ 2 ≤ bcVHat β tr (s + 1) i := by
        simp only [bcMHat, bcVHat, div_pow]
        rw [div_le_div_iff₀ (pow_pos hd_succ 2) hd_succ]
        nlinarith [hcs.2]
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at hsqrt
    have hsqrt_le : Real.sqrt (bcVHat β tr (s + 1) i) ≤ Gs := by
      have := Real.sqrt_le_sqrt (hmv_bd i).2.2
      rwa [Real.sqrt_sq hGs] at this
    have hstep_bd : |bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)| ≤
        Gs / (Gs + εa) := by
      set sv := Real.sqrt (bcVHat β tr (s + 1) i)
      have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
      have hden_v : 0 < sv + εa := by linarith
      rw [abs_div, abs_of_pos hden_v]
      calc |bcMHat β tr (s + 1) i| / (sv + εa)
          ≤ sv / (sv + εa) := div_le_div_of_nonneg_right hm_le_sq hden_v.le
        _ ≤ Gs / (Gs + εa) := by
            rw [div_le_div_iff₀ hden_v (by linarith)]; nlinarith
    have hGs_R : Gs / (Gs + εa) ≤ lam * R := by
      have h := mul_le_mul_of_nonneg_left hR_gs hlam.le
      have heq : lam * (Gs / (lam * (Gs + εa))) = Gs / (Gs + εa) := by
        field_simp [hlam.ne']
      linarith
    have hw_next : |(tr (s + 1)).w i| ≤ R := by
      have hst : tr (s + 1) =
          bcAdamWStepAt β β η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      have hwi : (tr (s + 1)).w i = (1 - η * lam) * (tr s).w i -
          η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)) := by
        simp [hst, bcAdamWStepAt, bcMHat, bcVHat]
      rw [hwi]
      calc |(1 - η * lam) * (tr s).w i -
              η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa))|
          ≤ |(1 - η * lam) * (tr s).w i| +
              |η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa))| := abs_sub _ _
        _ = (1 - η * lam) * |(tr s).w i| +
              η * |bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hη0]
        _ ≤ (1 - η * lam) * R + η * (lam * R) :=
            add_le_add (mul_le_mul_of_nonneg_left (hws_R i) (by linarith))
              (mul_le_mul_of_nonneg_left (hstep_bd.trans hGs_R) hη0.le)
        _ = R := by ring
    exact ⟨hw_next, (hmv_bd i).1, (hmv_bd i).2.1, (hmv_bd i).2.2⟩

/-! ### 3. Stochastic Last-Iterate Variance–Bias Decomposition (`expProd`) -/

set_option maxHeartbeats 1200000 in
/-- **Stochastic Kingma–Ba Bias-Corrected `AdamW` Last-Iterate Convergence (`expProd`)**:
For ALL `d, T : ℕ`, equal momentum `0 ≤ β < 1`, `lam > 0, εa > 0, 0 < η ≤ 1 / lam`,
conditionally-unbiased variance-`σ²` stochastic oracle `gSt t w j = g w + ξ t w j` with
pathwise bound `|gSt t w j i| ≤ Gs` on `[-R, R]^d` (`Gs / (lam * (Gs + εa)) ≤ R < 1 / lam`),
reusing `O63`'s `adamwObj` + `μ`-PL on `[-R, R]^d`:
1. Exact finite-horizon bound from `s = 0` with `B_noise(k) = 0` identically at `σ = 0`!
2. Clean tail bound for all `t₀ ≤ T` with `β^(t₀+1) ≤ 1/2` and `η μ cpsi ≤ 1 - β`, separating
   the vanishing `O((1 - β) σ²)` first-moment variance floor from the irreducible `O(σ⁴)`
   second-moment bias term! -/
theorem bcAdamWStoch_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ) (hσ : 0 ≤ σ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R) (hR_gs : Gs / (lam * (Gs + εa)) ≤ R)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (hΦ_ge : ∀ w, (∀ i, |w i| ≤ R) → ΦStar ≤ adamwObj L lam εa w)
    (hL_smooth : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hg_lip : ∀ w w', (∀ i, |w i| ≤ R) → (∀ i, |w' i| ≤ R) →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hgs_bound : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |g w i + ξ t w j i| ≤ Gs)
    (hξ_mean : ∀ t w i, ∑ j : Ω, p j * ξ t w j i = 0)
    (hξ_var : ∀ t w, ∑ j : Ω, p j * vecNormSq (ξ t w j) ≤ σ ^ 2)
    (hPL : ∀ w, (∀ i, |w i| ≤ R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) :
    let LPhi := Lg + εa * lam / (1 - lam * R) ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let rm := 4 * η * Kδ / εa ^ 2
    let rv := 4 * η * Kδ / εa ^ 4
    let Am := 2 * rm / (1 - β)
    let Av := 2 * rv / (1 - β)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (1 - (1 - β) / 2)
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β β η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β β lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 +
        (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β ^ (t₀ + 1) ≤ 1 / 2 → η * μ * cpsi ≤ 1 - β →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
  intro LPhi Bpsi Gmax cpsi cs Kδ rm rv Am Av Cq ρ gSt tr errM errV qPrev F Bnoise
    hη_smooth hη_ema hη_pl
  let _ := hσ
  have h1β : 0 < 1 - β := by linarith
  have hGmax_nn : 0 ≤ Gmax := le_trans hG (le_max_left _ _)
  have hcpsi_pos : 0 < cpsi := by positivity
  have hcs_pos : 0 < cs := by positivity
  have hKδ_pos : 0 < Kδ := by positivity
  have hrm_pos : 0 < rm := by positivity
  have hrv_pos : 0 < rv := by positivity
  have hAm_pos : 0 < Am := by positivity
  have hAv_pos : 0 < Av := by positivity
  have hCq_nn : 0 ≤ Cq := by positivity
  have hcs_eq : cs = εa ^ 2 * cpsi := by simp only [cs, cpsi]; ring
  have hρ_ge_half : (1 / 2 : ℝ) ≤ ρ := le_trans (by linarith) (le_max_right _ _)
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt1 : ρ < 1 := max_lt (by linarith [mul_pos (mul_pos hη_pos hμ) hcpsi_pos]) (by linarith)
  have hbox : ∀ ω, ∀ t ≤ T, ∀ i,
      |(tr ω t).w i| ≤ R ∧
      |bcMHat β (tr ω) t i| ≤ Gs ∧
      0 ≤ bcVHat β (tr ω) t i ∧ bcVHat β (tr ω) t i ≤ Gs ^ 2 :=
    fun ω => bcAdamWStoch_equal_beta_box_invariant hβ0 hβ1 hlam hεa hGs hη_pos hη_lam hw₀ hR_gs
      (fun t w j hw i => hgs_bound t w j hw i) ω
  have hstep_exp : ∀ s < T,
      expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s := by
    intro s hsT
    set γ := bcGamma β s
    obtain ⟨hγ0, hγβ⟩ := bcGamma_bounds hβ0 hβ1 s
    have h1γ_nn : 0 ≤ 1 - γ := by linarith
    -- Pointwise descent bound on `Φ(w_{s+1}) - Φ(w_s)` for every `ω`
    have hPhi_pt : ∀ ω : Fin T → Ω,
        (adamwObj L lam εa (tr ω (s + 1)).w - ΦStar) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω (s + 1)) ≤
          ρ * (adamwObj L lam εa (tr ω s).w - ΦStar) +
          rm * vecNormSq (errM ω (s + 1)) + rv * vecNormSq (errV ω (s + 1)) := by
      intro ω
      set w := (tr ω s).w
      set w' := (tr ω (s + 1)).w
      set gt := g w
      set mHat := bcMHat β (tr ω) (s + 1)
      set vHat := bcVHat β (tr ω) (s + 1)
      set sDir : Fin d → ℝ := fun i => lam * w i + adamwShrink εa (gt i)
      set qDir : Fin d → ℝ := qPrev ω (s + 1)
      set δDir : Fin d → ℝ := fun i => mHat i / (Real.sqrt (vHat i) + εa) - adamwShrink εa (gt i)
      set gPhi : Fin d → ℝ := adamwObjGrad g lam εa w
      have hw_R : ∀ i, |w i| ≤ R := fun i => (hbox ω s hsT.le i).1
      have hw'_R : ∀ i, |w' i| ≤ R := fun i => (hbox ω (s + 1) (by omega) i).1
      have hv_nn : ∀ i, 0 ≤ vHat i := fun i => (hbox ω (s + 1) (by omega) i).2.2.1
      have hst : tr ω (s + 1) =
          bcAdamWStepAt β β η lam εa s (tr ω s) (gSt s w (ω ⟨s, hsT⟩)) := by
        simp only [tr, bcAdamWStochTraj, hsT, ↓reduceDIte, w]
      have hq_eq : qDir = bcAdamWExecDirAt β β lam εa s (tr ω s) (gSt s w (ω ⟨s, hsT⟩)) := by
        simp only [qDir, qPrev, hsT, ↓reduceDIte, w]
      have hq_split : ∀ i, qDir i = sDir i + δDir i := fun i => by
        rw [hq_eq]; simp only [sDir, δDir, mHat, vHat, bcMHat, bcVHat, hst, bcAdamWExecDirAt,
          bcAdamWStepAt]; ring
      have hw_diff : ∀ i, w' i - w i = -η * qDir i := fun i => by
        rw [hq_eq]; simp only [w', w, hst, bcAdamWStepAt, bcAdamWExecDirAt]; ring
      have hPhi_step : adamwObj L lam εa w' - adamwObj L lam εa w ≤
          -η * vecDot gPhi qDir + (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
        have hL_up := hL_smooth w w' hw_R hw'_R
        have hPsi_up : ∑ i : Fin d, adamwPsi lam εa (w' i) ≤
            ∑ i : Fin d, (adamwPsi lam εa (w i) + adamwPsiDeriv lam εa (w i) * (w' i - w i) +
              ((εa * lam / (1 - lam * R) ^ 2) / 2) * (w' i - w i) ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            adamwPsi_smooth_upper hlam hεa hR_nn hR_lt (hw_R i) (hw'_R i)
        have hdiff_dot : vecDot gt (w' - w) +
            ∑ i : Fin d, adamwPsiDeriv lam εa (w i) * (w' i - w i) = -η * vecDot gPhi qDir := by
          simp only [vecDot, gPhi, adamwObjGrad, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [hw_diff i]; ring
        have hdiff_sq : vecNormSq (w' - w) = η ^ 2 * vecNormSq qDir := by
          simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hw_diff i]; ring
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hPsi_up
        change (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) ≤ _
        rw [show (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) =
          (L w' - L w) + (∑ i, adamwPsi lam εa (w' i) - ∑ i, adamwPsi lam εa (w i)) by ring]
        have hsq_eq : ∑ i : Fin d, (w' i - w i) ^ 2 = vecNormSq (w' - w) := rfl
        rw [hsq_eq] at hPsi_up
        have hLPhi_sq : ((Lg / 2) + (εa * lam / (1 - lam * R) ^ 2) / 2) * vecNormSq (w' - w) =
            (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
          rw [hdiff_sq]; simp only [LPhi]; ring
        linarith [hL_up, hPsi_up, hdiff_dot, hLPhi_sq]
      have hs_lip : vecNormSq sDir ≤ (1 / εa ^ 2) * vecNormSq gPhi := by
        simp only [vecNormSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hwi : |w i| < 1 / lam := lt_of_le_of_lt (hw_R i) hR_lt
        have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w hw_R i) (le_max_left _ _)
        have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
          rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hw_R i)) (le_max_right _ _)
        have hlip := (adamwShrink_lip_and_coercive hεa hb1 hb2).1
        rw [show adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i by
              rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring,
            show gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i by simp only [gPhi, adamwObjGrad]; ring] at hlip
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq; exact hsq
      have hdot_low : vecDot gPhi qDir ≥
          (cpsi / 4) * vecNormSq gPhi + (cs / 2) * vecNormSq sDir - (1 / cpsi) * vecNormSq δDir := by
        have hcore : vecDot gPhi sDir ≥ cpsi * vecNormSq gPhi := by
          simp only [vecDot, vecNormSq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hwi : |w i| < 1 / lam := lt_of_le_of_lt (hw_R i) hR_lt
          have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w hw_R i) (le_max_left _ _)
          have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
            rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hw_R i)) (le_max_right _ _)
          have hco := (adamwShrink_lip_and_coercive hεa hb1 hb2).2
          rw [show adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i by
                rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring,
              show gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i by simp only [gPhi, adamwObjGrad]; ring] at hco
          linarith [show sDir i * gPhi i = gPhi i * sDir i by ring]
        have hyoung : -vecDot gPhi δDir ≤ (cpsi / 4) * vecNormSq gPhi + (1 / cpsi) * vecNormSq δDir := by
          simp only [vecDot, vecNormSq, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have hnn : 0 ≤ (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i := by
            rw [show (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i =
              (cpsi * gPhi i + 2 * δDir i) ^ 2 / (4 * cpsi) by field_simp [hcpsi_pos.ne']; ring]
            exact div_nonneg (sq_nonneg _) (by positivity)
          linarith only [hnn]
        have hsplit : vecDot gPhi qDir = vecDot gPhi sDir + vecDot gPhi δDir := by
          simp only [vecDot, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [hq_split i]; ring
        have hcs_s : cs * vecNormSq sDir ≤ cpsi * vecNormSq gPhi := by
          rw [hcs_eq]
          have := mul_le_mul_of_nonneg_left hs_lip (show 0 ≤ εa ^ 2 * cpsi by positivity)
          have hcancel : εa ^ 2 * cpsi * (1 / εa ^ 2 * vecNormSq gPhi) = cpsi * vecNormSq gPhi := by
            field_simp [hεa.ne']
          linarith
        linarith
      have hq_sq : vecNormSq qDir ≤ 2 * vecNormSq sDir + 2 * vecNormSq δDir := by
        rw [show qDir = sDir + δDir from funext hq_split]; exact vecNormSq_add_le_two sDir δDir
      have hδ_sq : vecNormSq δDir ≤
          (2 / εa ^ 2) * vecNormSq (errM ω (s + 1)) + (2 / εa ^ 4) * vecNormSq (errV ω (s + 1)) :=
        adamw_step_tracking_diff_sq hεa (m := mHat) (v := vHat) (g := gt) hv_nn
      have hsm1 : η * LPhi ≤ 1 := le_trans hη_smooth (min_le_left _ _)
      have hsm2 : η * LPhi ≤ cs / 4 := le_trans hη_smooth (min_le_right _ _)
      have hem1 : 4 * Cq * η ^ 2 ≤ cs / 4 := le_trans hη_ema (min_le_left _ _)
      have hem2 : 4 * Cq * η ^ 2 ≤ Kδ := le_trans hη_ema (min_le_right _ _)
      have h1 : (η ^ 2 * LPhi / 2 + 2 * Cq * η ^ 3) * vecNormSq qDir ≤
          (η ^ 2 * LPhi + 4 * Cq * η ^ 3) * (vecNormSq sDir + vecNormSq δDir) :=
        (mul_le_mul_of_nonneg_left hq_sq (by positivity)).trans_eq (by ring)
      have hcoef_s : η ^ 2 * LPhi + 4 * Cq * η ^ 3 ≤ η * cs / 2 := by
        linarith only [mul_le_mul_of_nonneg_left hsm2 hη_pos.le,
                       mul_le_mul_of_nonneg_left hem1 hη_pos.le]
      have hcoef_δ : η * (1 / cpsi) + η ^ 2 * LPhi + 4 * Cq * η ^ 3 ≤ 2 * η * Kδ := by
        linarith only [mul_le_mul_of_nonneg_left hsm1 hη_pos.le,
                       mul_le_mul_of_nonneg_left hem2 hη_pos.le,
                       show η * Kδ = η * (1 / cpsi) + η by change η * (1 / cpsi + 1) = _; ring]
      have hstep1 : -η * vecDot gPhi qDir ≤
          -(η * cpsi / 4) * vecNormSq gPhi - (η * cs / 2) * vecNormSq sDir +
          η * (1 / cpsi) * vecNormSq δDir := by
        linarith only [mul_le_mul_of_nonneg_left hdot_low hη_pos.le]
      have hPhi_comb : (adamwObj L lam εa w' - adamwObj L lam εa w) + 2 * Cq * η ^ 3 * vecNormSq qDir ≤
          -(η * cpsi / 4) * vecNormSq gPhi + 2 * η * Kδ * vecNormSq δDir := by
        linarith only [hPhi_step, h1, hstep1,
          mul_le_mul_of_nonneg_right hcoef_s (vecNormSq_nonneg sDir),
          mul_le_mul_of_nonneg_right hcoef_δ (vecNormSq_nonneg δDir)]
      have hpl_s := mul_le_mul_of_nonneg_left (hPL w hw_R) (show 0 ≤ η * cpsi / 4 by positivity)
      have hΔ_nn : 0 ≤ adamwObj L lam εa w - ΦStar := sub_nonneg.mpr (hΦ_ge w hw_R)
      have hρ_Δ : (1 - η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) ≤
          ρ * (adamwObj L lam εa w - ΦStar) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hΔ_nn
      have hδ_mul : 2 * η * Kδ * vecNormSq δDir ≤
          rm * vecNormSq (errM ω (s + 1)) + rv * vecNormSq (errV ω (s + 1)) := by
        have h := mul_le_mul_of_nonneg_left hδ_sq (show 0 ≤ 2 * η * Kδ by positivity)
        have heq : 2 * η * Kδ * ((2 / εa ^ 2) * vecNormSq (errM ω (s + 1)) +
            (2 / εa ^ 4) * vecNormSq (errV ω (s + 1))) =
            rm * vecNormSq (errM ω (s + 1)) + rv * vecNormSq (errV ω (s + 1)) := by
          simp only [rm, rv]; ring
        linarith
      linarith
    -- Lipschitz difference `‖g(w_{s-1}) - g(w_s)‖² ≤ Lg² η² ‖qPrev_s‖²`
    have hgl_pt : ∀ ω : Fin T → Ω,
        vecNormSq ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w) ≤
          Lg ^ 2 * η ^ 2 * vecNormSq (qPrev ω s) := by
      intro ω
      cases s with
      | zero => simp [tr, bcAdamWStochTraj, qPrev, vecNormSq_zero]
      | succ n =>
        have hnT : n < T := by omega
        have hw1 : ∀ i, |((tr ω (n + 1)).w) i| ≤ R := fun i => (hbox ω (n + 1) hsT.le i).1
        have hw0 : ∀ i, |((tr ω n).w) i| ≤ R := fun i => (hbox ω n (by omega) i).1
        have hl := hg_lip (tr ω (n + 1)).w (tr ω n).w hw1 hw0
        have hd_sq : vecNormSq ((tr ω n).w - (tr ω (n + 1)).w) =
            η ^ 2 * vecNormSq (qPrev ω (n + 1)) := by
          simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum, qPrev, hnT, ↓reduceDIte]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hst : tr ω (n + 1) =
              bcAdamWStepAt β β η lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, hnT⟩)) := by
            simp [tr, bcAdamWStochTraj, hnT]
          have hdiff : (tr ω n).w i - (tr ω (n + 1)).w i =
              η * bcAdamWExecDirAt β β lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, hnT⟩)) i := by
            simp only [hst, bcAdamWStepAt, bcAdamWExecDirAt]; ring
          rw [hdiff]; ring
        rw [hd_sq] at hl; exact hl.trans_eq (by ring)
    -- Helper: exact `mHat`/`vHat` recurrence for stochastic trajectories
    have hrec_stoch : ∀ (ω : Fin T → Ω) (i : Fin d),
        errM ω (s + 1) i =
          γ * (errM ω s i + ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w) i) +
            (1 - γ) * ξ s (tr ω s).w (ω ⟨s, hsT⟩) i ∧
        errV ω (s + 1) i =
          γ * (errV ω s i + (vecSq (match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) -
              vecSq (g (tr ω s).w)) i) +
            (1 - γ) * (gSt s (tr ω s).w (ω ⟨s, hsT⟩) i ^ 2 - g (tr ω s).w i ^ 2) := by
      intro ω i
      have hst : tr ω (s + 1) =
          bcAdamWStepAt β β η lam εa s (tr ω s) (gSt s (tr ω s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      cases s with
      | zero =>
        have hγ0_eq : γ = 0 := bcGamma_zero β
        have hd1 : 1 - β ≠ 0 := h1β.ne'
        have hm0 : (tr ω 0).m i = 0 := rfl
        have hv0 : (tr ω 0).v i = 0 := rfl
        have hw0_eq : (tr ω 0).w = w₀ := rfl
        constructor
        · change bcMHat β (tr ω) 1 i - g (tr ω 0).w i =
            γ * (0 + (g w₀ - g (tr ω 0).w) i) + (1 - γ) * ξ 0 (tr ω 0).w (ω ⟨0, hsT⟩) i
          rw [hγ0_eq, hw0_eq]
          simp only [zero_mul, zero_add, sub_zero, one_mul, bcMHat, hst, bcAdamWStepAt,
            pow_one, gSt, Pi.add_apply, hm0, hw0_eq]
          field_simp [hd1]; ring
        · change bcVHat β (tr ω) 1 i - vecSq (g (tr ω 0).w) i =
            γ * (0 + (vecSq (g w₀) - vecSq (g (tr ω 0).w)) i) +
              (1 - γ) * (gSt 0 (tr ω 0).w (ω ⟨0, hsT⟩) i ^ 2 - g (tr ω 0).w i ^ 2)
          rw [hγ0_eq, hw0_eq]
          simp only [zero_mul, zero_add, sub_zero, one_mul, bcVHat, hst, bcAdamWStepAt,
            pow_one, vecSq, hv0, hw0_eq]
          field_simp [hd1]; ring
      | succ n =>
        have hd1 := (one_sub_pow_succ_pos hβ0 hβ1 n).ne'
        have hd2 := (one_sub_pow_succ_pos hβ0 hβ1 (n + 1)).ne'
        have h1γ_eq : 1 - γ = (1 - β) / (1 - β ^ (n + 2)) := one_sub_bcGamma hβ0 hβ1 (n + 1)
        constructor
        · simp only [errM, Pi.sub_apply, bcMHat, hst, bcAdamWStepAt, gSt, Pi.add_apply]
          rw [h1γ_eq]; simp only [γ, bcGamma]; field_simp [hd1, hd2]; ring
        · simp only [errV, Pi.sub_apply, bcVHat, hst, bcAdamWStepAt, vecSq]
          rw [h1γ_eq]; simp only [γ, bcGamma]; field_simp [hd1, hd2]; ring
    -- First-moment expectation recursion
    have hm_exp : expProd p (fun ω => vecNormSq (errM ω (s + 1))) ≤
        β * expProd p (fun ω => vecNormSq (errM ω s)) +
        (1 / (1 - β)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) +
        (1 - γ) ^ 2 * σ ^ 2 := by
      let aM : (Fin T → Ω) → Fin d → ℝ := fun ω =>
        errM ω s + ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w)
      have haM_ind : ∀ ω j, aM (Function.update ω ⟨s, hsT⟩ j) = aM ω := fun ω j => by
        funext i
        have hcur := bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT le_rfl ω j
        cases s with
        | zero => simp [aM, errM, tr, hcur]
        | succ n =>
          have hprev := bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT (Nat.le_succ n) ω j
          simp only [aM, errM, bcMHat, Pi.add_apply, Pi.sub_apply, tr, hcur, hprev]
      have hws_ind : ∀ ω j, (tr (Function.update ω ⟨s, hsT⟩ j) s).w = (tr ω s).w := fun ω j =>
        congrArg AdamWState.w (bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT le_rfl ω j)
      have hcross : expProd p (fun ω =>
          2 * γ * (1 - γ) * vecDot (aM ω) (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) = 0 :=
        expProd_cond_eq_zero hp1 ⟨s, hsT⟩
          (fun ω j => 2 * γ * (1 - γ) * vecDot (aM ω) (ξ s (tr ω s).w j))
          (fun ω j j' => by dsimp only; rw [haM_ind, hws_ind])
          (fun ω => by
            simp only [vecDot, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            have : ∑ j : Ω, p j * (2 * γ * (1 - γ) * (aM ω i * ξ s (tr ω s).w j i)) =
                (2 * γ * (1 - γ) * aM ω i) * ∑ j : Ω, p j * ξ s (tr ω s).w j i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [this, hξ_mean, mul_zero])
      have hvar_m : expProd p (fun ω => vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) ≤ σ ^ 2 :=
        expProd_cond_le hp0 hp1 ⟨s, hsT⟩ (fun ω j => vecNormSq (ξ s (tr ω s).w j))
          (fun ω j j' => by dsimp only; rw [hws_ind]) (fun ω => hξ_var s (tr ω s).w)
      have hexp_eq : expProd p (fun ω => vecNormSq (errM ω (s + 1))) =
          γ ^ 2 * expProd p (fun ω => vecNormSq (aM ω)) +
          (1 - γ) ^ 2 * expProd p (fun ω => vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) := by
        have hpt : (fun ω : Fin T → Ω => vecNormSq (errM ω (s + 1))) =
            fun ω => γ ^ 2 * vecNormSq (aM ω) +
              2 * γ * (1 - γ) * vecDot (aM ω) (ξ s (tr ω s).w (ω ⟨s, hsT⟩)) +
              (1 - γ) ^ 2 * vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩)) := by
          funext ω
          simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hrec_stoch ω i).1]; dsimp only [aM, Pi.add_apply]; ring
        rw [hpt, expProd_add, expProd_add, expProd_mul_const, hcross, add_zero, expProd_mul_const]
      have hdet_bd : γ ^ 2 * expProd p (fun ω => vecNormSq (aM ω)) ≤
          β * expProd p (fun ω => vecNormSq (errM ω s)) +
          (1 / (1 - β)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) := by
        have h1 := expProd_mono hp0 fun ω => gamma_sq_add_le hγ0 hγβ hβ1 (errM ω s)
          ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w)
        rw [expProd_mul_const, expProd_add, expProd_mul_const, expProd_mul_const] at h1
        have h2 := mul_le_mul_of_nonneg_left (expProd_mono hp0 hgl_pt) (show 0 ≤ 1 / (1 - β) by positivity)
        rw [expProd_mul_const] at h2
        linarith
      linarith [mul_le_mul_of_nonneg_left hvar_m (sq_nonneg (1 - γ))]
    -- Second-moment expectation recursion
    have hv_exp : expProd p (fun ω => vecNormSq (errV ω (s + 1))) ≤
        β * expProd p (fun ω => vecNormSq (errV ω s)) +
        (8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) +
        2 * (1 - γ) * σ ^ 4 + (1 - γ) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 := by
      let Δv : (Fin T → Ω) → Fin d → ℝ := fun ω =>
        vecSq (match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - vecSq (g (tr ω s).w)
      let aV : (Fin T → Ω) → Fin d → ℝ := fun ω => errV ω s + Δv ω
      let ζ : (Fin T → Ω) → Ω → Fin d → ℝ := fun ω j i =>
        gSt s (tr ω s).w j i ^ 2 - g (tr ω s).w i ^ 2
      have haV_ind : ∀ ω j, aV (Function.update ω ⟨s, hsT⟩ j) = aV ω := fun ω j => by
        funext i
        have hcur := bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT le_rfl ω j
        cases s with
        | zero => simp [aV, errV, Δv, tr, hcur]
        | succ n =>
          have hprev := bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT (Nat.le_succ n) ω j
          simp only [aV, errV, Δv, bcVHat, Pi.add_apply, Pi.sub_apply, vecSq, tr, hcur, hprev]
      have hws_ind : ∀ ω j, (tr (Function.update ω ⟨s, hsT⟩ j) s).w = (tr ω s).w := fun ω j =>
        congrArg AdamWState.w (bcAdamWStochTraj_indep_ge β β η lam εa gSt w₀ hsT le_rfl ω j)
      have hvar_ζ : expProd p (fun ω => vecNormSq (ζ ω (ω ⟨s, hsT⟩))) ≤ (Gs + G) ^ 2 * σ ^ 2 :=
        expProd_cond_le hp0 hp1 ⟨s, hsT⟩ (fun ω j => vecNormSq (ζ ω j))
          (fun ω j j' => by simp only [ζ, hws_ind])
          (fun ω => by
            have hwR : ∀ i, |(tr ω s).w i| ≤ R := fun i => (hbox ω s hsT.le i).1
            have hle_pt : ∀ j : Ω, vecNormSq (ζ ω j) ≤ (Gs + G) ^ 2 * vecNormSq (ξ s (tr ω s).w j) :=
              fun j => by
                simp only [vecNormSq, ζ, gSt, Pi.add_apply, Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have hsum : |(g (tr ω s).w i + ξ s (tr ω s).w j i) + g (tr ω s).w i| ≤ Gs + G :=
                  le_trans (abs_add_le _ _) (add_le_add (hgs_bound s _ j hwR i) (hg_bound _ hwR i))
                rw [show ((g (tr ω s).w i + ξ s (tr ω s).w j i) ^ 2 - g (tr ω s).w i ^ 2) ^ 2 =
                  |(g (tr ω s).w i + ξ s (tr ω s).w j i) + g (tr ω s).w i| ^ 2 *
                    ξ s (tr ω s).w j i ^ 2 by rw [sq_abs]; ring]
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsum 2) (sq_nonneg _)
            calc ∑ j : Ω, p j * vecNormSq (ζ ω j)
                ≤ ∑ j : Ω, p j * ((Gs + G) ^ 2 * vecNormSq (ξ s (tr ω s).w j)) :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle_pt j) (hp0 j)
              _ = (Gs + G) ^ 2 * ∑ j : Ω, p j * vecNormSq (ξ s (tr ω s).w j) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              _ ≤ (Gs + G) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_left (hξ_var s _) (sq_nonneg _))
      have hcross_v : expProd p (fun ω =>
          2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩))) ≤
          (γ * (1 - γ) / 2) * expProd p (fun ω => vecNormSq (aV ω)) +
          2 * (1 - γ) * σ ^ 4 := by
        rw [expProd_cond_eq_sum hp1 ⟨s, hsT⟩
          (fun ω j => 2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω j))
          (fun ω j j' => by simp only [haV_ind, ζ, hws_ind])]
        have hpt_le : ∀ ω : Fin T → Ω,
            ∑ j : Ω, p j * (2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω j)) ≤
              (γ * (1 - γ) / 2) * vecNormSq (aV ω) + 2 * (1 - γ) * σ ^ 4 := fun ω => by
          have hmean_ζ : ∀ i : Fin d, ∑ j : Ω, p j * ζ ω j i =
              ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := fun i => by
            calc ∑ j : Ω, p j * ((g (tr ω s).w i + ξ s (tr ω s).w j i) ^ 2 - g (tr ω s).w i ^ 2)
                = (2 * g (tr ω s).w i) * (∑ j : Ω, p j * ξ s (tr ω s).w j i) +
                  ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := by rw [hξ_mean, mul_zero, zero_add]
          have heq_sum : ∑ j : Ω, p j * (2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω j)) =
              ∑ i : Fin d, 2 * γ * (1 - γ) * aV ω i * (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) := by
            simp only [vecDot, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : ∑ x : Ω, p x * (2 * γ * (1 - γ) * (aV ω i * ζ ω x i)) =
                2 * γ * (1 - γ) * aV ω i * ∑ x : Ω, p x * ζ ω x i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
            rw [h1, hmean_ζ i, Finset.mul_sum]
          rw [heq_sum]
          have hsq_mean : ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 ≤ σ ^ 4 := by
            have hnn_i : ∀ i : Fin d, 0 ≤ ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 :=
              fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (sq_nonneg _)
            have hsum_le : ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ≤ σ ^ 2 := by
              calc ∑ i : Fin d, ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2
                  = ∑ j : Ω, p j * vecNormSq (ξ s (tr ω s).w j) := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
                    simp only [vecNormSq, Finset.mul_sum]
                _ ≤ σ ^ 2 := hξ_var s _
            have hsq_sum_le : ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 ≤
                (∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2)) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hnn_i i
            exact hsq_sum_le.trans ((pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hnn_i i) hsum_le 2).trans_eq (by ring))
          have hyoung_sum : ∑ i : Fin d, 2 * γ * (1 - γ) * aV ω i *
              (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ≤
              (γ * (1 - γ) / 2) * vecNormSq (aV ω) +
              2 * γ * (1 - γ) * ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 := by
            simp only [vecNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]
            set m := ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2
            have hsq : 0 ≤ γ * (1 - γ) * (aV ω i - 2 * m) ^ 2 :=
              mul_nonneg (mul_nonneg hγ0 h1γ_nn) (sq_nonneg _)
            have hexp : γ * (1 - γ) * (aV ω i - 2 * m) ^ 2 =
                γ * (1 - γ) * aV ω i ^ 2 - 4 * γ * (1 - γ) * aV ω i * m + 4 * γ * (1 - γ) * m ^ 2 := by
              ring
            linarith only [hsq, hexp]
          have hγ_le1 : 2 * γ * (1 - γ) ≤ 2 * (1 - γ) := by nlinarith only [hγβ, hβ1, h1γ_nn]
          have hnn_sm : 0 ≤ ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [hyoung_sum, hsq_mean, hγ_le1, hnn_sm, hγ0, h1γ_nn]
        calc expProd p (fun ω => ∑ j : Ω, p j * (2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω j)))
            ≤ expProd p (fun ω => (γ * (1 - γ) / 2) * vecNormSq (aV ω) + 2 * (1 - γ) * σ ^ 4) :=
              expProd_mono hp0 hpt_le
          _ = (γ * (1 - γ) / 2) * expProd p (fun ω => vecNormSq (aV ω)) + 2 * (1 - γ) * σ ^ 4 := by
              rw [expProd_add, expProd_mul_const, expProd_const hp1]
      have hexp_eq : expProd p (fun ω => vecNormSq (errV ω (s + 1))) =
          γ ^ 2 * expProd p (fun ω => vecNormSq (aV ω)) +
          expProd p (fun ω => 2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩))) +
          (1 - γ) ^ 2 * expProd p (fun ω => vecNormSq (ζ ω (ω ⟨s, hsT⟩))) := by
        have hpt : (fun ω : Fin T → Ω => vecNormSq (errV ω (s + 1))) =
            fun ω => γ ^ 2 * vecNormSq (aV ω) +
              2 * γ * (1 - γ) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩)) +
              (1 - γ) ^ 2 * vecNormSq (ζ ω (ω ⟨s, hsT⟩)) := by
          funext ω
          simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hrec_stoch ω i).2]; dsimp only [aV, Δv, ζ, Pi.add_apply]; ring
        rw [hpt, expProd_add, expProd_add, expProd_mul_const, expProd_mul_const, expProd_mul_const]
      have hΔv_bd : ∀ ω : Fin T → Ω,
          vecNormSq (Δv ω) ≤ 4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev ω s) := fun ω => by
        have hsq_lip : vecNormSq (Δv ω) ≤
            4 * G ^ 2 * vecNormSq ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w) := by
          cases s with
          | zero =>
            simp only [Δv, tr, bcAdamWStochTraj, sub_self, vecNormSq_zero, mul_zero, le_refl]
          | succ n =>
            have hw_prev_R : ∀ i : Fin d, |(tr ω n).w i| ≤ R := fun i => (hbox ω n (by omega) i).1
            have hw_cur_R : ∀ i : Fin d, |(tr ω (n + 1)).w i| ≤ R := fun i => (hbox ω (n + 1) hsT.le i).1
            simp only [vecNormSq, Δv, vecSq, Pi.sub_apply, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hsum : |g (tr ω n).w i + g (tr ω (n + 1)).w i| ≤ 2 * G :=
              le_trans (abs_add_le _ _) (by linarith [hg_bound _ hw_prev_R i, hg_bound _ hw_cur_R i])
            rw [show (g (tr ω n).w i ^ 2 - g (tr ω (n + 1)).w i ^ 2) ^ 2 =
              |g (tr ω n).w i + g (tr ω (n + 1)).w i| ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 by
                rw [sq_abs]; ring]
            calc |g (tr ω n).w i + g (tr ω (n + 1)).w i| ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2
                ≤ (2 * G) ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsum 2) (sq_nonneg _)
              _ = 4 * G ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 := by ring
        exact hsq_lip.trans ((mul_le_mul_of_nonneg_left (hgl_pt ω) (by positivity)).trans_eq (by ring))
      have hdet_v : (γ * (1 + γ) / 2) * expProd p (fun ω => vecNormSq (aV ω)) ≤
          β * expProd p (fun ω => vecNormSq (errV ω s)) +
          (8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) := by
        have h1 := expProd_mono hp0 fun ω => gamma_half_add_le hγ0 hγβ hβ1 (errV ω s) (Δv ω)
        rw [expProd_mul_const, expProd_add, expProd_mul_const, expProd_mul_const] at h1
        have h2 := mul_le_mul_of_nonneg_left (expProd_mono hp0 hΔv_bd) (show 0 ≤ 2 / (1 - β) by positivity)
        rw [expProd_mul_const,
          show (2 / (1 - β)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s))) =
            (8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) by ring] at h2
        linarith only [h1, h2]
      have hcoef_eq : γ ^ 2 + γ * (1 - γ) / 2 = γ * (1 + γ) / 2 := by ring
      linarith [mul_le_mul_of_nonneg_left hvar_ζ (sq_nonneg (1 - γ)),
        congrArg (· * expProd p (fun ω => vecNormSq (aV ω))) hcoef_eq]
    -- Combine `Φ`, `errM`, `errV`, and `qPrev` expectations!
    set EΦ0 := expProd p (fun ω => adamwObj L lam εa (tr ω s).w - ΦStar)
    set EΦ1 := expProd p (fun ω => adamwObj L lam εa (tr ω (s + 1)).w - ΦStar)
    set Em0 := expProd p (fun ω => vecNormSq (errM ω s))
    set Em1 := expProd p (fun ω => vecNormSq (errM ω (s + 1)))
    set Ev0 := expProd p (fun ω => vecNormSq (errV ω s))
    set Ev1 := expProd p (fun ω => vecNormSq (errV ω (s + 1)))
    set Eq0 := expProd p (fun ω => vecNormSq (qPrev ω s))
    set Eq1 := expProd p (fun ω => vecNormSq (qPrev ω (s + 1)))
    have hPhi_exp : EΦ1 + 2 * Cq * η ^ 3 * Eq1 ≤ ρ * EΦ0 + rm * Em1 + rv * Ev1 := by
      have h := expProd_mono hp0 hPhi_pt
      simp only [expProd_add, expProd_mul_const] at h
      exact h
    have hscale_beta : ∀ r : ℝ, 0 ≤ r →
        ((2 * r / (1 - β)) + r) * β ≤ ρ * (2 * r / (1 - β)) := fun r hr => by
      have h1 : ∀ (x y : ℝ), 1 - y ≠ 0 →
          ((2 * x / (1 - y)) + x) * y = (y + y * (1 - y) / 2) * (2 * x / (1 - y)) :=
        fun x y hy => by field_simp [hy]
      have h2 : β + β * (1 - β) / 2 ≤ 1 - (1 - β) / 2 := by nlinarith only [hβ0, hβ1]
      have h3 : 1 - (1 - β) / 2 ≤ ρ := le_max_right _ _
      rw [h1 r β h1β.ne']
      exact mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
    have hAm_rm : (Am + rm) * β ≤ ρ * Am := hscale_beta rm hrm_pos.le
    have hAv_rv : (Av + rv) * β ≤ ρ * Av := hscale_beta rv hrv_pos.le
    have hCq_bd :
        (Am + rm) * ((1 / (1 - β)) * Lg ^ 2 * η ^ 2) +
        (Av + rv) * ((8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2) ≤
        ρ * (2 * Cq * η ^ 3) := by
      have hhi : ∀ r : ℝ, 0 ≤ r → 2 * r / (1 - β) + r ≤ 3 * r / (1 - β) := fun r hr => by
        rw [div_add' _ _ _ h1β.ne']
        refine div_le_div_of_nonneg_right ?_ h1β.le
        nlinarith only [hβ0, hr]
      have hAm_hi : Am + rm ≤ 3 * rm / (1 - β) := hhi rm hrm_pos.le
      have hAv_hi : Av + rv ≤ 3 * rv / (1 - β) := hhi rv hrv_pos.le
      have h1 : (Am + rm) * ((1 / (1 - β)) * Lg ^ 2 * η ^ 2) +
          (Av + rv) * ((8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2) ≤
          (3 * rm / (1 - β)) * ((1 / (1 - β)) * Lg ^ 2 * η ^ 2) +
          (3 * rv / (1 - β)) * ((8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hAm_hi (by positivity))
          (mul_le_mul_of_nonneg_right hAv_hi (by positivity))
      have halg : ∀ (a b c d e : ℝ), c ≠ 0 → b ≠ 0 →
          (3 * (4 * a * d / c ^ 2) / b) * ((1 / b) * e ^ 2 * a ^ 2) +
          (3 * (4 * a * d / c ^ 4) / b) * ((8 * G ^ 2 / b) * e ^ 2 * a ^ 2) =
          ((12 * d / (c ^ 2 * b ^ 2) + 96 * G ^ 2 * d / (c ^ 4 * b ^ 2)) * e ^ 2) * a ^ 3 :=
        fun a b c d e hc hb => by field_simp [hc, hb]; ring
      have heq : (3 * rm / (1 - β)) * ((1 / (1 - β)) * Lg ^ 2 * η ^ 2) +
          (3 * rv / (1 - β)) * ((8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2) = Cq * η ^ 3 :=
        halg η (1 - β) εa Kδ Lg hεa.ne' h1β.ne'
      have h2 : Cq * η ^ 3 ≤ ρ * (2 * Cq * η ^ 3) := by
        have h := mul_le_mul_of_nonneg_right hρ_ge_half (show 0 ≤ 2 * Cq * η ^ 3 by positivity)
        linarith only [h]
      linarith only [h1, heq, h2]
    have hm_mul : (Am + rm) * Em1 ≤
        (Am + rm) * β * Em0 + (Am + rm) * ((1 / (1 - β)) * Lg ^ 2 * η ^ 2) * Eq0 +
        (Am + rm) * (1 - γ) ^ 2 * σ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hm_exp (show 0 ≤ Am + rm by positivity)
      linarith only [h]
    have hv_mul : (Av + rv) * Ev1 ≤
        (Av + rv) * β * Ev0 + (Av + rv) * ((8 * G ^ 2 / (1 - β)) * Lg ^ 2 * η ^ 2) * Eq0 +
        (Av + rv) * (2 * (1 - γ) * σ ^ 4 + (1 - γ) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hv_exp (show 0 ≤ Av + rv by positivity)
      linarith only [h]
    have hF_s1 : expProd p (fun ω => F ω (s + 1)) =
        EΦ1 + Am * Em1 + Av * Ev1 + 2 * Cq * η ^ 3 * Eq1 := by
      simp only [F, expProd_add, expProd_mul_const]; rfl
    have hF_s : expProd p (fun ω => F ω s) =
        EΦ0 + Am * Em0 + Av * Ev0 + 2 * Cq * η ^ 3 * Eq0 := by
      simp only [F, expProd_add, expProd_mul_const]; rfl
    rw [hF_s1, hF_s]
    have he_m_nn : 0 ≤ Em0 := expProd_nonneg hp0 fun _ => vecNormSq_nonneg _
    have he_v_nn : 0 ≤ Ev0 := expProd_nonneg hp0 fun _ => vecNormSq_nonneg _
    have hq_nn : 0 ≤ Eq0 := expProd_nonneg hp0 fun _ => vecNormSq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hAm_rm he_m_nn
    have h2 := mul_le_mul_of_nonneg_right hAv_rv he_v_nn
    have h3 := mul_le_mul_of_nonneg_right hCq_bd hq_nn
    have hBn : Bnoise s = (Am + rm) * (1 - γ) ^ 2 * σ ^ 2 +
        (Av + rv) * (2 * (1 - γ) * σ ^ 4 + (1 - γ) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := rfl
    linarith only [hPhi_exp, hm_mul, hv_mul, h1, h2, h3, hBn]
  have hunroll : ∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k := by
    intro s; induction s with
    | zero =>
      intro _
      have hF0 : (fun ω : Fin T → Ω => F ω 0) = fun _ => adamwObj L lam εa w₀ - ΦStar := by
        funext ω; simp [F, tr, bcAdamWStochTraj, errM, errV, qPrev, vecNormSq_zero]
      rw [hF0, expProd_const hp1]; simp
    | succ s ih =>
      intro hsT
      have hs := hstep_exp s (by omega)
      have hih := mul_le_mul_of_nonneg_left (ih (by omega)) hρ_pos.le
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hsum_eq : ρ * ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k =
          ∑ k ∈ Finset.range s, ρ ^ (s - k) * Bnoise k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hks : k < s := Finset.mem_range.mp hk
        rw [show s - k = (s - 1 - k) + 1 by omega, pow_succ']; ring
      have hpow : ρ * (ρ ^ s * (adamwObj L lam εa w₀ - ΦStar)) =
          ρ ^ (s + 1) * (adamwObj L lam εa w₀ - ΦStar) := by rw [pow_succ']; ring
      rw [mul_add, hpow, hsum_eq] at hih
      linarith
  have htail : ∀ t₀ ≤ T, β ^ (t₀ + 1) ≤ 1 / 2 → η * μ * cpsi ≤ 1 - β →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4) := by
    intro t₀ ht₀ hβ_half hη_tail
    set Nfl := η * ((48 * Kδ / εa ^ 2) * (1 - β) * σ ^ 2 +
      (48 * Kδ / εa ^ 4) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))
    have hNfl_nn : 0 ≤ Nfl := by positivity
    have hB_le : ∀ s, t₀ ≤ s → Bnoise s ≤ Nfl := fun s hts => by
      have hpow_le : β ^ (s + 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one hβ0 hβ1.le (Nat.add_le_add_right hts 1)).trans hβ_half
      have h1γ_le : 1 - bcGamma β s ≤ 2 * (1 - β) := by
        rw [one_sub_bcGamma hβ0 hβ1 s, div_le_iff₀ (one_sub_pow_succ_pos hβ0 hβ1 s)]
        nlinarith only [h1β, hpow_le]
      have h1γ_nn : 0 ≤ 1 - bcGamma β s := by linarith only [(bcGamma_bounds hβ0 hβ1 s).2, hβ1]
      have h1γ_sq : (1 - bcGamma β s) ^ 2 ≤ 4 * (1 - β) ^ 2 := by
        calc (1 - bcGamma β s) ^ 2 ≤ (2 * (1 - β)) ^ 2 := pow_le_pow_left₀ h1γ_nn h1γ_le 2
          _ = 4 * (1 - β) ^ 2 := by ring
      have hhi : ∀ r : ℝ, 0 ≤ r → 2 * r / (1 - β) + r ≤ 3 * r / (1 - β) := fun r hr => by
        rw [div_add' _ _ _ h1β.ne']
        refine div_le_div_of_nonneg_right ?_ h1β.le
        nlinarith only [hβ0, hr]
      have hAm_hi : Am + rm ≤ 3 * rm / (1 - β) := hhi rm hrm_pos.le
      have hAv_hi : Av + rv ≤ 3 * rv / (1 - β) := hhi rv hrv_pos.le
      have ht1_alg : ∀ (a b c d : ℝ), b ≠ 0 → c ≠ 0 →
          (3 * (4 * a * d / c ^ 2) / b) * (4 * b ^ 2) = a * ((48 * d / c ^ 2) * b) :=
        fun a b c d hb hc => by field_simp [hb, hc]; ring
      have ht1 : (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2 ≤
          η * ((48 * Kδ / εa ^ 2) * (1 - β) * σ ^ 2) := by
        calc (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2
            ≤ (3 * rm / (1 - β)) * (4 * (1 - β) ^ 2) * σ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hAm_hi h1γ_sq (sq_nonneg _) (by positivity)) (sq_nonneg _)
          _ = ((3 * rm / (1 - β)) * (4 * (1 - β) ^ 2)) * σ ^ 2 := by ring
          _ = (η * ((48 * Kδ / εa ^ 2) * (1 - β))) * σ ^ 2 := by
              rw [ht1_alg η (1 - β) εa Kδ h1β.ne' hεa.ne']
          _ = η * ((48 * Kδ / εa ^ 2) * (1 - β) * σ ^ 2) := by ring
      have ht2_alg : ∀ (a b c d x : ℝ), b ≠ 0 → c ≠ 0 →
          (3 * (4 * a * d / c ^ 4) / b) * (4 * b * x ^ 4 + 4 * b ^ 2 * (Gs + G) ^ 2 * x ^ 2) =
          a * ((48 * d / c ^ 4) * (b * (Gs + G) ^ 2 * x ^ 2 + x ^ 4)) :=
        fun a b c d x hb hc => by field_simp [hb, hc]; ring
      have ht2 : (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 +
            (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) ≤
          η * ((48 * Kδ / εa ^ 4) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
        have h_s4 : 0 ≤ σ ^ 4 := by positivity
        have h_gs : 0 ≤ (Gs + G) ^ 2 * σ ^ 2 := by positivity
        have hin1 := mul_le_mul_of_nonneg_right (show 2 * (1 - bcGamma β s) ≤ 4 * (1 - β) by linarith only [h1γ_le]) h_s4
        have hin2 := mul_le_mul_of_nonneg_right h1γ_sq h_gs
        have hin : 2 * (1 - bcGamma β s) * σ ^ 4 + (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 ≤
            4 * (1 - β) * σ ^ 4 + 4 * (1 - β) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 := by
          linarith only [hin1, hin2]
        calc (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 + (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
            ≤ (3 * rv / (1 - β)) * (4 * (1 - β) * σ ^ 4 + 4 * (1 - β) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) :=
              mul_le_mul hAv_hi hin (by positivity) (by positivity)
          _ = η * ((48 * Kδ / εa ^ 4) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) :=
              ht2_alg η (1 - β) εa Kδ σ h1β.ne' hεa.ne'
      have hBn : Bnoise s = (Am + rm) * (1 - bcGamma β s) ^ 2 * σ ^ 2 +
          (Av + rv) * (2 * (1 - bcGamma β s) * σ ^ 4 +
            (1 - bcGamma β s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := rfl
      have hNf : Nfl = η * ((48 * Kδ / εa ^ 2) * (1 - β) * σ ^ 2) +
          η * ((48 * Kδ / εa ^ 4) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
        change η * (_ + _) = _; ring
      linarith only [hBn, hNf, ht1, ht2]
    have hρ_eq : ρ = 1 - η * μ * cpsi / 2 := max_eq_left (by linarith only [hη_tail])
    have h1ρ : 1 - ρ = η * μ * cpsi / 2 := by linarith only [hρ_eq]
    have h1ρ_pos : 0 < 1 - ρ := by rw [h1ρ]; positivity
    have hgeom : ∀ k : ℕ, t₀ + k ≤ T →
        expProd p (fun ω => F ω (t₀ + k)) ≤
          ρ ^ k * expProd p (fun ω => F ω t₀) + Nfl / (1 - ρ) := by
      intro k; induction k with
      | zero =>
        intro _; simp only [add_zero, pow_zero, one_mul]
        linarith only [div_nonneg hNfl_nn h1ρ_pos.le]
      | succ k ih =>
        intro hkT
        have hs := hstep_exp (t₀ + k) (by omega)
        have hb := hB_le (t₀ + k) (by omega)
        have hih := mul_le_mul_of_nonneg_left (ih (by omega)) hρ_pos.le
        have hss : ρ * (Nfl / (1 - ρ)) + Nfl = Nfl / (1 - ρ) := by
          have : ∀ (x y : ℝ), 1 - x ≠ 0 → x * (y / (1 - x)) + y = y / (1 - x) :=
            fun x y h => by field_simp [h]; ring
          exact this ρ Nfl h1ρ_pos.ne'
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
        have hp : ρ * (ρ ^ k * expProd p (fun ω => F ω t₀)) =
            ρ ^ (k + 1) * expProd p (fun ω => F ω t₀) := by rw [pow_succ']; ring
        rw [mul_add, hp] at hih
        linarith only [hs, hb, hih, hss]
    have hFT := hgeom (T - t₀) (by omega)
    rw [show t₀ + (T - t₀) = T by omega] at hFT
    have hΦ_le_F : expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        expProd p (fun ω => F ω T) :=
      expProd_mono hp0 fun ω => by
        dsimp only [F]
        have h1 := mul_nonneg hAm_pos.le (vecNormSq_nonneg (errM ω T))
        have h2 := mul_nonneg hAv_pos.le (vecNormSq_nonneg (errV ω T))
        have h3 := mul_nonneg (show 0 ≤ 2 * Cq * η ^ 3 by positivity) (vecNormSq_nonneg (qPrev ω T))
        linarith only [h1, h2, h3]
    have hfl_alg : ∀ (a m c d e b x y : ℝ), a ≠ 0 → m ≠ 0 → c ≠ 0 → e ≠ 0 →
        (a * ((48 * d / e ^ 2) * b * x ^ 2 + (48 * d / e ^ 4) * (b * (Gs + G) ^ 2 * x ^ 2 + y))) / (a * m * c / 2) =
        (96 * d / (m * c * e ^ 2)) * b * x ^ 2 + (96 * d / (m * c * e ^ 4)) * (b * (Gs + G) ^ 2 * x ^ 2 + y) :=
      fun a m c d e b x y ha hm hc he => by field_simp [ha, hm, hc, he]; ring
    have hfloor_eq : Nfl / (1 - ρ) =
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4) := by
      rw [h1ρ]
      exact hfl_alg η μ cpsi Kδ εa (1 - β) σ (σ ^ 4) hη_pos.ne' hμ.ne' hcpsi_pos.ne' hεa.ne'
    linarith only [hΦ_le_F, hFT, hfloor_eq]
  exact ⟨hρ_pos, hρ_lt1, fun ω t ht i => (hbox ω t ht i).1, hstep_exp, hunroll, htail⟩

/-! ### 4. Two-Sided Sharp Separation Counterexamples -/

/-- **Counterexample A (`β₁ = β₂ = 0` Persistent Bias on `L(w) = ½ w²`, `g(0) = 0`)**:
With `λ = 1, εa = 1`, asymmetric zero-mean noise `p = ![3/4, 1/4], ξ = ![1, -3]`, from `w₀ = 0`,
for ALL `0 < η ≤ 1/1000` and ALL `T : ℕ` with `5 / η ≤ T`:
`𝔼[w_T] ≤ -1/13` and `𝔼[L(w_T)] ≥ 1/338` — never converging to the exact minimizer `w* = 0`! -/
theorem bcAdamWStoch_zero_beta_persistent_bias {η : ℝ} {T : ℕ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 1000) (hT : 5 / η ≤ (T : ℝ)) :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w j i => w i + ξ 0 w j i
    let tr := bcAdamWStochTraj (T := T) 0 0 η 1 1 gSt 0
    expProd p (fun ω => (tr ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
    (1 / 338 : ℝ) ≤ expProd p (fun ω => (1 / 2 : ℝ) * (tr ω T).w 0 ^ 2) := by
  intro p ξ gSt tr
  have hp0 : ∀ j : Fin 2, 0 ≤ p j := fun j => by fin_cases j <;> norm_num [p]
  have hp1 : ∑ j : Fin 2, p j = 1 := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hstep_eq : ∀ (ω : Fin T → Fin 2) (t : ℕ) (ht : t < T),
      (tr ω (t + 1)).w 0 = (1 - η) * (tr ω t).w 0 -
        η * ((tr ω t).w 0 + ![1, -3] (ω ⟨t, ht⟩)) /
          (|(tr ω t).w 0 + ![1, -3] (ω ⟨t, ht⟩)| + 1) := fun ω t ht => by
    have h1 : (tr ω (t + 1)) = bcAdamWStepAt 0 0 η 1 1 t (tr ω t) (gSt t (tr ω t).w (ω ⟨t, ht⟩)) := by
      simp [tr, bcAdamWStochTraj, ht]
    simp only [h1, bcAdamWStepAt, zero_mul, zero_add, sub_zero, one_mul,
      zero_pow (Nat.succ_ne_zero t), div_one, Real.sqrt_sq_eq_abs, gSt, ξ]
    ring
  have hw_bd : ∀ (ω : Fin T → Fin 2) (t : ℕ), t ≤ T → |(tr ω t).w 0| ≤ 1 := by
    intro ω t; induction t with
    | zero => intro _; simp [tr, bcAdamWStochTraj]
    | succ s ih =>
      intro hsT
      rw [hstep_eq ω s (by omega)]
      set gval := (tr ω s).w 0 + ![1, -3] (ω ⟨s, by omega⟩)
      have hq : |gval / (|gval| + 1)| ≤ 1 := by
        have hd : 0 < |gval| + 1 := by linarith [abs_nonneg gval]
        rw [abs_div, abs_of_pos hd]; exact (div_le_one hd).mpr (by linarith)
      calc |(1 - η) * (tr ω s).w 0 - η * gval / (|gval| + 1)|
          ≤ |(1 - η) * (tr ω s).w 0| + |η * (gval / (|gval| + 1))| := by
            rw [mul_div_assoc]; exact abs_sub _ _
        _ = (1 - η) * |(tr ω s).w 0| + η * |gval / (|gval| + 1)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hη0]
        _ ≤ (1 - η) * 1 + η * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
              (mul_le_mul_of_nonneg_left hq hη0.le)
        _ = 1 := by ring
  set ws : ℝ := -(3 / 20 : ℝ)
  let qbar : ℝ → ℝ := fun w =>
    (3 / 4 : ℝ) * ((w + 1) / (|w + 1| + 1)) + (1 / 4 : ℝ) * ((w - 3) / (|w - 3| + 1))
  have hqbar_ws : |qbar ws + ws| ≤ 1 / 200 := by
    have h1 : |ws + 1| = ws + 1 := abs_of_nonneg (by norm_num [ws])
    have h2 : |ws - 3| = -(ws - 3) := abs_of_nonpos (by norm_num [ws])
    simp only [qbar, h1, h2, ws]; norm_num
  have hqbar_mono : ∀ w : ℝ, |w| ≤ 1 → 0 ≤ (w - ws) * (qbar w - qbar ws) := fun w hw => by
    have hw_lo : -1 ≤ w := (abs_le.mp hw).1
    have hw_hi : w ≤ 1 := (abs_le.mp hw).2
    have hf : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
        qbar x = (3 / 4 : ℝ) * (1 - 1 / (x + 2)) + (1 / 4 : ℝ) * (-1 + 1 / (4 - x)) := fun x hx1 hx2 => by
      dsimp only [qbar]
      rw [abs_of_nonneg (by linarith : 0 ≤ x + 1), abs_of_nonpos (by linarith : x - 3 ≤ 0),
          show x + 1 + 1 = x + 2 by ring, show -(x - 3) + 1 = 4 - x by ring]
      have hx2a : x + 2 ≠ 0 := by linarith
      have hx4a : 4 - x ≠ 0 := by linarith
      have hA : (x + 1) / (x + 2) = 1 - 1 / (x + 2) := by
        rw [one_sub_div hx2a]; congr 1; ring
      have hB : (x - 3) / (4 - x) = -1 + 1 / (4 - x) := by
        field_simp [hx4a]; ring
      rw [hA, hB]
    rw [hf w hw_lo hw_hi, hf ws (by norm_num [ws]) (by norm_num [ws])]
    have hwa : w + 2 ≠ 0 := by linarith
    have hwsa : ws + 2 ≠ 0 := by norm_num [ws]
    have hwb : 4 - w ≠ 0 := by linarith
    have hwsb : 4 - ws ≠ 0 := by norm_num [ws]
    have hA : 1 / (ws + 2) - 1 / (w + 2) = (w - ws) / ((w + 2) * (ws + 2)) := by
      rw [div_sub_div 1 1 hwsa hwa, mul_comm (ws + 2) (w + 2)]; congr 1; ring
    have hB : 1 / (4 - w) - 1 / (4 - ws) = (w - ws) / ((4 - w) * (4 - ws)) := by
      rw [div_sub_div 1 1 hwb hwsb]; congr 1; ring
    have hdiff : (3 / 4 : ℝ) * (1 - 1 / (w + 2)) + (1 / 4 : ℝ) * (-1 + 1 / (4 - w)) -
        ((3 / 4 : ℝ) * (1 - 1 / (ws + 2)) + (1 / 4 : ℝ) * (-1 + 1 / (4 - ws))) =
        (w - ws) * ((3 / 4 : ℝ) / ((w + 2) * (ws + 2)) + (1 / 4 : ℝ) / ((4 - w) * (4 - ws))) := by
      calc (3 / 4 : ℝ) * (1 - 1 / (w + 2)) + (1 / 4 : ℝ) * (-1 + 1 / (4 - w)) -
              ((3 / 4 : ℝ) * (1 - 1 / (ws + 2)) + (1 / 4 : ℝ) * (-1 + 1 / (4 - ws)))
          = (3 / 4 : ℝ) * (1 / (ws + 2) - 1 / (w + 2)) +
              (1 / 4 : ℝ) * (1 / (4 - w) - 1 / (4 - ws)) := by ring
        _ = (3 / 4 : ℝ) * ((w - ws) / ((w + 2) * (ws + 2))) +
              (1 / 4 : ℝ) * ((w - ws) / ((4 - w) * (4 - ws))) := by rw [hA, hB]
        _ = (w - ws) * ((3 / 4 : ℝ) / ((w + 2) * (ws + 2)) +
              (1 / 4 : ℝ) / ((4 - w) * (4 - ws))) := by ring
    rw [hdiff, ← mul_assoc, ← sq]
    have hterm1 : 0 ≤ (3 / 4 : ℝ) / ((w + 2) * (ws + 2)) := by
      have : 0 < w + 2 := by linarith
      have : 0 < ws + 2 := by norm_num [ws]
      positivity
    have hterm2 : 0 ≤ (1 / 4 : ℝ) / ((4 - w) * (4 - ws)) := by
      have : 0 < 4 - w := by linarith
      have : 0 < 4 - ws := by norm_num [ws]
      positivity
    exact mul_nonneg (sq_nonneg _) (add_nonneg hterm1 hterm2)
  let e : ℕ → ℝ := fun t => expProd p (fun ω : Fin T → Fin 2 => ((tr ω t).w 0 - ws) ^ 2)
  have he_step : ∀ t < T, e (t + 1) ≤ (1 - η) * e t + η * (1 / 40000 + 4 * η) := by
    intro t ht
    let qAt : (Fin T → Fin 2) → Fin 2 → ℝ := fun ω j =>
      ((tr ω t).w 0 + ![1, -3] j) / (|(tr ω t).w 0 + ![1, -3] j| + 1)
    have hws_ind : ∀ ω j, (tr (Function.update ω ⟨t, ht⟩ j) t).w 0 = (tr ω t).w 0 := fun ω j =>
      congrFun (congrArg AdamWState.w (bcAdamWStochTraj_indep_ge 0 0 η 1 1 gSt 0 ht le_rfl ω j)) 0
    have hpt : (fun ω : Fin T → Fin 2 => ((tr ω (t + 1)).w 0 - ws) ^ 2) =
        fun ω => (1 - η) ^ 2 * ((tr ω t).w 0 - ws) ^ 2 -
          2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω (ω ⟨t, ht⟩) + ws) +
          η ^ 2 * (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2 := by
      funext ω; rw [hstep_eq ω t ht]; dsimp only [qAt]; ring
    have hcross : expProd p (fun ω =>
        -2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω (ω ⟨t, ht⟩) + ws)) ≤
        η * (1 - η) * e t + η * (1 / 40000) := by
      rw [expProd_cond_eq_sum hp1 ⟨t, ht⟩
        (fun ω j => -2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω j + ws))
        (fun ω j j' => by simp only [qAt, hws_ind])]
      have hle_pt : ∀ ω : Fin T → Fin 2,
          ∑ j : Fin 2, p j * (-2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω j + ws)) ≤
            η * (1 - η) * ((tr ω t).w 0 - ws) ^ 2 + η * (1 / 40000) := fun ω => by
        have hqsum : ∑ j : Fin 2, p j * (qAt ω j + ws) = qbar ((tr ω t).w 0) + ws := by
          simp only [Fin.sum_univ_two, p, qAt, qbar, Matrix.cons_val_zero, Matrix.cons_val_one]
          change (3 / 4 : ℝ) * (((tr ω t).w 0 + 1) / (|(tr ω t).w 0 + 1| + 1) + ws) +
            (1 / 4 : ℝ) * (((tr ω t).w 0 + (-3)) / (|(tr ω t).w 0 + (-3)| + 1) + ws) = _
          rw [show (tr ω t).w 0 + (-3) = (tr ω t).w 0 - 3 by ring]
          ring
        have heq_sum : ∑ j : Fin 2, p j * (-2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω j + ws)) =
            -2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qbar ((tr ω t).w 0) + ws) := by
          rw [← hqsum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [heq_sum]
        have hm := hqbar_mono ((tr ω t).w 0) (hw_bd ω t ht.le)
        set d := (tr ω t).w 0 - ws
        have h1 : -d * (qbar ((tr ω t).w 0) + ws) ≤ d * (-(qbar ws + ws)) := by linarith only [hm]
        have h2 : d * (-(qbar ws + ws)) ≤ |d| * (1 / 200) := by
          calc d * (-(qbar ws + ws))
              ≤ |d * (-(qbar ws + ws))| := le_abs_self _
            _ = |d| * |qbar ws + ws| := by rw [abs_mul, abs_neg]
            _ ≤ |d| * (1 / 200) := mul_le_mul_of_nonneg_left hqbar_ws (abs_nonneg _)
        have h3 : 2 * (|d| * (1 / 200)) ≤ d ^ 2 + 1 / 40000 := by
          have hsq : 0 ≤ (|d| - 1 / 200) ^ 2 := sq_nonneg _
          have hexp : (|d| - 1 / 200) ^ 2 = |d| ^ 2 - 2 * (|d| * (1 / 200)) + 1 / 40000 := by ring
          have habs : |d| ^ 2 = d ^ 2 := sq_abs d
          linarith only [hsq, hexp, habs]
        have hcore : -2 * d * (qbar ((tr ω t).w 0) + ws) ≤ d ^ 2 + 1 / 40000 := by
          calc -2 * d * (qbar ((tr ω t).w 0) + ws)
              = 2 * (-d * (qbar ((tr ω t).w 0) + ws)) := by ring
            _ ≤ 2 * (|d| * (1 / 200)) := mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
            _ ≤ d ^ 2 + 1 / 40000 := h3
        have hη1 : 0 ≤ η * (1 - η) := by nlinarith only [hη0, hη_hi]
        have hmul := mul_le_mul_of_nonneg_left hcore hη1
        have hrew2 : η * (1 - η) * (-2 * d * (qbar ((tr ω t).w 0) + ws)) =
            -2 * η * (1 - η) * d * (qbar ((tr ω t).w 0) + ws) := by ring
        have htail_le : η * (1 - η) * (1 / 40000) ≤ η * (1 / 40000) := by
          nlinarith only [hη0]
        linarith only [hmul, hrew2, htail_le]
      calc expProd p (fun ω => ∑ j : Fin 2, p j * (-2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω j + ws)))
          ≤ expProd p (fun ω => η * (1 - η) * ((tr ω t).w 0 - ws) ^ 2 + η * (1 / 40000)) :=
            expProd_mono hp0 hle_pt
        _ = η * (1 - η) * e t + η * (1 / 40000) := by
            rw [expProd_add, expProd_mul_const, expProd_const hp1]
    have hsq_bd : expProd p (fun ω => η ^ 2 * (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2) ≤ 4 * η ^ 2 := by
      calc expProd p (fun ω => η ^ 2 * (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2)
          ≤ expProd p (fun _ => 4 * η ^ 2) := expProd_mono hp0 fun ω => by
            set gv := (tr ω t).w 0 + ![1, -3] (ω ⟨t, ht⟩)
            have hq : |qAt ω (ω ⟨t, ht⟩)| ≤ 1 := by
              have hd : 0 < |gv| + 1 := by linarith [abs_nonneg gv]
              dsimp only [qAt]; rw [abs_div, abs_of_pos hd]; exact (div_le_one hd).mpr (by linarith)
            have habs : |qAt ω (ω ⟨t, ht⟩) + ws| ≤ 2 :=
              le_trans (abs_add_le _ _) (by norm_num [ws]; linarith)
            have hpow : (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2 ≤ 4 := by
              rw [← sq_abs]; nlinarith [abs_nonneg (qAt ω (ω ⟨t, ht⟩) + ws)]
            nlinarith [sq_nonneg η]
        _ = 4 * η ^ 2 := expProd_const hp1 _
    dsimp only [e]
    rw [hpt, show (fun ω => (1 - η) ^ 2 * ((tr ω t).w 0 - ws) ^ 2 -
        2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω (ω ⟨t, ht⟩) + ws) +
        η ^ 2 * (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2) =
      fun ω => ((1 - η) ^ 2 * ((tr ω t).w 0 - ws) ^ 2 +
        (-2 * η * (1 - η) * ((tr ω t).w 0 - ws) * (qAt ω (ω ⟨t, ht⟩) + ws))) +
        η ^ 2 * (qAt ω (ω ⟨t, ht⟩) + ws) ^ 2 by funext ω; ring,
      expProd_add, expProd_add, expProd_mul_const]
    nlinarith
  have hunroll : ∀ t ≤ T, e t ≤ (1 - η) ^ t * (9 / 400 : ℝ) + (1 / 40000 + 4 * η) := by
    intro t; induction t with
    | zero =>
      intro _
      have h0 : e 0 = 9 / 400 := by
        simp only [e, tr, bcAdamWStochTraj, ws, Pi.zero_apply]
        rw [expProd_const hp1]; norm_num
      rw [h0]; simp; linarith
    | succ s ih =>
      intro hsT
      have h1 := he_step s (by omega)
      have h2 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0 ≤ 1 - η)
      rw [mul_add, ← mul_assoc, ← pow_succ'] at h2
      nlinarith
  have heT : e T ≤ (49 / 10000 : ℝ) := by
    have h1 := hunroll T le_rfl
    have hexp_le : (1 - η) ^ T ≤ Real.exp (-5) := by
      have hle1 : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
      calc (1 - η) ^ T ≤ (Real.exp (-η)) ^ T := pow_le_pow_left₀ (by linarith) hle1 T
        _ = Real.exp ((T : ℝ) * (-η)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by
            have := (div_le_iff₀ hη0).mp hT; linarith)
    have hexp5 : Real.exp (-5) ≤ 1 / 32 := by
      rw [Real.exp_neg, ← one_div]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he5 : (32 : ℝ) ≤ Real.exp 5 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 5
        rw [← Real.exp_nat_mul] at this; norm_num at this; exact this
      exact one_div_le_one_div_of_le (by norm_num) he5
    nlinarith
  have hmean_err : |expProd p (fun ω => (tr ω T).w 0) - ws| ≤ 7 / 100 := by
    have hdiff : expProd p (fun ω => (tr ω T).w 0) - ws =
        expProd p (fun ω => (tr ω T).w 0 - ws) := by
      rw [expProd_sub, expProd_const hp1]
    rw [hdiff]
    have hj := expProd_sq_le_sq hp0 hp1 (fun ω : Fin T → Fin 2 => (tr ω T).w 0 - ws)
    have hsq : (expProd p (fun ω => (tr ω T).w 0 - ws)) ^ 2 ≤ (7 / 100 : ℝ) ^ 2 := by
      dsimp only [e] at heT; linarith
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (expProd p (fun ω => (tr ω T).w 0 - ws))]
  have hmean_le : expProd p (fun ω => (tr ω T).w 0) ≤ -(1 / 13 : ℝ) := by
    have := (abs_le.mp hmean_err).2; norm_num [ws] at this; linarith
  have hloss_ge : (1 / 338 : ℝ) ≤ expProd p (fun ω => (1 / 2 : ℝ) * (tr ω T).w 0 ^ 2) := by
    have hj := expProd_sq_le_sq hp0 hp1 (fun ω : Fin T → Fin 2 => (tr ω T).w 0)
    have hsq : (1 / 13 : ℝ) ^ 2 ≤ (expProd p (fun ω => (tr ω T).w 0)) ^ 2 := by
      nlinarith only [hmean_le]
    rw [expProd_mul_const]
    linarith only [hj, hsq]
  exact ⟨hmean_le, hloss_ge⟩

/-- **Counterexample B (Irreducible Symmetric-Noise Equilibrium Shift Even as `β₁ = β₂ → 1⁻`)**:
On `d = 1, L(w) = ½ (w - 1)², λ = 1, εa = 1` with symmetric zero-mean noise `ξ = ±3` (`σ = 3`):
- Deterministic `AdamW` equilibrium (`w + (w - 1)/(|w - 1| + 1) = 0`) obeys `1/3 < w_0^* < 1/2`.
- Stochastic `β₁ = β₂ → 1⁻` mean-field equilibrium (`m̂ → g(w), v̂ → g(w)² + 9`, solving
  `w + (w - 1)/(√((w - 1)² + 9) + 1) = 0`) obeys `0 < w_σ^* < 1/4`.
Thus `w_σ^* < 1/4 < 1/3 < w_0^*` even when `β₁ = β₂ → 1⁻` and `η → 0⁺`! -/
theorem bcAdamWStoch_symmetric_noise_fixed_point_shift :
    let Fdet : ℝ → ℝ := fun w => w + (w - 1) / (|w - 1| + 1)
    let Fsig : ℝ → ℝ := fun w => w + (w - 1) / (Real.sqrt ((w - 1) ^ 2 + 9) + 1)
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), Fdet w0 = 0) ∧
    (∃ ws ∈ Ioo (0 : ℝ) (1 / 4), Fsig ws = 0) ∧
    (∀ w0 ws : ℝ, w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2) → ws ∈ Ioo (0 : ℝ) (1 / 4) →
      1 / 12 < w0 - ws) := by
  intro Fdet Fsig
  have hdet_ex : ∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), Fdet w0 = 0 := by
    have hcont : ContinuousOn Fdet (Icc (1 / 3) (1 / 2)) :=
      continuous_id.continuousOn.add
        ((continuous_id.sub continuous_const).continuousOn.div
          (((continuous_id.sub continuous_const).abs.add continuous_const).continuousOn)
          (fun x _ => by linarith [abs_nonneg (x - 1)]))
    have hlo : Fdet (1 / 3) < 0 := by dsimp only [Fdet]; norm_num
    have hhi : 0 < Fdet (1 / 2) := by dsimp only [Fdet]; norm_num
    obtain ⟨w0, hw0, hz⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hcont
      ⟨hlo.le, hhi.le⟩
    refine ⟨w0, ⟨lt_of_le_of_ne hw0.1 fun h => by rw [← h] at hz; linarith,
                 lt_of_le_of_ne hw0.2 fun h => by rw [h] at hz; linarith⟩, hz⟩
  have hsig_ex : ∃ ws ∈ Ioo (0 : ℝ) (1 / 4), Fsig ws = 0 := by
    have hcont : ContinuousOn Fsig (Icc 0 (1 / 4)) :=
      continuous_id.continuousOn.add
        ((continuous_id.sub continuous_const).continuousOn.div
          ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt.add continuous_const).continuousOn
          (fun x _ => by linarith [Real.sqrt_nonneg ((x - 1) ^ 2 + 9)]))
    have hlo : Fsig 0 < 0 := by
      dsimp only [Fsig]
      have hd : 0 < Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) + 1 := by linarith [Real.sqrt_nonneg (((0 : ℝ) - 1) ^ 2 + 9)]
      have hsq : Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) < 4 := by
        calc Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) < Real.sqrt 16 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      have : (1 : ℝ) / (Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) + 1) > 1 / 5 :=
        one_div_lt_one_div_of_lt hd (by linarith)
      rw [show (0 : ℝ) + (0 - 1) / (Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) + 1) =
          -(1 / (Real.sqrt (((0 : ℝ) - 1) ^ 2 + 9) + 1)) by ring]
      linarith
    have hhi : 0 < Fsig (1 / 4) := by
      dsimp only [Fsig]
      have hsq : (3 : ℝ) < Real.sqrt (((1 / 4 : ℝ) - 1) ^ 2 + 9) := by
        calc (3 : ℝ) = Real.sqrt 9 := by norm_num
          _ < Real.sqrt (((1 / 4 : ℝ) - 1) ^ 2 + 9) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have : (3 / 4 : ℝ) / (Real.sqrt (((1 / 4 : ℝ) - 1) ^ 2 + 9) + 1) < 3 / 16 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      rw [show (1 / 4 : ℝ) + (1 / 4 - 1) / (Real.sqrt (((1 / 4 : ℝ) - 1) ^ 2 + 9) + 1) =
          1 / 4 - (3 / 4) / (Real.sqrt (((1 / 4 : ℝ) - 1) ^ 2 + 9) + 1) by ring]
      linarith
    obtain ⟨ws, hws, hz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hcont
      ⟨hlo.le, hhi.le⟩
    refine ⟨ws, ⟨lt_of_le_of_ne hws.1 fun h => by rw [← h] at hz; linarith,
                 lt_of_le_of_ne hws.2 fun h => by rw [h] at hz; linarith⟩, hz⟩
  exact ⟨hdet_ex, hsig_ex, fun w0 ws hw0 hws => by linarith [hw0.1, hws.2]⟩

/-- **Concrete `O64` Witness (`d = 1, L(w) = ½ w², λ = 1, εa = 1, p = ![3/4, 1/4], ξ = ![1, -3]`)**:
1. For `β₁ = β₂ = 1/2, η = 1/10000, R = 4/5, Gs = 4, σ = 2`, discharges all hypotheses of
   `bcAdamWStoch_last_iterate_rate` (including `1`-PL via `O63.adamwObj_strongly_convex_of_convex`
   and `O63.adamwObj_pl_and_qg_of_strongly_convex`), yielding pathwise `|w_t| ≤ 4/5` and explicit
   geometric-plus-floor decay.
2. Same problem at `β₁ = β₂ = 0, η = 1/1000, T = 5000` obeys `𝔼[w_5000] ≤ -1/13` and
   `𝔼[L(w_5000)] ≥ 1/338`.
3. Symmetric noise `ξ = ±3` on `L(w) = ½ (w - 1)²` separates `w_σ^* < 1/4 < 1/3 < w_0^*`. -/
theorem o64_stoch_bc_adamw_witness :
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 2 : ℝ) * w 0 ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w i => w i
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => ![1, -3] j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let trHalf := bcAdamWStochTraj (T := 100) (1 / 2) (1 / 2) (1 / 10000) 1 1 gSt 0
    let trZero := bcAdamWStochTraj (T := 5000) 0 0 (1 / 1000) 1 1 gSt 0
    (∀ ω, ∀ t ≤ 100, |(trHalf ω t).w 0| ≤ 4 / 5) ∧
    (expProd p (fun ω => (trZero ω 5000).w 0) ≤ -(1 / 13 : ℝ) ∧
      (1 / 338 : ℝ) ≤ expProd p (fun ω => L ((trZero ω 5000).w))) ∧
    (∃ w0 ∈ Ioo (1 / 3 : ℝ) (1 / 2), ∃ ws ∈ Ioo (0 : ℝ) (1 / 4),
      w0 + (w0 - 1) / (|w0 - 1| + 1) = 0 ∧
      ws + (ws - 1) / (Real.sqrt ((ws - 1) ^ 2 + 9) + 1) = 0 ∧
      1 / 12 < w0 - ws) := by
  intro p L g ξ gSt trHalf trZero
  have hp0 : ∀ j : Fin 2, 0 ≤ p j := fun j => by fin_cases j <;> norm_num [p]
  have hp1 : ∑ j : Fin 2, p j = 1 := by
    simp only [Fin.sum_univ_two, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hsc := adamwObj_strongly_convex_of_convex (L := L) (g := g) (lam := 1) (εa := 1)
    one_pos one_pos (fun w w' _ _ => by
      dsimp only [L, g, vecDot]; simp only [Fin.sum_univ_one, Pi.sub_apply]
      nlinarith [sq_nonneg (w' 0 - w 0)])
  have hstat0 : adamwObjGrad g 1 1 0 = 0 := by
    funext i; fin_cases i; simp [adamwObjGrad, g, adamwPsiDeriv_zero]
  have hpl_all := adamwObj_pl_and_qg_of_strongly_convex (μ := 1 * 1) (wStar := 0)
    (by norm_num) hsc (fun _ => by norm_num) hstat0
  have hPhi0 : adamwObj L 1 1 0 = 0 := by
    simp [adamwObj, L, adamwPsi_zero]
  have hrate := bcAdamWStoch_last_iterate_rate (d := 1) (T := 100) hp0 hp1
    (L := L) (g := g) (ξ := ξ) (β := 1 / 2) (lam := 1) (εa := 1)
    (G := 1) (Gs := 4) (Lg := 1) (μ := 1) (ΦStar := 0) (σ := 2) (R := 4 / 5)
    (η := 1 / 10000) (w₀ := 0)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    one_pos (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun w hw => by
      have h := hpl_all.1 w (fun i => lt_of_le_of_lt (hw i) (by norm_num))
      rwa [hPhi0] at h)
    (fun w w' _ _ => by
      dsimp only [L, g, vecDot, vecNormSq]; simp only [Fin.sum_univ_one, Pi.sub_apply]; linarith)
    (fun w hw i => by fin_cases i; exact (hw 0).trans (by norm_num))
    (fun w w' _ _ => by
      dsimp only [g, vecNormSq]; simp only [Fin.sum_univ_one, Pi.sub_apply]; linarith)
    (fun _ w j hw i => by
      fin_cases i
      have hwb := abs_le.mp (hw 0)
      fin_cases j
      · dsimp only [g, ξ]; change |w 0 + 1| ≤ 4; exact abs_le.mpr ⟨by linarith [hwb.1], by linarith [hwb.2]⟩
      · dsimp only [g, ξ]; change |w 0 + (-3)| ≤ 4; exact abs_le.mpr ⟨by linarith [hwb.1], by linarith [hwb.2]⟩)
    (fun _ _ i => by
      fin_cases i
      simp only [Fin.sum_univ_two, p, ξ, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num)
    (fun _ _ => by
      simp only [Fin.sum_univ_two, p, ξ, vecNormSq, Fin.sum_univ_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num)
    (fun w hw => by
      have h := hpl_all.2.2 w (fun i => lt_of_le_of_lt (hw i) (by norm_num))
      rw [hPhi0] at h; linarith)
    (le_min (by norm_num) (by norm_num)) (le_min (by norm_num) (by norm_num)) (by norm_num)
  have hzero' : expProd p (fun ω => (trZero ω 5000).w 0) ≤ -(1 / 13 : ℝ) ∧
      (1 / 338 : ℝ) ≤ expProd p (fun ω => L ((trZero ω 5000).w)) := by
    have hbridge : ∀ (T : ℕ) (η : ℝ), 0 < η → η ≤ 1 / 1000 → 5 / η ≤ (T : ℝ) →
        expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          (fun ω => (bcAdamWStochTraj (T := T) 0 0 η 1 1
            (fun t w j => g w + ξ t w j) 0 ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
        (1 / 338 : ℝ) ≤ expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
          (fun ω => (1 / 2 : ℝ) * (bcAdamWStochTraj (T := T) 0 0 η 1 1
            (fun t w j => g w + ξ t w j) 0 ω T).w 0 ^ 2) := fun T η hη0 hη1 hT => by
      have h := bcAdamWStoch_zero_beta_persistent_bias (η := η) (T := T) hη0 hη1 hT
      have hcong : ∀ (f1 f2 : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ), f1 = f2 →
          (expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
              (fun ω => (bcAdamWStochTraj (T := T) 0 0 η 1 1 f1 0 ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
            (1 / 338 : ℝ) ≤ expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
              (fun ω => (1 / 2 : ℝ) * (bcAdamWStochTraj (T := T) 0 0 η 1 1 f1 0 ω T).w 0 ^ 2)) →
          (expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
              (fun ω => (bcAdamWStochTraj (T := T) 0 0 η 1 1 f2 0 ω T).w 0) ≤ -(1 / 13 : ℝ) ∧
            (1 / 338 : ℝ) ≤ expProd (![3 / 4, 1 / 4] : Fin 2 → ℝ)
              (fun ω => (1 / 2 : ℝ) * (bcAdamWStochTraj (T := T) 0 0 η 1 1 f2 0 ω T).w 0 ^ 2)) := by
        rintro _ _ rfl h'; exact h'
      exact hcong _ _ (by funext _ _ _ _; rfl) h
    exact hbridge 5000 (1 / 1000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨⟨w0, hw0, hf0⟩, ⟨ws, hws, hfs⟩, hsep⟩ := bcAdamWStoch_symmetric_noise_fixed_point_shift
  exact ⟨fun ω t ht => hrate.2.2.1 ω t ht 0, hzero', ⟨w0, hw0, ws, hws, hf0, hfs, hsep w0 ws hw0 hws⟩⟩

end TheoryLab.NNSubRiemannian.O64StochBCAdamW
