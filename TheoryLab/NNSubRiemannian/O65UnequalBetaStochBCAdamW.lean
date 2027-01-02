import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O64StochasticBiasCorrectedAdamW

/-!
# O65 (`O-5` × `O-3` | `O62 × O63 × O64`):
# Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW`:
# Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy, Sharp `M(κ, Gs, εa)` Box Invariance,
# Decoupled `(1 - β₁) / (1 - β₂)` Variance–Bias Rate & Real-World `(0.9, 0.999)` Witness

Closes the #1 open gap of `O64StochasticBiasCorrectedAdamW` (`β₁ = β₂` restriction):

1. **Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy (`bcRatioSup`, `ema_ratio_exact_cs`,
   `bcAdamWStoch_beta_sq_lt_ratio_bound`, `bcAdamW_ratio_eq_linear_div`,
   `bcAdamW_ratio_gt_exp_div`, `bcAdamW_ratio_sub_sharp_impulse`)**:
   - Sub-critical `β₁² < β₂` (covering ALL `0 ≤ β₁ ≤ β₂ < 1`, incl. `(0.9, 0.999)`, AND
     `β₂ < β₁ < √β₂`): uniform finite-`t` bound `m̂_t² ≤ bcRatioSup β₁ β₂ * v̂_t`, where
     `bcRatioSup β₁ β₂ = (1 - β₁) / (1 - β₂)` if `β₁ ≤ β₂` else `(1 - β₁) β₂ / (β₂ - β₁²)`
     (equals `1` identically at `β₁ = β₂`).
   - Critical `β₁² = β₂`: bounded sequence `g_j = β₁^j ∈ (0, 1]` yields linear divergence
     `m̂_{t+1}² / v̂_{t+1} ≥ ((1 - β₁) / (1 + β₁)) * (t + 1) → +∞`.
   - Super-critical `β₁² > β₂`: single impulse `g_0 = 1, g_{j>0} = 0` yields exponential
     divergence `m̂_{t+1}² / v̂_{t+1} ≥ ((1 - β₁)² / (1 - β₂)) * (β₁² / β₂)^t → +∞`.
   - Sharpness of `1 / (1 - β₂)` scaling at `β₁ < β₂`: trailing impulse `g_t = 1, g_{j<t} = 0`
     satisfies `m̂_{t+1}² / v̂_{t+1} → (1 - β₁)² / (1 - β₂)` (`= 10` at `(0.9, 0.999)`).

2. **Sharp `10×`-Tighter Unequal-`β` Box Invariance (`ratio_shrink_le`,
   `bcAdamWStoch_unequal_beta_box_invariant`)**:
   Combining `|m̂| ≤ Gs` and `|m̂| ≤ κ √v̂` (`κ = √(bcRatioSup β₁ β₂) ≥ 1`) gives the sharp
   envelope `|m̂| / (√v̂ + εa) ≤ κ Gs / (Gs + κ εa)` (e.g. `10/11 < 1` at `(0.9, 0.999), Gs = εa = 1`,
   vs. naive `κ Gs / (Gs + εa) = 5`!), guaranteeing pathwise `|w_t i| ≤ R < 1 / λ` for ALL
   `0 < η ≤ 1 / λ` with zero `Ecap` hypothesis whenever `κ Gs / (λ (Gs + κ εa)) ≤ R`.

3. **Unequal-`(β₁, β₂)` Stochastic Last-Iterate Variance–Bias Rate
   (`bcAdamWStoch_unequal_beta_last_iterate_rate`)**:
   For ALL `0 ≤ β₁ < 1, 0 ≤ β₂ < 1` with `β₁² < β₂` on `O61.expProd`, cleanly decouples the
   first-moment floor `(1 - β₁) σ²` from the second-moment floor `(1 - β₂) (Gs + G)² σ² + σ⁴`
   (with `ZERO` floor at `σ = 0` and exact recovery of `O64` at `β₁ = β₂`).

4. **Real-World `(β₁, β₂) = (9/10, 999/1000)` Witness (`o65_unequal_beta_stoch_bc_adamw_witness`)**:
   Discharges every hypothesis of `bcAdamWStoch_unequal_beta_last_iterate_rate` incl. the tail
   bound at `t₀ = T = 1000`, paired with `(9/10, 81/100)` linear divergence, `(9/10, 1/2)`
   exponential divergence, and `(9/10, 999/1000)` impulse ratio limit `10`.
-/

open scoped BigOperators
open Real Filter Topology Set
open O46AdamW
open TheoryLab.NNSubRiemannian.O61MomFiniteNS
open TheoryLab.NNSubRiemannian.O62BCAdamW
open TheoryLab.NNSubRiemannian.O63BCAdamWLastIterate
open TheoryLab.NNSubRiemannian.O64StochBCAdamW

namespace TheoryLab.NNSubRiemannian.O65UnequalBetaStochBCAdamW

/-! ### 1. Geometric Sums & Exact `β₁² ⋚ β₂` Step-Ratio Trichotomy -/

/-- Finite geometric sum `∑_{j=0}^{k-1} β^j`. -/
def geomSum (β : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, β ^ j

lemma geomSum_mul_one_sub (β : ℝ) (k : ℕ) :
    (1 - β) * geomSum β k = 1 - β ^ k := by
  induction k with
  | zero => simp [geomSum]
  | succ n ih =>
    simp only [geomSum, Finset.sum_range_succ, mul_add] at ih ⊢
    rw [ih, pow_succ]; ring

lemma one_le_geomSum {β : ℝ} (hβ0 : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ geomSum β k := by
  have hmem : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hle : β ^ 0 ≤ ∑ j ∈ Finset.range k, β ^ j :=
    Finset.single_le_sum (fun j _ => pow_nonneg hβ0 j) hmem
  simpa [geomSum] using hle

lemma geomSum_pos {β : ℝ} (hβ0 : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    0 < geomSum β k :=
  lt_of_lt_of_le zero_lt_one (one_le_geomSum hβ0 hk)

lemma geomSum_mono {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    geomSum a k ≤ geomSum b k :=
  Finset.sum_le_sum fun j _ => pow_le_pow_left₀ ha0 hab j

lemma geomSum_ratio_le_limit {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    geomSum b k / geomSum a k ≤ (1 - a) / (1 - b) := by
  have hga : 0 < geomSum a k := geomSum_pos ha0 hk
  have h1b : 0 < 1 - b := by linarith
  rw [div_le_div_iff₀ hga h1b]
  have hpow : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha0 hab k
  have hleft : geomSum b k * (1 - b) = 1 - b ^ k := by
    rw [mul_comm]; exact geomSum_mul_one_sub b k
  have hright : (1 - a) * geomSum a k = 1 - a ^ k := geomSum_mul_one_sub a k
  linarith

lemma geomSum_reflect (β : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, β ^ (k - 1 - j) = geomSum β k := by
  unfold geomSum
  exact Finset.sum_range_reflect (fun j => β ^ j) k

/-- Uniform ratio ceiling for `β₁² < β₂` (equals `1` identically at `β₁ = β₂`). -/
noncomputable def bcRatioSup (β₁ β₂ : ℝ) : ℝ :=
  if β₁ ≤ β₂ then (1 - β₁) / (1 - β₂) else (1 - β₁) * β₂ / (β₂ - β₁ ^ 2)

lemma one_le_bcRatioSup {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂) : 1 ≤ bcRatioSup β₁ β₂ := by
  unfold bcRatioSup
  split_ifs with h
  · rw [one_le_div (by linarith)]; linarith
  · have hden : 0 < β₂ - β₁ ^ 2 := by linarith
    rw [one_le_div hden]; nlinarith

lemma bcRatioSup_self {β : ℝ} (hβ1 : β < 1) : bcRatioSup β β = 1 := by
  unfold bcRatioSup; simp only [le_refl, ↓reduceIte]
  exact div_self (by linarith)

/-- Scalar first-moment EMA driven by an arbitrary sequence `g : ℕ → ℝ`. -/
def emaM (β : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β * emaM β g t + (1 - β) * g t

/-- Scalar second-moment EMA driven by an arbitrary sequence `g : ℕ → ℝ`. -/
def emaV (β : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β * emaV β g t + (1 - β) * g t ^ 2

lemma emaM_eq_sum (β : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    emaM β g k = (1 - β) * ∑ j ∈ Finset.range k, β ^ (k - 1 - j) * g j := by
  induction k with
  | zero => simp [emaM]
  | succ n ih =>
    simp only [emaM, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [ih]
    have hsum : β * ∑ j ∈ Finset.range n, β ^ (n - 1 - j) * g j =
        ∑ j ∈ Finset.range n, β ^ (n - j) * g j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']; ring
    linarith [congrArg ((1 - β) * ·) hsum]

lemma emaV_eq_sum (β : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    emaV β g k = (1 - β) * ∑ j ∈ Finset.range k, β ^ (k - 1 - j) * g j ^ 2 := by
  induction k with
  | zero => simp [emaV]
  | succ n ih =>
    simp only [emaV, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    rw [ih]
    have hsum : β * ∑ j ∈ Finset.range n, β ^ (n - 1 - j) * g j ^ 2 =
        ∑ j ∈ Finset.range n, β ^ (n - j) * g j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']; ring
    linarith [congrArg ((1 - β) * ·) hsum]

lemma emaV_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (g : ℕ → ℝ) (k : ℕ) :
    0 ≤ emaV β g k := by
  rw [emaV_eq_sum]
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg hβ0 _) (sq_nonneg _))

lemma bcAdamWStochTraj_mv_eq_ema {d : ℕ} {Ω : Type*} {T : ℕ}
    (β₁ β₂ η lam εa : ℝ)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (i : Fin d) (t : ℕ) (ht : t ≤ T) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    let gs : ℕ → ℝ := fun j => if h : j < T then gSt j (tr j).w (ω ⟨j, h⟩) i else 0
    (tr t).m i = emaM β₁ gs t ∧ (tr t).v i = emaV β₂ gs t := by
  intro tr gs
  induction t with
  | zero => simp [tr, bcAdamWStochTraj, emaM, emaV]
  | succ s ih =>
    obtain ⟨hm, hv⟩ := ih (by omega)
    have hsT : s < T := by omega
    have hst : tr (s + 1) =
        bcAdamWStepAt β₁ β₂ η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
      simp [tr, bcAdamWStochTraj, hsT]
    have hgs : gs s = gSt s (tr s).w (ω ⟨s, hsT⟩) i := by simp [gs, hsT]
    rw [hst]; dsimp only [bcAdamWStepAt, emaM, emaV]
    rw [hm, hv, hgs]; exact ⟨rfl, rfl⟩

/-- Exact weighted Cauchy–Schwarz inequality for bias-corrected EMA moments
for ALL `0 ≤ β₁ < 1`, `0 < β₂ < 1`, `k ≥ 1`, and ANY scalar sequence `g : ℕ → ℝ`. -/
theorem ema_ratio_exact_cs {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (g : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (emaM β₁ g k / (1 - β₁ ^ k)) ^ 2 ≤
      (geomSum (β₁ ^ 2 / β₂) k / geomSum β₁ k) *
        (geomSum β₂ k / geomSum β₁ k) *
        (emaV β₂ g k / (1 - β₂ ^ k)) := by
  have hg1 : 0 < geomSum β₁ k := geomSum_pos hβ₁0 hk
  have hg2 : 0 < geomSum β₂ k := geomSum_pos hβ₂0.le hk
  have h1β₁ : 1 - β₁ ≠ 0 := by linarith
  have h1β₂ : 1 - β₂ ≠ 0 := by linarith
  have hm_eq : emaM β₁ g k / (1 - β₁ ^ k) =
      (∑ j ∈ Finset.range k, β₁ ^ (k - 1 - j) * g j) / geomSum β₁ k := by
    rw [emaM_eq_sum, ← geomSum_mul_one_sub β₁ k, mul_div_mul_left _ _ h1β₁]
  have hv_eq : emaV β₂ g k / (1 - β₂ ^ k) =
      (∑ j ∈ Finset.range k, β₂ ^ (k - 1 - j) * g j ^ 2) / geomSum β₂ k := by
    rw [emaV_eq_sum, ← geomSum_mul_one_sub β₂ k, mul_div_mul_left _ _ h1β₂]
  rw [hm_eq, hv_eq]
  have hsq : (∑ j ∈ Finset.range k, β₁ ^ (k - 1 - j) * g j) ^ 2 ≤
      geomSum (β₁ ^ 2 / β₂) k * ∑ j ∈ Finset.range k, β₂ ^ (k - 1 - j) * g j ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun j => (β₁ / Real.sqrt β₂) ^ (k - 1 - j))
      (fun j => Real.sqrt β₂ ^ (k - 1 - j) * g j)
    have hL : (∑ j ∈ Finset.range k,
        (β₁ / Real.sqrt β₂) ^ (k - 1 - j) * (Real.sqrt β₂ ^ (k - 1 - j) * g j)) =
        ∑ j ∈ Finset.range k, β₁ ^ (k - 1 - j) * g j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hβ₂0).ne']
    have hR1 : ∑ j ∈ Finset.range k, ((β₁ / Real.sqrt β₂) ^ (k - 1 - j)) ^ 2 =
        geomSum (β₁ ^ 2 / β₂) k := by
      rw [← geomSum_reflect]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm (k - 1 - j) 2, pow_mul, div_pow, Real.sq_sqrt hβ₂0.le]
    have hR2 : ∑ j ∈ Finset.range k, (Real.sqrt β₂ ^ (k - 1 - j) * g j) ^ 2 =
        ∑ j ∈ Finset.range k, β₂ ^ (k - 1 - j) * g j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (k - 1 - j) 2, pow_mul, Real.sq_sqrt hβ₂0.le]
    rwa [hL, hR1, hR2] at hcs
  have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (geomSum β₁ k))
  have hrhs : geomSum (β₁ ^ 2 / β₂) k * (∑ j ∈ Finset.range k, β₂ ^ (k - 1 - j) * g j ^ 2) /
      geomSum β₁ k ^ 2 =
      (geomSum (β₁ ^ 2 / β₂) k / geomSum β₁ k) * (geomSum β₂ k / geomSum β₁ k) *
        ((∑ j ∈ Finset.range k, β₂ ^ (k - 1 - j) * g j ^ 2) / geomSum β₂ k) := by
    field_simp [hg1.ne', hg2.ne']
  rw [div_pow]; exact hdiv.trans_eq hrhs

/-- **Sub-critical Regime (`β₁² < β₂`)**: uniform finite-`t` bound `m̂_t² ≤ bcRatioSup β₁ β₂ * v̂_t`
along ANY stochastic Kingma–Ba bias-corrected `AdamW` trajectory (covering ALL `0 ≤ β₁ ≤ β₂ < 1`
AND `β₂ < β₁ < √β₂`). -/
theorem bcAdamWStoch_beta_sq_lt_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    0 ≤ bcVHat β₂ tr t i ∧ bcMHat β₁ tr t i ^ 2 ≤ bcRatioSup β₁ β₂ * bcVHat β₂ tr t i := by
  intro tr
  have hβ₂0 : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hsq
  cases t with
  | zero =>
    simp [bcMHat, bcVHat, tr, bcAdamWStochTraj]
  | succ n =>
    set gs : ℕ → ℝ := fun j => if h : j < T then gSt j (tr j).w (ω ⟨j, h⟩) i else 0
    obtain ⟨hm_eq, hv_eq⟩ := bcAdamWStochTraj_mv_eq_ema β₁ β₂ η lam εa gSt w₀ ω i (n + 1) ht
    have hvhat_nn : 0 ≤ bcVHat β₂ tr (n + 1) i :=
      div_nonneg (hv_eq.symm ▸ emaV_nonneg hβ₂0.le hβ₂1 gs (n + 1))
        (one_sub_pow_succ_pos hβ₂0.le hβ₂1 n).le
    have hcs := ema_ratio_exact_cs hβ₁0 hβ₁1 hβ₂0 hβ₂1 gs (Nat.succ_pos n)
    have hfac : (geomSum (β₁ ^ 2 / β₂) (n + 1) / geomSum β₁ (n + 1)) *
        (geomSum β₂ (n + 1) / geomSum β₁ (n + 1)) ≤ bcRatioSup β₁ β₂ := by
      have hg1 : 0 < geomSum β₁ (n + 1) := geomSum_pos hβ₁0 (Nat.succ_pos n)
      unfold bcRatioSup
      split_ifs with hle
      · have hr_le : β₁ ^ 2 / β₂ ≤ β₁ := by
          rw [div_le_iff₀ hβ₂0]; nlinarith
        have h1 : geomSum (β₁ ^ 2 / β₂) (n + 1) / geomSum β₁ (n + 1) ≤ 1 := by
          rw [div_le_one hg1]; exact geomSum_mono (by positivity) hr_le (n + 1)
        have h2 : geomSum β₂ (n + 1) / geomSum β₁ (n + 1) ≤ (1 - β₁) / (1 - β₂) :=
          geomSum_ratio_le_limit hβ₁0 hle hβ₂1 (Nat.succ_pos n)
        have h1_nn : 0 ≤ geomSum (β₁ ^ 2 / β₂) (n + 1) / geomSum β₁ (n + 1) :=
          div_nonneg (geomSum_pos (by positivity) (Nat.succ_pos n)).le hg1.le
        have h2_nn : 0 ≤ geomSum β₂ (n + 1) / geomSum β₁ (n + 1) :=
          div_nonneg (geomSum_pos hβ₂0.le (Nat.succ_pos n)).le hg1.le
        calc _ ≤ 1 * ((1 - β₁) / (1 - β₂)) :=
              mul_le_mul h1 h2 h2_nn zero_le_one
          _ = (1 - β₁) / (1 - β₂) := one_mul _
      · push_neg at hle
        have h1 : geomSum (β₁ ^ 2 / β₂) (n + 1) / geomSum β₁ (n + 1) ≤
            (1 - β₁) / (1 - β₁ ^ 2 / β₂) := by
          have hβ₁_le_r : β₁ ≤ β₁ ^ 2 / β₂ := by
            rw [le_div_iff₀ hβ₂0]; nlinarith
          have hr_lt1 : β₁ ^ 2 / β₂ < 1 := by rwa [div_lt_one hβ₂0]
          exact geomSum_ratio_le_limit hβ₁0 hβ₁_le_r hr_lt1 (Nat.succ_pos n)
        have h2 : geomSum β₂ (n + 1) / geomSum β₁ (n + 1) ≤ 1 := by
          rw [div_le_one hg1]; exact geomSum_mono hβ₂0.le hle.le (n + 1)
        have h2_nn : 0 ≤ geomSum β₂ (n + 1) / geomSum β₁ (n + 1) :=
          div_nonneg (geomSum_pos hβ₂0.le (Nat.succ_pos n)).le hg1.le
        have hr_eq : (1 - β₁) / (1 - β₁ ^ 2 / β₂) = (1 - β₁) * β₂ / (β₂ - β₁ ^ 2) := by
          have hden : β₂ - β₁ ^ 2 ≠ 0 := by linarith
          field_simp [hβ₂0.ne', hden]
        have hrhs_nn : 0 ≤ (1 - β₁) / (1 - β₁ ^ 2 / β₂) := by
          rw [hr_eq]; exact div_nonneg (mul_nonneg (by linarith) hβ₂0.le) (by linarith)
        calc _ ≤ ((1 - β₁) / (1 - β₁ ^ 2 / β₂)) * 1 :=
              mul_le_mul h1 h2 h2_nn hrhs_nn
          _ = (1 - β₁) * β₂ / (β₂ - β₁ ^ 2) := by rw [mul_one, hr_eq]
    have hm_val : bcMHat β₁ tr (n + 1) i = emaM β₁ gs (n + 1) / (1 - β₁ ^ (n + 1)) := by
      simp only [bcMHat, hm_eq]
    have hv_val : bcVHat β₂ tr (n + 1) i = emaV β₂ gs (n + 1) / (1 - β₂ ^ (n + 1)) := by
      simp only [bcVHat, hv_eq]
    refine ⟨hvhat_nn, ?_⟩
    rw [hm_val, hv_val]
    exact hcs.trans (mul_le_mul_of_nonneg_right hfac (hv_val ▸ hvhat_nn))

/-- **Critical Regime (`β₁² = β₂`)**: bounded sequence `g_j = β₁^j ∈ (0, 1]` drives
linear divergence `m̂_{t+1}² / v̂_{t+1} ≥ ((1 - β₁) / (1 + β₁)) * (t + 1) → +∞`. -/
theorem bcAdamW_ratio_eq_linear_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (heq : β₂ = β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => β₁ ^ j
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 < g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) / (1 + β₁)) * ((t : ℝ) + 1) ≤ mHat ^ 2 / vHat := by
  intro g mHat vHat
  have hβ₂0 : 0 < β₂ := by rw [heq]; positivity
  have hβ₂1 : β₂ < 1 := by rw [heq]; nlinarith
  have hd1 : 0 < 1 - β₁ ^ (t + 1) := one_sub_pow_succ_pos hβ₁0.le hβ₁1 t
  have hd2 : 0 < 1 - β₂ ^ (t + 1) := one_sub_pow_succ_pos hβ₂0.le hβ₂1 t
  have hm_sum : ∑ j ∈ Finset.range (t + 1), β₁ ^ (t - j) * g j = ((t : ℝ) + 1) * β₁ ^ t := by
    have hterm : ∀ j ∈ Finset.range (t + 1), β₁ ^ (t - j) * g j = β₁ ^ t := fun j hj => by
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [g]; rw [← pow_add, show t - j + j = t by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  have hv_sum : ∑ j ∈ Finset.range (t + 1), β₂ ^ (t - j) * g j ^ 2 =
      ((t : ℝ) + 1) * (β₁ ^ t) ^ 2 := by
    have hterm : ∀ j ∈ Finset.range (t + 1), β₂ ^ (t - j) * g j ^ 2 = (β₁ ^ t) ^ 2 := fun j hj => by
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [g]; rw [heq, ← pow_mul, ← pow_mul, ← pow_add,
        show 2 * (t - j) + j * 2 = 2 * t by omega, mul_comm 2 t, pow_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl
  have hm_eq : mHat = (1 - β₁) * ((t : ℝ) + 1) * β₁ ^ t / (1 - β₁ ^ (t + 1)) := by
    dsimp only [mHat]; rw [emaM_eq_sum]; simp only [Nat.add_sub_cancel, hm_sum]; ring
  have hv_eq : vHat = (1 - β₂) * ((t : ℝ) + 1) * (β₁ ^ t) ^ 2 / (1 - β₂ ^ (t + 1)) := by
    dsimp only [vHat]; rw [emaV_eq_sum]; simp only [Nat.add_sub_cancel, hv_sum]; ring
  have hv_pos : 0 < vHat := by rw [hv_eq]; positivity
  have hratio : mHat ^ 2 / vHat =
      ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2) *
        ((t : ℝ) + 1) := by
    rw [hm_eq, hv_eq]
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have hp : β₁ ^ t ≠ 0 := pow_ne_zero t hβ₁0.ne'
    have h12 : 1 - β₂ ≠ 0 := by linarith
    field_simp [hd1.ne', hd2.ne', ht1, hp, h12]
  have hfac : 1 ≤ (1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hd1)]
    have hpow : β₂ ^ (t + 1) = (β₁ ^ (t + 1)) ^ 2 := by rw [heq, ← pow_mul, mul_comm, pow_mul]
    rw [hpow]; nlinarith [pow_pos hβ₁0 (t + 1), hd1]
  have hcoef : (1 - β₁) ^ 2 / (1 - β₂) = (1 - β₁) / (1 + β₁) := by
    rw [heq]; have : 1 + β₁ ≠ 0 := by linarith; have : 1 - β₁ ≠ 0 := by linarith
    field_simp; ring
  refine ⟨fun j => ⟨pow_pos hβ₁0 j, pow_le_one₀ hβ₁0.le hβ₁1.le⟩, hv_pos, ?_⟩
  rw [hratio, hcoef]
  have hc_nn : 0 ≤ (1 - β₁) / (1 + β₁) := by positivity
  calc ((1 - β₁) / (1 + β₁)) * ((t : ℝ) + 1)
      = ((1 - β₁) / (1 + β₁)) * 1 * ((t : ℝ) + 1) := by ring
    _ ≤ ((1 - β₁) / (1 + β₁)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2) * ((t : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hc_nn) (by positivity)

/-- **Super-critical Regime (`β₁² > β₂`)**: single impulse `g_0 = 1, g_{j>0} = 0` drives
exponential divergence `m̂_{t+1}² / v̂_{t+1} ≥ ((1 - β₁)² / (1 - β₂)) * (β₁² / β₂)^t → +∞`. -/
theorem bcAdamW_ratio_gt_exp_div {β₁ β₂ : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hgt : β₂ < β₁ ^ 2) (t : ℕ) :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    let mHat := emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))
    let vHat := emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1))
    (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧ 0 < vHat ∧
      ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ t ≤ mHat ^ 2 / vHat := by
  intro g mHat vHat
  have hd1 : 0 < 1 - β₁ ^ (t + 1) := one_sub_pow_succ_pos hβ₁0.le hβ₁1 t
  have hd2 : 0 < 1 - β₂ ^ (t + 1) := one_sub_pow_succ_pos hβ₂0.le hβ₂1 t
  have hm_sum : ∑ j ∈ Finset.range (t + 1), β₁ ^ (t - j) * g j = β₁ ^ t := by
    rw [Finset.sum_eq_single 0]
    · simp [g]
    · intro j _ hj; simp [g, hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h0
  have hv_sum : ∑ j ∈ Finset.range (t + 1), β₂ ^ (t - j) * g j ^ 2 = β₂ ^ t := by
    rw [Finset.sum_eq_single 0]
    · simp [g]
    · intro j _ hj; simp [g, hj]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h0
  have hm_eq : mHat = (1 - β₁) * β₁ ^ t / (1 - β₁ ^ (t + 1)) := by
    dsimp only [mHat]; rw [emaM_eq_sum]; simp only [Nat.add_sub_cancel, hm_sum]
  have hv_eq : vHat = (1 - β₂) * β₂ ^ t / (1 - β₂ ^ (t + 1)) := by
    dsimp only [vHat]; rw [emaV_eq_sum]; simp only [Nat.add_sub_cancel, hv_sum]
  have hv_pos : 0 < vHat := by rw [hv_eq]; positivity
  have hratio : mHat ^ 2 / vHat =
      ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2) *
        (β₁ ^ 2 / β₂) ^ t := by
    rw [hm_eq, hv_eq, div_pow, mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
    have h12 : 1 - β₂ ≠ 0 := by linarith
    have hp2 : β₂ ^ t ≠ 0 := pow_ne_zero t hβ₂0.ne'
    field_simp [hd1.ne', hd2.ne', h12, hp2]
  have hfac : 1 ≤ (1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hd1)]
    have hβ₂_le_β₁ : β₂ ≤ β₁ := by nlinarith
    have hpow : β₂ ^ (t + 1) ≤ β₁ ^ (t + 1) := pow_le_pow_left₀ hβ₂0.le hβ₂_le_β₁ (t + 1)
    have hle1 : 1 - β₁ ^ (t + 1) ≤ 1 := by linarith [pow_pos hβ₁0 (t + 1)]
    nlinarith
  refine ⟨fun j => by dsimp only [g]; split_ifs <;> norm_num, hv_pos, ?_⟩
  rw [hratio]
  have hc_nn : 0 ≤ (1 - β₁) ^ 2 / (1 - β₂) := div_nonneg (sq_nonneg _) (by linarith)
  calc ((1 - β₁) ^ 2 / (1 - β₂)) * (β₁ ^ 2 / β₂) ^ t
      = ((1 - β₁) ^ 2 / (1 - β₂)) * 1 * (β₁ ^ 2 / β₂) ^ t := by ring
    _ ≤ ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2) *
          (β₁ ^ 2 / β₂) ^ t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hc_nn) (by positivity)

/-- **Sharpness of `1 / (1 - β₂)` Scaling**: trailing unit impulse `g_t = 1, g_{j<t} = 0` yields
exact ratio `((1 - β₁)² / (1 - β₂)) * ((1 - β₂^{t+1}) / (1 - β₁^{t+1})²) → (1 - β₁)² / (1 - β₂)`. -/
theorem bcAdamW_ratio_sub_sharp_impulse {β₁ β₂ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    let r : ℕ → ℝ := fun t =>
      let g : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ g (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ g (t + 1) / (1 - β₂ ^ (t + 1)))
    (∀ t, r t = ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2)) ∧
      Tendsto r atTop (𝓝 ((1 - β₁) ^ 2 / (1 - β₂))) := by
  intro r
  have heq : ∀ t, r t =
      ((1 - β₁) ^ 2 / (1 - β₂)) * ((1 - β₂ ^ (t + 1)) / (1 - β₁ ^ (t + 1)) ^ 2) := fun t => by
    have hd1 : (1 - β₁ ^ (t + 1)) ≠ 0 := (one_sub_pow_succ_pos hβ₁0 hβ₁1 t).ne'
    have hd2 : (1 - β₂ ^ (t + 1)) ≠ 0 := (one_sub_pow_succ_pos hβ₂0 hβ₂1 t).ne'
    have h1β₁ : 1 - β₁ ≠ 0 := by linarith
    have h1β₂ : 1 - β₂ ≠ 0 := by linarith
    dsimp only [r]
    rw [emaM_eq_sum, emaV_eq_sum]
    have hm_s : ∑ j ∈ Finset.range (t + 1), β₁ ^ (t + 1 - 1 - j) * (if j = t then (1 : ℝ) else 0) =
        1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro j _ hjt; simp [hjt]
      · intro ht; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) ht
    have hv_s : ∑ j ∈ Finset.range (t + 1),
        β₂ ^ (t + 1 - 1 - j) * (if j = t then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro j _ hjt; simp [hjt]
      · intro ht; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) ht
    rw [hm_s, hv_s, mul_one, mul_one]
    field_simp [hd1, hd2, h1β₁, h1β₂]
  refine ⟨heq, ?_⟩
  simp_rw [heq]
  have hp1 : Tendsto (fun t : ℕ => β₁ ^ (t + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁0 hβ₁1).comp (tendsto_add_atTop_nat 1)
  have hp2 : Tendsto (fun t : ℕ => β₂ ^ (t + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0 hβ₂1).comp (tendsto_add_atTop_nat 1)
  have hnum : Tendsto (fun t : ℕ => 1 - β₂ ^ (t + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hp2
  have hden : Tendsto (fun t : ℕ => (1 - β₁ ^ (t + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hp1).pow 2
  simpa using tendsto_const_nhds.mul (hnum.div hden one_ne_zero)

/-! ### 2. Sharp `M(κ, Gs, εa)` Envelope & Pathwise Unequal-`β` Box Invariance -/

/-- Exact sharp maximum of `|m| / (u + εa)` over `u ≥ 0, |m| ≤ Gs, |m| ≤ κ u` (`κ ≥ 1`). -/
lemma ratio_shrink_le {κ Gs εa u m : ℝ} (hκ : 1 ≤ κ) (hGs : 0 ≤ Gs) (hεa : 0 < εa)
    (hu : 0 ≤ u) (hmG : |m| ≤ Gs) (hmu : |m| ≤ κ * u) :
    |m| / (u + εa) ≤ κ * Gs / (Gs + κ * εa) := by
  have hd1 : 0 < u + εa := by linarith
  have hd2 : 0 < Gs + κ * εa := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  rcases le_total (κ * u) Gs with hle | hge
  · calc |m| * (Gs + κ * εa)
        ≤ (κ * u) * (Gs + κ * εa) := mul_le_mul_of_nonneg_right hmu hd2.le
      _ = κ * Gs * u + κ * (κ * u) * εa := by ring
      _ ≤ κ * Gs * u + κ * Gs * εa := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by linarith)) hεa.le
          linarith
      _ = κ * Gs * (u + εa) := by ring
  · calc |m| * (Gs + κ * εa)
        ≤ Gs * (Gs + κ * εa) := mul_le_mul_of_nonneg_right hmG hd2.le
      _ ≤ Gs * (κ * u + κ * εa) :=
          mul_le_mul_of_nonneg_left (by linarith) hGs
      _ = κ * Gs * (u + εa) := by ring

/-- **Pathwise Unequal-`β` (`β₁² < β₂`) Stochastic Box Invariance**:
For ALL `0 ≤ β₁ < 1, 0 ≤ β₂ < 1` with `β₁² < β₂`, `κ = √(bcRatioSup β₁ β₂)`,
`κ Gs / (λ (Gs + κ εa)) ≤ R`, and `0 < η ≤ 1 / λ`, every sample path stays in `[-R, R]^d`
forever with zero `Ecap` hypothesis (recovering `O64` verbatim at `β₁ = β₂`, `κ = 1`). -/
theorem bcAdamWStoch_unequal_beta_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa Gs R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hGs : 0 ≤ Gs)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
    (hg_bd : ∀ t w j, (∀ i, |w i| ≤ R) → ∀ i, |gSt t w j i| ≤ Gs)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i,
      |(tr t).w i| ≤ R ∧
      |bcMHat β₁ tr t i| ≤ Gs ∧
      0 ≤ bcVHat β₂ tr t i ∧ bcVHat β₂ tr t i ≤ Gs ^ 2 := by
  intro tr t
  have hβ₂0 : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hsq
  set κ := Real.sqrt (bcRatioSup β₁ β₂)
  have hκ_ge1 : 1 ≤ κ := by
    have h1 := one_le_bcRatioSup hβ₁0 hβ₁1 hβ₂1 hsq
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (bcRatioSup β₁ β₂) := Real.sqrt_le_sqrt h1
  induction t with
  | zero =>
    intro _ i; simp [tr, bcAdamWStochTraj, bcMHat, bcVHat, hw₀ i, hGs]
  | succ s ih =>
    intro hsT_le i
    have hsT : s < T := by omega
    have hws_R : ∀ k, |(tr s).w k| ≤ R := fun k => (ih (by omega) k).1
    have h1β₁ : 0 ≤ 1 - β₁ := by linarith
    have h1β₂ : 0 ≤ 1 - β₂ := by linarith
    have hd1 : 0 < 1 - β₁ ^ (s + 1) := one_sub_pow_succ_pos hβ₁0 hβ₁1 s
    have hd2 : 0 < 1 - β₂ ^ (s + 1) := one_sub_pow_succ_pos hβ₂0.le hβ₂1 s
    have hmv_bd : ∀ k,
        |bcMHat β₁ tr (s + 1) k| ≤ Gs ∧
        0 ≤ bcVHat β₂ tr (s + 1) k ∧ bcVHat β₂ tr (s + 1) k ≤ Gs ^ 2 := fun k => by
      have hg_k : |gSt s (tr s).w (ω ⟨s, hsT⟩) k| ≤ Gs := hg_bd s (tr s).w (ω ⟨s, hsT⟩) hws_R k
      have hm_prev : |(tr s).m k| ≤ (1 - β₁ ^ s) * Gs := by
        cases s with
        | zero => simp [tr, bcAdamWStochTraj]
        | succ n =>
          have hdn := one_sub_pow_succ_pos hβ₁0 hβ₁1 n
          have h := (ih (by omega) k).2.1
          simp only [bcMHat, abs_div, abs_of_pos hdn] at h
          exact ((div_le_iff₀ hdn).mp h).trans_eq (mul_comm _ _)
      have hv_prev : 0 ≤ (tr s).v k ∧ (tr s).v k ≤ (1 - β₂ ^ s) * Gs ^ 2 := by
        cases s with
        | zero => simp [tr, bcAdamWStochTraj]
        | succ n =>
          have hdn := one_sub_pow_succ_pos hβ₂0.le hβ₂1 n
          have h0 := (ih (by omega) k).2.2.1
          have h1 := (ih (by omega) k).2.2.2
          simp only [bcVHat] at h0 h1
          exact ⟨by have := mul_nonneg h0 hdn.le; rwa [div_mul_cancel₀ _ hdn.ne'] at this,
                 ((div_le_iff₀ hdn).mp h1).trans_eq (mul_comm _ _)⟩
      have hst : tr (s + 1) =
          bcAdamWStepAt β₁ β₂ η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      have hm_next : |(tr (s + 1)).m k| ≤ (1 - β₁ ^ (s + 1)) * Gs := by
        rw [hst]; dsimp only [bcAdamWStepAt]
        calc |β₁ * (tr s).m k + (1 - β₁) * gSt s (tr s).w (ω ⟨s, hsT⟩) k|
            ≤ β₁ * |(tr s).m k| + (1 - β₁) * |gSt s (tr s).w (ω ⟨s, hsT⟩) k| := by
              have := abs_add_le (β₁ * (tr s).m k) ((1 - β₁) * gSt s (tr s).w (ω ⟨s, hsT⟩) k)
              rwa [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg h1β₁] at this
          _ ≤ β₁ * ((1 - β₁ ^ s) * Gs) + (1 - β₁) * Gs :=
              add_le_add (mul_le_mul_of_nonneg_left hm_prev hβ₁0)
                (mul_le_mul_of_nonneg_left hg_k h1β₁)
          _ = (1 - β₁ ^ (s + 1)) * Gs := by rw [pow_succ]; ring
      have hv_next : 0 ≤ (tr (s + 1)).v k ∧ (tr (s + 1)).v k ≤ (1 - β₂ ^ (s + 1)) * Gs ^ 2 := by
        rw [hst]; dsimp only [bcAdamWStepAt]
        have hgsq : gSt s (tr s).w (ω ⟨s, hsT⟩) k ^ 2 ≤ Gs ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg_k 2
        exact ⟨add_nonneg (mul_nonneg hβ₂0.le hv_prev.1) (mul_nonneg h1β₂ (sq_nonneg _)), by
          calc β₂ * (tr s).v k + (1 - β₂) * gSt s (tr s).w (ω ⟨s, hsT⟩) k ^ 2
              ≤ β₂ * ((1 - β₂ ^ s) * Gs ^ 2) + (1 - β₂) * Gs ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hv_prev.2 hβ₂0.le)
                  (mul_le_mul_of_nonneg_left hgsq h1β₂)
            _ = (1 - β₂ ^ (s + 1)) * Gs ^ 2 := by rw [pow_succ]; ring⟩
      refine ⟨?_, div_nonneg hv_next.1 hd2.le,
        (div_le_iff₀ hd2).mpr (hv_next.2.trans_eq (mul_comm _ _))⟩
      simp only [bcMHat, abs_div, abs_of_pos hd1]
      exact (div_le_iff₀ hd1).mpr (hm_next.trans_eq (mul_comm _ _))
    have hrat := bcAdamWStoch_beta_sq_lt_ratio_bound (η := η) (lam := lam) (εa := εa)
      hβ₁0 hβ₁1 hβ₂1 hsq gSt w₀ ω (s + 1) hsT_le i
    have hm_le_κv : |bcMHat β₁ tr (s + 1) i| ≤ κ * Real.sqrt (bcVHat β₂ tr (s + 1) i) := by
      have hr_nn : 0 ≤ bcRatioSup β₁ β₂ := le_trans zero_le_one (one_le_bcRatioSup hβ₁0 hβ₁1 hβ₂1 hsq)
      have hsq_rhs : (κ * Real.sqrt (bcVHat β₂ tr (s + 1) i)) ^ 2 =
          bcRatioSup β₁ β₂ * bcVHat β₂ tr (s + 1) i := by
        rw [mul_pow, Real.sq_sqrt hr_nn, Real.sq_sqrt hrat.1]
      have hsqrt := Real.sqrt_le_sqrt (hrat.2.trans_eq hsq_rhs.symm)
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsqrt
      exact hsqrt
    have hstep_bd : |bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa)| ≤
        κ * Gs / (Gs + κ * εa) := by
      have hden_v : 0 < Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa :=
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hεa
      rw [abs_div, abs_of_pos hden_v]
      exact ratio_shrink_le hκ_ge1 hGs hεa (Real.sqrt_nonneg _) (hmv_bd i).1 hm_le_κv
    have hGs_R : κ * Gs / (Gs + κ * εa) ≤ lam * R := by
      have h := mul_le_mul_of_nonneg_left hR_gs hlam.le
      have heq : lam * (κ * Gs / (lam * (Gs + κ * εa))) = κ * Gs / (Gs + κ * εa) := by
        field_simp [hlam.ne']
      linarith
    have hw_next : |(tr (s + 1)).w i| ≤ R := by
      have hst : tr (s + 1) =
          bcAdamWStepAt β₁ β₂ η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      have hwi : (tr (s + 1)).w i = (1 - η * lam) * (tr s).w i -
          η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa)) := by
        simp [hst, bcAdamWStepAt, bcMHat, bcVHat]
      rw [hwi]
      calc |(1 - η * lam) * (tr s).w i -
              η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa))|
          ≤ |(1 - η * lam) * (tr s).w i| +
              |η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa))| :=
            abs_sub _ _
        _ = (1 - η * lam) * |(tr s).w i| +
              η * |bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hη0]
        _ ≤ (1 - η * lam) * R + η * (lam * R) :=
            add_le_add (mul_le_mul_of_nonneg_left (hws_R i) (by linarith))
              (mul_le_mul_of_nonneg_left (hstep_bd.trans hGs_R) hη0.le)
        _ = R := by ring
    exact ⟨hw_next, (hmv_bd i).1, (hmv_bd i).2.1, (hmv_bd i).2.2⟩

/-! ### 3. Unequal-`(β₁, β₂)` Stochastic Last-Iterate Variance–Bias Decomposition (`expProd`) -/

set_option maxHeartbeats 1200000 in
/-- **Unequal-`(β₁, β₂)` Stochastic Kingma–Ba Bias-Corrected `AdamW` Last-Iterate Rate**:
For ALL `d, T : ℕ`, ALL `0 ≤ β₁ < 1, 0 ≤ β₂ < 1` with `β₁² < β₂` (incl. `(0.9, 0.999)`!),
`lam > 0, εa > 0, 0 < η ≤ 1 / lam`, sharp box invariance `κ Gs / (λ (Gs + κ εa)) ≤ R < 1 / λ`,
and conditionally-unbiased variance-`σ²` noise on `O61.expProd`:
1. Exact finite-horizon recursion & unrolled sum with `Bnoise(k) = 0` identically at `σ = 0`;
2. Tail bound cleanly decoupling the `(1 - β₁) σ²` first-moment floor from the
   `(1 - β₂) (Gs + G)² σ² + σ⁴` second-moment floor! -/
theorem bcAdamWStoch_unequal_beta_last_iterate_rate {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∑ j : Ω, p j = 1)
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {ξ : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ}
    {β₁ β₂ lam εa G Gs Lg μ ΦStar σ R η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa)
    (hG : 0 ≤ G) (hGs : 0 ≤ Gs) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hR_nn : 0 ≤ R) (hR_lt : R < 1 / lam)
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * Gs /
      (lam * (Gs + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R)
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
    let Am := 2 * rm / (1 - β₁)
    let Av := 2 * rv / (1 - β₂)
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               96 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let ρ := max (1 - η * μ * cpsi / 2) (max (1 - (1 - β₁) / 2) (1 - (1 - β₂) / 2))
    let gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun t w j => g w + ξ t w j
    let tr : (Fin T → Ω) → ℕ → AdamWState d := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀
    let errM : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcMHat β₁ (tr ω) (n + 1) - g (tr ω n).w
    let errV : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 => bcVHat β₂ (tr ω) (n + 1) - vecSq (g (tr ω n).w)
    let qPrev : (Fin T → Ω) → ℕ → Fin d → ℝ := fun ω t => match t with
      | 0 => 0
      | n + 1 =>
        if h : n < T then bcAdamWExecDirAt β₁ β₂ lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, h⟩))
        else 0
    let F : (Fin T → Ω) → ℕ → ℝ := fun ω t =>
      (adamwObj L lam εa (tr ω t).w - ΦStar) +
      Am * vecNormSq (errM ω t) + Av * vecNormSq (errV ω t) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω t)
    let Bnoise : ℕ → ℝ := fun s =>
      (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 +
      (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
        (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    0 < ρ ∧ ρ < 1 ∧
    (∀ ω, ∀ t ≤ T, ∀ i, |(tr ω t).w i| ≤ R) ∧
    (∀ s < T, expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s) ∧
    (∀ s ≤ T, expProd p (fun ω => F ω s) ≤
      ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) +
      ∑ k ∈ Finset.range s, ρ ^ (s - 1 - k) * Bnoise k) ∧
    (∀ t₀ ≤ T, β₁ ^ (t₀ + 1) ≤ 1 / 2 → β₂ ^ (t₀ + 1) ≤ 1 / 2 →
      η * μ * cpsi ≤ min (1 - β₁) (1 - β₂) →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
  intro LPhi Bpsi Gmax cpsi cs Kδ rm rv Am Av Cq ρ gSt tr errM errV qPrev F Bnoise
    hη_smooth hη_ema hη_pl
  have hβ₂0 : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hsq
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1β₂ : 0 < 1 - β₂ := by linarith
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
  have hρ_ge_half : (1 / 2 : ℝ) ≤ ρ :=
    le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt1 : ρ < 1 :=
    max_lt (by linarith [mul_pos (mul_pos hη_pos hμ) hcpsi_pos])
      (max_lt (by linarith) (by linarith))
  have hbox : ∀ ω, ∀ t ≤ T, ∀ i,
      |(tr ω t).w i| ≤ R ∧
      |bcMHat β₁ (tr ω) t i| ≤ Gs ∧
      0 ≤ bcVHat β₂ (tr ω) t i ∧ bcVHat β₂ (tr ω) t i ≤ Gs ^ 2 :=
    fun ω => bcAdamWStoch_unequal_beta_box_invariant hβ₁0 hβ₁1 hβ₂1 hsq hlam hεa hGs
      hη_pos hη_lam hw₀ hR_gs (fun t w j hw i => hgs_bound t w j hw i) ω
  have hstep_exp : ∀ s < T,
      expProd p (fun ω => F ω (s + 1)) ≤ ρ * expProd p (fun ω => F ω s) + Bnoise s := by
    intro s hsT
    set γ₁ := bcGamma β₁ s
    set γ₂ := bcGamma β₂ s
    obtain ⟨hγ₁0, hγ₁β⟩ := bcGamma_bounds hβ₁0 hβ₁1 s
    obtain ⟨hγ₂0, hγ₂β⟩ := bcGamma_bounds hβ₂0.le hβ₂1 s
    have h1γ₁_nn : 0 ≤ 1 - γ₁ := by linarith
    have h1γ₂_nn : 0 ≤ 1 - γ₂ := by linarith
    have hPhi_pt : ∀ ω : Fin T → Ω,
        (adamwObj L lam εa (tr ω (s + 1)).w - ΦStar) + 2 * Cq * η ^ 3 * vecNormSq (qPrev ω (s + 1)) ≤
          ρ * (adamwObj L lam εa (tr ω s).w - ΦStar) +
          rm * vecNormSq (errM ω (s + 1)) + rv * vecNormSq (errV ω (s + 1)) := by
      intro ω
      set w := (tr ω s).w
      set w' := (tr ω (s + 1)).w
      set gt := g w
      set mHat := bcMHat β₁ (tr ω) (s + 1)
      set vHat := bcVHat β₂ (tr ω) (s + 1)
      set sDir : Fin d → ℝ := fun i => lam * w i + adamwShrink εa (gt i)
      set qDir : Fin d → ℝ := qPrev ω (s + 1)
      set δDir : Fin d → ℝ := fun i => mHat i / (Real.sqrt (vHat i) + εa) - adamwShrink εa (gt i)
      set gPhi : Fin d → ℝ := adamwObjGrad g lam εa w
      have hw_R : ∀ i, |w i| ≤ R := fun i => (hbox ω s hsT.le i).1
      have hw'_R : ∀ i, |w' i| ≤ R := fun i => (hbox ω (s + 1) (by omega) i).1
      have hv_nn : ∀ i, 0 ≤ vHat i := fun i => (hbox ω (s + 1) (by omega) i).2.2.1
      have hst : tr ω (s + 1) =
          bcAdamWStepAt β₁ β₂ η lam εa s (tr ω s) (gSt s w (ω ⟨s, hsT⟩)) := by
        simp only [tr, bcAdamWStochTraj, hsT, ↓reduceDIte, w]
      have hq_eq : qDir = bcAdamWExecDirAt β₁ β₂ lam εa s (tr ω s) (gSt s w (ω ⟨s, hsT⟩)) := by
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
        have hsq' := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq'; exact hsq'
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
              bcAdamWStepAt β₁ β₂ η lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, hnT⟩)) := by
            simp [tr, bcAdamWStochTraj, hnT]
          have hdiff : (tr ω n).w i - (tr ω (n + 1)).w i =
              η * bcAdamWExecDirAt β₁ β₂ lam εa n (tr ω n) (gSt n (tr ω n).w (ω ⟨n, hnT⟩)) i := by
            simp only [hst, bcAdamWStepAt, bcAdamWExecDirAt]; ring
          rw [hdiff]; ring
        rw [hd_sq] at hl; exact hl.trans_eq (by ring)
    have hrec_stoch : ∀ (ω : Fin T → Ω) (i : Fin d),
        errM ω (s + 1) i =
          γ₁ * (errM ω s i + ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w) i) +
            (1 - γ₁) * ξ s (tr ω s).w (ω ⟨s, hsT⟩) i ∧
        errV ω (s + 1) i =
          γ₂ * (errV ω s i + (vecSq (match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) -
              vecSq (g (tr ω s).w)) i) +
            (1 - γ₂) * (gSt s (tr ω s).w (ω ⟨s, hsT⟩) i ^ 2 - g (tr ω s).w i ^ 2) := by
      intro ω i
      have hst : tr ω (s + 1) =
          bcAdamWStepAt β₁ β₂ η lam εa s (tr ω s) (gSt s (tr ω s).w (ω ⟨s, hsT⟩)) := by
        simp [tr, bcAdamWStochTraj, hsT]
      cases s with
      | zero =>
        have hγ₁0_eq : γ₁ = 0 := bcGamma_zero β₁
        have hγ₂0_eq : γ₂ = 0 := bcGamma_zero β₂
        have hd1 : 1 - β₁ ≠ 0 := h1β₁.ne'
        have hd2 : 1 - β₂ ≠ 0 := h1β₂.ne'
        have hm0 : (tr ω 0).m i = 0 := rfl
        have hv0 : (tr ω 0).v i = 0 := rfl
        have hw0_eq : (tr ω 0).w = w₀ := rfl
        constructor
        · change bcMHat β₁ (tr ω) 1 i - g (tr ω 0).w i =
            γ₁ * (0 + (g w₀ - g (tr ω 0).w) i) + (1 - γ₁) * ξ 0 (tr ω 0).w (ω ⟨0, hsT⟩) i
          rw [hγ₁0_eq, hw0_eq]
          simp only [zero_mul, zero_add, sub_zero, one_mul, bcMHat, hst, bcAdamWStepAt,
            pow_one, gSt, Pi.add_apply, hm0, hw0_eq]
          field_simp [hd1]; ring
        · change bcVHat β₂ (tr ω) 1 i - vecSq (g (tr ω 0).w) i =
            γ₂ * (0 + (vecSq (g w₀) - vecSq (g (tr ω 0).w)) i) +
              (1 - γ₂) * (gSt 0 (tr ω 0).w (ω ⟨0, hsT⟩) i ^ 2 - g (tr ω 0).w i ^ 2)
          rw [hγ₂0_eq, hw0_eq]
          simp only [zero_mul, zero_add, sub_zero, one_mul, bcVHat, hst, bcAdamWStepAt,
            pow_one, vecSq, hv0, hw0_eq]
          field_simp [hd2]; ring
      | succ n =>
        have hm1 := (one_sub_pow_succ_pos hβ₁0 hβ₁1 n).ne'
        have hm2 := (one_sub_pow_succ_pos hβ₁0 hβ₁1 (n + 1)).ne'
        have hv1 := (one_sub_pow_succ_pos hβ₂0.le hβ₂1 n).ne'
        have hv2 := (one_sub_pow_succ_pos hβ₂0.le hβ₂1 (n + 1)).ne'
        have h1γ₁_eq : 1 - γ₁ = (1 - β₁) / (1 - β₁ ^ (n + 2)) := one_sub_bcGamma hβ₁0 hβ₁1 (n + 1)
        have h1γ₂_eq : 1 - γ₂ = (1 - β₂) / (1 - β₂ ^ (n + 2)) := one_sub_bcGamma hβ₂0.le hβ₂1 (n + 1)
        constructor
        · simp only [errM, Pi.sub_apply, bcMHat, hst, bcAdamWStepAt, gSt, Pi.add_apply]
          rw [h1γ₁_eq]; simp only [γ₁, bcGamma]; field_simp [hm1, hm2]; ring
        · simp only [errV, Pi.sub_apply, bcVHat, hst, bcAdamWStepAt, vecSq]
          rw [h1γ₂_eq]; simp only [γ₂, bcGamma]; field_simp [hv1, hv2]; ring
    have hm_exp : expProd p (fun ω => vecNormSq (errM ω (s + 1))) ≤
        β₁ * expProd p (fun ω => vecNormSq (errM ω s)) +
        (1 / (1 - β₁)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) +
        (1 - γ₁) ^ 2 * σ ^ 2 := by
      let aM : (Fin T → Ω) → Fin d → ℝ := fun ω =>
        errM ω s + ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w)
      have haM_ind : ∀ ω j, aM (Function.update ω ⟨s, hsT⟩ j) = aM ω := fun ω j => by
        funext i
        have hcur := bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT le_rfl ω j
        cases s with
        | zero => simp [aM, errM, tr, hcur]
        | succ n =>
          have hprev := bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT (Nat.le_succ n) ω j
          simp only [aM, errM, bcMHat, Pi.add_apply, Pi.sub_apply, tr, hcur, hprev]
      have hws_ind : ∀ ω j, (tr (Function.update ω ⟨s, hsT⟩ j) s).w = (tr ω s).w := fun ω j =>
        congrArg AdamWState.w (bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT le_rfl ω j)
      have hcross : expProd p (fun ω =>
          2 * γ₁ * (1 - γ₁) * vecDot (aM ω) (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) = 0 :=
        expProd_cond_eq_zero hp1 ⟨s, hsT⟩
          (fun ω j => 2 * γ₁ * (1 - γ₁) * vecDot (aM ω) (ξ s (tr ω s).w j))
          (fun ω j j' => by dsimp only; rw [haM_ind, hws_ind])
          (fun ω => by
            simp only [vecDot, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun i _ => ?_
            have : ∑ j : Ω, p j * (2 * γ₁ * (1 - γ₁) * (aM ω i * ξ s (tr ω s).w j i)) =
                (2 * γ₁ * (1 - γ₁) * aM ω i) * ∑ j : Ω, p j * ξ s (tr ω s).w j i := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [this, hξ_mean, mul_zero])
      have hvar_m : expProd p (fun ω => vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) ≤ σ ^ 2 :=
        expProd_cond_le hp0 hp1 ⟨s, hsT⟩ (fun ω j => vecNormSq (ξ s (tr ω s).w j))
          (fun ω j j' => by dsimp only; rw [hws_ind]) (fun ω => hξ_var s (tr ω s).w)
      have hexp_eq : expProd p (fun ω => vecNormSq (errM ω (s + 1))) =
          γ₁ ^ 2 * expProd p (fun ω => vecNormSq (aM ω)) +
          (1 - γ₁) ^ 2 * expProd p (fun ω => vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩))) := by
        have hpt : (fun ω : Fin T → Ω => vecNormSq (errM ω (s + 1))) =
            fun ω => γ₁ ^ 2 * vecNormSq (aM ω) +
              2 * γ₁ * (1 - γ₁) * vecDot (aM ω) (ξ s (tr ω s).w (ω ⟨s, hsT⟩)) +
              (1 - γ₁) ^ 2 * vecNormSq (ξ s (tr ω s).w (ω ⟨s, hsT⟩)) := by
          funext ω
          simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(hrec_stoch ω i).1]; dsimp only [aM, Pi.add_apply]; ring
        rw [hpt, expProd_add, expProd_add, expProd_mul_const, hcross, add_zero, expProd_mul_const]
      have hdet_bd : γ₁ ^ 2 * expProd p (fun ω => vecNormSq (aM ω)) ≤
          β₁ * expProd p (fun ω => vecNormSq (errM ω s)) +
          (1 / (1 - β₁)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) := by
        have h1 := expProd_mono hp0 fun ω => gamma_sq_add_le hγ₁0 hγ₁β hβ₁1 (errM ω s)
          ((match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - g (tr ω s).w)
        rw [expProd_mul_const, expProd_add, expProd_mul_const, expProd_mul_const] at h1
        have h2 := mul_le_mul_of_nonneg_left (expProd_mono hp0 hgl_pt)
          (show 0 ≤ 1 / (1 - β₁) by positivity)
        rw [expProd_mul_const] at h2
        linarith
      linarith [mul_le_mul_of_nonneg_left hvar_m (sq_nonneg (1 - γ₁))]
    have hv_exp : expProd p (fun ω => vecNormSq (errV ω (s + 1))) ≤
        β₂ * expProd p (fun ω => vecNormSq (errV ω s)) +
        (8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) +
        2 * (1 - γ₂) * σ ^ 4 + (1 - γ₂) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 := by
      let Δv : (Fin T → Ω) → Fin d → ℝ := fun ω =>
        vecSq (match s with | 0 => g w₀ | n + 1 => g (tr ω n).w) - vecSq (g (tr ω s).w)
      let aV : (Fin T → Ω) → Fin d → ℝ := fun ω => errV ω s + Δv ω
      let ζ : (Fin T → Ω) → Ω → Fin d → ℝ := fun ω j i =>
        gSt s (tr ω s).w j i ^ 2 - g (tr ω s).w i ^ 2
      have haV_ind : ∀ ω j, aV (Function.update ω ⟨s, hsT⟩ j) = aV ω := fun ω j => by
        funext i
        have hcur := bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT le_rfl ω j
        cases s with
        | zero => simp [aV, errV, Δv, tr, hcur]
        | succ n =>
          have hprev := bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT (Nat.le_succ n) ω j
          simp only [aV, errV, Δv, bcVHat, Pi.add_apply, Pi.sub_apply, vecSq, tr, hcur, hprev]
      have hws_ind : ∀ ω j, (tr (Function.update ω ⟨s, hsT⟩ j) s).w = (tr ω s).w := fun ω j =>
        congrArg AdamWState.w (bcAdamWStochTraj_indep_ge β₁ β₂ η lam εa gSt w₀ hsT le_rfl ω j)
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
          2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩))) ≤
          (γ₂ * (1 - γ₂) / 2) * expProd p (fun ω => vecNormSq (aV ω)) +
          2 * (1 - γ₂) * σ ^ 4 := by
        rw [expProd_cond_eq_sum hp1 ⟨s, hsT⟩
          (fun ω j => 2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω j))
          (fun ω j j' => by simp only [haV_ind, ζ, hws_ind])]
        have hpt_le : ∀ ω : Fin T → Ω,
            ∑ j : Ω, p j * (2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω j)) ≤
              (γ₂ * (1 - γ₂) / 2) * vecNormSq (aV ω) + 2 * (1 - γ₂) * σ ^ 4 := fun ω => by
          have hmean_ζ : ∀ i : Fin d, ∑ j : Ω, p j * ζ ω j i =
              ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := fun i => by
            calc ∑ j : Ω, p j * ((g (tr ω s).w i + ξ s (tr ω s).w j i) ^ 2 - g (tr ω s).w i ^ 2)
                = (2 * g (tr ω s).w i) * (∑ j : Ω, p j * ξ s (tr ω s).w j i) +
                  ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := by
                    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2 := by rw [hξ_mean, mul_zero, zero_add]
          have heq_sum : ∑ j : Ω, p j * (2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω j)) =
              ∑ i : Fin d, 2 * γ₂ * (1 - γ₂) * aV ω i * (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) := by
            simp only [vecDot, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : ∑ x : Ω, p x * (2 * γ₂ * (1 - γ₂) * (aV ω i * ζ ω x i)) =
                2 * γ₂ * (1 - γ₂) * aV ω i * ∑ x : Ω, p x * ζ ω x i := by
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
            exact hsq_sum_le.trans
              ((pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hnn_i i) hsum_le 2).trans_eq (by ring))
          have hyoung_sum : ∑ i : Fin d, 2 * γ₂ * (1 - γ₂) * aV ω i *
              (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ≤
              (γ₂ * (1 - γ₂) / 2) * vecNormSq (aV ω) +
              2 * γ₂ * (1 - γ₂) * ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 := by
            simp only [vecNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.mul_sum]
            set m := ∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2
            have hsq' : 0 ≤ γ₂ * (1 - γ₂) * (aV ω i - 2 * m) ^ 2 :=
              mul_nonneg (mul_nonneg hγ₂0 h1γ₂_nn) (sq_nonneg _)
            have hexp : γ₂ * (1 - γ₂) * (aV ω i - 2 * m) ^ 2 =
                γ₂ * (1 - γ₂) * aV ω i ^ 2 - 4 * γ₂ * (1 - γ₂) * aV ω i * m +
                4 * γ₂ * (1 - γ₂) * m ^ 2 := by ring
            linarith only [hsq', hexp]
          have hγ_le1 : 2 * γ₂ * (1 - γ₂) ≤ 2 * (1 - γ₂) := by nlinarith only [hγ₂β, hβ₂1, h1γ₂_nn]
          have hnn_sm : 0 ≤ ∑ i : Fin d, (∑ j : Ω, p j * ξ s (tr ω s).w j i ^ 2) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith only [hyoung_sum, hsq_mean, hγ_le1, hnn_sm, hγ₂0, h1γ₂_nn]
        calc expProd p (fun ω => ∑ j : Ω, p j * (2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω j)))
            ≤ expProd p (fun ω => (γ₂ * (1 - γ₂) / 2) * vecNormSq (aV ω) + 2 * (1 - γ₂) * σ ^ 4) :=
              expProd_mono hp0 hpt_le
          _ = (γ₂ * (1 - γ₂) / 2) * expProd p (fun ω => vecNormSq (aV ω)) +
                2 * (1 - γ₂) * σ ^ 4 := by
              rw [expProd_add, expProd_mul_const, expProd_const hp1]
      have hexp_eq : expProd p (fun ω => vecNormSq (errV ω (s + 1))) =
          γ₂ ^ 2 * expProd p (fun ω => vecNormSq (aV ω)) +
          expProd p (fun ω => 2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩))) +
          (1 - γ₂) ^ 2 * expProd p (fun ω => vecNormSq (ζ ω (ω ⟨s, hsT⟩))) := by
        have hpt : (fun ω : Fin T → Ω => vecNormSq (errV ω (s + 1))) =
            fun ω => γ₂ ^ 2 * vecNormSq (aV ω) +
              2 * γ₂ * (1 - γ₂) * vecDot (aV ω) (ζ ω (ω ⟨s, hsT⟩)) +
              (1 - γ₂) ^ 2 * vecNormSq (ζ ω (ω ⟨s, hsT⟩)) := by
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
              |g (tr ω n).w i + g (tr ω (n + 1)).w i| ^ 2 *
                (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 by rw [sq_abs]; ring]
            calc |g (tr ω n).w i + g (tr ω (n + 1)).w i| ^ 2 *
                    (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2
                ≤ (2 * G) ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsum 2) (sq_nonneg _)
              _ = 4 * G ^ 2 * (g (tr ω n).w i - g (tr ω (n + 1)).w i) ^ 2 := by ring
        exact hsq_lip.trans ((mul_le_mul_of_nonneg_left (hgl_pt ω) (by positivity)).trans_eq (by ring))
      have hdet_v : (γ₂ * (1 + γ₂) / 2) * expProd p (fun ω => vecNormSq (aV ω)) ≤
          β₂ * expProd p (fun ω => vecNormSq (errV ω s)) +
          (8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2 * expProd p (fun ω => vecNormSq (qPrev ω s)) := by
        have h1 := expProd_mono hp0 fun ω => gamma_half_add_le hγ₂0 hγ₂β hβ₂1 (errV ω s) (Δv ω)
        rw [expProd_mul_const, expProd_add, expProd_mul_const, expProd_mul_const] at h1
        have h2 := mul_le_mul_of_nonneg_left (expProd_mono hp0 hΔv_bd)
          (show 0 ≤ 2 / (1 - β₂) by positivity)
        rw [expProd_mul_const,
          show (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 *
              expProd p (fun ω => vecNormSq (qPrev ω s))) =
            (8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2 *
              expProd p (fun ω => vecNormSq (qPrev ω s)) by ring] at h2
        linarith only [h1, h2]
      have hcoef_eq : γ₂ ^ 2 + γ₂ * (1 - γ₂) / 2 = γ₂ * (1 + γ₂) / 2 := by ring
      linarith [mul_le_mul_of_nonneg_left hvar_ζ (sq_nonneg (1 - γ₂)),
        congrArg (· * expProd p (fun ω => vecNormSq (aV ω))) hcoef_eq]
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
    have hscale_beta : ∀ (b r : ℝ), 0 ≤ b → b < 1 → 0 ≤ r → 1 - (1 - b) / 2 ≤ ρ →
        ((2 * r / (1 - b)) + r) * b ≤ ρ * (2 * r / (1 - b)) := fun b r hb0 hb1 hr hle => by
      have h1b : 1 - b ≠ 0 := by linarith
      have h1 : ((2 * r / (1 - b)) + r) * b = (b + b * (1 - b) / 2) * (2 * r / (1 - b)) := by
        field_simp [h1b]
      have h2 : b + b * (1 - b) / 2 ≤ 1 - (1 - b) / 2 := by nlinarith only [hb0, hb1]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (h2.trans hle) (div_nonneg (by linarith) (by linarith))
    have hAm_rm : (Am + rm) * β₁ ≤ ρ * Am :=
      hscale_beta β₁ rm hβ₁0 hβ₁1 hrm_pos.le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hAv_rv : (Av + rv) * β₂ ≤ ρ * Av :=
      hscale_beta β₂ rv hβ₂0.le hβ₂1 hrv_pos.le (le_trans (le_max_right _ _) (le_max_right _ _))
    have hCq_bd :
        (Am + rm) * ((1 / (1 - β₁)) * Lg ^ 2 * η ^ 2) +
        (Av + rv) * ((8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2) ≤
        ρ * (2 * Cq * η ^ 3) := by
      have hhi : ∀ (b r : ℝ), 0 ≤ b → b < 1 → 0 ≤ r → 2 * r / (1 - b) + r ≤ 3 * r / (1 - b) :=
        fun b r hb0 hb1 hr => by
          have h1b : 0 < 1 - b := by linarith
          rw [div_add' _ _ _ h1b.ne']
          refine div_le_div_of_nonneg_right ?_ h1b.le
          nlinarith only [hb0, hr]
      have hAm_hi : Am + rm ≤ 3 * rm / (1 - β₁) := hhi β₁ rm hβ₁0 hβ₁1 hrm_pos.le
      have hAv_hi : Av + rv ≤ 3 * rv / (1 - β₂) := hhi β₂ rv hβ₂0.le hβ₂1 hrv_pos.le
      have h1 : (Am + rm) * ((1 / (1 - β₁)) * Lg ^ 2 * η ^ 2) +
          (Av + rv) * ((8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2) ≤
          (3 * rm / (1 - β₁)) * ((1 / (1 - β₁)) * Lg ^ 2 * η ^ 2) +
          (3 * rv / (1 - β₂)) * ((8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hAm_hi (by positivity))
          (mul_le_mul_of_nonneg_right hAv_hi (by positivity))
      have halg : ∀ (a b1 b2 c d e : ℝ), c ≠ 0 → b1 ≠ 0 → b2 ≠ 0 →
          (3 * (4 * a * d / c ^ 2) / b1) * ((1 / b1) * e ^ 2 * a ^ 2) +
          (3 * (4 * a * d / c ^ 4) / b2) * ((8 * G ^ 2 / b2) * e ^ 2 * a ^ 2) =
          ((12 * d / (c ^ 2 * b1 ^ 2) + 96 * G ^ 2 * d / (c ^ 4 * b2 ^ 2)) * e ^ 2) * a ^ 3 :=
        fun a b1 b2 c d e hc hb1 hb2 => by field_simp [hc, hb1, hb2]; ring
      have heq : (3 * rm / (1 - β₁)) * ((1 / (1 - β₁)) * Lg ^ 2 * η ^ 2) +
          (3 * rv / (1 - β₂)) * ((8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2) = Cq * η ^ 3 :=
        halg η (1 - β₁) (1 - β₂) εa Kδ Lg hεa.ne' h1β₁.ne' h1β₂.ne'
      have h2 : Cq * η ^ 3 ≤ ρ * (2 * Cq * η ^ 3) := by
        have h := mul_le_mul_of_nonneg_right hρ_ge_half (show 0 ≤ 2 * Cq * η ^ 3 by positivity)
        linarith only [h]
      linarith only [h1, heq, h2]
    have hm_mul : (Am + rm) * Em1 ≤
        (Am + rm) * β₁ * Em0 + (Am + rm) * ((1 / (1 - β₁)) * Lg ^ 2 * η ^ 2) * Eq0 +
        (Am + rm) * (1 - γ₁) ^ 2 * σ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hm_exp (show 0 ≤ Am + rm by positivity)
      linarith only [h]
    have hv_mul : (Av + rv) * Ev1 ≤
        (Av + rv) * β₂ * Ev0 + (Av + rv) * ((8 * G ^ 2 / (1 - β₂)) * Lg ^ 2 * η ^ 2) * Eq0 +
        (Av + rv) * (2 * (1 - γ₂) * σ ^ 4 + (1 - γ₂) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := by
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
    have hBn : Bnoise s = (Am + rm) * (1 - γ₁) ^ 2 * σ ^ 2 +
        (Av + rv) * (2 * (1 - γ₂) * σ ^ 4 + (1 - γ₂) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := rfl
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
  have htail : ∀ t₀ ≤ T, β₁ ^ (t₀ + 1) ≤ 1 / 2 → β₂ ^ (t₀ + 1) ≤ 1 / 2 →
      η * μ * cpsi ≤ min (1 - β₁) (1 - β₂) →
      expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        ρ ^ (T - t₀) * expProd p (fun ω => F ω t₀) +
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4) := by
    intro t₀ ht₀ hβ₁_half hβ₂_half hη_tail
    set Nfl := η * ((48 * Kδ / εa ^ 2) * (1 - β₁) * σ ^ 2 +
      (48 * Kδ / εa ^ 4) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4))
    have hNfl_nn : 0 ≤ Nfl := by positivity
    have hB_le : ∀ s, t₀ ≤ s → Bnoise s ≤ Nfl := fun s hts => by
      have hp1_le : β₁ ^ (s + 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one hβ₁0 hβ₁1.le (Nat.add_le_add_right hts 1)).trans hβ₁_half
      have hp2_le : β₂ ^ (s + 1) ≤ 1 / 2 :=
        (pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (Nat.add_le_add_right hts 1)).trans hβ₂_half
      have h1γ₁_le : 1 - bcGamma β₁ s ≤ 2 * (1 - β₁) := by
        rw [one_sub_bcGamma hβ₁0 hβ₁1 s, div_le_iff₀ (one_sub_pow_succ_pos hβ₁0 hβ₁1 s)]
        nlinarith only [h1β₁, hp1_le]
      have h1γ₂_le : 1 - bcGamma β₂ s ≤ 2 * (1 - β₂) := by
        rw [one_sub_bcGamma hβ₂0.le hβ₂1 s, div_le_iff₀ (one_sub_pow_succ_pos hβ₂0.le hβ₂1 s)]
        nlinarith only [h1β₂, hp2_le]
      have h1γ₁_nn : 0 ≤ 1 - bcGamma β₁ s := by linarith only [(bcGamma_bounds hβ₁0 hβ₁1 s).2, hβ₁1]
      have h1γ₂_nn : 0 ≤ 1 - bcGamma β₂ s := by linarith only [(bcGamma_bounds hβ₂0.le hβ₂1 s).2, hβ₂1]
      have h1γ₁_sq : (1 - bcGamma β₁ s) ^ 2 ≤ 4 * (1 - β₁) ^ 2 := by
        calc (1 - bcGamma β₁ s) ^ 2 ≤ (2 * (1 - β₁)) ^ 2 := pow_le_pow_left₀ h1γ₁_nn h1γ₁_le 2
          _ = 4 * (1 - β₁) ^ 2 := by ring
      have h1γ₂_sq : (1 - bcGamma β₂ s) ^ 2 ≤ 4 * (1 - β₂) ^ 2 := by
        calc (1 - bcGamma β₂ s) ^ 2 ≤ (2 * (1 - β₂)) ^ 2 := pow_le_pow_left₀ h1γ₂_nn h1γ₂_le 2
          _ = 4 * (1 - β₂) ^ 2 := by ring
      have hhi : ∀ (b r : ℝ), 0 ≤ b → b < 1 → 0 ≤ r → 2 * r / (1 - b) + r ≤ 3 * r / (1 - b) :=
        fun b r hb0 hb1 hr => by
          have h1b : 0 < 1 - b := by linarith
          rw [div_add' _ _ _ h1b.ne']
          refine div_le_div_of_nonneg_right ?_ h1b.le
          nlinarith only [hb0, hr]
      have hAm_hi : Am + rm ≤ 3 * rm / (1 - β₁) := hhi β₁ rm hβ₁0 hβ₁1 hrm_pos.le
      have hAv_hi : Av + rv ≤ 3 * rv / (1 - β₂) := hhi β₂ rv hβ₂0.le hβ₂1 hrv_pos.le
      have ht1_alg : ∀ (a b c d : ℝ), b ≠ 0 → c ≠ 0 →
          (3 * (4 * a * d / c ^ 2) / b) * (4 * b ^ 2) = a * ((48 * d / c ^ 2) * b) :=
        fun a b c d hb hc => by field_simp [hb, hc]; ring
      have ht1 : (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 ≤
          η * ((48 * Kδ / εa ^ 2) * (1 - β₁) * σ ^ 2) := by
        calc (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2
            ≤ (3 * rm / (1 - β₁)) * (4 * (1 - β₁) ^ 2) * σ ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hAm_hi h1γ₁_sq (sq_nonneg _) (by positivity)) (sq_nonneg _)
          _ = ((3 * rm / (1 - β₁)) * (4 * (1 - β₁) ^ 2)) * σ ^ 2 := by ring
          _ = (η * ((48 * Kδ / εa ^ 2) * (1 - β₁))) * σ ^ 2 := by
              rw [ht1_alg η (1 - β₁) εa Kδ h1β₁.ne' hεa.ne']
          _ = η * ((48 * Kδ / εa ^ 2) * (1 - β₁) * σ ^ 2) := by ring
      have ht2_alg : ∀ (a b c d x : ℝ), b ≠ 0 → c ≠ 0 →
          (3 * (4 * a * d / c ^ 4) / b) * (4 * b * x ^ 4 + 4 * b ^ 2 * (Gs + G) ^ 2 * x ^ 2) =
          a * ((48 * d / c ^ 4) * (b * (Gs + G) ^ 2 * x ^ 2 + x ^ 4)) :=
        fun a b c d x hb hc => by field_simp [hb, hc]; ring
      have ht2 : (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
            (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) ≤
          η * ((48 * Kδ / εa ^ 4) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
        have h_s4 : 0 ≤ σ ^ 4 := by positivity
        have h_gs : 0 ≤ (Gs + G) ^ 2 * σ ^ 2 := by positivity
        have hin1 := mul_le_mul_of_nonneg_right
          (show 2 * (1 - bcGamma β₂ s) ≤ 4 * (1 - β₂) by linarith only [h1γ₂_le]) h_s4
        have hin2 := mul_le_mul_of_nonneg_right h1γ₂_sq h_gs
        have hin : 2 * (1 - bcGamma β₂ s) * σ ^ 4 + (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 ≤
            4 * (1 - β₂) * σ ^ 4 + 4 * (1 - β₂) ^ 2 * (Gs + G) ^ 2 * σ ^ 2 := by
          linarith only [hin1, hin2]
        calc (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
                (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2)
            ≤ (3 * rv / (1 - β₂)) *
                (4 * (1 - β₂) * σ ^ 4 + 4 * (1 - β₂) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) :=
              mul_le_mul hAv_hi hin (by positivity) (by positivity)
          _ = η * ((48 * Kδ / εa ^ 4) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) :=
              ht2_alg η (1 - β₂) εa Kδ σ h1β₂.ne' hεa.ne'
      have hBn : Bnoise s = (Am + rm) * (1 - bcGamma β₁ s) ^ 2 * σ ^ 2 +
          (Av + rv) * (2 * (1 - bcGamma β₂ s) * σ ^ 4 +
            (1 - bcGamma β₂ s) ^ 2 * (Gs + G) ^ 2 * σ ^ 2) := rfl
      have hNf : Nfl = η * ((48 * Kδ / εa ^ 2) * (1 - β₁) * σ ^ 2) +
          η * ((48 * Kδ / εa ^ 4) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4)) := by
        change η * (_ + _) = _; ring
      linarith only [hBn, hNf, ht1, ht2]
    have ht1_le : η * μ * cpsi ≤ 1 - β₁ := le_trans hη_tail (min_le_left _ _)
    have ht2_le : η * μ * cpsi ≤ 1 - β₂ := le_trans hη_tail (min_le_right _ _)
    have hρ_eq : ρ = 1 - η * μ * cpsi / 2 :=
      max_eq_left (max_le (by linarith only [ht1_le]) (by linarith only [ht2_le]))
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
        rw [show t₀ + (k + 1) = (t₀ + k) + 1 by omega]
        calc expProd p (fun ω => F ω ((t₀ + k) + 1))
            ≤ ρ * expProd p (fun ω => F ω (t₀ + k)) + Bnoise (t₀ + k) := hs
          _ ≤ ρ * (ρ ^ k * expProd p (fun ω => F ω t₀) + Nfl / (1 - ρ)) + Nfl :=
              add_le_add hih hb
          _ = ρ ^ (k + 1) * expProd p (fun ω => F ω t₀) + Nfl / (1 - ρ) := by
              rw [pow_succ']; field_simp [h1ρ_pos.ne']; ring
    have hT := hgeom (T - t₀) (by omega)
    rw [show t₀ + (T - t₀) = T by omega] at hT
    have hΦ_le_F : expProd p (fun ω => adamwObj L lam εa (tr ω T).w - ΦStar) ≤
        expProd p (fun ω => F ω T) :=
      expProd_mono hp0 fun ω => by
        dsimp only [F]
        linarith [mul_nonneg hAm_pos.le (vecNormSq_nonneg (errM ω T)),
          mul_nonneg hAv_pos.le (vecNormSq_nonneg (errV ω T)),
          mul_nonneg (show 0 ≤ 2 * Cq * η ^ 3 by positivity) (vecNormSq_nonneg (qPrev ω T))]
    have hNdiv : Nfl / (1 - ρ) =
        (96 * Kδ / (μ * cpsi * εa ^ 2)) * (1 - β₁) * σ ^ 2 +
        (96 * Kδ / (μ * cpsi * εa ^ 4)) * ((1 - β₂) * (Gs + G) ^ 2 * σ ^ 2 + σ ^ 4) := by
      rw [h1ρ]; dsimp only [Nfl]
      field_simp [hη_pos.ne', hμ.ne', hcpsi_pos.ne', hεa.ne']; ring
    linarith only [hΦ_le_F, hT, hNdiv]
  exact ⟨hρ_pos, hρ_lt1, fun ω t ht i => (hbox ω t ht i).1, hstep_exp, hunroll, htail⟩

/-! ### 4. Real-World `(β₁, β₂) = (9/10, 999/1000)` Witness & `β₁² ⋚ β₂` Separations -/

/-- **Concrete Real-World `(β₁, β₂) = (9/10, 999/1000)` Witness + Exact 3-Regime Separation**:
1. Full unequal-`β` stochastic `AdamW` (`d = 1, L(w) = ¼ w², λ = 1, εa = 1, β₁ = 9/10, β₂ = 999/1000`,
   skewed `p = ![3/4, 1/4], ξ = ![1/8, -3/8], η = 10⁻¹⁰, R = 11/12, T = 1000`):
   discharges EVERY hypothesis of `bcAdamWStoch_unequal_beta_last_iterate_rate`, giving pathwise
   `|w_t 0| ≤ 11/12` for all `t ≤ 1000` AND explicit tail variance–bias bound at `t₀ = T = 1000`;
2. Critical `(9/10, 81/100)` (`β₁² = β₂`): `m̂_{t+1}² / v̂_{t+1} ≥ (1/19) (t + 1)` for all `t`;
3. Super-critical `(9/10, 1/2)` (`β₁² > β₂`): `m̂_{t+1}² / v̂_{t+1} ≥ (1/50) (81/50)^t` for all `t`;
4. Sharpness at `(9/10, 999/1000)`: trailing unit impulse ratio converges to `10`. -/
theorem o65_unequal_beta_stoch_bc_adamw_witness :
    let L : (Fin 1 → ℝ) → ℝ := fun w => (1 / 4 : ℝ) * (w 0) ^ 2
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => (1 / 2 : ℝ) * w 0
    let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let ξ : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ _ j _ => (![1 / 8, -3 / 8] : Fin 2 → ℝ) j
    let gSt : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun t w j => g w + ξ t w j
    let gDet : ℕ → (Fin 1 → ℝ) → Fin 2 → Fin 1 → ℝ := fun _ w _ => g w
    let β₁ : ℝ := 9 / 10
    let β₂ : ℝ := 999 / 1000
    let η : ℝ := 1 / 10 ^ 10
    (∀ ω : Fin 1000 → Fin 2, ∀ t ≤ 1000,
      |(bcAdamWStochTraj β₁ β₂ η 1 1 gSt 0 ω t).w 0| ≤ 11 / 12) ∧
    (expProd p (fun ω : Fin 1000 → Fin 2 =>
        adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
      (1 - η / 288) ^ 1000 * adamwObj L 1 1 (fun _ => 1 / 2)) ∧
    (∀ t : ℕ, ((1 : ℝ) / 19) * ((t : ℝ) + 1) ≤
      (emaM (9 / 10) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (81 / 100) (fun j => (9 / 10 : ℝ) ^ j) (t + 1) / (1 - (81 / 100 : ℝ) ^ (t + 1)))) ∧
    (∀ t : ℕ, ((1 : ℝ) / 50) * ((81 : ℝ) / 50) ^ t ≤
      (emaM (9 / 10) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (9 / 10 : ℝ) ^ (t + 1))) ^ 2 /
      (emaV (1 / 2) (fun j => if j = 0 then (1 : ℝ) else 0) (t + 1) / (1 - (1 / 2 : ℝ) ^ (t + 1)))) ∧
    Tendsto (fun t : ℕ =>
      let gs : ℕ → ℝ := fun j => if j = t then 1 else 0
      (emaM β₁ gs (t + 1) / (1 - β₁ ^ (t + 1))) ^ 2 /
        (emaV β₂ gs (t + 1) / (1 - β₂ ^ (t + 1)))) atTop (𝓝 10) := by
  intro L g p ξ gSt gDet β₁ β₂ η
  have hβ₁0 : 0 ≤ β₁ := by norm_num [β₁]
  have hβ₁1 : β₁ < 1 := by norm_num [β₁]
  have hβ₂0 : 0 ≤ β₂ := by norm_num [β₂]
  have hβ₂1 : β₂ < 1 := by norm_num [β₂]
  have hsq : β₁ ^ 2 < β₂ := by norm_num [β₁, β₂]
  have hκ_eq : Real.sqrt (bcRatioSup β₁ β₂) = 10 := by
    have hr : bcRatioSup β₁ β₂ = 100 := by norm_num [bcRatioSup, β₁, β₂]
    rw [hr]; norm_num
  have hΦ_ge : ∀ w : Fin 1 → ℝ, (∀ i, |w i| ≤ 11 / 12) → (0 : ℝ) ≤ adamwObj L 1 1 w := fun w hw => by
    have h0 : |w 0| < 1 / 1 := lt_of_le_of_lt (hw 0) (by norm_num)
    have hpsi := adamwPsi_strongly_convex_lower (lam := 1) (εa := 1) (x := 0) (y := w 0)
      one_pos one_pos (by norm_num) h0
    rw [adamwPsi_zero, adamwPsiDeriv_zero] at hpsi
    dsimp only [adamwObj, L]; rw [Fin.sum_univ_one]
    nlinarith [sq_nonneg (w 0)]
  have hPL : ∀ w : Fin 1 → ℝ, (∀ i, |w i| ≤ 11 / 12) →
      2 * (1 : ℝ) * (adamwObj L 1 1 w - 0) ≤ vecNormSq (adamwObjGrad g 1 1 w) := fun w hw => by
    have hsc : ∀ u u' : Fin 1 → ℝ, (∀ i, |u i| < 1 / 1) → (∀ i, |u' i| < 1 / 1) →
        adamwObj L 1 1 u + vecDot (adamwObjGrad g 1 1 u) (u' - u) +
          ((1 : ℝ) / 2) * vecNormSq (u' - u) ≤ adamwObj L 1 1 u' := fun u u' hu hu' => by
      have hpsi := adamwPsi_strongly_convex_lower (lam := 1) (εa := 1) (x := u 0) (y := u' 0)
        one_pos one_pos (hu 0) (hu' 0)
      dsimp only [adamwObj, adamwObjGrad, vecDot, vecNormSq, L, g, Pi.sub_apply]
      simp only [Fin.sum_univ_one]
      nlinarith [sq_nonneg (u' 0 - u 0)]
    have hstat : adamwObjGrad g 1 1 (0 : Fin 1 → ℝ) = 0 := by
      funext i; fin_cases i; simp [adamwObjGrad, g, adamwPsiDeriv_zero]
    have hpl := (adamwObj_pl_and_qg_of_strongly_convex one_pos hsc (fun _ => by norm_num) hstat).2.2
    have hΦ0 : adamwObj L 1 1 (0 : Fin 1 → ℝ) = 0 := by
      simp [adamwObj, L, adamwPsi_zero]
    simpa [hΦ0] using hpl w (fun i => lt_of_le_of_lt (hw i) (by norm_num))
  have hhp0 : ∀ j : Fin 2, 0 ≤ p j := fun j => by fin_cases j <;> norm_num [p]
  have hhp1 : ∑ j : Fin 2, p j = 1 := by simp [p, Fin.sum_univ_two]; norm_num
  have hLs : ∀ w w' : Fin 1 → ℝ, (∀ i, |w i| ≤ 11 / 12) → (∀ i, |w' i| ≤ 11 / 12) →
      L w' ≤ L w + vecDot (g w) (w' - w) + ((1 / 2 : ℝ) / 2) * vecNormSq (w' - w) :=
    fun w w' _ _ => by simp only [L, g, vecDot, vecNormSq, Pi.sub_apply, Fin.sum_univ_one]; linarith [sq_nonneg (w' 0 - w 0)]
  have hgb : ∀ w : Fin 1 → ℝ, (∀ i, |w i| ≤ 11 / 12) → ∀ i, |g w i| ≤ 1 / 2 :=
    fun w hw i => by fin_cases i; have h0 := hw 0; dsimp only [g]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hgl : ∀ w w' : Fin 1 → ℝ, (∀ i, |w i| ≤ 11 / 12) → (∀ i, |w' i| ≤ 11 / 12) →
      vecNormSq (g w' - g w) ≤ (1 / 2 : ℝ) ^ 2 * vecNormSq (w' - w) :=
    fun w w' _ _ => by simp only [g, vecNormSq, Pi.sub_apply, Fin.sum_univ_one]; linarith [sq_nonneg (w' 0 - w 0)]
  have hrate := bcAdamWStoch_unequal_beta_last_iterate_rate (d := 1) (T := 1000) (Ω := Fin 2)
    (p := p) (L := L) (g := g) (ξ := ξ) (β₁ := β₁) (β₂ := β₂)
    (lam := 1) (εa := 1) (G := 1 / 2) (Gs := 1) (Lg := 1 / 2) (μ := 1) (ΦStar := 0)
    (σ := 1 / 2) (R := 11 / 12) (η := η) (w₀ := 0)
    hhp0 hhp1 hβ₁0 hβ₁1 hβ₂1 hsq one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (fun _ => by norm_num) (by rw [hκ_eq]; norm_num)
    (by norm_num [η]) (by norm_num [η]) hΦ_ge hLs hgb hgl
    (fun _ w j hw i => by
      fin_cases i; have h0 := hw 0
      fin_cases j <;> dsimp only [g, ξ] <;> rw [abs_le] at h0 ⊢ <;> constructor <;> linarith)
    (fun _ _ i => by fin_cases i; simp [p, ξ, Fin.sum_univ_two]; norm_num)
    (fun _ _ => by simp [p, ξ, vecNormSq, Fin.sum_univ_two]; norm_num)
    hPL (by norm_num [η]) (by norm_num [η, β₁, β₂]) (by norm_num [η])
  have hrate0 := bcAdamWStoch_unequal_beta_last_iterate_rate (d := 1) (T := 1000) (Ω := Fin 2)
    (p := p) (L := L) (g := g) (ξ := fun _ _ _ => 0) (β₁ := β₁) (β₂ := β₂)
    (lam := 1) (εa := 1) (G := 1 / 2) (Gs := 1) (Lg := 1 / 2) (μ := 1) (ΦStar := 0)
    (σ := 0) (R := 11 / 12) (η := η) (w₀ := fun _ => 1 / 2)
    hhp0 hhp1 hβ₁0 hβ₁1 hβ₂1 hsq one_pos one_pos
    (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) (by norm_num) (fun _ => by norm_num) (by rw [hκ_eq]; norm_num)
    (by norm_num [η]) (by norm_num [η]) hΦ_ge hLs hgb hgl
    (fun _ w _ hw i => by simpa using (hgb w hw i).trans (by norm_num))
    (fun _ _ _ => by simp)
    (fun _ _ => by simp [vecNormSq_zero])
    hPL (by norm_num [η]) (by norm_num [η, β₁, β₂]) (by norm_num [η])
  refine ⟨fun ω t ht => hrate.2.2.1 ω t ht 0, ?_, ?_, ?_, ?_⟩
  · have hunr := hrate0.2.2.2.2.1 1000 le_rfl
    have hρ_val : max (1 - η * 1 * ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) / 2)
        (max (1 - (1 - β₁) / 2) (1 - (1 - β₂) / 2)) = 1 - η / 288 := by
      norm_num [η, β₁, β₂]
    have hΦ_le : expProd p (fun ω : Fin 1000 → Fin 2 =>
        adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
      (1 - η / 288) ^ 1000 * adamwObj L 1 1 (fun _ => 1 / 2) := by
      have hg_eq : (fun t w (j : Fin 2) => g w + (0 : Fin 1 → ℝ)) = gDet := by
        funext t w j i; simp [gDet]
      have hdrop : expProd p (fun ω : Fin 1000 → Fin 2 =>
          adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w) ≤
        expProd p (fun ω : Fin 1000 → Fin 2 =>
          (adamwObj L 1 1 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 1000).w - 0) +
          (2 * (4 * η * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / 1 ^ 2) / (1 - β₁)) *
            vecNormSq (bcMHat β₁ (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω) 1000 -
              g (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 999).w) +
          (2 * (4 * η * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / 1 ^ 4) / (1 - β₂)) *
            vecNormSq (bcVHat β₂ (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω) 1000 -
              vecSq (g (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 999).w)) +
          2 * ((12 * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / (1 ^ 2 * (1 - β₁) ^ 2) +
                96 * (1 / 2) ^ 2 * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / (1 ^ 4 * (1 - β₂) ^ 2)) * (1 / 2) ^ 2) * η ^ 3 *
            vecNormSq (bcAdamWExecDirAt β₁ β₂ 1 1 999
              (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 999)
              (gDet 999 (bcAdamWStochTraj β₁ β₂ η 1 1 gDet (fun _ => 1 / 2) ω 999).w (ω ⟨999, by omega⟩)))) :=
        expProd_mono hhp0 fun ω => by
          have ha : 0 ≤ (2 * (4 * η * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / 1 ^ 2) / (1 - β₁)) := by
            norm_num [η, β₁]
          have hb : 0 ≤ (2 * (4 * η * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / 1 ^ 4) / (1 - β₂)) := by
            norm_num [η, β₂]
          have hc : 0 ≤ 2 * ((12 * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / (1 ^ 2 * (1 - β₁) ^ 2) +
                96 * (1 / 2) ^ 2 * (1 / ((1 : ℝ) / (max (1 / 2) (1 * 1 * (11 / 12) / (1 - 1 * (11 / 12))) + 1) ^ 2) + 1) / (1 ^ 4 * (1 - β₂) ^ 2)) * (1 / 2) ^ 2) * η ^ 3 := by
            norm_num [η, β₁, β₂]
          linarith [mul_nonneg ha (vecNormSq_nonneg _), mul_nonneg hb (vecNormSq_nonneg _),
            mul_nonneg hc (vecNormSq_nonneg _)]
      simp only [hg_eq, ↓reduceDIte, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, Finset.sum_const_zero, hρ_val] at hunr
      exact hdrop.trans hunr
    exact hΦ_le
  · intro t
    have h := (bcAdamW_ratio_eq_linear_div (β₁ := 9 / 10) (β₂ := 81 / 100)
      (by norm_num) (by norm_num) (by norm_num) t).2.2
    calc ((1 : ℝ) / 19) * ((t : ℝ) + 1)
        = ((1 - (9 / 10 : ℝ)) / (1 + (9 / 10 : ℝ))) * ((t : ℝ) + 1) := by norm_num
      _ ≤ _ := h
  · intro t
    have h := (bcAdamW_ratio_gt_exp_div (β₁ := 9 / 10) (β₂ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) t).2.2
    calc ((1 : ℝ) / 50) * ((81 : ℝ) / 50) ^ t
        = ((1 - (9 / 10 : ℝ)) ^ 2 / (1 - (1 / 2 : ℝ))) * ((9 / 10 : ℝ) ^ 2 / (1 / 2 : ℝ)) ^ t := by
            norm_num
      _ ≤ _ := h
  · have h := (bcAdamW_ratio_sub_sharp_impulse hβ₁0 hβ₁1 hβ₂0 hβ₂1).2
    have hval : (1 - β₁) ^ 2 / (1 - β₂) = (10 : ℝ) := by norm_num [β₁, β₂]
    rwa [hval] at h

end TheoryLab.NNSubRiemannian.O65UnequalBetaStochBCAdamW
