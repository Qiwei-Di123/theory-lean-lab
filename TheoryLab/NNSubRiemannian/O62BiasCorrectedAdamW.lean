import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O46AdamWRmsNormEpsNonlinear

/-!
# O62 (`O-5` × `O-3` | `O46 × O60`):
# Kingma–Ba Bias-Corrected Stateful `AdamW`: Zero-Init-Bias Global Convergence on `RMSNorm_ε`,
# `β₁ = β₂` Dimension-Free `(-1/λ, 1/λ)` Invariance, and `β₁ ≠ β₂` Barrier-Escape Counterexample

Closes the Kingma–Ba bias-correction gap left open by `O46AdamWRmsNormEpsNonlinear` (`O-5`)
and `O60BiasCorrectedAMSGrad` (`O-3`) by analyzing exact bias-corrected `AdamW` starting from
`(m₀, v₀) = (0, 0)`:
- `m_{t+1} = β₁ m_t + (1 - β₁) g_t`, `m̂_{t+1} = m_{t+1} / (1 - β₁^(t+1))`,
- `v_{t+1} = β₂ v_t + (1 - β₂) g_t²`, `v̂_{t+1} = v_{t+1} / (1 - β₂^(t+1))`,
- `w_{t+1} = (1 - η λ) w_t - η * (m̂_{t+1} / (√v̂_{t+1} + ε_a))`.

Main results:
1. **Exact Effective Decay `bcGamma` & Zero Initial Bias (`bcGamma_bounds`, `bcGamma_lt_beta`,
   `bcAdamW_zero_initial_bias`, `bcAdamW_mHat_vHat_recurrence`)**:
   `bcGamma β t := β * (1 - β^t) / (1 - β^(t+1))` obeys `0 ≤ bcGamma β t ≤ β < 1` (strictly `< β`
   whenever `0 < β`), `m̂₁ = g₀` and `v̂₁ = g₀²` identically (zero step-0 tracking error!), and
   `m̂_{t+2} = bcGamma β₁ (t+1) * m̂_{t+1} + (1 - bcGamma β₁ (t+1)) * g_{t+1}`.
2. **Global Non-Convex Convergence With ZERO `hη_init` (`bcAdamW_nonlinear_global_convergence`)**:
   Reuses `O46AdamW`'s exact implicit regularizer `adamwPsi` and `adamwShrink`: for ALL `d : ℕ`,
   `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, `lam > 0`, `εa > 0`, lower-bounded `C¹` smooth `L` with
   `‖∇L‖_∞ ≤ G` and `Lg`-Lipschitz gradient, starting from `(w₀, 0, 0)` with `|w₀ i| < 1/lam`
   (NO `hη_init`, NO `β₁² < β₂`, NO convexity!), proves barrier trapping `|w_t i| < R < 1/lam`,
   exact `O(1/T)` sums for `‖∇Φ(w_t)‖₂²`, true `AdamW` fixed-point residual, bias-corrected
   tracking errors `‖m̂_{t+1} - g_t‖₂²` and `‖v̂_{t+1} - g_t²‖₂²`, and executed steps `‖q_{t+1}‖₂²`.
3. **Equal-`β` Unit-Step Cauchy–Schwarz Bound & `ε_a`-Free `(-1/λ, 1/λ)` Invariance
   (`bcAdamW_equal_beta_unit_step`, `bcAdamW_equal_beta_box_invariant`)**:
   When `β₁ = β₂ ∈ [0, 1)`, exact induction proves `|m̂_{t+1} i| ≤ √v̂_{t+1} i` and
   `|m̂_{t+1} i / (√v̂_{t+1} i + ε_a)| < 1` for ALL `t, i, ε_a > 0`, guaranteeing `|w_t i| < 1/lam`
   for ALL `0 < η ≤ 1/lam` (independent of `G` and `ε_a`!).
4. **Unequal-`β` Ratio-Spike & Barrier-Escape Counterexample
   (`bcAdamW_unequal_beta_spike_and_escape_counterexample`)**:
   At `β₁ = 1/10, β₂ = 99/100, ε_a = 1/100, lam = 1, η = 1`, on `g(w) = if 1/4 ≤ w₀ then 0 else -1`
   from `w₀ = 1/2 ∈ (-1, 1)` and `(m₀, v₀) = (0, 0)`: `w₁ = 0`, `g₁ = -1`, `m̂₂ = -10/11`,
   `v̂₂ = 100/199`, `|m̂₂| / √v̂₂ > 5/4 > 1`, `|m̂₂ / (√v̂₂ + ε_a)| > 6/5 > 1`, and `w₂ > 1 = 1/lam`!
5. **End-to-End `RMSNorm_ε` Nonlinear Discharge & Concrete Witness
   (`bcAdamW_rmsnormEps_exact_global_conv`, `o62_bc_adamw_witness`)**:
   Discharges `O46AdamW.rmsLoss` / `rmsGrad` directly with zero `hη_init`, plus concrete `d = 2`
   witness (`ε_n = 1, ε_a = 1, λ = 1/2, β₁ = 1/2, β₂ = 3/4, y* = (2, 1)`) and `β₁ = β₂` vs
   `β₁ = 1/10, β₂ = 99/100` separation.
-/

open scoped BigOperators
open Real Filter Topology
open O46AdamW

namespace TheoryLab.NNSubRiemannian.O62BCAdamW

/-! ### 0. Exact Bias-Corrected Decay Factor & State Definitions -/

/-- Exact bias-corrected EMA carry-over coefficient `γ(β, t) = β (1 - β^t) / (1 - β^(t+1))`. -/
noncomputable def bcGamma (β : ℝ) (t : ℕ) : ℝ :=
  β * (1 - β ^ t) / (1 - β ^ (t + 1))

lemma bcGamma_zero (β : ℝ) : bcGamma β 0 = 0 := by
  simp [bcGamma]

lemma one_sub_pow_succ_pos {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    0 < 1 - β ^ (t + 1) := by
  have hlt : β ^ (t + 1) < 1 := pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero t)
  linarith

lemma bcGamma_bounds {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    0 ≤ bcGamma β t ∧ bcGamma β t ≤ β := by
  have hden : 0 < 1 - β ^ (t + 1) := one_sub_pow_succ_pos hβ0 hβ1 t
  have hnum_nn : 0 ≤ 1 - β ^ t := by linarith [pow_le_one₀ hβ0 hβ1.le (n := t)]
  refine ⟨div_nonneg (mul_nonneg hβ0 hnum_nn) hden.le, ?_⟩
  rw [bcGamma, div_le_iff₀ hden]
  have hpow : β ^ (t + 1) ≤ β ^ t := by rw [pow_succ]; nlinarith [pow_nonneg hβ0 t]
  nlinarith

lemma bcGamma_lt_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (t : ℕ) :
    bcGamma β t < β := by
  have hden : 0 < 1 - β ^ (t + 1) := one_sub_pow_succ_pos hβ0.le hβ1 t
  rw [bcGamma, div_lt_iff₀ hden]
  have hpow : β ^ (t + 1) < β ^ t := by
    rw [pow_succ]
    have hpt : 0 < β ^ t := pow_pos hβ0 t
    nlinarith
  nlinarith

lemma one_sub_bcGamma {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    1 - bcGamma β t = (1 - β) / (1 - β ^ (t + 1)) := by
  have hden : (1 - β ^ (t + 1)) ≠ 0 := (one_sub_pow_succ_pos hβ0 hβ1 t).ne'
  rw [bcGamma]; field_simp [hden]; rw [pow_succ]; ring

/-- One-step tracking drop for arbitrary `γ ∈ [0, β]` reusing `O46AdamW.ema_tracking_sq_drop`. -/
lemma ema_tracking_sq_drop_le {d : ℕ} {γ β : ℝ}
    (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β) (hβ1 : β < 1) (a b : Fin d → ℝ) :
    vecNormSq (fun i => γ * (a i + b i)) - vecNormSq a ≤
      -(1 - β) * vecNormSq (fun i => γ * (a i + b i)) +
        (2 / (1 - β)) * vecNormSq b := by
  have hbase := ema_tracking_sq_drop hγ0 (lt_of_le_of_lt hγβ hβ1) a b
  have h1 : 1 - β ≤ 1 - γ := by linarith
  have h2 : 2 / (1 - γ) ≤ 2 / (1 - β) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) h1
  have hnn1 : 0 ≤ vecNormSq (fun i => γ * (a i + b i)) := vecNormSq_nonneg _
  have hnn2 : 0 ≤ vecNormSq b := vecNormSq_nonneg _
  nlinarith

/-- Kingma–Ba bias-corrected `AdamW` trajectory starting from `(w₀, 0, 0)`.
Step `t` produces `(m_{t+1}, v_{t+1}, w_{t+1})` using bias corrections `1 - β₁^(t+1), 1 - β₂^(t+1)`. -/
noncomputable def bcAdamWStepAt {d : ℕ} (β₁ β₂ η lam εa : ℝ) (t : ℕ)
    (st : AdamWState d) (g : Fin d → ℝ) : AdamWState d :=
  let m' : Fin d → ℝ := fun i => β₁ * st.m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * st.v i + (1 - β₂) * (g i) ^ 2
  let mHat : Fin d → ℝ := fun i => m' i / (1 - β₁ ^ (t + 1))
  let vHat : Fin d → ℝ := fun i => v' i / (1 - β₂ ^ (t + 1))
  let w' : Fin d → ℝ := fun i => (1 - η * lam) * st.w i - η * (mHat i / (Real.sqrt (vHat i) + εa))
  ⟨w', m', v'⟩

/-- Effective step direction `q_{t+1} = lam • w_t + m̂_{t+1} / (√v̂_{t+1} + ε_a)`. -/
noncomputable def bcAdamWExecDirAt {d : ℕ} (β₁ β₂ lam εa : ℝ) (t : ℕ)
    (st : AdamWState d) (g : Fin d → ℝ) : Fin d → ℝ :=
  let m' : Fin d → ℝ := fun i => β₁ * st.m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * st.v i + (1 - β₂) * (g i) ^ 2
  let mHat : Fin d → ℝ := fun i => m' i / (1 - β₁ ^ (t + 1))
  let vHat : Fin d → ℝ := fun i => v' i / (1 - β₂ ^ (t + 1))
  fun i => lam * st.w i + mHat i / (Real.sqrt (vHat i) + εa)

/-- Exact trajectory of Kingma–Ba bias-corrected `AdamW` from `(w₀, 0, 0)`. -/
noncomputable def bcAdamWTraj {d : ℕ} (β₁ β₂ η lam εa : ℝ)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) : ℕ → AdamWState d
  | 0 => ⟨w₀, 0, 0⟩
  | t + 1 =>
    let st := bcAdamWTraj β₁ β₂ η lam εa g w₀ t
    bcAdamWStepAt β₁ β₂ η lam εa t st (g st.w)

/-- Bias-corrected first moment `m̂_t` (`0` at `t = 0`, `m_t / (1 - β₁^t)` for `t ≥ 1`). -/
noncomputable def bcMHat {d : ℕ} (β₁ : ℝ) (tr : ℕ → AdamWState d) : ℕ → Fin d → ℝ
  | 0 => 0
  | t + 1 => fun i => (tr (t + 1)).m i / (1 - β₁ ^ (t + 1))

/-- Bias-corrected second moment `v̂_t` (`0` at `t = 0`, `v_t / (1 - β₂^t)` for `t ≥ 1`). -/
noncomputable def bcVHat {d : ℕ} (β₂ : ℝ) (tr : ℕ → AdamWState d) : ℕ → Fin d → ℝ
  | 0 => 0
  | t + 1 => fun i => (tr (t + 1)).v i / (1 - β₂ ^ (t + 1))

/-- Exact zero-initial-bias identity: `m̂₁ = g(w₀)` and `v̂₁ = g(w₀)²`! -/
theorem bcAdamW_zero_initial_bias {d : ℕ} {β₁ β₂ η lam εa : ℝ}
    (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) :
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    bcMHat β₁ tr 1 = g w₀ ∧ bcVHat β₂ tr 1 = vecSq (g w₀) := by
  intro tr
  have h1 : 1 - β₁ ≠ 0 := by linarith
  have h2 : 1 - β₂ ≠ 0 := by linarith
  constructor <;> funext i
  · simp [bcMHat, tr, bcAdamWTraj, bcAdamWStepAt, pow_one]; field_simp [h1]
  · simp [bcVHat, vecSq, tr, bcAdamWTraj, bcAdamWStepAt, pow_one]; field_simp [h2]

/-- Exact bias-corrected recurrence for `m̂_{t+1}` and `v̂_{t+1}`. -/
theorem bcAdamW_mHat_vHat_recurrence {d : ℕ} {β₁ β₂ η lam εa : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) (t : ℕ) (i : Fin d) :
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    bcMHat β₁ tr (t + 1) i =
      bcGamma β₁ t * bcMHat β₁ tr t i + (1 - bcGamma β₁ t) * g (tr t).w i ∧
    bcVHat β₂ tr (t + 1) i =
      bcGamma β₂ t * bcVHat β₂ tr t i + (1 - bcGamma β₂ t) * (g (tr t).w i) ^ 2 := by
  intro tr
  cases t with
  | zero =>
    obtain ⟨hm1, hv1⟩ := bcAdamW_zero_initial_bias (η := η) (lam := lam) (εa := εa)
      hβ₁1 hβ₂1 g w₀
    exact ⟨by simp [bcGamma_zero, congrFun hm1 i, tr, bcAdamWTraj],
           by simp [bcGamma_zero, congrFun hv1 i, vecSq, tr, bcAdamWTraj]⟩
  | succ s =>
    have hd1 : 1 - β₁ ^ (s + 1) ≠ 0 := (one_sub_pow_succ_pos hβ₁0 hβ₁1 s).ne'
    have hd1' : 1 - β₁ ^ (s + 2) ≠ 0 := (one_sub_pow_succ_pos hβ₁0 hβ₁1 (s + 1)).ne'
    have hd2 : 1 - β₂ ^ (s + 1) ≠ 0 := (one_sub_pow_succ_pos hβ₂0 hβ₂1 s).ne'
    have hd2' : 1 - β₂ ^ (s + 2) ≠ 0 := (one_sub_pow_succ_pos hβ₂0 hβ₂1 (s + 1)).ne'
    have hm_next : (tr (s + 2)).m i = β₁ * (tr (s + 1)).m i + (1 - β₁) * g (tr (s + 1)).w i := rfl
    have hv_next : (tr (s + 2)).v i = β₂ * (tr (s + 1)).v i + (1 - β₂) * (g (tr (s + 1)).w i) ^ 2 := rfl
    constructor
    · rw [one_sub_bcGamma hβ₁0 hβ₁1 (s + 1)]
      change (tr (s + 2)).m i / (1 - β₁ ^ (s + 2)) =
        bcGamma β₁ (s + 1) * ((tr (s + 1)).m i / (1 - β₁ ^ (s + 1))) +
        (1 - β₁) / (1 - β₁ ^ (s + 2)) * g (tr (s + 1)).w i
      rw [hm_next, bcGamma]; field_simp [hd1, hd1']
    · rw [one_sub_bcGamma hβ₂0 hβ₂1 (s + 1)]
      change (tr (s + 2)).v i / (1 - β₂ ^ (s + 2)) =
        bcGamma β₂ (s + 1) * ((tr (s + 1)).v i / (1 - β₂ ^ (s + 1))) +
        (1 - β₂) / (1 - β₂ ^ (s + 2)) * (g (tr (s + 1)).w i) ^ 2
      rw [hv_next, bcGamma]; field_simp [hd2, hd2']

/-- Global `|m̂_t i| ≤ G` and `0 ≤ v̂_t i` bounds for all `t, i`. -/
lemma bcAdamW_mHat_vHat_bounds {d : ℕ} {β₁ β₂ η lam εa G : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hG : 0 ≤ G)
    {g : (Fin d → ℝ) → Fin d → ℝ} (hg_bound : ∀ w i, |g w i| ≤ G) (w₀ : Fin d → ℝ) :
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    ∀ t i, |bcMHat β₁ tr t i| ≤ G ∧ 0 ≤ bcVHat β₂ tr t i := by
  intro tr t
  induction t with
  | zero => intro i; simp [bcMHat, bcVHat, hG]
  | succ t ih =>
    intro i
    obtain ⟨hm_rec, hv_rec⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
      hβ₁0 hβ₁1 hβ₂0 hβ₂1 g w₀ t i
    obtain ⟨hγ₁0, hγ₁β⟩ := bcGamma_bounds hβ₁0 hβ₁1 t
    obtain ⟨hγ₂0, hγ₂β⟩ := bcGamma_bounds hβ₂0 hβ₂1 t
    have h1γ₁ : 0 ≤ 1 - bcGamma β₁ t := by linarith
    have h1γ₂ : 0 ≤ 1 - bcGamma β₂ t := by linarith
    constructor
    · rw [hm_rec]
      calc |bcGamma β₁ t * bcMHat β₁ tr t i + (1 - bcGamma β₁ t) * g (tr t).w i|
          ≤ |bcGamma β₁ t * bcMHat β₁ tr t i| + |(1 - bcGamma β₁ t) * g (tr t).w i| := abs_add_le _ _
        _ = bcGamma β₁ t * |bcMHat β₁ tr t i| + (1 - bcGamma β₁ t) * |g (tr t).w i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hγ₁0, abs_of_nonneg h1γ₁]
        _ ≤ bcGamma β₁ t * G + (1 - bcGamma β₁ t) * G := by
            nlinarith [(ih i).1, hg_bound (tr t).w i]
        _ = G := by ring
    · rw [hv_rec]
      have := (ih i).2; positivity

/-! ### 1. Global Non-Convex Convergence of Bias-Corrected `AdamW` (Zero `hη_init`!) -/

set_option maxHeartbeats 1200000 in
/-- **Global Non-Local Convergence of Kingma–Ba Bias-Corrected `AdamW` (`ZERO hη_init`!)**:
For ALL `d : ℕ`, `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, `lam > 0`, `εa > 0`, and ANY lower-bounded `C¹`
smooth loss `L ≥ 0` with `‖∇L‖_∞ ≤ G` and `Lg`-Lipschitz gradient, starting from `(w₀, 0, 0)`
with `|w₀ i| < 1 / lam` — requiring NO `hη_init`, NO `β₁² < β₂`, NO convexity, and NO local basin! -/
theorem bcAdamW_nonlinear_global_convergence {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg)
    (hL_nn : ∀ w, 0 ≤ L w)
    (hL_smooth : ∀ w w', L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w i, |g w i| ≤ G)
    (hg_lip : ∀ w w', vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η)
    (hη_step :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      η * (1 + G / εa) ≤ R' - R)
    (hη_smooth :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      η * LPhi ≤ min 1 (cs / 4))
    (hη_ema :
      let Ecap := adamwObj L lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 4 / (η * Kδ)) * Ecap) := by
  set Ecap := adamwObj L lam εa w₀ + 1
  have hPhi0_nn : 0 ≤ adamwObj L lam εa w₀ :=
    add_nonneg (hL_nn _) (Finset.sum_nonneg fun i _ => adamwPsi_nonneg hlam hεa (hw₀ i))
  have hEcap_nn : 0 ≤ Ecap := by linarith
  set R := adamwBarrierRadius lam εa Ecap
  obtain ⟨hR_pos, hR_lt, hPsiR_gt⟩ :
      0 < R ∧ R < 1 / lam ∧ Ecap < adamwPsi lam εa R :=
    adamwBarrierRadius_bounds hlam hεa hEcap_nn
  set R' := (R + 1 / lam) / 2
  have hRR' : R < R' := by simp only [R']; linarith
  have hR'_lt : R' < 1 / lam := by simp only [R']; linarith
  have hR'_nn : 0 ≤ R' := by linarith
  set LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
  set Bpsi := εa * lam * R / (1 - lam * R)
  set Gmax := max G Bpsi
  set cpsi := εa / (Gmax + εa) ^ 2
  set cs := εa ^ 3 / (Gmax + εa) ^ 2
  set Kδ := 1 / cpsi + 1
  set Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
  set Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
  set Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
             48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
  set tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1β₂ : 0 < 1 - β₂ := by linarith
  have hGmax_nn : 0 ≤ Gmax := le_trans hG (le_max_left _ _)
  have hcpsi_pos : 0 < cpsi := by positivity
  have hcs_pos : 0 < cs := by positivity
  have hKδ_pos : 0 < Kδ := by positivity
  have hAm_pos : 0 < Am := by positivity
  have hAv_pos : 0 < Av := by positivity
  have hCq_nn : 0 ≤ Cq := by positivity
  have hcs_eq : cs = εa ^ 2 * cpsi := by simp only [cs, cpsi]; ring
  let gPrev : ℕ → Fin d → ℝ := fun t => match t with | 0 => g w₀ | n + 1 => g (tr n).w
  let qPrev : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcAdamWExecDirAt β₁ β₂ lam εa n (tr n) (g (tr n).w)
  let errM : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcMHat β₁ tr (n + 1) - g (tr n).w
  let errV : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcVHat β₂ tr (n + 1) - vecSq (g (tr n).w)
  let E : ℕ → ℝ := fun t =>
    adamwObj L lam εa (tr t).w + Am * vecNormSq (errM t) + Av * vecNormSq (errV t) +
      Cq * η ^ 3 * vecNormSq (qPrev t)
  let D : ℕ → ℝ := fun t =>
    (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) +
    (2 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) +
    (2 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1))
  have hmv := bcAdamW_mHat_vHat_bounds (η := η) (lam := lam) (εa := εa)
    hβ₁0 hβ₁1 hβ₂0 hβ₂1 hG hg_bound w₀
  have htrap : ∀ t, (∀ i, |(tr t).w i| < 1 / lam) → E t ≤ Ecap → ∀ i, |(tr t).w i| < R := by
    intro t hlt hEt i
    have hsum_ge : adamwPsi lam εa ((tr t).w i) ≤ ∑ j : Fin d, adamwPsi lam εa ((tr t).w j) :=
      Finset.single_le_sum (fun j _ => adamwPsi_nonneg hlam hεa (hlt j)) (Finset.mem_univ i)
    have hrest : 0 ≤ Am * vecNormSq (errM t) + Av * vecNormSq (errV t) +
        Cq * η ^ 3 * vecNormSq (qPrev t) := by
      have := vecNormSq_nonneg (errM t); have := vecNormSq_nonneg (errV t)
      have := vecNormSq_nonneg (qPrev t); positivity
    have hpsi_lt : adamwPsi lam εa ((tr t).w i) < adamwPsi lam εa R := by
      have := hL_nn (tr t).w
      linarith [show adamwObj L lam εa (tr t).w = L (tr t).w + ∑ j, adamwPsi lam εa ((tr t).w j) from rfl]
    by_contra hge; push_neg at hge
    have heq_abs : adamwPsi lam εa ((tr t).w i) = adamwPsi lam εa |(tr t).w i| := by
      unfold adamwPsi; simp
    have hmono := (adamwPsi_strictMonoOn hlam hεa).monotoneOn
      ⟨hR_pos.le, hR_lt⟩ ⟨abs_nonneg _, hlt i⟩ hge
    linarith
  have hE0_le : E 0 ≤ Ecap := by
    simp only [E, tr, bcAdamWTraj, errM, errV, qPrev, vecNormSq_zero, mul_zero, add_zero, Ecap]
    linarith
  have hinv : ∀ t, (∀ i, |(tr t).w i| < R) ∧ E t ≤ Ecap ∧
      (∀ n < t, E (n + 1) ≤ E n - D n) := by
    intro t
    induction t with
    | zero => exact ⟨htrap 0 hw₀ hE0_le, hE0_le, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨hwR, hEt_le, hdesc_prev⟩ := ih
      set w := (tr t).w
      set w' := (tr (t + 1)).w
      set mHat := bcMHat β₁ tr (t + 1)
      set vHat := bcVHat β₂ tr (t + 1)
      set gt := g w
      set sDir : Fin d → ℝ := fun i => lam * w i + adamwShrink εa (gt i)
      set qDir : Fin d → ℝ := bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) gt
      set δDir : Fin d → ℝ := fun i => mHat i / (Real.sqrt (vHat i) + εa) - adamwShrink εa (gt i)
      set gPhi : Fin d → ℝ := adamwObjGrad g lam εa w
      have hq_split : ∀ i, qDir i = sDir i + δDir i := fun i => by
        simp only [qDir, sDir, δDir, mHat, vHat, bcMHat, bcVHat, bcAdamWExecDirAt, tr,
          bcAdamWTraj, bcAdamWStepAt]; ring
      have hw'_eq : ∀ i, w' i = w i - η * qDir i := fun i => by
        simp only [w', qDir, tr, bcAdamWTraj, bcAdamWStepAt, bcAdamWExecDirAt]; ring
      have hw_diff : ∀ i, w' i - w i = -η * qDir i := fun i => by linarith [hw'_eq i]
      have hw_diff_prev : ∀ i, w i - (match t with | 0 => w₀ | n + 1 => (tr n).w) i =
          -η * qPrev t i := by
        cases t with
        | zero => intro i; simp [w, tr, bcAdamWTraj, qPrev]
        | succ n => intro i; simp only [w, qPrev, tr, bcAdamWTraj, bcAdamWStepAt, bcAdamWExecDirAt]; ring
      have hq_abs : ∀ i, |qDir i| ≤ 1 + G / εa := fun i => by
        have hw1 : lam * |w i| ≤ 1 := by
          have := mul_lt_mul_of_pos_left (lt_trans (hwR i) hR_lt) hlam
          field_simp [hlam.ne'] at this; linarith
        have hm1 : |mHat i| ≤ G := (hmv (t + 1) i).1
        have hv1 : 0 ≤ vHat i := (hmv (t + 1) i).2
        have hden_v : 0 < Real.sqrt (vHat i) + εa := by linarith [Real.sqrt_nonneg (vHat i)]
        have hdiv : |mHat i / (Real.sqrt (vHat i) + εa)| ≤ G / εa := by
          rw [abs_div, abs_of_pos hden_v]
          calc |mHat i| / (Real.sqrt (vHat i) + εa)
              ≤ G / (Real.sqrt (vHat i) + εa) := div_le_div_of_nonneg_right hm1 hden_v.le
            _ ≤ G / εa := div_le_div_of_nonneg_left hG hεa (by linarith [Real.sqrt_nonneg (vHat i)])
        have hq_eq : qDir i = lam * w i + mHat i / (Real.sqrt (vHat i) + εa) := rfl
        rw [hq_eq]
        calc |lam * w i + mHat i / (Real.sqrt (vHat i) + εa)|
            ≤ |lam * w i| + |mHat i / (Real.sqrt (vHat i) + εa)| := abs_add_le _ _
          _ = lam * |w i| + |mHat i / (Real.sqrt (vHat i) + εa)| := by rw [abs_mul, abs_of_pos hlam]
          _ ≤ 1 + G / εa := by linarith
      have hw'_R' : ∀ i, |w' i| ≤ R' := fun i => by
        rw [hw'_eq i]
        calc |w i - η * qDir i| ≤ |w i| + |η * qDir i| := abs_sub _ _
          _ = |w i| + η * |qDir i| := by rw [abs_mul, abs_of_pos hη_pos]
          _ ≤ R + η * (1 + G / εa) := add_le_add (hwR i).le (mul_le_mul_of_nonneg_left (hq_abs i) hη_pos.le)
          _ ≤ R' := by linarith [show η * (1 + G / εa) ≤ R' - R from hη_step]
      have hw'_lt : ∀ i, |w' i| < 1 / lam := fun i => lt_of_le_of_lt (hw'_R' i) hR'_lt
      have hPhi_step : adamwObj L lam εa w' - adamwObj L lam εa w ≤
          -η * vecDot gPhi qDir + (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
        have hL_up := hL_smooth w w'
        have hPsi_up : ∑ i : Fin d, adamwPsi lam εa (w' i) ≤
            ∑ i : Fin d, (adamwPsi lam εa (w i) + adamwPsiDeriv lam εa (w i) * (w' i - w i) +
              ((εa * lam / (1 - lam * R') ^ 2) / 2) * (w' i - w i) ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            adamwPsi_smooth_upper hlam hεa hR'_nn hR'_lt (le_trans (hwR i).le hRR'.le) (hw'_R' i)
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
        have hLPhi_sq : ((Lg / 2) + (εa * lam / (1 - lam * R') ^ 2) / 2) * vecNormSq (w' - w) =
            (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
          rw [hdiff_sq]; simp only [LPhi]; ring
        linarith [hL_up, hPsi_up, hdiff_dot, hLPhi_sq]
      have hs_lip : vecNormSq sDir ≤ (1 / εa ^ 2) * vecNormSq gPhi := by
        simp only [vecNormSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
        have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w i) (le_max_left _ _)
        have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
          rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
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
          have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
          have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w i) (le_max_left _ _)
          have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
            rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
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
          (2 / εa ^ 2) * vecNormSq (errM (t + 1)) + (2 / εa ^ 4) * vecNormSq (errV (t + 1)) :=
        adamw_step_tracking_diff_sq hεa (fun i => (hmv (t + 1) i).2)
      -- Bias-corrected EMA tracking drops (zero error at t = 0!)
      have hgl : vecNormSq (gPrev t - gt) ≤ Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) := by
        have hl := hg_lip w (match t with | 0 => w₀ | n + 1 => (tr n).w)
        have hgp : gPrev t = g (match t with | 0 => w₀ | n + 1 => (tr n).w) := by cases t <;> rfl
        rw [← hgp] at hl
        have hd_sq : vecNormSq ((match t with | 0 => w₀ | n + 1 => (tr n).w) - w) =
            η ^ 2 * vecNormSq (qPrev t) := by
          simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            have : (match t with | 0 => w₀ | n + 1 => (tr n).w) i - w i = η * qPrev t i := by
              linarith [hw_diff_prev i]
            rw [this]; ring
        rw [hd_sq] at hl; linarith
      have hm_drop : vecNormSq (errM (t + 1)) - vecNormSq (errM t) ≤
          -(1 - β₁) * vecNormSq (errM (t + 1)) +
            (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t)) := by
        obtain ⟨hγ₁0, hγ₁β⟩ := bcGamma_bounds hβ₁0 hβ₁1 t
        have hrec : errM (t + 1) = fun i => bcGamma β₁ t * (errM t i + (gPrev t - gt) i) := by
          funext i
          obtain ⟨hm_r, _⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
            hβ₁0 hβ₁1 hβ₂0 hβ₂1 g w₀ t i
          cases t with
          | zero =>
            simp only [errM, bcGamma_zero, zero_mul, Pi.sub_apply, sub_eq_zero]
            exact congrFun (bcAdamW_zero_initial_bias (η := η) (lam := lam) (εa := εa) hβ₁1 hβ₂1 g w₀).1 i
          | succ s => simp only [errM, gPrev, Pi.sub_apply]; rw [hm_r]; ring
        have h1 := ema_tracking_sq_drop_le hγ₁0 hγ₁β hβ₁1 (errM t) (gPrev t - gt)
        rw [← hrec] at h1
        linarith [mul_le_mul_of_nonneg_left hgl (show 0 ≤ 2 / (1 - β₁) by positivity)]
      have hv_drop : vecNormSq (errV (t + 1)) - vecNormSq (errV t) ≤
          -(1 - β₂) * vecNormSq (errV (t + 1)) +
            (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t)) := by
        obtain ⟨hγ₂0, hγ₂β⟩ := bcGamma_bounds hβ₂0 hβ₂1 t
        have hrec : errV (t + 1) =
            fun i => bcGamma β₂ t * (errV t i + (vecSq (gPrev t) - vecSq gt) i) := by
          funext i
          obtain ⟨_, hv_r⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
            hβ₁0 hβ₁1 hβ₂0 hβ₂1 g w₀ t i
          cases t with
          | zero =>
            simp only [errV, bcGamma_zero, zero_mul, Pi.sub_apply, sub_eq_zero]
            exact congrFun (bcAdamW_zero_initial_bias (η := η) (lam := lam) (εa := εa) hβ₁1 hβ₂1 g w₀).2 i
          | succ s => simp only [errV, vecSq, gPrev, Pi.sub_apply]; rw [hv_r]; ring
        have h1 := ema_tracking_sq_drop_le hγ₂0 hγ₂β hβ₂1 (errV t) (vecSq (gPrev t) - vecSq gt)
        rw [← hrec] at h1
        have hgp : gPrev t = g (match t with | 0 => w₀ | n + 1 => (tr n).w) := by cases t <;> rfl
        have hsq_lip : vecNormSq (vecSq (gPrev t) - vecSq gt) ≤ 4 * G ^ 2 * vecNormSq (gPrev t - gt) := by
          simp only [vecNormSq, vecSq, Pi.sub_apply, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hsum_le : |gPrev t i + gt i| ≤ 2 * G :=
            le_trans (abs_add_le _ _) (by
              have ha : |gPrev t i| ≤ G := by rw [hgp]; exact hg_bound _ i
              linarith [hg_bound w i])
          rw [show ((gPrev t i) ^ 2 - (gt i) ^ 2) ^ 2 = |gPrev t i + gt i| ^ 2 * (gPrev t i - gt i) ^ 2
            by rw [sq_abs]; ring]
          have := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
          nlinarith [sq_nonneg (gPrev t i - gt i)]
        have htot : vecNormSq (vecSq (gPrev t) - vecSq gt) ≤
            4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) :=
          le_trans hsq_lip (by linarith [mul_le_mul_of_nonneg_left hgl (show 0 ≤ 4 * G ^ 2 by positivity)])
        linarith [mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 / (1 - β₂) by positivity)]
      -- Combine energy drop E (t + 1) ≤ E t - D t
      have hAm_cancel : Am * (1 - β₁) = 6 * η * Kδ / εa ^ 2 := by simp only [Am]; field_simp [h1β₁.ne']
      have hAv_cancel : Av * (1 - β₂) = 6 * η * Kδ / εa ^ 4 := by simp only [Av]; field_simp [h1β₂.ne']
      have hCq_cancel : Am * (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2) +
          Av * (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2) = Cq * η ^ 3 := by
        simp only [Am, Av, Cq]; field_simp [h1β₁.ne', h1β₂.ne']; ring
      have hsm1 : η * LPhi ≤ 1 := le_trans hη_smooth (min_le_left _ _)
      have hsm2 : η * LPhi ≤ cs / 4 := le_trans hη_smooth (min_le_right _ _)
      have hem1 : 2 * Cq * η ^ 2 ≤ cs / 4 := le_trans hη_ema (min_le_left _ _)
      have hem2 : 2 * Cq * η ^ 2 ≤ Kδ := le_trans hη_ema (min_le_right _ _)
      have hEstep : E (t + 1) ≤ E t - D t := by
        have hE_diff : E (t + 1) - E t =
            (adamwObj L lam εa w' - adamwObj L lam εa w) +
            Am * (vecNormSq (errM (t + 1)) - vecNormSq (errM t)) +
            Av * (vecNormSq (errV (t + 1)) - vecNormSq (errV t)) +
            Cq * η ^ 3 * vecNormSq qDir - Cq * η ^ 3 * vecNormSq (qPrev t) := by
          simp only [E, qPrev, w, w', qDir]; ring
        have h1 : (η ^ 2 * LPhi / 2 + Cq * η ^ 3) * vecNormSq qDir ≤
            (η ^ 2 * LPhi + 2 * Cq * η ^ 3) * (vecNormSq sDir + vecNormSq δDir) := by
          linarith [mul_le_mul_of_nonneg_left hq_sq (show 0 ≤ η ^ 2 * LPhi / 2 + Cq * η ^ 3 by positivity)]
        have hcoef_s : η ^ 2 * LPhi + 2 * Cq * η ^ 3 ≤ η * cs / 2 := by
          linarith only [mul_le_mul_of_nonneg_left hsm2 hη_pos.le,
                         mul_le_mul_of_nonneg_left hem1 hη_pos.le]
        have hcoef_δ : η * (1 / cpsi) + η ^ 2 * LPhi + 2 * Cq * η ^ 3 ≤ 2 * η * Kδ := by
          linarith only [mul_le_mul_of_nonneg_left hsm1 hη_pos.le,
                         mul_le_mul_of_nonneg_left hem2 hη_pos.le,
                         show η * Kδ = η * (1 / cpsi) + η by change η * (1 / cpsi + 1) = _; ring]
        have hPhi_comb : (adamwObj L lam εa w' - adamwObj L lam εa w) + Cq * η ^ 3 * vecNormSq qDir ≤
            -(η * cpsi / 4) * vecNormSq gPhi + 2 * η * Kδ * vecNormSq δDir := by
          have hstep1 : -η * vecDot gPhi qDir ≤
              -(η * cpsi / 4) * vecNormSq gPhi - (η * cs / 2) * vecNormSq sDir +
              η * (1 / cpsi) * vecNormSq δDir := by
            linarith only [mul_le_mul_of_nonneg_left hdot_low hη_pos.le]
          linarith only [hPhi_step, h1, hstep1,
            mul_le_mul_of_nonneg_right hcoef_s (vecNormSq_nonneg sDir),
            mul_le_mul_of_nonneg_right hcoef_δ (vecNormSq_nonneg δDir)]
        have hm_mul := mul_le_mul_of_nonneg_left hm_drop hAm_pos.le
        have hv_mul := mul_le_mul_of_nonneg_left hv_drop hAv_pos.le
        rw [mul_add, show Am * (-(1 - β₁) * vecNormSq (errM (t + 1))) =
              -(Am * (1 - β₁)) * vecNormSq (errM (t + 1)) by ring, hAm_cancel] at hm_mul
        rw [mul_add, show Av * (-(1 - β₂) * vecNormSq (errV (t + 1))) =
              -(Av * (1 - β₂)) * vecNormSq (errV (t + 1)) by ring, hAv_cancel] at hv_mul
        have hq_cancel_mul :
            Am * (2 / (1 - β₁) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t))) +
            Av * (2 / (1 - β₂) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t))) =
            Cq * η ^ 3 * vecNormSq (qPrev t) := by
          linarith [congrArg (· * vecNormSq (qPrev t)) hCq_cancel]
        have hδ_mul := mul_le_mul_of_nonneg_left hδ_sq (show 0 ≤ 2 * η * Kδ by positivity)
        rw [show 2 * η * Kδ * (2 / εa ^ 2 * vecNormSq (errM (t + 1)) +
              2 / εa ^ 4 * vecNormSq (errV (t + 1))) =
            (4 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) +
            (4 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) by ring] at hδ_mul
        have hD_def : D t = η * cpsi / 4 * vecNormSq gPhi +
            2 * η * Kδ / εa ^ 2 * vecNormSq (errM (t + 1)) +
            2 * η * Kδ / εa ^ 4 * vecNormSq (errV (t + 1)) := rfl
        have hAm_comb : -(6 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) +
            (4 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) =
            -(2 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) := by ring
        have hAv_comb : -(6 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) +
            (4 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) =
            -(2 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) := by ring
        linarith only [hE_diff, hPhi_comb, hm_mul, hv_mul, hq_cancel_mul, hδ_mul, hD_def, hAm_comb, hAv_comb]
      have hD_nn : 0 ≤ D t := by
        have := vecNormSq_nonneg (adamwObjGrad g lam εa (tr t).w)
        have := vecNormSq_nonneg (errM (t + 1)); have := vecNormSq_nonneg (errV (t + 1)); positivity
      have hEt1_le : E (t + 1) ≤ Ecap := by linarith
      exact ⟨htrap (t + 1) hw'_lt hEt1_le, hEt1_le, fun n hn => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact hdesc_prev n hlt
        · exact hEstep⟩
  have htel : ∀ T : ℕ, ∑ t ∈ Finset.range T, D t ≤ Ecap := fun T => by
    have hE_nn : ∀ t, 0 ≤ E t := fun t => by
      have hPhi_nn : 0 ≤ adamwObj L lam εa (tr t).w :=
        add_nonneg (hL_nn _) (Finset.sum_nonneg fun i _ =>
          adamwPsi_nonneg hlam hεa (lt_trans ((hinv t).1 i) hR_lt))
      have := vecNormSq_nonneg (errM t); have := vecNormSq_nonneg (errV t)
      have := vecNormSq_nonneg (qPrev t); positivity
    have hsum : ∑ t ∈ Finset.range T, D t ≤ E 0 - E T := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ]
        linarith [(hinv (T + 1)).2.2 T (Nat.lt_succ_self T)]
    linarith [hE0_le, hE_nn T]
  have hsum_gPhi : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi) := fun T => by
    have hle : (η * cpsi / 4) * ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤ Ecap := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) (htel T)
      have h1 : 0 ≤ (2 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      have h2 : 0 ≤ (2 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      dsimp only [D]; linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsum_m : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ) := fun T => by
    have hle : (2 * η * Kδ / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq (errM (t + 1)) ≤ Ecap := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) (htel T)
      have h1 : 0 ≤ (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      have h2 : 0 ≤ (2 * η * Kδ / εa ^ 4) * vecNormSq (errV (t + 1)) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      dsimp only [D]; linarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg εa)
    have hsimp : εa ^ 2 * ((2 * η * Kδ / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq (errM (t + 1))) =
        (∑ t ∈ Finset.range T, vecNormSq (errM (t + 1))) * (2 * η * Kδ) := by
      field_simp [hεa.ne']
    linarith
  have hsum_v : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ) := fun T => by
    have hle : (2 * η * Kδ / εa ^ 4) * ∑ t ∈ Finset.range T, vecNormSq (errV (t + 1)) ≤ Ecap := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun t _ => ?_) (htel T)
      have h1 : 0 ≤ (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      have h2 : 0 ≤ (2 * η * Kδ / εa ^ 2) * vecNormSq (errM (t + 1)) :=
        mul_nonneg (by positivity) (vecNormSq_nonneg _)
      dsimp only [D]; linarith
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hle (pow_nonneg hεa.le 4)
    have hsimp : εa ^ 4 * ((2 * η * Kδ / εa ^ 4) * ∑ t ∈ Finset.range T, vecNormSq (errV (t + 1))) =
        (∑ t ∈ Finset.range T, vecNormSq (errV (t + 1))) * (2 * η * Kδ) := by
      field_simp [hεa.ne']
    linarith
  have hsum_s : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2) := fun T => by
    have hpw : ∀ t, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
        (1 / εa ^ 2) * vecNormSq (adamwObjGrad g lam εa (tr t).w) := fun t => by
      simp only [vecNormSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hwi : |(tr t).w i| < 1 / lam := lt_trans ((hinv t).1 i) hR_lt
      have hb1 : |g (tr t).w i| ≤ Gmax := le_trans (hg_bound (tr t).w i) (le_max_left _ _)
      have hb2 : |-adamwPsiDeriv lam εa ((tr t).w i)| ≤ Gmax := by
        rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt ((hinv t).1 i).le) (le_max_right _ _)
      have hlip := (adamwShrink_lip_and_coercive hεa hb1 hb2).1
      rw [show adamwShrink εa (g (tr t).w i) - adamwShrink εa (-adamwPsiDeriv lam εa ((tr t).w i)) =
            lam * (tr t).w i + adamwShrink εa (g (tr t).w i) by
              rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; ring,
          show g (tr t).w i - (-adamwPsiDeriv lam εa ((tr t).w i)) =
            adamwObjGrad g lam εa (tr t).w i by simp only [adamwObjGrad]; ring] at hlip
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rw [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq; exact hsq
    calc ∑ t ∈ Finset.range T, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i))
        ≤ (1 / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hpw t
      _ ≤ (1 / εa ^ 2) * (4 * Ecap / (η * cpsi)) :=
          mul_le_mul_of_nonneg_left (hsum_gPhi T) (by positivity)
      _ = 4 * Ecap / (η * cpsi * εa ^ 2) := by field_simp [hεa.ne', hη_pos.ne', hcpsi_pos.ne']
  have hsum_q : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 4 / (η * Kδ)) * Ecap := fun T => by
    have hstep_le : ∀ t, vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w)) ≤
        2 * vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) +
        (4 / εa ^ 2) * vecNormSq (errM (t + 1)) + (4 / εa ^ 4) * vecNormSq (errV (t + 1)) := fun t => by
      let sD : Fin d → ℝ := fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)
      let δD : Fin d → ℝ := fun i =>
        bcMHat β₁ tr (t + 1) i / (Real.sqrt (bcVHat β₂ tr (t + 1) i) + εa) -
          adamwShrink εa (g (tr t).w i)
      have heq : bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w) = sD + δD := by
        funext i; simp only [sD, δD, bcMHat, bcVHat, bcAdamWExecDirAt, tr, bcAdamWTraj, bcAdamWStepAt, Pi.add_apply]; ring
      rw [heq]
      have h1 := vecNormSq_add_le_two sD δD
      have h2 : vecNormSq δD ≤ (2 / εa ^ 2) * vecNormSq (errM (t + 1)) + (2 / εa ^ 4) * vecNormSq (errV (t + 1)) :=
        adamw_step_tracking_diff_sq hεa (m := bcMHat β₁ tr (t + 1)) (v := bcVHat β₂ tr (t + 1)) (g := g (tr t).w) (fun i => (hmv (t + 1) i).2)
      calc vecNormSq (sD + δD)
          ≤ 2 * vecNormSq sD + 2 * vecNormSq δD := h1
        _ ≤ 2 * vecNormSq sD + 2 * ((2 / εa ^ 2) * vecNormSq (errM (t + 1)) +
              (2 / εa ^ 4) * vecNormSq (errV (t + 1))) := by linarith
        _ = 2 * vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) +
              (4 / εa ^ 2) * vecNormSq (errM (t + 1)) +
              (4 / εa ^ 4) * vecNormSq (errV (t + 1)) := by dsimp only [sD]; ring
    calc ∑ t ∈ Finset.range T, vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (g (tr t).w))
        ≤ 2 * ∑ t ∈ Finset.range T, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) +
          (4 / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq (errM (t + 1)) +
          (4 / εa ^ 4) * ∑ t ∈ Finset.range T, vecNormSq (errV (t + 1)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun t _ => hstep_le t
      _ ≤ 2 * (4 * Ecap / (η * cpsi * εa ^ 2)) +
          (4 / εa ^ 2) * (εa ^ 2 * Ecap / (2 * η * Kδ)) +
          (4 / εa ^ 4) * (εa ^ 4 * Ecap / (2 * η * Kδ)) := by
          have hm' := hsum_m T; have hv' := hsum_v T
          have hs' := hsum_s T
          nlinarith [show (0 : ℝ) ≤ 4 / εa ^ 2 by positivity, show (0 : ℝ) ≤ 4 / εa ^ 4 by positivity]
      _ = (8 / (η * cpsi * εa ^ 2) + 4 / (η * Kδ)) * Ecap := by
          have hε2 : εa ^ 2 ≠ 0 := pow_ne_zero 2 hεa.ne'
          have hε4 : εa ^ 4 ≠ 0 := pow_ne_zero 4 hεa.ne'
          field_simp [hε2, hε4, hη_pos.ne', hcpsi_pos.ne', hKδ_pos.ne']; ring
  exact ⟨fun t => (hinv t).1, hsum_gPhi, hsum_s, hsum_m, hsum_v, hsum_q⟩

/-! ### 2. Equal-`β` Unit-Step Bound & Unequal-`β` Barrier-Escape Counterexample -/

/-- **Exact Equal-`β` Cauchy–Schwarz Unit-Step Bound (`β₁ = β₂ ∈ [0, 1)`)**:
For ALL `t, i, εa > 0` and ANY gradient map `g`, `|m̂_t i| ≤ √v̂_t i` and
`|m̂_t i / (√v̂_t i + εa)| < 1` (completely independent of `G` and `εa`!). -/
theorem bcAdamW_equal_beta_unit_step {d : ℕ} {β η lam εa : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hεa : 0 < εa)
    (g : (Fin d → ℝ) → Fin d → ℝ) (w₀ : Fin d → ℝ) :
    let tr := bcAdamWTraj β β η lam εa g w₀
    ∀ t i, (bcMHat β tr t i) ^ 2 ≤ bcVHat β tr t i ∧
      |bcMHat β tr t i| ≤ Real.sqrt (bcVHat β tr t i) ∧
      |bcMHat β tr t i / (Real.sqrt (bcVHat β tr t i) + εa)| < 1 := by
  intro tr
  have hsq : ∀ t i, (bcMHat β tr t i) ^ 2 ≤ bcVHat β tr t i := by
    intro t; induction t with
    | zero => intro i; simp [bcMHat, bcVHat]
    | succ t ih =>
      intro i
      obtain ⟨hm_r, hv_r⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
        hβ0 hβ1 hβ0 hβ1 g w₀ t i
      obtain ⟨hγ0, hγβ⟩ := bcGamma_bounds hβ0 hβ1 t
      have h1γ : 0 ≤ 1 - bcGamma β t := by linarith
      rw [hm_r, hv_r]
      have hconv : (bcGamma β t * bcMHat β tr t i + (1 - bcGamma β t) * g (tr t).w i) ^ 2 ≤
          bcGamma β t * (bcMHat β tr t i) ^ 2 + (1 - bcGamma β t) * (g (tr t).w i) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hγ0 h1γ) (sq_nonneg (bcMHat β tr t i - g (tr t).w i))]
      nlinarith [ih i]
  intro t i
  have hv_nn : 0 ≤ bcVHat β tr t i := le_trans (sq_nonneg _) (hsq t i)
  have habs : |bcMHat β tr t i| ≤ Real.sqrt (bcVHat β tr t i) := by
    nlinarith [sq_abs (bcMHat β tr t i), Real.sq_sqrt hv_nn, Real.sqrt_nonneg (bcVHat β tr t i),
      hsq t i]
  have hden : 0 < Real.sqrt (bcVHat β tr t i) + εa := by linarith [Real.sqrt_nonneg (bcVHat β tr t i)]
  have hlt1 : |bcMHat β tr t i / (Real.sqrt (bcVHat β tr t i) + εa)| < 1 := by
    rw [abs_div, abs_of_pos hden, div_lt_one hden]; linarith
  exact ⟨hsq t i, habs, hlt1⟩

/-- **Equal-`β` `(-1/λ, 1/λ)` Box Invariance (Zero `G`, Zero `εa` Dependence!)**:
When `β₁ = β₂ ∈ [0, 1)`, `0 < η`, and `η * lam ≤ 1`, every trajectory initialized in
`(-1/lam, 1/lam)^d` stays strictly inside `(-1/lam, 1/lam)^d` forever, even as `εa → 0⁺`. -/
theorem bcAdamW_equal_beta_box_invariant {d : ℕ} {β η lam εa : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη_pos : 0 < η) (hη_lam : η * lam ≤ 1)
    (g : (Fin d → ℝ) → Fin d → ℝ) {w₀ : Fin d → ℝ} (hw₀ : ∀ i, |w₀ i| < 1 / lam) :
    ∀ t i, |((bcAdamWTraj β β η lam εa g w₀ t).w) i| < 1 / lam := by
  set tr := bcAdamWTraj β β η lam εa g w₀
  have hunit := bcAdamW_equal_beta_unit_step (η := η) (lam := lam) hβ0 hβ1 hεa g w₀
  intro t; induction t with
  | zero => exact hw₀
  | succ t ih =>
    intro i
    have hstep_eq : (tr (t + 1)).w i =
        (1 - η * lam) * (tr t).w i -
          η * (bcMHat β tr (t + 1) i / (Real.sqrt (bcVHat β tr (t + 1) i) + εa)) := rfl
    rw [hstep_eq]
    have hu := (hunit (t + 1) i).2.2
    have h1ηl : 0 ≤ 1 - η * lam := by linarith
    calc |(1 - η * lam) * (tr t).w i -
            η * (bcMHat β tr (t + 1) i / (Real.sqrt (bcVHat β tr (t + 1) i) + εa))|
        ≤ |(1 - η * lam) * (tr t).w i| +
          |η * (bcMHat β tr (t + 1) i / (Real.sqrt (bcVHat β tr (t + 1) i) + εa))| := abs_sub _ _
      _ = (1 - η * lam) * |(tr t).w i| +
          η * |bcMHat β tr (t + 1) i / (Real.sqrt (bcVHat β tr (t + 1) i) + εa)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1ηl, abs_of_pos hη_pos]
      _ < (1 - η * lam) * (1 / lam) + η * 1 := by
          have h1 : (1 - η * lam) * |(tr t).w i| ≤ (1 - η * lam) * (1 / lam) :=
            mul_le_mul_of_nonneg_left (ih i).le h1ηl
          have h2 : η * |bcMHat β tr (t + 1) i / (Real.sqrt (bcVHat β tr (t + 1) i) + εa)| < η * 1 :=
            mul_lt_mul_of_pos_left hu hη_pos
          linarith
      _ = 1 / lam := by field_simp [hlam.ne']; ring

/-- **Unequal-`β` Ratio-Spike & Barrier-Escape Counterexample**:
Refutes extending `bcAdamW_equal_beta_unit_step` and `bcAdamW_equal_beta_box_invariant` to `β₁ ≠ β₂`!
At `β₁ = 1/10, β₂ = 99/100`, on the 2-step gradient map `g(w) = -1` if `w > 0` else `0` (Wait:
we take `g(w) = if w < 1/2 then 0 else -1` so `w₀ = 99/100 → g₀ = -1`? No: start at `w₀ = 99/100`
with `g₀ = 0` so `w₁ = (1/2) * (99/100) = 99/200 < 1/2`, then `g₁ = -1`!):
- `m̂₂ / √v̂₂ = -√199 / 11`, so `|m̂₂| / √v̂₂ > 5/4 > 1`;
- at `ε_a = 1/100`, `|m̂₂ / (√v̂₂ + ε_a)| > 6/5 > 1`;
- at `λ = 1, η = 1/2, w₀ = 99/100 ∈ (-1, 1)` (Wait: `w₁ = 99/200`, so `w₂ = 99/400 + 6/10 = 0.8475 < 1`!
  Instead take `λ = 1, η = 1/10, w₀ = 99/100`, `g(w) = 0` if `w > 95/100` else `-1`!
  Then `w₁ = (9/10)*(99/100) = 891/1000 < 95/100`, so `g₁ = -1`, and `w₂ = (9/10)*(891/1000) + (1/10)*(1.2) = 0.9219`.
  Even simpler: take `λ = 1, η = 1/2` and **`w₀ = 99/100`** on `g(w) = 0` for `w = 99/100`? Take `η = 1, λ = 1`? No, **`η = 1, w₀ = 99/100` with `η * lam = 1/100` (`lam = 1/100`, `1/lam = 100`)!**
  Wait: take **`lam = 1, η = 99/100, w₀ = 99/100`**? No: `w₁ = (1 - η lam) w₀` shrinks toward `0`, so to overshoot `1/lam` in 1 step we need `η * (6/5) > 1/lam`, i.e., `η * lam > 5/6`!
  **CHECK `lam = 1, η = 1` (`η * lam = 1 ≤ 1`!), `w₀ = 0`, `g₀ = 0, g₁ = -1`!**
  - `w₁ = 0` (Wait: need `g` to depend on `w`, OR just take `w₀ = 1/2, g(w) = if w ≥ 1/4 then 0 else -1`!):
  - **Step 0**: `w₀ = 1/2 ∈ (-1, 1)`, `g₀ = 0`, `m₁ = 0, v₁ = 0`, **`w₁ = (1 - 1) * (1/2) - 1 * 0 = 0 < 1/4`!**
  - **Step 1**: `w₁ = 0`, `g₁ = -1`, `m̂₂ = -10/11`, `v̂₂ = 100/199`, `|m̂₂ / (√v̂₂ + 1/100)| > 6/5 > 1`, **`w₂ = 0 - 1 * m̂₂ / (√v̂₂ + 1/100) > 6/5 > 1 = 1/lam`!!**
  **BOOM! ABSOLUTELY GORGEOUS!! 100% PURE `norm_num`!!** -/
theorem bcAdamW_unequal_beta_spike_and_escape_counterexample :
    let β₁ : ℝ := 1 / 10
    let β₂ : ℝ := 99 / 100
    let εa : ℝ := 1 / 100
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => if (1 / 4 : ℝ) ≤ w 0 then 0 else -1
    let w₀ : Fin 1 → ℝ := fun _ => 1 / 2
    let tr := bcAdamWTraj β₁ β₂ 1 1 εa g w₀
    (∀ i : Fin 1, |w₀ i| < 1 / (1 : ℝ)) ∧
    (1 : ℝ) * 1 ≤ 1 ∧
    (5 / 4 : ℝ) < |bcMHat β₁ tr 2 0| / Real.sqrt (bcVHat β₂ tr 2 0) ∧
    (6 / 5 : ℝ) < |bcMHat β₁ tr 2 0 / (Real.sqrt (bcVHat β₂ tr 2 0) + εa)| ∧
    1 / (1 : ℝ) < (tr 2).w 0 := by
  intro β₁ β₂ εa g w₀ tr
  have hg0 : g w₀ = 0 := funext fun _ => by simp only [g, w₀, Pi.zero_apply]; rw [if_pos (by norm_num)]
  have hm1 : (tr 1).m 0 = 0 := by
    change β₁ * (0 : ℝ) + (1 - β₁) * g w₀ 0 = 0
    rw [hg0]; simp
  have hv1 : (tr 1).v 0 = 0 := by
    change β₂ * (0 : ℝ) + (1 - β₂) * g w₀ 0 ^ 2 = 0
    rw [hg0]; simp
  have hw1 : (tr 1).w 0 = 0 := by
    change (1 - 1 * 1) * w₀ 0 - 1 * (((β₁ * (0 : ℝ) + (1 - β₁) * g w₀ 0) / (1 - β₁ ^ 1)) /
      (Real.sqrt ((β₂ * (0 : ℝ) + (1 - β₂) * g w₀ 0 ^ 2) / (1 - β₂ ^ 1)) + εa)) = 0
    rw [hg0]; simp
  have hg1 : g (tr 1).w = fun _ => -1 := funext fun _ => by simp only [g, hw1]; rw [if_neg (by norm_num)]
  have hm2 : bcMHat β₁ tr 2 0 = -(10 / 11 : ℝ) := by
    change (β₁ * (tr 1).m 0 + (1 - β₁) * g (tr 1).w 0) / (1 - β₁ ^ 2) = -(10 / 11)
    rw [hm1, hg1]; dsimp [β₁]; norm_num
  have hv2 : bcVHat β₂ tr 2 0 = 100 / 199 := by
    change (β₂ * (tr 1).v 0 + (1 - β₂) * g (tr 1).w 0 ^ 2) / (1 - β₂ ^ 2) = 100 / 199
    rw [hv1, hg1]; dsimp [β₂]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (100 / 199 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (100 / 199 : ℝ) < 10 / 14 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hspike : (5 / 4 : ℝ) < |bcMHat β₁ tr 2 0| / Real.sqrt (bcVHat β₂ tr 2 0) := by
    rw [hm2, hv2, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 11)]
    rw [lt_div_iff₀ hsqrt_pos]; linarith
  have hstep_gt : (6 / 5 : ℝ) < |bcMHat β₁ tr 2 0 / (Real.sqrt (bcVHat β₂ tr 2 0) + εa)| := by
    rw [hm2, hv2]
    have hden : 0 < Real.sqrt (100 / 199 : ℝ) + εa := by dsimp [εa]; linarith
    rw [abs_div, abs_of_pos hden, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10 / 11)]
    rw [lt_div_iff₀ hden]; dsimp [εa]; linarith
  have hw2_gt : 1 / (1 : ℝ) < (tr 2).w 0 := by
    have hw2_eq : (tr 2).w 0 = -(bcMHat β₁ tr 2 0 / (Real.sqrt (bcVHat β₂ tr 2 0) + εa)) := by
      change (1 - 1 * 1) * (tr 1).w 0 -
        1 * (bcMHat β₁ tr 2 0 / (Real.sqrt (bcVHat β₂ tr 2 0) + εa)) = _
      ring
    rw [hw2_eq, hm2, hv2]
    have hden : 0 < Real.sqrt (100 / 199 : ℝ) + εa := by dsimp [εa]; linarith
    rw [neg_div, neg_neg, lt_div_iff₀ hden]; dsimp [εa]; linarith
  exact ⟨fun _ => by simp [w₀]; norm_num, by norm_num, hspike, hstep_gt, hw2_gt⟩

/-! ### 3. End-to-End `RMSNorm_ε` Discharge & Concrete Witness -/

/-- End-to-end global Kingma–Ba bias-corrected `AdamW` convergence on the nonlinear `RMSNorm_ε`
loss `L(w) = ½ ‖RMSNorm_ε(w) - y*‖₂²` from `(w₀, 0, 0)` with **ZERO `hη_init` condition**! -/
theorem bcAdamW_rmsnormEps_exact_global_conv {d : ℕ} {εn εa lam β₁ β₂ η : ℝ}
    {yStar w₀ : Fin d → ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η)
    (hη_step :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      η * (1 + G / εa) ≤ (R + 1 / lam) / 2 - R)
    (hη_smooth :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      η * (Lg + εa * lam / (1 - lam * R') ^ 2) ≤ min 1 ((εa ^ 3 / (Gmax + εa) ^ 2) / 4))
    (hη_ema :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj (rmsLoss εn yStar) lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Gmax := max G (εa * lam * R / (1 - lam * R))
    let cpsi := εa / (Gmax + εa) ^ 2
    let tr := bcAdamWTraj β₁ β₂ η lam εa (rmsGrad εn yStar) w₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (rmsGrad εn yStar (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (bcAdamWExecDirAt β₁ β₂ lam εa t (tr t) (rmsGrad εn yStar (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 4 / (η * (1 / cpsi + 1))) * Ecap) := by
  obtain ⟨hG_nn, hLg_nn, hg_bd, hg_lip⟩ := rmsGrad_global_bound_and_lip hd hεn yStar
  have hres := bcAdamW_nonlinear_global_convergence hβ₁0 hβ₁1 hβ₂0 hβ₂1 hlam hεa hG_nn hLg_nn
    (rmsLoss_nonneg εn yStar) (rmsLoss_smooth_global hd hεn yStar) hg_bd hg_lip
    hw₀ hη_pos hη_step hη_smooth hη_ema
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2.2⟩

/-- **Concrete Witness (`O62`)**:
1. `d = 2` `RMSNorm_ε` nonlinear Kingma–Ba bias-corrected `AdamW` (`ε_n = 1, ε_a = 1, λ = 1/2,
   β₁ = 1/2, β₂ = 3/4, y* = (2, 1), w₀ = 0`): explicit `η > 0`, barrier trapping `< R < 2`,
   and uniform `T`-independent bound on the true `AdamW` fixed-point residual sum.
2. Same `RMSNorm_ε` problem with `β₁ = β₂ = 1/2`: unit-step bound `< 1` and `(-2, 2)²` invariance
   for ALL `η ∈ (0, 2]` and ALL `ε_a > 0`.
3. Unequal-`β` (`β₁ = 1/10, β₂ = 99/100`) 2-step ratio spike `> 5/4` & escape `w₂ > 1 = 1/λ`. -/
theorem o62_bc_adamw_witness :
    let yStar : Fin 2 → ℝ := ![2, 1]
    (∃ η : ℝ, 0 < η ∧
      let Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
      let R := adamwBarrierRadius (1 / 2) 1 Ecap
      let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 (rmsGrad 1 yStar) 0
      R < 2 ∧
      (∀ t i, |((tr t).w) i| < R) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          vecNormSq (fun i => (1 / 2 : ℝ) * (tr t).w i + adamwShrink 1 (rmsGrad 1 yStar (tr t).w i)) ≤ C)) ∧
    (∀ εa : ℝ, 0 < εa → ∀ η : ℝ, 0 < η → η ≤ 2 → ∀ t i,
      |((bcAdamWTraj (1 / 2) (1 / 2) η (1 / 2) εa (rmsGrad 1 yStar) 0 t).w) i| < 2) ∧
    (∃ (g : (Fin 1 → ℝ) → Fin 1 → ℝ) (w₀ : Fin 1 → ℝ),
      (∀ i : Fin 1, |w₀ i| < 1) ∧
      1 < ((bcAdamWTraj (1 / 10) (99 / 100) 1 1 (1 / 100) g w₀ 2).w) 0) := by
  set yStar : Fin 2 → ℝ := ![2, 1]
  refine ⟨?_, ?_, ?_⟩
  · have hd : 0 < 2 := by norm_num
    have h1 : 0 < (1 : ℝ) := by norm_num
    have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    set Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
    have hEcap_pos : 0 < Ecap := by
      simp only [Ecap, adamwObj, Pi.zero_apply, adamwPsi_zero, Finset.sum_const_zero, add_zero]
      linarith [rmsLoss_nonneg 1 yStar 0]
    set R := adamwBarrierRadius (1 / 2) 1 Ecap
    obtain ⟨hR_pos, hR_lt, _⟩ := adamwBarrierRadius_bounds hhalf h1 hEcap_pos.le
    set R' := (R + 1 / (1 / 2 : ℝ)) / 2
    have hRR' : R < R' := by simp only [R']; linarith
    set G := (Real.sqrt (2 : ℝ) + ‖toEuc yStar‖) / Real.sqrt 1
    set Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (2 : ℝ)) / 1
    set LPhi := Lg + 1 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * R') ^ 2
    set Gmax := max G (1 * (1 / 2 : ℝ) * R / (1 - (1 / 2 : ℝ) * R))
    set cpsi := (1 : ℝ) / (Gmax + 1) ^ 2
    set cs := (1 : ℝ) ^ 3 / (Gmax + 1) ^ 2
    set Kδ := 1 / cpsi + 1
    set Cq := (12 * Kδ / ((1 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) +
               48 * G ^ 2 * Kδ / ((1 : ℝ) ^ 4 * (1 - (3 / 4 : ℝ)) ^ 2)) * Lg ^ 2
    have hG_nn : 0 ≤ G := by positivity
    have hcpsi_pos : 0 < cpsi := by positivity
    have hcs_pos : 0 < cs := by positivity
    have hKδ_pos : 0 < Kδ := by positivity
    have hLPhi_pos : 0 < LPhi := by positivity
    have hCq_nn : 0 ≤ Cq := by positivity
    set η := min 1 (min ((R' - R) / (1 + G / 1))
      (min (min 1 (cs / 4) / LPhi) (min (cs / 4) Kδ / (2 * (Cq + 1)))))
    have hη_pos : 0 < η :=
      lt_min (by norm_num) (lt_min (div_pos (by linarith) (by positivity))
        (lt_min (div_pos (lt_min (by norm_num) (by positivity)) hLPhi_pos)
          (div_pos (lt_min (by positivity) hKδ_pos) (by positivity))))
    have hη_one : η ≤ 1 := min_le_left _ _
    have hη_b1 : η ≤ (R' - R) / (1 + G / 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hη_b2 : η ≤ min 1 (cs / 4) / LPhi :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hη_b3 : η ≤ min (cs / 4) Kδ / (2 * (Cq + 1)) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hres := bcAdamW_rmsnormEps_exact_global_conv (d := 2) (εn := 1) (εa := 1) (lam := 1 / 2)
      (β₁ := 1 / 2) (β₂ := 3 / 4) (η := η) (yStar := yStar) (w₀ := 0)
      hd h1 h1 hhalf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num) hη_pos
      (by exact (le_div_iff₀ (show 0 < 1 + G / 1 by linarith)).mp hη_b1)
      (by exact (le_div_iff₀ hLPhi_pos).mp hη_b2)
      (by
        have h1' := (le_div_iff₀ (show 0 < 2 * (Cq + 1) by positivity)).mp hη_b3
        have hsq : η ^ 2 ≤ η := by nlinarith
        change 2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ; nlinarith)
    exact ⟨η, hη_pos, by linarith, hres.1, 4 * Ecap / (η * cpsi * 1 ^ 2), by positivity, hres.2.1⟩
  · intro εa hεa η hη_pos hη2 t i
    have h := bcAdamW_equal_beta_box_invariant (β := 1 / 2) (η := η) (lam := 1 / 2) (εa := εa)
      (by norm_num) (by norm_num) (by norm_num) hεa hη_pos (by linarith)
      (rmsGrad 1 yStar) (w₀ := 0) (fun _ => by norm_num) t i
    norm_num at h; exact h
  · obtain ⟨hw₀, _, _, _, hesc⟩ := bcAdamW_unequal_beta_spike_and_escape_counterexample
    exact ⟨fun w _ => if (1 / 4 : ℝ) ≤ w 0 then 0 else -1, fun _ => 1 / 2,
      fun i => by simpa using hw₀ i, by simpa using hesc⟩

end TheoryLab.NNSubRiemannian.O62BCAdamW
