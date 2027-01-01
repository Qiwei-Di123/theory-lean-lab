import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O53StochasticAMSGradRKKAndSignGD

/-!
# O60 (`O-3` | `O53` upgrade):
# Non-Delayed Bias-Corrected Stochastic `AMSGrad` Global Non-Convex Convergence,
# `O(1/√T)` Tuned Rate, and Exact Bias-Corrected RKK 3-Cycle Separation

Closes `O53`'s #1 open gap (delayed-only preconditioner & no Kingma–Ba bias correction):

1. **Bias-Corrected Non-Delayed `AMSGrad` (`bcAmsStep`, `bcAmsRun`, `bcAmsState_invariants`)**:
   At step `t` (`0`-indexed, 1-indexed `s = t + 1`), using `g_t = g(ω_t, x_t)`:
   - `m_{t+1} = β₁ m_t + (1 - β₁) g_t`, `m̂_{t+1} = m_{t+1} / (1 - β₁^{t+1})`
   - `v_{t+1} = β₂ v_t + (1 - β₂) g_t²`, `ṽ_{t+1} = v_{t+1} / (1 - β₂^{t+1})`
   - `vh_{t+1} = max(vh_t, ṽ_{t+1})` (non-decreasing, `0 ≤ vh_t ≤ G²`)
   - `p_{t+1} = 1 / (√vh_{t+1} + ε)` (**non-delayed**: depends on `g_t`!)
   - `x_{t+1} = x_t - η * (p_{t+1} * m̂_{t+1})`
   Proves exact cancellation `|m̂_{t+1, i} - m_{t+1, i}| ≤ β₁^{t+1} * G` (independent of `1/(1-β₁)`!).

2. **Global Non-Convex Stochastic Non-Delayed Bias-Corrected `AMSGrad` (`bc_amsgrad_stochastic_nonconvex_conv`)**:
   For ALL `d, n, T ≥ 1`, `β₁, β₂ ∈ [0, 1)`, `ε > 0`, `η > 0`, ANY lower-bounded `L`-smooth
   (possibly non-convex) `f`, and ANY finite-sum unbiased oracle `g` with `|g_j(x)_i| ≤ G` and
   variance `≤ σ²`: decomposes `z_{t+1} - z_t = -η p_t g_t + η (p_t - p_{t+1}) g_t + α η (p_t - p_{t+1}) m_t - η p_{t+1} e_t`,
   so ALL stochastic cross-terms use strictly `F_{t-1}`-measurable `p_t` and vanish identically
   under `O53.expFinNT_cond_zero`, while non-delayedness and bias correction add PURE `O(1 / T)`
   terms (zero `σ²` penalty!), yielding exact `O(1 / (η T) + η σ²)` convergence!

3. **Explicit `O(1 / √T)` Tuned Corollary (`bc_amsgrad_sqrt_T_rate`)**:
   Setting `η = min η_max (1 / √T)` yields explicit `O(1 / √T)` expected stationarity.

4. **Bias-Corrected RKK 3-Cycle Separation (`rkk_bc_adam_wrong_way_drift`, `rkk_bc_amsgrad_rescue`)**:
   From exact zero init `(x₀, v₀) = (0, 0)` on `O53.rkkSeq` (`β₂ = 1/4, ε = 1/10, η = 1`):
   - Bias-corrected non-delayed `Adam` (no `max`) STILL diverges the wrong way (`x_{3k} ≥ k / 10 → +∞`);
   - Bias-corrected non-delayed `AMSGrad` locks `vh_t = 9` for all `t ≥ 1` and converges left (`x_{3k} = -10k / 31 → -∞`).

5. **Concrete Non-Convex Witness (`o60_bc_amsgrad_witness`)**:
   Bundles the exact bias-corrected RKK separation and `f(x) = 2 - cos x₀ - cos x₁` (`d = 2, n = 2`,
   `σ² = 1/4 > 0`, `β₁ = β₂ = 1/2, ε = 1, η = 1/50`, `O(1/T) + 1/10` for all `T ≥ 1`).
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian.O53StochAdam

namespace TheoryLab.NNSubRiemannian.O60BCAMSGrad

/-! ### 1. State, Dynamics & Exact Invariants -/

/-- State of bias-corrected non-delayed `AMSGrad`. -/
@[ext]
structure BCAmsState (d : ℕ) where
  x : Fin d → ℝ
  m : Fin d → ℝ
  v : Fin d → ℝ
  vh : Fin d → ℝ

/-- One step of bias-corrected non-delayed `AMSGrad` (0-indexed `t`, correction `1 - β^(t+1)`). -/
noncomputable def bcAmsStep {d n : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (t : ℕ) (st : BCAmsState d) (j : Fin n) : BCAmsState d :=
  let gt := g j st.x
  let m' : Fin d → ℝ := fun i => β₁ * st.m i + (1 - β₁) * gt i
  let v' : Fin d → ℝ := fun i => β₂ * st.v i + (1 - β₂) * gt i ^ 2
  let mHat : Fin d → ℝ := fun i => m' i / (1 - β₁ ^ (t + 1))
  let vTilde : Fin d → ℝ := fun i => v' i / (1 - β₂ ^ (t + 1))
  let vh' : Fin d → ℝ := fun i => max (st.vh i) (vTilde i)
  let p' : Fin d → ℝ := amsPrec ε vh'
  let x' : Fin d → ℝ := fun i => st.x i - η * (p' i * mHat i)
  ⟨x', m', v', vh'⟩

/-- Recursive trajectory of bias-corrected non-delayed `AMSGrad` from `(x₀, 0, 0, 0)`. -/
noncomputable def bcAmsRun {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) : ℕ → BCAmsState d
  | 0 => ⟨x₀, fun _ => 0, fun _ => 0, fun _ => 0⟩
  | t + 1 =>
    if ht : t < T then
      bcAmsStep g β₁ β₂ ε η t (bcAmsRun g β₁ β₂ ε η x₀ ω t) (ω ⟨t, ht⟩)
    else
      bcAmsRun g β₁ β₂ ε η x₀ ω t

/-- Causality: state at time `k ≤ t.val` does not depend on sample `ω t`. -/
lemma bcAmsRun_update_of_le {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) (t : Fin T) (j : Fin n) :
    ∀ k : ℕ, k ≤ t.val →
      bcAmsRun g β₁ β₂ ε η x₀ (Function.update ω t j) k = bcAmsRun g β₁ β₂ ε η x₀ ω k
  | 0, _ => rfl
  | k + 1, hk => by
    have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans hk t.isLt.le)
    have hne : (⟨k, hkT⟩ : Fin T) ≠ t := fun h => by
      have := congr_arg Fin.val h; dsimp only at this; omega
    simp only [bcAmsRun, hkT, dite_true]
    rw [bcAmsRun_update_of_le g β₁ β₂ ε η x₀ ω t j k (by omega),
        Function.update_of_ne hne]

/-- Exact bias-corrected state invariants: `|m_t| ≤ (1 - β₁^t) G`, `0 ≤ v_t ≤ (1 - β₂^t) G²`,
`0 ≤ vh_t ≤ G²`, and monotone `vh_t ≤ vh_{t+1}`. -/
lemma bcAmsState_invariants {d n T : ℕ} {g : Fin n → (Fin d → ℝ) → (Fin d → ℝ)}
    {β₁ β₂ ε η G : ℝ}
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hG_nn : 0 ≤ G) (hGb : ∀ j x i, |g j x i| ≤ G)
    (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) :
    ∀ t : ℕ,
      (∀ i, |(bcAmsRun g β₁ β₂ ε η x₀ ω t).m i| ≤ (1 - β₁ ^ t) * G) ∧
      (∀ i, 0 ≤ (bcAmsRun g β₁ β₂ ε η x₀ ω t).v i ∧
        (bcAmsRun g β₁ β₂ ε η x₀ ω t).v i ≤ (1 - β₂ ^ t) * G ^ 2) ∧
      (∀ i, 0 ≤ (bcAmsRun g β₁ β₂ ε η x₀ ω t).vh i ∧
        (bcAmsRun g β₁ β₂ ε η x₀ ω t).vh i ≤ G ^ 2) ∧
      (∀ i, (bcAmsRun g β₁ β₂ ε η x₀ ω t).vh i ≤ (bcAmsRun g β₁ β₂ ε η x₀ ω (t + 1)).vh i) := by
  intro t; induction t with
  | zero =>
    refine ⟨fun _ => by simp [bcAmsRun], fun _ => by simp [bcAmsRun],
      fun _ => by simp [bcAmsRun, sq_nonneg], fun i => ?_⟩
    simp only [bcAmsRun]
    split_ifs with h0
    · simp only [bcAmsStep]; exact le_max_left _ _
    · exact le_rfl
  | succ t ih =>
    have hstep_vh : ∀ i, (bcAmsRun g β₁ β₂ ε η x₀ ω (t + 1)).vh i ≤
        (bcAmsRun g β₁ β₂ ε η x₀ ω (t + 2)).vh i := fun i => by
      conv_rhs => rw [bcAmsRun]
      split_ifs with h1
      · simp only [bcAmsStep]; exact le_max_left _ _
      · exact le_rfl
    by_cases ht : t < T
    · have hst : bcAmsRun g β₁ β₂ ε η x₀ ω (t + 1) =
          bcAmsStep g β₁ β₂ ε η t (bcAmsRun g β₁ β₂ ε η x₀ ω t) (ω ⟨t, ht⟩) := by
        rw [bcAmsRun]; simp only [ht, dite_true]
      have h1m2 : 0 < 1 - β₂ ^ (t + 1) := by
        have : β₂ ^ (t + 1) < 1 := pow_lt_one₀ hβ2_0 hβ2_1 (Nat.succ_ne_zero t); linarith
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, hstep_vh⟩
      · rw [hst]; dsimp only [bcAmsStep]
        have hm := ih.1 i
        have hg := hGb (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i
        calc |β₁ * (bcAmsRun g β₁ β₂ ε η x₀ ω t).m i + (1 - β₁) * g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i|
            ≤ |β₁ * (bcAmsRun g β₁ β₂ ε η x₀ ω t).m i| +
              |(1 - β₁) * g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i| := abs_add_le _ _
          _ = β₁ * |(bcAmsRun g β₁ β₂ ε η x₀ ω t).m i| +
              (1 - β₁) * |g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i| := by
              have h1mb : 0 ≤ 1 - β₁ := by linarith
              rw [abs_mul β₁, abs_of_nonneg hβ1_0, abs_mul (1 - β₁), abs_of_nonneg h1mb]
          _ ≤ β₁ * ((1 - β₁ ^ t) * G) + (1 - β₁) * G :=
              add_le_add (mul_le_mul_of_nonneg_left hm hβ1_0)
                (mul_le_mul_of_nonneg_left hg (by linarith))
          _ = (1 - β₁ ^ (t + 1)) * G := by rw [pow_succ]; ring
      · rw [hst]; dsimp only [bcAmsStep]
        have ⟨hv0, hvG⟩ := ih.2.1 i
        have hg2 : g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i ^ 2 ≤ G ^ 2 := by
          rw [← sq_abs (g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hGb _ _ _) 2
        refine ⟨add_nonneg (mul_nonneg hβ2_0 hv0) (mul_nonneg (by linarith) (sq_nonneg _)), ?_⟩
        calc β₂ * (bcAmsRun g β₁ β₂ ε η x₀ ω t).v i +
              (1 - β₂) * g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i ^ 2
            ≤ β₂ * ((1 - β₂ ^ t) * G ^ 2) + (1 - β₂) * G ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hvG hβ2_0)
                (mul_le_mul_of_nonneg_left hg2 (by linarith))
          _ = (1 - β₂ ^ (t + 1)) * G ^ 2 := by rw [pow_succ]; ring
      · rw [hst]; dsimp only [bcAmsStep]
        have ⟨hvh0, hvhG⟩ := ih.2.2.1 i
        have ⟨hv0, hvG⟩ := ih.2.1 i
        have hg2 : g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i ^ 2 ≤ G ^ 2 := by
          rw [← sq_abs (g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hGb _ _ _) 2
        have hv'_le : β₂ * (bcAmsRun g β₁ β₂ ε η x₀ ω t).v i +
            (1 - β₂) * g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i ^ 2 ≤
            (1 - β₂ ^ (t + 1)) * G ^ 2 := by
          calc _ ≤ β₂ * ((1 - β₂ ^ t) * G ^ 2) + (1 - β₂) * G ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hvG hβ2_0)
                  (mul_le_mul_of_nonneg_left hg2 (by linarith))
            _ = (1 - β₂ ^ (t + 1)) * G ^ 2 := by rw [pow_succ]; ring
        have hvt_le : (β₂ * (bcAmsRun g β₁ β₂ ε η x₀ ω t).v i +
            (1 - β₂) * g (ω ⟨t, ht⟩) (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i ^ 2) /
            (1 - β₂ ^ (t + 1)) ≤ G ^ 2 :=
          (div_le_iff₀ h1m2).mpr (by linarith)
        exact ⟨le_trans hvh0 (le_max_left _ _), max_le hvhG hvt_le⟩
    · have heq : bcAmsRun g β₁ β₂ ε η x₀ ω (t + 1) = bcAmsRun g β₁ β₂ ε η x₀ ω t := by
        rw [bcAmsRun]; simp only [ht, dite_false]
      rw [heq]
      refine ⟨fun i => ?_, fun i => ?_, ih.2.2.1, fun i => by rw [← heq]; exact hstep_vh i⟩
      · have hle : β₁ ^ (t + 1) ≤ β₁ ^ t := by rw [pow_succ]; nlinarith [pow_nonneg hβ1_0 t]
        exact le_trans (ih.1 i) (mul_le_mul_of_nonneg_right (by linarith) hG_nn)
      · have hle : β₂ ^ (t + 1) ≤ β₂ ^ t := by rw [pow_succ]; nlinarith [pow_nonneg hβ2_0 t]
        exact ⟨(ih.2.1 i).1, le_trans (ih.2.1 i).2 (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg G))⟩

/-- Exact momentum square-norm sum bound (matching `O53.amsgrad_m_sum_le_g_sum`). -/
lemma bcAms_m_sum_le_g_sum {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {β₁ β₂ ε η : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) :
    ∑ t : Fin T, sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).m ≤
      ∑ t : Fin T, sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) := by
  have hstep : ∀ t : Fin T,
      sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m ≤
      β₁ * sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).m +
      (1 - β₁) * sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun t => by
    have hrun : bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1) =
        bcAmsStep g β₁ β₂ ε η t.val (bcAmsRun g β₁ β₂ ε η x₀ ω t.val) (ω t) := by
      rw [bcAmsRun]; simp only [t.isLt, dite_true]
    rw [hrun]; dsimp only [bcAmsStep, sqNorm]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiff : 0 ≤ β₁ * (1 - β₁) * ((bcAmsRun g β₁ β₂ ε η x₀ ω t.val).m i -
        g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) ^ 2 :=
      mul_nonneg (mul_nonneg hβ1_0 (by linarith)) (sq_nonneg _)
    nlinarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun t _ => hstep t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift : ∑ t : Fin T, sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).m ≤
      ∑ t : Fin T, sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω k).m) T,
        Fin.sum_univ_eq_sum_range (fun k => sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω (k + 1)).m) T]
    cases T with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
      have h0 : sqNorm (bcAmsRun g β₁ β₂ ε η x₀ ω 0).m = 0 := by simp [bcAmsRun, sqNorm]
      rw [h0, add_zero]
      linarith [sqNorm_nonneg (bcAmsRun g β₁ β₂ ε η x₀ ω (m + 1)).m]
  nlinarith

/-- Geometric sum bound `∑_{t < T} β^(t+1) ≤ β / (1 - β)` for `0 ≤ β < 1`. -/
lemma sum_pow_succ_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (T : ℕ) :
    ∑ t : Fin T, β ^ (t.val + 1) ≤ β / (1 - β) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => β ^ (k + 1)) T]
  have hfactor : ∑ k ∈ Finset.range T, β ^ (k + 1) = β * ∑ k ∈ Finset.range T, β ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ, mul_comm]
  rw [hfactor]
  have hgeom : ∑ k ∈ Finset.range T, β ^ k = (1 - β ^ T) / (1 - β) := by
    have h := geom_sum_mul_neg β T
    have hne : 1 - β ≠ 0 := by linarith
    field_simp [hne]; linarith
  rw [hgeom]
  have hpos : 0 < 1 - β := by linarith
  have hle : (1 - β ^ T) / (1 - β) ≤ 1 / (1 - β) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg h0 T]) hpos.le
  calc β * ((1 - β ^ T) / (1 - β)) ≤ β * (1 / (1 - β)) := mul_le_mul_of_nonneg_left hle h0
    _ = β / (1 - β) := by ring

/-! ### 2. Global Non-Convex Stochastic Bias-Corrected Non-Delayed `AMSGrad` -/

set_option maxHeartbeats 2000000 in
/-- **Global Non-Convex Stochastic Bias-Corrected Non-Delayed `AMSGrad` (`FULL_TARGET`)**:
For ALL `d, n, T ≥ 1`, `β₁, β₂ ∈ [0, 1)`, `ε > 0`, `η > 0`, ANY lower-bounded `L`-smooth
(possibly non-convex) `f`, and ANY finite-sum unbiased oracle `g` with `|g_j(x)_i| ≤ G` and
variance `≤ σ²`: the non-delayed bias-corrected `AMSGrad` trajectory obeys the exact
non-asymptotic `O(1 / (η T) + η σ²)` bound, with zero `σ²` penalty from either non-delayedness
or Kingma–Ba bias correction! -/
theorem bc_amsgrad_stochastic_nonconvex_conv {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / (pLo * T) +
      4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 := by
  intro pLo pHi α
  have hpLo_pos : 0 < pLo := by dsimp only [pLo]; positivity
  have hpHi_pos : 0 < pHi := by dsimp only [pHi]; positivity
  have hα_nn : 0 ≤ α := div_nonneg hβ1_0 (by linarith)
  have h1mβ_pos : 0 < 1 - β₁ := by linarith
  have hgrad_b : ∀ x i, |gradF x i| ≤ G := fun x i => by
    have h1 : (n : ℝ) * |gradF x i| = |∑ j : Fin n, g j x i| := by
      rw [hunbias x i, abs_mul, abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    have h2 : |∑ j : Fin n, g j x i| ≤ ∑ j : Fin n, |g j x i| := Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ j : Fin n, |g j x i| ≤ (n : ℝ) * G :=
      le_trans (Finset.sum_le_sum fun j _ => hGb j x i) (by simp)
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  let pOf (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ := amsPrec ε (bcAmsRun g β₁ β₂ ε η x₀ ω t).vh
  let zOf (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ :=
    fun i => (bcAmsRun g β₁ β₂ ε η x₀ ω t).x i - α * η * (pOf ω t i * (bcAmsRun g β₁ β₂ ε η x₀ ω t).m i)
  -- Pointwise smoothness bound using `z_{t+1} - z_t = (-η p_t g_t) + (η d_t g_t + α η d_t m_t - η p_{t+1} e_t)`!
  have hpt : ∀ (ω : Fin T → Fin n) (t : Fin T),
      let st := bcAmsRun g β₁ β₂ ε η x₀ ω t.val
      let gt := g (ω t) st.x
      let pt := pOf ω t.val
      let dpt := fun i => pt i - pOf ω (t.val + 1) i
      let zt := zOf ω t.val
      f (zOf ω (t.val + 1)) - f zt ≤
        -η * vdot (gradF st.x) (fun i => pt i * gradF st.x i)
        - η * vdot (gradF st.x) (fun i => pt i * (gt i - gradF st.x i))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + (η * pLo / 2) * sqNorm (gradF st.x)
        + (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m
        + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ∑ i : Fin d, dpt i
        + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * β₁ ^ (t.val + 1)
        + L * η ^ 2 * pHi ^ 2 * sqNorm gt := fun ω t => by
    intro st gt pt dpt zt
    have hinv := bcAmsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω t.val
    have hinv1 := bcAmsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω (t.val + 1)
    have hp_b : ∀ i, pLo ≤ pt i ∧ pt i ≤ pHi :=
      fun i => amsPrec_bounds hε hG_nn (fun j => (hinv.2.2.1 j).1) (fun j => (hinv.2.2.1 j).2) i
    have hp1_b : ∀ i, pLo ≤ pOf ω (t.val + 1) i ∧ pOf ω (t.val + 1) i ≤ pHi :=
      fun i => amsPrec_bounds hε hG_nn (fun j => (hinv1.2.2.1 j).1) (fun j => (hinv1.2.2.1 j).2) i
    have hdpt_nn : ∀ i, 0 ≤ dpt i := fun i =>
      sub_nonneg.mpr (amsPrec_antitone hε (fun j => (hinv.2.2.1 j).1) hinv.2.2.2 i)
    have hdpt_le : ∀ i, dpt i ≤ pHi := fun i => by
      dsimp only [dpt]; linarith [(hp_b i).2, (hp1_b i).1]
    have hm_b : ∀ i, |st.m i| ≤ G := fun i =>
      le_trans (hinv.1 i) (by nlinarith [pow_nonneg hβ1_0 t.val])
    have hstep : bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1) =
        bcAmsStep g β₁ β₂ ε η t.val st (ω t) := by
      rw [bcAmsRun]; simp only [t.isLt, dite_true]; rfl
    have h1m1_pos : 0 < 1 - β₁ ^ (t.val + 1) := by
      have : β₁ ^ (t.val + 1) < 1 := pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero t.val); linarith
    let mNext : Fin d → ℝ := (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m
    let eBias : Fin d → ℝ := fun i => mNext i / (1 - β₁ ^ (t.val + 1)) - mNext i
    have heBias_b : ∀ i, |eBias i| ≤ β₁ ^ (t.val + 1) * G := fun i => by
      have hfactor : eBias i = (β₁ ^ (t.val + 1) / (1 - β₁ ^ (t.val + 1))) * mNext i := by
        dsimp only [eBias]; field_simp [h1m1_pos.ne']; ring
      rw [hfactor, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hβ1_0 _) h1m1_pos.le)]
      have hm1 := hinv1.1 i
      calc (β₁ ^ (t.val + 1) / (1 - β₁ ^ (t.val + 1))) * |mNext i|
          ≤ (β₁ ^ (t.val + 1) / (1 - β₁ ^ (t.val + 1))) * ((1 - β₁ ^ (t.val + 1)) * G) :=
            mul_le_mul_of_nonneg_left hm1 (div_nonneg (pow_nonneg hβ1_0 _) h1m1_pos.le)
        _ = β₁ ^ (t.val + 1) * G := by field_simp [h1m1_pos.ne']
    let aVec : Fin d → ℝ := fun i => -η * (pt i * gt i)
    let bVec : Fin d → ℝ := fun i =>
      η * (dpt i * gt i) + α * η * (dpt i * st.m i) - η * (pOf ω (t.val + 1) i * eBias i)
    -- Exact momentum-cancellation + non-delayed + bias-correction decomposition!
    have hdz : zOf ω (t.val + 1) - zt = aVec + bVec := by
      ext i
      have hm_eq : mNext i = β₁ * st.m i + (1 - β₁) * gt i := by
        dsimp only [mNext]; rw [hstep]; rfl
      have hx1 : (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).x i =
          st.x i - η * (pOf ω (t.val + 1) i * (mNext i / (1 - β₁ ^ (t.val + 1)))) := by
        have hx_raw : (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).x i =
            (bcAmsStep g β₁ β₂ ε η t.val st (ω t)).x i := by rw [hstep]
        have hp_raw : pOf ω (t.val + 1) i = amsPrec ε (bcAmsStep g β₁ β₂ ε η t.val st (ω t)).vh i := by
          dsimp only [pOf]; rw [hstep]
        have hm_raw : mNext i = (bcAmsStep g β₁ β₂ ε η t.val st (ω t)).m i := by
          dsimp only [mNext]; rw [hstep]
        rw [hx_raw, hp_raw, hm_raw]; rfl
      show (bcAmsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).x i -
          α * η * (pOf ω (t.val + 1) i * mNext i) -
          (st.x i - α * η * (pt i * st.m i)) =
          aVec i + bVec i
      rw [hx1]; dsimp only [aVec, bVec, dpt, eBias]; rw [hm_eq]; dsimp only [α]
      field_simp [h1mβ_pos.ne', h1m1_pos.ne']; ring
    have hdesc := hL_desc zt (zOf ω (t.val + 1))
    rw [hdz] at hdesc
    have hsplit1 : vdot (gradF zt) (aVec + bVec) =
        vdot (gradF st.x) (fun i => -η * (pt i * gradF st.x i))
        + vdot (gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i))
        + vdot (gradF zt) bVec := by
      unfold vdot; simp only [Pi.add_apply, Pi.sub_apply, aVec]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hA : vdot (gradF st.x) (fun i => -η * (pt i * gradF st.x i)) =
        -η * vdot (gradF st.x) (fun i => pt i * gradF st.x i) := by
      unfold vdot; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hB : vdot (gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i))) =
        -η * vdot (gradF st.x) (fun i => pt i * (gt i - gradF st.x i)) := by
      unfold vdot; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hC1 : vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i)) ≤
        (η * pLo / 2) * sqNorm (gradF st.x) +
        (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m := by
      have hy := vdot_le_young (a := η * pLo) (by positivity)
        (fun i => gradF st.x i) (fun i => -η * pt i * (gradF zt i - gradF st.x i))
      have hsame : vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i)) =
          vdot (gradF st.x) (fun i => -η * pt i * (gradF zt i - gradF st.x i)) := by
        unfold vdot; exact Finset.sum_congr rfl fun _ _ => by simp [Pi.sub_apply]; ring
      rw [hsame]
      have hsq_p : sqNorm (fun i => -η * pt i * (gradF zt i - gradF st.x i)) ≤
          η ^ 2 * pHi ^ 2 * sqNorm (gradF zt - gradF st.x) := by
        unfold sqNorm; simp only [Pi.sub_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp2 : pt i ^ 2 ≤ pHi ^ 2 := by nlinarith [(hp_b i).1, (hp_b i).2]
        rw [show (-η * pt i * (gradF zt i - gradF st.x i)) ^ 2 =
          η ^ 2 * pt i ^ 2 * (gradF zt i - gradF st.x i) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (sq_nonneg η)) (sq_nonneg _)
      have hlip_z : sqNorm (gradF zt - gradF st.x) ≤ L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by
        have h1 := hL_lip st.x zt
        have h2 : sqNorm (zt - st.x) ≤ α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by
          unfold sqNorm; simp only [Pi.sub_apply, zt, zOf, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hp2 : pt i ^ 2 ≤ pHi ^ 2 := by nlinarith [(hp_b i).1, (hp_b i).2]
          have : (st.x i - α * η * (pt i * st.m i) - st.x i) ^ 2 =
              α ^ 2 * η ^ 2 * pt i ^ 2 * st.m i ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2
            (mul_nonneg (sq_nonneg α) (sq_nonneg η))) (sq_nonneg _)
        calc _ ≤ L ^ 2 * (α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m) :=
              le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg L))
          _ = L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by ring
      have hcomb : sqNorm (fun i => -η * pt i * (gradF zt i - gradF st.x i)) ≤
          L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m := by
        calc _ ≤ η ^ 2 * pHi ^ 2 * (L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m) :=
              le_trans hsq_p (mul_le_mul_of_nonneg_left hlip_z (by positivity))
          _ = L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m := by ring
      have hdiv : 1 / (2 * (η * pLo)) * (L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m) =
          (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m := by
        field_simp [hη.ne', hpLo_pos.ne']
      calc _ ≤ (η * pLo / 2) * sqNorm (gradF st.x) +
            1 / (2 * (η * pLo)) * (L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m) :=
            le_trans hy (by nlinarith [show 0 < 1 / (2 * (η * pLo)) by positivity])
        _ = _ := by rw [hdiv]
    have hD : vdot (gradF zt) bVec ≤
        (1 + α) * η * G ^ 2 * ∑ i : Fin d, dpt i +
        η * pHi * G ^ 2 * (d : ℝ) * β₁ ^ (t.val + 1) := by
      unfold vdot; simp only [bVec]
      calc ∑ i : Fin d, gradF zt i * (η * (dpt i * gt i) + α * η * (dpt i * st.m i) -
              η * (pOf ω (t.val + 1) i * eBias i))
          ≤ ∑ i : Fin d, ((1 + α) * η * G ^ 2 * dpt i + η * pHi * G ^ 2 * β₁ ^ (t.val + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : gradF zt i * (η * (dpt i * gt i)) ≤ η * G ^ 2 * dpt i := by
              have habs : gradF zt i * gt i ≤ G ^ 2 :=
                le_trans (le_abs_self _) (by rw [abs_mul]; nlinarith [hgrad_b zt i, hGb (ω t) st.x i, abs_nonneg (gradF zt i), abs_nonneg (gt i)])
              have hc : 0 ≤ η * dpt i := mul_nonneg hη.le (hdpt_nn i)
              nlinarith
            have h2 : gradF zt i * (α * η * (dpt i * st.m i)) ≤ α * η * G ^ 2 * dpt i := by
              have habs : gradF zt i * st.m i ≤ G ^ 2 :=
                le_trans (le_abs_self _) (by rw [abs_mul]; nlinarith [hgrad_b zt i, hm_b i, abs_nonneg (gradF zt i), abs_nonneg (st.m i)])
              have hc : 0 ≤ α * η * dpt i := mul_nonneg (mul_nonneg hα_nn hη.le) (hdpt_nn i)
              nlinarith
            have h3 : -(gradF zt i * (η * (pOf ω (t.val + 1) i * eBias i))) ≤
                η * pHi * G ^ 2 * β₁ ^ (t.val + 1) := by
              have habs : |gradF zt i * eBias i| ≤ G * (β₁ ^ (t.val + 1) * G) := by
                rw [abs_mul]; exact mul_le_mul (hgrad_b zt i) (heBias_b i) (abs_nonneg _) hG_nn
              have hneg : -(gradF zt i * eBias i) ≤ β₁ ^ (t.val + 1) * G ^ 2 :=
                le_trans (neg_le_abs _) (by linarith)
              have hc_nn : 0 ≤ η * pOf ω (t.val + 1) i :=
                mul_nonneg hη.le (le_trans hpLo_pos.le (hp1_b i).1)
              have hc_le : η * pOf ω (t.val + 1) i ≤ η * pHi :=
                mul_le_mul_of_nonneg_left (hp1_b i).2 hη.le
              calc -(gradF zt i * (η * (pOf ω (t.val + 1) i * eBias i)))
                  = (η * pOf ω (t.val + 1) i) * (-(gradF zt i * eBias i)) := by ring
                _ ≤ (η * pOf ω (t.val + 1) i) * (β₁ ^ (t.val + 1) * G ^ 2) :=
                    mul_le_mul_of_nonneg_left hneg hc_nn
                _ ≤ (η * pHi) * (β₁ ^ (t.val + 1) * G ^ 2) :=
                    mul_le_mul_of_nonneg_right hc_le (mul_nonneg (pow_nonneg hβ1_0 _) (sq_nonneg G))
                _ = η * pHi * G ^ 2 * β₁ ^ (t.val + 1) := by ring
            linarith
        _ = (1 + α) * η * G ^ 2 * ∑ i : Fin d, dpt i +
            η * pHi * G ^ 2 * (d : ℝ) * β₁ ^ (t.val + 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hquad : (L / 2) * sqNorm (aVec + bVec) ≤
        L * η ^ 2 * pHi ^ 2 * sqNorm gt
        + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2 * ∑ i : Fin d, dpt i
        + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ) * β₁ ^ (t.val + 1) := by
      have h1 := sqNorm_add_le aVec bVec
      have h2 : sqNorm aVec ≤ η ^ 2 * pHi ^ 2 * sqNorm gt := by
        unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hp2 : pt i ^ 2 ≤ pHi ^ 2 := pow_le_pow_left₀ (le_trans hpLo_pos.le (hp_b i).1) (hp_b i).2 2
        calc (-η * (pt i * gt i)) ^ 2 = η ^ 2 * pt i ^ 2 * gt i ^ 2 := by ring
          _ ≤ η ^ 2 * pHi ^ 2 * gt i ^ 2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp2 (sq_nonneg η)) (sq_nonneg _)
      have h3 : sqNorm bVec ≤
          3 * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2 * ∑ i : Fin d, dpt i +
          3 * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ) * β₁ ^ (t.val + 1) := by
        unfold sqNorm; simp only [bVec]
        calc ∑ i : Fin d, (η * (dpt i * gt i) + α * η * (dpt i * st.m i) -
                η * (pOf ω (t.val + 1) i * eBias i)) ^ 2
            ≤ ∑ i : Fin d, (3 * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2 * dpt i +
                3 * η ^ 2 * pHi ^ 2 * G ^ 2 * β₁ ^ (t.val + 1)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h3sq : ∀ u v w : ℝ, (u + v - w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) :=
                fun u v w => by nlinarith [sq_nonneg (u - v), sq_nonneg (u + w), sq_nonneg (v + w)]
              have hdsq : dpt i ^ 2 ≤ pHi * dpt i := by
                rw [sq]; exact mul_le_mul_of_nonneg_right (hdpt_le i) (hdpt_nn i)
              have hgsq : gt i ^ 2 ≤ G ^ 2 := by
                rw [← sq_abs (gt i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb _ _ _) 2
              have hmsq : st.m i ^ 2 ≤ G ^ 2 := by
                rw [← sq_abs (st.m i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_b i) 2
              have hp1sq : pOf ω (t.val + 1) i ^ 2 ≤ pHi ^ 2 :=
                pow_le_pow_left₀ (le_trans hpLo_pos.le (hp1_b i).1) (hp1_b i).2 2
              have hβsq : (β₁ ^ (t.val + 1)) ^ 2 ≤ β₁ ^ (t.val + 1) := by
                have hle1 : β₁ ^ (t.val + 1) ≤ 1 := (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero t.val)).le
                nlinarith [pow_nonneg hβ1_0 (t.val + 1)]
              have hesq : eBias i ^ 2 ≤ β₁ ^ (t.val + 1) * G ^ 2 := by
                calc eBias i ^ 2 = |eBias i| ^ 2 := (sq_abs _).symm
                  _ ≤ (β₁ ^ (t.val + 1) * G) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (heBias_b i) 2
                  _ = (β₁ ^ (t.val + 1)) ^ 2 * G ^ 2 := by ring
                  _ ≤ β₁ ^ (t.val + 1) * G ^ 2 := mul_le_mul_of_nonneg_right hβsq (sq_nonneg G)
              have ht1 : (η * (dpt i * gt i)) ^ 2 ≤ η ^ 2 * pHi * G ^ 2 * dpt i := by
                rw [show (η * (dpt i * gt i)) ^ 2 = η ^ 2 * (dpt i ^ 2 * gt i ^ 2) by ring]
                have := mul_le_mul hdsq hgsq (sq_nonneg _) (mul_nonneg hpHi_pos.le (hdpt_nn i))
                linarith [mul_le_mul_of_nonneg_left this (sq_nonneg η)]
              have ht2 : (α * η * (dpt i * st.m i)) ^ 2 ≤ α ^ 2 * η ^ 2 * pHi * G ^ 2 * dpt i := by
                rw [show (α * η * (dpt i * st.m i)) ^ 2 = (α ^ 2 * η ^ 2) * (dpt i ^ 2 * st.m i ^ 2) by ring]
                have := mul_le_mul hdsq hmsq (sq_nonneg _) (mul_nonneg hpHi_pos.le (hdpt_nn i))
                linarith [mul_le_mul_of_nonneg_left this (mul_nonneg (sq_nonneg α) (sq_nonneg η))]
              have ht3 : (η * (pOf ω (t.val + 1) i * eBias i)) ^ 2 ≤
                  η ^ 2 * pHi ^ 2 * G ^ 2 * β₁ ^ (t.val + 1) := by
                rw [show (η * (pOf ω (t.val + 1) i * eBias i)) ^ 2 =
                  η ^ 2 * (pOf ω (t.val + 1) i ^ 2 * eBias i ^ 2) by ring]
                have := mul_le_mul hp1sq hesq (sq_nonneg _) (sq_nonneg pHi)
                linarith [mul_le_mul_of_nonneg_left this (sq_nonneg η)]
              linarith [h3sq (η * (dpt i * gt i)) (α * η * (dpt i * st.m i))
                (η * (pOf ω (t.val + 1) i * eBias i))]
          _ = 3 * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2 * ∑ i : Fin d, dpt i +
              3 * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ) * β₁ ^ (t.val + 1) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hL2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L / 2)
      linarith [mul_le_mul_of_nonneg_left h2 hL_nn, mul_le_mul_of_nonneg_left h3 hL_nn]
    linarith [hdesc, hsplit1, hA, hB, hC1, hD, hquad]
  -- Telescope over `t : Fin T` for each `ω`!
  have hsum_ω : ∀ ω : Fin T → Fin n,
      f (zOf ω T) - f x₀ ≤
        -η * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)
        - η * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))
        + ∑ t : Fin T, vdot (gradF (zOf ω t.val) - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => -η * (pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
        + (η * pLo / 2) * ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo) + L * η ^ 2 * pHi ^ 2) *
            ∑ t : Fin T, sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
        + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * α := fun ω => by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun t _ => hpt ω t
    have htel_f : ∑ t : Fin T, (f (zOf ω (t.val + 1)) - f (zOf ω t.val)) = f (zOf ω T) - f x₀ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (zOf ω (k + 1)) - f (zOf ω k)) T,
          Finset.sum_range_sub (fun k => f (zOf ω k)) T]
      congr 1; simp [zOf, bcAmsRun]
    have htel_p : ∑ t : Fin T, ∑ i : Fin d, (pOf ω t.val i - pOf ω (t.val + 1) i) ≤
        (d : ℝ) * (pHi - pLo) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin d, ∑ t : Fin T, (pOf ω t.val i - pOf ω (t.val + 1) i)
          ≤ ∑ _i : Fin d, (pHi - pLo) := Finset.sum_le_sum fun i _ => by
            rw [Fin.sum_univ_eq_sum_range (fun k => pOf ω k i - pOf ω (k + 1) i) T]
            have heq : ∑ k ∈ Finset.range T, (pOf ω k i - pOf ω (k + 1) i) =
                ∑ k ∈ Finset.range T, (-(pOf ω (k + 1) i) - -(pOf ω k i)) :=
              Finset.sum_congr rfl fun _ _ => by ring
            rw [heq, Finset.sum_range_sub (fun k => -(pOf ω k i)) T]
            have hp0 : pOf ω 0 i = pHi := by simp [pOf, bcAmsRun, amsPrec, pHi]
            have hinvT := bcAmsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω T
            have hpT : pLo ≤ pOf ω T i :=
              (amsPrec_bounds hε hG_nn (fun j => (hinvT.2.2.1 j).1) (fun j => (hinvT.2.2.1 j).2) i).1
            linarith
        _ = (d : ℝ) * (pHi - pLo) := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring
    have hm_le := bcAms_m_sum_le_g_sum g (β₂ := β₂) (ε := ε) (η := η) hβ1_0 hβ1_1 x₀ ω
    have hgeom := sum_pow_succ_le hβ1_0 hβ1_1 T
    rw [htel_f] at hsum
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hcm : 0 ≤ L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo) := by positivity
    have hcd : 0 ≤ (1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2 := by positivity
    have hcb : 0 ≤ η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ) := by positivity
    have hms := mul_le_mul_of_nonneg_left hm_le hcm
    have hds := mul_le_mul_of_nonneg_left htel_p hcd
    simp only [Finset.sum_sub_distrib] at hds
    have hbs := mul_le_mul_of_nonneg_left hgeom hcb
    dsimp only [α] at hbs ⊢
    linarith [hsum, hms, hds, hbs]
  -- Absorb gradient quadratic term using `hη_L1` and `hη_L2`!
  let cG : ℝ := L * η ^ 2 * pHi ^ 2 + L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)
  have hcG_le : cG ≤ η * pLo / 4 := by
    dsimp only [cG]
    have h1 : L * η ^ 2 * pHi ^ 2 ≤ η * pLo / 8 := by
      have := mul_le_mul_of_nonneg_left hη_L1 hη.le; linarith
    have h2 : L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo) ≤ η * pLo / 8 := by
      have hmul : L * α * η * pHi ^ 2 * (L * α * η * pHi ^ 2) ≤ (pLo / 2) * (pLo / 2) :=
        mul_le_mul hη_L2 hη_L2 (by positivity) (by positivity)
      have hsq : L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 ≤ η * pLo ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hmul hη.le; linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * pLo)]; nlinarith
    linarith
  have hmain_ω : ∀ ω : Fin T → Fin n,
      (η * pLo / 4) * ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) ≤
        (f x₀ - fMin)
        + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
        + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * α
        + (-η) * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))
        + ∑ t : Fin T, vdot (gradF (zOf ω t.val) - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => -η * (pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
        + cG * ∑ t : Fin T, sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
            gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + 2 * cG * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun ω => by
    have hs := hsum_ω ω
    have hlow : pLo * ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) ≤
        ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
          (fun i => pOf ω t.val i * gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
      have hinv := bcAmsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω t.val
      unfold sqNorm vdot; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hp := (amsPrec_bounds hε hG_nn (fun j => (hinv.2.2.1 j).1) (fun j => (hinv.2.2.1 j).2) i).1
      nlinarith [sq_nonneg (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)]
    have hg_pyth : ∀ t : Fin T,
        sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) =
        sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
            gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + 2 * vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun t => by
      unfold sqNorm vdot; simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hg_pyth, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hfl := hf_lo (zOf ω T)
    have hnn_s : 0 ≤ ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x) :=
      Finset.sum_nonneg fun _ _ => sqNorm_nonneg _
    dsimp only [cG] at *; nlinarith
  -- Take exact finite-sample expectation `expFinNT`! All 3 cross-terms vanish identically!
  have hzero1 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, bcAmsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          bcAmsRun g β₁ β₂ ε η x₀ ω t.val := fun j =>
        bcAmsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [show ∀ j, pOf (Function.update ω t j) t.val = pOf ω t.val from
        fun j => by simp only [pOf, hsame j], hsame, Function.update_self]
      unfold vdot; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (pOf ω t.val i * (g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)) =
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i * pOf ω t.val i *
            (∑ j : Fin n, g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · ring
      rw [heq, hu, sub_self, mul_zero]
  have hzero2 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (zOf ω t.val) - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => -η * (pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)))) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, bcAmsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          bcAmsRun g β₁ β₂ ε η x₀ ω t.val := fun j =>
        bcAmsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      have hzp : ∀ j, zOf (Function.update ω t j) t.val = zOf ω t.val := fun j => by
        simp only [zOf, pOf, hsame j]
      simp_rw [show ∀ j, pOf (Function.update ω t j) t.val = pOf ω t.val from
        fun j => by simp only [pOf, hsame j], hzp, hsame, Function.update_self]
      unfold vdot; simp only [Pi.sub_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, (gradF (zOf ω t.val) i - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) *
            (-η * (pOf ω t.val i * (g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))) =
          (gradF (zOf ω t.val) i - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) *
            (-η * pOf ω t.val i) *
            (∑ j : Fin n, g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · ring
      rw [heq, hu, sub_self, mul_zero]
  have hzero3 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, bcAmsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          bcAmsRun g β₁ β₂ ε η x₀ ω t.val := fun j =>
        bcAmsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [hsame, Function.update_self]
      unfold vdot; simp only [Pi.sub_apply]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) =
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (∑ j : Fin n, g j (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1; ring
      rw [heq, hu, sub_self, mul_zero]
  have hvar_e : ∀ t : Fin T,
      expFinNT (fun ω => sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
        gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤ σ ^ 2 := fun t =>
    expFinNT_cond_le hn t _ (σ ^ 2) fun ω => by
      have hsame : ∀ j, bcAmsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          bcAmsRun g β₁ β₂ ε η x₀ ω t.val := fun j =>
        bcAmsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [hsame, Function.update_self]
      exact hvar (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x
  have hcard : (Fintype.card (Fin T → Fin n) : ℝ) = (n : ℝ) ^ T := by simp
  have hposN : 0 < (n : ℝ) ^ T := by positivity
  have havg_const : ∀ c : ℝ, expFinNT (fun _ : Fin T → Fin n => c) = c := fun c => by
    unfold expFinNT; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hposN.ne']
  have havg_add : ∀ F₁ F₂ : (Fin T → Fin n) → ℝ,
      expFinNT (fun ω => F₁ ω + F₂ ω) = expFinNT F₁ + expFinNT F₂ := fun F₁ F₂ => by
    unfold expFinNT; rw [Finset.sum_add_distrib, mul_add]
  have havg_mul : ∀ (c : ℝ) (F : (Fin T → Fin n) → ℝ),
      expFinNT (fun ω => c * F ω) = c * expFinNT F := fun c F => by
    unfold expFinNT; rw [← Finset.mul_sum]; ring
  have havg_sum : ∀ (F : Fin T → (Fin T → Fin n) → ℝ),
      expFinNT (fun ω => ∑ t : Fin T, F t ω) = ∑ t : Fin T, expFinNT (F t) := fun F => by
    unfold expFinNT; rw [Finset.sum_comm, Finset.mul_sum]
  have havg_le : expFinNT (fun ω : Fin T → Fin n =>
      (η * pLo / 4) * ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      (f x₀ - fMin)
      + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
      + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * α
      + cG * ((T : ℝ) * σ ^ 2) := by
    have h1 : expFinNT (fun ω : Fin T → Fin n =>
        (η * pLo / 4) * ∑ t : Fin T, sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
        expFinNT (fun ω : Fin T → Fin n =>
          (f x₀ - fMin)
          + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
          + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * α
          + (-η) * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
              (fun i => pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
                gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))
          + ∑ t : Fin T, vdot (gradF (zOf ω t.val) - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
              (fun i => -η * (pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
                gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
          + cG * ∑ t : Fin T, sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
              gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
          + 2 * cG * ∑ t : Fin T, vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
              (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
                gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => hmain_ω ω) (inv_nonneg.mpr hposN.le)
    rw [havg_mul, havg_sum] at h1
    rw [havg_add, havg_add, havg_add, havg_add, havg_const] at h1
    rw [havg_mul, havg_sum, havg_sum, havg_mul, havg_sum, havg_mul, havg_sum] at h1
    have hsum1 : ∑ t : Fin T, expFinNT (fun ω : Fin T → Fin n =>
        vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
          (fun i => pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
            gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i))) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero1 t
    have hsum2 : ∑ t : Fin T, expFinNT (fun ω : Fin T → Fin n =>
        vdot (gradF (zOf ω t.val) - gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
          (fun i => -η * (pOf ω t.val i * (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i -
            gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x i)))) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero2 t
    have hsum3 : ∑ t : Fin T, expFinNT (fun ω : Fin T → Fin n =>
        vdot (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)
          (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
            gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero3 t
    rw [hsum1, hsum2, hsum3] at h1
    have hvs : ∑ t : Fin T, expFinNT (fun ω : Fin T → Fin n =>
        sqNorm (g (ω t) (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x -
          gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤ (T : ℝ) * σ ^ 2 :=
      le_trans (Finset.sum_le_sum fun t _ => hvar_e t) (by simp)
    have hcG_nn : 0 ≤ cG := by dsimp only [cG]; positivity
    rw [havg_mul, havg_sum]
    linarith [mul_le_mul_of_nonneg_left hvs hcG_nn]
  rw [havg_mul, havg_sum] at havg_le
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  calc (1 / (T : ℝ)) * ∑ t : Fin T,
          expFinNT (fun ω => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x))
      = 4 / (η * pLo * T) * ((η * pLo / 4) * ∑ t : Fin T,
          expFinNT (fun ω => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x))) := by
        field_simp [hη.ne', hpLo_pos.ne', hT_pos.ne']
    _ ≤ 4 / (η * pLo * T) * ((f x₀ - fMin)
        + ((1 + α) * η * G ^ 2 + 3 * L * (1 + α ^ 2) * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
        + (η * pHi * G ^ 2 * (d : ℝ) + 3 * L * η ^ 2 * pHi ^ 2 * G ^ 2 * (d : ℝ)) * α
        + cG * ((T : ℝ) * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left havg_le (by positivity)
    _ = 4 * (f x₀ - fMin) / (η * pLo * T) +
        4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / (pLo * T) +
        4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / (pLo * T) +
        4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 := by
        dsimp only [cG]; field_simp [hη.ne', hpLo_pos.ne', hT_pos.ne']

/-! ### 3. Explicit `O(1 / √T)` Tuned Corollary -/

set_option maxHeartbeats 800000 in
/-- **`O(1 / √T)` Non-Convex Rate for Bias-Corrected Non-Delayed `AMSGrad` (`FULL_TARGET`)**:
Choosing `η = min η_max (1 / √T)` yields an explicit `C / √T` expected stationarity bound for
ALL `T ≥ 1`. -/
theorem bc_amsgrad_sqrt_T_rate {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε ηMax : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hηMax : 0 < ηMax)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * ηMax * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    let η := min ηMax (1 / Real.sqrt (T : ℝ))
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (bcAmsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      (4 * (f x₀ - fMin) * max (1 / ηMax) 1 / pLo +
       4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo +
       4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo +
       4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) /
      Real.sqrt (T : ℝ) := by
  intro pLo pHi α η
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hsT_ge1 : 1 ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_ge1
  have hη_pos : 0 < η := lt_min hηMax (by positivity)
  have hη_le_max : η ≤ ηMax := min_le_left _ _
  have hη_le_inv : η ≤ 1 / Real.sqrt (T : ℝ) := min_le_right _ _
  have hpLo_pos : 0 < pLo := by dsimp only [pLo]; positivity
  have hpHi_pos : 0 < pHi := by dsimp only [pHi]; positivity
  have hα_nn : 0 ≤ α := div_nonneg hβ1_0 (by linarith)
  have hmain := bc_amsgrad_stochastic_nonconvex_conv hn hT f gradF g hL_nn hG_nn
    hβ1_0 hβ1_1 hβ2_0 hβ2_1 hε hη_pos hf_lo hL_desc hL_lip hunbias hGb hvar
    (le_trans (by nlinarith [show 0 ≤ L * (1 / ε) ^ 2 by positivity]) hη_L1)
    (le_trans (by nlinarith [show 0 ≤ L * (β₁ / (1 - β₁)) * (1 / ε) ^ 2 by positivity]) hη_L2) x₀
  have hsT_le_T : Real.sqrt (T : ℝ) ≤ (T : ℝ) := by nlinarith [Real.sq_sqrt hT_pos.le]
  have hinv_ηT : 1 / (η * T) ≤ max (1 / ηMax) 1 / Real.sqrt (T : ℝ) := by
    have hη_inv : 1 / η ≤ max (1 / ηMax) (Real.sqrt (T : ℝ)) := by
      dsimp only [η]
      rcases le_total ηMax (1 / Real.sqrt (T : ℝ)) with h | h
      · rw [min_eq_left h]; exact le_max_left _ _
      · rw [min_eq_right h, one_div_one_div]; exact le_max_right _ _
    have hmax_le : max (1 / ηMax) (Real.sqrt (T : ℝ)) ≤ max (1 / ηMax) 1 * Real.sqrt (T : ℝ) :=
      max_le (le_trans (le_max_left _ _) (le_mul_of_one_le_right (by positivity) hsT_ge1))
        (by have := mul_le_mul_of_nonneg_right (le_max_right (1 / ηMax) 1) hsT_pos.le; linarith)
    calc 1 / (η * T) = (1 / η) / T := by ring
      _ ≤ (max (1 / ηMax) 1 * Real.sqrt (T : ℝ)) / T :=
          div_le_div_of_nonneg_right (le_trans hη_inv hmax_le) hT_pos.le
      _ = max (1 / ηMax) 1 / Real.sqrt (T : ℝ) := by
          have hT_eq : (max (1 / ηMax) 1 * Real.sqrt (T : ℝ)) / (T : ℝ) =
              (max (1 / ηMax) 1 * Real.sqrt (T : ℝ)) / (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
            congr 1; exact (Real.mul_self_sqrt hT_pos.le).symm
          rw [hT_eq]; field_simp [hsT_pos.ne']
  have ht1 : 4 * (f x₀ - fMin) / (η * pLo * T) ≤
      (4 * (f x₀ - fMin) * max (1 / ηMax) 1 / pLo) / Real.sqrt (T : ℝ) := by
    have hf_nn : 0 ≤ f x₀ - fMin := sub_nonneg.mpr (hf_lo x₀)
    have h := mul_le_mul_of_nonneg_left hinv_ηT (show 0 ≤ 4 * (f x₀ - fMin) / pLo by positivity)
    calc 4 * (f x₀ - fMin) / (η * pLo * T)
        = (4 * (f x₀ - fMin) / pLo) * (1 / (η * T)) := by ring
      _ ≤ (4 * (f x₀ - fMin) / pLo) * (max (1 / ηMax) 1 / Real.sqrt (T : ℝ)) := h
      _ = (4 * (f x₀ - fMin) * max (1 / ηMax) 1 / pLo) / Real.sqrt (T : ℝ) := by ring
  have ht2 : 4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / (pLo * T) ≤
      (4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo) /
        Real.sqrt (T : ℝ) := by
    have hp_diff : 0 ≤ pHi - pLo := by
      dsimp only [pHi, pLo]; exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hε (by linarith))
    have hc_le : 4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / pLo ≤
        4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo := by
      apply div_le_div_of_nonneg_right _ hpLo_pos.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ 3 * L * (1 + α ^ 2) * pHi * G ^ 2 by positivity]
    calc _ = (4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * η * pHi * G ^ 2) / pLo) / T := by ring
      _ ≤ (4 * (d : ℝ) * (pHi - pLo) * ((1 + α) * G ^ 2 + 3 * L * (1 + α ^ 2) * ηMax * pHi * G ^ 2) / pLo) / T :=
          div_le_div_of_nonneg_right hc_le hT_pos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsT_pos hsT_le_T
  have ht3 : 4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / (pLo * T) ≤
      (4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo) / Real.sqrt (T : ℝ) := by
    have hc_le : 4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / pLo ≤
        4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo := by
      apply div_le_div_of_nonneg_right _ hpLo_pos.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ 3 * L * pHi * α by positivity]
    calc _ = (4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * η * pHi * α) / pLo) / T := by ring
      _ ≤ (4 * (d : ℝ) * pHi * G ^ 2 * (α + 3 * L * ηMax * pHi * α) / pLo) / T :=
          div_le_div_of_nonneg_right hc_le hT_pos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsT_pos hsT_le_T
  have ht4 : 4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 ≤
      (4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) / Real.sqrt (T : ℝ) := by
    have hc_le : 4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 ≤
        4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg σ)
      apply div_le_div_of_nonneg_right _ hpLo_pos.le
      have hterm : L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo) ≤
          L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo) :=
        div_le_div_of_nonneg_right
          (by nlinarith [show 0 ≤ L ^ 2 * α ^ 2 * pHi ^ 4 by positivity]) (by positivity)
      linarith
    calc _ = η * (4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) := by ring
      _ ≤ (1 / Real.sqrt (T : ℝ)) *
          (4 * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * ηMax * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2) :=
          mul_le_mul hη_le_inv hc_le (by positivity) (by positivity)
      _ = _ := by ring
  dsimp only [pLo, pHi, α] at ht1 ht2 ht3 ht4 hmain ⊢
  rw [add_div, add_div, add_div]
  linarith

/-! ### 4. Bias-Corrected RKK 3-Cycle Separation (`COUNTEREXAMPLE` vs `FULL_TARGET`) -/

/-- 1D bias-corrected non-delayed `Adam` (`β₁ = 0`, `ṽ_{t+1} = v_{t+1} / (1 - β₂^{t+1})`, no `max`). -/
noncomputable def bcAdam1D (g : ℕ → ℝ) (β₂ ε η : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 =>
    let p := bcAdam1D g β₂ ε η t
    let v' := β₂ * p.2 + (1 - β₂) * g t ^ 2
    let vt := v' / (1 - β₂ ^ (t + 1))
    (p.1 - η * (g t / (Real.sqrt vt + ε)), v')

/-- 1D bias-corrected non-delayed `AMSGrad` (`β₁ = 0`, `vh_{t+1} = max(vh_t, ṽ_{t+1})`). -/
noncomputable def bcAms1D (g : ℕ → ℝ) (β₂ ε η : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | t + 1 =>
    let p := bcAms1D g β₂ ε η t
    let v' := β₂ * p.2.1 + (1 - β₂) * g t ^ 2
    let vt := v' / (1 - β₂ ^ (t + 1))
    let vh' := max p.2.2 vt
    (p.1 - η * (g t / (Real.sqrt vh' + ε)), v', vh')

private lemma rkkSeq_mod (k : ℕ) :
    rkkSeq (3 * k) = 3 ∧ rkkSeq (3 * k + 1) = -1 ∧ rkkSeq (3 * k + 2) = -1 := by
  unfold rkkSeq
  refine ⟨by simp [Nat.mul_mod_right], by simp [Nat.add_mod], by simp [Nat.add_mod]⟩

private lemma rkkSeq_sq_le_nine (t : ℕ) : rkkSeq t ^ 2 ≤ 9 := by
  unfold rkkSeq; split_ifs <;> norm_num

private lemma bcAdam1D_v_bounds (t : ℕ) :
    0 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 t).2 ∧
    (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 t).2 ≤ 9 * (1 - (1 / 4 : ℝ) ^ t) := by
  induction t with
  | zero => simp [bcAdam1D]
  | succ t ih =>
    simp only [bcAdam1D]
    have hg := rkkSeq_sq_le_nine t
    constructor
    · nlinarith [sq_nonneg (rkkSeq t)]
    · rw [pow_succ (1 / 4 : ℝ) t]; linarith

/-- **Kingma–Ba Bias Correction Does NOT Fix Reddi–Kale–Kumar (`COUNTEREXAMPLE`)**:
Even starting from exact zero `(x₀, v₀) = (0, 0)` with full bias correction
`ṽ_t = v_t / (1 - β₂^t)`, non-delayed `Adam` (`β₁ = 0, β₂ = 1/4, ε = 1/10, η = 1`) still
drifts the wrong way on `O53.rkkSeq` (`x_{3k} ≥ k / 10 → +∞` while the mean gradient is
`+1/3 > 0`, minimizer `-∞`). -/
theorem rkk_bc_adam_wrong_way_drift :
    ∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 := by
  intro k; induction k with
  | zero => simp [bcAdam1D]
  | succ k ih =>
    have hm := rkkSeq_mod k
    set p0 := bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)
    set v1 := (1 / 4 : ℝ) * p0.2 + (1 - 1 / 4) * rkkSeq (3 * k) ^ 2
    set vt1 := v1 / (1 - (1 / 4 : ℝ) ^ (3 * k + 1))
    set v2 := (1 / 4 : ℝ) * v1 + (1 - 1 / 4) * rkkSeq (3 * k + 1) ^ 2
    set vt2 := v2 / (1 - (1 / 4 : ℝ) ^ (3 * k + 2))
    set v3 := (1 / 4 : ℝ) * v2 + (1 - 1 / 4) * rkkSeq (3 * k + 2) ^ 2
    set vt3 := v3 / (1 - (1 / 4 : ℝ) ^ (3 * k + 3))
    have hx_step : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * (k + 1))).1 =
        p0.1 - 3 / (Real.sqrt vt1 + 1 / 10) + 1 / (Real.sqrt vt2 + 1 / 10) +
          1 / (Real.sqrt vt3 + 1 / 10) := by
      have hv1_eq : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).2 = v1 := rfl
      have hv2_eq : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 2)).2 = v2 := by
        change (1 / 4 : ℝ) * (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).2 +
          (1 - 1 / 4) * rkkSeq (3 * k + 1) ^ 2 = v2
        rw [hv1_eq]
      have h3 : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * (k + 1))).1 =
          (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 2)).1 -
            rkkSeq (3 * k + 2) / (Real.sqrt vt3 + 1 / 10) := by
        rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega]
        change (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 2)).1 -
            1 * (rkkSeq (3 * k + 2) /
              (Real.sqrt (((1 / 4 : ℝ) * (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 2)).2 +
                (1 - 1 / 4) * rkkSeq (3 * k + 2) ^ 2) / (1 - (1 / 4 : ℝ) ^ (3 * k + 3))) + 1 / 10)) = _
        rw [hv2_eq, one_mul]
      have h2 : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 2)).1 =
          (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).1 -
            rkkSeq (3 * k + 1) / (Real.sqrt vt2 + 1 / 10) := by
        rw [show 3 * k + 2 = (3 * k + 1) + 1 by omega]
        change (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).1 -
            1 * (rkkSeq (3 * k + 1) /
              (Real.sqrt (((1 / 4 : ℝ) * (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).2 +
                (1 - 1 / 4) * rkkSeq (3 * k + 1) ^ 2) / (1 - (1 / 4 : ℝ) ^ (3 * k + 2))) + 1 / 10)) = _
        rw [hv1_eq, one_mul]
      have h1 : (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k + 1)).1 =
          p0.1 - rkkSeq (3 * k) / (Real.sqrt vt1 + 1 / 10) := by
        change p0.1 - 1 * (rkkSeq (3 * k) / (Real.sqrt vt1 + 1 / 10)) = _
        rw [one_mul]
      rw [h3, h2, h1, hm.1, hm.2.1, hm.2.2]; ring
    have hv0_b := bcAdam1D_v_bounds (3 * k)
    have hpow_pos : ∀ m : ℕ, 0 < (1 / 4 : ℝ) ^ m := fun m => by positivity
    -- Bound 1: `3 / (√vt1 + 1/10) ≤ 10 / 9` for ALL `k : ℕ`!
    have hs1 : 3 / (Real.sqrt vt1 + 1 / 10) ≤ 10 / 9 := by
      have hvt1_ge : (13 / 5 : ℝ) ^ 2 ≤ vt1 := by
        cases k with
        | zero =>
          dsimp only [vt1, v1, p0]; simp [bcAdam1D, rkkSeq]; norm_num
        | succ m =>
          have hv0_ge : 3 / 4 ≤ p0.2 := by
            have h3k : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
            have hm_prev := bcAdam1D_v_bounds (3 * m + 2)
            have hv_eq : p0.2 = (1 / 4 : ℝ) * (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * m + 2)).2 +
                (1 - 1 / 4) * rkkSeq (3 * m + 2) ^ 2 := by
              dsimp only [p0]; rw [h3k]; rfl
            rw [hv_eq, (rkkSeq_mod m).2.2]; linarith [hm_prev.1]
          have hv1_ge : 111 / 16 ≤ v1 := by dsimp only [v1]; rw [hm.1]; linarith
          have hd_pos : 0 < 1 - (1 / 4 : ℝ) ^ (3 * (m + 1) + 1) := by
            have hlt : (1 / 4 : ℝ) ^ (3 * (m + 1) + 1) < 1 :=
              pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega)
            linarith
          have hd_le : 1 - (1 / 4 : ℝ) ^ (3 * (m + 1) + 1) ≤ 1 := by linarith [hpow_pos (3 * (m + 1) + 1)]
          rw [show vt1 = v1 / (1 - (1 / 4 : ℝ) ^ (3 * (m + 1) + 1)) from rfl, le_div_iff₀ hd_pos]
          nlinarith
      have hsq1 : 13 / 5 ≤ Real.sqrt vt1 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 5)]; exact Real.sqrt_le_sqrt hvt1_ge
      rw [div_le_iff₀ (by linarith)]; linarith
    -- Bound 2: `1 / (√vt2 + 1/10) ≥ 10 / 19`!
    have hs2 : 10 / 19 ≤ 1 / (Real.sqrt vt2 + 1 / 10) := by
      have hv1_le9 : v1 ≤ 9 := by dsimp only [v1]; rw [hm.1]; linarith [hv0_b.2, hpow_pos (3 * k)]
      have hv2_le3 : v2 ≤ 3 := by dsimp only [v2]; rw [hm.2.1]; linarith
      have hd2_ge : 15 / 16 ≤ 1 - (1 / 4 : ℝ) ^ (3 * k + 2) := by
        have h : (1 / 4 : ℝ) ^ (3 * k + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hvt2_le : vt2 ≤ (9 / 5 : ℝ) ^ 2 := by
        dsimp only [vt2]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hsq2 : Real.sqrt vt2 ≤ 9 / 5 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]; exact Real.sqrt_le_sqrt hvt2_le
      rw [le_div_iff₀ (by linarith [Real.sqrt_nonneg vt2])]; linarith
    -- Bound 3: `1 / (√vt3 + 1/10) ≥ 20 / 27`!
    have hs3 : 20 / 27 ≤ 1 / (Real.sqrt vt3 + 1 / 10) := by
      have hv1_le9 : v1 ≤ 9 := by dsimp only [v1]; rw [hm.1]; linarith [hv0_b.2, hpow_pos (3 * k)]
      have hv2_le3 : v2 ≤ 3 := by dsimp only [v2]; rw [hm.2.1]; linarith
      have hv3_le : v3 ≤ 3 / 2 := by dsimp only [v3]; rw [hm.2.2]; linarith
      have hd3_ge : 63 / 64 ≤ 1 - (1 / 4 : ℝ) ^ (3 * k + 3) := by
        have h : (1 / 4 : ℝ) ^ (3 * k + 3) ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      have hvt3_le : vt3 ≤ (5 / 4 : ℝ) ^ 2 := by
        dsimp only [vt3]; rw [div_le_iff₀ (by linarith)]; nlinarith
      have hsq3 : Real.sqrt vt3 ≤ 5 / 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]; exact Real.sqrt_le_sqrt hvt3_le
      rw [le_div_iff₀ (by linarith [Real.sqrt_nonneg vt3])]; linarith
    rw [hx_step]; push_cast; linarith

private lemma bcAms1D_v_eq_and_vh (t : ℕ) :
    (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.1 ≤ 9 * (1 - (1 / 4 : ℝ) ^ t) ∧
    (1 ≤ t → (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) := by
  induction t with
  | zero => exact ⟨by simp [bcAms1D], fun h => by omega⟩
  | succ t ih =>
    have hg := rkkSeq_sq_le_nine t
    have hv_le : (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (t + 1)).2.1 ≤ 9 * (1 - (1 / 4 : ℝ) ^ (t + 1)) := by
      dsimp only [bcAms1D]; rw [pow_succ (1 / 4 : ℝ) t]; linarith [ih.1]
    refine ⟨hv_le, fun _ => ?_⟩
    cases t with
    | zero => simp [bcAms1D, rkkSeq]; norm_num
    | succ m =>
      have hvh_prev : (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (m + 1)).2.2 = 9 := ih.2 (by omega)
      have hden : 0 < 1 - (1 / 4 : ℝ) ^ (m + 2) := by
        have : (1 / 4 : ℝ) ^ (m + 2) < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
      have hvt_le : (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (m + 2)).2.1 / (1 - (1 / 4 : ℝ) ^ (m + 2)) ≤ 9 := by
        rw [div_le_iff₀ hden]; linarith
      change max (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (m + 1)).2.2
        ((bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (m + 2)).2.1 / (1 - (1 / 4 : ℝ) ^ (m + 2))) = 9
      rw [hvh_prev, max_eq_left hvt_le]

/-- **Bias-Corrected `AMSGrad` Exact Rescue on Reddi–Kale–Kumar (`FULL_TARGET`)**:
From exact zero `(0, 0, 0)`, `vh_t = 9` locks permanently for ALL `t ≥ 1` and
`x_{3k} = -(10 / 31) * k → -∞` exactly! -/
theorem rkk_bc_amsgrad_rescue :
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k) := by
  have hvh : ∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9 :=
    fun t ht => (bcAms1D_v_eq_and_vh t).2 ht
  refine ⟨hvh, fun k => ?_⟩
  induction k with
  | zero => simp [bcAms1D]
  | succ k ih =>
    have hm := rkkSeq_mod k
    have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hstep_x : ∀ t : ℕ,
        (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (t + 1)).1 =
        (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).1 - rkkSeq t / (31 / 10) := fun t => by
      have hvh1 : (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (t + 1)).2.2 = 9 := hvh (t + 1) (by omega)
      change (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).1 -
          1 * (rkkSeq t / (Real.sqrt (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (t + 1)).2.2 + 1 / 10)) = _
      rw [hvh1, hsqrt9]; norm_num
    have heq : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [heq, hstep_x (3 * k + 2), hstep_x (3 * k + 1), hstep_x (3 * k), ih, hm.1, hm.2.1, hm.2.2]
    push_cast; ring

/-! ### 5. Concrete Non-Convex Witness (`CONCRETE_INSTANCE`) -/

private lemma one_sub_cos_descent_o60 (a b : ℝ) :
    (1 - Real.cos b) ≤ (1 - Real.cos a) + Real.sin a * (b - a) + (1 / 2) * (b - a) ^ 2 := by
  have hf : ∀ t, HasDerivAt (fun u => 1 - Real.cos u) (Real.sin t) t := fun t => by
    simpa using (Real.hasDerivAt_cos t).const_sub 1
  have hg : ∀ t, HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin
  let φ : ℝ → ℝ := fun u =>
    (1 - Real.cos a) + Real.sin a * (u - a) + (1 / 2) * (u - a) ^ 2 - (1 - Real.cos u)
  have hφd : ∀ u, HasDerivAt φ (Real.sin a + (u - a) - Real.sin u) u := fun u => by
    have h1 : HasDerivAt (fun t => Real.sin a * (t - a)) (Real.sin a) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (Real.sin a)
    have h2 : HasDerivAt (fun t => (1 / 2 : ℝ) * (t - a) ^ 2) (u - a) u := by
      exact ((((hasDerivAt_id u).sub_const a).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
    exact (((hasDerivAt_const u (1 - Real.cos a)).fun_add h1).fun_add h2).fun_sub (hf u) |>.congr_deriv (by ring)
  have hψd : ∀ u, HasDerivAt (fun t => Real.sin a + (t - a) - Real.sin t) (1 - Real.cos u) u := fun u => by
    exact (((hasDerivAt_const u (Real.sin a)).fun_add ((hasDerivAt_id u).sub_const a)).fun_sub (hg u)).congr_deriv (by ring)
  have hψ_mono : Monotone (fun t => Real.sin a + (t - a) - Real.sin t) :=
    monotone_of_deriv_nonneg (fun u => (hψd u).differentiableAt) fun u => by
      rw [(hψd u).deriv]; linarith [Real.cos_le_one u]
  rcases le_total a b with hab | hba
  · have hm : MonotoneOn φ (Set.Ici a) :=
      monotoneOn_of_deriv_nonneg (convex_Ici a)
        (fun u _ => (hφd u).continuousAt.continuousWithinAt)
        (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [(hφd u).deriv]
          have hu_ge : a ≤ u := Set.mem_Ici.mp (interior_subset (s := Set.Ici a) hu)
          have := hψ_mono hu_ge; simpa using this
    have hle := hm Set.left_mem_Ici hab hab; dsimp only [φ] at hle; linarith
  · have hm : AntitoneOn φ (Set.Iic a) :=
      antitoneOn_of_deriv_nonpos (convex_Iic a)
        (fun u _ => (hφd u).continuousAt.continuousWithinAt)
        (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [(hφd u).deriv]
          have hu_le : u ≤ a := Set.mem_Iic.mp (interior_subset (s := Set.Iic a) hu)
          have := hψ_mono hu_le; simpa using this
    have hle := hm hba Set.right_mem_Iic hba; dsimp only [φ] at hle; linarith

/-- **Concrete Non-Convex Witness (`CONCRETE_INSTANCE`)**:
1. Bias-corrected non-delayed RKK 3-cycle separation from exact `(0, 0)`: `Adam` drifts right
   `x_{3k} ≥ k / 10 → +∞` while `AMSGrad` locks `vh_t = 9` and drifts left `x_{3k} = -10k / 31`.
2. Non-convex, non-interpolated (`σ² = 1/4 > 0`) `d = 2, n = 2` objective
   `f(x) = 2 - cos x₀ - cos x₁` (`x₀ = ![π/2, π/2]`, `β₁ = β₂ = 1/2, ε = 1, η = 1/50`):
   non-delayed bias-corrected `AMSGrad` obeys `O(1 / T) + 1 / 10` for ALL `T ≥ 1`. -/
theorem o60_bc_amsgrad_witness :
    (∀ k : ℕ, (k : ℝ) / 10 ≤ (bcAdam1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1) ∧
    (∀ t ≥ 1, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 t).2.2 = 9) ∧
    (∀ k : ℕ, (bcAms1D rkkSeq (1 / 4) (1 / 10) 1 (3 * k)).1 = -(10 / 31 : ℝ) * k) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 =>
          sqNorm (gradF (bcAmsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1120 / T + 1 / 10) := by
  refine ⟨rkk_bc_adam_wrong_way_drift, rkk_bc_amsgrad_rescue.1, rkk_bc_amsgrad_rescue.2,
    fun T hT => ?_⟩
  intro f gradF g x0
  have hfx0 : f x0 = 2 := by simp [f, x0, Real.cos_pi_div_two]
  refine ⟨hfx0, ?_⟩
  have hmain := bc_amsgrad_stochastic_nonconvex_conv (d := 2) (n := 2) (T := T)
    (by decide) hT f gradF g
    (fMin := 0) (L := 1) (G := 3 / 2) (σ := 1 / 2) (β₁ := 1 / 2) (β₂ := 1 / 2) (ε := 1) (η := 1 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x => by dsimp only [f]; linarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)])
    (fun x y => by
      dsimp only [f, gradF, vdot, sqNorm]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
      linarith [one_sub_cos_descent_o60 (x 0) (y 0), one_sub_cos_descent_o60 (x 1) (y 1)])
    (fun x y => by
      dsimp only [gradF, sqNorm]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
      have hs : ∀ a b : ℝ, (Real.sin b - Real.sin a) ^ 2 ≤ (b - a) ^ 2 := fun a b => by
        have hmono1 : Monotone (fun u : ℝ => u - Real.sin u) :=
          monotone_of_deriv_nonneg (fun u => ((hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)).differentiableAt)
            fun u => by rw [((hasDerivAt_id' u).fun_sub (Real.hasDerivAt_sin u)).deriv]; linarith [Real.cos_le_one u]
        have hmono2 : Monotone (fun u : ℝ => u + Real.sin u) :=
          monotone_of_deriv_nonneg (fun u => ((hasDerivAt_id' u).fun_add (Real.hasDerivAt_sin u)).differentiableAt)
            fun u => by rw [((hasDerivAt_id' u).fun_add (Real.hasDerivAt_sin u)).deriv]; linarith [Real.neg_one_le_cos u]
        have habs : |Real.sin b - Real.sin a| ≤ |b - a| := by
          rcases le_total a b with h | h
          · have h1 : a - Real.sin a ≤ b - Real.sin b := hmono1 h
            have h2 : a + Real.sin a ≤ b + Real.sin b := hmono2 h
            rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
          · have h1 : b - Real.sin b ≤ a - Real.sin a := hmono1 h
            have h2 : b + Real.sin b ≤ a + Real.sin a := hmono2 h
            rw [abs_of_nonpos (sub_nonpos.mpr h)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        rw [← sq_abs (Real.sin b - Real.sin a), ← sq_abs (b - a)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith [hs (x 0) (y 0), hs (x 1) (y 1)])
    (fun x i => by
      fin_cases i
      · simp [g, gradF, Fin.sum_univ_two]; ring
      · simp [g, gradF])
    (fun j x i => by
      fin_cases j <;> fin_cases i <;> simp [g]
      · rw [abs_le]; exact ⟨by linarith [Real.neg_one_le_sin (x 0)], by linarith [Real.sin_le_one (x 0)]⟩
      · exact le_trans (Real.abs_sin_le_one (x 1)) (by norm_num)
      · rw [abs_le]; exact ⟨by linarith [Real.neg_one_le_sin (x 0)], by linarith [Real.sin_le_one (x 0)]⟩
      · exact le_trans (Real.abs_sin_le_one (x 1)) (by norm_num))
    (fun x => by simp [g, gradF, sqNorm, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) x0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [hfx0] at hmain
  have hcoeff : 4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1))) +
      4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
        ((1 + 1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 +
          3 * 1 * (1 + (1 / 2 / (1 - 1 / 2)) ^ 2) * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
        (1 / (3 / 2 + 1)) +
      4 * (2 : ℝ) * (1 / 1) * (3 / 2) ^ 2 *
        (1 / 2 / (1 - 1 / 2) + 3 * 1 * (1 / 50) * (1 / 1) * (1 / 2 / (1 - 1 / 2))) /
        (1 / (3 / 2 + 1)) ≤ 1120 := by norm_num
  have hvar_c : 4 * (1 / 50 : ℝ) *
      (1 * (1 / 1) ^ 2 + 1 ^ 2 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) ^ 4 /
        (2 * (1 / (3 / 2 + 1)))) / (1 / (3 / 2 + 1)) * (1 / 2) ^ 2 ≤ 1 / 10 := by norm_num
  have hdiv : 4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1)) * T) +
      4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
        ((1 + 1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 +
          3 * 1 * (1 + (1 / 2 / (1 - 1 / 2)) ^ 2) * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
        ((1 / (3 / 2 + 1)) * T) +
      4 * (2 : ℝ) * (1 / 1) * (3 / 2) ^ 2 *
        (1 / 2 / (1 - 1 / 2) + 3 * 1 * (1 / 50) * (1 / 1) * (1 / 2 / (1 - 1 / 2))) /
        ((1 / (3 / 2 + 1)) * T) =
      (4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1))) +
        4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
          ((1 + 1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 +
            3 * 1 * (1 + (1 / 2 / (1 - 1 / 2)) ^ 2) * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
          (1 / (3 / 2 + 1)) +
        4 * (2 : ℝ) * (1 / 1) * (3 / 2) ^ 2 *
          (1 / 2 / (1 - 1 / 2) + 3 * 1 * (1 / 50) * (1 / 1) * (1 / 2 / (1 - 1 / 2))) /
          (1 / (3 / 2 + 1))) / T := by
    field_simp [hT_pos.ne']
  dsimp only at hmain; simp only [Nat.cast_ofNat] at hmain; rw [hdiv] at hmain
  linarith [div_le_div_of_nonneg_right hcoeff hT_pos.le]

end TheoryLab.NNSubRiemannian.O60BCAMSGrad
