import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence
import TheoryLab.NNSubRiemannian.M46FactoredInductionDynamicsAndAsymEoS
import TheoryLab.NNSubRiemannian.M49FactoredUnbalancedEoSAndBalancing
import TheoryLab.NNSubRiemannian.M50FactoredGlobalSelfBalancingAndBlowup

/-!
# M51 (`M-5` | `M46 × M49 × M50 × O-2`):
# Sharp `η = √2 / π` Imbalance-Decay Boundary, General Period-`(k+1)` `(-)(+)^k` Blowup Family,
# Anti-Balanced `2 / π` Sharp Dichotomy, and `p = 5, r = 1, η = 2` Three-Basin Trichotomy

Closes the `1 / π < η < η_*` regime left open by `M50`:
1. **Universal `√2 / π` Imbalance Contraction (`factoredDup_sqrt2_div_pi_imbalance_decay`)**:
   For ALL `0 < r < p`, ALL `0 < η ≤ √2 / π`, and ALL `st₀ ∈ ℝ²`, `|c_{t+1}| ≤ |c_t|` forever,
   with strict decay `|c_{t+1}| < |c_t|` whenever `c_t ≠ 0` and `α_t w_t ≠ log(p / r)`.
2. **Sharp Anti-Balanced `2 / π` Dichotomy (`factoredDup_anti_balanced_dichotomy`)**:
   Extends `M49.factoredDup_antibalanced_trap` to the exact boundary `η = 2 / π` (still global
   collapse to `(0, 0)`) and proves geometric blowup `|α_t| → +∞`, `δ_t → -∞`,
   `dupLogitCE → +∞` for ALL `η > 2 / π` at large `|α₀|`.
3. **General Period-`(k+1)` `(-)(+)^k` Balance Algebra & `η > √2 / π` Asymptotic Limit
   (`factoredDup_period_kp1_balance_algebra`, `factoredDup_asymp_sqrt2_div_pi_blowup_exists`)**:
   For ALL `k ≥ 1` and `x > 1, y ∈ (0, 1)` solving `(x + 1)/(x - 1) = ((1 + y)/(1 - y))^k`,
   proves `(1 + x)(1 - y)^k = (x - 1)(1 + y)^k = μ_k` and `μ_k² = (x² - 1)(1 - y²)^k`. Thus for
   EVERY `x > √2`, all sufficiently large `k` yield `μ_k > 1` and `√2 / π_k < η_k`
   (and `η_k < 2 / π_k < η_*(π_k)` when `x < 2`).
4. **General Period-`(k+1)` `(-)(+)^k` Blowup Cone (`factoredDup_period_kp1_blowup`)**:
   For ALL `k ≥ 1`, `0 < r < p`, balanced `η` with `μ > 1`, and ANY `(1 - y)/(1 + y) < r_a ≤ r_b < 1`,
   proves an explicit large-`|u₀|` wedge where `|u_{(k+1)t}|` grows geometrically at rate
   `((1 + μ)/2)^t`, driving `|c_{(k+1)t}| → +∞`, `δ_{(k+1)t} → -∞`, and `dupLogitCE → +∞`.
5. **Same-Parameter Three-Basin Trichotomy Witness (`m51_sub_etastar_trichotomy_witness`)**:
   At `p = 5, r = 1, η = 2` (`k = 2`, `1/π = 6/5 < √2/π < 2 < 2/π = 12/5 < η_* = 6/√5 < η_c(0)`):
   - Balanced `(5/4, 5/4)` converges linearly to `(√log 5, √log 5)` (`dupLogitCE → binEntropy (5/6)`);
   - Anti-balanced `(10, -10)` collapses globally to `(0, 0)`;
   - Unbalanced `(35/2, -5/2)` (`u₀ = 15, v₀ = 20`) explodes geometrically along `(-)(+)(+)`!
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M46FactoredInd
open TheoryLab.NNSubRiemannian.M49FactoredUnbalanced
open TheoryLab.NNSubRiemannian.M50FactoredGlobal

namespace TheoryLab.NNSubRiemannian.M51FactoredSharpBlowup

/-! ### 0. Local Elementary Helpers -/

private lemma selSigmoid_pos_m51 (d : ℝ) : 0 < selSigmoid d := by
  unfold selSigmoid; positivity

private lemma selSigmoid_lt_one_m51 (d : ℝ) : selSigmoid d < 1 := by
  unfold selSigmoid
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-d)])

private lemma selSigmoid_neg_le_exp_m51 (d : ℝ) : selSigmoid (-d) ≤ Real.exp (-d) := by
  unfold selSigmoid; rw [neg_neg, inv_eq_one_div, div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ Real.exp (-d) * Real.exp d := by rw [← Real.exp_add]; simp
  nlinarith only [h1, Real.exp_pos (-d)]

private lemma one_sub_selSigmoid_le_exp_m51 (d : ℝ) : 1 - selSigmoid d ≤ Real.exp (-d) := by
  have h : 1 - selSigmoid d = selSigmoid (-d) := by
    unfold selSigmoid
    have hp : 0 < Real.exp (-d) := Real.exp_pos (-d)
    rw [neg_neg, Real.exp_neg]
    field_simp [hp.ne', (show 1 + Real.exp (-d) ≠ 0 by positivity),
      (show 1 + (Real.exp (-d))⁻¹ ≠ 0 by positivity)]
    ring
  rw [h]; exact selSigmoid_neg_le_exp_m51 d

private lemma selSigmoid_at_log_m51 {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    selSigmoid (Real.log (p / r)) = p / (p + r) := by
  unfold selSigmoid
  rw [← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hp hr)), inv_div]
  field_simp [hp.ne', hr.ne', (show p + r ≠ 0 by linarith)]

private lemma selSigmoid_strictMono_m51 : StrictMono selSigmoid := fun a b hab => by
  unfold selSigmoid
  exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.mpr (show -b < -a by linarith)])

private lemma bernoulli_one_sub_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * t ≤ (1 - t) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : (1 - (n : ℝ) * t) * (1 - t) ≤ (1 - t) ^ n * (1 - t) :=
      mul_le_mul_of_nonneg_right ih (by linarith only [ht1])
    nlinarith only [h1, sq_nonneg t]

private lemma tanh_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos t)]
  have hdiff : ∀ s : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (s * Real.sinh s) s :=
    fun s => (((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)).congr_deriv (by simp only [id]; ring)
  have hmono : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hdiff s).continuousAt.continuousWithinAt)
      (fun s _ => (hdiff s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hdiff s).deriv]
        have hs0 : 0 ≤ s := interior_subset hs
        exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
  linarith only [h0]

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hprod : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith only [hu0, hu1]
  have hle : 1 ≤ (1 + 2 * u) * Real.exp (-u) := hprod.trans (mul_le_mul_of_nonneg_left h1 (by linarith only [hu0]))
  calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ 1 + 2 * u := by rw [inv_le_iff_one_le_mul₀ (Real.exp_pos (-u))]; exact hle

private lemma inv_one_sub_le_exp_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    (1 - s)⁻¹ ≤ Real.exp (2 * s) := by
  have h1 : (1 - s)⁻¹ ≤ 1 + 2 * s := by
    rw [inv_le_iff_one_le_mul₀ (by linarith only [hs1])]; nlinarith only [hs0, hs1]
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * s)])

private lemma dupLogitCE_ge_pi_neg {p r δ : ℝ} (hr : 0 < r) (hrp : r < p) :
    (p / (p + r)) * (-δ) ≤ dupLogitCE p r δ := by
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < p / (p + r) := div_pos hp hpr
  have hπ1 : p / (p + r) < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  rw [dupLogitCE_eq_lse hp hr]
  have h1 : 0 ≤ Real.log (1 + Real.exp δ) :=
    Real.log_nonneg (by linarith [Real.exp_pos δ])
  linarith only [h1]

private lemma exp_neg_le_div_two_pow {t : ℕ} {a b : ℝ} (ha : 0 < a) (hμ : 1 < b)
    (hstep : 1 ≤ a * (b - 1) * 2) :
    Real.exp (-(a * b ^ (2 * t))) ≤ Real.exp (-a) / (2 : ℝ) ^ t := by
  have hpow : 1 + (2 * t : ℝ) * (b - 1) ≤ b ^ (2 * t) := by
    have h := one_add_mul_le_pow (by linarith only [hμ] : -2 ≤ b - 1) (2 * t)
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith only [this])
      _ = 1 := Real.log_exp 1
  have hlin : (t : ℝ) * Real.log 2 ≤ a * (b ^ (2 * t) - 1) := by
    have h1 : (t : ℝ) * Real.log 2 ≤ (t : ℝ) := by nlinarith only [hlog2, Nat.cast_nonneg (α := ℝ) t]
    have h2 : (t : ℝ) ≤ a * ((2 * t : ℝ) * (b - 1)) := by
      have : (t : ℝ) * 1 ≤ (t : ℝ) * (a * (b - 1) * 2) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg t)
      linarith only [this]
    have h3 : a * ((2 * t : ℝ) * (b - 1)) ≤ a * (b ^ (2 * t) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [hpow]) ha.le
    linarith only [h1, h2, h3]
  have heq : Real.exp (-a) / (2 : ℝ) ^ t = Real.exp (-a - (t : ℝ) * Real.log 2) := by
    rw [Real.exp_sub, show (t : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ t) by rw [Real.log_pow],
      Real.exp_log (by positivity)]
  rw [heq]; exact Real.exp_le_exp.mpr (by linarith only [hlin])

/-! ### 1. Universal `√2 / π` Imbalance Decay & Sharp `2 / π` Anti-Balanced Dichotomy -/

/-- **Universal `√2 / π` Imbalance Contraction**:
For ALL `0 < r < p` (`π = p / (p + r)`), ALL `0 < η ≤ √2 / π`, and ALL `st₀ : ℝ × ℝ`,
`c_t = α_t² - w_t²` satisfies `|c_{t+1}| ≤ |c_t|` and `|c_t| ≤ |c₀|` for every `t`,
with strict decay `|c_{t+1}| < |c_t|` whenever `c_t ≠ 0` and `α_t w_t ≠ log (p / r)`. -/
theorem factoredDup_sqrt2_div_pi_imbalance_decay {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
    (∀ t : ℕ, |c (t + 1)| ≤ |c t|) ∧
    (∀ t : ℕ, |c t| ≤ |c 0|) ∧
    (∀ t : ℕ, c t ≠ 0 → (st t).1 * (st t).2 ≠ Real.log (p / r) → |c (t + 1)| < |c t|) := by
  intro st c
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  set π := p / (p + r)
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hπ_lt : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  have hηπ : η * π ≤ Real.sqrt 2 := (le_div_iff₀ hπ0).mp hη_hi
  have hfac : ∀ t : ℕ, |1 - (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2| ≤ 1 ∧
      ((st t).1 * (st t).2 ≠ Real.log (p / r) →
        |1 - (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2| < 1) := fun t => by
    set δ := (st t).1 * (st t).2
    set g := selSigmoid δ - π
    have hs0 : 0 < selSigmoid δ := selSigmoid_pos_m51 δ
    have hs1 : selSigmoid δ < 1 := selSigmoid_lt_one_m51 δ
    have hg_abs : |g| < π := abs_lt.mpr ⟨by linarith only [hs0], by linarith only [hs1, hπ_gt]⟩
    have hηg_lt : |η * g| < Real.sqrt 2 := by
      rw [abs_mul, abs_of_pos hη0]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hg_abs hη0) hηπ
    have hsq_lt : (η * g) ^ 2 < 2 := by
      rw [← sq_abs]
      calc |η * g| ^ 2 < Real.sqrt 2 ^ 2 := pow_lt_pow_left₀ hηg_lt (abs_nonneg _) (by norm_num)
        _ = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨abs_le.mpr ⟨by linarith only [hsq_lt], by linarith only [sq_nonneg (η * g)]⟩, fun hne => ?_⟩
    have hg_ne : g ≠ 0 := by
      intro h0
      have heq : selSigmoid δ = selSigmoid (Real.log (p / r)) := by
        rw [selSigmoid_at_log_m51 hp hr]; linarith only [h0]
      exact hne (selSigmoid_strictMono_m51.injective heq)
    have hsq_pos : 0 < (η * g) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hη0.ne' hg_ne)
    exact abs_lt.mpr ⟨by linarith only [hsq_lt], by linarith only [hsq_pos]⟩
  have hstep_eq : ∀ t : ℕ, |c (t + 1)| =
      |1 - (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2| * |c t| := fun t => by
    dsimp only [c, st]; rw [Function.iterate_succ_apply']
    rw [(factoredDup_macro_identities p r η _).2.1, abs_mul]
  have hdec : ∀ t : ℕ, |c (t + 1)| ≤ |c t| := fun t => by
    rw [hstep_eq t]
    exact (mul_le_mul_of_nonneg_right (hfac t).1 (abs_nonneg _)).trans_eq (one_mul _)
  refine ⟨hdec, fun t => ?_, fun t hcne hdne => ?_⟩
  · induction t with
    | zero => exact le_rfl
    | succ k ih => exact (hdec k).trans ih
  · rw [hstep_eq t]
    exact (mul_lt_mul_of_pos_right ((hfac t).2 hdne) (abs_pos.mpr hcne)).trans_eq (one_mul _)

/-- **Sharp Anti-Balanced `2 / π` Dichotomy**:
On the exact anti-balanced axis `α₀ = -w₀` (`u₀ = 0`):
- For ALL `0 < η ≤ 2 / π` (including the exact boundary `η = 2 / π`!), `(α_t, -α_t) → (0, 0)` globally.
- For ALL `η > 2 / π`, there exists `A₀ > 0` such that every `|α₀| ≥ A₀` blows up geometrically
  at rate `(η π / 2)^t`, driving `α_t w_t → -∞` and `dupLogitCE p r (α_t w_t) → +∞`. -/
theorem factoredDup_anti_balanced_dichotomy {p r η : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    (0 < η → η ≤ 2 / π → ∀ α₀ : ℝ,
      Tendsto (fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)) atTop (𝓝 (0, 0))) ∧
    (2 / π < η → ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ α₀ : ℝ, A₀ ≤ |α₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
      (∀ t : ℕ, A₀ * (η * π / 2) ^ t ≤ |(st t).1|) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop atTop) := by
  intro π
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hπ_lt : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  have haxis : ∀ α₀ : ℝ, ∀ t : ℕ,
      ((factoredDupGDStep p r η)^[t] (α₀, -α₀)).1 =
        -((factoredDupGDStep p r η)^[t] (α₀, -α₀)).2 := fun α₀ t => by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']; dsimp only [factoredDupGDStep]; rw [ih]; ring
  constructor
  · intro hη0 hη_hi α₀
    rcases lt_or_eq_of_le hη_hi with hlt | rfl
    · exact (factoredDup_antibalanced_trap hr hrp hη0 hlt α₀).2.1
    · set st := fun t : ℕ => (factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)
      set a := fun t : ℕ => |(st t).1|
      have hfac_bd : ∀ x : ℝ, |1 - (2 / π) * selSigmoid (-(x ^ 2))| < 1 := fun x => by
        have hs0 : 0 < selSigmoid (-(x ^ 2)) := selSigmoid_pos_m51 _
        have hs_le : selSigmoid (-(x ^ 2)) ≤ 1 / 2 :=
          (selSigmoid_strictMono_m51.monotone (by linarith only [sq_nonneg x] : -(x ^ 2) ≤ 0)).trans_eq
            (by unfold selSigmoid; norm_num)
        have hlt2 : (2 / π) * selSigmoid (-(x ^ 2)) < 2 := by
          calc (2 / π) * selSigmoid (-(x ^ 2)) ≤ (2 / π) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hs_le (by positivity)
            _ = 1 / π := by ring
            _ < 2 := (div_lt_iff₀ hπ0).mpr (by linarith only [hπ_gt])
        exact abs_lt.mpr ⟨by linarith only [hlt2], by linarith only [mul_pos (show 0 < 2 / π by positivity) hs0]⟩
      have hstep : ∀ t : ℕ, a (t + 1) = |1 - (2 / π) * selSigmoid (-(a t ^ 2))| * a t := fun t => by
        dsimp only [a, st]; rw [Function.iterate_succ_apply']; dsimp only [factoredDupGDStep]
        have ha := haxis α₀ t
        have hprod : ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1 *
            ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).2 =
            -(|((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1| ^ 2) := by
          rw [show ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).2 =
            -((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1 by linarith only [ha], sq_abs]; ring
        rw [hprod, show ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1 -
            (2 / π) * ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).2 *
              (selSigmoid (-(|((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1| ^ 2)) - π) =
            -(1 - (2 / π) * selSigmoid (-(|((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1| ^ 2))) *
              ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1 by
              rw [show ((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).2 =
                -((factoredDupGDStep p r (2 / π))^[t] (α₀, -α₀)).1 by linarith only [ha]]
              field_simp [hπ0.ne']; ring]
        rw [abs_mul, abs_neg]
      have hanti_a : Antitone a := antitone_nat_of_succ_le fun t => by
        rw [hstep t]
        exact (mul_le_mul_of_nonneg_right (hfac_bd (a t)).le (abs_nonneg _)).trans_eq (one_mul _)
      have hconv_a : Tendsto a atTop (𝓝 (⨅ t, a t)) :=
        tendsto_atTop_ciInf hanti_a ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
      set L := ⨅ t, a t
      have hL0 : 0 ≤ L := le_ciInf fun t => abs_nonneg _
      have hL_zero : L = 0 := by
        by_contra hne
        have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
        have hcont : Continuous (fun x : ℝ => |1 - (2 / π) * selSigmoid (-(x ^ 2))| * x) := by
          have : Continuous selSigmoid := by
            unfold selSigmoid
            exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀ (fun z => (add_pos zero_lt_one (Real.exp_pos (-z))).ne')
          exact ((continuous_const.sub (continuous_const.mul (this.comp (continuous_pow 2 |>.neg)))).abs).mul continuous_id
        have hlim : Tendsto (fun t => a (t + 1)) atTop (𝓝 (|1 - (2 / π) * selSigmoid (-(L ^ 2))| * L)) := by
          have heq : (fun t => a (t + 1)) = (fun t => |1 - (2 / π) * selSigmoid (-(a t ^ 2))| * a t) :=
            funext hstep
          rw [heq]; exact (hcont.tendsto L).comp hconv_a
        have hfix : |1 - (2 / π) * selSigmoid (-(L ^ 2))| * L = L :=
          tendsto_nhds_unique hlim (hconv_a.comp (tendsto_add_atTop_nat 1))
        linarith only [hfix, mul_lt_mul_of_pos_right (hfac_bd L) hL_pos]
      rw [hL_zero] at hconv_a
      have h1 : Tendsto (fun t => (st t).1) atTop (𝓝 0) :=
        squeeze_zero_norm (fun _ => le_rfl) (by simpa [a, Real.norm_eq_abs] using hconv_a)
      have h2 : Tendsto (fun t => (st t).2) atTop (𝓝 0) := by
        have heq : (fun t => (st t).2) = (fun t => -(st t).1) := funext fun t => by linarith only [haxis α₀ t]
        rw [heq]; simpa using h1.neg
      exact h1.prodMk_nhds h2
  · intro hη_gt
    have hη0 : 0 < η := lt_trans (div_pos (by norm_num) hπ0) hη_gt
    have hηπ_gt : 2 < η * π := (div_lt_iff₀ hπ0).mp hη_gt
    set ρ : ℝ := η * π / 2
    have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; linarith only [hηπ_gt]
    set ε : ℝ := (η * π - 2) / (2 * η)
    have hε_pos : 0 < ε := div_pos (by linarith only [hηπ_gt]) (by positivity)
    set A₀ : ℝ := max 1 (Real.sqrt (Real.log (1 / ε)))
    have hA₀_pos : 0 < A₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨A₀, hA₀_pos, fun α₀ hα₀ => ?_⟩
    set st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (α₀, -α₀)
    have hgrow : ∀ t : ℕ, A₀ * ρ ^ t ≤ |(st t).1| := fun t => by
      induction t with
      | zero => simpa [st] using hα₀
      | succ k ih =>
        have hAk : A₀ ≤ |(st k).1| :=
          calc A₀ = A₀ * 1 := (mul_one A₀).symm
            _ ≤ A₀ * ρ ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ hρ_gt1.le) hA₀_pos.le
            _ ≤ |(st k).1| := ih
        have hsq : Real.log (1 / ε) ≤ (st k).1 ^ 2 := by
          have h1 : Real.sqrt (Real.log (1 / ε)) ≤ |(st k).1| := (le_max_right _ _).trans hAk
          rw [← sq_abs]
          rcases le_or_gt (Real.log (1 / ε)) 0 with hle | hpos
          · exact hle.trans (sq_nonneg _)
          · exact (Real.sq_sqrt hpos.le).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        have hsig : selSigmoid (-((st k).1 ^ 2)) ≤ ε := by
          refine (selSigmoid_neg_le_exp_m51 _).trans ?_
          calc Real.exp (-((st k).1 ^ 2)) ≤ Real.exp (-Real.log (1 / ε)) :=
                Real.exp_le_exp.mpr (by linarith only [hsq])
            _ = ε := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε_pos), one_div, inv_inv]
        have hstep_ge : ρ * |(st k).1| ≤ |(st (k + 1)).1| := by
          dsimp only [st]; rw [Function.iterate_succ_apply']; dsimp only [factoredDupGDStep]
          have ha := haxis α₀ k
          rw [show ((factoredDupGDStep p r η)^[k] (α₀, -α₀)).2 =
            -((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 by linarith only [ha]]
          rw [show ((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 *
                -((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 =
              -(((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 ^ 2) by ring]
          rw [show ((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 -
              η * -((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 *
                (selSigmoid (-(((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 ^ 2)) - π) =
              -(η * (π - selSigmoid (-(((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 ^ 2))) - 1) *
                ((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 by ring]
          rw [abs_mul, abs_neg]
          have hηε : η * selSigmoid (-(((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 ^ 2)) ≤
              (η * π - 2) / 2 :=
            (mul_le_mul_of_nonneg_left hsig hη0.le).trans_eq (by dsimp only [ε]; field_simp [hη0.ne'])
          have hmul_ge : ρ ≤ η * (π - selSigmoid (-(((factoredDupGDStep p r η)^[k] (α₀, -α₀)).1 ^ 2))) - 1 := by
            dsimp only [ρ]; linarith only [hηε]
          rw [abs_of_pos (lt_of_lt_of_le (by linarith only [hρ_gt1]) hmul_ge)]
          exact mul_le_mul_of_nonneg_right hmul_ge (abs_nonneg _)
        calc A₀ * ρ ^ (k + 1) = ρ * (A₀ * ρ ^ k) := by ring
          _ ≤ ρ * |(st k).1| := mul_le_mul_of_nonneg_left ih (by linarith only [hρ_gt1])
          _ ≤ |(st (k + 1)).1| := hstep_ge
    have hbot : Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop atBot := by
      have htop : Tendsto (fun t : ℕ => (A₀ * ρ ^ t) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (Tendsto.const_mul_atTop hA₀_pos (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1))
      exact tendsto_atBot_mono (fun t => by
        have ha := haxis α₀ t
        have heq : (st t).1 * (st t).2 = -|(st t).1| ^ 2 := by
          rw [show (st t).2 = -(st t).1 by linarith only [ha], sq_abs]; ring
        have hρ0 : 0 ≤ ρ := by linarith only [hρ_gt1]
        rw [heq]; exact neg_le_neg (pow_le_pow_left₀ (by positivity) (hgrow t) 2))
        (tendsto_neg_atTop_atBot.comp htop)
    have hce : Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop atTop :=
      tendsto_atTop_mono (fun _ => dupLogitCE_ge_pi_neg hr hrp)
        (Tendsto.const_mul_atTop hπ0 (tendsto_neg_atBot_atTop.comp hbot))
    exact ⟨hgrow, hbot, hce⟩

/-! ### 2. General Period-`(k+1)` `(-)(+)^k` Balance Algebra & `η > √2 / π` Asymptotic Limit -/

/-- **Exact Period-`(k+1)` `(-)(+)^k` Balance Algebra**:
If `x > 1`, `0 < y < 1`, and `(x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k`, then with
`η = x + y` and `π = x / (x + y)`:
`1/2 < π < 1`, `η π = x`, `η (1 - π) = y`, `(1 + x)(1 - y)^k = (x - 1)(1 + y)^k =: μ_k`,
and **`μ_k² = (x² - 1)(1 - y²)^k`**. -/
theorem factoredDup_period_kp1_balance_algebra {k : ℕ} {x y : ℝ}
    (hx : 1 < x) (hy0 : 0 < y) (hy1 : y < 1)
    (hbal : (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k) :
    let η := x + y
    let π := x / (x + y)
    let μ := (1 + x) * (1 - y) ^ k
    1 / 2 < π ∧ π < 1 ∧
    η * π = x ∧ η * (1 - π) = y ∧
    (x - 1) * (1 + y) ^ k = μ ∧
    μ ^ 2 = (x ^ 2 - 1) * (1 - y ^ 2) ^ k := by
  intro η π μ
  have hη0 : 0 < η := by linarith only [hx, hy0]
  have hπ_gt : 1 / 2 < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hη0]; linarith only [hy1, hx]
  have hπ_lt : π < 1 := (div_lt_one hη0).mpr (by linarith only [hy0])
  have hηπ : η * π = x := mul_div_cancel₀ x hη0.ne'
  have hη1m : η * (1 - π) = y := by dsimp only [η, π]; field_simp [hη0.ne']; ring
  have hcross : (x - 1) * (1 + y) ^ k = μ := by
    rw [div_pow] at hbal
    have h1 : (x + 1) * (1 - y) ^ k = (x - 1) * (1 + y) ^ k := by
      field_simp [(show x - 1 ≠ 0 by linarith only [hx]), pow_ne_zero k (show 1 - y ≠ 0 by linarith only [hy1])] at hbal
      linarith only [hbal]
    dsimp only [μ]; linarith only [h1]
  have hsq : μ ^ 2 = (x ^ 2 - 1) * (1 - y ^ 2) ^ k := by
    calc μ ^ 2 = ((1 + x) * (1 - y) ^ k) * ((x - 1) * (1 + y) ^ k) := by rw [hcross, sq]
      _ = (x ^ 2 - 1) * ((1 - y) * (1 + y)) ^ k := by rw [mul_pow]; ring
      _ = (x ^ 2 - 1) * (1 - y ^ 2) ^ k := by congr 1; ring
  exact ⟨hπ_gt, hπ_lt, hηπ, hη1m, hcross, hsq⟩

/-- **Sharp `η > √2 / π` Asymptotic Limit**:
For EVERY `x > √2`, there exists `k₀ ≥ 1` such that for ALL `k ≥ k₀`,
`y_k = tanh (log ((x + 1)/(x - 1)) / (2 k))` yields an exact Period-`(k+1)` balanced pair
`(η_k, π_k) = (x + y_k, x / (x + y_k))` with **`μ_k > 1`** and **`√2 / π_k < η_k`**
(and if `x < 2`, also **`η_k < 2 / π_k < 1 / √(π_k (1 - π_k))`**). -/
theorem factoredDup_asymp_sqrt2_div_pi_blowup_exists {x : ℝ} (hx : Real.sqrt 2 < x) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let c := Real.log ((x + 1) / (x - 1))
      let y := Real.tanh (c / (2 * k))
      let η := x + y
      let π := x / (x + y)
      0 < y ∧ y < 1 ∧
      (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k ∧
      1 < (1 + x) * (1 - y) ^ k ∧
      Real.sqrt 2 / π < η ∧
      (x < 2 → η < 2 / π ∧ 2 / π < 1 / Real.sqrt (π * (1 - π))) := by
  have hx1 : 1 < x := lt_trans (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hx
  have hx2 : 2 < x ^ 2 := by
    calc (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < x ^ 2 := pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) (by norm_num)
  set c := Real.log ((x + 1) / (x - 1))
  have hc_pos : 0 < c := Real.log_pos ((one_lt_div (by linarith only [hx1])).mpr (by linarith only [hx1]))
  set k₀ : ℕ := max 1 (max (Nat.ceil ((x ^ 2 - 1) * c ^ 2 / (2 * (x ^ 2 - 2))) + 1)
    (Nat.ceil (2 * x * c) + 1))
  refine ⟨k₀, le_max_left _ _, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set t := c / (2 * k)
  have ht_pos : 0 < t := div_pos hc_pos (by positivity)
  set y := Real.tanh t
  have hy0 : 0 < y := by
    dsimp only [y]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr ht_pos) (Real.cosh_pos t)
  have hy1 : y < 1 := by
    dsimp only [y]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
    exact Real.sinh_lt_cosh t
  have hrat : (1 + y) / (1 - y) = Real.exp (2 * t) := by
    dsimp only [y]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    have h1 : 1 + ((Real.exp t - Real.exp (-t)) / 2) / ((Real.exp t + Real.exp (-t)) / 2) =
        2 * Real.exp t / (Real.exp t + Real.exp (-t)) := by field_simp [hden]; ring
    have h2 : 1 - ((Real.exp t - Real.exp (-t)) / 2) / ((Real.exp t + Real.exp (-t)) / 2) =
        2 * Real.exp (-t) / (Real.exp t + Real.exp (-t)) := by field_simp [hden]; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ (by norm_num),
      ← Real.exp_sub, show t - -t = 2 * t by ring]
  have hbal : (x + 1) / (x - 1) = ((1 + y) / (1 - y)) ^ k := by
    rw [hrat, ← Real.exp_nat_mul]
    rw [show (k : ℝ) * (2 * t) = c by dsimp only [t]; field_simp [hk_pos.ne'],
      Real.exp_log (div_pos (by linarith only [hx1]) (by linarith only [hx1]))]
  obtain ⟨_hπ_gt, hπ_lt, hηπ, _hη1m, _hcross, hsq⟩ :=
    factoredDup_period_kp1_balance_algebra hx1 hy0 hy1 hbal
  have hy_le_t : y ≤ t := tanh_le_self_of_nonneg ht_pos.le
  have hk_bd1 : (x ^ 2 - 1) * c ^ 2 / (2 * (x ^ 2 - 2)) < (k : ℝ) := by
    have hceil := Nat.le_ceil ((x ^ 2 - 1) * c ^ 2 / (2 * (x ^ 2 - 2)))
    have hkle : Nat.ceil ((x ^ 2 - 1) * c ^ 2 / (2 * (x ^ 2 - 2))) + 1 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have hkr : (Nat.ceil ((x ^ 2 - 1) * c ^ 2 / (2 * (x ^ 2 - 2))) : ℝ) + 1 ≤ k := by exact_mod_cast hkle
    linarith only [hceil, hkr]
  have hky2 : (k : ℝ) * y ^ 2 ≤ c ^ 2 / (4 * k) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hy_le_t 2) hk_pos.le).trans_eq
      (by dsimp only [t]; field_simp [hk_pos.ne']; ring)
  have hy2_le1 : y ^ 2 ≤ 1 := by
    calc y ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hy0.le hy1.le 2
      _ = 1 := one_pow 2
  have hbern := bernoulli_one_sub_pow (sq_nonneg y) hy2_le1 k
  have hμ_sq_gt : 1 < ((1 + x) * (1 - y) ^ k) ^ 2 := by
    rw [hsq]
    have hmul : (x ^ 2 - 1) * (1 - (k : ℝ) * y ^ 2) ≤ (x ^ 2 - 1) * (1 - y ^ 2) ^ k :=
      mul_le_mul_of_nonneg_left hbern (by linarith only [hx2])
    have h1 : (x ^ 2 - 1) * (c ^ 2 / (4 * k)) < x ^ 2 - 2 := by
      rw [show (x ^ 2 - 1) * (c ^ 2 / (4 * k)) = (x ^ 2 - 1) * c ^ 2 / (4 * k) by ring,
        div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ (by linarith only [hx2] : 0 < 2 * (x ^ 2 - 2))).mp hk_bd1
      nlinarith only [h2, hx2]
    have h2 : (x ^ 2 - 1) * ((k : ℝ) * y ^ 2) ≤ (x ^ 2 - 1) * (c ^ 2 / (4 * k)) :=
      mul_le_mul_of_nonneg_left hky2 (by linarith only [hx2])
    linarith only [hmul, h1, h2]
  have hμ_gt1 : 1 < (1 + x) * (1 - y) ^ k := by
    by_contra hle; push_neg at hle
    have hnn : 0 ≤ (1 + x) * (1 - y) ^ k := mul_nonneg (by linarith only [hx1]) (pow_nonneg (by linarith only [hy1]) k)
    linarith only [hμ_sq_gt, pow_le_pow_left₀ hnn hle 2]
  have hπ0 : 0 < x / (x + y) := div_pos (by linarith only [hx1]) (by linarith only [hx1, hy0])
  have hsqrt_lt : Real.sqrt 2 / (x / (x + y)) < x + y := by rw [div_lt_iff₀ hπ0]; linarith only [hx, hηπ]
  refine ⟨hy0, hy1, hbal, hμ_gt1, hsqrt_lt, fun hx_lt2 => ?_⟩
  have hlt_2π : x + y < 2 / (x / (x + y)) := by rw [lt_div_iff₀ hπ0]; linarith only [hx_lt2, hηπ]
  have hk_bd2 : 2 * x * c < (k : ℝ) := by
    have hceil := Nat.le_ceil (2 * x * c)
    have hkle : Nat.ceil (2 * x * c) + 1 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
    have hkr : (Nat.ceil (2 * x * c) : ℝ) + 1 ≤ k := by exact_mod_cast hkle
    linarith only [hceil, hkr]
  have h4y_lt : 4 * y < x := by
    have h1 : 4 * y ≤ 2 * c / k := by
      calc 4 * y ≤ 4 * t := by linarith only [hy_le_t]
        _ = 2 * c / k := by dsimp only [t]; field_simp [hk_pos.ne']; ring
    have h2 : 2 * c / k < x := by
      rw [div_lt_iff₀ hk_pos]
      nlinarith only [hk_bd2, hx1, hc_pos]
    linarith only [h1, h2]
  have h2π_lt_etastar : 2 / (x / (x + y)) < 1 / Real.sqrt ((x / (x + y)) * (1 - x / (x + y))) := by
    have hπp : 0 < (x / (x + y)) * (1 - x / (x + y)) := mul_pos hπ0 (by linarith only [hπ_lt])
    rw [div_lt_div_iff₀ hπ0 (Real.sqrt_pos.mpr hπp), one_mul]
    have hsq_lt : (2 * Real.sqrt ((x / (x + y)) * (1 - x / (x + y)))) ^ 2 < (x / (x + y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hπp.le]
      have h4 : 4 * (1 - x / (x + y)) < x / (x + y) := by
        have h1m : 1 - x / (x + y) = y / (x + y) := by field_simp [(show x + y ≠ 0 by linarith only [hx1, hy0])]; ring
        rw [h1m, show 4 * (y / (x + y)) = (4 * y) / (x + y) by ring]
        exact div_lt_div_of_pos_right h4y_lt (by linarith only [hx1, hy0])
      nlinarith only [h4, hπ0]
    by_contra hge; push_neg at hge
    linarith only [hsq_lt, pow_le_pow_left₀ hπ0.le hge 2]
  exact ⟨hlt_2π, h2π_lt_etastar⟩

/-! ### 3. General Period-`(k+1)` `(-)(+)^k` Blowup Cone -/

set_option maxHeartbeats 800000 in
private lemma kp1_plus_chain {p r η u₀ v₀ ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε)
    (k : ℕ) (hap : 0 < 1 - η * (1 - p / (p + r))) (hδb : η * ε < 1 + η * (1 - p / (p + r)))
    (htail : ∀ j < k,
      let uj := (factoredUVStep p r η)^[j] (u₀, v₀)
      1 - selSigmoid ((uj.1 ^ 2 - uj.2 ^ 2) / 4) ≤ ε) :
    let y := η * (1 - p / (p + r))
    let uk := (factoredUVStep p r η)^[k] (u₀, v₀)
    (1 - y) ^ k * |u₀| ≤ |uk.1| ∧ |uk.1| ≤ (1 - y + η * ε) ^ k * |u₀| ∧
    (1 + y - η * ε) ^ k * |v₀| ≤ |uk.2| ∧ |uk.2| ≤ (1 + y) ^ k * |v₀| := by
  intro y
  set π := p / (p + r)
  set ap := 1 - y
  set bp := 1 + y
  set δ := η * ε
  induction k with
  | zero => simp
  | succ m ih =>
    obtain ⟨hu_lo, hu_hi, hv_lo, hv_hi⟩ := ih (fun j hj => htail j (Nat.lt_succ_of_lt hj))
    set um := (factoredUVStep p r η)^[m] (u₀, v₀)
    set s := 1 - selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4)
    have hs_le : s ≤ ε := htail m (Nat.lt_succ_self m)
    have hs_nn : 0 ≤ s := by linarith [selSigmoid_lt_one_m51 ((um.1 ^ 2 - um.2 ^ 2) / 4)]
    have hηs_le : η * s ≤ δ := mul_le_mul_of_nonneg_left hs_le hη.le
    have hηs_nn : 0 ≤ η * s := mul_nonneg hη.le hs_nn
    have h1mg : 1 - η * (selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4) - π) = ap + η * s := by
      dsimp only [ap, y, s]; ring
    have h1pg : 1 + η * (selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4) - π) = bp - η * s := by
      dsimp only [bp, y, s]; ring
    dsimp only []
    rw [Function.iterate_succ_apply']
    have hu1 : |(factoredUVStep p r η um).1| = (ap + η * s) * |um.1| := by
      dsimp only [factoredUVStep]; rw [abs_mul, h1mg, abs_of_pos (by linarith only [hap, hηs_nn])]
    have hv1 : |(factoredUVStep p r η um).2| = (bp - η * s) * |um.2| := by
      dsimp only [factoredUVStep]; rw [abs_mul, h1pg, abs_of_pos (by linarith only [hδb, hηs_le])]
    dsimp only [um] at hu1 hv1 ⊢
    have hbpδ_nn : 0 ≤ bp - δ := by dsimp only [bp, y, δ]; linarith only [hδb]
    have hbp_nn : 0 ≤ bp := by linarith only [hbpδ_nn, mul_nonneg hη.le hε]
    have hapδ_nn : 0 ≤ ap + δ := by dsimp only [ap, y, δ]; linarith only [hap, mul_nonneg hη.le hε]
    rw [hu1, hv1, pow_succ', pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hu_lo hap.le).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hηs_nn]) (abs_nonneg _))
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hηs_le]) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hu_hi hapδ_nn)
    · exact (mul_le_mul_of_nonneg_left hv_lo hbpδ_nn).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hηs_le]) (abs_nonneg _))
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hηs_nn]) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hv_hi hbp_nn)

set_option maxHeartbeats 1200000 in
/-- **General Period-`(k+1)` `(-)(+)^k` Imbalance Blowup Theorem**:
For ALL `k ≥ 1`, ALL `0 < r < p` (`π = p / (p + r)`), ALL balanced `η > 0` with
`x := η π > 1`, `y := η (1 - π) < 1`, `(1 + x)(1 - y)^k = (x - 1)(1 + y)^k =: μ > 1`,
and ANY ratio window `(1 - y) / (1 + y) < r_a ≤ r_b < 1`, there exists `U₀ > 0` such that
EVERY `(u₀, v₀)` with `U₀ ≤ |u₀|` and `r_a |v₀| ≤ |u₀| ≤ r_b |v₀|` follows the `(-)(+)^k`
pattern forever, grows geometrically at rate `((1 + μ) / 2)^t`, and drives
`|c_{(k+1)t}| → +∞`, `δ_{(k+1)t} → -∞`, and `dupLogitCE p r (δ_{(k+1)t}) → +∞`. -/
theorem factoredDup_period_kp1_blowup {k : ℕ} (hk : 1 ≤ k) {p r η ra rb : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη : 0 < η)
    (hx_gt1 : 1 < η * (p / (p + r))) (hy_lt1 : η * (1 - p / (p + r)) < 1)
    (hbal : (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k =
      (η * (p / (p + r)) - 1) * (1 + η * (1 - p / (p + r))) ^ k)
    (hμ_gt1 : 1 < (1 + η * (p / (p + r))) * (1 - η * (1 - p / (p + r))) ^ k)
    (hra : (1 - η * (1 - p / (p + r))) / (1 + η * (1 - p / (p + r))) < ra)
    (hrab : ra ≤ rb) (hrb : rb < 1) :
    let π := p / (p + r)
    let μ := (1 + η * π) * (1 - η * (1 - π)) ^ k
    let μlo := (1 + μ) / 2
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → ra * |v₀| ≤ |u₀| → |u₀| ≤ rb * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * μlo ^ t ≤ |(uv ((k + 1) * t)).1|) ∧
      (∀ t : ℕ, ra * |(uv ((k + 1) * t)).2| ≤ |(uv ((k + 1) * t)).1| ∧
        |(uv ((k + 1) * t)).1| ≤ ((rb + 1) / 2) * |(uv ((k + 1) * t)).2|) ∧
      Tendsto (fun t : ℕ => |(st ((k + 1) * t)).1 ^ 2 - (st ((k + 1) * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st ((k + 1) * t)).1 * (st ((k + 1) * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st ((k + 1) * t)).1 * (st ((k + 1) * t)).2)) atTop atTop := by
  intro π μ μlo
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  set x := η * π
  set y := η * (1 - π)
  have hy0 : 0 < y := mul_pos hη (by linarith only [hπ1])
  set am := 1 + x; set bm := x - 1; set ap := 1 - y; set bp := 1 + y
  have ham_pos : 0 < am := by dsimp only [am]; linarith only [hx_gt1]
  have hbm_pos : 0 < bm := by dsimp only [bm]; linarith only [hx_gt1]
  have hap_pos : 0 < ap := by dsimp only [ap]; linarith only [hy_lt1]
  have hbp_pos : 0 < bp := by dsimp only [bp]; linarith only [hy0]
  set q := ap / bp
  have hq_pos : 0 < q := div_pos hap_pos hbp_pos
  have hq_lt1 : q < 1 := (div_lt_one hbp_pos).mpr (by dsimp only [ap, bp]; linarith only [hy0])
  have hRq : (am / bm) * q ^ k = 1 := by
    dsimp only [q]; rw [div_pow]; field_simp [hbm_pos.ne', hbp_pos.ne']; linarith only [hbal]
  set rMid := (rb + 1) / 2
  set gap := rMid - rb
  have hgap_pos : 0 < gap := by dsimp only [gap, rMid]; linarith only [hrb]
  have hrMid_lt1 : rMid < 1 := by dsimp only [rMid]; linarith only [hrb]
  have hra_pos : 0 < ra := lt_trans hq_pos hra
  have hrMid_pos : 0 < rMid := by linarith only [hra_pos, hrab, hgap_pos]
  have hμlo_gt1 : 1 < μlo := by dsimp only [μlo]; linarith only [hμ_gt1]
  -- Minimum ratio on all `k` positive steps `1 ≤ j ≤ k`
  set Rmin := (am / bm) * q ^ (k - 1) * ra
  have hRmin_gt1 : 1 < Rmin := by
    have hmul : (am / bm) * q ^ (k - 1) = q⁻¹ := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have h1 : (am / bm) * q ^ (k - 1) * q = 1 := by
        rw [← hRq, mul_assoc, ← pow_succ, ← hk_eq]
      exact eq_inv_of_mul_eq_one_left h1
    dsimp only [Rmin]; rw [hmul, inv_mul_eq_div, one_lt_div hq_pos]; exact hra
  -- Exponential decay constant `cd` valid on both `(-)` and all `k` `(+)` steps
  have hcd_neg : 0 < (1 - rMid ^ 2) / (4 * rMid ^ 2) :=
    div_pos (by nlinarith only [hrMid_pos, hrMid_lt1]) (by positivity)
  have hcd_pos_lo : 0 < (1 - Rmin⁻¹ ^ 2) / 4 * (am / 2 * ap ^ k) ^ 2 := by
    have hinv_lt : Rmin⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRmin_gt1
    exact mul_pos (div_pos (by nlinarith only [inv_pos.mpr (by linarith only [hRmin_gt1] : 0 < Rmin), hinv_lt]) (by norm_num)) (by positivity)
  set cd := min ((1 - rMid ^ 2) / (4 * rMid ^ 2)) ((1 - Rmin⁻¹ ^ 2) / 4 * (am / 2 * ap ^ k) ^ 2)
  have hcd_pos : 0 < cd := lt_min hcd_neg hcd_pos_lo
  -- Explicit `δ₁ = η * ε₁` controlling both growth `≥ μlo` and ratio factor `≤ 1 + 2 * C * δ`
  set C := 2 / bm + (k : ℝ) * (1 / ap + 2 / bp)
  have hC_pos : 0 < C := by positivity
  set δ₁ := min (min (am / 2) (bm / 2))
    (min (bp / 2) (min ((μ - μlo) / ap ^ k) (min (1 / (2 * C)) (gap / (4 * C)))))
  have hδ1_pos : 0 < δ₁ := lt_min
    (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (div_pos (by linarith only [hμ_gt1, show μlo = (1 + μ) / 2 from rfl]) (by positivity))
      (lt_min (by positivity) (by positivity))))
  set ε₁ := δ₁ / η
  have hε1_pos : 0 < ε₁ := div_pos hδ1_pos hη
  set U₀ := max 1 (max (Real.sqrt (Real.log (1 / ε₁) / cd)) (Real.sqrt (1 / (cd * (μlo - 1) * 2))))
  have hU0_pos : 0 < U₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha_ge : Real.log (1 / ε₁) ≤ cd * U₀ ^ 2 := by
    have h1 : Real.sqrt (Real.log (1 / ε₁) / cd) ≤ U₀ := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : Real.log (1 / ε₁) / cd ≤ U₀ ^ 2 := by
      rcases le_or_gt (Real.log (1 / ε₁) / cd) 0 with hle | hpos
      · exact hle.trans (sq_nonneg _)
      · exact (Real.sq_sqrt hpos.le).symm ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    exact (div_le_iff₀ hcd_pos).mp h2 |>.trans_eq (mul_comm _ _)
  have hdoub : 1 ≤ cd * U₀ ^ 2 * (μlo - 1) * 2 := by
    have hμsub : 0 < μlo - 1 := by linarith only [hμlo_gt1]
    have h1 : Real.sqrt (1 / (cd * (μlo - 1) * 2)) ≤ U₀ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 / (cd * (μlo - 1) * 2) ≤ U₀ ^ 2 :=
      calc 1 / (cd * (μlo - 1) * 2) = Real.sqrt (1 / (cd * (μlo - 1) * 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ U₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have := (div_le_iff₀ (by positivity : 0 < cd * (μlo - 1) * 2)).mp h2
    linarith only [this]
  have hδ1_am : δ₁ ≤ am / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1_bm : δ₁ ≤ bm / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1_bp : δ₁ ≤ bp / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1_μ : δ₁ ≤ (μ - μlo) / ap ^ k := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ1_C : C * δ₁ ≤ 1 / 2 := by
    have h : δ₁ ≤ 1 / (2 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc C * δ₁ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  have hδ1_gap : 2 * C * δ₁ ≤ gap / 2 := by
    have h : δ₁ ≤ gap / (4 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc 2 * C * δ₁ ≤ 2 * C * (gap / (4 * C)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = gap / 2 := by field_simp [hC_pos.ne']; ring
  -- Single-cycle lemma with shrinking upper slack `rMid - gap / 2^t`
  have hcycle : ∀ (t : ℕ) (u v : ℝ),
      U₀ * μlo ^ t ≤ |u| → ra * |v| ≤ |u| → |u| ≤ (rMid - gap / (2 : ℝ) ^ t) * |v| →
      let u' := (factoredUVStep p r η)^[k + 1] (u, v)
      U₀ * μlo ^ (t + 1) ≤ |u'.1| ∧
      ra * |u'.2| ≤ |u'.1| ∧
      |u'.1| ≤ (rMid - gap / (2 : ℝ) ^ (t + 1)) * |u'.2| := by
    intro t u v hu_ge hra_u hrmax_u
    set ε := ε₁ / (2 : ℝ) ^ t
    have hε_pos : 0 < ε := div_pos hε1_pos (by positivity)
    have hε_le : ε ≤ ε₁ := div_le_self hε1_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    set δ := η * ε
    have hδ_pos : 0 < δ := mul_pos hη hε_pos
    have hδ_le : δ ≤ δ₁ := (mul_le_mul_of_nonneg_left hε_le hη.le).trans_eq (mul_div_cancel₀ δ₁ hη.ne')
    have hexp_ε : Real.exp (-(cd * |u| ^ 2)) ≤ ε := by
      have hu2 : (U₀ * μlo ^ t) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
      have h1 : Real.exp (-(cd * |u| ^ 2)) ≤ Real.exp (-(cd * U₀ ^ 2 * μlo ^ (2 * t))) := by
        apply Real.exp_le_exp.mpr
        have hrew : cd * U₀ ^ 2 * μlo ^ (2 * t) = cd * (U₀ * μlo ^ t) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm t 2]; ring
        rw [hrew]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hu2 hcd_pos.le)
      have h2 := exp_neg_le_div_two_pow (t := t) (mul_pos hcd_pos (sq_pos_of_pos hU0_pos)) hμlo_gt1 hdoub
      have h3 : Real.exp (-(cd * U₀ ^ 2)) ≤ ε₁ :=
        (Real.exp_le_exp.mpr (neg_le_neg ha_ge)).trans_eq
          (by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε1_pos), one_div, inv_inv])
      exact h1.trans (h2.trans (div_le_div_of_nonneg_right h3 (by positivity)))
    have hv_pos : 0 < |v| := by
      have hu_pos : 0 < |u| := lt_of_lt_of_le (by positivity) hu_ge
      by_contra h0; push_neg at h0
      have hv0 : |v| = 0 := le_antisymm h0 (abs_nonneg v)
      rw [hv0, mul_zero] at hrmax_u; linarith only [hu_pos, hrmax_u]
    -- Step 0: `(-)` step
    have hd0_le : (u ^ 2 - v ^ 2) / 4 ≤ -(cd * |u| ^ 2) := by
      have hv_ge : |u| / rMid ≤ |v| := by
        rw [div_le_iff₀ hrMid_pos]
        exact hrmax_u.trans ((mul_le_mul_of_nonneg_right
          (sub_le_self rMid (div_nonneg hgap_pos.le (by positivity))) hv_pos.le).trans_eq (mul_comm _ _))
      have hv2 : |u| ^ 2 / rMid ^ 2 ≤ v ^ 2 := by
        rw [← sq_abs v, ← div_pow]; exact pow_le_pow_left₀ (by positivity) hv_ge 2
      have hcd1 : cd ≤ (1 - rMid ^ 2) / (4 * rMid ^ 2) := min_le_left _ _
      have hu2_eq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hu2_eq]
      have hmul : cd * |u| ^ 2 ≤ ((1 - rMid ^ 2) / (4 * rMid ^ 2)) * |u| ^ 2 :=
        mul_le_mul_of_nonneg_right hcd1 (sq_nonneg _)
      have heq : (|u| ^ 2 - |u| ^ 2 / rMid ^ 2) / 4 = -(((1 - rMid ^ 2) / (4 * rMid ^ 2)) * |u| ^ 2) := by
        field_simp [hrMid_pos.ne']; ring
      linarith only [hv2, hmul, heq]
    have hsig0 : selSigmoid ((u ^ 2 - v ^ 2) / 4) ≤ ε :=
      (selSigmoid_strictMono_m51.monotone hd0_le).trans
        ((selSigmoid_neg_le_exp_m51 _).trans hexp_ε)
    set s0 := selSigmoid ((u ^ 2 - v ^ 2) / 4)
    have hs0_pos : 0 < s0 := selSigmoid_pos_m51 _
    set u1 := factoredUVStep p r η (u, v)
    have hu1_eq : |u1.1| = (am - η * s0) * |u| := by
      dsimp only [u1, factoredUVStep]; rw [abs_mul]
      rw [show 1 - η * (s0 - π) = am - η * s0 by dsimp only [am, x]; ring,
        abs_of_pos (by linarith only [hδ1_am, hδ_le, mul_le_mul_of_nonneg_left hsig0 hη.le, ham_pos])]
    have hv1_eq : |u1.2| = (bm - η * s0) * |v| := by
      dsimp only [u1, factoredUVStep]; rw [abs_mul]
      rw [show 1 + η * (s0 - π) = -(bm - η * s0) by dsimp only [bm, x]; ring,
        abs_neg, abs_of_pos (by linarith only [hδ1_bm, hδ_le, mul_le_mul_of_nonneg_left hsig0 hη.le, hbm_pos])]
    have hu1_lo : (am - δ) * |u| ≤ |u1.1| := by
      rw [hu1_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hsig0 hη.le]) (abs_nonneg _)
    have hv1_hi : |u1.2| ≤ bm * |v| := by
      rw [hv1_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [mul_pos hη hs0_pos]) (abs_nonneg _)
    have hv1_lo : (bm - δ) * |v| ≤ |u1.2| := by
      rw [hv1_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hsig0 hη.le]) (abs_nonneg _)
    have hr1_lo : (am / bm) * |u| / |v| ≤ |u1.1| / |u1.2| := by
      rw [hu1_eq, hv1_eq]
      have hden1 : 0 < bm - η * s0 := by linarith only [hδ1_bm, hδ_le, mul_le_mul_of_nonneg_left hsig0 hη.le, hbm_pos]
      have hfrac : am / bm ≤ (am - η * s0) / (bm - η * s0) := by
        rw [div_le_div_iff₀ hbm_pos hden1]; nlinarith only [mul_pos hη hs0_pos, hbm_pos, show bm < am by dsimp only [bm, am]; linarith]
      have hm := mul_le_mul_of_nonneg_right hfrac (div_nonneg (abs_nonneg u) hv_pos.le)
      calc (am / bm) * |u| / |v| = (am / bm) * (|u| / |v|) := by ring
        _ ≤ (am - η * s0) / (bm - η * s0) * (|u| / |v|) := hm
        _ = (am - η * s0) * |u| / ((bm - η * s0) * |v|) := div_mul_div_comm _ _ _ _
    -- Prove inductively that all `j < k` steps stay in the `(+)` region with `1 - σ ≤ ε`
    have hplus_all : ∀ j ≤ k,
        let uj := (factoredUVStep p r η)^[j] u1
        ap ^ j * |u1.1| ≤ |uj.1| ∧ |uj.1| ≤ (ap + δ) ^ j * |u1.1| ∧
        (bp - δ) ^ j * |u1.2| ≤ |uj.2| ∧ |uj.2| ≤ bp ^ j * |u1.2| := by
      intro j; induction j with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm_le
        obtain ⟨hum_lo, hum_hi, hvm_lo, hvm_hi⟩ := ihm (by omega)
        -- Direct step-`m` bound from `hum_lo` and `hvm_hi`
        have htail_step : 1 - selSigmoid ((((factoredUVStep p r η)^[m] u1).1 ^ 2 -
            ((factoredUVStep p r η)^[m] u1).2 ^ 2) / 4) ≤ ε := by
          set um := (factoredUVStep p r η)^[m] u1
          have hvm_pos : 0 < |um.2| := by
            have : 0 < bp - δ := by linarith only [hδ1_bp, hδ_le, hbp_pos]
            have : 0 < |u1.2| := lt_of_lt_of_le (mul_pos (by linarith only [hδ1_bm, hδ_le, hbm_pos]) hv_pos) hv1_lo
            exact lt_of_lt_of_le (by positivity) hvm_lo
          have hrat_m : Rmin ≤ |um.1| / |um.2| := by
            have hpow : q ^ (k - 1) ≤ q ^ m := pow_le_pow_of_le_one hq_pos.le hq_lt1.le (by omega)
            have h1 : q ^ m * (|u1.1| / |u1.2|) ≤ |um.1| / |um.2| := by
              rw [show q ^ m * (|u1.1| / |u1.2|) = (ap ^ m * |u1.1|) / (bp ^ m * |u1.2|) by
                dsimp only [q]; rw [div_pow]; ring]
              have hnum_nn : 0 ≤ ap ^ m * |u1.1| := by positivity
              exact div_le_div₀ (abs_nonneg _) hum_lo hvm_pos hvm_hi
            have h2 : Rmin ≤ q ^ m * (|u1.1| / |u1.2|) := by
              have hu_div : ra ≤ |u| / |v| := (le_div_iff₀ hv_pos).mpr hra_u
              have h3 : (am / bm) * ra ≤ |u1.1| / |u1.2| := by
                have h3a : (am / bm) * ra ≤ (am / bm) * |u| / |v| := by
                  calc (am / bm) * ra ≤ (am / bm) * (|u| / |v|) := mul_le_mul_of_nonneg_left hu_div (by positivity)
                    _ = (am / bm) * |u| / |v| := (mul_div_assoc _ _ _).symm
                exact h3a.trans hr1_lo
              calc Rmin = (am / bm) * q ^ (k - 1) * ra := rfl
                _ ≤ (am / bm) * q ^ m * ra := mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow (by positivity)) hra_pos.le
                _ = q ^ m * ((am / bm) * ra) := by ring
                _ ≤ q ^ m * (|u1.1| / |u1.2|) := mul_le_mul_of_nonneg_left h3 (by positivity)
            exact h2.trans h1
          have hum_lo_u : (am / 2 * ap ^ k) * |u| ≤ |um.1| := by
            have h1 : ap ^ k ≤ ap ^ m := pow_le_pow_of_le_one hap_pos.le (by dsimp only [ap]; linarith only [hy0]) (by omega)
            have h2 : am / 2 * |u| ≤ |u1.1| := (mul_le_mul_of_nonneg_right (by linarith only [hδ1_am, hδ_le]) (abs_nonneg _)).trans hu1_lo
            calc (am / 2 * ap ^ k) * |u| = ap ^ k * (am / 2 * |u|) := by ring
              _ ≤ ap ^ m * |u1.1| := mul_le_mul h1 h2 (by positivity) (by positivity)
              _ ≤ |um.1| := hum_lo
          have hdm_ge : cd * |u| ^ 2 ≤ (um.1 ^ 2 - um.2 ^ 2) / 4 := by
            have hv_le : |um.2| ≤ Rmin⁻¹ * |um.1| := by
              have h := (le_div_iff₀ hvm_pos).mp hrat_m
              have hR_pos : 0 < Rmin := by linarith only [hRmin_gt1]
              calc |um.2| = Rmin⁻¹ * (Rmin * |um.2|) := by field_simp [hR_pos.ne']
                _ ≤ Rmin⁻¹ * |um.1| := mul_le_mul_of_nonneg_left h (inv_pos.mpr hR_pos).le
            have hv2 : um.2 ^ 2 ≤ Rmin⁻¹ ^ 2 * |um.1| ^ 2 := by
              rw [← sq_abs um.2, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
            have hu2 : (am / 2 * ap ^ k) ^ 2 * |u| ^ 2 ≤ um.1 ^ 2 := by
              rw [← sq_abs um.1, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hum_lo_u 2
            have hinv_lt : Rmin⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRmin_gt1
            have hfac_nn : 0 ≤ (1 - Rmin⁻¹ ^ 2) / 4 :=
              div_nonneg (by nlinarith only [inv_pos.mpr (by linarith only [hRmin_gt1] : 0 < Rmin), hinv_lt]) (by norm_num)
            have h1 : (1 - Rmin⁻¹ ^ 2) / 4 * um.1 ^ 2 ≤ (um.1 ^ 2 - um.2 ^ 2) / 4 := by
              rw [← sq_abs um.1]; linarith only [hv2]
            have h2 : cd * |u| ^ 2 ≤ (1 - Rmin⁻¹ ^ 2) / 4 * (am / 2 * ap ^ k) ^ 2 * |u| ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
            have h3 := mul_le_mul_of_nonneg_left hu2 hfac_nn
            linarith only [h1, h2, h3]
          exact (by
            have := selSigmoid_strictMono_m51.monotone hdm_ge
            linarith only [this] : 1 - selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4) ≤ 1 - selSigmoid (cd * |u| ^ 2)).trans
            ((one_sub_selSigmoid_le_exp_m51 _).trans hexp_ε)
        -- Advance bounds from `m` to `m + 1`
        set um := (factoredUVStep p r η)^[m] u1
        set sm := 1 - selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4)
        have hsm_nn : 0 ≤ sm := by linarith [selSigmoid_lt_one_m51 ((um.1 ^ 2 - um.2 ^ 2) / 4)]
        have hηsm_le : η * sm ≤ δ := mul_le_mul_of_nonneg_left htail_step hη.le
        have hηsm_nn : 0 ≤ η * sm := mul_nonneg hη.le hsm_nn
        rw [Function.iterate_succ_apply']
        have hum1 : |(factoredUVStep p r η um).1| = (ap + η * sm) * |um.1| := by
          dsimp only [factoredUVStep]; rw [abs_mul,
            show 1 - η * (selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4) - π) = ap + η * sm by dsimp only [ap, y, sm]; ring,
            abs_of_pos (by linarith only [hap_pos, hηsm_nn])]
        have hvm1 : |(factoredUVStep p r η um).2| = (bp - η * sm) * |um.2| := by
          dsimp only [factoredUVStep]; rw [abs_mul,
            show 1 + η * (selSigmoid ((um.1 ^ 2 - um.2 ^ 2) / 4) - π) = bp - η * sm by dsimp only [bp, y, sm]; ring,
            abs_of_pos (by linarith only [hδ1_bp, hδ_le, hηsm_le, hbp_pos])]
        dsimp only [um] at hum1 hvm1 ⊢
        rw [hum1, hvm1, pow_succ', pow_succ', pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc, mul_assoc]
        exact ⟨(mul_le_mul_of_nonneg_left hum_lo hap_pos.le).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hηsm_nn]) (abs_nonneg _)),
          (mul_le_mul_of_nonneg_right (by linarith only [hηsm_le]) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hum_hi (by linarith only [hap_pos, hδ_pos])),
          (mul_le_mul_of_nonneg_left hvm_lo (by linarith only [hδ1_bp, hδ_le, hbp_pos])).trans
            (mul_le_mul_of_nonneg_right (by linarith only [hηsm_le]) (abs_nonneg _)),
          (mul_le_mul_of_nonneg_right (by linarith only [hηsm_nn]) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hvm_hi hbp_pos.le)⟩
    -- Combine step 0 and `k` positive steps
    obtain ⟨huk_lo, huk_hi, hvk_lo, hvk_hi⟩ := hplus_all k le_rfl
    have heq_it : (factoredUVStep p r η)^[k + 1] (u, v) = (factoredUVStep p r η)^[k] u1 :=
      Function.iterate_succ_apply (factoredUVStep p r η) k (u, v)
    rw [heq_it]
    set uk := (factoredUVStep p r η)^[k] u1
    -- 1. Growth `|uk.1| ≥ U₀ * μlo^(t+1)`
    have hμ_step : μlo ≤ (am - δ) * ap ^ k := by
      have h1 : μ - δ * ap ^ k = (am - δ) * ap ^ k := by dsimp only [μ, am, ap]; ring
      have h2 : δ * ap ^ k ≤ μ - μlo :=
        (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans ((le_div_iff₀ (by positivity)).mp hδ1_μ)
      linarith only [h1, h2]
    have hgrow' : U₀ * μlo ^ (t + 1) ≤ |uk.1| := by
      calc U₀ * μlo ^ (t + 1) = μlo * (U₀ * μlo ^ t) := by ring
        _ ≤ ((am - δ) * ap ^ k) * |u| := mul_le_mul hμ_step hu_ge (by positivity) (by linarith only [hμlo_gt1, hμ_step])
        _ = ap ^ k * ((am - δ) * |u|) := by ring
        _ ≤ ap ^ k * |u1.1| := mul_le_mul_of_nonneg_left hu1_lo (by positivity)
        _ ≤ |uk.1| := huk_lo
    -- 2. Ratio lower bound `ra * |uk.2| ≤ |uk.1|`
    have hvk_pos : 0 < |uk.2| := by
      have h1 : 0 < (bm - δ) * |v| := mul_pos (by linarith only [hδ1_bm, hδ_le, hbm_pos]) hv_pos
      have h2 : 0 < (bp - δ) ^ k := pow_pos (by linarith only [hδ1_bp, hδ_le, hbp_pos]) k
      exact lt_of_lt_of_le (mul_pos h2 (lt_of_lt_of_le h1 hv1_lo)) hvk_lo
    have hlo' : ra * |uk.2| ≤ |uk.1| := by
      have h1 : ra ≤ |u| / |v| := (le_div_iff₀ hv_pos).mpr hra_u
      have h2 : q ^ k * (|u1.1| / |u1.2|) ≤ |uk.1| / |uk.2| := by
        rw [show q ^ k * (|u1.1| / |u1.2|) = (ap ^ k * |u1.1|) / (bp ^ k * |u1.2|) by
          dsimp only [q]; rw [div_pow]; ring]
        exact div_le_div₀ (abs_nonneg _) huk_lo hvk_pos hvk_hi
      have h3 : |u| / |v| ≤ q ^ k * (|u1.1| / |u1.2|) := by
        calc |u| / |v| = q ^ k * ((am / bm) * |u| / |v|) := by
              rw [show q ^ k * ((am / bm) * |u| / |v|) = ((am / bm) * q ^ k) * (|u| / |v|) by ring,
                hRq, one_mul]
          _ ≤ q ^ k * (|u1.1| / |u1.2|) := mul_le_mul_of_nonneg_left hr1_lo (by positivity)
      exact (le_div_iff₀ hvk_pos).mp (h1.trans (h3.trans h2))
    -- 3. Ratio upper bound `|uk.1| ≤ (rMid - gap / 2^(t+1)) * |uk.2|`
    have hbmδ_pos : 0 < bm - δ := by linarith only [hδ1_bm, hδ_le, hbm_pos]
    have hbpδ_pos : 0 < bp - δ := by linarith only [hδ1_bp, hδ_le, hbp_pos]
    have h1mδbp_nn : 0 ≤ 1 - δ / bp :=
      sub_nonneg.mpr ((div_le_one hbp_pos).mpr (by linarith only [hδ1_bp, hδ_le, hbp_pos]))
    have hfac_exp : (bm / (bm - δ)) * (((ap + δ) / (bp - δ)) / q) ^ k ≤ 1 + gap / (2 : ℝ) ^ (t + 1) := by
      have h1 : bm / (bm - δ) ≤ Real.exp (2 * (δ / bm)) := by
        rw [show bm / (bm - δ) = (1 - δ / bm)⁻¹ by field_simp [hbm_pos.ne']]
        exact inv_one_sub_le_exp_two (by positivity) (by rw [div_le_iff₀ hbm_pos]; linarith only [hδ1_bm, hδ_le])
      have h2 : ((ap + δ) / (bp - δ)) / q ≤ Real.exp ((1 / ap + 2 / bp) * δ) := by
        rw [show ((ap + δ) / (bp - δ)) / q = (1 + δ / ap) * (1 - δ / bp)⁻¹ by
          dsimp only [q]; field_simp [hap_pos.ne', hbp_pos.ne']]
        have ha_e : 1 + δ / ap ≤ Real.exp (δ / ap) := by linarith [Real.add_one_le_exp (δ / ap)]
        have hb_e : (1 - δ / bp)⁻¹ ≤ Real.exp (2 * (δ / bp)) :=
          inv_one_sub_le_exp_two (by positivity) (by rw [div_le_iff₀ hbp_pos]; linarith only [hδ1_bp, hδ_le])
        exact (mul_le_mul ha_e hb_e (inv_nonneg.mpr h1mδbp_nn) (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring)
      have h2_nn : 0 ≤ ((ap + δ) / (bp - δ)) / q :=
        div_nonneg (div_nonneg (by positivity) hbpδ_pos.le) hq_pos.le
      have hprod : (bm / (bm - δ)) * (((ap + δ) / (bp - δ)) / q) ^ k ≤ Real.exp (C * δ) := by
        have h2k := pow_le_pow_left₀ h2_nn h2 k
        exact (mul_le_mul h1 h2k (pow_nonneg h2_nn k) (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp only [C]; ring)
      have hCδ : C * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδ_le hC_pos.le).trans hδ1_C
      have hlin := exp_le_one_add_two_mul (by positivity) hCδ
      have h2C : 2 * C * δ ≤ gap / (2 : ℝ) ^ (t + 1) := by
        have hδ_eq : δ = δ₁ / (2 : ℝ) ^ t := by dsimp only [δ, ε, ε₁]; field_simp [hη.ne']
        rw [hδ_eq, show 2 * C * (δ₁ / (2 : ℝ) ^ t) = (2 * C * δ₁) / (2 : ℝ) ^ t by ring,
          show gap / (2 : ℝ) ^ (t + 1) = (gap / 2) / (2 : ℝ) ^ t by rw [pow_succ, div_div, mul_comm]]
        exact div_le_div_of_nonneg_right hδ1_gap (by positivity)
      exact hprod.trans (hlin.trans (by linarith only [h2C]))
    have hhi' : |uk.1| ≤ (rMid - gap / (2 : ℝ) ^ (t + 1)) * |uk.2| := by
      have hu1_hi : |u1.1| ≤ am * |u| := by
        rw [hu1_eq]; exact mul_le_mul_of_nonneg_right (by linarith only [mul_pos hη hs0_pos]) (abs_nonneg _)
      have hnum : |uk.1| ≤ am * (ap + δ) ^ k * |u| :=
        huk_hi.trans ((mul_le_mul_of_nonneg_left hu1_hi (by positivity)).trans_eq (by ring))
      have hden : (bm - δ) * (bp - δ) ^ k * |v| ≤ |uk.2| :=
        (show (bm - δ) * (bp - δ) ^ k * |v| = (bp - δ) ^ k * ((bm - δ) * |v|) by ring).trans_le
          ((mul_le_mul_of_nonneg_left hv1_lo (pow_nonneg hbpδ_pos.le k)).trans hvk_lo)
      have hden_pos : 0 < (bm - δ) * (bp - δ) ^ k * |v| :=
        mul_pos (mul_pos (by linarith only [hδ1_bm, hδ_le, hbm_pos])
          (pow_pos (by linarith only [hδ1_bp, hδ_le, hbp_pos]) k)) hv_pos
      have hrat_hi : |uk.1| / |uk.2| ≤ ((bm / (bm - δ)) * (((ap + δ) / (bp - δ)) / q) ^ k) * (|u| / |v|) := by
        refine (div_le_div₀ (by positivity) hnum hden_pos hden).trans_eq ?_
        have h1 : (am / bm) * q ^ k = 1 := hRq
        rw [show ((bm / (bm - δ)) * (((ap + δ) / (bp - δ)) / q) ^ k) * (|u| / |v|) =
            ((am / bm) * q ^ k) * (((bm / (bm - δ)) * (((ap + δ) / (bp - δ)) / q) ^ k) * (|u| / |v|)) by
          rw [h1, one_mul]]
        rw [div_pow, show (((ap + δ) / (bp - δ)) / q) ^ k = (ap + δ) ^ k / ((bp - δ) ^ k * q ^ k) by
          rw [div_pow, div_pow, div_div]]
        field_simp [hbm_pos.ne', hq_pos.ne', hbmδ_pos.ne', hbpδ_pos.ne', hv_pos.ne']
        dsimp only [q]; rw [div_pow]; field_simp [hbp_pos.ne']
      have hrmax_div : |u| / |v| ≤ rMid - gap / (2 : ℝ) ^ t := (div_le_iff₀ hv_pos).mpr hrmax_u
      have hstep_r : (1 + gap / (2 : ℝ) ^ (t + 1)) * (rMid - gap / (2 : ℝ) ^ t) ≤
          rMid - gap / (2 : ℝ) ^ (t + 1) := by
        have hlt1 : rMid - gap / (2 : ℝ) ^ t ≤ 1 := by linarith only [hrMid_lt1, div_pos hgap_pos (by positivity : (0 : ℝ) < 2 ^ t)]
        have hsplit : gap / (2 : ℝ) ^ t = 2 * (gap / (2 : ℝ) ^ (t + 1)) := by
          rw [pow_succ]; ring
        have hm := mul_le_mul_of_nonneg_left hlt1 (div_nonneg hgap_pos.le (by positivity : (0 : ℝ) ≤ 2 ^ (t + 1)))
        linarith only [hm, hsplit]
      have hfin : |uk.1| / |uk.2| ≤ rMid - gap / (2 : ℝ) ^ (t + 1) :=
        hrat_hi.trans ((mul_le_mul hfac_exp hrmax_div (by positivity) (by positivity)).trans hstep_r)
      exact (div_le_iff₀ hvk_pos).mp hfin
    exact ⟨hgrow', hlo', hhi'⟩
  refine ⟨U₀, hU0_pos, fun u₀ v₀ hu₀ hra₀ hrb₀ => ?_⟩
  set st := fun t : ℕ => (factoredDupGDStep p r η)^[t] (fromUV (u₀, v₀))
  set uv := fun t : ℕ => (factoredUVStep p r η)^[t] (u₀, v₀)
  have hind : ∀ t : ℕ, U₀ * μlo ^ t ≤ |(uv ((k + 1) * t)).1| ∧
      ra * |(uv ((k + 1) * t)).2| ≤ |(uv ((k + 1) * t)).1| ∧
      |(uv ((k + 1) * t)).1| ≤ (rMid - gap / (2 : ℝ) ^ t) * |(uv ((k + 1) * t)).2| := fun t => by
    induction t with
    | zero =>
      refine ⟨by simpa [uv] using hu₀, by simpa [uv] using hra₀, ?_⟩
      simpa [uv, gap, rMid] using hrb₀
    | succ m ih =>
      have hrew : (k + 1) * (m + 1) = (k + 1) + (k + 1) * m := by ring
      have heq : uv ((k + 1) * (m + 1)) = (factoredUVStep p r η)^[k + 1] (uv ((k + 1) * m)) := by
        dsimp only [uv]; rw [hrew, Function.iterate_add_apply]
      rw [heq]; exact hcycle m _ _ ih.1 ih.2.1 ih.2.2
  have hst_uv : ∀ t : ℕ, toUV (st t) = uv t := fun t => by
    dsimp only [st, uv]; rw [toUV_iterate, toUV_fromUV]
  have hgrow_u : ∀ t : ℕ, U₀ * μlo ^ t ≤ |(uv ((k + 1) * t)).1| := fun t => (hind t).1
  have hrat_t : ∀ t : ℕ, ra * |(uv ((k + 1) * t)).2| ≤ |(uv ((k + 1) * t)).1| ∧
      |(uv ((k + 1) * t)).1| ≤ rMid * |(uv ((k + 1) * t)).2| := fun t =>
    ⟨(hind t).2.1, (hind t).2.2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [div_pos hgap_pos (by positivity : (0 : ℝ) < 2 ^ t)]) (abs_nonneg _))⟩
  have htop_u : Tendsto (fun t : ℕ => (U₀ * μlo ^ t) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      (Tendsto.const_mul_atTop hU0_pos (tendsto_pow_atTop_atTop_of_one_lt hμlo_gt1))
  have hc_top : Tendsto (fun t : ℕ => |(st ((k + 1) * t)).1 ^ 2 - (st ((k + 1) * t)).2 ^ 2|) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (Tendsto.const_mul_atTop (inv_pos.mpr hrMid_pos) htop_u)
    have hdec := (factoredDup_uv_decoupling p r η (st ((k + 1) * t))).2.2.1
    rw [hst_uv] at hdec; rw [hdec, abs_mul]
    have hv_ge : |(uv ((k + 1) * t)).1| / rMid ≤ |(uv ((k + 1) * t)).2| :=
      (div_le_iff₀ hrMid_pos).mpr ((hrat_t t).2.trans_eq (mul_comm _ _))
    calc rMid⁻¹ * (U₀ * μlo ^ t) ^ 2 ≤ rMid⁻¹ * |(uv ((k + 1) * t)).1| ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hgrow_u t) 2) (by positivity)
      _ = |(uv ((k + 1) * t)).1| * (|(uv ((k + 1) * t)).1| / rMid) := by ring
      _ ≤ |(uv ((k + 1) * t)).1| * |(uv ((k + 1) * t)).2| :=
          mul_le_mul_of_nonneg_left hv_ge (abs_nonneg _)
  have hδ_bot : Tendsto (fun t : ℕ => (st ((k + 1) * t)).1 * (st ((k + 1) * t)).2) atTop atBot := by
    refine tendsto_atBot_mono (fun t => ?_)
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hcd_neg htop_u))
    have hdec := (factoredDup_uv_decoupling p r η (st ((k + 1) * t))).2.1
    rw [hst_uv] at hdec; rw [hdec]
    have hv_ge : |(uv ((k + 1) * t)).1| / rMid ≤ |(uv ((k + 1) * t)).2| :=
      (div_le_iff₀ hrMid_pos).mpr ((hrat_t t).2.trans_eq (mul_comm _ _))
    have hv2 : |(uv ((k + 1) * t)).1| ^ 2 / rMid ^ 2 ≤ (uv ((k + 1) * t)).2 ^ 2 := by
      rw [← sq_abs (uv ((k + 1) * t)).2, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hv_ge 2
    have hu2 : (U₀ * μlo ^ t) ^ 2 ≤ |(uv ((k + 1) * t)).1| ^ 2 := pow_le_pow_left₀ (by positivity) (hgrow_u t) 2
    calc ((uv ((k + 1) * t)).1 ^ 2 - (uv ((k + 1) * t)).2 ^ 2) / 4
        = (|(uv ((k + 1) * t)).1| ^ 2 - (uv ((k + 1) * t)).2 ^ 2) / 4 := by rw [sq_abs]
      _ ≤ (|(uv ((k + 1) * t)).1| ^ 2 - |(uv ((k + 1) * t)).1| ^ 2 / rMid ^ 2) / 4 := by linarith only [hv2]
      _ = -(((1 - rMid ^ 2) / (4 * rMid ^ 2)) * |(uv ((k + 1) * t)).1| ^ 2) := by
          field_simp [hrMid_pos.ne']; ring
      _ ≤ -(((1 - rMid ^ 2) / (4 * rMid ^ 2)) * (U₀ * μlo ^ t) ^ 2) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hu2 hcd_neg.le)
  have hce_top : Tendsto (fun t : ℕ => dupLogitCE p r ((st ((k + 1) * t)).1 * (st ((k + 1) * t)).2)) atTop atTop :=
    tendsto_atTop_mono (fun _ => dupLogitCE_ge_pi_neg hr hrp)
      (Tendsto.const_mul_atTop hπ0 (tendsto_neg_atBot_atTop.comp hδ_bot))
  exact ⟨hgrow_u, hrat_t, hc_top, hδ_bot, hce_top⟩

/-! ### 4. Same-Parameter Three-Basin Trichotomy Witness (`p = 5, r = 1, η = 2`) -/

/-- **Same-Parameter Three-Basin Trichotomy (`p = 5, r = 1, η = 2`, `k = 2`)**:
At `π = 5/6, δ* = log 5, η = 2`:
1. Exact strict threshold chain:
   `1 / π = 6 / 5 < √2 / π < 2 < 2 / π = 12 / 5 < η_* = 6 / √5 < η_c(0) = 36 / (5 log 5)`.
2. **Balanced `(5/4, 5/4)`** (`v₀ = 0`): converges to `(√log 5, √log 5)` and `dupLogitCE → binEntropy (5/6)`.
3. **Anti-balanced `(10, -10)`** (`u₀ = 0`): collapses globally to `(0, 0)`.
4. **Unbalanced wedge `(3/5 ≤ |u₀|/|v₀| ≤ 4/5)`**: for some `U₀ > 0`, every initialization with
   `U₀ ≤ |u₀|` explodes along `(-)(+)(+)` with `|u_{3t}| ≥ U₀ * (59/54)^t`, `|c_{3t}| → +∞`, `δ_{3t} → -∞`, `dupLogitCE → +∞`! -/
theorem m51_sub_etastar_trichotomy_witness :
    let π := (5 : ℝ) / (5 + 1)
    let η := (2 : ℝ)
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let ηc0 := 1 / (Real.log (5 / 1) * (π * (1 - π)))
    1 / π < Real.sqrt 2 / π ∧
    Real.sqrt 2 / π < η ∧
    η < 2 / π ∧
    2 / π < ηs ∧
    ηs < ηc0 ∧
    (Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) atTop
      (𝓝 (Real.sqrt (Real.log 5), Real.sqrt (Real.log 5))) ∧
     Tendsto (fun t : ℕ => dupLogitCE 5 1
      (((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
       ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2)) atTop (𝓝 (binEntropy π))) ∧
    Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (10, -10)) atTop (𝓝 (0, 0)) ∧
    (∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → (3 / 5 : ℝ) * |v₀| ≤ |u₀| → |u₀| ≤ (4 / 5 : ℝ) * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep 5 1 η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * (59 / 54 : ℝ) ^ t ≤ |(uv (3 * t)).1|) ∧
      Tendsto (fun t : ℕ => |(st (3 * t)).1 ^ 2 - (st (3 * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st (3 * t)).1 * (st (3 * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE 5 1 ((st (3 * t)).1 * (st (3 * t)).2)) atTop atTop) := by
  intro π η ηs ηc0
  have hπ_eq : π = 5 / 6 := by dsimp only [π]; norm_num
  have h1 : 1 / π < Real.sqrt 2 / π := by
    rw [hπ_eq]; exact div_lt_div_of_pos_right (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
  have h2 : Real.sqrt 2 / π < η := by
    rw [hπ_eq]; dsimp only [η]; rw [div_lt_iff₀ (by norm_num)]
    have hsq : Real.sqrt 2 ^ 2 < ((5 / 3 : ℝ)) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    by_contra hge; push_neg at hge; linarith only [hsq, pow_le_pow_left₀ (by norm_num) hge 2]
  have h3 : η < 2 / π := by rw [hπ_eq]; dsimp only [η]; norm_num
  have h4 : 2 / π < ηs := by
    rw [hπ_eq]; dsimp only [ηs]
    have hsq : (12 / 5 : ℝ) ^ 2 < (1 / Real.sqrt (5 / 6 * (1 - 5 / 6))) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    by_contra hge; push_neg at hge
    linarith only [hsq, pow_le_pow_left₀ (by positivity) hge 2]
  have h5 : ηs < ηc0 := (factoredDup_step_thresholds_lt_eos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)).2.1
  -- 2. Balanced `(5/4, 5/4)` local Banach contraction on `[6/5, 4/3]`
  have hbal_conv :
      Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) atTop
        (𝓝 (Real.sqrt (Real.log 5), Real.sqrt (Real.log 5))) ∧
      Tendsto (fun t : ℕ => dupLogitCE 5 1
        (((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
         ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2)) atTop (𝓝 (binEntropy π)) := by
    have hlog5_lo : (1.6 : ℝ) < Real.log 5 := by
      have he1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5 : Real.exp (8 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 ^ 8 < (5 : ℝ) ^ 5 := lt_of_lt_of_le (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
      have he85 : Real.exp (8 / 5 : ℝ) < 5 := by
        by_contra hge; push_neg at hge; linarith only [h5, hlt, pow_le_pow_left₀ (by norm_num) hge 5]
      exact (show (1.6 : ℝ) = 8 / 5 by norm_num) ▸ (Real.lt_log_iff_exp_lt (by norm_num)).mpr he85
    have hlog5_hi : Real.log 5 < (1.62 : ℝ) := by
      have he1 : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h5 : Real.exp (81 / 50 : ℝ) ^ 50 = Real.exp 1 ^ 81 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hgt : (5 : ℝ) ^ 50 < Real.exp 1 ^ 81 := lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
      have he81 : 5 < Real.exp (81 / 50 : ℝ) := by
        by_contra hle; push_neg at hle; linarith only [h5, hgt, pow_le_pow_left₀ (Real.exp_pos (81 / 50 : ℝ)).le hle 50]
      exact (show (1.62 : ℝ) = 81 / 50 by norm_num) ▸ (Real.log_lt_iff_lt_exp (by norm_num)).mpr he81
    set xs := Real.sqrt (Real.log 5)
    have hxs_lo : (63 / 50 : ℝ) < xs := by
      rw [show (63 / 50 : ℝ) = Real.sqrt ((63 / 50 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hlog5_lo])
    have hxs_hi : xs < (32 / 25 : ℝ) := by
      rw [show (32 / 25 : ℝ) = Real.sqrt ((32 / 25 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by linarith only [hlog5_lo]) (by linarith only [hlog5_hi])
    set f : ℝ → ℝ := factoredBalStep 5 1 η
    have hdiag : ∀ t : ℕ, (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4) =
        (f^[t] (5 / 4), f^[t] (5 / 4)) := fun t => by
      induction t with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        ext <;> dsimp only [factoredDupGDStep, f, factoredBalStep] <;> rw [sq]
    have hfix : f xs = xs := by
      dsimp only [f, factoredBalStep, η]
      rw [Real.sq_sqrt (by linarith only [hlog5_lo]),
        show selSigmoid (Real.log 5) = 5 / (5 + 1) by simpa using selSigmoid_at_log_m51 (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 1)]
      ring
    have hderiv_bd : ∀ x ∈ Set.Icc (6 / 5 : ℝ) (4 / 3), |deriv f x| ≤ 3 / 5 := fun x hx => by
      have hsd : ∀ y : ℝ, HasDerivAt selSigmoid (selSigmoid y * (1 - selSigmoid y)) y := fun y => by
        unfold selSigmoid
        have hden : 1 + Real.exp (-y) ≠ 0 := (add_pos zero_lt_one (Real.exp_pos (-y))).ne'
        have h1 : HasDerivAt (fun z => 1 + Real.exp (-z)) (-Real.exp (-y)) y :=
          (((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).const_add 1).congr_deriv (by ring)
        exact (h1.inv hden).congr_deriv (by field_simp [hden]; ring)
      have hdf : HasDerivAt f (1 - 2 * (selSigmoid (x ^ 2) - 5 / 6) -
          4 * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))) x := by
        have hp2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x :=
          (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun z : ℝ => selSigmoid (z ^ 2) - 5 / 6)
            (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) * (2 * x)) x :=
          ((hsd (x ^ 2)).comp x hp2).sub_const (5 / 6)
        have h3 := (hasDerivAt_id x).sub (((hasDerivAt_id x).const_mul 2).mul h2)
        have hfeq : f = fun z : ℝ => id z - (2 * id z) * (selSigmoid (z ^ 2) - 5 / 6) := by
          ext z; dsimp only [f, factoredBalStep, η, id]; norm_num
        rw [hfeq]
        exact h3.congr_deriv (by simp only [id_eq]; ring)
      rw [hdf.deriv]
      have hx2_lo : (36 / 25 : ℝ) ≤ x ^ 2 := by nlinarith only [hx.1]
      have hx2_hi : x ^ 2 ≤ (16 / 9 : ℝ) := by nlinarith only [hx.1, hx.2]
      have hs_lo : (4 / 5 : ℝ) ≤ selSigmoid (x ^ 2) := by
        have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have he : (4 : ℝ) ≤ Real.exp (x ^ 2) := by
          have h1 : Real.exp (36 / 25 : ℝ) ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr hx2_lo
          have h2 : (4 : ℝ) ≤ Real.exp (36 / 25 : ℝ) := by
            have hpow : Real.exp (36 / 25 : ℝ) ^ 25 = Real.exp 1 ^ 36 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
            have hge : (4 : ℝ) ^ 25 ≤ Real.exp 1 ^ 36 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1.le 36)
            by_contra hlt; push_neg at hlt; linarith only [hpow, hge, pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 25 ≠ 0)]
          exact h2.trans h1
        unfold selSigmoid
        rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (by positivity)]
        have hinv : (Real.exp (x ^ 2))⁻¹ ≤ 1 / 4 := by
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]; exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr he
        linarith only [hinv]
      have hs_hi : selSigmoid (x ^ 2) ≤ (22 / 25 : ℝ) := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he : Real.exp (x ^ 2) ≤ 7 := by
          have h1 : Real.exp (x ^ 2) ≤ Real.exp (16 / 9 : ℝ) := Real.exp_le_exp.mpr hx2_hi
          have h2 : Real.exp (16 / 9 : ℝ) ≤ 7 := by
            have hpow : Real.exp (16 / 9 : ℝ) ^ 9 = Real.exp 1 ^ 16 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
            have hle : Real.exp 1 ^ 16 ≤ (7 : ℝ) ^ 9 :=
              (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 16).trans (by norm_num)
            by_contra hgt; push_neg at hgt; linarith only [hpow, hle, pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : 9 ≠ 0)]
          exact h1.trans h2
        unfold selSigmoid
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (by positivity)]
        have hinv : (1 / 7 : ℝ) ≤ (Real.exp (x ^ 2))⁻¹ := by
          rw [show (1 / 7 : ℝ) = (7 : ℝ)⁻¹ by norm_num]; exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr he
        linarith only [hinv]
      have hss_lo : (22 / 25 : ℝ) * (3 / 25) ≤ selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) := by
        nlinarith only [hs_lo, hs_hi]
      have hss_hi : selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) ≤ (4 / 5 : ℝ) * (1 / 5) := by
        nlinarith only [hs_lo, hs_hi]
      exact abs_le.mpr ⟨by nlinarith only [hx2_hi, hs_hi, hss_hi], by nlinarith only [hx2_lo, hs_lo, hss_lo]⟩
    have hcontr : ∀ x ∈ Set.Icc (6 / 5 : ℝ) (4 / 3), |f x - xs| ≤ (3 / 5 : ℝ) * |x - xs| := fun x hx => by
      have hsd_diff : Differentiable ℝ selSigmoid := by
        unfold selSigmoid
        exact ((differentiable_const 1).add (Real.differentiable_exp.comp differentiable_neg)).inv
          (fun z => (add_pos zero_lt_one (Real.exp_pos (-z))).ne')
      have hfd : Differentiable ℝ f := by
        dsimp only [f, factoredBalStep]
        exact differentiable_id.sub (((differentiable_const η).mul differentiable_id).mul ((hsd_diff.comp (differentiable_pow 2)).sub (differentiable_const _)))
      have hxs_mem : xs ∈ Set.Icc (6 / 5 : ℝ) (4 / 3) := ⟨by linarith only [hxs_lo], by linarith only [hxs_hi]⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (fun z _ => hfd.differentiableAt)
        (fun z hz => by simpa [Real.norm_eq_abs] using hderiv_bd z hz)
        (convex_Icc (6 / 5 : ℝ) (4 / 3)) hxs_mem hx
      simpa [hfix, Real.norm_eq_abs] using hmvt
    have hiter : ∀ t : ℕ, f^[t] (5 / 4) ∈ Set.Icc (6 / 5 : ℝ) (4 / 3) ∧
        |f^[t] (5 / 4) - xs| ≤ (3 / 5 : ℝ) ^ t * |(5 / 4 : ℝ) - xs| := fun t => by
      induction t with
      | zero => exact ⟨⟨by norm_num, by norm_num⟩, by simp⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hstep := hcontr _ ih.1
        have hbd : |f^[k] (5 / 4) - xs| ≤ 1 / 12 := by
          have h0 : |(5 / 4 : ℝ) - xs| ≤ 1 / 12 := abs_le.mpr ⟨by linarith only [hxs_hi], by linarith only [hxs_lo]⟩
          exact ih.2.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)).trans (by linarith only [h0]))
        have hbd' : |f (f^[k] (5 / 4)) - xs| ≤ 1 / 20 := hstep.trans (by linarith only [hbd])
        refine ⟨⟨by linarith only [(abs_le.mp hbd').1, hxs_lo], by linarith only [(abs_le.mp hbd').2, hxs_hi]⟩, ?_⟩
        calc |f (f^[k] (5 / 4)) - xs| ≤ (3 / 5 : ℝ) * |f^[k] (5 / 4) - xs| := hstep
          _ ≤ (3 / 5 : ℝ) * ((3 / 5 : ℝ) ^ k * |(5 / 4 : ℝ) - xs|) := mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = (3 / 5 : ℝ) ^ (k + 1) * |(5 / 4 : ℝ) - xs| := by ring
    have htend_f : Tendsto (fun t : ℕ => f^[t] (5 / 4)) atTop (𝓝 xs) := by
      have h0 : Tendsto (fun t : ℕ => (3 / 5 : ℝ) ^ t * |(5 / 4 : ℝ) - xs|) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)).mul_const |(5 / 4 : ℝ) - xs|
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun t => by simpa [Real.norm_eq_abs] using (hiter t).2) h0)
    have hprod_t : Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) atTop (𝓝 (xs, xs)) := by
      have heq : (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)) =
          (fun t : ℕ => (f^[t] (5 / 4), f^[t] (5 / 4))) := funext hdiag
      rw [heq]; exact htend_f.prodMk_nhds htend_f
    have hce_t : Tendsto (fun t : ℕ => dupLogitCE 5 1
        (((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
         ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2)) atTop (𝓝 (binEntropy π)) := by
      have hcont : Continuous (dupLogitCE 5 1) := by
        rw [show dupLogitCE 5 1 = fun x => Real.log (1 + Real.exp x) - (5 / (5 + 1)) * x from funext (dupLogitCE_eq_lse (by norm_num) (by norm_num))]
        exact ((continuous_const.add Real.continuous_exp).log (fun _ => by positivity)).sub (continuous_const.mul continuous_id)
      have hlim_d : Tendsto (fun t : ℕ => ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).1 *
          ((factoredDupGDStep 5 1 η)^[t] (5 / 4, 5 / 4)).2) atTop (𝓝 (Real.log 5)) := by
        have hcomp := ((continuous_fst.mul continuous_snd).tendsto (xs, xs)).comp hprod_t
        rw [show xs * xs = Real.log 5 from Real.mul_self_sqrt (by linarith only [hlog5_lo])] at hcomp
        exact hcomp
      have hval : dupLogitCE 5 1 (Real.log 5) = binEntropy π := by
        rw [dupLogitCE_eq_lse (by norm_num) (by norm_num)]
        unfold binEntropy
        have h2 : 1 + Real.exp (Real.log 5) = 6 := by rw [Real.exp_log (by norm_num)]; norm_num
        rw [h2, hπ_eq, Real.log_div (by norm_num) (by norm_num),
          show (1 : ℝ) - 5 / 6 = 1 / 6 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_one]; ring
      rw [← hval]; exact (hcont.tendsto _).comp hlim_d
    exact ⟨hprod_t, hce_t⟩
  -- 3. Anti-balanced `(10, -10)` global collapse via `M49`
  have hanti : Tendsto (fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (10, -10)) atTop (𝓝 (0, 0)) :=
    (factoredDup_antibalanced_trap (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5)
      (by norm_num : (0 : ℝ) < η) (by rw [show (5 : ℝ) / (5 + 1) = 5 / 6 by norm_num]; norm_num) 10).2.1
  -- 4. Unbalanced wedge `(-)(+)(+)` blowup via general `factoredDup_period_kp1_blowup` (`k = 2`)
  have hwedge := factoredDup_period_kp1_blowup (k := 2) (by norm_num)
    (p := 5) (r := 1) (η := 2) (ra := 3 / 5) (rb := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨U₀, hU0_pos, hblow⟩ := hwedge
  have hμlo_eq : (1 + (1 + 2 * ((5 : ℝ) / (5 + 1))) * (1 - 2 * (1 - (5 : ℝ) / (5 + 1))) ^ 2) / 2 = 59 / 54 := by
    norm_num
  have hwedge_out : ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → (3 / 5 : ℝ) * |v₀| ≤ |u₀| → |u₀| ≤ (4 / 5 : ℝ) * |v₀| →
      let st := fun t : ℕ => (factoredDupGDStep 5 1 η)^[t] (fromUV (u₀, v₀))
      let uv := fun t : ℕ => (factoredUVStep 5 1 η)^[t] (u₀, v₀)
      (∀ t : ℕ, U₀ * (59 / 54 : ℝ) ^ t ≤ |(uv (3 * t)).1|) ∧
      Tendsto (fun t : ℕ => |(st (3 * t)).1 ^ 2 - (st (3 * t)).2 ^ 2|) atTop atTop ∧
      Tendsto (fun t : ℕ => (st (3 * t)).1 * (st (3 * t)).2) atTop atBot ∧
      Tendsto (fun t : ℕ => dupLogitCE 5 1 ((st (3 * t)).1 * (st (3 * t)).2)) atTop atTop :=
    ⟨U₀, hU0_pos, fun u₀ v₀ hu hra hrb => by
      obtain ⟨hgr, _, hc, hδ, hce⟩ := hblow u₀ v₀ hu hra hrb
      rw [hμlo_eq] at hgr
      exact ⟨hgr, hc, hδ, hce⟩⟩
  exact ⟨h1, h2, h3, h4, h5, hbal_conv, hanti, hwedge_out⟩

end TheoryLab.NNSubRiemannian.M51FactoredSharpBlowup
