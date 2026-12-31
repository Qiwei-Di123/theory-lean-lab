import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D43AttentionGrokking
import TheoryLab.NNSubRiemannian.D45AttnGrokDelayedPlateauStage1

/-!
# D45 Stage 2 (`D-5` | `D43 × D45 Stage 1`):
# Autonomous End-to-End 3-Phase Grokking Closure on the Full `(N + 2)`-Parameter
# Softmax-Attention vs. Lookup-Memorizer System

Closes the autonomous end-to-end Grokking transition flagged in `FRAMEWORK.md` **`D-5`** and
`D45AttnGrokDelayedPlateauStage1`, starting from **exact zero** `(0, 0, fun _ => 0)` on the full
`(N + 2)`-parameter coupled GD+WD dynamics `D43AttnGrok.attnGrokFullStep N N η lam`, for **all**
`N ≥ 65536`, `0 < η ≤ 1 / 4`, `0 < lam`, `lam * N * (1 + log N)⁴ ≤ 1 / 100000` (with zero proxy
assumptions and zero external ODE/IFT hypotheses):

1. **Phase 1 — Fast Memorization (`0 → t₁ ≤ ⌈6 N / η⌉₊`)**:
   - Proves the exact global Phase-1 invariant `InP1Inv`: `m ≤ w`, `b ≤ (5/8) w²`, concave cubic
     envelope `w - (5/24) w³ ≤ (N / (N - 1) + 1/25) m`, and quadratic logit lower bound
     `m² / 4 - m / (4 N) ≤ b`, exiting with `3/4 ≤ m_{t₁} ≤ 13/16`, `1/8 ≤ b_{t₁} ≤ 5/8`,
     `w_{t₁} ≤ 1`, `e_{t₁} ≥ 1/8`, and `redTrainLoss ≤ 1/32`.
2. **Phase 2 — `Ω(1 / (η λ))` Delayed Plateau & Quartic-Cancellation `β` Escape (`t₁ → t₂`)**:
   - Reuses `D45AttnGrokDelayedPlateau.attnGrokRed_bernoulli_delayed_plateau` to prove
     `testLoss(t₁ + k) > 1/8` for ALL `k` with `k * η * lam ≤ 1/4`.
   - Proves 1-step preservation of the exact quasi-steady-state lower bound
     `c_e * E_* ≤ e` (`c_e = 1 - 1 / (4 (1 + log N))`, `E_* = λ (1 + x b) / D`) and `b ≤ w²`,
     `w² ≤ 3 b + 1`, using the exact rational identity
     `N₂ D - N_E D₂ = x (b₂ - b) D + (x₂ - x)(b₂ D - (x + x₂) N_E) - (p₂² - p²) N_E`.
   - Cancels the quartic term `w² p² (1 - p)² b` to obtain `Δb ≥ (η λ / 320) min(b, 1)`, reaching
     `p_{t₂} ≥ p_tgt := 1 / (2 √(log N))` in `t₂ - t₁ ≤ ⌈320 * (7 + log N) / (η λ)⌉₊` steps.
3. **Phase 3 — Permanent Attention Lock, Residual Collapse & Generalization (`t₂ → t₃ → t₄`)**:
   - Proves `b ≥ b_tgt ∧ w ≥ √b_tgt` is 1-step invariant (which automatically enforces
     `p ≤ 1 / √b_tgt < 1/2` via `w p ≤ 1`!).
   - Collapses `e_t ≤ E_hi := 6 λ log N (2 + log N)` in `≤ ⌈(4 log N / η) log(1 / (λ log N (2 + log N)))⌉₊`
     steps, then reuses `D45AttnGrokDelayedPlateau.attnGrokRed_phase3_exp_m_decay` to drive
     `m_{t₄} ≤ 1/8` and **`attnGrokTestLoss ≤ 1 / 50`** in `≤ ⌈6 / (η λ)⌉₊` steps.
4. **Full `(N + 2)`-Parameter Lift & Concrete Witness (`d45_full_grokking_witness`)**:
   - Lifts identically via `D43AttnGrok.attnGrok_fullGD_symmetry_reduction`.
   - Instantiates at `N = 65536, η = 1/4, lam = 1 / 200000000000000`: memorizes in `t₁ ≤ 1572865`
     (`trainLoss ≤ 1/32`), remains trapped at `testLoss > 1/8` through `k = 200000000000000`
     (`> 1.27 × 10⁸×` delay), and autonomously groks to `testLoss ≤ 1/50`.
-/

namespace TheoryLab.NNSubRiemannian.D45AttnGrokFullGrokking

open D43AttnGrok D45AttnGrokDelayedPlateau

set_option maxHeartbeats 800000

/-! ### 1. Exact Constants, Quasi-Steady-State & Elementary Analytic Bounds -/

/-- Log-scale quasi-steady factor `c_e(N) = 1 - 1 / (4 (1 + log N))`. -/
noncomputable def grokCe (N : ℕ) : ℝ :=
  1 - 1 / (4 * (1 + Real.log (N : ℝ)))

/-- Target attention probability `p_tgt(N) = 1 / (2 √(log N))`. -/
noncomputable def grokPtgt (N : ℕ) : ℝ :=
  1 / (2 * Real.sqrt (Real.log (N : ℝ)))

/-- Target attention logit `b_tgt(N)` satisfying `attnProb N (grokBtgt N) = grokPtgt N`. -/
noncomputable def grokBtgt (N : ℕ) : ℝ :=
  Real.log (((N : ℝ) - 1) * grokPtgt N / (1 - grokPtgt N))

/-- Effective residual damping rate `D = λ + 1/N + p² + (w p (1 - p))²`. -/
noncomputable def grokD (N : ℕ) (lam p w : ℝ) : ℝ :=
  lam + 1 / (N : ℝ) + p ^ 2 + (w * p * (1 - p)) ^ 2

/-- Quasi-steady-state residual `E_* = λ (1 + w p (1 - p) b) / D`. -/
noncomputable def grokEst (N : ℕ) (lam b p w : ℝ) : ℝ :=
  lam * (1 + w * p * (1 - p) * b) / grokD N lam p w

/-- Uniform Phase-3 residual ceiling `E_hi = 6 λ log N (2 + log N)`. -/
noncomputable def grokEhi (N : ℕ) (lam : ℝ) : ℝ :=
  6 * lam * Real.log (N : ℝ) * (2 + Real.log (N : ℝ))

/-- Self-contained bounds `11 < log 65536 < 12` using only `Real.exp_one_*_d9`. -/
private lemma log_65536_bounds : (11 : ℝ) < Real.log (65536 : ℝ) ∧ Real.log (65536 : ℝ) < 12 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (272 / 100 : ℝ) ^ 11 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 11
      _ < 65536 := by norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (65536 : ℝ) < (271 / 100 : ℝ) ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

/-- Self-contained bound `log 4 < 3 / 2` using only `Real.exp_one_gt_d9`. -/
private lemma log_4_lt_three_halves : Real.log (4 : ℝ) < 3 / 2 := by
  have h1 : (16 : ℝ) < Real.exp 3 := by
    calc (16 : ℝ) < (271 / 100 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.log (16 : ℝ) < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1
  have h3 : Real.log (16 : ℝ) = 2 * Real.log 4 := by
    have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

/-- Lower bound `log N > 11` for all `N ≥ 65536`. -/
lemma log_gt_11 {N : ℕ} (hN : 65536 ≤ N) : (11 : ℝ) < Real.log (N : ℝ) := by
  have h1 : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2 := Real.log_le_log (by norm_num) h1
  linarith [log_65536_bounds.1]

/-- Elementary universal polylog bound `(log N + 5)^4 ≤ 3 N` for all `N ≥ 65536`. -/
lemma log_add_5_pow4_le {N : ℕ} (hN : 65536 ≤ N) :
    (Real.log (N : ℝ) + 5) ^ 4 ≤ 3 * (N : ℝ) := by
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set r := Real.sqrt (Real.sqrt ((N : ℝ) / 65536))
  have hr_ge1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) / 65536 := by rw [one_le_div (by norm_num)]; linarith
    have h2 : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) / 65536) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_pow4 : r ^ 4 = (N : ℝ) / 65536 := by
    have h1 : r ^ 2 = Real.sqrt ((N : ℝ) / 65536) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = Real.sqrt ((N : ℝ) / 65536) ^ 2 := by rw [h1]
      _ = (N : ℝ) / 65536 := Real.sq_sqrt (by positivity)
  have hlog_r : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr_pos
  have hlog_eq : Real.log r = (Real.log (N : ℝ) - Real.log 65536) / 4 := by
    dsimp only [r]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity),
        Real.log_div hN_pos.ne' (by norm_num)]
    ring
  have hlog_ub : Real.log (N : ℝ) + 5 ≤ 17 * r := by
    linarith [log_65536_bounds.2]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) + 5 := by linarith [log_gt_11 hN]
  have hp4 : (Real.log (N : ℝ) + 5) ^ 4 ≤ (17 * r) ^ 4 :=
    pow_le_pow_left₀ hlog_nn hlog_ub 4
  have h17 : (17 : ℝ) ^ 4 ≤ 3 * 65536 := by norm_num
  calc (Real.log (N : ℝ) + 5) ^ 4 ≤ (17 : ℝ) ^ 4 * r ^ 4 := by linarith [hp4, show (17 * r) ^ 4 = 17 ^ 4 * r ^ 4 by ring]
    _ ≤ (3 * 65536) * ((N : ℝ) / 65536) := by rw [hr_pow4]; exact mul_le_mul_of_nonneg_right h17 (by positivity)
    _ = 3 * (N : ℝ) := by ring

/-- Corollary: `96 * log N * (2 + log N) ≤ N` for all `N ≥ 65536`. -/
lemma log_sq_le_N {N : ℕ} (hN : 65536 ≤ N) :
    96 * Real.log (N : ℝ) * (2 + Real.log (N : ℝ)) ≤ (N : ℝ) := by
  have hL : (11 : ℝ) < Real.log (N : ℝ) := log_gt_11 hN
  have h4 := log_add_5_pow4_le hN
  have h1 : (Real.log (N : ℝ) + 5) ^ 2 ≥ 16 ^ 2 := by nlinarith
  nlinarith

/-- Sharp bounds on `grokCe`, `grokPtgt`, `grokBtgt` for `N ≥ 65536`. -/
lemma grok_params_bounds {N : ℕ} (hN : 65536 ≤ N) :
    let L := Real.log (N : ℝ)
    (11 : ℝ) < L ∧
    (97 / 100 : ℝ) < grokCe N ∧ grokCe N < 1 ∧
    0 < grokPtgt N ∧ grokPtgt N < 1 / 6 ∧
    (4 : ℝ) < grokBtgt N ∧ (L / 2) < grokBtgt N ∧ grokBtgt N < L ∧
    attnProb N (grokBtgt N) = grokPtgt N ∧
    (∀ b : ℝ, grokPtgt N ≤ attnProb N b ↔ grokBtgt N ≤ b) := by
  intro L
  have hL : (11 : ℝ) < L := log_gt_11 hN
  have hL_pos : 0 < L := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_sub_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsqrt_gt3 : (3 : ℝ) < Real.sqrt L := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hce_lo : (97 / 100 : ℝ) < grokCe N := by
    unfold grokCe
    have : 1 / (4 * (1 + L)) < 3 / 100 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hce_hi : grokCe N < 1 := by
    unfold grokCe; linarith [show 0 < 1 / (4 * (1 + L)) by positivity]
  have hp_pos : 0 < grokPtgt N := by unfold grokPtgt; positivity
  have hp_lt6 : grokPtgt N < 1 / 6 := by
    unfold grokPtgt; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1p_pos : 0 < 1 - grokPtgt N := by linarith
  have harg_pos : 0 < ((N : ℝ) - 1) * grokPtgt N / (1 - grokPtgt N) := by positivity
  have hlogL_ub : Real.log L ≤ L / 4 + 1 / 2 := by
    have hsub := Real.log_le_sub_one_of_pos (show 0 < L / 4 by positivity)
    rw [Real.log_div hL_pos.ne' (by norm_num)] at hsub
    linarith [log_4_lt_three_halves]
  have hb_gt_halfL : L / 2 < grokBtgt N := by
    unfold grokBtgt
    have hlb : (N : ℝ) / (4 * L) ≤ ((N : ℝ) - 1) * grokPtgt N / (1 - grokPtgt N) := by
      have h1 : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
      have h2 : 1 / (2 * L) ≤ grokPtgt N := by
        unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ))]
      have h3 : (1 : ℝ) ≤ 1 / (1 - grokPtgt N) := by
        rw [one_le_div h1p_pos]; linarith
      calc (N : ℝ) / (4 * L) = ((N : ℝ) / 2) * (1 / (2 * L)) * 1 := by ring
        _ ≤ ((N : ℝ) - 1) * grokPtgt N * (1 / (1 - grokPtgt N)) := by
            apply mul_le_mul _ h3 (by norm_num) (by positivity)
            exact mul_le_mul h1 h2 (by positivity) hN_sub_pos.le
        _ = ((N : ℝ) - 1) * grokPtgt N / (1 - grokPtgt N) := by ring
    have hlog_lb := Real.log_le_log (by positivity) hlb
    rw [Real.log_div hN_pos.ne' (by positivity), Real.log_mul (by norm_num) hL_pos.ne'] at hlog_lb
    linarith [log_4_lt_three_halves]
  have hb_gt4 : (4 : ℝ) < grokBtgt N := by linarith
  have hb_ltL : grokBtgt N < L := by
    unfold grokBtgt
    exact Real.log_lt_log harg_pos (by rw [div_lt_iff₀ h1p_pos]; nlinarith)
  have hpeq : attnProb N (grokBtgt N) = grokPtgt N := by
    unfold attnProb grokBtgt
    rw [Real.exp_log harg_pos]
    field_simp [h1p_pos.ne', hN_sub_pos.ne']; ring
  have hiff : ∀ b : ℝ, grokPtgt N ≤ attnProb N b ↔ grokBtgt N ≤ b := by
    intro b
    have hden := attnProb_den_pos (by omega : 2 ≤ N) b
    rw [attnProb, le_div_iff₀ hden]
    have hrew : grokPtgt N * (Real.exp b + ((N : ℝ) - 1)) ≤ Real.exp b ↔
        ((N : ℝ) - 1) * grokPtgt N / (1 - grokPtgt N) ≤ Real.exp b := by
      rw [div_le_iff₀ h1p_pos]; constructor <;> intro h <;> linarith
    rw [hrew, grokBtgt]
    constructor
    · intro h; exact (Real.log_le_iff_le_exp harg_pos).mpr h
    · intro h; exact (Real.log_le_iff_le_exp harg_pos).mp h
  exact ⟨hL, hce_lo, hce_hi, hp_pos, hp_lt6, hb_gt4, hb_gt_halfL, hb_ltL, hpeq, hiff⟩

/-- Sharp elementary bound `exp(5/8) ≤ (32/27)^4` (hence `exp(5/8) * exp(1/32768) ≤ 2`). -/
lemma exp_five_eighths_bounds :
    Real.exp (5 / 8 : ℝ) ≤ (32 / 27 : ℝ) ^ 4 ∧ Real.exp (5 / 8 : ℝ) ≤ 2 := by
  have h4 : Real.exp (5 / 32 : ℝ) ≤ 32 / 27 := by
    have hp := Real.exp_pos (5 / 32 : ℝ)
    have hneg : (1 - 5 / 32 : ℝ) ≤ Real.exp (-(5 / 32 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(5 / 32 : ℝ))]
    have hpr : Real.exp (5 / 32 : ℝ) * Real.exp (-(5 / 32 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have h5 : Real.exp (5 / 8 : ℝ) = Real.exp (5 / 32 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h6 : Real.exp (5 / 8 : ℝ) ≤ (32 / 27 : ℝ) ^ 4 := by
    rw [h5]; exact pow_le_pow_left₀ (Real.exp_pos _).le h4 4
  exact ⟨h6, le_trans h6 (by norm_num)⟩

/-- For `0 ≤ b`, `b ≤ √b * exp b`. -/
lemma self_le_sqrt_mul_exp {b : ℝ} (hb : 0 ≤ b) : b ≤ Real.sqrt b * Real.exp b := by
  have h1 : Real.sqrt b ≤ Real.exp b := by
    by_cases h : b ≤ 1
    · have : Real.sqrt b ≤ 1 := by
        calc Real.sqrt b ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h
          _ = 1 := Real.sqrt_one
      linarith [Real.one_le_exp hb]
    · push_neg at h
      have : Real.sqrt b ≤ b := by nlinarith [Real.sq_sqrt hb]
      linarith [Real.add_one_le_exp b]
  calc b = Real.sqrt b * Real.sqrt b := (Real.mul_self_sqrt hb).symm
    _ ≤ Real.sqrt b * Real.exp b := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg b)

/-- Universal bound `w * p * (1 - p) * b ≤ 1 + log N` for ALL `b ≥ 0`, `w * p ≤ 1`, `N ≥ 2`. -/
lemma x_mul_b_le_one_add_log {N : ℕ} (hN : 2 ≤ N) {b w : ℝ}
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hwp : w * attnProb N b ≤ 1) :
    w * attnProb N b * (1 - attnProb N b) * b ≤ 1 + Real.log (N : ℝ) := by
  set p := attnProb N b
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_pos : 0 < p := attnProb_pos hN b
  have hp_lt1 : p < 1 := attnProb_lt_one hN b
  have hL_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hble : b ≤ Real.log (N : ℝ)
  · have h1p : 0 ≤ w * p * (1 - p) := mul_nonneg (mul_nonneg hw hp_pos.le) (by linarith)
    have hx1 : w * p * (1 - p) ≤ 1 := by
      have : w * p * (1 - p) ≤ 1 * 1 := mul_le_mul hwp (by linarith) (by linarith) zero_le_one
      linarith
    have := mul_le_mul hx1 hble hb zero_le_one
    linarith
  · push_neg at hble
    set u := b - Real.log (N : ℝ)
    have hu_pos : 0 < u := by linarith
    have h1p_le : 1 - p ≤ Real.exp (-u) := by
      have hden := attnProb_den_pos hN b
      have heq : 1 - p = ((N : ℝ) - 1) / (Real.exp b + ((N : ℝ) - 1)) := by
        dsimp only [p, attnProb]; field_simp [hden.ne']; ring
      rw [heq]
      have h1 : ((N : ℝ) - 1) / (Real.exp b + ((N : ℝ) - 1)) ≤ (N : ℝ) / Real.exp b := by
        rw [div_le_div_iff₀ hden (Real.exp_pos b)]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [Real.exp_pos b]
      have h2 : (N : ℝ) / Real.exp b = Real.exp (-u) := by
        rw [(Real.exp_log hN_pos).symm, ← Real.exp_sub]; congr 1; ring
      linarith
    have hxp_le : w * p * (1 - p) ≤ Real.exp (-u) := by nlinarith
    have hue : u * Real.exp (-u) ≤ 1 := by
      have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-u)]
    have hle1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show b = Real.log (N : ℝ) + u by dsimp only [u]; ring]
    calc w * p * (1 - p) * (Real.log (N : ℝ) + u)
        ≤ Real.exp (-u) * (Real.log (N : ℝ) + u) :=
          mul_le_mul_of_nonneg_right hxp_le (by linarith)
      _ ≤ 1 + Real.log (N : ℝ) := by nlinarith

/-- Global `1/4`-Lipschitz bound on `attnProb T`. -/
lemma attnProb_sub_abs_le {T : ℕ} (hT : 2 ≤ T) (b b' : ℝ) :
    |attnProb T b' - attnProb T b| ≤ (1 / 4 : ℝ) * |b' - b| := by
  by_cases hbb : b = b'
  · subst hbb; simp
  · rcases lt_or_gt_of_ne hbb with hlt | hgt
    · obtain ⟨ξ, _, hsl⟩ := exists_deriv_eq_slope (attnProb T) hlt
        (fun t _ => (hasDerivAt_attnProb hT t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_attnProb hT t).differentiableAt.differentiableWithinAt)
      rw [(hasDerivAt_attnProb hT ξ).deriv] at hsl
      have hsub : attnProb T b' - attnProb T b =
          attnProb T ξ * (1 - attnProb T ξ) * (b' - b) := by
        linarith [(eq_div_iff (sub_pos.mpr hlt).ne').mp hsl]
      have hq : attnProb T ξ * (1 - attnProb T ξ) ≤ 1 / 4 := by
        linarith [sq_nonneg (attnProb T ξ - 1 / 2)]
      have hq0 : 0 ≤ attnProb T ξ * (1 - attnProb T ξ) := by
        nlinarith [attnProb_pos hT ξ, attnProb_lt_one hT ξ]
      rw [hsub, abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    · obtain ⟨ξ, _, hsl⟩ := exists_deriv_eq_slope (attnProb T) hgt
        (fun t _ => (hasDerivAt_attnProb hT t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_attnProb hT t).differentiableAt.differentiableWithinAt)
      rw [(hasDerivAt_attnProb hT ξ).deriv] at hsl
      have hsub : attnProb T b - attnProb T b' =
          attnProb T ξ * (1 - attnProb T ξ) * (b - b') := by
        linarith [(eq_div_iff (sub_pos.mpr hgt).ne').mp hsl]
      have hq : attnProb T ξ * (1 - attnProb T ξ) ≤ 1 / 4 := by
        linarith [sq_nonneg (attnProb T ξ - 1 / 2)]
      have hq0 : 0 ≤ attnProb T ξ * (1 - attnProb T ξ) := by
        nlinarith [attnProb_pos hT ξ, attnProb_lt_one hT ξ]
      rw [abs_sub_comm (attnProb T b'), abs_sub_comm b', hsub, abs_mul, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

/-- Exact 2nd-order Taylor remainder bound for `attnProb T` on all of `ℝ`. -/
lemma attnProb_taylor2_bounds {T : ℕ} (hT : 2 ≤ T) (b b' : ℝ) :
    |attnProb T b' - attnProb T b - attnProb T b * (1 - attnProb T b) * (b' - b)| ≤
      (1 / 8 : ℝ) * (b' - b) ^ 2 ∧
    (b ≤ b' → attnProb T b' ≤ 1 / 2 →
      0 ≤ attnProb T b' - attnProb T b - attnProb T b * (1 - attnProb T b) * (b' - b)) := by
  let p := attnProb T b
  let g : ℝ → ℝ := fun x => attnProb T x - p - p * (1 - p) * (x - b)
  have hg_d : ∀ x : ℝ, HasDerivAt g (attnProb T x * (1 - attnProb T x) - p * (1 - p)) x := by
    intro x
    have h1 := (hasDerivAt_attnProb hT x).sub_const p
    have h2 := ((hasDerivAt_id x).sub_const b).const_mul (p * (1 - p))
    simpa [g, mul_one] using h1.sub h2
  have hq_lip : ∀ x : ℝ, |attnProb T x * (1 - attnProb T x) - p * (1 - p)| ≤
      (1 / 4 : ℝ) * |x - b| := by
    intro x
    have hfac : attnProb T x * (1 - attnProb T x) - p * (1 - p) =
        (attnProb T x - p) * (1 - attnProb T x - p) := by ring
    rw [hfac, abs_mul]
    have h1 : |attnProb T x - p| ≤ (1 / 4 : ℝ) * |x - b| := attnProb_sub_abs_le hT b x
    have h2 : |1 - attnProb T x - p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [attnProb_lt_one hT x, attnProb_lt_one hT b],
                  by linarith [attnProb_pos hT x, attnProb_pos hT b]⟩
    nlinarith [abs_nonneg (attnProb T x - p)]
  constructor
  · let hi : ℝ → ℝ := fun x => (1 / 8 : ℝ) * (x - b) ^ 2 - g x
    let lo : ℝ → ℝ := fun x => g x + (1 / 8 : ℝ) * (x - b) ^ 2
    have hhi_d : ∀ x : ℝ, HasDerivAt hi
        ((1 / 4 : ℝ) * (x - b) - (attnProb T x * (1 - attnProb T x) - p * (1 - p))) x := by
      intro x
      convert ((((hasDerivAt_id x).sub_const b).pow 2).const_mul (1 / 8 : ℝ)).sub (hg_d x) using 1
      dsimp only [id]; ring
    have hlo_d : ∀ x : ℝ, HasDerivAt lo
        ((attnProb T x * (1 - attnProb T x) - p * (1 - p)) + (1 / 4 : ℝ) * (x - b)) x := by
      intro x
      convert (hg_d x).add ((((hasDerivAt_id x).sub_const b).pow 2).const_mul (1 / 8 : ℝ)) using 1
      dsimp only [id]; ring
    have hb0 : g b = 0 := by simp [g, p]
    rcases le_total b b' with hle | hge
    · have hhi_m : MonotoneOn hi (Set.Ici b) :=
        monotoneOn_of_deriv_nonneg (convex_Ici b)
          (fun x _ => (hhi_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hhi_d x).differentiableAt.differentiableWithinAt) fun x hx => by
            rw [interior_Ici] at hx; rw [(hhi_d x).deriv]
            have := (abs_le.mp (hq_lip x)).2; rw [abs_of_pos (sub_pos.mpr hx)] at this; linarith
      have hlo_m : MonotoneOn lo (Set.Ici b) :=
        monotoneOn_of_deriv_nonneg (convex_Ici b)
          (fun x _ => (hlo_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hlo_d x).differentiableAt.differentiableWithinAt) fun x hx => by
            rw [interior_Ici] at hx; rw [(hlo_d x).deriv]
            have := (abs_le.mp (hq_lip x)).1; rw [abs_of_pos (sub_pos.mpr hx)] at this; linarith
      exact abs_le.mpr
        ⟨by have := hlo_m Set.left_mem_Ici hle hle; dsimp only [lo] at this; linarith,
         by have := hhi_m Set.left_mem_Ici hle hle; dsimp only [hi] at this; linarith⟩
    · have hhi_a : AntitoneOn hi (Set.Iic b) :=
        antitoneOn_of_deriv_nonpos (convex_Iic b)
          (fun x _ => (hhi_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hhi_d x).differentiableAt.differentiableWithinAt) fun x hx => by
            rw [interior_Iic] at hx; rw [(hhi_d x).deriv]
            have := (abs_le.mp (hq_lip x)).1; rw [abs_of_neg (sub_neg.mpr hx)] at this; linarith
      have hlo_a : AntitoneOn lo (Set.Iic b) :=
        antitoneOn_of_deriv_nonpos (convex_Iic b)
          (fun x _ => (hlo_d x).continuousAt.continuousWithinAt)
          (fun x _ => (hlo_d x).differentiableAt.differentiableWithinAt) fun x hx => by
            rw [interior_Iic] at hx; rw [(hlo_d x).deriv]
            have := (abs_le.mp (hq_lip x)).2; rw [abs_of_neg (sub_neg.mpr hx)] at this; linarith
      exact abs_le.mpr
        ⟨by have := hlo_a hge Set.right_mem_Iic hge; dsimp only [lo] at this; linarith,
         by have := hhi_a hge Set.right_mem_Iic hge; dsimp only [hi] at this; linarith⟩
  · intro hle hhi
    by_cases heq : b = b'
    · subst heq; simp
    · have hlt : b < b' := lt_of_le_of_ne hle heq
      obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt)
      rw [(hg_d ξ).deriv] at hsl
      have hb0 : g b = 0 := by simp [g, p]
      have hgb' : g b' = (attnProb T ξ * (1 - attnProb T ξ) - p * (1 - p)) * (b' - b) := by
        linarith [(eq_div_iff (sub_pos.mpr hlt).ne').mp hsl]
      have hp_le := attnProb_mono hT hξ.1.le
      have hξ_le := le_trans (attnProb_mono hT hξ.2.le) hhi
      have hfac : attnProb T ξ * (1 - attnProb T ξ) - p * (1 - p) =
          (attnProb T ξ - p) * (1 - attnProb T ξ - p) := by ring
      change 0 ≤ g b'
      rw [hgb', hfac]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr hle)

/-- Multiplicative-`p` 2nd-order Taylor remainder bound for `|b' - b| ≤ 1/2`.
    Crucial so that `w * p ≤ 1` cancels `w` uniformly for ALL `N` (even as `w ~ √(log N) → ∞`). -/
lemma attnProb_taylor2_p_bound {T : ℕ} (hT : 2 ≤ T) {b b' : ℝ} (hstep : |b' - b| ≤ 1 / 2) :
    |attnProb T b' - attnProb T b - attnProb T b * (1 - attnProb T b) * (b' - b)| ≤
      attnProb T b * (b' - b) ^ 2 := by
  let p := attnProb T b
  have hp0 : 0 < p := attnProb_pos hT b
  have hT1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 : ℝ) - 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hpr : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hp_le_2p : ∀ x : ℝ, |x - b| ≤ 1 / 2 → attnProb T x ≤ 2 * p := by
    intro x hx
    have hx_ub : x ≤ b + 1 / 2 := by linarith [(abs_le.mp hx).2]
    have hex : Real.exp x ≤ 2 * Real.exp b :=
      calc Real.exp x ≤ Real.exp (b + 1 / 2) := Real.exp_le_exp.mpr hx_ub
        _ = Real.exp (1 / 2) * Real.exp b := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp b := mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos b).le
    dsimp only [p]
    rw [attnProb, attnProb, show 2 * (Real.exp b / (Real.exp b + ((T : ℝ) - 1))) =
      2 * Real.exp b / (Real.exp b + ((T : ℝ) - 1)) by ring,
      div_le_div_iff₀ (attnProb_den_pos hT x) (attnProb_den_pos hT b)]
    nlinarith [Real.exp_pos b, Real.exp_pos x]
  have hq_lip_p : ∀ x : ℝ, |x - b| ≤ 1 / 2 →
      |attnProb T x * (1 - attnProb T x) - p * (1 - p)| ≤ 2 * p * |x - b| := by
    intro x hx
    have hdiff : |attnProb T x - p| ≤ 2 * p * |x - b| := by
      rcases lt_trichotomy b x with hlt | heq | hgt
      · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (attnProb T) hlt
          (fun t _ => (hasDerivAt_attnProb hT t).continuousAt.continuousWithinAt)
          (fun t _ => (hasDerivAt_attnProb hT t).differentiableAt.differentiableWithinAt)
        rw [(hasDerivAt_attnProb hT ξ).deriv] at hsl
        have hsub : attnProb T x - p = attnProb T ξ * (1 - attnProb T ξ) * (x - b) := by
          dsimp only [p]; linarith [(eq_div_iff (sub_pos.mpr hlt).ne').mp hsl]
        have hξ_bd : |ξ - b| ≤ 1 / 2 := abs_le.mpr
          ⟨by linarith [hξ.1], by linarith [hξ.2, (abs_le.mp hx).2]⟩
        have hq : attnProb T ξ * (1 - attnProb T ξ) ≤ 2 * p :=
          le_trans (by nlinarith [attnProb_pos hT ξ]) (hp_le_2p ξ hξ_bd)
        have hq0 : 0 ≤ attnProb T ξ * (1 - attnProb T ξ) := by
          nlinarith [attnProb_pos hT ξ, attnProb_lt_one hT ξ]
        rw [hsub, abs_mul, abs_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
      · subst heq; simp [p]
      · obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope (attnProb T) hgt
          (fun t _ => (hasDerivAt_attnProb hT t).continuousAt.continuousWithinAt)
          (fun t _ => (hasDerivAt_attnProb hT t).differentiableAt.differentiableWithinAt)
        rw [(hasDerivAt_attnProb hT ξ).deriv] at hsl
        have hsub : p - attnProb T x = attnProb T ξ * (1 - attnProb T ξ) * (b - x) := by
          dsimp only [p]; linarith [(eq_div_iff (sub_pos.mpr hgt).ne').mp hsl]
        have hξ_bd : |ξ - b| ≤ 1 / 2 := abs_le.mpr
          ⟨by linarith [hξ.1, (abs_le.mp hx).1], by linarith [hξ.2]⟩
        have hq : attnProb T ξ * (1 - attnProb T ξ) ≤ 2 * p :=
          le_trans (by nlinarith [attnProb_pos hT ξ]) (hp_le_2p ξ hξ_bd)
        have hq0 : 0 ≤ attnProb T ξ * (1 - attnProb T ξ) := by
          nlinarith [attnProb_pos hT ξ, attnProb_lt_one hT ξ]
        rw [abs_sub_comm (attnProb T x), abs_sub_comm x, hsub, abs_mul, abs_of_nonneg hq0]
        exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
    have hfac : attnProb T x * (1 - attnProb T x) - p * (1 - p) =
        (attnProb T x - p) * (1 - attnProb T x - p) := by ring
    rw [hfac, abs_mul]
    have h2 : |1 - attnProb T x - p| ≤ 1 :=
      abs_le.mpr ⟨by linarith [attnProb_lt_one hT x, attnProb_lt_one hT b],
                  by linarith [attnProb_pos hT x, attnProb_pos hT b]⟩
    nlinarith [abs_nonneg (attnProb T x - p)]
  let g : ℝ → ℝ := fun x => attnProb T x - p - p * (1 - p) * (x - b)
  let hi : ℝ → ℝ := fun x => p * (x - b) ^ 2 - g x
  let lo : ℝ → ℝ := fun x => g x + p * (x - b) ^ 2
  have hg_d : ∀ x : ℝ, HasDerivAt g (attnProb T x * (1 - attnProb T x) - p * (1 - p)) x := by
    intro x
    have h1 := (hasDerivAt_attnProb hT x).sub_const p
    have h2 := ((hasDerivAt_id x).sub_const b).const_mul (p * (1 - p))
    simpa [g, mul_one] using h1.sub h2
  have hhi_d : ∀ x : ℝ, HasDerivAt hi
      (2 * p * (x - b) - (attnProb T x * (1 - attnProb T x) - p * (1 - p))) x := by
    intro x
    convert ((((hasDerivAt_id x).sub_const b).pow 2).const_mul p).sub (hg_d x) using 1
    dsimp only [id]; ring
  have hlo_d : ∀ x : ℝ, HasDerivAt lo
      ((attnProb T x * (1 - attnProb T x) - p * (1 - p)) + 2 * p * (x - b)) x := by
    intro x
    convert (hg_d x).add ((((hasDerivAt_id x).sub_const b).pow 2).const_mul p) using 1
    dsimp only [id]; ring
  have hb0 : g b = 0 := by simp [g, p]
  rcases le_total b b' with hle | hge
  · have hstep' : b' - b ≤ 1 / 2 := by linarith [(abs_le.mp hstep).2]
    have hhi_m : MonotoneOn hi (Set.Icc b b') :=
      monotoneOn_of_deriv_nonneg (convex_Icc b b')
        (fun x _ => (hhi_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hhi_d x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx; rw [(hhi_d x).deriv]
          have hxb : |x - b| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := (abs_le.mp (hq_lip_p x hxb)).2
          rw [abs_of_pos (sub_pos.mpr hx.1)] at this; linarith
    have hlo_m : MonotoneOn lo (Set.Icc b b') :=
      monotoneOn_of_deriv_nonneg (convex_Icc b b')
        (fun x _ => (hlo_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hlo_d x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx; rw [(hlo_d x).deriv]
          have hxb : |x - b| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := (abs_le.mp (hq_lip_p x hxb)).1
          rw [abs_of_pos (sub_pos.mpr hx.1)] at this; linarith
    exact abs_le.mpr
      ⟨by have := hlo_m ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle; dsimp only [lo] at this; linarith,
       by have := hhi_m ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle; dsimp only [hi] at this; linarith⟩
  · have hstep' : -(1 / 2 : ℝ) ≤ b' - b := by linarith [(abs_le.mp hstep).1]
    have hhi_a : AntitoneOn hi (Set.Icc b' b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc b' b)
        (fun x _ => (hhi_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hhi_d x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx; rw [(hhi_d x).deriv]
          have hxb : |x - b| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := (abs_le.mp (hq_lip_p x hxb)).1
          rw [abs_of_neg (sub_neg.mpr hx.2)] at this; linarith
    have hlo_a : AntitoneOn lo (Set.Icc b' b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc b' b)
        (fun x _ => (hlo_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hlo_d x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx; rw [(hlo_d x).deriv]
          have hxb : |x - b| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have := (abs_le.mp (hq_lip_p x hxb)).2
          rw [abs_of_neg (sub_neg.mpr hx.2)] at this; linarith
    exact abs_le.mpr
      ⟨by have := hlo_a ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge; dsimp only [lo] at this; linarith,
       by have := hhi_a ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge; dsimp only [hi] at this; linarith⟩

/-! ### 2. Phase 1: Autonomous Memorization From Exact `(0, 0, 0)` -/

/-- Tight Phase-1 invariant (holds for all steps while `m < 3/4` from exact `(0, 0, 0)`). -/
def InP1Inv (N : ℕ) (s : ℝ × ℝ × ℝ) : Prop :=
  let (b, w, m) := s
  let p := attnProb N b
  let e := 1 - w * p - m
  0 ≤ b ∧ 0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ m ∧ 0 ≤ e ∧
  m ≤ w ∧ b ≤ (5 / 8 : ℝ) * w ^ 2 ∧
  w - (5 / 24 : ℝ) * w ^ 3 ≤ ((N : ℝ) / ((N : ℝ) - 1) + 1 / 25) * m ∧
  m ^ 2 / 4 - m / (4 * (N : ℝ)) ≤ b

/-- Pure scalar step lemma for Phase 1. -/
private lemma phase1_step_scalar
    {Nℝ η lam b w m p p' e b' w' m' : ℝ}
    (hN_ge : 65536 ≤ Nℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hlam0 : 0 < lam) (hlamN : lam * Nℝ ≤ 1 / 100)
    (hm_lt : m < 3 / 4)
    (hb0 : 0 ≤ b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hm0 : 0 ≤ m) (he0 : 0 ≤ e)
    (hmw : m ≤ w) (hbw2 : b ≤ (5 / 8 : ℝ) * w ^ 2)
    (hcub : w - (5 / 24 : ℝ) * w ^ 3 ≤ (Nℝ / (Nℝ - 1) + 1 / 25) * m)
    (hbm2 : m ^ 2 / 4 - m / (4 * Nℝ) ≤ b)
    (hp_lo : 1 / Nℝ ≤ p) (hp_hi : p ≤ 2 / Nℝ)
    (hp_cub : (1 - (5 / 8 : ℝ) * w ^ 2) * p ≤ 1 / (Nℝ - 1))
    (hp'_le : p' ≤ 2 / Nℝ)
    (he : e = 1 - w * p - m)
    (hb' : b' = (1 - η * lam) * b + η * w * p * (1 - p) * e)
    (hw' : w' = (1 - η * lam) * w + η * p * e)
    (hm' : m' = (1 - η * lam) * m + (η / Nℝ) * e) :
    0 ≤ b' ∧ 0 ≤ w' ∧ 0 ≤ m' ∧ 0 ≤ 1 - w' * p' - m' ∧
    m' ≤ w' ∧ b' ≤ (5 / 8 : ℝ) * w' ^ 2 ∧
    w' - (5 / 24 : ℝ) * w' ^ 3 ≤ (Nℝ / (Nℝ - 1) + 1 / 25) * m' ∧
    m' ^ 2 / 4 - m' / (4 * Nℝ) ≤ b' ∧
    b' ≤ 5 / 8 ∧ w' ≤ 1 ∧ m' ≤ 13 / 16 := by
  have hN_pos : 0 < Nℝ := by linarith
  have hN1_pos : 0 < Nℝ - 1 := by linarith
  have hηlam_lt : η * lam < 1 / 400 := by
    have : lam < 1 / 100 := by nlinarith
    nlinarith
  have h1ηlam_pos : 0 < 1 - η * lam := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hp_half : p ≤ 1 / 2 := by
    calc p ≤ 2 / Nℝ := hp_hi
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have he_lo : 1 / 8 ≤ e := by
    have hwp : w * p ≤ 2 / Nℝ := by nlinarith
    have h2N : 2 / Nℝ ≤ 1 / 8 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    linarith
  have hb'0 : 0 ≤ b' := by
    rw [hb']; exact add_nonneg (mul_nonneg h1ηlam_pos.le hb0)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw0) hp_pos.le) (by linarith)) he0)
  have hw'0 : 0 ≤ w' := by
    rw [hw']; exact add_nonneg (mul_nonneg h1ηlam_pos.le hw0)
      (mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0)
  have hm'0 : 0 ≤ m' := by
    rw [hm']; exact add_nonneg (mul_nonneg h1ηlam_pos.le hm0)
      (mul_nonneg (div_nonneg hη0.le hN_pos.le) he0)
  have hm'w' : m' ≤ w' := by
    rw [hm', hw']
    have h1 := mul_le_mul_of_nonneg_left hmw h1ηlam_pos.le
    have h2 : (η / Nℝ) * e ≤ η * p * e := by
      have := mul_le_mul_of_nonneg_left hp_lo hη0.le
      exact mul_le_mul_of_nonneg_right (by linarith [show η * (1 / Nℝ) = η / Nℝ by ring]) he0
    linarith
  have hb'w2 : b' ≤ (5 / 8 : ℝ) * w' ^ 2 := by
    rw [hb', hw']
    have h1 := mul_le_mul_of_nonneg_left hbw2 h1ηlam_pos.le
    have h2 : η * w * p * (1 - p) * e ≤ η * w * p * e := by
      have : 0 ≤ η * w * p * e := mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw0) hp_pos.le) he0
      nlinarith
    have h3 : (5 / 8 : ℝ) * η * lam * (1 - η * lam) * w ^ 2 ≤
        ((1 / 4 : ℝ) - (5 / 4 : ℝ) * η * lam) * η * w * p * e := by
      have hl : (5 / 8 : ℝ) * η * lam * (1 - η * lam) * w ^ 2 ≤ (5 / 8 : ℝ) * η * lam * w := by
        have hw2w : w ^ 2 ≤ w := by nlinarith only [hw0, hw1]
        have h1sub : 1 - η * lam ≤ 1 := by nlinarith only [hη0, hlam0]
        have h1p : (1 - η * lam) * w ^ 2 ≤ w :=
          (mul_le_mul_of_nonneg_left hw2w h1ηlam_pos.le).trans (by nlinarith only [h1sub, hw0])
        have hc_nn : 0 ≤ (5 / 8 : ℝ) * η * lam := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1p hc_nn
        linarith only [hmul]
      have hr : (1 / 40 : ℝ) * η * w / Nℝ ≤
          ((1 / 4 : ℝ) - (5 / 4 : ℝ) * η * lam) * η * w * p * e := by
        have hc : (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) - (5 / 4 : ℝ) * η * lam := by
          have hηlam_le : η * lam ≤ 1 / 400 := by
            have h1 : lam ≤ 1 / (100 * Nℝ) := by rw [le_div_iff₀ (by positivity)]; linarith only [hlamN]
            have h2 : 1 / (100 * Nℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hN_ge])
            have h3 : lam ≤ 1 / 100 := le_trans h1 h2
            nlinarith only [hη0, hη1, hlam0, h3]
          linarith only [hηlam_le]
        have hpe : 1 / (8 * Nℝ) ≤ p * e := by
          calc 1 / (8 * Nℝ) = (1 / Nℝ) * (1 / 8) := by ring
            _ ≤ p * e := mul_le_mul hp_lo he_lo (by norm_num) hp_pos.le
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul hc hpe (div_nonneg zero_le_one (by linarith only [hN_pos])) (by linarith only [hc]))
          (mul_nonneg hη0.le hw0)
        linarith only [hmul,
          show η * w * (1 / 5 * (1 / (8 * Nℝ))) = (1 / 40 : ℝ) * η * w / Nℝ by ring,
          show η * w * ((1 / 4 - 5 / 4 * η * lam) * (p * e)) =
            ((1 / 4 : ℝ) - (5 / 4 : ℝ) * η * lam) * η * w * p * e by ring]
      have hmid : (5 / 8 : ℝ) * η * lam * w ≤ (1 / 40 : ℝ) * η * w / Nℝ := by
        rw [le_div_iff₀ hN_pos]
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hlamN (mul_nonneg hη0.le hw0)) (by norm_num : (0 : ℝ) ≤ 5 / 8)
        linarith only [hmul, mul_nonneg hη0.le hw0,
          show (5 / 8 : ℝ) * (lam * Nℝ * (η * w)) = (5 / 8 : ℝ) * η * lam * w * Nℝ by ring,
          show (5 / 8 : ℝ) * ((1 / 100 : ℝ) * (η * w)) = (1 / 160 : ℝ) * (η * w) by ring,
          show (1 / 40 : ℝ) * η * w = (1 / 40 : ℝ) * (η * w) by ring]
      linarith only [hl, hr, hmid]
    have hsq : 0 ≤ (5 / 8 : ℝ) * (η * p * e) ^ 2 := by positivity
    have hrem : (1 - η * lam) * b + η * w * p * e ≤
        (5 / 8 : ℝ) * ((1 - η * lam) * w + η * p * e) ^ 2 := by
      have hid : (5 / 8 : ℝ) * ((1 - η * lam) * w + η * p * e) ^ 2 -
          ((1 - η * lam) * b + η * w * p * e) =
          (1 - η * lam) * ((5 / 8 : ℝ) * w ^ 2 - b) +
          (((1 / 4 : ℝ) - (5 / 4 : ℝ) * η * lam) * η * w * p * e -
            (5 / 8 : ℝ) * η * lam * (1 - η * lam) * w ^ 2) +
          (5 / 8 : ℝ) * (η * p * e) ^ 2 := by ring
      have h1' : 0 ≤ (1 - η * lam) * ((5 / 8 : ℝ) * w ^ 2 - b) := by
        rw [mul_sub]; linarith only [h1]
      linarith only [hid, h1', h3, hsq]
    linarith only [h2, hrem]
  have hcub' : w' - (5 / 24 : ℝ) * w' ^ 3 ≤ (Nℝ / (Nℝ - 1) + 1 / 25) * m' := by
    set A : ℝ := Nℝ / (Nℝ - 1) + 1 / 25
    have hdw : w' - w = η * (p * e - lam * w) := by rw [hw']; ring
    have hconc : (w' - (5 / 24 : ℝ) * w' ^ 3) - (w - (5 / 24 : ℝ) * w ^ 3) ≤
        (1 - (5 / 8 : ℝ) * w ^ 2) * (w' - w) := by
      have hfac : (1 - (5 / 8 : ℝ) * w ^ 2) * (w' - w) -
          ((w' - (5 / 24 : ℝ) * w' ^ 3) - (w - (5 / 24 : ℝ) * w ^ 3)) =
          (5 / 24 : ℝ) * (w' - w) ^ 2 * (w' + 2 * w) := by ring
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 24) (sq_nonneg (w' - w)))
        (by linarith : 0 ≤ w' + 2 * w)]
    have hstep1 : (1 - (5 / 8 : ℝ) * w ^ 2) * (η * p * e) ≤
        (Nℝ / (Nℝ - 1)) * ((η / Nℝ) * e) := by
      have hmul := mul_le_mul_of_nonneg_right hp_cub (mul_nonneg hη0.le he0)
      have hr : 1 / (Nℝ - 1) * (η * e) = (Nℝ / (Nℝ - 1)) * ((η / Nℝ) * e) := by
        field_simp [hN_pos.ne', hN1_pos.ne']
      linarith [show (1 - (5 / 8 : ℝ) * w ^ 2) * p * (η * e) =
        (1 - (5 / 8 : ℝ) * w ^ 2) * (η * p * e) by ring]
    have hsurp : (5 / 12 : ℝ) * η * lam * w ^ 3 ≤ (1 / 25 : ℝ) * ((η / Nℝ) * e) := by
      have hw3 : w ^ 3 ≤ 1 := by nlinarith
      have h1 : (5 / 12 : ℝ) * η * lam * w ^ 3 ≤ (5 / 12 : ℝ) * η * lam := by
        have : 0 ≤ (5 / 12 : ℝ) * η * lam := by positivity
        nlinarith
      have h2 : (5 / 12 : ℝ) * η * lam ≤ (1 / 200 : ℝ) * (η / Nℝ) := by
        rw [show (1 / 200 : ℝ) * (η / Nℝ) = η * (1 / (200 * Nℝ)) by ring]
        have : (5 / 12 : ℝ) * lam ≤ 1 / (200 * Nℝ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        nlinarith
      have h3 : (1 / 200 : ℝ) * (η / Nℝ) ≤ (1 / 25 : ℝ) * ((η / Nℝ) * e) := by
        have : 0 ≤ η / Nℝ := div_nonneg hη0.le hN_pos.le
        nlinarith
      linarith
    have hcub_comb := mul_le_mul_of_nonneg_left hcub h1ηlam_pos.le
    have hrew_l : (w - (5 / 24 : ℝ) * w ^ 3) + (1 - (5 / 8 : ℝ) * w ^ 2) * (w' - w) =
        (1 - η * lam) * (w - (5 / 24 : ℝ) * w ^ 3) +
        (1 - (5 / 8 : ℝ) * w ^ 2) * (η * p * e) + (5 / 12 : ℝ) * η * lam * w ^ 3 := by
      rw [hdw]; ring
    have hrew_r : A * m' =
        (1 - η * lam) * (A * m) + (Nℝ / (Nℝ - 1)) * ((η / Nℝ) * e) +
        (1 / 25 : ℝ) * ((η / Nℝ) * e) := by
      rw [hm']; dsimp only [A]; ring
    linarith
  have hbm2' : m' ^ 2 / 4 - m' / (4 * Nℝ) ≤ b' := by
    have h1 := mul_le_mul_of_nonneg_left hbm2 h1ηlam_pos.le
    have h2 : (η / (2 * Nℝ)) * m * e ≤ η * w * p * (1 - p) * e := by
      have hwp1p : m / (2 * Nℝ) ≤ w * p * (1 - p) := by
        calc m / (2 * Nℝ) = m * (1 / Nℝ) * (1 / 2) := by ring
          _ ≤ w * p * (1 - p) := by
              apply mul_le_mul _ (by linarith only [hp_half]) (by norm_num) (mul_nonneg hw0 hp_pos.le)
              exact mul_le_mul hmw hp_lo (by positivity) hw0
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwp1p hη0.le) he0
      linarith only [hmul,
        show η * (m / (2 * Nℝ)) * e = (η / (2 * Nℝ)) * m * e by ring,
        show η * (w * p * (1 - p)) * e = η * w * p * (1 - p) * e by ring]
    have h3 : (1 / 4 : ℝ) * (η / Nℝ * e) ^ 2 ≤ (η / Nℝ * e) / (4 * Nℝ) := by
      have he_le1 : e ≤ 1 := by linarith only [he, hm0, mul_nonneg hw0 hp_pos.le]
      rw [show (1 / 4 : ℝ) * (η / Nℝ * e) ^ 2 = (η / Nℝ * e) / (4 * Nℝ) * (η * e) by ring]
      exact mul_le_of_le_one_right (by positivity) (by nlinarith only [hη0, hη1, he0, he_le1])
    have h4 : (1 / 4 : ℝ) * (1 - η * lam) ^ 2 * m ^ 2 ≤ (1 - η * lam) * (m ^ 2 / 4) := by
      have h1sub : 1 - η * lam ≤ 1 := by linarith only [mul_pos hη0 hlam0]
      have hsq1 : (1 - η * lam) ^ 2 ≤ 1 - η * lam := by
        have hm := mul_le_mul_of_nonneg_left h1sub h1ηlam_pos.le
        linarith only [hm, show (1 - η * lam) ^ 2 = (1 - η * lam) * (1 - η * lam) by ring]
      have hmul := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg m)
      linarith only [hmul,
        show (1 / 4 : ℝ) * (1 - η * lam) ^ 2 * m ^ 2 = (1 / 4 : ℝ) * ((1 - η * lam) ^ 2 * m ^ 2) by ring,
        show (1 - η * lam) * (m ^ 2 / 4) = (1 / 4 : ℝ) * ((1 - η * lam) * m ^ 2) by ring]
    have h5 : (1 / 2 : ℝ) * (1 - η * lam) * m * (η / Nℝ * e) ≤ (η / (2 * Nℝ)) * m * e := by
      have h1sub : 1 - η * lam ≤ 1 := by linarith only [mul_pos hη0 hlam0]
      have hnn : 0 ≤ (η / (2 * Nℝ)) * m * e := by positivity
      have hmul := mul_le_mul_of_nonneg_right h1sub hnn
      linarith only [hmul,
        show (1 / 2 : ℝ) * (1 - η * lam) * m * (η / Nℝ * e) = (1 - η * lam) * ((η / (2 * Nℝ)) * m * e) by ring]
    have hid : b' - (m' ^ 2 / 4 - m' / (4 * Nℝ)) =
        (b' - (1 - η * lam) * (m ^ 2 / 4 - m / (4 * Nℝ)) - η * w * p * (1 - p) * e) +
        ((1 - η * lam) * (m ^ 2 / 4) - (1 / 4 : ℝ) * (1 - η * lam) ^ 2 * m ^ 2) +
        (η * w * p * (1 - p) * e - (η / (2 * Nℝ)) * m * e) +
        ((η / (2 * Nℝ)) * m * e - (1 / 2 : ℝ) * (1 - η * lam) * m * (η / Nℝ * e)) +
        ((η / Nℝ * e) / (4 * Nℝ) - (1 / 4 : ℝ) * (η / Nℝ * e) ^ 2) := by
      rw [hb', hm']; ring
    have h1' : 0 ≤ b' - (1 - η * lam) * (m ^ 2 / 4 - m / (4 * Nℝ)) - η * w * p * (1 - p) * e := by
      rw [hb']; linarith only [h1]
    linarith only [hid, h1', h2, h3, h4, h5]
  have hm'13 : m' ≤ 13 / 16 := by
    rw [hm']
    have he1 : e ≤ 1 := by linarith only [he, hm0, mul_nonneg hw0 hp_pos.le]
    have h1 : (1 - η * lam) * m ≤ m := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [mul_pos hη0 hlam0] : 1 - η * lam ≤ 1) hm0
      linarith only [hm]
    have h2 : (η / Nℝ) * e ≤ 1 / 16 := by
      calc (η / Nℝ) * e ≤ (1 / 4 / 65536) * 1 :=
            mul_le_mul (div_le_div₀ (by norm_num) hη1 (by norm_num) hN_ge) he1 he0 (by positivity)
        _ ≤ 1 / 16 := by norm_num
    linarith only [h1, h2, hm_lt]
  have hw'1 : w' ≤ 1 := by
    by_contra hgt; push_neg at hgt
    have he1 : e ≤ 1 := by linarith only [he, hm0, mul_nonneg hw0 hp_pos.le]
    have h2N : 2 / Nℝ ≤ 1 / 16 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith only [hN_ge]
    have hw'_ub : w' ≤ 1 + 1 / 16 := by
      rw [hw']
      have h1 : (1 - η * lam) * w ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right (by linarith only [mul_pos hη0 hlam0] : 1 - η * lam ≤ 1) hw0
        linarith only [hm, hw1]
      have h2 : η * p * e ≤ 1 / 16 := by
        have hm := mul_le_mul (mul_le_mul hη1 hp_hi hp_pos.le (by norm_num)) he1 he0 (by positivity)
        linarith only [hm, h2N]
      linarith only [h1, h2]
    have hf_gt : (19 / 24 : ℝ) < w' - (5 / 24 : ℝ) * w' ^ 3 := by
      have hfac : (w' - (5 / 24 : ℝ) * w' ^ 3) - (19 / 24 : ℝ) =
          (w' - 1) * (1 - (5 / 24 : ℝ) * (w' ^ 2 + w' + 1)) := by ring
      have hsum : w' ^ 2 + w' + 1 ≤ 4 := by nlinarith only [hgt, hw'_ub]
      have hpos := mul_pos (by linarith only [hgt] : 0 < w' - 1)
        (by linarith only [hsum] : 0 < 1 - (5 / 24 : ℝ) * (w' ^ 2 + w' + 1))
      linarith only [hfac, hpos]
    have hrhs_le : (Nℝ / (Nℝ - 1) + 1 / 25) * m' ≤ 19 / 24 := by
      have hm'_tight : m' ≤ 3 / 4 + 1 / 1000 := by
        rw [hm']
        have h1 : (1 - η * lam) * m ≤ 3 / 4 := by
          have hm := mul_le_mul_of_nonneg_right (by linarith only [mul_pos hη0 hlam0] : 1 - η * lam ≤ 1) hm0
          linarith only [hm, hm_lt]
        have h2 : (η / Nℝ) * e ≤ (1 / 4) / 65536 * 1 :=
          mul_le_mul (div_le_div₀ (by norm_num) hη1 (by norm_num) hN_ge) he1 he0 (by positivity)
        linarith only [h1, h2]
      have hfrac : Nℝ / (Nℝ - 1) ≤ 1001 / 1000 := by
        rw [div_le_div_iff₀ hN1_pos (by norm_num)]; linarith only [hN_ge]
      have hm := mul_le_mul (by linarith only [hfrac] : Nℝ / (Nℝ - 1) + 1 / 25 ≤ 1041 / 1000)
        hm'_tight hm'0 (by norm_num)
      linarith only [hm]
    linarith only [hcub', hf_gt, hrhs_le]
  have hb'58 : b' ≤ 5 / 8 := by
    have hsq : w' ^ 2 ≤ 1 := by nlinarith only [hw'0, hw'1]
    linarith only [hb'w2, hsq]
  have he'0 : 0 ≤ 1 - w' * p' - m' := by
    have hwp' : w' * p' ≤ 2 / Nℝ := by
      by_cases hp'0 : 0 ≤ p'
      · have hm := mul_le_mul hw'1 hp'_le hp'0 (by norm_num)
        linarith only [hm]
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hw'0 (by linarith only [hp'0]))
          (div_nonneg (by norm_num) hN_pos.le)
    have h2N : 2 / Nℝ ≤ 1 / 16 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith only [hN_ge]
    linarith only [hwp', h2N, hm'13]
  exact ⟨hb'0, hw'0, hm'0, he'0, hm'w', hb'w2, hcub', hbm2', hb'58, hw'1, hm'13⟩

/-- Phase-1 step wrapper on `attnGrokRedStep N N η lam`. -/
lemma phase1_step {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 100)
    {s : ℝ × ℝ × ℝ} (hs : InP1Inv N s) (hm_lt : s.2.2 < 3 / 4) :
    InP1Inv N (attnGrokRedStep N N η lam s) ∧
    (attnGrokRedStep N N η lam s).1 ≤ 5 / 8 ∧
    (attnGrokRedStep N N η lam s).2.2 ≤ 13 / 16 := by
  rcases s with ⟨b, w, m⟩
  rcases hs with ⟨hb0, hw0, hw1, hm0, he0, hmw, hbw2, hcub, hbm2⟩
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hN2 : 2 ≤ N := by omega
  have hp_lo := attnProb_ge_inv_T hN2 hb0
  have hb_le58 : b ≤ 5 / 8 := by nlinarith
  have hp_hi : attnProb N b ≤ 2 / (N : ℝ) := by
    have hden := attnProb_den_pos hN2 b
    rw [attnProb, div_le_div_iff₀ hden hN_pos]
    have hexp : Real.exp b ≤ 2 := le_trans (Real.exp_le_exp.mpr hb_le58) exp_five_eighths_bounds.2
    nlinarith
  have hp_cub : (1 - (5 / 8 : ℝ) * w ^ 2) * attnProb N b ≤ 1 / ((N : ℝ) - 1) := by
    have hnn : 0 ≤ 1 - (5 / 8 : ℝ) * w ^ 2 := by nlinarith
    have h1 : (1 - (5 / 8 : ℝ) * w ^ 2) * Real.exp b ≤ 1 := by
      have hu : 1 - (5 / 8 : ℝ) * w ^ 2 ≤ Real.exp (-((5 / 8 : ℝ) * w ^ 2)) := by
        linarith [Real.add_one_le_exp (-((5 / 8 : ℝ) * w ^ 2))]
      have hprod : Real.exp (-((5 / 8 : ℝ) * w ^ 2)) * Real.exp ((5 / 8 : ℝ) * w ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc (1 - (5 / 8 : ℝ) * w ^ 2) * Real.exp b
          ≤ Real.exp (-((5 / 8 : ℝ) * w ^ 2)) * Real.exp ((5 / 8 : ℝ) * w ^ 2) :=
            mul_le_mul hu (Real.exp_le_exp.mpr hbw2) (Real.exp_pos b).le (Real.exp_pos _).le
        _ = 1 := hprod
    have h2 : attnProb N b ≤ Real.exp b / ((N : ℝ) - 1) := by
      rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 b) hN1_pos]; nlinarith [Real.exp_pos b]
    calc (1 - (5 / 8 : ℝ) * w ^ 2) * attnProb N b
        ≤ (1 - (5 / 8 : ℝ) * w ^ 2) * (Real.exp b / ((N : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left h2 hnn
      _ = ((1 - (5 / 8 : ℝ) * w ^ 2) * Real.exp b) / ((N : ℝ) - 1) := by ring
      _ ≤ 1 / ((N : ℝ) - 1) := div_le_div_of_nonneg_right h1 hN1_pos.le
  set s' := attnGrokRedStep N N η lam (b, w, m)
  have hp'_le : attnProb N s'.1 ≤ 2 / (N : ℝ) := by
    have hb'_le : s'.1 ≤ 5 / 8 + 1 / 32768 := by
      dsimp only [s', attnGrokRedStep]
      have h1 : (1 - η * lam) * b ≤ b := by
        have hnn : 0 ≤ η * lam * b := by positivity
        linarith
      have hp0 := attnProb_pos hN2 b
      have hp1 := attnProb_lt_one hN2 b
      have he1 : 1 - w * attnProb N b - m ≤ 1 := by linarith [mul_nonneg hw0 hp0.le]
      have h2 : η * w * attnProb N b * (1 - attnProb N b) * (1 - w * attnProb N b - m) ≤
          (1 / 4) * 1 * (2 / (N : ℝ)) * 1 * 1 := by
        apply mul_le_mul _ he1 he0 (by positivity)
        apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
        apply mul_le_mul _ hp_hi hp0.le (by positivity)
        exact mul_le_mul hη1 hw1 hw0 (by norm_num)
      have h3 : (1 / 4) * 1 * (2 / (N : ℝ)) * 1 * 1 ≤ 1 / 32768 := by
        rw [show (1 / 4 : ℝ) * 1 * (2 / (N : ℝ)) * 1 * 1 = 1 / (2 * (N : ℝ)) by ring]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hsmall : Real.exp (1 / 32768 : ℝ) ≤ 101 / 100 := by
      have hp := Real.exp_pos (1 / 32768 : ℝ)
      have hneg : 1 - 1 / 32768 ≤ Real.exp (-(1 / 32768 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 32768 : ℝ))]
      have hpr : Real.exp (1 / 32768 : ℝ) * Real.exp (-(1 / 32768 : ℝ)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_le : Real.exp s'.1 ≤ 2 := by
      calc Real.exp s'.1 ≤ Real.exp (5 / 8 + 1 / 32768) := Real.exp_le_exp.mpr hb'_le
        _ = Real.exp (5 / 8) * Real.exp (1 / 32768) := Real.exp_add _ _
        _ ≤ (32 / 27 : ℝ) ^ 4 * (101 / 100) :=
            mul_le_mul exp_five_eighths_bounds.1 hsmall (Real.exp_pos _).le (by positivity)
        _ ≤ 2 := by norm_num
    rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 s'.1) hN_pos]
    nlinarith
  have hres := phase1_step_scalar hN_ge hη0 hη1 hlam0 hlamN hm_lt
    hb0 hw0 hw1 hm0 he0 hmw hbw2 hcub hbm2 hp_lo hp_hi hp_cub hp'_le rfl rfl rfl rfl
  exact ⟨⟨hres.1, hres.2.1, hres.2.2.2.2.2.2.2.2.2.1, hres.2.2.1, hres.2.2.2.1,
    hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.1⟩,
    hres.2.2.2.2.2.2.2.2.1, hres.2.2.2.2.2.2.2.2.2.2⟩

/-- **Phase 1 Exit Theorem**: From exact `(0, 0, 0)`, memorization completes in
`t₁ ≤ ⌈6 N / η⌉₊` steps with `3/4 ≤ m_{t₁} ≤ 13/16`, `1/8 ≤ b_{t₁} ≤ 5/8`, `w_{t₁} ≤ 1`,
`b_{t₁} ≤ w_{t₁}²`, `w_{t₁}² ≤ 3 b_{t₁} + 1`, `e_{t₁} ≥ 1/8 ≥ c_e E_*`, and `trainLoss ≤ 1/32`. -/
theorem phase1_exit {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧ s₁.2.2 ≤ 13 / 16 ∧
      (1 / 8 : ℝ) ≤ s₁.1 ∧ s₁.1 ≤ 5 / 8 ∧
      0 ≤ s₁.2.1 ∧ s₁.2.1 ≤ 1 ∧
      s₁.1 ≤ s₁.2.1 ^ 2 ∧ s₁.2.1 ^ 2 ≤ 3 * s₁.1 + 1 ∧
      (1 / 8 : ℝ) ≤ 1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      grokCe N * grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 ≤
        1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 ∧
      redTrainLoss N s₁ ≤ 1 / 32 := by
  have hL : (11 : ℝ) < Real.log (N : ℝ) := log_gt_11 hN
  have hlamN : lam * (N : ℝ) ≤ 1 / 100 := by nlinarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  let Tmax : ℕ := Nat.ceil (6 * (N : ℝ) / η)
  have h0 : InP1Inv N (0, 0, 0) :=
    ⟨le_rfl, le_rfl, by norm_num, le_rfl, by simp, le_rfl, by norm_num, by norm_num, by norm_num⟩
  have hex : ∃ t₁ ≤ Tmax, (3 / 4 : ℝ) ≤ ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)).2.2 := by
    by_contra hnone; push_neg at hnone
    have hboth : ∀ t ≤ Tmax,
        InP1Inv N ((attnGrokRedStep N N η lam)^[t] (0, 0, 0)) ∧
        (t : ℝ) * (η / (8 * (N : ℝ))) ≤ ((attnGrokRedStep N N η lam)^[t] (0, 0, 0)).2.2 := by
      intro t
      induction t with
      | zero => intro _; exact ⟨h0, by simp⟩
      | succ t ih =>
        intro ht
        obtain ⟨hinv, hlin⟩ := ih (by omega)
        set st := (attnGrokRedStep N N η lam)^[t] (0, 0, 0)
        have hlt : st.2.2 < 3 / 4 := hnone t (by omega)
        rw [Function.iterate_succ_apply']
        refine ⟨(phase1_step hN hη0 hη1 hlam0 hlamN hinv hlt).1, ?_⟩
        rcases hinv with ⟨_, hw0, hw1, _, _, _, hbw2, _, _⟩
        have hb58 : st.1 ≤ 5 / 8 := by nlinarith
        have hp_hi : attnProb N st.1 ≤ 2 / (N : ℝ) := by
          rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 st.1) hN_pos]
          have := le_trans (Real.exp_le_exp.mpr hb58) exp_five_eighths_bounds.2; nlinarith
        have he_lo : (3 / 16 : ℝ) ≤ 1 - st.2.1 * attnProb N st.1 - st.2.2 := by
          have hwp : st.2.1 * attnProb N st.1 ≤ 2 / (N : ℝ) := by
            have := mul_le_mul hw1 hp_hi (attnProb_pos hN2 st.1).le zero_le_one
            linarith
          have h2N : 2 / (N : ℝ) ≤ 1 / 16 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
          linarith
        have hwd_le : lam * st.2.2 ≤ 3 / (400 * (N : ℝ)) := by
          calc lam * st.2.2 ≤ lam * (3 / 4) := mul_le_mul_of_nonneg_left hlt.le hlam0.le
            _ ≤ (1 / (100 * (N : ℝ))) * (3 / 4) :=
                mul_le_mul_of_nonneg_right (by rw [le_div_iff₀ (by positivity)]; linarith) (by norm_num)
            _ = 3 / (400 * (N : ℝ)) := by ring
        change ((t + 1 : ℕ) : ℝ) * (η / (8 * (N : ℝ))) ≤
          (1 - η * lam) * st.2.2 + (η / (N : ℝ)) * (1 - st.2.1 * attnProb N st.1 - st.2.2)
        have h1 := mul_le_mul_of_nonneg_left he_lo (show 0 ≤ η / (N : ℝ) by positivity)
        have h2 : η * lam * st.2.2 ≤ η * (3 / (400 * (N : ℝ))) := by
          linarith [mul_le_mul_of_nonneg_left hwd_le hη0.le]
        have h3 : (η / (N : ℝ)) * (3 / 16) - η * (3 / (400 * (N : ℝ))) =
            72 * η / (400 * (N : ℝ)) := by ring
        have h4 : η / (8 * (N : ℝ)) ≤ 72 * η / (400 * (N : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        push_cast; linarith
    have hcontra := (hboth Tmax le_rfl).2
    have hlt := hnone Tmax le_rfl
    have hge : (3 / 4 : ℝ) ≤ (Tmax : ℝ) * (η / (8 * (N : ℝ))) := by
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (6 * (N : ℝ) / η))
        (show 0 ≤ η / (8 * (N : ℝ)) by positivity)
      linarith [show 6 * (N : ℝ) / η * (η / (8 * (N : ℝ))) = 3 / 4 by
        field_simp [hη0.ne', hN_pos.ne']; ring]
    linarith
  classical
  let t₁ := Nat.find hex
  have ht₁_spec := Nat.find_spec hex
  have hm₁_ge : (3 / 4 : ℝ) ≤ ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)).2.2 := ht₁_spec.2
  have hinv_t₁ : InP1Inv N ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)) ∧
      ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)).1 ≤ 5 / 8 ∧
      ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)).2.2 ≤ 13 / 16 := by
    have hall_lt : ∀ j < t₁, InP1Inv N ((attnGrokRedStep N N η lam)^[j] (0, 0, 0)) := by
      intro j hj
      induction j with
      | zero => exact h0
      | succ j ih =>
        have hlt_m : ((attnGrokRedStep N N η lam)^[j] (0, 0, 0)).2.2 < 3 / 4 := by
          by_contra hge; push_neg at hge
          exact Nat.find_min hex (by omega) ⟨by omega, hge⟩
        rw [Function.iterate_succ_apply']
        exact (phase1_step hN hη0 hη1 hlam0 hlamN (ih (by omega)) hlt_m).1
    cases ht1 : t₁ with
    | zero => rw [ht1] at hm₁_ge; norm_num at hm₁_ge
    | succ k =>
      have hk_lt : ((attnGrokRedStep N N η lam)^[k] (0, 0, 0)).2.2 < 3 / 4 := by
        by_contra hge; push_neg at hge
        exact Nat.find_min hex (by omega) ⟨by omega, hge⟩
      have hstep := phase1_step hN hη0 hη1 hlam0 hlamN (hall_lt k (by omega)) hk_lt
      rw [← Function.iterate_succ_apply' (attnGrokRedStep N N η lam) k (0, 0, 0)] at hstep
      exact hstep
  set s₁ := (attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)
  have hb_ge : (1 / 8 : ℝ) ≤ s₁.1 := by
    have hbm2 := hinv_t₁.1.2.2.2.2.2.2.2.2
    have h2 : s₁.2.2 / (4 * (N : ℝ)) ≤ 1 / (4 * (N : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith [hinv_t₁.2.2]) (by positivity)
    have h3 : 1 / (4 * (N : ℝ)) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hp_hi : attnProb N s₁.1 ≤ 2 / (N : ℝ) := by
    rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 s₁.1) hN_pos]
    have := le_trans (Real.exp_le_exp.mpr hinv_t₁.2.1) exp_five_eighths_bounds.2; nlinarith
  have he_lo : (1 / 8 : ℝ) ≤ 1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 := by
    have hw1 : s₁.2.1 ≤ 1 := hinv_t₁.1.2.2.1
    have hwp : s₁.2.1 * attnProb N s₁.1 ≤ 2 / (N : ℝ) := by
      have := mul_le_mul hw1 hp_hi (attnProb_pos hN2 s₁.1).le zero_le_one
      linarith
    have h2N : 2 / (N : ℝ) ≤ 1 / 16 := by rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
    have hm1_hi : s₁.2.2 ≤ 13 / 16 := hinv_t₁.2.2
    linarith
  have hEst_le : grokCe N * grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 ≤
      1 - s₁.2.1 * attnProb N s₁.1 - s₁.2.2 := by
    have hp0 := attnProb_pos hN2 s₁.1
    have hp1 := attnProb_lt_one hN2 s₁.1
    have hD_lo : 1 / (N : ℝ) ≤ grokD N lam (attnProb N s₁.1) s₁.2.1 := by
      unfold grokD
      linarith [sq_nonneg (attnProb N s₁.1), sq_nonneg (s₁.2.1 * attnProb N s₁.1 * (1 - attnProb N s₁.1))]
    have hEst_hi : grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 ≤ 1 / 50 := by
      unfold grokEst
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hD_lo)]
      have hxb_le1 : s₁.2.1 * attnProb N s₁.1 * (1 - attnProb N s₁.1) * s₁.1 ≤ 1 := by
        have hw1 : s₁.2.1 ≤ 1 := hinv_t₁.1.2.2.1
        have hw0 : 0 ≤ s₁.2.1 := hinv_t₁.1.2.1
        have hwp : s₁.2.1 * attnProb N s₁.1 ≤ 1 := by
          have h1 := mul_le_mul hw1 hp1.le hp0.le zero_le_one
          linarith only [h1]
        have hwp1p : s₁.2.1 * attnProb N s₁.1 * (1 - attnProb N s₁.1) ≤ 1 := by
          have h1 := mul_le_mul hwp (by linarith only [hp0] : 1 - attnProb N s₁.1 ≤ 1) (by linarith only [hp1]) zero_le_one
          linarith only [h1]
        have hprod := mul_le_mul hwp1p (by linarith only [hinv_t₁.2.1] : s₁.1 ≤ 1)
          (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 8) hb_ge) zero_le_one
        linarith only [hprod]
      calc lam * (1 + s₁.2.1 * attnProb N s₁.1 * (1 - attnProb N s₁.1) * s₁.1)
          ≤ lam * 2 := mul_le_mul_of_nonneg_left (by linarith only [hxb_le1]) hlam0.le
        _ ≤ (1 / 50) * (1 / (N : ℝ)) := by
            rw [show (1 / 50 : ℝ) * (1 / (N : ℝ)) = 1 / (50 * (N : ℝ)) by ring,
                le_div_iff₀ (by positivity)]; linarith
        _ ≤ (1 / 50) * grokD N lam (attnProb N s₁.1) s₁.2.1 :=
            mul_le_mul_of_nonneg_left hD_lo (by norm_num)
    have hEst_nn : 0 ≤ grokEst N lam s₁.1 (attnProb N s₁.1) s₁.2.1 :=
      div_nonneg (mul_nonneg hlam0.le (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg hinv_t₁.1.2.1 hp0.le) (by linarith)) (by linarith))))
        (lt_of_lt_of_le (by positivity) hD_lo).le
    have hce_lt1 : grokCe N < 1 := (grok_params_bounds hN).2.2.1
    have hmul := mul_le_mul hce_lt1.le hEst_hi hEst_nn zero_le_one
    linarith only [hmul, he_lo]
  refine ⟨t₁, ?_, hm₁_ge, hinv_t₁.2.2, hb_ge, hinv_t₁.2.1, hinv_t₁.1.2.1, hinv_t₁.1.2.2.1,
    by nlinarith [hinv_t₁.1.2.2.2.2.2.2.1], by nlinarith [hinv_t₁.1.2.1, hinv_t₁.1.2.2.1],
    he_lo, hEst_le, ?_⟩
  · calc (t₁ : ℝ) ≤ (Tmax : ℝ) := by exact_mod_cast ht₁_spec.1
      _ ≤ 6 * (N : ℝ) / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  · unfold redTrainLoss
    have : 0 ≤ s₁.2.1 * attnProb N s₁.1 := mul_nonneg hinv_t₁.1.2.1 (attnProb_pos hN2 s₁.1).le
    nlinarith [hinv_t₁.1.2.2.2.2.1]

/-! ### 3. Phase 2: Quartic-Cancellation `β` Escape & Quasi-Steady Invariance -/

/-- Exact algebraic quartic-cancellation inequality for `β` drift (`1/12` numerator margin!). -/
lemma beta_drift_lower_bound {N : ℕ} (hN : 65536 ≤ N) {lam b p w : ℝ}
    (hlam0 : 0 < lam) (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100)
    (hb_lo : (1 / 8 : ℝ) ≤ b) (hp_eq : p = attnProb N b) (hp_le : p ≤ grokPtgt N)
    (hw_nn : 0 ≤ w) (hbw2 : b ≤ w ^ 2) (hwp : w * p ≤ 1) :
    let x := w * p * (1 - p)
    let D := grokD N lam p w
    (1 / 12 : ℝ) * x ≤ grokCe N * x * (1 + x * b) - b * D ∧
    (1 / 320 : ℝ) * min b 1 ≤ (grokCe N * x * (1 + x * b) - b * D) / D := by
  intro x D
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  have hb_ltL : b < Real.log (N : ℝ) := by
    have hle_bt : b ≤ grokBtgt N := by
      by_contra hgt; push_neg at hgt
      have hstr : attnProb N (grokBtgt N) < attnProb N b := by
        rw [attnProb, attnProb, div_lt_div_iff₀ (attnProb_den_pos hN2 _) (attnProb_den_pos hN2 _)]
        nlinarith [Real.exp_lt_exp.mpr hgt]
      linarith [hpb.2.2.2.2.2.2.2.2.1, hp_eq, hp_le]
    linarith [hpb.2.2.2.2.2.2.2.1]
  have hb_pos : 0 < b := by linarith
  have hp_pos : 0 < p := hp_eq ▸ attnProb_pos hN2 b
  have hp_lt6 : p < 1 / 6 := lt_of_le_of_lt hp_le hpb.2.2.2.2.1
  have hw_lo : Real.sqrt b ≤ w := by
    calc Real.sqrt b ≤ Real.sqrt (w ^ 2) := Real.sqrt_le_sqrt hbw2
      _ = w := Real.sqrt_sq hw_nn
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hx_pos : 0 < x := mul_pos (mul_pos (lt_of_lt_of_le hsb_pos hw_lo) hp_pos) (by linarith)
  have hx_le1 : x ≤ 1 := by dsimp only [x]; nlinarith
  have hD_pos : 0 < D := by dsimp only [D, grokD]; positivity
  have hlamN : lam * (N : ℝ) ≤ 1 / 100 := by nlinarith
  have hp_exp_lb : (1 - p) * Real.exp b / (N : ℝ) ≤ p := by
    have hden := attnProb_den_pos hN2 b
    have heq : p / (1 - p) = Real.exp b / ((N : ℝ) - 1) := by
      rw [hp_eq, attnProb]; field_simp [hden.ne', (by linarith : 1 - attnProb N b ≠ 0)]; ring
    have h1 : Real.exp b / (N : ℝ) ≤ Real.exp b / ((N : ℝ) - 1) :=
      div_le_div_of_nonneg_left (Real.exp_pos b).le (by linarith : 0 < (N : ℝ) - 1) (by linarith)
    have h2 : Real.exp b / (N : ℝ) ≤ p / (1 - p) := heq ▸ h1
    rw [le_div_iff₀ (by linarith : 0 < 1 - p)] at h2
    linarith [show Real.exp b / (N : ℝ) * (1 - p) = (1 - p) * Real.exp b / (N : ℝ) by ring]
  have hlam_sum : lam + 1 / (N : ℝ) ≤ (101 / 100 : ℝ) / (N : ℝ) := by
    rw [show (101 / 100 : ℝ) / (N : ℝ) = (1 / 100) / (N : ℝ) + 1 / (N : ℝ) by ring]
    linarith [show lam ≤ (1 / 100) / (N : ℝ) by rw [le_div_iff₀ hN_pos]; linarith]
  have hnum_ge : (1 / 12 : ℝ) * x ≤ grokCe N * x * (1 + x * b) - b * D := by
    have hfac : grokCe N * x * (1 + x * b) - b * D =
        grokCe N * x - b * (lam + 1 / (N : ℝ) + p ^ 2) - (1 - grokCe N) * x ^ 2 * b := by
      dsimp only [D, grokD, x]; ring
    rw [hfac]
    have hquart : (1 - grokCe N) * x ^ 2 * b ≤ (1 / 4 : ℝ) * x := by
      rw [show 1 - grokCe N = 1 / (4 * (1 + Real.log (N : ℝ))) by unfold grokCe; ring]
      calc 1 / (4 * (1 + Real.log (N : ℝ))) * x ^ 2 * b
          = x * ((x * b) / (4 * (1 + Real.log (N : ℝ)))) := by ring
        _ ≤ x * (1 / 4) := mul_le_mul_of_nonneg_left
            (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith) hx_pos.le
        _ = (1 / 4 : ℝ) * x := by ring
    have h1p_pos : 0 < 1 - p := by linarith
    have hx_exp_lb : Real.sqrt b * (1 - p) ^ 2 * Real.exp b / (N : ℝ) ≤ x := by
      dsimp only [x]
      calc Real.sqrt b * (1 - p) ^ 2 * Real.exp b / (N : ℝ)
          = Real.sqrt b * ((1 - p) * Real.exp b / (N : ℝ)) * (1 - p) := by ring
        _ ≤ w * p * (1 - p) := mul_le_mul_of_nonneg_right
            (mul_le_mul hw_lo hp_exp_lb (by positivity) hw_nn) h1p_pos.le
    have hlin1 : b * (lam + 1 / (N : ℝ)) ≤
        (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) * x := by
      calc b * (lam + 1 / (N : ℝ))
          ≤ b * ((101 / 100 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hlam_sum hb_pos.le
        _ = (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) *
            (Real.sqrt b * (1 - p) ^ 2 * Real.exp b / (N : ℝ)) := by
            field_simp [h1p_pos.ne', (Real.exp_pos b).ne', hN_pos.ne']
            exact (Real.sq_sqrt hb_pos.le).symm
        _ ≤ (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) * x :=
            mul_le_mul_of_nonneg_left hx_exp_lb (by positivity)
    have hlin2 : b * p ^ 2 ≤ (p * Real.sqrt b / (1 - p)) * x := by
      calc b * p ^ 2 = (p * Real.sqrt b / (1 - p)) * (Real.sqrt b * p * (1 - p)) := by
            field_simp [h1p_pos.ne']
            exact (Real.sq_sqrt hb_pos.le).symm
        _ ≤ (p * Real.sqrt b / (1 - p)) * x := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_lo hp_pos.le) h1p_pos.le)
            (div_nonneg (mul_nonneg hp_pos.le hsb_pos.le) h1p_pos.le)
    have ht_sum : (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) +
        p * Real.sqrt b / (1 - p) ≤ 63 / 100 := by
      by_cases hb3 : b ≤ 3
      · have hp_tiny : p ≤ 1 / 500 := by
          have hexp3 : Real.exp b ≤ 27 := by
            calc Real.exp b ≤ Real.exp 3 := Real.exp_le_exp.mpr hb3
              _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
              _ = 27 := by norm_num
          rw [hp_eq, attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 b) (by norm_num)]
          linarith only [hexp3, hN_ge]
        have hsb_le2 : Real.sqrt b ≤ 2 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
        have ht2 : p * Real.sqrt b / (1 - p) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by linarith only [hp_tiny]) (by norm_num)]
          have hmul := mul_le_mul hp_tiny hsb_le2 (Real.sqrt_nonneg b) (by norm_num)
          linarith only [hmul, hp_tiny]
        have hse : Real.sqrt b / Real.exp b ≤ 44 / 100 := by
          rw [div_le_iff₀ (Real.exp_pos b)]
          have he_half : (164 / 100 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ), Real.exp_one_gt_d9]
          have he_lin : b + 1 / 2 ≤ Real.exp (b - 1 / 2) := by
            linarith only [Real.add_one_le_exp (b - 1 / 2)]
          have hamgm : Real.sqrt 2 * Real.sqrt b ≤ b + 1 / 2 := by
            nlinarith only [sq_nonneg (Real.sqrt 2 * Real.sqrt b - 1),
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hb_pos.le]
          have hs2_lo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (b - 1 / 2) = Real.exp b := by
            rw [← Real.exp_add]; congr 1; ring
          have hm1 : (141 / 100 : ℝ) * Real.sqrt b ≤ Real.exp (b - 1 / 2) := by
            have hm := mul_le_mul_of_nonneg_right hs2_lo (Real.sqrt_nonneg b)
            linarith only [hm, hamgm, he_lin]
          have hm2 : (164 / 100 : ℝ) * ((141 / 100 : ℝ) * Real.sqrt b) ≤ Real.exp b := by
            have hm := mul_le_mul he_half hm1 (by positivity) (Real.exp_pos (1 / 2 : ℝ)).le
            linarith only [hm, hprod]
          linarith only [hm2, Real.sqrt_nonneg b]
        have ht1 : (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) ≤ 50 / 100 := by
          rw [show Real.sqrt b / ((1 - p) ^ 2 * Real.exp b) = (Real.sqrt b / Real.exp b) / (1 - p) ^ 2 by
            rw [div_div, mul_comm (Real.exp b)]]
          have h1p2 : (99 / 100 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith only [hp_tiny, hp_pos]
          have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 44 / 100) hse (by norm_num : (0 : ℝ) < 99 / 100) h1p2
          linarith only [hdiv]
        linarith only [ht1, ht2]
      · push_neg at hb3
        by_cases hb5 : b ≤ 5
        · have hexp5 : Real.exp b ≤ 150 := by
            calc Real.exp b ≤ Real.exp 5 := Real.exp_le_exp.mpr hb5
              _ = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9]) 5
              _ ≤ 150 := by norm_num
          have hp_100 : p ≤ 1 / 100 := by
            rw [hp_eq, attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 b) (by norm_num)]
            linarith only [hexp5, hN_ge]
          have hsb3 : Real.sqrt b ≤ 3 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hb5]⟩
          have ht2 : p * Real.sqrt b / (1 - p) ≤ 1 / 25 := by
            rw [div_le_div_iff₀ (by linarith only [hp_100]) (by norm_num)]
            have hm := mul_le_mul hp_100 hsb3 (Real.sqrt_nonneg b) (by norm_num)
            linarith only [hm, hp_100]
          have hse3 : Real.sqrt b / Real.exp b ≤ 1 / 10 := by
            rw [div_le_iff₀ (Real.exp_pos b)]
            have he3 : (20 : ℝ) ≤ Real.exp 3 := by
              calc (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
                _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 3
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            have hprod : Real.exp 3 * Real.exp (b - 3) = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
            have hsb_le : Real.sqrt b ≤ b - 1 := by
              rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hb3], by nlinarith only [hb3]⟩
            have hm := mul_le_mul he3 (by linarith only [Real.add_one_le_exp (b - 3)] : b - 2 ≤ Real.exp (b - 3))
              (by linarith only [hb3]) (Real.exp_pos 3).le
            linarith only [hsb_le, hm, hprod, hb3]
          have ht1 : (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) ≤ 20 / 100 := by
            rw [show Real.sqrt b / ((1 - p) ^ 2 * Real.exp b) = (Real.sqrt b / Real.exp b) / (1 - p) ^ 2 by
              rw [div_div, mul_comm (Real.exp b)]]
            have h1p2 : (98 / 100 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith only [hp_100, hp_pos]
            have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 10) hse3 (by norm_num : (0 : ℝ) < 98 / 100) h1p2
            linarith only [hdiv]
          linarith only [ht1, ht2]
        · push_neg at hb5
          have hp_sb : p * Real.sqrt b ≤ 1 / 2 := by
            have hsqrtL_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hL_pos
            calc p * Real.sqrt b ≤ grokPtgt N * Real.sqrt (Real.log (N : ℝ)) :=
                  mul_le_mul hp_le (Real.sqrt_le_sqrt hb_ltL.le) hsb_pos.le hpb.2.2.2.1.le
              _ = 1 / 2 := by unfold grokPtgt; field_simp [hsqrtL_pos.ne']
          have ht2 : p * Real.sqrt b / (1 - p) ≤ 60 / 100 := by
            rw [div_le_div_iff₀ (by linarith only [hp_lt6]) (by norm_num)]
            linarith only [hp_sb, hp_lt6]
          have hse5 : Real.sqrt b / Real.exp b ≤ 1 / 50 := by
            rw [div_le_iff₀ (Real.exp_pos b)]
            have he5 : (148 : ℝ) ≤ Real.exp 5 := by
              calc (148 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5 := by norm_num
                _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 5
                _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
            have hprod : Real.exp 5 * Real.exp (b - 5) = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
            have hsb_le : Real.sqrt b ≤ b / 2 := by
              rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hb5], by nlinarith only [hb5]⟩
            have hm := mul_le_mul he5 (by linarith only [Real.add_one_le_exp (b - 5)] : b - 4 ≤ Real.exp (b - 5))
              (by linarith only [hb5]) (Real.exp_pos 5).le
            linarith only [hsb_le, hm, hprod, hb5]
          have ht1 : (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) ≤ 3 / 100 := by
            rw [show Real.sqrt b / ((1 - p) ^ 2 * Real.exp b) = (Real.sqrt b / Real.exp b) / (1 - p) ^ 2 by
              rw [div_div, mul_comm (Real.exp b)]]
            have h1p2 : (25 / 36 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith only [hp_lt6, hp_pos]
            have hdiv := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 50) hse5 (by norm_num : (0 : ℝ) < 25 / 36) h1p2
            linarith only [hdiv]
          linarith only [ht1, ht2]
    have hsum_lin : b * (lam + 1 / (N : ℝ) + p ^ 2) ≤ (63 / 100 : ℝ) * x := by
      have hm := mul_le_mul_of_nonneg_right ht_sum hx_pos.le
      linarith only [hm, hlin1, hlin2,
        show b * (lam + 1 / (N : ℝ) + p ^ 2) = b * (lam + 1 / (N : ℝ)) + b * p ^ 2 by ring,
        show ((101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) + p * Real.sqrt b / (1 - p)) * x =
          (101 / 100 : ℝ) * (Real.sqrt b / ((1 - p) ^ 2 * Real.exp b)) * x + (p * Real.sqrt b / (1 - p)) * x by ring]
    have hce_x := mul_le_mul_of_nonneg_right hpb.2.1.le hx_pos.le
    linarith only [hce_x, hquart, hsum_lin, hx_pos]
  refine ⟨hnum_ge, ?_⟩
  have hp2_x2 : p ^ 2 ≤ 15 * x ^ 2 := by
    have hwx : b * (1 - p) ^ 2 * p ^ 2 ≤ x ^ 2 := by
      calc b * (1 - p) ^ 2 * p ^ 2 ≤ w ^ 2 * (1 - p) ^ 2 * p ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbw2 (sq_nonneg _)) (sq_nonneg _)
        _ = x ^ 2 := by dsimp only [x]; ring
    have hc : (1 / 15 : ℝ) ≤ b * (1 - p) ^ 2 := by
      have h1p2 : (25 / 36 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith only [hp_lt6, hp_pos]
      have hm := mul_le_mul hb_lo h1p2 (by norm_num) hb_pos.le
      linarith only [hm]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg p)
    linarith only [hm, hwx]
  have h1D : (1 / 320 : ℝ) * min b 1 ≤ (1 / 12 : ℝ) * x / D := by
    by_cases hx_small : x ≤ 1 / Real.sqrt (N : ℝ)
    · have hD_ub : D ≤ 18 / (N : ℝ) := by
        have hx2 : x ^ 2 ≤ 1 / (N : ℝ) := by
          have := pow_le_pow_left₀ hx_pos.le hx_small 2
          rwa [div_pow, one_pow, Real.sq_sqrt hN_pos.le] at this
        have hsum : (101 / 100 : ℝ) / (N : ℝ) + 16 / (N : ℝ) ≤ 18 / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        dsimp only [D, grokD]
        linarith only [hlam_sum, hp2_x2, hx2, hsum,
          show (16 : ℝ) * (1 / (N : ℝ)) = 16 / (N : ℝ) by ring]
      have hx_lb : (25 / 36 : ℝ) * b / (N : ℝ) ≤ x := by
        dsimp only [x]
        have h1p_nn : 0 ≤ 1 - p := by linarith only [hp_lt6]
        have h1p2 : (25 / 36 : ℝ) ≤ (1 - p) ^ 2 := by nlinarith only [hp_lt6, hp_pos]
        calc (25 / 36 : ℝ) * b / (N : ℝ)
            ≤ (1 - p) ^ 2 * (Real.sqrt b * Real.exp b) / (N : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul h1p2 (self_le_sqrt_mul_exp hb_pos.le) hb_pos.le (sq_nonneg _)) hN_pos.le
          _ = Real.sqrt b * ((1 - p) * Real.exp b / (N : ℝ)) * (1 - p) := by ring
          _ ≤ w * p * (1 - p) := mul_le_mul_of_nonneg_right
              (mul_le_mul hw_lo hp_exp_lb
                (div_nonneg (mul_nonneg h1p_nn (Real.exp_pos b).le) hN_pos.le) hw_nn) h1p_nn
      calc (1 / 320 : ℝ) * min b 1 ≤ (1 / 320 : ℝ) * b :=
            mul_le_mul_of_nonneg_left (min_le_left b 1) (by norm_num)
        _ ≤ (1 / 12 : ℝ) * ((25 / 36 : ℝ) * b / (N : ℝ)) / (18 / (N : ℝ)) := by
            field_simp [hN_pos.ne']; linarith only [hb_pos]
        _ ≤ (1 / 12 : ℝ) * x / D :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx_lb (by norm_num)) hD_pos hD_ub
    · push_neg at hx_small
      have hx2_gt : 1 / (N : ℝ) < x ^ 2 := by
        have := pow_lt_pow_left₀ hx_small (by positivity) (by norm_num : 2 ≠ 0)
        rwa [div_pow, one_pow, Real.sq_sqrt hN_pos.le] at this
      have hD_ub : D ≤ 18 * x ^ 2 := by
        have h101 : (101 / 100 : ℝ) / (N : ℝ) ≤ 2 * (1 / (N : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        dsimp only [D, grokD]
        linarith only [hlam_sum, h101, hx2_gt, hp2_x2]
      calc (1 / 320 : ℝ) * min b 1 ≤ (1 / 320 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_right b 1) (by norm_num)
        _ ≤ (1 / 12 : ℝ) / (18 * x) := by
            rw [mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hx_le1]
        _ = (1 / 12 : ℝ) * x / (18 * x ^ 2) := by field_simp [hx_pos.ne']
        _ ≤ (1 / 12 : ℝ) * x / D := div_le_div_of_nonneg_left (by positivity) hD_pos hD_ub
  exact le_trans h1D (div_le_div_of_nonneg_right hnum_ge hD_pos.le)

/-- Universal Phase-3 lower bound on `Δw` at `w ≈ √b_tgt` for ALL `p ∈ [p_tgt, 1/2]`, `b ≥ b_tgt`. -/
lemma w_drift_pos_at_sqrt_btgt {N : ℕ} (hN : 65536 ≤ N) {lam b p w : ℝ}
    (hlam0 : 0 < lam) (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100)
    (hb_ge : grokBtgt N ≤ b) (hp_lo : grokPtgt N ≤ p) (hp_hi : p ≤ 1 / 2)
    (hw_lo : Real.sqrt (grokBtgt N) ≤ w)
    (hw_hi : w ≤ Real.sqrt (grokBtgt N) / (1 - (1 / 4 : ℝ) * lam))
    (hwp : w * p ≤ 1) :
    lam * w < p * (grokCe N * grokEst N lam b p w) := by
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hbt_gt4 : (4 : ℝ) < grokBtgt N := hpb.2.2.2.2.2.1
  have hbt_half : Real.log (N : ℝ) / 2 < grokBtgt N := hpb.2.2.2.2.2.2.1
  have hsqrt_bt_gt2 : (2 : ℝ) < Real.sqrt (grokBtgt N) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hw_pos : 0 < w := by linarith
  have hp_pos : 0 < p := lt_of_lt_of_le hpb.2.2.2.1 hp_lo
  have hlam_1000 : lam ≤ 1 / (1000 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hw2_ub : w ^ 2 ≤ (1 + 1 / (1000 * (N : ℝ))) * grokBtgt N := by
    have hsq := pow_le_pow_left₀ hw_pos.le hw_hi 2
    rw [div_pow, Real.sq_sqrt (by linarith)] at hsq
    have hden_pos : 0 < 1 - (1 / 4 : ℝ) * lam := by
      have : lam ≤ 1 / 1000 := le_trans hlam_1000 (one_div_le_one_div_of_le (by norm_num) (by linarith))
      linarith
    have hfrac : 1 / (1 - (1 / 4 : ℝ) * lam) ^ 2 ≤ 1 + 1 / (1000 * (N : ℝ)) := by
      rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
      have hlam_sq : 0 ≤ lam ^ 2 / 16 * (1 + 1 / (1000 * (N : ℝ))) := by positivity
      have hlin : lam / 2 + lam / (2000 * (N : ℝ)) ≤ 1 / (1000 * (N : ℝ)) := by
        have h1 : lam / (2000 * (N : ℝ)) ≤ lam / 2 :=
          div_le_div_of_nonneg_left hlam0.le (by norm_num) (by linarith)
        have h2 : lam ≤ 1 / (1000 * (N : ℝ)) := hlam_1000
        linarith only [h1, h2]
      have hid : (1 - (1 / 4 : ℝ) * lam) ^ 2 * (1 + 1 / (1000 * (N : ℝ))) =
          1 + (1 / (1000 * (N : ℝ)) - (lam / 2 + lam / (2000 * (N : ℝ)))) +
          lam ^ 2 / 16 * (1 + 1 / (1000 * (N : ℝ))) := by ring
      linarith only [hid, hlin, hlam_sq]
    calc w ^ 2 ≤ grokBtgt N * (1 / (1 - (1 / 4 : ℝ) * lam) ^ 2) := by
          linarith [show grokBtgt N / (1 - 1 / 4 * lam) ^ 2 = grokBtgt N * (1 / (1 - 1 / 4 * lam) ^ 2) by ring]
      _ ≤ (1 + 1 / (1000 * (N : ℝ))) * grokBtgt N := by nlinarith
  set D := grokD N lam p w
  have hD_pos : 0 < D := by dsimp only [D, grokD]; positivity
  have hce_sub : p / 2 ≤ grokCe N - (1 - p) := by
    unfold grokCe
    have h1 : 1 / (4 * (1 + Real.log (N : ℝ))) ≤ grokPtgt N / 2 := by
      rw [show grokPtgt N / 2 = 1 / (4 * Real.sqrt (Real.log (N : ℝ))) by unfold grokPtgt; ring]
      apply one_div_le_one_div_of_le (by positivity)
      have : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
        nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ))]
      linarith
    linarith
  have hgap_b : (p / 4) * grokBtgt N ≤ grokCe N * b - (1 - p) * w ^ 2 := by
    have h1p_nn : 0 ≤ 1 - p := by linarith
    have h1 : (1 - p) * w ^ 2 ≤ (1 - p) * grokBtgt N + 1 / (1000 * (N : ℝ)) * grokBtgt N := by
      have hm := mul_le_mul_of_nonneg_left hw2_ub h1p_nn
      have hp_drop : (1 - p) * (1 / (1000 * (N : ℝ)) * grokBtgt N) ≤ 1 / (1000 * (N : ℝ)) * grokBtgt N := by
        nlinarith [show 0 ≤ 1 / (1000 * (N : ℝ)) * grokBtgt N by positivity]
      linarith
    have h2 : grokCe N * grokBtgt N ≤ grokCe N * b :=
      mul_le_mul_of_nonneg_left hb_ge (by linarith [hpb.2.1])
    have h3 : 1 / (1000 * (N : ℝ)) ≤ p / 4 := by
      have hpt_lb : 1 / (2 * Real.log (N : ℝ)) ≤ grokPtgt N := by
        unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ))]
      have hN_lb : 1 / (1000 * (N : ℝ)) ≤ 1 / (8 * Real.log (N : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [log_sq_le_N hN])
      have h4 : 1 / (8 * Real.log (N : ℝ)) = (1 / (2 * Real.log (N : ℝ))) / 4 := by ring
      linarith only [hpt_lb, hN_lb, hp_lo, h4]
    nlinarith [hce_sub, h1, h2, h3, hbt_gt4]
  -- Keep the full `√(grokBtgt N)` factor!
  have hpos_term : (1 / 8 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) ≤
      w * p ^ 2 * (1 - p) * (grokCe N * b - (1 - p) * w ^ 2) := by
    have hbt_nn : 0 ≤ grokBtgt N := by linarith
    have h1p_nn : 0 ≤ 1 - p := by linarith
    calc (1 / 8 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N)
        = Real.sqrt (grokBtgt N) * p ^ 2 * (1 / 2) * ((p / 4) * grokBtgt N) := by ring
      _ ≤ w * p ^ 2 * (1 - p) * (grokCe N * b - (1 - p) * w ^ 2) := by
          apply mul_le_mul _ hgap_b (by positivity) (mul_nonneg (mul_nonneg hw_pos.le (sq_nonneg p)) h1p_nn)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hw_lo (sq_nonneg p)) (by linarith)
            (by norm_num) (mul_nonneg hw_pos.le (sq_nonneg p))
  have hneg1 : p * (1 - grokCe N) ≤ (7 / 64 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) := by
    rw [show 1 - grokCe N = 1 / (4 * (1 + Real.log (N : ℝ))) by unfold grokCe; ring]
    have hp2L : (1 / 4 : ℝ) ≤ p ^ 2 * Real.log (N : ℝ) := by
      have h1 := pow_le_pow_left₀ hpb.2.2.2.1.le hp_lo 2
      have h2 : grokPtgt N ^ 2 = 1 / (4 * Real.log (N : ℝ)) := by
        unfold grokPtgt; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_right h1 hL_pos.le
      linarith [show 1 / (4 * Real.log (N : ℝ)) * Real.log (N : ℝ) = 1 / 4 by field_simp [hL_pos.ne']]
    have hcoeff : 1 / (4 * (1 + Real.log (N : ℝ))) ≤
        (7 / 64 : ℝ) * p ^ 2 * grokBtgt N * Real.sqrt (grokBtgt N) := by
      have h1 : 1 / (4 * (1 + Real.log (N : ℝ))) ≤ 7 / 256 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : (7 / 256 : ℝ) ≤ (7 / 64 : ℝ) * p ^ 2 * grokBtgt N * Real.sqrt (grokBtgt N) := by
        calc (7 / 256 : ℝ) = (7 / 64 : ℝ) * (1 / 4) * (1 / 2) * 2 := by ring
          _ ≤ (7 / 64 : ℝ) * (p ^ 2 * Real.log (N : ℝ)) * (1 / 2) * Real.sqrt (grokBtgt N) := by
              apply mul_le_mul _ hsqrt_bt_gt2.le (by norm_num) (by positivity)
              nlinarith
          _ = (7 / 64 : ℝ) * p ^ 2 * (Real.log (N : ℝ) / 2) * Real.sqrt (grokBtgt N) := by ring
          _ ≤ (7 / 64 : ℝ) * p ^ 2 * grokBtgt N * Real.sqrt (grokBtgt N) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              nlinarith [sq_nonneg p]
      linarith
    calc p * (1 / (4 * (1 + Real.log (N : ℝ))))
        ≤ p * ((7 / 64 : ℝ) * p ^ 2 * grokBtgt N * Real.sqrt (grokBtgt N)) :=
          mul_le_mul_of_nonneg_left hcoeff hp_pos.le
      _ = (7 / 64 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) := by ring
  have hneg2 : w * (lam + 1 / (N : ℝ)) <
      (1 / 64 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) := by
    have hw_ub : w ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      have h1 : w * grokPtgt N ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hp_lo hw_pos.le) hwp
      unfold grokPtgt at h1
      rw [mul_one_div, div_le_one (by positivity)] at h1
      exact h1
    have hlam_s : lam + 1 / (N : ℝ) ≤ (101 / 100 : ℝ) / (N : ℝ) := by
      rw [show (101 / 100 : ℝ) / (N : ℝ) = (1 / 100) / (N : ℝ) + 1 / (N : ℝ) by ring]
      linarith [show lam ≤ (1 / 100) / (N : ℝ) by rw [le_div_iff₀ hN_pos]; nlinarith]
    have hp3_lb : 1 / (8 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤ p ^ 3 := by
      have h1 := pow_le_pow_left₀ hpb.2.2.2.1.le hp_lo 3
      have h2 : grokPtgt N ^ 3 = 1 / (8 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
        unfold grokPtgt; rw [div_pow, one_pow, mul_pow, pow_succ (Real.sqrt _), Real.sq_sqrt hL_pos.le]; ring
      linarith
    have hlhs : w * (lam + 1 / (N : ℝ)) ≤ 3 * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) := by
      calc w * (lam + 1 / (N : ℝ))
          ≤ (2 * Real.sqrt (Real.log (N : ℝ))) * ((101 / 100 : ℝ) / (N : ℝ)) :=
            mul_le_mul hw_ub hlam_s (by positivity) (by positivity)
        _ ≤ 3 * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) := by
            rw [show 2 * Real.sqrt (Real.log (N : ℝ)) * (101 / 100 / (N : ℝ)) =
              (202 / 100) * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) by ring]
            exact div_le_div_of_nonneg_right (by nlinarith) hN_pos.le
    have hrhs : 1 / (64 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤
        (1 / 64 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) := by
      calc 1 / (64 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)))
          = (1 / 64 : ℝ) * (1 / (8 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)))) * 4 * 2 := by ring
        _ ≤ (1 / 64 : ℝ) * p ^ 3 * grokBtgt N * Real.sqrt (grokBtgt N) := by
            apply mul_le_mul _ hsqrt_bt_gt2.le (by norm_num) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hp3_lb (by norm_num)) hbt_gt4.le (by norm_num) (by positivity)
    have hmid : 3 * Real.sqrt (Real.log (N : ℝ)) / (N : ℝ) <
        1 / (64 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
      rw [div_lt_div_iff₀ hN_pos (by positivity)]
      have hsq := Real.mul_self_sqrt hL_pos.le
      have h4 := log_add_5_pow4_le hN
      have : 192 * Real.log (N : ℝ) ^ 2 < (N : ℝ) := by nlinarith
      nlinarith
    linarith
  unfold grokEst
  rw [show p * (grokCe N * (lam * (1 + w * p * (1 - p) * b) / D)) =
    lam * (grokCe N * p * (1 + w * p * (1 - p) * b)) / D by ring, lt_div_iff₀ hD_pos, mul_assoc]
  have hmain : w * D < grokCe N * p * (1 + w * p * (1 - p) * b) := by
    have hdiff : grokCe N * p * (1 + w * p * (1 - p) * b) - w * D =
        p * (grokCe N - w * p) +
        w * p ^ 2 * (1 - p) * (grokCe N * b - (1 - p) * w ^ 2) -
        w * (lam + 1 / (N : ℝ)) := by dsimp only [D, grokD]; ring
    linarith [hdiff, show -(p * (1 - grokCe N)) ≤ p * (grokCe N - w * p) by nlinarith,
      hpos_term, hneg1, hneg2]
  exact mul_lt_mul_of_pos_left hmain hlam0

/-- Pure algebraic rational difference identity for `grokEst`. -/
private lemma est_rat_identity
    {lam b b' p p' x x' D D' : ℝ}
    (hD : D ≠ 0) (hD' : D' ≠ 0)
    (hD_eq : D' = D + (p' ^ 2 - p ^ 2) + (x' ^ 2 - x ^ 2)) :
    lam * (1 + x' * b') / D' - lam * (1 + x * b) / D =
      lam * (x * (b' - b) * D + (x' - x) * (b' * D - (x + x') * (1 + x * b)) -
        (p' ^ 2 - p ^ 2) * (1 + x * b)) / (D' * D) := by
  field_simp [hD, hD']
  rw [hD_eq]; ring

set_option maxHeartbeats 4000000 in
/-- Key 1-step preservation of `grokCe N * grokEst ≤ e` (unified for Phase 2 and Phase 3!). -/
private lemma est_lower_step_scalar
    {N : ℕ} (hN : 65536 ≤ N) {η lam b w m p p' e b' w' m' : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000)
    (hb_pos : 0 < b) (hb_hi : b ≤ Real.log (N : ℝ) + 4)
    (hw_pos : 0 < w) (hw_hi : w ≤ 2 * Real.sqrt (Real.log (N : ℝ)))
    (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hp_eq : p = attnProb N b) (hp'_eq : p' = attnProb N b')
    (hp_half : p ≤ 1 / 2) (hp'_half : p' ≤ 1 / 2)
    (hwp : w * p ≤ 1) (hce_e : grokCe N * grokEst N lam b p w ≤ e)
    (hcase : (b ≤ b' ∧ b' ≤ 2 * b ∧
        b' * (lam + 1 / (N : ℝ) + p ^ 2) ≤ w * p * (1 - p)) ∨
        grokPtgt N ≤ p)
    (he : e = 1 - w * p - m)
    (hb' : b' = (1 - η * lam) * b + η * w * p * (1 - p) * e)
    (hw' : w' = (1 - η * lam) * w + η * p * e)
    (hm' : m' = (1 - η * lam) * m + (η / (N : ℝ)) * e) :
    grokCe N * grokEst N lam b' p' w' ≤ 1 - w' * p' - m' := by
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  have hlam2 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100 := by
    have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hce_lo : (97 / 100 : ℝ) < grokCe N := hpb.2.1
  have hce_hi : grokCe N < 1 := hpb.2.2.1
  have hlamN_L2 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ≤ 1 / (100 * (1 + Real.log (N : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlamN : lam * (N : ℝ) ≤ 1 / (100 * (1 + Real.log (N : ℝ))) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlam1 : lam ≤ 1 / 100 := by
    calc lam ≤ lam * (N : ℝ) := le_mul_of_one_le_right hlam0.le (by linarith)
      _ ≤ 1 / (100 * (1 + Real.log (N : ℝ))) := hlamN
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h1ηlam_pos : 0 < 1 - η * lam := by nlinarith [hlam1, hη1, hlam0, hη0]
  have hp_pos : 0 < p := hp_eq ▸ attnProb_pos hN2 b
  have hp'_pos : 0 < p' := hp'_eq ▸ attnProb_pos hN2 b'
  have hsb_le_L : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ))]
  set x := w * p * (1 - p)
  set x' := w' * p' * (1 - p')
  set D := grokD N lam p w
  set D' := grokD N lam p' w'
  set NE := 1 + x * b
  set NE' := 1 + x' * b'
  set Est := grokEst N lam b p w
  set Est' := grokEst N lam b' p' w'
  have hx_nn : 0 ≤ x := mul_nonneg (mul_nonneg hw_pos.le hp_pos.le) (by linarith)
  have hx_le1 : x ≤ 1 := by dsimp only [x]; nlinarith
  have hx'_nn : 0 ≤ x' := by
    dsimp only [x']
    have hw'_nn : 0 ≤ w' := by
      rw [hw']; exact add_nonneg (mul_nonneg h1ηlam_pos.le hw_pos.le) (mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0)
    exact mul_nonneg (mul_nonneg hw'_nn hp'_pos.le) (by linarith)
  have hD_pos : 0 < D := by dsimp only [D, grokD]; positivity
  have hD'_pos : 0 < D' := by dsimp only [D', grokD]; positivity
  have hD_ge_N : 1 / (N : ℝ) ≤ D := by dsimp only [D, grokD]; linarith [sq_nonneg p, sq_nonneg x]
  have hD'_ge_N : 1 / (N : ℝ) ≤ D' := by dsimp only [D', grokD]; linarith [sq_nonneg p', sq_nonneg x']
  have hNE_ge1 : 1 ≤ NE := by dsimp only [NE]; nlinarith
  have hηD_le : η * D ≤ 1 / 2 := by
    have : D ≤ 1.3 := by
      dsimp only [D, grokD]
      have : lam ≤ 1 / 100 := hlam1
      have : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith
    nlinarith
  have hw'_nn : 0 ≤ w' := by
    rw [hw']; exact add_nonneg (mul_nonneg h1ηlam_pos.le hw_pos.le) (mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0)
  have hdb_abs : |b' - b| ≤ η * (x * e + lam * b) := by
    rw [show b' - b = η * (x * e - lam * b) by rw [hb']; ring, abs_mul, abs_of_pos hη0]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])) hη0.le
  have hdw_abs : |w' - w| ≤ η * (p * e + lam * w) := by
    rw [show w' - w = η * (p * e - lam * w) by rw [hw']; ring, abs_mul, abs_of_pos hη0]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])) hη0.le
  have hdp_abs : |p' - p| ≤ (1 / 4 : ℝ) * |b' - b| := by
    rw [hp_eq, hp'_eq]; exact attnProb_sub_abs_le hN2 b b'
  have hdb_step_half : |b' - b| ≤ 1 / 2 := by
    have hlb : lam * b ≤ 1 / 100 := by
      calc lam * b ≤ lam * (Real.log (N : ℝ) + 4) := mul_le_mul_of_nonneg_left hb_hi hlam0.le
        _ ≤ lam * (1 + Real.log (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [hL]) hlam0.le
        _ ≤ lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlam0.le (by linarith : (1 : ℝ) ≤ (N : ℝ)))
              (sq_nonneg (1 + Real.log (N : ℝ)))
            exact this
        _ ≤ 1 / 100 := hlam2
    have hxe : x * e ≤ 1 := by
      have := mul_le_mul hx_le1 he1 he0 zero_le_one; linarith
    have hmul := mul_le_mul hη1 (by linarith only [hxe, hlb] : x * e + lam * b ≤ 101 / 100)
      (by linarith only [mul_nonneg hx_nn he0, mul_nonneg hlam0.le hb_pos.le]) (by norm_num)
    linarith only [hdb_abs, hmul]
  set Rp := p' - p - p * (1 - p) * (b' - b)
  have hRp_bd : |Rp| ≤ p * (b' - b) ^ 2 := by
    dsimp only [Rp]; rw [hp_eq, hp'_eq]; exact attnProb_taylor2_p_bound hN2 hdb_step_half
  have he_id : (1 - w' * p' - m') - grokCe N * Est' =
      (1 - η * D) * (e - grokCe N * Est) +
      η * lam * NE / (4 * (1 + Real.log (N : ℝ))) -
      ((w' - w) * (p' - p) + w * Rp + grokCe N * (Est' - Est)) := by
    have hDE : D * Est = lam * NE := by
      dsimp only [Est, grokEst, D, NE, x]
      exact mul_div_cancel₀ _ hD_pos.ne'
    have hlin : 1 - w' * p' - m' =
        (1 - η * D) * e + η * lam * NE - (w' - w) * (p' - p) - w * Rp := by
      have hm_eq : m = 1 - w * p - e := by linarith only [he]
      dsimp only [Rp, D, grokD, NE, x]; rw [hb', hw', hm', hm_eq]; ring
    have h1ce : (1 - grokCe N) * η * lam * NE = η * lam * NE / (4 * (1 + Real.log (N : ℝ))) := by
      unfold grokCe; ring
    have hDE' : (1 - η * D) * (grokCe N * Est) = grokCe N * Est - grokCe N * η * (lam * NE) := by
      calc (1 - η * D) * (grokCe N * Est) = grokCe N * Est - grokCe N * η * (D * Est) := by ring
        _ = grokCe N * Est - grokCe N * η * (lam * NE) := by rw [hDE]
    have hdist : (1 - η * D) * (e - grokCe N * Est) =
        (1 - η * D) * e - (1 - η * D) * (grokCe N * Est) := by ring
    have h1ce' : η * lam * NE - grokCe N * η * (lam * NE) = (1 - grokCe N) * η * lam * NE := by ring
    linarith only [hlin, hDE', hdist, h1ce, h1ce']
  have hpow4 := log_add_5_pow4_le hN
  have hlam_p4 : lam * (Real.log (N : ℝ) + 5) ^ 4 ≤ 3 / (100 * (1 + Real.log (N : ℝ)) ^ 2) := by
    calc lam * (Real.log (N : ℝ) + 5) ^ 4 ≤ lam * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow4 hlam0.le
      _ = 3 * (lam * (N : ℝ)) := by ring
      _ ≤ 3 / (100 * (1 + Real.log (N : ℝ)) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hlam2,
            show 3 * (lam * (N : ℝ)) * (100 * (1 + Real.log (N : ℝ)) ^ 2) =
              300 * (lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) by ring]
  have hEst_rat : Est' - Est =
      lam * (x * (b' - b) * D + (x' - x) * (b' * D - (x + x') * NE) - (p' ^ 2 - p ^ 2) * NE) /
      (D' * D) :=
    est_rat_identity hD_pos.ne' hD'_pos.ne' (by dsimp only [D, D', grokD, x, x']; ring)
  -- Split into `hcase`: Phase 2 (exact sign cancellation!) vs Phase 3 (`D ≥ 1/(4 L)`!).
  rcases hcase with ⟨hbb', hb'_ub, hdb_cond⟩ | hp_ge
  · -- === PHASE 2 BRANCH (`b ≤ b' ≤ 2 b`, `p ≤ p' ≤ 1/2`) ===
    have hp_le_p' : p ≤ p' := hp_eq ▸ hp'_eq ▸ attnProb_mono hN2 hbb'
    have hpp' : p * (1 - p) ≤ p' * (1 - p') := by nlinarith only [hp_le_p', hp'_half]
    have hx'_ge : (1 - η * lam) * x ≤ x' := by
      have hw'_ge : (1 - η * lam) * w ≤ w' := by
        rw [hw']; linarith only [mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0]
      calc (1 - η * lam) * x = ((1 - η * lam) * w) * (p * (1 - p)) := by dsimp only [x]; ring
        _ ≤ w' * (p' * (1 - p')) := mul_le_mul hw'_ge hpp' (mul_nonneg hp_pos.le (by linarith only [hp_half])) hw'_nn
        _ = x' := by dsimp only [x']; ring
    have hb'_db : b' - b ≤ η * x * e := by
      have heq : b' - b = η * x * e - η * lam * b := by rw [hb']; dsimp only [x]; ring
      linarith only [heq, mul_nonneg (mul_nonneg hη0.le hlam0.le) hb_pos.le]
    -- Zero `λ` terms in the 2nd-order step error `(w' - w)(p' - p) + w Rp`, with `w * p ≤ 1` cancelling `w`!
    have hquad_p2 : (w' - w) * (p' - p) + w * Rp ≤
        η ^ 2 * ((1 / 4 : ℝ) * p * x + x ^ 2) * e ^ 2 := by
      have h1 : (w' - w) * (p' - p) ≤ (1 / 4 : ℝ) * η ^ 2 * p * x * e ^ 2 := by
        have hdw_le : w' - w ≤ η * p * e := by
          have heq : w' - w = η * p * e - η * lam * w := by rw [hw']; ring
          linarith only [heq, mul_nonneg (mul_nonneg hη0.le hlam0.le) hw_pos.le]
        have hdp_le : p' - p ≤ (1 / 4 : ℝ) * (η * x * e) := by
          have := hdp_abs
          rw [abs_of_nonneg (by linarith only [hp_le_p']), abs_of_nonneg (by linarith only [hbb'])] at this
          have hm := mul_le_mul_of_nonneg_left hb'_db (by norm_num : (0 : ℝ) ≤ 1 / 4)
          linarith only [this, hm]
        have hm := mul_le_mul hdw_le hdp_le (by linarith only [hp_le_p']) (by positivity)
        linarith only [hm,
          show (η * p * e) * ((1 / 4 : ℝ) * (η * x * e)) = (1 / 4 : ℝ) * η ^ 2 * p * x * e ^ 2 by ring]
      have h2 : w * Rp ≤ η ^ 2 * x ^ 2 * e ^ 2 := by
        have hRp := (abs_le.mp hRp_bd).2
        have hsq : (b' - b) ^ 2 ≤ (η * x * e) ^ 2 := pow_le_pow_left₀ (by linarith only [hbb']) hb'_db 2
        have hwpRp : w * Rp ≤ (w * p) * (b' - b) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hRp hw_pos.le
          linarith only [hm, show w * (p * (b' - b) ^ 2) = (w * p) * (b' - b) ^ 2 by ring]
        have hm := mul_le_mul hwp hsq (sq_nonneg _) zero_le_one
        linarith only [hwpRp, hm, show (η * x * e) ^ 2 = η ^ 2 * x ^ 2 * e ^ 2 by ring]
      linarith only [h1, h2,
        show η ^ 2 * ((1 / 4 : ℝ) * p * x + x ^ 2) * e ^ 2 =
          (1 / 4 : ℝ) * η ^ 2 * p * x * e ^ 2 + η ^ 2 * x ^ 2 * e ^ 2 by ring]
    have hld_bound : 2 * (lam / D') ≤ 1 / (25 * (1 + Real.log (N : ℝ))) := by
      have hld : lam / D' ≤ lam * (N : ℝ) := by
        rw [div_le_iff₀ hD'_pos]
        calc lam = (lam * (N : ℝ)) * (1 / (N : ℝ)) := by field_simp [hN_pos.ne']
          _ ≤ (lam * (N : ℝ)) * D' := mul_le_mul_of_nonneg_left hD'_ge_N (by positivity)
      have h1 : lam * (N : ℝ) ≤ 1 / (100 * (1 + Real.log (N : ℝ)) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [hlam2,
          show lam * (N : ℝ) * (100 * (1 + Real.log (N : ℝ)) ^ 2) =
            100 * (lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) by ring]
      have h2 : 1 / (100 * (1 + Real.log (N : ℝ)) ^ 2) ≤ 1 / (50 * (1 + Real.log (N : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [hL])
      linarith only [hld, h1, h2,
        show 2 * (1 / (50 * (1 + Real.log (N : ℝ)))) = 1 / (25 * (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring]
    -- Exact cancellation bound on `Est' - Est`!
    have hEst_p2 : Est' - Est ≤
        lam * x * (η * x * e) / D' + η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
      have hp2_nn : 0 ≤ (p' ^ 2 - p ^ 2) * NE :=
        mul_nonneg (by nlinarith only [hp_pos, hp_le_p']) (by linarith only [hNE_ge1])
      have hterm1 : lam * (x * (b' - b) * D) / (D' * D) ≤ lam * x * (η * x * e) / D' := by
        have hrew : lam * (x * (b' - b) * D) / (D' * D) = lam * x * (b' - b) / D' := by
          rw [show lam * (x * (b' - b) * D) = lam * x * (b' - b) * D by ring, mul_div_mul_right _ _ hD_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb'_db (by positivity)) hD'_pos.le
      have hterm2 : lam * ((x' - x) * (b' * D - (x + x') * NE)) / (D' * D) ≤
          η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
        by_cases hxx' : x ≤ x'
        · have hneg : b' * D - (x + x') * NE ≤ 0 := by
            have h2 : D = lam + 1 / (N : ℝ) + p ^ 2 + x ^ 2 := by dsimp only [D, grokD, x]
            have hbx2 : x ^ 2 * b' ≤ (x + x') * (x * b) := by
              have ha := mul_le_mul_of_nonneg_left hb'_ub (sq_nonneg x)
              have hb := mul_le_mul_of_nonneg_right (by linarith only [hxx'] : 2 * x ≤ x + x') (mul_nonneg hx_nn hb_pos.le)
              linarith only [ha, hb,
                show x ^ 2 * (2 * b) = (2 * x) * (x * b) by ring,
                show (x + x') * (x * b) = (x + x') * (x * b) by rfl]
            rw [h2]; dsimp only [NE]
            linarith only [hdb_cond, hbx2, hx_nn, hxx',
              show b' * (lam + 1 / (N : ℝ) + p ^ 2 + x ^ 2) = b' * (lam + 1 / (N : ℝ) + p ^ 2) + x ^ 2 * b' by ring,
              show (x + x') * (1 + x * b) = x + x' + (x + x') * (x * b) by ring]
          exact le_trans (div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hlam0.le (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hxx']) hneg))
            (by positivity)) (by positivity)
        · push_neg at hxx'
          have hbd : (x' - x) * (b' * D - (x + x') * NE) ≤ 2 * η * lam * D * NE := by
            have hx2D : x ^ 2 ≤ D := by dsimp only [D, grokD, x]; linarith only [sq_nonneg p, hlam0, one_div_pos.mpr hN_pos]
            by_cases hneg : b' * D ≤ (x + x') * NE
            · have hx_sub : x - x' ≤ η * lam * x := by linarith only [hx'_ge]
              have hbrack : (x + x') * NE - b' * D ≤ 2 * x * NE := by
                have h1 : 0 ≤ b' * D := mul_nonneg (by linarith only [hb_pos, hbb']) hD_pos.le
                have h2 : (x + x') * NE ≤ (2 * x) * NE :=
                  mul_le_mul_of_nonneg_right (by linarith only [hxx']) (by linarith only [hNE_ge1])
                linarith only [h1, h2]
              calc (x' - x) * (b' * D - (x + x') * NE)
                  = (x - x') * ((x + x') * NE - b' * D) := by ring
                _ ≤ (η * lam * x) * (2 * x * NE) :=
                    mul_le_mul hx_sub hbrack (by linarith only [hneg]) (by positivity)
                _ = 2 * η * lam * x ^ 2 * NE := by ring
                _ ≤ 2 * η * lam * D * NE := by
                    have hmul := mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hx2D (by positivity : 0 ≤ 2 * η * lam))
                      (by linarith only [hNE_ge1] : 0 ≤ NE)
                    linarith only [hmul]
            · push_neg at hneg
              exact le_trans
                (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hxx']) (by linarith only [hneg]))
                (by positivity)
          calc lam * ((x' - x) * (b' * D - (x + x') * NE)) / (D' * D)
              ≤ lam * (2 * η * lam * D * NE) / (D' * D) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd hlam0.le) (by positivity)
            _ = 2 * (lam / D') * (η * lam * NE) := by field_simp [hD_pos.ne', hD'_pos.ne']
            _ ≤ η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
                rw [show η * lam * NE / (25 * (1 + Real.log (N : ℝ))) =
                  (1 / (25 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) by ring]
                exact mul_le_mul_of_nonneg_right hld_bound (by positivity)
      rw [hEst_rat, show lam * (x * (b' - b) * D + (x' - x) * (b' * D - (x + x') * NE) - (p' ^ 2 - p ^ 2) * NE) / (D' * D) =
        lam * (x * (b' - b) * D) / (D' * D) + lam * ((x' - x) * (b' * D - (x + x') * NE)) / (D' * D) -
        lam * ((p' ^ 2 - p ^ 2) * NE) / (D' * D) by ring]
      linarith only [hterm1, hterm2, div_nonneg (mul_nonneg hlam0.le hp2_nn) (mul_nonneg hD'_pos.le hD_pos.le)]
    have hx2_D' : x ^ 2 ≤ 2 * D' := by
      have hx'2_D' : x' ^ 2 ≤ D' := by dsimp only [D', grokD, x']; linarith only [sq_nonneg p', hlam0, one_div_pos.mpr hN_pos]
      have h9 : (9 / 10 : ℝ) ≤ 1 - η * lam := by
        have hm := mul_le_mul hη1 hlam1 hlam0.le (by norm_num); linarith only [hm]
      have hs1 := pow_le_pow_left₀ (by linarith only [h9, hx_nn] : 0 ≤ (9 / 10 : ℝ) * x)
        (le_trans (mul_le_mul_of_nonneg_right h9 hx_nn) hx'_ge) 2
      linarith only [hs1, hx'2_D', sq_nonneg x, show ((9 / 10 : ℝ) * x) ^ 2 = (81 / 100 : ℝ) * x ^ 2 by ring]
    have hx2_div : lam * x * (η * x * e) / D' ≤ 2 * lam * (η * e) := by
      rw [div_le_iff₀ hD'_pos]
      have hm := mul_le_mul_of_nonneg_left hx2_D' (mul_nonneg (mul_nonneg hη0.le hlam0.le) he0)
      linarith only [hm, show lam * x * (η * x * e) = η * lam * e * x ^ 2 by ring,
        show 2 * lam * (η * e) * D' = η * lam * e * (2 * D') by ring]
    have hEst_nn : 0 ≤ Est := div_nonneg (mul_nonneg hlam0.le (by linarith only [hNE_ge1])) hD_pos.le
    by_cases he_big : 2 * Est ≤ e
    · have h1 : (1 / 4 : ℝ) * e ≤ (1 - η * D) * (e - grokCe N * Est) := by
        have hce_e' : grokCe N * Est ≤ Est := by
          have hm := mul_le_mul_of_nonneg_right hce_hi.le hEst_nn; linarith only [hm]
        have hm := mul_le_mul (by linarith only [hηD_le] : (1 / 2 : ℝ) ≤ 1 - η * D)
          (by linarith only [he_big, hce_e'] : e / 2 ≤ e - grokCe N * Est)
          (by linarith only [he0]) (by linarith only [hηD_le])
        linarith only [hm]
      have h2 : η ^ 2 * ((1 / 4 : ℝ) * p * x + x ^ 2) * e ^ 2 ≤ (1 / 8 : ℝ) * e := by
        have hpx : p * x ≤ 1 / 2 := by
          have hm := mul_le_mul hp_half hx_le1 hx_nn (by norm_num); linarith only [hm]
        have hx2 : x ^ 2 ≤ 1 := by
          have hm := mul_le_mul hx_le1 hx_le1 hx_nn zero_le_one; linarith only [hm]
        have hη2 : η ^ 2 ≤ 1 / 16 := by nlinarith only [hη0, hη1]
        have he2 : e ^ 2 ≤ e := by nlinarith only [he0, he1]
        have hm1 := mul_le_mul hη2 (by linarith only [hpx, hx2] : (1 / 4 : ℝ) * p * x + x ^ 2 ≤ 9 / 8)
          (by positivity) (by norm_num)
        have hm2 := mul_le_mul hm1 he2 (sq_nonneg e) (by norm_num)
        linarith only [hm2, he0]
      have h3 : 2 * lam * (η * e) ≤ (1 / 16 : ℝ) * e := by
        have hm := mul_le_mul hlam1 hη1 hη0.le (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_right hm he0
        linarith only [hm2, he0, show 2 * lam * (η * e) = 2 * (lam * η * e) by ring]
      have hce_Est : grokCe N * (Est' - Est) ≤
          2 * lam * (η * e) + η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
        have hU_nn : 0 ≤ 2 * lam * (η * e) + η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hEst_p2 (add_le_add hx2_div le_rfl))
            (by linarith only [hce_lo]))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hce_hi.le hU_nn)
      have hce_q : (w' - w) * (p' - p) + w * Rp ≤ (1 / 8 : ℝ) * e := le_trans hquad_p2 h2
      have hbud_nn : 0 ≤ η * lam * NE / (1 + Real.log (N : ℝ)) := by positivity
      linarith only [he_id, h1, hce_q, h3, hce_Est, hbud_nn, he0,
        show η * lam * NE / (4 * (1 + Real.log (N : ℝ))) = (1 / 4 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (25 * (1 + Real.log (N : ℝ))) = (1 / 25 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring]
    · push_neg at he_big
      have he_le_lam : e ≤ 2 * lam * NE / D := by
        dsimp only [Est, grokEst] at he_big; linarith only [he_big, show 2 * (lam * NE / D) = 2 * lam * NE / D by ring]
      have h2 : η ^ 2 * ((1 / 4 : ℝ) * p * x + x ^ 2) * e ^ 2 ≤
          η * lam * NE / (20 * (1 + Real.log (N : ℝ))) := by
        have hpx_D : p * x ≤ D / 2 := by
          dsimp only [D, grokD, x]
          nlinarith only [sq_nonneg (p - w * p * (1 - p)), hlam0, one_div_pos.mpr hN_pos]
        have hx2_D : x ^ 2 ≤ D := by dsimp only [D, grokD, x]; linarith only [sq_nonneg p, hlam0, one_div_pos.mpr hN_pos]
        have hbd : ((1 / 4 : ℝ) * p * x + x ^ 2) * e ≤ (9 / 4 : ℝ) * (lam * NE) := by
          calc ((1 / 4 : ℝ) * p * x + x ^ 2) * e
              ≤ ((9 / 8 : ℝ) * D) * (2 * lam * NE / D) :=
                mul_le_mul (by linarith only [hpx_D, hx2_D]) he_le_lam he0 (by positivity)
            _ = (9 / 4 : ℝ) * (lam * NE) := by field_simp [hD_pos.ne']; ring
        have hNE_2L : NE ≤ 2 * (1 + Real.log (N : ℝ)) := by
          have hxb := x_mul_b_le_one_add_log hN2 hb_pos.le hw_pos.le (hp_eq ▸ hwp)
          dsimp only [NE, x]; rw [hp_eq]; linarith only [hxb, hL]
        have he_small : e ≤ 4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
          calc e ≤ 2 * lam * NE / D := he_le_lam
            _ ≤ 2 * lam * NE / (1 / (N : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge_N
            _ = 2 * lam * (N : ℝ) * NE := by field_simp [hN_pos.ne']
            _ ≤ 4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ)) := by
                have hm := mul_le_mul_of_nonneg_left hNE_2L (by positivity : 0 ≤ 2 * lam * (N : ℝ))
                linarith only [hm]
        have hcoef : (9 / 16 : ℝ) * (4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ))) ≤
            1 / (20 * (1 + Real.log (N : ℝ))) := by
          rw [le_div_iff₀ (by linarith only [hL])]
          linarith only [hlam2,
            show (9 / 16 : ℝ) * (4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ))) * (20 * (1 + Real.log (N : ℝ))) =
              45 * (lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) by ring]
        calc η ^ 2 * ((1 / 4 : ℝ) * p * x + x ^ 2) * e ^ 2
            = η * e * (η * (((1 / 4 : ℝ) * p * x + x ^ 2) * e)) := by ring
          _ ≤ η * (4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ))) *
                ((1 / 4 : ℝ) * ((9 / 4 : ℝ) * (lam * NE))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he_small hη0.le)
                (mul_le_mul hη1 hbd (by positivity) (by norm_num))
                (by positivity) (by positivity)
          _ = ((9 / 16 : ℝ) * (4 * lam * (N : ℝ) * (1 + Real.log (N : ℝ)))) * (η * lam * NE) := by ring
          _ ≤ (1 / (20 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = η * lam * NE / (20 * (1 + Real.log (N : ℝ))) := by ring
      have h3 : lam * x * (η * x * e) / D' ≤ η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
        have hx2_D : x ^ 2 ≤ D := by dsimp only [D, grokD, x]; linarith only [sq_nonneg p, hlam0, one_div_pos.mpr hN_pos]
        calc lam * x * (η * x * e) / D'
            = (lam / D') * (η * x ^ 2 * e) := by ring
          _ ≤ (lam / D') * (η * D * (2 * lam * NE / D)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hx2_D hη0.le) he_le_lam he0 (by positivity)
          _ = 2 * (lam / D') * (η * lam * NE) := by field_simp [hD_pos.ne']
          _ ≤ (1 / (25 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) :=
              mul_le_mul_of_nonneg_right hld_bound (by positivity)
          _ = η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by ring
      have hce_Est : grokCe N * (Est' - Est) ≤
          η * lam * NE / (25 * (1 + Real.log (N : ℝ))) + η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by
        have hU_nn : 0 ≤ η * lam * NE / (25 * (1 + Real.log (N : ℝ))) +
            η * lam * NE / (25 * (1 + Real.log (N : ℝ))) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans hEst_p2 (add_le_add h3 le_rfl))
            (by linarith only [hce_lo]))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hce_hi.le hU_nn)
      have hce_nn : 0 ≤ (1 - η * D) * (e - grokCe N * Est) :=
        mul_nonneg (by linarith only [hηD_le]) (by linarith only [hce_e])
      have hce_q : (w' - w) * (p' - p) + w * Rp ≤ η * lam * NE / (20 * (1 + Real.log (N : ℝ))) :=
        le_trans hquad_p2 h2
      have hbud_nn : 0 ≤ η * lam * NE / (1 + Real.log (N : ℝ)) := by positivity
      linarith only [he_id, hce_nn, hce_q, hce_Est, hbud_nn,
        show η * lam * NE / (4 * (1 + Real.log (N : ℝ))) = (1 / 4 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (20 * (1 + Real.log (N : ℝ))) = (1 / 20 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (25 * (1 + Real.log (N : ℝ))) = (1 / 25 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring]
  · -- === PHASE 3 BRANCH (`p ≥ grokPtgt N`, so `D ≥ 1/(4 L)` and `D' ≥ 1/(8 L)`) ===
    have hb_gt4 : (4 : ℝ) < b :=
      lt_of_lt_of_le hpb.2.2.2.2.2.1 ((hpb.2.2.2.2.2.2.2.2.2 b).mp (hp_eq ▸ hp_ge))
    have hb'_pos : 0 < b' := by linarith only [hb_gt4, (abs_le.mp hdb_step_half).1]
    have hD_lo : 1 / (4 * Real.log (N : ℝ)) ≤ D := by
      have hp2 := pow_le_pow_left₀ hpb.2.2.2.1.le hp_ge 2
      have heq : grokPtgt N ^ 2 = 1 / (4 * Real.log (N : ℝ)) := by
        unfold grokPtgt; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
      dsimp only [D, grokD]
      linarith only [hp2, heq, sq_nonneg x, hlam0, hN_pos, one_div_pos.mpr hN_pos]
    have hlam_L5_4 : lam * (Real.log (N : ℝ) + 5) ^ 4 ≤ 3 * lam * (N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hpow4 hlam0.le
      linarith only [hm]
    have hlamN_5 : lam * (N : ℝ) ≤ 1 / 100000 := by
      have h1 : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 4 := by
        have ha : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith only [hL]
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ (1 + Real.log (N : ℝ)) ^ 4 := pow_le_pow_left₀ zero_le_one ha 4
      have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam0.le hN_pos.le)
      linarith only [hm, hlam]
    have hlam_b : lam * b ≤ 1 / 100 := by
      have hb_le : b ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hb_hi, hL]
      have hm1 := mul_le_mul_of_nonneg_left hb_le hlam0.le
      have hm2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ)))
        (sq_nonneg (1 + Real.log (N : ℝ)))
      linarith only [hm1, hm2, hlam2]
    have hlam_w : lam * w ≤ 1 / 100 := by
      have hw_le : w ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hw_hi, hsb_le_L, hL]
      have hm1 := mul_le_mul_of_nonneg_left hw_le hlam0.le
      have hm2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ)))
        (sq_nonneg (1 + Real.log (N : ℝ)))
      linarith only [hm1, hm2, hlam2]
    have hp'_lo : (3 / 4 : ℝ) * p ≤ p' := by
      have h1 : b - b' ≤ η * lam * b := by
        have heq : b - b' = η * lam * b - η * x * e := by rw [hb']; dsimp only [x]; ring
        linarith only [heq, mul_nonneg (mul_nonneg hη0.le hx_nn) he0]
      have h2 : p - p' ≤ (1 / 4 : ℝ) * η * lam * b := by
        by_cases hle : b ≤ b'
        · have hm : p ≤ p' := hp_eq ▸ hp'_eq ▸ attnProb_mono hN2 hle
          linarith only [hm, mul_nonneg (mul_nonneg hη0.le hlam0.le) hb_pos.le]
        · push_neg at hle
          have := hdp_abs
          rw [abs_of_nonpos (by linarith only [hp_eq ▸ hp'_eq ▸ attnProb_mono hN2 hle.le]),
              abs_of_neg (by linarith only [hle])] at this
          linarith only [this, h1]
      have h3 : (1 / 4 : ℝ) * η * lam * b ≤ 1 / (100 * (N : ℝ)) := by
        have hb_le : b ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hb_hi, hL]
        have hlb : lam * b ≤ 1 / (100 * (N : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hm := mul_le_mul_of_nonneg_left hb_le (mul_nonneg hlam0.le hN_pos.le)
          linarith only [hm, hlam2]
        have hm := mul_le_mul_of_nonneg_right (by linarith only [hη1] : (1 / 4 : ℝ) * η ≤ 1)
          (mul_nonneg hlam0.le hb_pos.le)
        linarith only [hm, hlb, show (1 / 4 : ℝ) * η * lam * b = (1 / 4 : ℝ) * η * (lam * b) by ring]
      have h4 : 1 / (100 * (N : ℝ)) ≤ 1 / (8 * Real.log (N : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith only [log_sq_le_N hN, hL])
      have h5 : 1 / (2 * Real.log (N : ℝ)) ≤ grokPtgt N := by
        unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hsb_le_L]
      have h4_eq : 1 / (8 * Real.log (N : ℝ)) = (1 / 4 : ℝ) * (1 / (2 * Real.log (N : ℝ))) := by
        field_simp [hL_pos.ne']; ring
      linarith only [h2, h3, h4, h4_eq, h5, hp_ge]
    have hD'_lo : 1 / (8 * Real.log (N : ℝ)) ≤ D' := by
      have hp'2 := pow_le_pow_left₀ (by linarith only [hp_pos] : 0 ≤ (3 / 4 : ℝ) * p) hp'_lo 2
      have hp2 : 1 / (4 * Real.log (N : ℝ)) ≤ p ^ 2 := by
        have h := pow_le_pow_left₀ hpb.2.2.2.1.le hp_ge 2
        have heq : grokPtgt N ^ 2 = 1 / (4 * Real.log (N : ℝ)) := by
          unfold grokPtgt; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
        linarith only [h, heq]
      have hm := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 9 / 16)
      dsimp only [D', grokD]
      linarith only [hp'2, hm, sq_nonneg x', hlam0, hN_pos, one_div_pos.mpr hN_pos,
        show ((3 / 4 : ℝ) * p) ^ 2 = (9 / 16 : ℝ) * p ^ 2 by ring,
        show (9 / 16 : ℝ) * (1 / (4 * Real.log (N : ℝ))) = (9 / 8 : ℝ) * (1 / (8 * Real.log (N : ℝ))) by ring,
        show (0 : ℝ) ≤ 1 / (8 * Real.log (N : ℝ)) by positivity]
    have hD'_canc : lam / D' ≤ 8 * Real.log (N : ℝ) * lam := by
      rw [div_le_iff₀ hD'_pos]
      calc lam = (8 * Real.log (N : ℝ) * lam) * (1 / (8 * Real.log (N : ℝ))) := by field_simp [hL_pos.ne']
        _ ≤ (8 * Real.log (N : ℝ) * lam) * D' := mul_le_mul_of_nonneg_left hD'_lo (by positivity)
    have hdx_abs : |x' - x| ≤ |w' - w| + w * |p' - p| := by
      have hfac : x' - x = (w' - w) * (p' * (1 - p')) + w * (p' - p) * (1 - p' - p) := by
        dsimp only [x, x']; ring
      rw [hfac]
      have hp'1p'_nn : 0 ≤ p' * (1 - p') := mul_nonneg hp'_pos.le (by linarith only [hp'_half])
      have hp'1p'_le1 : p' * (1 - p') ≤ 1 := by nlinarith only [hp'_pos, hp'_half]
      calc |(w' - w) * (p' * (1 - p')) + w * (p' - p) * (1 - p' - p)|
          ≤ |w' - w| * (p' * (1 - p')) + w * |p' - p| * |1 - p' - p| := by
            have := abs_add_le ((w' - w) * (p' * (1 - p'))) (w * (p' - p) * (1 - p' - p))
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hp'_pos,
                abs_of_nonneg (show 0 ≤ 1 - p' by linarith only [hp'_half]),
                abs_of_pos hw_pos] at this
            exact this
        _ ≤ |w' - w| + w * |p' - p| := by
            have h1 : |w' - w| * (p' * (1 - p')) ≤ |w' - w| * 1 :=
              mul_le_mul_of_nonneg_left hp'1p'_le1 (abs_nonneg _)
            have h2 : |1 - p' - p| ≤ 1 :=
              abs_le.mpr ⟨by linarith only [hp_half, hp'_half], by linarith only [hp_pos, hp'_pos]⟩
            have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hw_pos.le (abs_nonneg (p' - p)))
            linarith only [h1, h3]
    have hstep_b : |b' - b| ≤ η * (e + lam * (Real.log (N : ℝ) + 5)) := by
      have h1 := mul_le_mul_of_nonneg_right hx_le1 he0
      have h2 := mul_le_mul_of_nonneg_left (by linarith only [hb_hi] : b ≤ Real.log (N : ℝ) + 5) hlam0.le
      have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : x * e + lam * b ≤ e + lam * (Real.log (N : ℝ) + 5)) hη0.le
      linarith only [hdb_abs, h3]
    have hstep_w : |w' - w| ≤ η * (e + lam * (Real.log (N : ℝ) + 5)) := by
      have h1 := mul_le_mul_of_nonneg_right (by linarith only [hp_half] : p ≤ 1) he0
      have h2 := mul_le_mul_of_nonneg_left (by nlinarith only [hw_hi, Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ)), hL, sq_nonneg (Real.sqrt (Real.log (N : ℝ)) - 1)] : w ≤ Real.log (N : ℝ) + 5) hlam0.le
      have h3 := mul_le_mul_of_nonneg_left (by linarith only [h1, h2] : p * e + lam * w ≤ e + lam * (Real.log (N : ℝ) + 5)) hη0.le
      linarith only [hdw_abs, h3]
    have hstep_x : |x' - x| ≤ η * (Real.log (N : ℝ) + 5) * (e + lam * (Real.log (N : ℝ) + 5)) := by
      have hw_ub2 : w ≤ 2 * Real.log (N : ℝ) := by linarith only [hw_hi, hsb_le_L]
      have hS_nn : 0 ≤ η * (e + lam * (Real.log (N : ℝ) + 5)) := by positivity
      have hdp_s : |p' - p| ≤ (1 / 4 : ℝ) * (η * (e + lam * (Real.log (N : ℝ) + 5))) :=
        le_trans hdp_abs (mul_le_mul_of_nonneg_left hstep_b (by norm_num))
      have hm := mul_le_mul hw_ub2 hdp_s (abs_nonneg _) (by positivity)
      have hcoef := mul_le_mul_of_nonneg_right (by linarith only [hL] : 1 + Real.log (N : ℝ) / 2 ≤ Real.log (N : ℝ) + 5) hS_nn
      linarith only [hdx_abs, hstep_w, hm, hcoef,
        show (2 * Real.log (N : ℝ)) * ((1 / 4 : ℝ) * (η * (e + lam * (Real.log (N : ℝ) + 5)))) =
          (Real.log (N : ℝ) / 2) * (η * (e + lam * (Real.log (N : ℝ) + 5))) by ring,
        show η * (Real.log (N : ℝ) + 5) * (e + lam * (Real.log (N : ℝ) + 5)) =
          (Real.log (N : ℝ) + 5) * (η * (e + lam * (Real.log (N : ℝ) + 5))) by ring]
    have hb'_ub : b' ≤ Real.log (N : ℝ) + 5 := by
      linarith only [hb_hi, (abs_le.mp hdb_step_half).2]
    have hEst_p3_raw : Est' - Est ≤
        η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (e + lam * (Real.log (N : ℝ) + 5)) * NE := by
      have hsum_bd : ∀ a a' : ℝ, 0 ≤ a → 0 ≤ a' → a ^ 2 ≤ D → a' ^ 2 ≤ D' →
          (a + a') / (D' * D) ≤ 32 * Real.log (N : ℝ) ^ 2 := by
        intro a a' ha ha' haD ha'D'
        have ha_sD : a ≤ Real.sqrt D := by rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt haD
        have ha'_sD' : a' ≤ Real.sqrt D' := by rw [← Real.sqrt_sq ha']; exact Real.sqrt_le_sqrt ha'D'
        have hsD : 1 / (2 * Real.sqrt (Real.log (N : ℝ))) ≤ Real.sqrt D := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.sqrt (Real.log (N : ℝ))))]
          exact Real.sqrt_le_sqrt (by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hD_lo])
        have hsD' : 1 / (4 * Real.sqrt (Real.log (N : ℝ))) ≤ Real.sqrt D' := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * Real.sqrt (Real.log (N : ℝ))))]
          exact Real.sqrt_le_sqrt (by
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]
            linarith only [hD'_lo, show 0 ≤ 1 / (16 * Real.log (N : ℝ)) by positivity,
              show 1 / (8 * Real.log (N : ℝ)) = 2 * (1 / (16 * Real.log (N : ℝ))) by ring])
        have hLsqrt : Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hsb_le_L hL_pos.le
          linarith only [hm, show Real.log (N : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) ^ 2 by ring]
        have hp1 : a / (D' * D) ≤ 16 * Real.log (N : ℝ) ^ 2 := by
          calc a / (D' * D) ≤ Real.sqrt D / (D' * D) := div_le_div_of_nonneg_right ha_sD (by positivity)
            _ = 1 / (D' * Real.sqrt D) := by
                have := Real.mul_self_sqrt hD_pos.le
                field_simp [hD_pos.ne', hD'_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne']; linarith only [this]
            _ ≤ 1 / ((1 / (8 * Real.log (N : ℝ))) * (1 / (2 * Real.sqrt (Real.log (N : ℝ))))) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul hD'_lo hsD (by positivity) hD'_pos.le)
            _ = 16 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) := by
                field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']; ring
            _ ≤ 16 * Real.log (N : ℝ) ^ 2 := by linarith only [hLsqrt]
        have hp2 : a' / (D' * D) ≤ 16 * Real.log (N : ℝ) ^ 2 := by
          calc a' / (D' * D) ≤ Real.sqrt D' / (D' * D) := div_le_div_of_nonneg_right ha'_sD' (by positivity)
            _ = 1 / (Real.sqrt D' * D) := by
                have := Real.mul_self_sqrt hD'_pos.le
                field_simp [hD_pos.ne', hD'_pos.ne', (Real.sqrt_pos.mpr hD'_pos).ne']; linarith only [this]
            _ ≤ 1 / ((1 / (4 * Real.sqrt (Real.log (N : ℝ)))) * (1 / (4 * Real.log (N : ℝ)))) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul hsD' hD_lo (by positivity) (Real.sqrt_pos.mpr hD'_pos).le)
            _ = 16 * Real.log (N : ℝ) * Real.sqrt (Real.log (N : ℝ)) := by
                field_simp [hL_pos.ne', (Real.sqrt_pos.mpr hL_pos).ne']; ring
            _ ≤ 16 * Real.log (N : ℝ) ^ 2 := by linarith only [hLsqrt]
        rw [add_div]; linarith only [hp1, hp2]
      have hxx := hsum_bd x x' hx_nn hx'_nn
        (by dsimp only [D, grokD, x]; linarith only [sq_nonneg p, hlam0, one_div_pos.mpr hN_pos])
        (by dsimp only [D', grokD, x']; linarith only [sq_nonneg p', hlam0, one_div_pos.mpr hN_pos])
      have hpp := hsum_bd p p' hp_pos.le hp'_pos.le
        (by dsimp only [D, grokD, x]; linarith only [sq_nonneg x, hlam0, one_div_pos.mpr hN_pos])
        (by dsimp only [D', grokD, x']; linarith only [sq_nonneg x', hlam0, one_div_pos.mpr hN_pos])
      have hpartA : lam * (x * (b' - b) * D + (x' - x) * (b' * D)) / (D' * D) ≤
          8 * Real.log (N : ℝ) * lam * (|b' - b| + |x' - x| * b') := by
        have hrew : lam * (x * (b' - b) * D + (x' - x) * (b' * D)) / (D' * D) =
            (lam / D') * (x * (b' - b) + (x' - x) * b') := by
          field_simp [hD_pos.ne', hD'_pos.ne']
        rw [hrew]
        calc (lam / D') * (x * (b' - b) + (x' - x) * b')
            ≤ (lam / D') * (|b' - b| + |x' - x| * b') := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have h1 : x * (b' - b) ≤ |b' - b| :=
                le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hx_nn)
                  (by have := mul_le_mul_of_nonneg_right hx_le1 (abs_nonneg (b' - b)); linarith only [this])
              have h2 : (x' - x) * b' ≤ |x' - x| * b' := mul_le_mul_of_nonneg_right (le_abs_self _) hb'_pos.le
              linarith only [h1, h2]
          _ ≤ 8 * Real.log (N : ℝ) * lam * (|b' - b| + |x' - x| * b') :=
              mul_le_mul_of_nonneg_right hD'_canc (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hb'_pos.le))
      have hpartB : lam * (-(x' - x) * (x + x') * NE - (p' ^ 2 - p ^ 2) * NE) / (D' * D) ≤
          32 * Real.log (N : ℝ) ^ 2 * lam * (|x' - x| + |p' - p|) * NE := by
        have h1 : -(x' - x) * (x + x') * NE ≤ |x' - x| * (x + x') * NE :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_abs _) (add_nonneg hx_nn hx'_nn)) (by linarith only [hNE_ge1])
        have h2 : -(p' ^ 2 - p ^ 2) * NE ≤ |p' - p| * (p + p') * NE := by
          rw [show -(p' ^ 2 - p ^ 2) = -(p' - p) * (p + p') by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_abs _) (add_nonneg hp_pos.le hp'_pos.le)) (by linarith only [hNE_ge1])
        calc lam * (-(x' - x) * (x + x') * NE - (p' ^ 2 - p ^ 2) * NE) / (D' * D)
            ≤ lam * (|x' - x| * ((x + x') / (D' * D)) + |p' - p| * ((p + p') / (D' * D))) * NE := by
              have hrew : lam * (|x' - x| * (x + x') * NE + |p' - p| * (p + p') * NE) / (D' * D) =
                  lam * (|x' - x| * ((x + x') / (D' * D)) + |p' - p| * ((p + p') / (D' * D))) * NE := by ring
              rw [← hrew]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hlam0.le) (by positivity)
          _ ≤ lam * (|x' - x| * (32 * Real.log (N : ℝ) ^ 2) + |p' - p| * (32 * Real.log (N : ℝ) ^ 2)) * NE := by
              apply mul_le_mul_of_nonneg_right _ (by linarith only [hNE_ge1])
              apply mul_le_mul_of_nonneg_left _ hlam0.le
              exact add_le_add (mul_le_mul_of_nonneg_left hxx (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hpp (abs_nonneg _))
          _ = 32 * Real.log (N : ℝ) ^ 2 * lam * (|x' - x| + |p' - p|) * NE := by ring
      have hstep_p : |p' - p| ≤ η * (e + lam * (Real.log (N : ℝ) + 5)) := by
        linarith only [hdp_abs, hstep_b, show 0 ≤ η * (e + lam * (Real.log (N : ℝ) + 5)) by positivity]
      set S : ℝ := η * (e + lam * (Real.log (N : ℝ) + 5))
      have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
      have h1 : |b' - b| + |x' - x| * b' ≤ (1 + (Real.log (N : ℝ) + 5) ^ 2) * S := by
        have hm := mul_le_mul hstep_x hb'_ub hb'_pos.le (by positivity)
        linarith only [hstep_b, hm,
          show (η * (Real.log (N : ℝ) + 5) * (e + lam * (Real.log (N : ℝ) + 5))) * (Real.log (N : ℝ) + 5) =
            (Real.log (N : ℝ) + 5) ^ 2 * S by dsimp only [S]; ring]
      have h2 : |x' - x| + |p' - p| ≤ (1 + (Real.log (N : ℝ) + 5)) * S := by
        linarith only [hstep_x, hstep_p,
          show η * (Real.log (N : ℝ) + 5) * (e + lam * (Real.log (N : ℝ) + 5)) =
            (Real.log (N : ℝ) + 5) * S by dsimp only [S]; ring]
      have h3 : 8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) +
          32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5)) ≤
          50 * (Real.log (N : ℝ) + 5) ^ 3 := by
        have hid : 50 * (Real.log (N : ℝ) + 5) ^ 3 -
            (8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) +
             32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5))) =
            10 * Real.log (N : ℝ) ^ 3 + 478 * Real.log (N : ℝ) ^ 2 + 3542 * Real.log (N : ℝ) + 6250 := by ring
        linarith only [hid, hL_pos, sq_nonneg (Real.log (N : ℝ)), pow_nonneg hL_pos.le 3]
      have h4 : 8 * Real.log (N : ℝ) * lam * (|b' - b| + |x' - x| * b') ≤
          8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) * lam * S * NE := by
        have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.log (N : ℝ) * lam)
        have hm2 := mul_le_mul_of_nonneg_left hNE_ge1
          (by positivity : 0 ≤ 8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) * lam * S)
        linarith only [hm1, hm2,
          show 8 * Real.log (N : ℝ) * lam * ((1 + (Real.log (N : ℝ) + 5) ^ 2) * S) =
            8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) * lam * S by ring]
      have h5 : 32 * Real.log (N : ℝ) ^ 2 * lam * (|x' - x| + |p' - p|) * NE ≤
          32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5)) * lam * S * NE := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 32 * Real.log (N : ℝ) ^ 2 * lam))
          (by linarith only [hNE_ge1] : 0 ≤ NE)
        linarith only [hm,
          show 32 * Real.log (N : ℝ) ^ 2 * lam * ((1 + (Real.log (N : ℝ) + 5)) * S) * NE =
            32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5)) * lam * S * NE by ring]
      have h3m := mul_le_mul_of_nonneg_right h3 (mul_nonneg (mul_nonneg hlam0.le hS_nn) (le_trans zero_le_one hNE_ge1))
      rw [hEst_rat, show lam * (x * (b' - b) * D + (x' - x) * (b' * D - (x + x') * NE) - (p' ^ 2 - p ^ 2) * NE) / (D' * D) =
        lam * (x * (b' - b) * D + (x' - x) * (b' * D)) / (D' * D) +
        lam * (-(x' - x) * (x + x') * NE - (p' ^ 2 - p ^ 2) * NE) / (D' * D) by ring]
      linarith only [hpartA, hpartB, h4, h5, h3m,
        show 50 * (Real.log (N : ℝ) + 5) ^ 3 * (lam * S * NE) =
          η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (e + lam * (Real.log (N : ℝ) + 5)) * NE by
            dsimp only [S]; ring,
        show (8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) +
            32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5))) * (lam * S * NE) =
          8 * Real.log (N : ℝ) * (1 + (Real.log (N : ℝ) + 5) ^ 2) * lam * S * NE +
          32 * Real.log (N : ℝ) ^ 2 * (1 + (Real.log (N : ℝ) + 5)) * lam * S * NE by ring]
    have hNE_hi : NE ≤ Real.log (N : ℝ) + 5 := by
      have hxb := x_mul_b_le_one_add_log hN2 hb_pos.le hw_pos.le (hp_eq ▸ hwp)
      dsimp only [NE, x]; rw [hp_eq]; linarith only [hxb]
    have h50_lam : 50 * (Real.log (N : ℝ) + 5) ^ 4 * lam ≤ 1 / (8 * (1 + Real.log (N : ℝ))) := by
      have h1 : 150 / (100 * (1 + Real.log (N : ℝ)) ^ 2) ≤ 1 / (8 * (1 + Real.log (N : ℝ))) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hL]
      linarith only [h1, hlam_p4,
        show 50 * (Real.log (N : ℝ) + 5) ^ 4 * lam = 50 * (lam * (Real.log (N : ℝ) + 5) ^ 4) by ring,
        show (50 : ℝ) * (3 / (100 * (1 + Real.log (N : ℝ)) ^ 2)) = 150 / (100 * (1 + Real.log (N : ℝ)) ^ 2) by ring]
    have h50_e : 50 * (Real.log (N : ℝ) + 5) ^ 3 * lam * NE ≤ 1 / 100 := by
      have h1 := mul_le_mul_of_nonneg_left hNE_hi (by positivity : 0 ≤ 50 * (Real.log (N : ℝ) + 5) ^ 3 * lam)
      linarith only [h1, hlam_L5_4, hlamN_5,
        show 50 * (Real.log (N : ℝ) + 5) ^ 3 * lam * (Real.log (N : ℝ) + 5) =
          50 * (lam * (Real.log (N : ℝ) + 5) ^ 4) by ring]
    have hlam_sq_p3 : (1 / 4 : ℝ) * η ^ 2 * lam ^ 2 * (w * b) + 2 * η ^ 2 * lam ^ 2 * b ^ 2 ≤
        η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by
      have hwb : (1 / 4 : ℝ) * (w * b) + 2 * b ^ 2 ≤ 3 * (Real.log (N : ℝ) + 5) ^ 2 := by
        have hw_le : w ≤ Real.log (N : ℝ) + 5 := by
          nlinarith only [hw_hi, Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ)), hL, sq_nonneg (Real.sqrt (Real.log (N : ℝ)) - 1)]
        have hm1 := mul_le_mul hw_le (by linarith only [hb_hi] : b ≤ Real.log (N : ℝ) + 5) hb_pos.le (by positivity)
        have hm2 := pow_le_pow_left₀ hb_pos.le (by linarith only [hb_hi] : b ≤ Real.log (N : ℝ) + 5) 2
        linarith only [hm1, hm2, sq_nonneg (Real.log (N : ℝ) + 5),
          show (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) = (Real.log (N : ℝ) + 5) ^ 2 by ring]
      have hbd : lam * (Real.log (N : ℝ) + 5) ^ 2 ≤ 1 / (200 * (1 + Real.log (N : ℝ))) := by
        rw [le_div_iff₀ (by linarith only [hL])]
        have h1 : (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ) + 5) ^ 2 ≤ (Real.log (N : ℝ) + 5) ^ 4 := by
          have ha := mul_le_mul_of_nonneg_right
            (by linarith only [hL] : 1 + Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 5)
            (sq_nonneg (Real.log (N : ℝ) + 5))
          have hb := mul_le_mul_of_nonneg_right
            (by linarith only [hL] : (1 : ℝ) ≤ Real.log (N : ℝ) + 5)
            (pow_nonneg (by linarith only [hL] : 0 ≤ Real.log (N : ℝ) + 5) 3)
          linarith only [ha, hb,
            show (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) ^ 2 = (Real.log (N : ℝ) + 5) ^ 3 by ring,
            show (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) ^ 3 = (Real.log (N : ℝ) + 5) ^ 4 by ring]
        have hm := mul_le_mul_of_nonneg_left h1 hlam0.le
        linarith only [hm, hlam_L5_4, hlamN_5,
          show lam * (Real.log (N : ℝ) + 5) ^ 2 * (200 * (1 + Real.log (N : ℝ))) =
            200 * (lam * ((1 + Real.log (N : ℝ)) * (Real.log (N : ℝ) + 5) ^ 2)) by ring]
      calc (1 / 4 : ℝ) * η ^ 2 * lam ^ 2 * (w * b) + 2 * η ^ 2 * lam ^ 2 * b ^ 2
          = η * lam * (η * lam * ((1 / 4 : ℝ) * (w * b) + 2 * b ^ 2)) := by ring
        _ ≤ η * lam * ((1 / 4 : ℝ) * lam * (3 * (Real.log (N : ℝ) + 5) ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hη1 hlam0.le) hwb (by positivity) (by positivity)
        _ ≤ η * lam * (lam * (Real.log (N : ℝ) + 5) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith only [mul_nonneg hlam0.le (sq_nonneg (Real.log (N : ℝ) + 5))]
        _ ≤ η * lam * (1 / (200 * (1 + Real.log (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ ≤ η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by
            rw [show η * lam * (1 / (200 * (1 + Real.log (N : ℝ)))) =
              η * lam * 1 / (200 * (1 + Real.log (N : ℝ))) by ring]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNE_ge1 (by positivity)) (by positivity)
    have hwp_p : (w' - w) * (p' - p) ≤ (1 / 4 : ℝ) * η ^ 2 * (p * e + lam * w) * (x * e + lam * b) := by
      have h1 : (w' - w) * (p' - p) ≤ |w' - w| * |p' - p| := le_trans (le_abs_self _) (le_of_eq (abs_mul (w' - w) (p' - p)))
      have h2 := mul_le_mul hdw_abs hdp_abs (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hdb_abs (by positivity : 0 ≤ (1 / 4 : ℝ) * (η * (p * e + lam * w)))
      linarith only [h1, h2, h3,
        show (η * (p * e + lam * w)) * ((1 / 4 : ℝ) * |b' - b|) =
          (1 / 4 : ℝ) * (η * (p * e + lam * w)) * |b' - b| by ring,
        show (1 / 4 : ℝ) * (η * (p * e + lam * w)) * (η * (x * e + lam * b)) =
          (1 / 4 : ℝ) * η ^ 2 * (p * e + lam * w) * (x * e + lam * b) by ring]
    have hwRp : w * Rp ≤ 2 * η ^ 2 * (x ^ 2 * e ^ 2 + lam ^ 2 * b ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hRp_bd) hw_pos.le
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hdb_abs 2; rw [sq_abs] at hsq
      have h2 := mul_le_mul hwp hsq (sq_nonneg _) zero_le_one
      have h3 : (η * (x * e + lam * b)) ^ 2 ≤ 2 * η ^ 2 * (x ^ 2 * e ^ 2 + lam ^ 2 * b ^ 2) := by
        have hid : 2 * η ^ 2 * (x ^ 2 * e ^ 2 + lam ^ 2 * b ^ 2) - (η * (x * e + lam * b)) ^ 2 =
            η ^ 2 * (x * e - lam * b) ^ 2 := by ring
        linarith only [hid, mul_nonneg (sq_nonneg η) (sq_nonneg (x * e - lam * b))]
      linarith only [h1, h2, h3, show w * (p * (b' - b) ^ 2) = w * p * (b' - b) ^ 2 by ring]
    have hpx_half : p * x ≤ 1 / 2 := by
      have hm := mul_le_mul hp_half hx_le1 hx_nn (by norm_num); linarith only [hm]
    have hx2_one : x ^ 2 ≤ 1 := by
      have hm := mul_le_mul hx_le1 hx_le1 hx_nn zero_le_one; linarith only [hm]
    have hη2_16 : η ^ 2 ≤ 1 / 16 := by nlinarith only [hη0, hη1]
    have he2_e : e ^ 2 ≤ e := by nlinarith only [he0, he1]
    have hEst_nn : 0 ≤ Est := div_nonneg (mul_nonneg hlam0.le (by positivity)) hD_pos.le
    by_cases he_big : 2 * Est ≤ e
    · have h1 : (1 / 4 : ℝ) * e ≤ (1 - η * D) * (e - grokCe N * Est) := by
        have hce_e' : grokCe N * Est ≤ Est := by
          have hm := mul_le_mul_of_nonneg_right hce_hi.le hEst_nn; linarith only [hm]
        have hm := mul_le_mul (by linarith only [hηD_le] : (1 / 2 : ℝ) ≤ 1 - η * D)
          (by linarith only [he_big, hce_e'] : e / 2 ≤ e - grokCe N * Est)
          (by linarith only [he0]) (by linarith only [hηD_le])
        linarith only [hm]
      have h2 : (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) + 2 * η ^ 2 * x ^ 2 * e ^ 2 ≤ (5 / 32 : ℝ) * e := by
        have hco : (1 / 4 : ℝ) * (p * x) + 2 * x ^ 2 ≤ 17 / 8 := by linarith only [hpx_half, hx2_one]
        have hm1 := mul_le_mul hη2_16 hco (by positivity) (by norm_num)
        have hm2 := mul_le_mul hm1 he2_e (sq_nonneg e) (by norm_num)
        linarith only [hm2, he0,
          show (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) + 2 * η ^ 2 * x ^ 2 * e ^ 2 =
            η ^ 2 * ((1 / 4 : ℝ) * (p * x) + 2 * x ^ 2) * e ^ 2 by ring]
      have h3 : (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e)) ≤ (1 / 32 : ℝ) * e := by
        have ha : p * (lam * b) ≤ 1 / 100 := by
          have hm := mul_le_mul hp_half hlam_b (by positivity) (by norm_num); linarith only [hm]
        have hb : x * (lam * w) ≤ 1 / 100 := by
          have hm := mul_le_mul hx_le1 hlam_w (by positivity) zero_le_one; linarith only [hm]
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul hη2_16 (by linarith only [ha, hb] : p * (lam * b) + x * (lam * w) ≤ 1 / 50) (by positivity) (by norm_num)) he0
        linarith only [hm, he0,
          show (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e)) =
            (1 / 4 : ℝ) * (η ^ 2 * (p * (lam * b) + x * (lam * w)) * e) by ring]
      have hEst_big : Est' - Est ≤ (1 / 100 : ℝ) * (η * e) + η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
        have h4 : η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE ≤ (1 / 100 : ℝ) * (η * e) := by
          have hm := mul_le_mul_of_nonneg_right h50_e (mul_nonneg hη0.le he0)
          linarith only [hm,
            show η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE =
              50 * (Real.log (N : ℝ) + 5) ^ 3 * lam * NE * (η * e) by ring]
        have h5 : η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE ≤
            η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
          rw [show η * lam * NE / (8 * (1 + Real.log (N : ℝ))) =
            (1 / (8 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) by ring]
          have hm := mul_le_mul_of_nonneg_right h50_lam (by positivity : 0 ≤ η * lam * NE)
          linarith only [hm,
            show η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE =
              50 * (Real.log (N : ℝ) + 5) ^ 4 * lam * (η * lam * NE) by ring]
        linarith only [hEst_p3_raw, h4, h5,
          show η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (e + lam * (Real.log (N : ℝ) + 5)) * NE =
            η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE +
            η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE by ring]
      have hce_Est : grokCe N * (Est' - Est) ≤
          (1 / 100 : ℝ) * (η * e) + η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
        have hU_nn : 0 ≤ (1 / 100 : ℝ) * (η * e) + η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left hEst_big (by linarith only [hce_lo]))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hce_hi.le hU_nn)
      have hηe_e : (1 / 100 : ℝ) * (η * e) ≤ (1 / 400 : ℝ) * e := by
        have hm := mul_le_mul_of_nonneg_right hη1 he0; linarith only [hm]
      have hbud_nn : 0 ≤ η * lam * NE / (1 + Real.log (N : ℝ)) := by positivity
      linarith only [he_id, h1, hwp_p, hwRp, h2, h3, hlam_sq_p3, hce_Est, hηe_e, hbud_nn, he0,
        show (1 / 4 : ℝ) * η ^ 2 * (p * e + lam * w) * (x * e + lam * b) =
          (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) +
          (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e)) +
          (1 / 4 : ℝ) * η ^ 2 * lam ^ 2 * (w * b) by ring,
        show η * lam * NE / (4 * (1 + Real.log (N : ℝ))) = (1 / 4 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (200 * (1 + Real.log (N : ℝ))) = (1 / 200 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (8 * (1 + Real.log (N : ℝ))) = (1 / 8 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring]
    · push_neg at he_big
      have he_le_lam : e ≤ 2 * lam * NE / D := by
        dsimp only [Est, grokEst] at he_big; linarith only [he_big, show 2 * (lam * NE / D) = 2 * lam * NE / D by ring]
      have he_le_8L : e ≤ 8 * Real.log (N : ℝ) * lam * NE := by
        calc e ≤ 2 * lam * NE / D := he_le_lam
          _ ≤ 2 * lam * NE / (1 / (4 * Real.log (N : ℝ))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lo
          _ = 8 * Real.log (N : ℝ) * lam * NE := by field_simp [hL_pos.ne']; ring
      have hNE_2L : NE ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith only [hNE_hi, hL]
      have he2_p3 : (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) + 2 * η ^ 2 * x ^ 2 * e ^ 2 ≤
          η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by
        have hcoef : (1 / 4 : ℝ) * p * x + 2 * x ^ 2 ≤ 17 / 8 := by linarith only [hpx_half, hx2_one]
        have he_hi_16 : e ≤ 16 * Real.log (N : ℝ) * lam * (1 + Real.log (N : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_left hNE_2L (by positivity : 0 ≤ 8 * Real.log (N : ℝ) * lam)
          linarith only [he_le_8L, hm]
        have hlam_c : 68 * Real.log (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) * lam ≤
            1 / (200 * (1 + Real.log (N : ℝ))) := by
          rw [le_div_iff₀ (by linarith only [hL])]
          have h1 : Real.log (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 4 := by
            have ha := pow_le_pow_left₀ hL_pos.le (by linarith only [hL] : Real.log (N : ℝ) ≤ 1 + Real.log (N : ℝ)) 2
            have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + Real.log (N : ℝ)))
            linarith only [hm,
              show (1 + Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 = (1 + Real.log (N : ℝ)) ^ 4 by ring]
          have h2 : lam * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000 := by
            have hm := mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ)))
              (pow_nonneg (by linarith only [hL] : 0 ≤ 1 + Real.log (N : ℝ)) 4)
            linarith only [hm, hlam]
          have hm := mul_le_mul_of_nonneg_left h1 hlam0.le
          linarith only [hm, h2,
            show 68 * Real.log (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) * lam * (200 * (1 + Real.log (N : ℝ))) =
              13600 * (lam * (Real.log (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2)) by ring]
        calc (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) + 2 * η ^ 2 * x ^ 2 * e ^ 2
            = η * e * (η * (((1 / 4 : ℝ) * p * x + 2 * x ^ 2) * e)) := by ring
          _ ≤ η * (16 * Real.log (N : ℝ) * lam * (1 + Real.log (N : ℝ))) *
                ((1 / 4 : ℝ) * ((17 / 8 : ℝ) * (8 * Real.log (N : ℝ) * lam * NE))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he_hi_16 hη0.le)
                (mul_le_mul hη1 (mul_le_mul hcoef he_le_8L he0 (by norm_num)) (by positivity) (by norm_num))
                (by positivity) (by positivity)
          _ = (68 * Real.log (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) * lam) * (η * lam * NE) := by ring
          _ ≤ (1 / (200 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) :=
              mul_le_mul_of_nonneg_right hlam_c (by positivity)
          _ = η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by ring
      have hcr_p3 : (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e)) ≤
          η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by
        have hpbwx : p * b + w * x ≤ Real.log (N : ℝ) + 5 := by
          have h1 : w * x ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
            have hm := mul_le_mul_of_nonneg_left hx_le1 hw_pos.le; linarith only [hm, hw_hi]
          have h2 : p * b ≤ (1 / 2 : ℝ) * (Real.log (N : ℝ) + 4) :=
            mul_le_mul hp_half hb_hi hb_pos.le (by norm_num)
          have h2sb : 2 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 2 + 3 := by
            nlinarith only [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ)),
              sq_nonneg (Real.sqrt (Real.log (N : ℝ)) - 2)]
          linarith only [h1, h2, h2sb]
        have hlam_c : (1 / 2 : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 5) * lam ≤
            1 / (200 * (1 + Real.log (N : ℝ))) := by
          rw [le_div_iff₀ (by linarith only [hL])]
          have h1 : (1 + Real.log (N : ℝ)) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 5) ≤
              (Real.log (N : ℝ) + 5) ^ 4 := by
            have ha := mul_le_mul (by linarith only [hL] : 1 + Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 5)
              (by linarith only [hL] : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 5) hL_pos.le (by linarith only [hL])
            have hb := mul_le_mul_of_nonneg_right ha (by linarith only [hL] : 0 ≤ Real.log (N : ℝ) + 5)
            have hc := mul_le_mul_of_nonneg_right (by linarith only [hL] : (1 : ℝ) ≤ Real.log (N : ℝ) + 5)
              (pow_nonneg (by linarith only [hL] : 0 ≤ Real.log (N : ℝ) + 5) 3)
            linarith only [hb, hc,
              show (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) =
                (Real.log (N : ℝ) + 5) ^ 3 by ring,
              show (Real.log (N : ℝ) + 5) * (Real.log (N : ℝ) + 5) ^ 3 = (Real.log (N : ℝ) + 5) ^ 4 by ring]
          have hm := mul_le_mul_of_nonneg_left h1 hlam0.le
          linarith only [hm, hlam_L5_4, hlamN_5,
            show (1 / 2 : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 5) * lam * (200 * (1 + Real.log (N : ℝ))) =
              100 * (lam * ((1 + Real.log (N : ℝ)) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 5))) by ring]
        calc (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e))
            = (1 / 4 : ℝ) * η * (η * lam * ((p * b + w * x) * e)) := by ring
          _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) * (η * lam * ((Real.log (N : ℝ) + 5) * (8 * Real.log (N : ℝ) * lam * NE))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hη1 (by norm_num))
                (mul_le_mul_of_nonneg_left (mul_le_mul hpbwx he_le_8L he0 (by positivity)) (by positivity))
                (by positivity) (by norm_num)
          _ = ((1 / 2 : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ) + 5) * lam) * (η * lam * NE) := by ring
          _ ≤ (1 / (200 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) :=
              mul_le_mul_of_nonneg_right hlam_c (by positivity)
          _ = η * lam * NE / (200 * (1 + Real.log (N : ℝ))) := by ring
      have hEst_tiny_p3 : Est' - Est ≤ η * lam * NE / (20 * (1 + Real.log (N : ℝ))) +
          η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
        have h4 : η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE ≤
            η * lam * NE / (20 * (1 + Real.log (N : ℝ))) := by
          have hsub : e ≤ 8 * (Real.log (N : ℝ) + 5) * lam * NE := by
            have hm := mul_le_mul_of_nonneg_right (by linarith only [hL] : Real.log (N : ℝ) ≤ Real.log (N : ℝ) + 5)
              (by positivity : 0 ≤ 8 * lam * NE)
            linarith only [he_le_8L, hm]
          have hcoeff : 400 * (Real.log (N : ℝ) + 5) ^ 4 * lam * NE ≤
              1 / (20 * (1 + Real.log (N : ℝ))) := by
            rw [le_div_iff₀ (by linarith only [hL])]
            have h2 : 400 * (3 * lam * (N : ℝ)) * (2 * (1 + Real.log (N : ℝ))) *
                (20 * (1 + Real.log (N : ℝ))) =
                48000 * (lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) := by ring
            have h3 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * (144 : ℝ) ≤
                lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 := by
              have ha : (144 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hL]
              have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2)
              linarith only [hm,
                show lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 =
                  lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 by ring]
            have h4a := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNE_2L (by positivity : 0 ≤ 400 * (Real.log (N : ℝ) + 5) ^ 4 * lam))
              (by linarith only [hL] : 0 ≤ 20 * (1 + Real.log (N : ℝ)))
            have h4b := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlam_L5_4 (by norm_num : (0 : ℝ) ≤ 400))
              (by positivity : 0 ≤ 2 * (1 + Real.log (N : ℝ)) * (20 * (1 + Real.log (N : ℝ))))
            linarith only [h4a, h4b, h2, h3, hlam,
              show 400 * (Real.log (N : ℝ) + 5) ^ 4 * lam * (2 * (1 + Real.log (N : ℝ))) * (20 * (1 + Real.log (N : ℝ))) =
                400 * (lam * (Real.log (N : ℝ) + 5) ^ 4) * (2 * (1 + Real.log (N : ℝ)) * (20 * (1 + Real.log (N : ℝ)))) by ring,
              show 400 * (3 * lam * (N : ℝ)) * (2 * (1 + Real.log (N : ℝ)) * (20 * (1 + Real.log (N : ℝ)))) =
                400 * (3 * lam * (N : ℝ)) * (2 * (1 + Real.log (N : ℝ))) * (20 * (1 + Real.log (N : ℝ))) by ring]
          calc η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE
              ≤ η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) *
                  (8 * (Real.log (N : ℝ) + 5) * lam * NE) * NE := by
                have := mul_le_mul_of_nonneg_left hsub
                  (by positivity : 0 ≤ η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam))
                exact mul_le_mul_of_nonneg_right this (by linarith only [hNE_ge1])
            _ = (400 * (Real.log (N : ℝ) + 5) ^ 4 * lam * NE) * (η * lam * NE) := by ring
            _ ≤ (1 / (20 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) :=
                mul_le_mul_of_nonneg_right hcoeff (by positivity)
            _ = η * lam * NE / (20 * (1 + Real.log (N : ℝ))) := by ring
        have h5 : η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE ≤
            η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
          rw [show η * lam * NE / (8 * (1 + Real.log (N : ℝ))) =
            (1 / (8 * (1 + Real.log (N : ℝ)))) * (η * lam * NE) by ring]
          have hm := mul_le_mul_of_nonneg_right h50_lam (by positivity : 0 ≤ η * lam * NE)
          linarith only [hm,
            show η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE =
              50 * (Real.log (N : ℝ) + 5) ^ 4 * lam * (η * lam * NE) by ring]
        linarith only [hEst_p3_raw, h4, h5,
          show η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (e + lam * (Real.log (N : ℝ) + 5)) * NE =
            η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * e * NE +
            η * (50 * (Real.log (N : ℝ) + 5) ^ 3 * lam) * (lam * (Real.log (N : ℝ) + 5)) * NE by ring]
      have hce_Est : grokCe N * (Est' - Est) ≤ η * lam * NE / (20 * (1 + Real.log (N : ℝ))) +
          η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by
        have hU_nn : 0 ≤ η * lam * NE / (20 * (1 + Real.log (N : ℝ))) +
            η * lam * NE / (8 * (1 + Real.log (N : ℝ))) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_left hEst_tiny_p3 (by linarith only [hce_lo]))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hce_hi.le hU_nn)
      have hce_nn : 0 ≤ (1 - η * D) * (e - grokCe N * Est) :=
        mul_nonneg (by linarith only [hηD_le]) (by linarith only [hce_e])
      have hbud_nn : 0 ≤ η * lam * NE / (1 + Real.log (N : ℝ)) := by positivity
      linarith only [he_id, hce_nn, hwp_p, hwRp, he2_p3, hcr_p3, hlam_sq_p3, hce_Est, hbud_nn,
        show (1 / 4 : ℝ) * η ^ 2 * (p * e + lam * w) * (x * e + lam * b) =
          (1 / 4 : ℝ) * η ^ 2 * p * e * (x * e) +
          (1 / 4 : ℝ) * η ^ 2 * (p * e * (lam * b) + lam * w * (x * e)) +
          (1 / 4 : ℝ) * η ^ 2 * lam ^ 2 * (w * b) by ring,
        show η * lam * NE / (4 * (1 + Real.log (N : ℝ))) = (1 / 4 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (200 * (1 + Real.log (N : ℝ))) = (1 / 200 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (20 * (1 + Real.log (N : ℝ))) = (1 / 20 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring,
        show η * lam * NE / (8 * (1 + Real.log (N : ℝ))) = (1 / 8 : ℝ) * (η * lam * NE / (1 + Real.log (N : ℝ))) by
          field_simp [show 1 + Real.log (N : ℝ) ≠ 0 by linarith only [hL]]; try ring]

/-! ### 4. Clean Phase 2 Escape, Phase 3 Lock & Collapse, Full `(N+2)`-Param Theorem & Witness -/

/-- Phase-2 invariant (holds from `t₁` until `p ≥ grokPtgt N`). -/
def InP2Inv (N : ℕ) (lam : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
  let (b, w, m) := s
  let p := attnProb N b
  let e := 1 - w * p - m
  (1 / 8 : ℝ) ≤ b ∧ 0 ≤ w ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧
  b ≤ w ^ 2 ∧ w ^ 2 ≤ 3 * b + 1 ∧
  grokCe N * grokEst N lam b p w ≤ e

/-- Helper: in Phase 2, `1 / 8 ≤ b ∧ b < L ∧ w² ≤ 3 b + 1` gives `w ≤ 2 √L` and `p' ≤ 1/2`. -/
lemma phase2_step_and_escape {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000)
    {s : ℝ × ℝ × ℝ} (hs : InP2Inv N lam s) (hp_lt : attnProb N s.1 < grokPtgt N) :
    let s' := attnGrokRedStep N N η lam s
    InP2Inv N lam s' ∧
    s.1 + (η * lam / 320) * min s.1 1 ≤ s'.1 ∧
    attnProb N s'.1 ≤ 1 / 2 := by
  intro s'
  rcases s with ⟨b, w, m⟩
  rcases hs with ⟨hb_lo, hw_nn, hm0, hm1, he0, he1, hbw2, hw2_ub, hce_e⟩
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  have hlam2 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100 := by
    have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  set p := attnProb N b
  set e := 1 - w * p - m
  set x := w * p * (1 - p)
  set D := grokD N lam p w
  have hb_ltL : b < Real.log (N : ℝ) := by
    have : b < grokBtgt N := by
      by_contra hge; push_neg at hge
      linarith [hpb.2.2.2.2.2.2.2.2.2 b |>.mpr hge]
    linarith [hpb.2.2.2.2.2.2.2.1]
  have hp_pos : 0 < p := attnProb_pos hN2 b
  have hp_lt6 : p < 1 / 6 := lt_trans hp_lt hpb.2.2.2.2.1
  have hwp : w * p ≤ 1 := by linarith
  have hx_nn : 0 ≤ x := mul_nonneg (mul_nonneg hw_nn hp_pos.le) (by linarith)
  have hx_le1 : x ≤ 1 := by dsimp only [x]; nlinarith
  have hw_lo : (1 / 4 : ℝ) ≤ w := by nlinarith
  have hw_hi : w ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    rw [← Real.sqrt_sq hw_nn]
    calc Real.sqrt (w ^ 2) ≤ Real.sqrt (4 * Real.log (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by
          rw [show (4 : ℝ) * Real.log (N : ℝ) = 2 ^ 2 * Real.log (N : ℝ) by ring,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlamN : lam * (N : ℝ) ≤ 1 / 100 := by nlinarith
  have h1ηlam_pos : 0 < 1 - η * lam := by nlinarith
  have hbd := beta_drift_lower_bound hN hlam0 hlam2 hb_lo rfl hp_lt.le hw_nn hbw2 hwp
  have hD_pos : 0 < D := by dsimp only [D, grokD]; positivity
  have hdb_step : (η * lam / 320) * min b 1 ≤ s'.1 - b := by
    have h1 : s'.1 - b = η * (x * e - lam * b) := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
    have h2 : lam * (grokCe N * x * (1 + x * b) - b * D) / D ≤ x * e - lam * b := by
      have hce_mul := mul_le_mul_of_nonneg_left hce_e hx_nn
      unfold grokEst at hce_mul
      have hrew : x * (grokCe N * (lam * (1 + x * b) / D)) - lam * b =
          lam * (grokCe N * x * (1 + x * b) - b * D) / D := by field_simp [hD_pos.ne']
      linarith
    calc (η * lam / 320) * min b 1
        = η * lam * ((1 / 320 : ℝ) * min b 1) := by ring
      _ ≤ η * lam * ((grokCe N * x * (1 + x * b) - b * D) / D) :=
          mul_le_mul_of_nonneg_left hbd.2 (by positivity)
      _ = η * (lam * (grokCe N * x * (1 + x * b) - b * D) / D) := by ring
      _ ≤ η * (x * e - lam * b) := mul_le_mul_of_nonneg_left h2 hη0.le
      _ = s'.1 - b := h1.symm
  have hbb' : b ≤ s'.1 := by
    have hmin_pos : 0 < min b 1 := lt_min (by linarith) (by norm_num)
    have hstep_pos : 0 < (η * lam / 320) * min b 1 := by positivity
    linarith
  have hb'_lo : (1 / 8 : ℝ) ≤ s'.1 := le_trans hb_lo hbb'
  have hb'_ub : s'.1 ≤ 2 * b := by
    dsimp only [s', attnGrokRedStep]
    have h1 : (1 - η * lam) * b ≤ b := by
      have hnn : 0 ≤ η * lam * b := mul_nonneg (mul_nonneg hη0.le hlam0.le) (by linarith)
      linarith
    suffices η * x * e ≤ b by linarith
    by_cases hb3 : b ≤ 3
    · have hex3 : Real.exp b ≤ 27 := by
        calc Real.exp b ≤ Real.exp 3 := Real.exp_le_exp.mpr hb3
          _ = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
          _ = 27 := by norm_num
      have hp_tiny : p ≤ 1 / 2000 := by
        dsimp only [p]; rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 b) (by norm_num)]
        linarith only [hex3, hN_ge]
      have hw4 : w ≤ 4 := by nlinarith only [hb3, hw2_ub, hw_nn]
      have hx_tiny : x ≤ 1 / 500 := by
        dsimp only [x]
        have h1 := mul_le_mul hw4 hp_tiny hp_pos.le (by norm_num)
        have h2 := mul_le_mul h1 (by linarith only [hp_pos] : 1 - p ≤ 1) (by linarith only [hp_lt6]) (by norm_num)
        linarith only [h2]
      have hmul := mul_le_mul (mul_le_mul hη1 hx_tiny hx_nn (by norm_num)) he1 he0 (by norm_num)
      linarith only [hmul, hb_lo]
    · push_neg at hb3
      have hmul := mul_le_mul (mul_le_mul hη1 hx_le1 hx_nn (by norm_num)) he1 he0 (by norm_num)
      linarith only [hmul, hb3]
  have hp'_half : attnProb N s'.1 ≤ 1 / 2 := by
    have hdb : s'.1 - b ≤ 1 / 4 := by
      have h1 : s'.1 - b = η * x * e - η * lam * b := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
      have h2 := mul_le_mul (mul_le_mul hη1 hx_le1 hx_nn (by norm_num)) he1 he0 (by norm_num)
      have h3 : 0 ≤ η * lam * b := mul_nonneg (mul_nonneg hη0.le hlam0.le) (by linarith only [hb_lo])
      linarith only [h1, h2, h3]
    have hexp_le : Real.exp s'.1 ≤ (4 / 3 : ℝ) * Real.exp b := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
        have hneg : 1 - 1 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        have hpr : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [hneg, hpr, Real.exp_pos (1 / 4 : ℝ)]
      calc Real.exp s'.1 ≤ Real.exp (b + 1 / 4) := Real.exp_le_exp.mpr (by linarith only [hdb])
        _ = Real.exp (1 / 4) * Real.exp b := by rw [Real.exp_add]; ring
        _ ≤ (4 / 3 : ℝ) * Real.exp b := mul_le_mul_of_nonneg_right h1 (Real.exp_pos b).le
    have hden1 := attnProb_den_pos hN2 b
    have hden2 := attnProb_den_pos hN2 s'.1
    have hp_eb : Real.exp b ≤ ((N : ℝ) - 1) / 5 := by
      have : attnProb N b ≤ 1 / 6 := hp_lt6.le
      rw [attnProb, div_le_div_iff₀ hden1 (by norm_num)] at this; linarith only [this]
    rw [attnProb, div_le_div_iff₀ hden2 (by norm_num)]; linarith only [hexp_le, hp_eb, Real.exp_pos b]
  have hw'_nn : 0 ≤ s'.2.1 := by
    dsimp only [s', attnGrokRedStep]; exact add_nonneg (mul_nonneg h1ηlam_pos.le hw_nn) (mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0)
  have hm'_nn : 0 ≤ s'.2.2 := by
    dsimp only [s', attnGrokRedStep]; exact add_nonneg (mul_nonneg h1ηlam_pos.le hm0) (mul_nonneg (div_nonneg hη0.le hN_pos.le) he0)
  have hm'_le1 : s'.2.2 ≤ 1 := by
    dsimp only [s', attnGrokRedStep]
    have hηN : η / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith only [hη1, hN_ge]
    have hle_e : e ≤ 1 - m := by dsimp only [e]; linarith only [mul_nonneg hw_nn hp_pos.le]
    have hstep : (η / (N : ℝ)) * e ≤ 1 - m :=
      (mul_le_mul hηN hle_e he0 (by norm_num)).trans (by linarith only [hle_e])
    have hdec : (1 - η * lam) * m ≤ m := by
      have : 0 ≤ η * lam * m := mul_nonneg (mul_nonneg hη0.le hlam0.le) hm0
      linarith only [this]
    linarith only [hstep, hdec]
  have hb'_w2 : s'.1 ≤ s'.2.1 ^ 2 := by
    have hηlam_le_N : η * lam ≤ 1 / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; nlinarith only [hη0, hη1, hlam0, hlamN]
    have hηlam_le_p : η * lam ≤ p :=
      le_trans hηlam_le_N (attnProb_ge_inv_T hN2 (by linarith only [hb_lo]))
    have hdb_nn : η * lam * b ≤ η * x * e := by
      have : s'.1 - b = η * x * e - η * lam * b := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
      linarith only [this, hbb']
    dsimp only [s', attnGrokRedStep]
    by_cases hcase_w : b ≤ (1 - η * lam) * w ^ 2
    · have hid : ((1 - η * lam) * w + η * p * e) ^ 2 -
          ((1 - η * lam) * b + η * w * p * (1 - p) * e) =
          (1 - η * lam) * ((1 - η * lam) * w ^ 2 - b) +
          η * w * p * e * (2 * (1 - η * lam) - (1 - p)) +
          (η * p * e) ^ 2 := by ring
      have ht1 : 0 ≤ (1 - η * lam) * ((1 - η * lam) * w ^ 2 - b) :=
        mul_nonneg h1ηlam_pos.le (by linarith only [hcase_w])
      have ht2 : 0 ≤ η * w * p * e * (2 * (1 - η * lam) - (1 - p)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw_nn) hp_pos.le) he0)
          (by linarith only [hηlam_le_p, hp_lt6, hp_pos])
      linarith only [hid, ht1, ht2, sq_nonneg (η * p * e)]
    · push_neg at hcase_w
      have hid : ((1 - η * lam) * w + η * p * e) ^ 2 -
          ((1 - η * lam) * b + η * w * p * (1 - p) * e) =
          (1 - η * lam) * (w ^ 2 - b) +
          η * lam * (b - (1 - η * lam) * w ^ 2) +
          (η * x * e - η * lam * b) +
          η * w * p * e * (2 * (p - η * lam)) +
          (η * p * e) ^ 2 := by dsimp only [x]; ring
      have ht1 : 0 ≤ (1 - η * lam) * (w ^ 2 - b) :=
        mul_nonneg h1ηlam_pos.le (by linarith only [hbw2])
      have ht2 : 0 ≤ η * lam * (b - (1 - η * lam) * w ^ 2) :=
        mul_nonneg (mul_nonneg hη0.le hlam0.le) (by linarith only [hcase_w])
      have ht3 : 0 ≤ η * x * e - η * lam * b := by linarith only [hdb_nn]
      have ht4 : 0 ≤ η * w * p * e * (2 * (p - η * lam)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw_nn) hp_pos.le) he0)
          (by linarith only [hηlam_le_p])
      linarith only [hid, ht1, ht2, ht3, ht4, sq_nonneg (η * p * e)]
  have hw2_ub' : s'.2.1 ^ 2 ≤ 3 * s'.1 + 1 := by
    dsimp only [s', attnGrokRedStep]
    have h1sub : 1 - η * lam ≤ 1 := by linarith only [mul_pos hη0 hlam0]
    have h1 : (1 - η * lam) ^ 2 * w ^ 2 ≤ 3 * (1 - η * lam) * b + 1 := by
      have ha : (1 - η * lam) ^ 2 * w ^ 2 ≤ (1 - η * lam) * w ^ 2 := by
        have hsq : (1 - η * lam) ^ 2 ≤ 1 - η * lam := by
          have := mul_le_mul_of_nonneg_left h1sub h1ηlam_pos.le
          linarith only [this, show (1 - η * lam) ^ 2 = (1 - η * lam) * (1 - η * lam) by ring]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg w)
      have hb := mul_le_mul_of_nonneg_left hw2_ub h1ηlam_pos.le
      linarith only [ha, hb, h1sub]
    have h2 : η ^ 2 * p ^ 2 * e ^ 2 ≤ ((3 : ℝ) * (1 - p) - 2 * (1 - η * lam)) * η * w * p * e := by
      have hc : (1 / 4 : ℝ) ≤ 3 * (1 - p) - 2 * (1 - η * lam) := by
        linarith only [hp_lt6, mul_pos hη0 hlam0]
      have hpe : η * p * e ≤ (1 / 4 : ℝ) * w := by
        have hm := mul_le_mul (mul_le_mul hη1 hp_lt6.le hp_pos.le (by norm_num)) he1 he0 (by positivity)
        linarith only [hm, hw_lo]
      have hm1 := mul_le_mul hc hpe (by positivity) (by linarith only [hc])
      have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ η * p * e)
      linarith only [hm2,
        show (η * p * e) * (η * p * e) = η ^ 2 * p ^ 2 * e ^ 2 by ring,
        show (3 * (1 - p) - 2 * (1 - η * lam)) * w * (η * p * e) =
          ((3 : ℝ) * (1 - p) - 2 * (1 - η * lam)) * η * w * p * e by ring]
    have hid : (3 * ((1 - η * lam) * b + η * w * p * (1 - p) * e) + 1) -
        ((1 - η * lam) * w + η * p * e) ^ 2 =
        (3 * (1 - η * lam) * b + 1 - (1 - η * lam) ^ 2 * w ^ 2) +
        (((3 : ℝ) * (1 - p) - 2 * (1 - η * lam)) * η * w * p * e - η ^ 2 * p ^ 2 * e ^ 2) := by ring
    linarith only [hid, h1, h2]
  have hdb_cond : s'.1 * (lam + 1 / (N : ℝ) + p ^ 2) ≤ x := by
    have h1 : (1 / 12 : ℝ) * x ≤ grokCe N * x - b * (lam + 1 / (N : ℝ) + p ^ 2) := by
      have hfac : grokCe N * x * (1 + x * b) - b * D =
          grokCe N * x - b * (lam + 1 / (N : ℝ) + p ^ 2) - (1 - grokCe N) * x ^ 2 * b := by
        dsimp only [D, grokD, x]; ring
      have hnn : 0 ≤ (1 - grokCe N) * x ^ 2 * b :=
        mul_nonneg (mul_nonneg (by linarith only [hpb.2.2.1]) (sq_nonneg x)) (by linarith only [hb_lo])
      linarith only [hbd.1, hfac, hnn]
    have h2 : (s'.1 - b) * (lam + 1 / (N : ℝ) + p ^ 2) ≤ (1 / 12 : ℝ) * x := by
      have hdb_le : s'.1 - b ≤ η * x * e := by
        have heq : s'.1 - b = η * x * e - η * lam * b := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
        have hnn : 0 ≤ η * lam * b := mul_nonneg (mul_nonneg hη0.le hlam0.le) (by linarith only [hb_lo])
        linarith only [heq, hnn]
      have hsmall : η * (lam + 1 / (N : ℝ) + p ^ 2) ≤ 1 / 12 := by
        have hlam1 : lam ≤ 1 / 100 :=
          le_trans (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ))) hlamN
        have hN_200 : 1 / (N : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hN_ge])
        have hp2_36 : p ^ 2 ≤ 1 / 36 := by nlinarith only [hp_pos, hp_lt6]
        have hm := mul_le_mul_of_nonneg_right hη1 (by positivity : 0 ≤ lam + 1 / (N : ℝ) + p ^ 2)
        linarith only [hm, hlam1, hN_200, hp2_36]
      have hm1 := mul_le_mul_of_nonneg_right hdb_le (by positivity : 0 ≤ lam + 1 / (N : ℝ) + p ^ 2)
      have hxe_le : e * x ≤ x := by
        have hm := mul_le_mul_of_nonneg_right he1 hx_nn; linarith only [hm]
      have hm2 := mul_le_mul_of_nonneg_right hsmall hx_nn
      have hm3 := mul_le_mul_of_nonneg_left hxe_le (by positivity : 0 ≤ η * (lam + 1 / (N : ℝ) + p ^ 2))
      linarith only [hm1, hm2, hm3,
        show (η * x * e) * (lam + 1 / (N : ℝ) + p ^ 2) = η * (lam + 1 / (N : ℝ) + p ^ 2) * (e * x) by ring]
    have hce_x := mul_le_mul_of_nonneg_right hpb.2.2.1.le hx_nn
    linarith only [h1, h2, hce_x,
      show s'.1 * (lam + 1 / (N : ℝ) + p ^ 2) =
        b * (lam + 1 / (N : ℝ) + p ^ 2) + (s'.1 - b) * (lam + 1 / (N : ℝ) + p ^ 2) by ring]
  have he'_ge : grokCe N * grokEst N lam s'.1 (attnProb N s'.1) s'.2.1 ≤
      1 - s'.2.1 * attnProb N s'.1 - s'.2.2 :=
    est_lower_step_scalar hN hη0 hη1 hlam0 hlam (by linarith only [hb_lo]) (by linarith only [hb_ltL])
      (by linarith only [hw_lo]) hw_hi he0 he1 rfl rfl (by linarith only [hp_lt6]) hp'_half hwp hce_e
      (Or.inl ⟨hbb', hb'_ub, hdb_cond⟩) rfl rfl rfl rfl
  have he'_nn : 0 ≤ 1 - s'.2.1 * attnProb N s'.1 - s'.2.2 := by
    have hnum_nn : 0 ≤ lam * (1 + s'.2.1 * attnProb N s'.1 * (1 - attnProb N s'.1) * s'.1) :=
      mul_nonneg hlam0.le (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg hw'_nn (attnProb_pos hN2 s'.1).le)
          (by linarith only [attnProb_lt_one hN2 s'.1])) (by linarith only [hb'_lo])))
    have hest_nn : 0 ≤ grokEst N lam s'.1 (attnProb N s'.1) s'.2.1 :=
      div_nonneg hnum_nn (by unfold grokD; positivity)
    have hce_nn := mul_nonneg (by linarith only [hpb.2.1] : 0 ≤ grokCe N) hest_nn
    linarith only [hce_nn, he'_ge]
  have he'_le1 : 1 - s'.2.1 * attnProb N s'.1 - s'.2.2 ≤ 1 := by
    linarith only [hm'_nn, mul_nonneg hw'_nn (attnProb_pos hN2 s'.1).le]
  exact ⟨⟨hb'_lo, hw'_nn, hm'_nn, hm'_le1, he'_nn, he'_le1, hb'_w2, hw2_ub', he'_ge⟩, by linarith only [hdb_step], hp'_half⟩

/-- Phase-3 invariant: permanently locks `b ≥ b_tgt` and `w ≥ √b_tgt` (forcing `p ≤ 1/√b_tgt < 1/2`!). -/
def InP3Inv (N : ℕ) (lam : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
  let (b, w, m) := s
  let p := attnProb N b
  let e := 1 - w * p - m
  grokBtgt N ≤ b ∧ Real.sqrt (grokBtgt N) ≤ w ∧ b ≤ Real.log (N : ℝ) + 4 ∧
  0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ e ∧ e ≤ 1 ∧
  grokCe N * grokEst N lam b p w ≤ e

/-- Phase-3 1-step preservation (`InP3Inv` AND upper ceiling `e ≤ grokEhi N lam` + contraction!). -/
lemma phase3_step {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000)
    {s : ℝ × ℝ × ℝ} (hs : InP3Inv N lam s) :
    let s' := attnGrokRedStep N N η lam s
    let e := 1 - s.2.1 * attnProb N s.1 - s.2.2
    let e' := 1 - s'.2.1 * attnProb N s'.1 - s'.2.2
    InP3Inv N lam s' ∧
    e' ≤ (1 - η / (4 * Real.log (N : ℝ))) * e + (5 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by
  intro s' e e'
  rcases s with ⟨b, w, m⟩
  rcases hs with ⟨hb_ge, hw_ge, hb_hi, hm0, hm1, he0, he1, hce_e⟩
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  have hlam2 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100 := by
    have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hbt_gt4 : (4 : ℝ) < grokBtgt N := hpb.2.2.2.2.2.1
  have hbt_ltL : grokBtgt N < Real.log (N : ℝ) := hpb.2.2.2.2.2.2.2.1
  have hsbt_gt2 : (2 : ℝ) < Real.sqrt (grokBtgt N) := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hlamN : lam * (N : ℝ) ≤ 1 / 100 := by nlinarith
  have h1ηlam_pos : 0 < 1 - η * lam := by nlinarith
  set p := attnProb N b
  set x := w * p * (1 - p)
  set D := grokD N lam p w
  have hp_pos : 0 < p := attnProb_pos hN2 b
  have hp_lo : grokPtgt N ≤ p := (hpb.2.2.2.2.2.2.2.2.2 b).mpr hb_ge
  have hwp : w * p ≤ 1 := by linarith
  have hp_half : p ≤ 1 / 2 := by
    have : 2 * p ≤ 1 := by nlinarith
    linarith
  have hw_pos : 0 < w := by linarith
  have hw_hi : w ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have h1 : w * grokPtgt N ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_left hp_lo hw_pos.le
      linarith
    unfold grokPtgt at h1
    rw [mul_one_div, div_le_one (by positivity)] at h1
    exact h1
  have hx_nn : 0 ≤ x := mul_nonneg (mul_nonneg hw_pos.le hp_pos.le) (by linarith)
  have hx_le1 : x ≤ 1 := by dsimp only [x]; nlinarith
  have hD_pos : 0 < D := by dsimp only [D, grokD]; positivity
  -- 1. `w' ≥ √b_tgt`!
  have hw'_ge : Real.sqrt (grokBtgt N) ≤ s'.2.1 := by
    dsimp only [s', attnGrokRedStep]
    by_cases hstrip : w ≤ Real.sqrt (grokBtgt N) / (1 - (1 / 4 : ℝ) * lam)
    · have hdw := w_drift_pos_at_sqrt_btgt hN hlam0 hlam2 hb_ge hp_lo hp_half hw_ge hstrip hwp
      have : lam * w < p * e := lt_of_lt_of_le hdw (mul_le_mul_of_nonneg_left hce_e hp_pos.le)
      nlinarith
    · push_neg at hstrip
      have hlam_pos : 0 < 1 - (1 / 4 : ℝ) * lam := by
        have : lam ≤ 1 / 100 := le_trans (le_mul_of_one_le_right hlam0.le (by linarith : (1 : ℝ) ≤ (N : ℝ))) hlamN
        linarith
      have h1 : Real.sqrt (grokBtgt N) ≤ (1 - (1 / 4 : ℝ) * lam) * w := by
        have := (div_lt_iff₀ hlam_pos).mp hstrip; linarith
      have h2 : (1 - (1 / 4 : ℝ) * lam) * w ≤ (1 - η * lam) * w :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hη1, hlam0]) hw_pos.le
      have h3 : 0 ≤ η * p * e := mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0
      linarith
  -- 2. `b' ≥ b_tgt`!
  have hb'_ge : grokBtgt N ≤ s'.1 := by
    dsimp only [s', attnGrokRedStep]
    by_cases hstrip : b ≤ grokBtgt N / (1 - (1 / 4 : ℝ) * lam)
    · have hlam1 : lam ≤ 1 / 100 :=
        le_trans (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ))) hlamN
      have hlamL : lam * Real.log (N : ℝ) ≤ 1 / (1000 * (N : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 10 * Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hL]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam0.le hN_pos.le)
        linarith only [h2, hlam2]
      -- Direct check: for `b ∈ [b_tgt, b_tgt / (1 - lam/4)]`, `p ≤ p_tgt + 1/(1000 N)`!
      have hp_ub_strip : p ≤ grokPtgt N + 1 / (1000 * (N : ℝ)) := by
        have h1 : b - grokBtgt N ≤ lam * grokBtgt N / 2 := by
          have hm := (le_div_iff₀ (by linarith only [hlam1, hlam0] : 0 < 1 - (1 / 4 : ℝ) * lam)).mp hstrip
          have h2b : b ≤ 2 * grokBtgt N := by
            have := mul_le_mul_of_nonneg_right (by linarith only [hlam1] : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) * lam)
              (by linarith only [hb_ge, hbt_gt4] : 0 ≤ b)
            linarith only [hm, this]
          have h3 := mul_le_mul_of_nonneg_left h2b (by positivity : 0 ≤ (1 / 4 : ℝ) * lam)
          linarith only [hm, h3]
        have h2 := (abs_le.mp (attnProb_sub_abs_le hN2 (grokBtgt N) b)).2
        rw [hpb.2.2.2.2.2.2.2.2.1, abs_of_nonneg (by linarith only [hb_ge])] at h2
        have h3 : lam * grokBtgt N ≤ 1 / (1000 * (N : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_left hbt_ltL.le hlam0.le) hlamL
        have h4 : (1 / 4 : ℝ) * (lam * grokBtgt N / 2) ≤ 1 / (1000 * (N : ℝ)) := by
          have hnn : 0 ≤ 1 / (1000 * (N : ℝ)) := by positivity
          linarith only [h3, hnn]
        linarith only [h1, h2, h4]
      have hb'_pos_drift : lam * b < x * (grokCe N * grokEst N lam b p w) := by
        unfold grokEst
        rw [show x * (grokCe N * (lam * (1 + x * b) / D)) =
          lam * (grokCe N * x * (1 + x * b)) / D by ring, lt_div_iff₀ hD_pos, mul_assoc]
        apply mul_lt_mul_of_pos_left _ hlam0
        have hfac : grokCe N * x * (1 + x * b) - b * D =
            grokCe N * x - b * (lam + 1 / (N : ℝ) + p ^ 2) - (1 - grokCe N) * x ^ 2 * b := by
          dsimp only [D, grokD, x]; ring
        have hquart : (1 - grokCe N) * x ^ 2 * b ≤ (1 / 4 : ℝ) * x := by
          rw [show 1 - grokCe N = 1 / (4 * (1 + Real.log (N : ℝ))) by unfold grokCe; ring]
          have hxb : x * b ≤ Real.log (N : ℝ) + 1 := by
            have := x_mul_b_le_one_add_log hN2 (by linarith only [hb_ge, hbt_gt4]) hw_pos.le hwp
            dsimp only [x, p]; linarith only [this]
          calc 1 / (4 * (1 + Real.log (N : ℝ))) * x ^ 2 * b
              = x * ((x * b) / (4 * (1 + Real.log (N : ℝ)))) := by ring
            _ ≤ x * (1 / 4) := mul_le_mul_of_nonneg_left
                (by rw [div_le_div_iff₀ (by linarith only [hL]) (by norm_num)]; linarith only [hxb]) hx_nn
            _ = (1 / 4 : ℝ) * x := by ring
        have hp_le6 : p ≤ 1 / 6 := by
          have hsq33 : (33 / 10 : ℝ) < Real.sqrt (Real.log (N : ℝ)) := by
            rw [Real.lt_sqrt (by norm_num)]; linarith only [hL]
          have hpt_533 : grokPtgt N ≤ 5 / 33 := by
            unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsq33]
          have hN_66 : 1 / (1000 * (N : ℝ)) ≤ 1 / 66 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith only [hN_ge])
          linarith only [hp_ub_strip, hpt_533, hN_66]
        have hpb_sb : p * Real.sqrt (grokBtgt N) ≤ 51 / 100 := by
          have hsL_nn : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
          have hsL_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
            nlinarith only [Real.sq_sqrt hL_pos.le, hsL_nn, hL]
          have hLN : Real.log (N : ℝ) ≤ (N : ℝ) := by
            nlinarith only [log_sq_le_N hN, hL]
          have hpt_eq : grokPtgt N * Real.sqrt (Real.log (N : ℝ)) = 1 / 2 := by
            unfold grokPtgt; field_simp [(Real.sqrt_pos.mpr hL_pos).ne']
          have htail : (1 / (1000 * (N : ℝ))) * Real.sqrt (Real.log (N : ℝ)) ≤ 1 / 100 := by
            rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith only [hsL_le, hLN, hN_ge]
          have hm1 := mul_le_mul_of_nonneg_right hp_ub_strip hsL_nn
          have hm2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbt_ltL.le) hp_pos.le
          linarith only [hm1, hm2, hpt_eq, htail]
        have hlin2 : b * p ^ 2 ≤ (65 / 100 : ℝ) * x := by
          have h1 : b ≤ (101 / 100 : ℝ) * grokBtgt N := by
            have hm := (le_div_iff₀ (by linarith only [hlam1, hlam0] : 0 < 1 - (1 / 4 : ℝ) * lam)).mp hstrip
            have hcoef : (100 / 101 : ℝ) ≤ 1 - (1 / 4 : ℝ) * lam := by linarith only [hlam1]
            have := mul_le_mul_of_nonneg_right hcoef (by linarith only [hb_ge, hbt_gt4] : 0 ≤ b)
            linarith only [hm, this]
          have h2 : grokBtgt N * p ^ 2 ≤ (p * Real.sqrt (grokBtgt N) / (1 - p)) * x := by
            have h1p_pos : 0 < 1 - p := by linarith only [hp_le6]
            calc grokBtgt N * p ^ 2 = (p * Real.sqrt (grokBtgt N) / (1 - p)) *
                  (Real.sqrt (grokBtgt N) * p * (1 - p)) := by
                  have hsq := Real.sq_sqrt (by linarith only [hbt_gt4] : 0 ≤ grokBtgt N)
                  field_simp [h1p_pos.ne']
                  exact hsq.symm
              _ ≤ (p * Real.sqrt (grokBtgt N) / (1 - p)) * x := by
                  apply mul_le_mul_of_nonneg_left _
                    (div_nonneg (mul_nonneg hp_pos.le (Real.sqrt_nonneg _)) h1p_pos.le)
                  dsimp only [x]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw_ge hp_pos.le) h1p_pos.le
          have h3 : p * Real.sqrt (grokBtgt N) / (1 - p) ≤ 62 / 100 := by
            rw [div_le_div_iff₀ (by linarith only [hp_le6]) (by norm_num)]
            linarith only [hpb_sb, hp_le6]
          have hm1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
          have hm2 := mul_le_mul_of_nonneg_right h3 hx_nn
          linarith only [hm1, h2, hm2, hx_nn]
        have hlin1 : b * (lam + 1 / (N : ℝ)) < (1 / 20 : ℝ) * x := by
          have hb_101L : b ≤ (101 / 100 : ℝ) * Real.log (N : ℝ) := by
            have hm := (le_div_iff₀ (by linarith only [hlam1, hlam0] : 0 < 1 - (1 / 4 : ℝ) * lam)).mp hstrip
            have hcoef : (100 / 101 : ℝ) ≤ 1 - (1 / 4 : ℝ) * lam := by linarith only [hlam1]
            have := mul_le_mul_of_nonneg_right hcoef (by linarith only [hb_ge, hbt_gt4] : 0 ≤ b)
            linarith only [hm, this, hbt_ltL]
          have hls : lam + 1 / (N : ℝ) ≤ (101 / 100 : ℝ) / (N : ℝ) := by
            rw [show (101 / 100 : ℝ) / (N : ℝ) = (1 / 100) / (N : ℝ) + 1 / (N : ℝ) by ring]
            linarith only [show lam ≤ (1 / 100) / (N : ℝ) by rw [le_div_iff₀ hN_pos]; linarith only [hlamN]]
          have hbl : b * (lam + 1 / (N : ℝ)) ≤ 2 * Real.log (N : ℝ) / (N : ℝ) := by
            have hm := mul_le_mul hb_101L hls (by positivity) (by linarith only [hL])
            have hcmp : ((101 / 100 : ℝ) * Real.log (N : ℝ)) * ((101 / 100 : ℝ) / (N : ℝ)) ≤
                2 * Real.log (N : ℝ) / (N : ℝ) := by
              rw [show ((101 / 100 : ℝ) * Real.log (N : ℝ)) * ((101 / 100 : ℝ) / (N : ℝ)) =
                ((101 / 100 : ℝ) * (101 / 100 : ℝ) * Real.log (N : ℝ)) / (N : ℝ) by ring]
              exact div_le_div_of_nonneg_right (by linarith only [hL]) hN_pos.le
            exact le_trans hm hcmp
          have hx_lo : 5 / (6 * Real.log (N : ℝ)) ≤ x := by
            dsimp only [x]
            have hpt_lb : 1 / (2 * Real.log (N : ℝ)) ≤ grokPtgt N := by
              unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsL_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
                nlinarith only [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ)), hL]
              linarith only [hsL_le]
            have hm1 := mul_le_mul hsbt_gt2.le (le_trans hpt_lb hp_lo) (by positivity) (Real.sqrt_nonneg _)
            have hm2 := mul_le_mul hm1 (by linarith only [hp_le6] : (5 / 6 : ℝ) ≤ 1 - p) (by norm_num)
              (mul_nonneg (Real.sqrt_nonneg _) hp_pos.le)
            have hm3 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hw_ge hp_pos.le) (by linarith only [hp_le6] : 0 ≤ 1 - p)
            linarith only [hm2, hm3,
              show (2 : ℝ) * (1 / (2 * Real.log (N : ℝ))) * (5 / 6 : ℝ) = 5 / (6 * Real.log (N : ℝ)) by ring]
          have hcmp : 2 * Real.log (N : ℝ) / (N : ℝ) < (1 / 20 : ℝ) * (5 / (6 * Real.log (N : ℝ))) := by
            rw [show (1 / 20 : ℝ) * (5 / (6 * Real.log (N : ℝ))) = 1 / (24 * Real.log (N : ℝ)) by ring,
                div_lt_div_iff₀ hN_pos (by positivity)]
            have hsq := log_sq_le_N hN
            nlinarith only [hsq, hL]
          linarith only [hbl, hcmp, hx_lo]
        have hce_x := mul_le_mul_of_nonneg_right hpb.2.1.le hx_nn
        linarith only [hfac, hce_x, hquart, hlin1, hlin2, hx_nn]
      have : lam * b < x * e := lt_of_lt_of_le hb'_pos_drift (mul_le_mul_of_nonneg_left hce_e hx_nn)
      have hlam_pos : 0 < η * (x * e - lam * b) := mul_pos hη0 (by linarith only [this])
      have heq : (1 - η * lam) * b + η * w * p * (1 - p) * e - b = η * (x * e - lam * b) := by
        dsimp only [x]; ring
      linarith only [hb_ge, hlam_pos, heq]
    · push_neg at hstrip
      have hlam_pos : 0 < 1 - (1 / 4 : ℝ) * lam := by
        have hlam1 : lam ≤ 1 / 100 :=
          le_trans (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ))) hlamN
        linarith only [hlam1]
      have h1 : grokBtgt N ≤ (1 - (1 / 4 : ℝ) * lam) * b := by
        have hm := (div_lt_iff₀ hlam_pos).mp hstrip; linarith only [hm]
      have h2 : (1 - (1 / 4 : ℝ) * lam) * b ≤ (1 - η * lam) * b :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hη1, hlam0]) (by linarith only [hb_ge, hbt_gt4])
      have h3 : 0 ≤ η * w * p * (1 - p) * e :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw_pos.le) hp_pos.le) (by linarith only [hp_half])) he0
      linarith only [h1, h2, h3]
  have hm'_nn : 0 ≤ s'.2.2 := by
    dsimp only [s', attnGrokRedStep]; exact add_nonneg (mul_nonneg h1ηlam_pos.le hm0) (mul_nonneg (div_nonneg hη0.le hN_pos.le) he0)
  have hm'_le1 : s'.2.2 ≤ 1 := by
    dsimp only [s', attnGrokRedStep]
    have hηN : η / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith only [hη1, hN_ge]
    have hle_e : e ≤ 1 - m := by dsimp only [e]; linarith only [mul_nonneg hw_pos.le hp_pos.le]
    have hstep : (η / (N : ℝ)) * e ≤ 1 - m :=
      (mul_le_mul hηN hle_e he0 (by norm_num)).trans (by linarith only [hle_e])
    have hdec : (1 - η * lam) * m ≤ m := by
      have : 0 ≤ η * lam * m := mul_nonneg (mul_nonneg hη0.le hlam0.le) hm0
      linarith only [this]
    linarith only [hstep, hdec]
  have hp'_half : attnProb N s'.1 ≤ 1 / 2 := by
    have hbt_gt : (5.5 : ℝ) < grokBtgt N := by linarith only [hL, hpb.2.2.2.2.2.2.1]
    have hsbt_23 : (23 / 10 : ℝ) < Real.sqrt (grokBtgt N) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith only [hbt_gt]
    have hp_44 : p < 10 / 23 := by
      have h1 : (23 / 10 : ℝ) * p < w * p :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le hsbt_23 hw_ge) hp_pos
      linarith only [h1, hwp]
    have hdb : s'.1 - b ≤ 1 / 4 := by
      have h1 : s'.1 - b = η * x * e - η * lam * b := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
      have h2 := mul_le_mul (mul_le_mul hη1 hx_le1 hx_nn (by norm_num)) he1 he0 (by norm_num)
      have h3 : 0 ≤ η * lam * b := mul_nonneg (mul_nonneg hη0.le hlam0.le) (by linarith only [hb_ge, hbt_gt4])
      linarith only [h1, h2, h3]
    have hdp := (abs_le.mp (attnProb_sub_abs_le hN2 b s'.1)).2
    by_cases hle : b ≤ s'.1
    · rw [abs_of_nonneg (by linarith only [hle])] at hdp
      linarith only [hp_44, hdb, hdp]
    · push_neg at hle
      linarith only [hp_44, attnProb_mono hN2 hle.le]
  have hb'_hi : s'.1 ≤ Real.log (N : ℝ) + 4 := by
    -- `b' ≤ log(N - 1) ≤ log N < log N + 4` from `p' ≤ 1/2`!!
    have hden := attnProb_den_pos hN2 s'.1
    have : attnProb N s'.1 ≤ 1 / 2 := hp'_half
    rw [attnProb, div_le_div_iff₀ hden (by norm_num)] at this
    have hexp_le : Real.exp s'.1 ≤ (N : ℝ) := by linarith only [this]
    have hb_leL : s'.1 ≤ Real.log (N : ℝ) := by
      rw [← Real.exp_le_exp, Real.exp_log hN_pos]; exact hexp_le
    linarith only [hb_leL]
  have he'_ge : grokCe N * grokEst N lam s'.1 (attnProb N s'.1) s'.2.1 ≤ e' :=
    est_lower_step_scalar hN hη0 hη1 hlam0 hlam (by linarith only [hb_ge, hbt_gt4]) hb_hi hw_pos hw_hi he0 he1
      rfl rfl hp_half hp'_half hwp hce_e (Or.inr hp_lo) rfl rfl rfl rfl
  have he'_nn : 0 ≤ e' := by
    have hnum_nn : 0 ≤ lam * (1 + s'.2.1 * attnProb N s'.1 * (1 - attnProb N s'.1) * s'.1) :=
      mul_nonneg hlam0.le (add_nonneg zero_le_one
        (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hsbt_gt2, hw'_ge])
          (attnProb_pos hN2 s'.1).le) (by linarith only [attnProb_lt_one hN2 s'.1]))
          (by linarith only [hbt_gt4, hb'_ge])))
    have hest_nn : 0 ≤ grokEst N lam s'.1 (attnProb N s'.1) s'.2.1 :=
      div_nonneg hnum_nn (by unfold grokD; positivity)
    have hce_nn := mul_nonneg (by linarith only [hpb.2.1] : 0 ≤ grokCe N) hest_nn
    linarith only [hce_nn, he'_ge]
  have he'_le1 : e' ≤ 1 := by
    dsimp only [e']; linarith only [hm'_nn, mul_nonneg (by linarith only [hsbt_gt2, hw'_ge] : 0 ≤ s'.2.1) (attnProb_pos hN2 s'.1).le]
  -- 3. Exact Phase-3 residual contraction!
  have he'_contr : e' ≤ (1 - η / (4 * Real.log (N : ℝ))) * e + (5 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by
    have hD_lo : 1 / (4 * Real.log (N : ℝ)) ≤ D := by
      have hp2 := pow_le_pow_left₀ hpb.2.2.2.1.le hp_lo 2
      have heq : grokPtgt N ^ 2 = 1 / (4 * Real.log (N : ℝ)) := by
        unfold grokPtgt; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_pos.le]; ring
      dsimp only [D, grokD]; linarith only [hp2, heq, sq_nonneg x, hlam0, hN_pos, one_div_pos.mpr hN_pos]
    have hlin : e' = (1 - η * D) * e + η * lam * (1 + x * b) -
        (s'.2.1 - w) * (attnProb N s'.1 - p) -
        w * (attnProb N s'.1 - p - p * (1 - p) * (s'.1 - b)) := by
      have hm_eq : m = 1 - w * p - e := by linarith only [show e = 1 - w * p - m from rfl]
      dsimp only [e', s', attnGrokRedStep, D, grokD, x, p, e]; rw [hm_eq]; ring
    have hxb_le : 1 + x * b ≤ 2 + Real.log (N : ℝ) := by
      linarith only [x_mul_b_le_one_add_log hN2 (by linarith only [hb_ge, hbt_gt4]) hw_pos.le hwp]
    have hneg_quad : -((s'.2.1 - w) * (attnProb N s'.1 - p) +
        w * (attnProb N s'.1 - p - p * (1 - p) * (s'.1 - b))) ≤
        (1 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by
      have hRp := attnProb_taylor2_bounds hN2 b s'.1
      by_cases hbw_pos : b ≤ s'.1 ∧ w ≤ s'.2.1
      · have h1 : 0 ≤ (s'.2.1 - w) * (attnProb N s'.1 - p) :=
          mul_nonneg (by linarith only [hbw_pos.2]) (by linarith only [attnProb_mono hN2 hbw_pos.1])
        have h2 : 0 ≤ w * (attnProb N s'.1 - p - p * (1 - p) * (s'.1 - b)) :=
          mul_nonneg hw_pos.le (hRp.2 hbw_pos.1 hp'_half)
        have hnn : 0 ≤ (1 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by positivity
        linarith only [h1, h2, hnn]
      · have hdb_abs : |s'.1 - b| ≤ η * (x * e + lam * b) := by
          have hb_nn : 0 ≤ b := by linarith only [hb_ge, hbt_gt4]
          rw [show s'.1 - b = η * (x * e - lam * b) by dsimp only [s', attnGrokRedStep, x, e, p]; ring,
              abs_mul, abs_of_pos hη0]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hx_nn he0), abs_of_nonneg (mul_nonneg hlam0.le hb_nn)])) hη0.le
        have hdw_abs : |s'.2.1 - w| ≤ η * (p * e + lam * w) := by
          rw [show s'.2.1 - w = η * (p * e - lam * w) by dsimp only [s', attnGrokRedStep, e, p]; ring,
              abs_mul, abs_of_pos hη0]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])) hη0.le
        have hb_nn : 0 ≤ b := by linarith only [hb_ge, hbt_gt4]
        have hdp_abs := attnProb_sub_abs_le hN2 b s'.1
        have hsb_le_L : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
          nlinarith only [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ)), hL]
        have hlam_L : lam * Real.log (N : ℝ) ≤ 1 / 100 := by
          have h1 : Real.log (N : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith only [hN_ge, hL]
          have h2 := mul_le_mul_of_nonneg_left h1 hlam0.le
          linarith only [h2, hlam2]
        have hprod_neg : -((s'.2.1 - w) * (attnProb N s'.1 - p)) ≤ (1 / 8 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by
          by_cases hbb : b ≤ s'.1
          · have hw_neg : s'.2.1 < w := by by_contra hw_ge'; exact hbw_pos ⟨hbb, by linarith only [hw_ge']⟩
            have hw_d : w - s'.2.1 ≤ η * lam * w := by
              have h1 : w - s'.2.1 = η * lam * w - η * p * e := by dsimp only [s', attnGrokRedStep, e, p]; ring
              have h2 : 0 ≤ η * p * e := by positivity
              linarith only [h1, h2]
            have hdp_le : attnProb N s'.1 - p ≤ (1 / 4 : ℝ) * (η * x * e) := by
              have := hdp_abs
              rw [abs_of_nonneg (by linarith only [attnProb_mono hN2 hbb]), abs_of_nonneg (by linarith only [hbb])] at this
              have h1 : s'.1 - b ≤ η * x * e := by
                have h2 : s'.1 - b = η * x * e - η * lam * b := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
                have h3 : 0 ≤ η * lam * b := mul_nonneg (mul_nonneg hη0.le hlam0.le) hb_nn
                linarith only [h2, h3]
              linarith only [this, h1]
            have hwx : w * x ≤ 2 * Real.log (N : ℝ) := by
              have h1 : w * x ≤ w := by
                have := mul_le_mul_of_nonneg_left hx_le1 hw_pos.le; linarith only [this]
              linarith only [h1, hw_hi, hsb_le_L]
            have hmul1 : (w - s'.2.1) * (attnProb N s'.1 - p) ≤ (η * lam * w) * ((1 / 4 : ℝ) * (η * x * e)) :=
              mul_le_mul hw_d hdp_le (by linarith only [attnProb_mono hN2 hbb]) (by positivity)
            have hmul2 : (η * lam) * (η * e) * (w * x) ≤ (η * lam) * (1 / 4) * (2 * Real.log (N : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith only [hη0, hη1, he0, he1] : η * e ≤ 1 / 4) (by positivity))
                hwx (by positivity) (by positivity)
            linarith only [hmul1, hmul2,
              show (η * lam * w) * ((1 / 4 : ℝ) * (η * x * e)) = (1 / 4 : ℝ) * ((η * lam) * (η * e) * (w * x)) by ring,
              show (1 / 4 : ℝ) * ((η * lam) * (1 / 4) * (2 * Real.log (N : ℝ))) = (1 / 8 : ℝ) * η * lam * Real.log (N : ℝ) by ring,
              show 0 ≤ η * lam by positivity]
          · push_neg at hbb
            have hb_d : b - s'.1 ≤ η * lam * b := by
              have h1 : b - s'.1 = η * lam * b - η * x * e := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
              have h2 : 0 ≤ η * x * e := by positivity
              linarith only [h1, h2]
            have hdp_le : p - attnProb N s'.1 ≤ (1 / 4 : ℝ) * (η * lam * b) := by
              have := hdp_abs
              rw [abs_of_nonpos (by linarith only [attnProb_mono hN2 hbb.le]), abs_of_neg (by linarith only [hbb])] at this
              linarith only [this, hb_d]
            have hdw_hi : |s'.2.1 - w| ≤ 1 / 4 := by
              have hlw : lam * w ≤ 1 / 2 := by
                have hw2L : w ≤ 2 * Real.log (N : ℝ) := by linarith only [hw_hi, hsb_le_L]
                have := mul_le_mul_of_nonneg_left hw2L hlam0.le
                linarith only [this, hlam_L]
              have hpe : p * e ≤ 1 / 2 := by
                have := mul_le_mul hp_half he1 he0 (by norm_num); linarith only [this]
              have hm := mul_le_mul hη1 (by linarith only [hlw, hpe] : p * e + lam * w ≤ 1)
                (by positivity) (by norm_num)
              linarith only [hdw_abs, hm]
            have h1 : -((s'.2.1 - w) * (attnProb N s'.1 - p)) = (s'.2.1 - w) * (p - attnProb N s'.1) := by ring
            have h2 : (s'.2.1 - w) * (p - attnProb N s'.1) ≤ |s'.2.1 - w| * (p - attnProb N s'.1) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [attnProb_mono hN2 hbb.le])
            have h3 := mul_le_mul hdw_hi hdp_le (by linarith only [attnProb_mono hN2 hbb.le]) (by norm_num)
            have h4 : (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (η * lam * b)) ≤ (1 / 16 : ℝ) * (η * lam * (Real.log (N : ℝ) + 4)) := by
              have := mul_le_mul_of_nonneg_left hb_hi (by positivity : 0 ≤ η * lam)
              linarith only [this]
            linarith only [h1, h2, h3, h4, show (0 : ℝ) ≤ η * lam by positivity,
              show (0 : ℝ) ≤ η * lam * Real.log (N : ℝ) by positivity]
        have hRp_neg : -(w * (attnProb N s'.1 - p - p * (1 - p) * (s'.1 - b))) ≤
            (1 / 8 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by
          by_cases hbb : b ≤ s'.1
          · have h1 := mul_nonneg hw_pos.le (hRp.2 hbb hp'_half)
            have h2 : 0 ≤ (1 / 8 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := by positivity
            linarith only [h1, h2]
          · push_neg at hbb
            have hb_d : b - s'.1 ≤ η * lam * b := by
              have h1 : b - s'.1 = η * lam * b - η * x * e := by dsimp only [s', attnGrokRedStep, x, e, p]; ring
              have h2 : 0 ≤ η * x * e := by positivity
              linarith only [h1, h2]
            have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (attnProb N s'.1 - p - p * (1 - p) * (s'.1 - b))) hw_pos.le
            have h2 := mul_le_mul_of_nonneg_left hRp.1 hw_pos.le
            have hsq : (s'.1 - b) ^ 2 ≤ (η * lam * b) ^ 2 := by
              have hm := mul_le_mul hb_d hb_d (by linarith only [hbb]) (mul_nonneg (mul_nonneg hη0.le hlam0.le) hb_nn)
              linarith only [hm, show (s'.1 - b) ^ 2 = (b - s'.1) * (b - s'.1) by ring,
                show (η * lam * b) ^ 2 = (η * lam * b) * (η * lam * b) by ring]
            have hlam_wb : w * (lam * b) ≤ 1 / 2 := by
              have hb2L : b ≤ 2 * Real.log (N : ℝ) := by linarith only [hb_hi, hL]
              have hw2L : w ≤ 2 * Real.log (N : ℝ) := by linarith only [hw_hi, hsb_le_L]
              have hwb : w * b ≤ 4 * (1 + Real.log (N : ℝ)) ^ 2 := by
                have hm := mul_le_mul hw2L hb2L hb_nn (by positivity)
                nlinarith only [hm, hL]
              have hlam4 : lam * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100 := by
                have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlam0.le (by linarith only [hN_ge] : (1 : ℝ) ≤ (N : ℝ)))
                  (sq_nonneg (1 + Real.log (N : ℝ)))
                linarith only [this, hlam2]
              have := mul_le_mul_of_nonneg_left hwb hlam0.le
              linarith only [this, hlam4]
            have h3 : (1 / 8 : ℝ) * w * (η * lam * b) ^ 2 ≤ (1 / 64 : ℝ) * (η * lam * (Real.log (N : ℝ) + 4)) := by
              have hm1 := mul_le_mul hη1 hlam_wb (mul_nonneg hw_pos.le (mul_nonneg hlam0.le hb_nn)) (by norm_num)
              have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (mul_nonneg hη0.le hlam0.le) hb_nn)
              have hm3 := mul_le_mul_of_nonneg_left hb_hi (mul_nonneg hη0.le hlam0.le)
              linarith only [hm2, hm3,
                show (1 / 8 : ℝ) * w * (η * lam * b) ^ 2 = (1 / 8 : ℝ) * (η * (w * (lam * b)) * (η * lam * b)) by ring]
            have h4 : (1 / 8 : ℝ) * w * (s'.1 - b) ^ 2 ≤ (1 / 8 : ℝ) * w * (η * lam * b) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            linarith only [h1, h2, h3, h4, show (0 : ℝ) ≤ η * lam by positivity,
              show (0 : ℝ) ≤ η * lam * Real.log (N : ℝ) by positivity]
        linarith only [hprod_neg, hRp_neg]
    have hD_e : (1 - η * D) * e ≤ (1 - η / (4 * Real.log (N : ℝ))) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      have : η / (4 * Real.log (N : ℝ)) ≤ η * D := by
        calc η / (4 * Real.log (N : ℝ)) = η * (1 / (4 * Real.log (N : ℝ))) := by ring
          _ ≤ η * D := mul_le_mul_of_nonneg_left hD_lo hη0.le
      linarith only [this]
    have hxb_mul := mul_le_mul_of_nonneg_left hxb_le (mul_nonneg hη0.le hlam0.le)
    linarith only [hlin, hD_e, hxb_mul, hneg_quad,
      show η * lam * (1 + x * b) = η * lam * (1 + x * b) by rfl]
  exact ⟨⟨hb'_ge, hw'_ge, hb'_hi, hm'_nn, hm'_le1, he'_nn, he'_le1, he'_ge⟩, he'_contr⟩

set_option maxHeartbeats 800000 in
/-- **Autonomous End-to-End 3-Phase Grokking Theorem** on the full `(N + 2)`-parameter
coupled softmax-attention vs. lookup-memorizer system `attnGrokFullStep N N η lam`,
starting from **exact zero** `(0, 0, fun _ => 0)` with zero proxy or ODE hypotheses! -/
theorem attnGrokFull_autonomous_three_phase_grokking {N : ℕ} (hN : 65536 ≤ N) {η lam : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam)
    (hlam : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 ≤ 1 / 100000) :
    ∃ t₁ t₂ t₃ t₄ : ℕ,
      t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧
      (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      ((t₂ - t₁ : ℕ) : ℝ) ≤ 320 * (7 + Real.log (N : ℝ)) / (η * lam) + 2 ∧
      ((t₃ - t₂ : ℕ) : ℝ) ≤
        4 * Real.log (N : ℝ) / η *
          Real.log (1 / (lam * Real.log (N : ℝ) * (2 + Real.log (N : ℝ)))) + 1 ∧
      ((t₄ - t₃ : ℕ) : ℝ) ≤ 6 / (η * lam) + 1 ∧
      let f₁ := (attnGrokFullStep N N η lam)^[t₁] (0, 0, fun _ => 0)
      let f₄ := (attnGrokFullStep N N η lam)^[t₄] (0, 0, fun _ => 0)
      -- Phase 1: fast memorization (`trainLoss ≤ 1/32`)
      redTrainLoss N ((attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (3 / 4 : ℝ) ≤ f₁.2.2 ⟨0, by omega⟩ ∧
      -- Phase 2: `Ω(1 / (η λ))` delayed-generalization plateau (`testLoss > 1/8`)
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let fk := (attnGrokFullStep N N η lam)^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss N fk.1 fk.2.1) ∧
      -- Phase 3: autonomous grokking (`testLoss ≤ 1/50`)
      attnGrokTestLoss N f₄.1 f₄.2.1 ≤ 1 / 50 := by
  have hpb := grok_params_bounds hN
  have hL : (11 : ℝ) < Real.log (N : ℝ) := hpb.1
  have hL_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2 : 2 ≤ N := by omega
  have hlam2 : lam * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 ≤ 1 / 100 := by
    have : (1 : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have hlamN : lam * (N : ℝ) ≤ 1 / 100 := by nlinarith
  have hηlam_le1 : η * lam ≤ 1 := by nlinarith
  -- === Phase 1 ===
  obtain ⟨t₁, ht₁_bd, hm₁_lo, hm₁_hi, hb₁_lo, hb₁_hi, hw₁_0, hw₁_1, hb₁_w2, hw₁_ub, he₁_lo, hce₁, htr₁⟩ :=
    phase1_exit hN hη0 hη1 hlam0 hlam2
  set s₁ := (attnGrokRedStep N N η lam)^[t₁] (0, 0, 0)
  have hs₁_p2 : InP2Inv N lam s₁ :=
    ⟨hb₁_lo, hw₁_0, by linarith, by linarith, by linarith,
     by linarith [mul_nonneg hw₁_0 (attnProb_pos hN2 s₁.1).le], hb₁_w2, hw₁_ub, hce₁⟩
  -- === Phase 2: `β` escapes to `p ≥ grokPtgt N` ===
  let K2a : ℕ := Nat.ceil (2240 / (η * lam))
  let K2b : ℕ := Nat.ceil (320 * Real.log (N : ℝ) / (η * lam))
  let K2 : ℕ := K2a + K2b
  have hex2 : ∃ k ≤ K2, grokPtgt N ≤ attnProb N ((attnGrokRedStep N N η lam)^[k] s₁).1 := by
    by_contra hnone; push_neg at hnone
    have hall : ∀ k ≤ K2,
        InP2Inv N lam ((attnGrokRedStep N N η lam)^[k] s₁) ∧
        (k < K2 →
          ((attnGrokRedStep N N η lam)^[k] s₁).1 +
            (η * lam / 320) * min ((attnGrokRedStep N N η lam)^[k] s₁).1 1 ≤
          ((attnGrokRedStep N N η lam)^[k + 1] s₁).1) := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨hs₁_p2, fun h0 => ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_zero_apply]
        exact (phase2_step_and_escape hN hη0 hη1 hlam0 hlam hs₁_p2 (hnone 0 (Nat.zero_le _))).2.1
      | succ k ih =>
        have hprev := (ih (by omega)).1
        have hstep := phase2_step_and_escape hN hη0 hη1 hlam0 hlam hprev (hnone k (by omega))
        refine ⟨by rw [Function.iterate_succ_apply']; exact hstep.1, fun hk' => ?_⟩
        rw [Function.iterate_succ_apply' _ (k + 1)]
        exact (phase2_step_and_escape hN hη0 hη1 hlam0 hlam
          (by rw [Function.iterate_succ_apply']; exact hstep.1) (hnone (k + 1) (by omega))).2.1
    have hge1 : (1 : ℝ) ≤ ((attnGrokRedStep N N η lam)^[K2a] s₁).1 := by
      by_contra hlt; push_neg at hlt
      have hlin_a : ∀ j ≤ K2a, (1 / 8 : ℝ) + (j : ℝ) * (η * lam / 2560) ≤
          ((attnGrokRedStep N N η lam)^[j] s₁).1 := by
        intro j
        induction j with
        | zero => intro _; simpa using hb₁_lo
        | succ j ih =>
          intro hj
          have hih := ih (by omega)
          have hst := (hall j (by omega)).2 (by omega)
          have hmin : (1 / 8 : ℝ) ≤ min ((attnGrokRedStep N N η lam)^[j] s₁).1 1 :=
            le_min (hall j (by omega)).1.1 (by norm_num)
          have hmul := mul_le_mul_of_nonneg_left hmin (show 0 ≤ η * lam / 320 by positivity)
          push_cast; linarith
      have hc := hlin_a K2a le_rfl
      have hceil : 2240 / (η * lam) ≤ (K2a : ℝ) := Nat.le_ceil _
      have : (7 / 8 : ℝ) ≤ (K2a : ℝ) * (η * lam / 2560) := by
        have := mul_le_mul_of_nonneg_right hceil (show 0 ≤ η * lam / 2560 by positivity)
        linarith [show 2240 / (η * lam) * (η * lam / 2560) = 7 / 8 by field_simp [hη0.ne', hlam0.ne']; ring]
      linarith
    have hlin_b : ∀ j ≤ K2b, (1 : ℝ) + (j : ℝ) * (η * lam / 320) ≤
        ((attnGrokRedStep N N η lam)^[K2a + j] s₁).1 := by
      intro j
      induction j with
      | zero => intro _; simpa using hge1
      | succ j ih =>
        intro hj
        have hih := ih (by omega)
        have hst := (hall (K2a + j) (by omega)).2 (by omega)
        have hnn : (0 : ℝ) ≤ (j : ℝ) * (η * lam / 320) := by positivity
        have hmin : (1 : ℝ) ≤ min ((attnGrokRedStep N N η lam)^[K2a + j] s₁).1 1 :=
          le_min (by linarith) le_rfl
        have hmul := mul_le_mul_of_nonneg_left hmin (show 0 ≤ η * lam / 320 by positivity)
        rw [show K2a + (j + 1) = (K2a + j) + 1 by omega]
        push_cast; linarith
    have hc := hlin_b K2b le_rfl
    have hceil : 320 * Real.log (N : ℝ) / (η * lam) ≤ (K2b : ℝ) := Nat.le_ceil _
    have hgeL : Real.log (N : ℝ) ≤ (K2b : ℝ) * (η * lam / 320) := by
      have := mul_le_mul_of_nonneg_right hceil (show 0 ≤ η * lam / 320 by positivity)
      linarith [show 320 * Real.log (N : ℝ) / (η * lam) * (η * lam / 320) = Real.log (N : ℝ) by
        field_simp [hη0.ne', hlam0.ne']]
    have hltL : ((attnGrokRedStep N N η lam)^[K2] s₁).1 < Real.log (N : ℝ) := by
      have hno := hnone K2 le_rfl
      have : ((attnGrokRedStep N N η lam)^[K2] s₁).1 < grokBtgt N := by
        by_contra hge; push_neg at hge; linarith [hpb.2.2.2.2.2.2.2.2.2 _ |>.mpr hge]
      linarith [hpb.2.2.2.2.2.2.2.1]
    dsimp only [K2] at hltL; linarith
  classical
  let k₂ := Nat.find hex2
  have hk₂_spec := Nat.find_spec hex2
  have hs₂_p2 : InP2Inv N lam ((attnGrokRedStep N N η lam)^[k₂] s₁) ∧
      attnProb N ((attnGrokRedStep N N η lam)^[k₂] s₁).1 ≤ 1 / 2 := by
    have hall_lt : ∀ j < k₂, InP2Inv N lam ((attnGrokRedStep N N η lam)^[j] s₁) := by
      intro j hj
      induction j with
      | zero => exact hs₁_p2
      | succ j ih =>
        have hlt_p : attnProb N ((attnGrokRedStep N N η lam)^[j] s₁).1 < grokPtgt N := by
          by_contra hge; push_neg at hge; exact Nat.find_min hex2 (by omega) ⟨by omega, hge⟩
        rw [Function.iterate_succ_apply']
        exact (phase2_step_and_escape hN hη0 hη1 hlam0 hlam (ih (by omega)) hlt_p).1
    cases hk2 : k₂ with
    | zero =>
      have hk0 : Nat.find hex2 = 0 := hk2
      rw [hk0, Function.iterate_zero_apply] at hk₂_spec
      have hp₁_hi : attnProb N s₁.1 ≤ 2 / (N : ℝ) := by
        rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 s₁.1) hN_pos]
        have := le_trans (Real.exp_le_exp.mpr hb₁_hi) exp_five_eighths_bounds.2; nlinarith
      have hgt : 2 / (N : ℝ) < grokPtgt N := by
        have : 1 / (2 * Real.log (N : ℝ)) ≤ grokPtgt N := by
          unfold grokPtgt; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.sq_sqrt hL_pos.le, Real.sqrt_nonneg (Real.log (N : ℝ))]
        have : 2 / (N : ℝ) < 1 / (2 * Real.log (N : ℝ)) := by
          rw [div_lt_div_iff₀ hN_pos (by positivity)]; nlinarith [log_sq_le_N hN]
        linarith
      linarith
    | succ j =>
      have hj_lt : attnProb N ((attnGrokRedStep N N η lam)^[j] s₁).1 < grokPtgt N := by
        by_contra hge; push_neg at hge; exact Nat.find_min hex2 (by omega) ⟨by omega, hge⟩
      have hstep := phase2_step_and_escape hN hη0 hη1 hlam0 hlam (hall_lt j (by omega)) hj_lt
      rw [← Function.iterate_succ_apply' (attnGrokRedStep N N η lam) j s₁] at hstep
      exact ⟨hstep.1, hstep.2.2⟩
  set t₂ := t₁ + k₂
  set s₂ := (attnGrokRedStep N N η lam)^[t₂] (0, 0, 0)
  have hs₂_eq : s₂ = (attnGrokRedStep N N η lam)^[k₂] s₁ := by
    dsimp only [s₂, t₂, s₁]; rw [← Function.iterate_add_apply, add_comm]
  have hs₂_p3 : InP3Inv N lam s₂ := by
    rw [hs₂_eq]
    rcases hs₂_p2.1 with ⟨hb_lo, hw_nn, hm0, hm1, he0, he1, hbw2, _, hce_e⟩
    have hb_ge : grokBtgt N ≤ ((attnGrokRedStep N N η lam)^[k₂] s₁).1 :=
      (hpb.2.2.2.2.2.2.2.2.2 _).mp hk₂_spec.2
    have hw_ge : Real.sqrt (grokBtgt N) ≤ ((attnGrokRedStep N N η lam)^[k₂] s₁).2.1 := by
      calc Real.sqrt (grokBtgt N) ≤ Real.sqrt (((attnGrokRedStep N N η lam)^[k₂] s₁).2.1 ^ 2) :=
            Real.sqrt_le_sqrt (le_trans hb_ge hbw2)
        _ = ((attnGrokRedStep N N η lam)^[k₂] s₁).2.1 := Real.sqrt_sq hw_nn
    have hb_hi : ((attnGrokRedStep N N η lam)^[k₂] s₁).1 ≤ Real.log (N : ℝ) + 4 := by
      have hp_half := hs₂_p2.2
      rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hN2 _) (by norm_num)] at hp_half
      have : ((attnGrokRedStep N N η lam)^[k₂] s₁).1 ≤ Real.log (N : ℝ) := by
        rw [← Real.exp_le_exp, Real.exp_log hN_pos]; linarith
      linarith
    exact ⟨hb_ge, hw_ge, hb_hi, hm0, hm1, he0, he1, hce_e⟩
  -- Delayed plateau proof reusing `D45 Stage 1` (works for ALL `k` with `k η lam ≤ 1/4`!)
  -- Need `e_j ≥ 0` on `[t₁, t₁ + k)`: holds for ALL `j < k₂` via `InP2Inv`, AND for ALL `j ≥ k₂` via `InP3Inv`!
  have hall_p3 : ∀ j : ℕ, InP3Inv N lam ((attnGrokRedStep N N η lam)^[j] s₂) := by
    intro j
    induction j with
    | zero => simpa using hs₂_p3
    | succ j ih => rw [Function.iterate_succ_apply']; exact (phase3_step hN hη0 hη1 hlam0 hlam ih).1
  have hall_e_nn : ∀ j : ℕ,
      let s := (attnGrokRedStep N N η lam)^[j] s₁
      0 ≤ 1 - s.2.1 * attnProb N s.1 - s.2.2 := by
    intro j
    by_cases hj : j < k₂
    · have hall_lt : ∀ i < k₂, InP2Inv N lam ((attnGrokRedStep N N η lam)^[i] s₁) := by
        intro i hi
        induction i with
        | zero => exact hs₁_p2
        | succ i ih =>
          have hlt_p : attnProb N ((attnGrokRedStep N N η lam)^[i] s₁).1 < grokPtgt N := by
            by_contra hge; push_neg at hge; exact Nat.find_min hex2 (by omega) ⟨by omega, hge⟩
          rw [Function.iterate_succ_apply']
          exact (phase2_step_and_escape hN hη0 hη1 hlam0 hlam (ih (by omega)) hlt_p).1
      exact (hall_lt j hj).2.2.2.2.1
    · push_neg at hj
      have hrew : (attnGrokRedStep N N η lam)^[j] s₁ = (attnGrokRedStep N N η lam)^[j - k₂] s₂ := by
        calc (attnGrokRedStep N N η lam)^[j] s₁
            = (attnGrokRedStep N N η lam)^[(j - k₂) + k₂] s₁ := by rw [Nat.sub_add_cancel hj]
          _ = (attnGrokRedStep N N η lam)^[j - k₂] ((attnGrokRedStep N N η lam)^[k₂] s₁) :=
              Function.iterate_add_apply _ _ _ _
          _ = (attnGrokRedStep N N η lam)^[j - k₂] s₂ := by rw [hs₂_eq]
      rw [hrew]
      exact (hall_p3 (j - k₂)).2.2.2.2.2.1
  -- === Phase 3a: Residual collapses below `grokEhi N lam = 6 λ L (2 + L)` ===
  set A := lam * Real.log (N : ℝ) * (2 + Real.log (N : ℝ))
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hA_lt1 : A < 1 := by
    have := log_sq_le_N hN; dsimp only [A]; nlinarith
  let K3a : ℕ := Nat.ceil (4 * Real.log (N : ℝ) / η * Real.log (1 / A))
  set s₃ := (attnGrokRedStep N N η lam)^[K3a] s₂
  have hcontr_iter : ∀ j : ℕ,
      let sj := (attnGrokRedStep N N η lam)^[j] s₂
      1 - sj.2.1 * attnProb N sj.1 - sj.2.2 - 5 * A ≤
        (1 - η / (4 * Real.log (N : ℝ))) ^ j * (1 - s₂.2.1 * attnProb N s₂.1 - s₂.2.2 - 5 * A) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      set sj := (attnGrokRedStep N N η lam)^[j] s₂
      set ej : ℝ := 1 - sj.2.1 * attnProb N sj.1 - sj.2.2
      set r : ℝ := 1 - η / (4 * Real.log (N : ℝ))
      set e2 : ℝ := 1 - s₂.2.1 * attnProb N s₂.1 - s₂.2.2
      have hst := (phase3_step hN hη0 hη1 hlam0 hlam (hall_p3 j)).2
      have hfac_nn : 0 ≤ r := by
        have : η / (4 * Real.log (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        dsimp only [r]; linarith
      have hrew : r * ej + (5 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) - 5 * A =
          r * (ej - 5 * A) := by
        dsimp only [r, A]; field_simp [hL_pos.ne']; ring
      have hmul : r * (ej - 5 * A) ≤ r * (r ^ j * (e2 - 5 * A)) :=
        mul_le_mul_of_nonneg_left ih hfac_nn
      change 1 - (attnGrokRedStep N N η lam sj).2.1 * attnProb N (attnGrokRedStep N N η lam sj).1 -
          (attnGrokRedStep N N η lam sj).2.2 - 5 * A ≤ r ^ (j + 1) * (e2 - 5 * A)
      have hpow : r * (r ^ j * (e2 - 5 * A)) = r ^ (j + 1) * (e2 - 5 * A) := by
        rw [pow_succ', mul_assoc]
      have hst' : 1 - (attnGrokRedStep N N η lam sj).2.1 * attnProb N (attnGrokRedStep N N η lam sj).1 -
          (attnGrokRedStep N N η lam sj).2.2 ≤
          r * ej + (5 / 4 : ℝ) * η * lam * (2 + Real.log (N : ℝ)) := hst
      linarith [hst', hrew, hmul, hpow]
  have he_le_Ehi : ∀ j : ℕ,
      let sj := (attnGrokRedStep N N η lam)^[K3a + j] s₂
      1 - sj.2.1 * attnProb N sj.1 - sj.2.2 ≤ grokEhi N lam := by
    intro j
    have hc := hcontr_iter (K3a + j)
    have hfac_nn : 0 ≤ 1 - η / (4 * Real.log (N : ℝ)) := by
      have : η / (4 * Real.log (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hpow_le : (1 - η / (4 * Real.log (N : ℝ))) ^ (K3a + j) ≤ A := by
      calc (1 - η / (4 * Real.log (N : ℝ))) ^ (K3a + j)
          ≤ Real.exp (-(η / (4 * Real.log (N : ℝ)))) ^ (K3a + j) :=
            pow_le_pow_left₀ hfac_nn (by linarith [Real.add_one_le_exp (-(η / (4 * Real.log (N : ℝ))))]) _
        _ = Real.exp (-((K3a + j : ℕ) : ℝ) * (η / (4 * Real.log (N : ℝ)))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / A)) := by
            apply Real.exp_le_exp.mpr
            have hK : 4 * Real.log (N : ℝ) / η * Real.log (1 / A) ≤ ((K3a + j : ℕ) : ℝ) := by
              have h1 := Nat.le_ceil (4 * Real.log (N : ℝ) / η * Real.log (1 / A))
              push_cast; linarith
            have := mul_le_mul_of_nonneg_right hK (show 0 ≤ η / (4 * Real.log (N : ℝ)) by positivity)
            linarith [show 4 * Real.log (N : ℝ) / η * Real.log (1 / A) * (η / (4 * Real.log (N : ℝ))) =
              Real.log (1 / A) by field_simp [hη0.ne', hL_pos.ne']]
        _ = A := by rw [Real.log_div one_ne_zero hA_pos.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hA_pos]
    have hinit : 1 - s₂.2.1 * attnProb N s₂.1 - s₂.2.2 - 5 * A ≤ 1 := by linarith [hs₂_p3.2.2.2.2.2.2.1]
    have hmul : (1 - η / (4 * Real.log (N : ℝ))) ^ (K3a + j) *
        (1 - s₂.2.1 * attnProb N s₂.1 - s₂.2.2 - 5 * A) ≤ A := by
      calc _ ≤ (1 - η / (4 * Real.log (N : ℝ))) ^ (K3a + j) * 1 :=
            mul_le_mul_of_nonneg_left hinit (pow_nonneg hfac_nn _)
        _ ≤ A := by linarith
    have : grokEhi N lam = 6 * A := by unfold grokEhi; dsimp only [A]; ring
    linarith
  -- === Phase 3b: Exponential `m` decay via `D45AttnGrokDelayedPlateau.attnGrokRed_phase3_exp_m_decay`! ===
  let K3b : ℕ := Nat.ceil (6 / (η * lam))
  set t₃ := t₂ + K3a
  set t₄ := t₃ + K3b
  have hEhi_le_Nlam16 : grokEhi N lam ≤ (N : ℝ) * lam / 16 := by
    unfold grokEhi
    have := log_sq_le_N hN; nlinarith
  have hm₄_le : ∃ k ≤ K3b, ((attnGrokRedStep N N η lam)^[k] s₃).2.2 ≤ 1 / 8 := by
    by_cases hexm : ∃ k ≤ K3b, ((attnGrokRedStep N N η lam)^[k] s₃).2.2 ≤ 1 / 8
    · exact hexm
    · push_neg at hexm
      have hdecay := attnGrokRed_phase3_exp_m_decay (by omega : 0 < N) (T := N) hη0 hlam0
        (by linarith : η * lam ≤ 2) (s₀ := s₃) K3b (fun j hj => by
          have hej := he_le_Ehi j
          rw [show (attnGrokRedStep N N η lam)^[K3a + j] s₂ =
            (attnGrokRedStep N N η lam)^[j] s₃ by
              dsimp only [s₃]; rw [add_comm, Function.iterate_add_apply]] at hej
          have hmj := hexm j (by omega)
          have h1 : (N : ℝ) * lam / 16 ≤ (N : ℝ) * lam / 2 * ((attnGrokRedStep N N η lam)^[j] s₃).2.2 := by
            nlinarith [mul_pos hN_pos hlam0, hmj]
          linarith [hej, hEhi_le_Nlam16, h1])
      have hpow_le : (1 - η * lam / 2) ^ K3b ≤ 1 / 8 := by
        calc (1 - η * lam / 2) ^ K3b
            ≤ Real.exp (-(η * lam / 2)) ^ K3b :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(η * lam / 2))]) _
          _ = Real.exp (-(K3b : ℝ) * (η * lam / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-3) := by
              apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_right (Nat.le_ceil (6 / (η * lam)))
                (show 0 ≤ η * lam / 2 by positivity)
              linarith [show 6 / (η * lam) * (η * lam / 2) = 3 by field_simp [hη0.ne', hlam0.ne']; ring]
          _ ≤ 1 / 8 := by
              rw [Real.exp_neg, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
              apply inv_anti₀ (by norm_num)
              calc (8 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
                _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
                _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hm₃_le1 : s₃.2.2 ≤ 1 := (hall_p3 K3a).2.2.2.2.1
      have : ((attnGrokRedStep N N η lam)^[K3b] s₃).2.2 ≤ 1 / 8 := by
        calc _ ≤ (1 - η * lam / 2) ^ K3b * s₃.2.2 := hdecay
          _ ≤ (1 / 8) * 1 := mul_le_mul hpow_le hm₃_le1 (hall_p3 K3a).2.2.2.1 (by norm_num)
          _ = 1 / 8 := by ring
      exact absurd this (not_le_of_gt (hexm K3b le_rfl))
  obtain ⟨k₄, hk₄_le, hm₄_le8⟩ := hm₄_le
  set t₄' := t₃ + k₄
  -- Lift everything to `attnGrokFullStep N N η lam`!
  refine ⟨t₁, t₂, t₃, t₄', by omega, by omega, by omega, ht₁_bd, ?_, ?_, ?_, htr₁, ?_, ?_, ?_⟩
  · have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2240 / (η * lam))).le
    have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 320 * Real.log (N : ℝ) / (η * lam))).le
    have hsub : t₂ - t₁ = k₂ := by omega
    rw [hsub]
    calc (k₂ : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast hk₂_spec.1
      _ = (K2a : ℝ) + (K2b : ℝ) := by dsimp only [K2]; push_cast; rfl
      _ ≤ 320 * (7 + Real.log (N : ℝ)) / (η * lam) + 2 := by
          linarith [show 2240 / (η * lam) + 320 * Real.log (N : ℝ) / (η * lam) =
            320 * (7 + Real.log (N : ℝ)) / (η * lam) by ring]
  · have hsub : t₃ - t₂ = K3a := by omega
    rw [hsub]
    have hlog_nn : 0 ≤ Real.log (1 / A) := Real.log_nonneg (by rw [one_le_div hA_pos]; linarith)
    exact (Nat.ceil_lt_add_one (by positivity)).le
  · have hsub : t₄' - t₃ = k₄ := by omega
    rw [hsub]
    calc (k₄ : ℝ) ≤ (K3b : ℝ) := by exact_mod_cast hk₄_le
      _ ≤ 6 / (η * lam) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  · have hsym := attnGrok_fullGD_symmetry_reduction (by omega : 0 < N) (T := N) η lam 0 0 0 t₁
    dsimp only at hsym; rw [hsym]; exact hm₁_lo
  · intro k hk
    have hplat := attnGrokRed_bernoulli_delayed_plateau (by omega : 0 < N) (T := N)
      hη0 hlam0 hηlam_le1 hm₁_lo k (fun j _ => hall_e_nn j) hk
    have hrew : (attnGrokRedStep N N η lam)^[k] s₁ = (attnGrokRedStep N N η lam)^[t₁ + k] (0, 0, 0) := by
      dsimp only [s₁]; rw [← Function.iterate_add_apply, add_comm]
    rw [hrew] at hplat
    have he_k := hall_e_nn k
    rw [hrew] at he_k
    have hsym := attnGrok_fullGD_symmetry_reduction (by omega : 0 < N) (T := N) η lam 0 0 0 (t₁ + k)
    dsimp only at hsym; rw [hsym]
    exact (hplat.2 he_k).2.2
  · set s₄ := (attnGrokRedStep N N η lam)^[t₄'] (0, 0, 0)
    have hs₄_eq : s₄ = (attnGrokRedStep N N η lam)^[k₄] s₃ := by
      dsimp only [s₄, t₄', t₃, s₃, s₂, t₂, s₁]
      rw [show t₁ + k₂ + K3a + k₄ = k₄ + (K3a + (t₁ + k₂)) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply]
    have hsym := attnGrok_fullGD_symmetry_reduction (by omega : 0 < N) (T := N) η lam 0 0 0 t₄'
    dsimp only at hsym; rw [hsym]
    have he₄_le : 1 - s₄.2.1 * attnProb N s₄.1 - s₄.2.2 ≤ grokEhi N lam := by
      rw [hs₄_eq, show (attnGrokRedStep N N η lam)^[k₄] s₃ =
        (attnGrokRedStep N N η lam)^[K3a + k₄] s₂ by dsimp only [s₃]; rw [add_comm, Function.iterate_add_apply]]
      exact he_le_Ehi k₄
    have he₄_nn : 0 ≤ 1 - s₄.2.1 * attnProb N s₄.1 - s₄.2.2 := by
      rw [hs₄_eq, show (attnGrokRedStep N N η lam)^[k₄] s₃ =
        (attnGrokRedStep N N η lam)^[K3a + k₄] s₂ by dsimp only [s₃]; rw [add_comm, Function.iterate_add_apply]]
      exact (hall_p3 (K3a + k₄)).2.2.2.2.2.1
    have hEhi_small : grokEhi N lam ≤ 1 / 1000 := by
      have : grokEhi N lam ≤ (N : ℝ) * lam / 16 := hEhi_le_Nlam16
      linarith [hlamN]
    have hm₄_nn : 0 ≤ s₄.2.2 := by
      rw [hs₄_eq, show (attnGrokRedStep N N η lam)^[k₄] s₃ =
        (attnGrokRedStep N N η lam)^[K3a + k₄] s₂ by dsimp only [s₃]; rw [add_comm, Function.iterate_add_apply]]
      exact (hall_p3 (K3a + k₄)).2.2.2.1
    have hdiff_eq : s₄.2.1 * attnProb N s₄.1 - 1 = -(s₄.2.2 + (1 - s₄.2.1 * attnProb N s₄.1 - s₄.2.2)) := by ring
    unfold attnGrokTestLoss
    rw [hdiff_eq]
    rw [← hs₄_eq] at hm₄_le8
    nlinarith [he₄_le, he₄_nn, hEhi_small, hm₄_nn, hm₄_le8]

/-- **Concrete Autonomous Full-`65,538`-Parameter Grokking Witness**:
`N = 65536, T = 65536, η = 1/4, lam = 1 / 200000000000000`, starting from exact zero `(0, 0, fun _ => 0)`:
1. Memorizes in `t₁ ≤ 1,572,865` steps (`trainLoss ≤ 1/32`, `M_0 ≥ 3/4`);
2. Remains trapped on a delayed-generalization plateau (`testLoss > 1/8`) for **all** `k ≤ 200,000,000,000,000`
   (**`> 1.27 × 10⁸×` delay**!);
3. Autonomously escapes and groks to **`testLoss ≤ 1 / 50`** with zero manual intervention! -/
theorem d45_full_grokking_witness :
    ∃ t₁ t₄ : ℕ, t₁ ≤ 1572865 ∧ t₁ ≤ t₄ ∧
      redTrainLoss 65536
        ((attnGrokRedStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      (∀ k : ℕ, k ≤ 200000000000000 →
        let fk := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 65536 fk.1 fk.2.1) ∧
      let f₄ := (attnGrokFullStep 65536 65536 (1 / 4) (1 / 200000000000000))^[t₄] (0, 0, fun _ => 0)
      attnGrokTestLoss 65536 f₄.1 f₄.2.1 ≤ 1 / 50 := by
  have hlam : (1 / 200000000000000 : ℝ) * (65536 : ℝ) * (1 + Real.log (65536 : ℝ)) ^ 4 ≤ 1 / 100000 := by
    have ⟨hpos, hlog⟩ := log_65536_bounds
    have hpow : (1 + Real.log (65536 : ℝ)) ^ 4 ≤ (13 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith
  obtain ⟨t₁, t₂, t₃, t₄, h12, h23, h34, ht₁, _, _, _, htr, _, hplat, hgrok⟩ :=
    attnGrokFull_autonomous_three_phase_grokking (N := 65536) (η := 1 / 4) (lam := 1 / 200000000000000)
      le_rfl (by norm_num) (by norm_num) (by norm_num) hlam
  refine ⟨t₁, t₄, ?_, by omega, htr, fun k hk => ?_, hgrok⟩
  · have : (t₁ : ℝ) ≤ ((1572865 : ℕ) : ℝ) := by norm_num at ht₁ ⊢; linarith
    exact_mod_cast this
  · apply hplat k
    have : (k : ℝ) ≤ 200000000000000 := by exact_mod_cast hk
    linarith

end TheoryLab.NNSubRiemannian.D45AttnGrokFullGrokking
