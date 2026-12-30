import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M31NonlinearNFAClosureControl
import TheoryLab.Support.BooleanFourierHypercontractivityAndArrow
import TheoryLab.Support.ProductAzuma

/-!
# M34 (`M-5` | `M29 × M31 × Support.BooleanFourierHypercontractivityAndArrow × Support.ProductAzuma`):
# Fresh-Prompt-Per-Task Nonlinear Softmax Attention In-Context Retrieval & Full-Matrix Meta-GD

Advances `FRAMEWORK.md` **`M-5`** (*"open: fresh-prompt-per-task nonlinear softmax attention ICL
discovery"*), resolving `M29`'s shared-prompt linear-attention restriction for a true **1-layer
nonlinear softmax self-attention** network with an unconstrained full `d × d` query-key matrix
`Q : Matrix (Fin d) (Fin d) ℝ` trained on `K` completely **fresh, independent prompts**
`(X^(k), i*^(k)) ∈ ({±1}^d)^n × Fin n`:

1. **Exact Shift-Invariant LSE Form, Nonnegativity & Zero-Attention Baseline**
   (`iclCELoss_eq_lse_shift`, `iclCELoss_nonneg`, `pop_matchCount_exact`,
   `iclPopCELoss_zero_lower`, `iclCELoss_scalar_upper`):
   - `iclCELoss Q X i* = log (|M| + ∑_{j ∉ M} exp ⟨x_j - x_{i*}, Q x_{i*}⟩) - log |M| ≥ 0`
     (cleanly handling random duplicate keys `M = {j | X j = X i*}`).
   - Exact expected match count `𝔼[|M|] = 1 + (n - 1) 2^{-d}`, yielding the zero-attention
     population lower bound `log (n / (1 + (n - 1) 2^{-d})) ≤ iclPopCELoss d n 0`
     (hence `log (n / 2) ≤ iclPopCELoss d n 0` whenever `n ≤ 2^d`).
   - For every scalar `β ≥ 0` and every prompt `(X, i*)`:
     `iclCELoss (β • 1) X i* ≤ (n - 1) * exp (-2 * β)`.
2. **Global Convexity, `4 d²`-Smoothness & `2 d`-Lipschitzness on All of `ℝ^{d × d}`**
   (`hasDerivAt_iclCELoss_dir`, `hasDerivAt_iclCELoss_entry`, `iclCELoss_convex`,
   `iclCELoss_smooth`, `iclCELoss_lipschitz`, `iclCELoss_ball_bound`):
   - Exact directional and entrywise gradients via 1D log-sum-exp calculus.
   - `h''(t) = Var_w(Δℓ) ∈ [0, 4 d² ‖Q' - Q‖_F²]` yields convexity, smoothness `L = 4 d²`,
     and global Frobenius Lipschitzness `2 d` on every prompt simultaneously.
3. **Exact Population Gradient Symmetry & Identity QK Alignment**
   (`iclPopCEGrad_zero`, `iclPopCEGrad_scalar_diag`):
   - At `Q = 0`: `iclPopCEGrad d n 0 = -((n - 1) / n) • 1` identically for ALL `d, n ≥ 1`.
   - At ANY scalar `Q = β • 1`: `iclPopCEGrad d n (β • 1) = -g(β) • 1` with
     `2 d⁻¹ 𝔼[1 - matchProb (β • 1)] ≤ g(β) ≤ 2` (exact sign-flip & coordinate-swap symmetry).
4. **Value-Copy MSE & Top-1 Retrieval Bridges**
   (`valueCopyMSE_eq_bExp`, `valueCopyMSE_le_two_ce`, `prob_match_le_half_le_ce_div_log2`):
   - `valueCopyMSE Q X i* = 𝔼_v[(∑_j p_j v_j - v_{i*})²] ≤ 2 * iclCELoss Q X i*`.
   - Markov retrieval guarantee `Pr(matchProb ≤ 1/2) ≤ iclPopCELoss / log 2`.
5. **Unconstrained Full-Matrix Empirical GD Convergence & Automatic Ball Confinement**
   (`icl_emp_gd_descent`, `icl_emp_gd_loss_and_norm_bound`):
   - For ANY fresh-prompt sample `S : Fin K → Prompt d n`, ANY `0 < η ≤ 1 / (4 d²)`, and ANY
     comparator `β ≥ 0` from `Q₀ = 0`:
     `iclEmpCELoss S (Q T) ≤ (n - 1) exp (-2 β) + d β² / (2 η T)`, and whenever
     `2 η T ((n - 1) exp (-2 β)) ≤ d β²`, automatically `frobNorm (Q T) ≤ 3 √d β` (no projection!).
6. **Self-Contained Finite-Space Hoeffding & `ℓ_∞`-Grid Uniform Convergence**
   (`finite_hoeffding_two_sided`, `icl_uniform_conv_frob_ball`):
   - Reuses `TheoryLab.Support.cosh_le_exp_half_sq` for exact product-space concentration on
     `Fin K → Prompt d n` and an explicit `(2 m + 1)^{d²}` grid covering `{Q : ‖Q‖_F ≤ R}`.
7. **End-to-End Fresh-Prompt-Per-Task PAC Discovery**
   (`icl_softmax_fresh_prompt_meta_gd_pac`, `icl_softmax_beats_zero_pac`):
   - Starting from `Q₀ = 0`, unconstrained full `d × d` matrix empirical GD on `K` fresh prompts
     achieves `iclPopCELoss d n (Q T) ≤ 1/4 < log 2 ≤ iclPopCELoss d n 0` (all `n ≥ 4, n ≤ 2^d`),
     simultaneously proving Top-1 retrieval `Pr(matchProb > 1/2) > 1/2` and value-copy MSE `≤ 1/2`
     with failure probability `≤ γ` for explicit `K`.
8. **Concrete `d = 2, n = 4` Witness (`m34_softmax_icl_witness`)**:
   - Exact `iclPopCEGrad 2 4 0 = -(3/4) • 1`, scalar separation `iclPopCELoss 2 4 (2 • 1) < 1/16 < log 2`,
     single-prompt non-diagonal gradient `![![-1, -1], ![-1, -1]]` with strict 1-step GD descent,
     and explicit non-vacuous `∃ K S` realization of `icl_softmax_beats_zero_pac`.

**Transparent scope note**: This models 1-layer softmax self-attention associative retrieval (exact
query-key match `x_q = X i*` with trainable full `d × d` matrix `Q` and fixed value-copy head),
complementing `M29`'s shared-prompt linear-attention regression; multi-layer Transformer induction
heads with jointly trained `(W_Q, W_K, W_V, W_O)` and noisy/out-of-context queries remain open.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A51

namespace TheoryLab.NNSubRiemannian.M34SoftmaxICL

/-- Prompt ensemble: `n` Rademacher keys in `{±1}^d` and a uniformly random query index `i*`. -/
abbrev Prompt (d n : ℕ) := (Fin n → Fin d → Bool) × Fin n

lemma card_prompt_eq (d n : ℕ) :
    Fintype.card (Prompt d n) = (2 ^ d) ^ n * n := by
  change Fintype.card ((Fin n → Fin d → Bool) × Fin n) = (2 ^ d) ^ n * n
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma card_prompt_pos {d n : ℕ} (hn : 0 < n) :
    0 < (Fintype.card (Prompt d n) : ℝ) := by
  rw [card_prompt_eq]
  have h1 : 0 < (2 ^ d) ^ n * n := by positivity
  exact_mod_cast h1

/-- Attention logit `⟨x_j, Q x_q⟩` between key `X j` and query `xq`. -/
def attnLogit {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) (j : Fin n) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, sgnB (X j a) * Q a b * sgnB (xq b)

/-- Difference logit `⟨x_j - x_{i*}, Q x_{i*}⟩`. -/
def shiftedLogit {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar j : Fin n) : ℝ :=
  attnLogit Q X (X istar) j - attnLogit Q X (X istar) istar

/-- 1-layer softmax attention weight `softmax_j(⟨x_j, Q x_q⟩)`. -/
noncomputable def attnProb {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) (j : Fin n) : ℝ :=
  Real.exp (attnLogit Q X xq j) / ∑ l : Fin n, Real.exp (attnLogit Q X xq l)

/-- Number of keys in `X` matching the query key `X i*`. -/
def matchCount {d n : ℕ} (X : Fin n → Fin d → Bool) (istar : Fin n) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => X j = X istar)).card

/-- Total attention mass placed on matching keys `{j | X j = X i*}`. -/
noncomputable def matchProb {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) : ℝ :=
  ∑ j : Fin n, if X j = X istar then attnProb Q X (X istar) j else 0

/-- Next-token cross-entropy associative-retrieval loss `-log (matchProb Q X i*)`. -/
noncomputable def iclCELoss {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) : ℝ :=
  -Real.log (matchProb Q X istar)

/-- Expected squared error of the softmax value-copy head under independent non-matching values. -/
noncomputable def valueCopyMSE {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) : ℝ :=
  (1 - matchProb Q X istar) ^ 2 +
    ∑ j : Fin n, if X j ≠ X istar then (attnProb Q X (X istar) j) ^ 2 else 0

/-- Exact entrywise gradient `∇_Q iclCELoss Q X i*`. -/
noncomputable def iclCEGrad {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    ∑ j : Fin n,
      if X j ≠ X istar then
        attnProb Q X (X istar) j * ((sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b))
      else 0

/-- Population cross-entropy loss over the uniform prompt ensemble `Prompt d n`. -/
noncomputable def iclPopCELoss (d n : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, iclCELoss Q p.1 p.2

/-- Population gradient `∇_Q iclPopCELoss d n Q`. -/
noncomputable def iclPopCEGrad (d n : ℕ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, iclCEGrad Q p.1 p.2 a b

/-- Fresh-prompt-per-task empirical cross-entropy loss on `K` independent prompts `S`. -/
noncomputable def iclEmpCELoss {d n K : ℕ} (S : Fin K → Prompt d n)
    (Q : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, iclCELoss Q (S k).1 (S k).2

/-- Empirical gradient `∇_Q iclEmpCELoss S Q`. -/
noncomputable def iclEmpCEGrad {d n K : ℕ} (S : Fin K → Prompt d n)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    (K : ℝ)⁻¹ * ∑ k : Fin K, iclCEGrad Q (S k).1 (S k).2 a b

/-- One step of unconstrained full `d × d` matrix GD on `iclEmpCELoss S`. -/
noncomputable def iclGDStep {d n K : ℕ} (S : Fin K → Prompt d n) (η : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Q - η • iclEmpCEGrad S Q

/-- `t`-step trajectory of unconstrained full `d × d` matrix GD. -/
noncomputable def iclGDIter {d n K : ℕ} (S : Fin K → Prompt d n) (η : ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ
  | 0, Q₀ => Q₀
  | t + 1, Q₀ => iclGDStep S η (iclGDIter S η t Q₀)

/-! ### Part 1: Shift-Invariant LSE Form, Nonnegativity & Zero-Attention Baseline -/

lemma denom_pos {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) (j : Fin n) :
    0 < ∑ l : Fin n, Real.exp (attnLogit Q X xq l) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩

lemma attnProb_pos {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) (j : Fin n) :
    0 < attnProb Q X xq j :=
  div_pos (Real.exp_pos _) (denom_pos Q X xq j)

lemma attnProb_sum_eq_one {d n : ℕ} (hn : 0 < n) (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) :
    ∑ j : Fin n, attnProb Q X xq j = 1 := by
  dsimp only [attnProb]
  rw [← Finset.sum_div]
  exact div_self (denom_pos Q X xq ⟨0, hn⟩).ne'

lemma attnProb_eq_shifted {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar j : Fin n) :
    attnProb Q X (X istar) j =
      Real.exp (shiftedLogit Q X istar j) / ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) := by
  dsimp only [attnProb, shiftedLogit]
  set c := Real.exp (-attnLogit Q X (X istar) istar)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have hnum : Real.exp (attnLogit Q X (X istar) j - attnLogit Q X (X istar) istar) =
      c * Real.exp (attnLogit Q X (X istar) j) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hden : ∑ l : Fin n, Real.exp (attnLogit Q X (X istar) l - attnLogit Q X (X istar) istar) =
      c * ∑ l : Fin n, Real.exp (attnLogit Q X (X istar) l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  rw [hnum, hden, mul_div_mul_left _ _ hc]

lemma matchCount_pos {d n : ℕ} (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 < matchCount X istar :=
  Finset.card_pos.mpr ⟨istar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma shiftedLogit_eq_zero_of_eq {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar j : Fin n) (h : X j = X istar) :
    shiftedLogit Q X istar j = 0 := by
  dsimp only [shiftedLogit, attnLogit]
  simp_rw [h]
  ring

lemma matchProb_pos {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 < matchProb Q X istar := by
  dsimp only [matchProb]
  have hle : attnProb Q X (X istar) istar ≤
      ∑ j : Fin n, if X j = X istar then attnProb Q X (X istar) j else 0 := by
    have := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n => if X j = X istar then attnProb Q X (X istar) j else 0)
      (fun j _ => by dsimp only; split_ifs; exact (attnProb_pos Q X (X istar) j).le; exact le_rfl)
      (Finset.mem_univ istar)
    simpa only [↓reduceIte] using this
  exact lt_of_lt_of_le (attnProb_pos Q X (X istar) istar) hle

lemma matchProb_le_one {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    matchProb Q X istar ≤ 1 := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  dsimp only [matchProb]
  calc ∑ j : Fin n, (if X j = X istar then attnProb Q X (X istar) j else 0)
      ≤ ∑ j : Fin n, attnProb Q X (X istar) j :=
        Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact le_rfl
          · exact (attnProb_pos Q X (X istar) j).le
    _ = 1 := attnProb_sum_eq_one hn Q X (X istar)

lemma iclCELoss_nonneg {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 ≤ iclCELoss Q X istar := by
  dsimp only [iclCELoss]
  have hlog : Real.log (matchProb Q X istar) ≤ 0 :=
    Real.log_nonpos (matchProb_pos Q X istar).le (matchProb_le_one Q X istar)
  linarith

lemma matchProb_eq_count_div_shifted {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    matchProb Q X istar =
      (matchCount X istar : ℝ) / ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) := by
  dsimp only [matchProb]
  have hcongr : ∀ j : Fin n,
      (if X j = X istar then attnProb Q X (X istar) j else 0) =
        (if X j = X istar then (1 : ℝ) else 0) /
          ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) := fun j => by
    by_cases hj : X j = X istar
    · rw [if_pos hj, if_pos hj, attnProb_eq_shifted]
      have h0 : shiftedLogit Q X istar j = 0 := shiftedLogit_eq_zero_of_eq Q X istar j hj
      rw [h0, Real.exp_zero]
    · rw [if_neg hj, if_neg hj, zero_div]
  simp_rw [hcongr]
  rw [← Finset.sum_div]
  congr 1
  dsimp only [matchCount]
  rw [← Finset.sum_filter]
  simp

/-- Exact shift-invariant log-sum-exp identity for the associative-retrieval cross-entropy loss. -/
theorem iclCELoss_eq_lse_shift {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar =
      Real.log ((matchCount X istar : ℝ) +
          ∑ j : Fin n, if X j ≠ X istar then Real.exp (shiftedLogit Q X istar j) else 0) -
        Real.log (matchCount X istar : ℝ) := by
  have hm_pos : (0 : ℝ) < (matchCount X istar : ℝ) := by
    exact_mod_cast matchCount_pos X istar
  have hZ_pos : 0 < ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨istar, Finset.mem_univ istar⟩
  have hsplit : ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) =
      (matchCount X istar : ℝ) +
        ∑ j : Fin n, if X j ≠ X istar then Real.exp (shiftedLogit Q X istar j) else 0 := by
    have hpt : ∀ l : Fin n,
        Real.exp (shiftedLogit Q X istar l) =
          (if X l = X istar then (1 : ℝ) else 0) +
            (if X l ≠ X istar then Real.exp (shiftedLogit Q X istar l) else 0) := fun l => by
      by_cases hl : X l = X istar
      · rw [if_pos hl, if_neg (not_not.mpr hl), shiftedLogit_eq_zero_of_eq Q X istar l hl,
          Real.exp_zero, add_zero]
      · rw [if_neg hl, if_pos hl, zero_add]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib]
    congr 1
    dsimp only [matchCount]
    rw [← Finset.sum_filter]
    simp
  dsimp only [iclCELoss]
  rw [matchProb_eq_count_div_shifted, Real.log_div hm_pos.ne' hZ_pos.ne', hsplit]
  ring

lemma iclCELoss_zero_eq {d n : ℕ} (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (0 : Matrix (Fin d) (Fin d) ℝ) X istar =
      Real.log (n : ℝ) - Real.log (matchCount X istar : ℝ) := by
  rw [iclCELoss_eq_lse_shift]
  have hsum : (matchCount X istar : ℝ) +
      ∑ j : Fin n, (if X j ≠ X istar then
        Real.exp (shiftedLogit (0 : Matrix (Fin d) (Fin d) ℝ) X istar j) else 0) = (n : ℝ) := by
    have h0 : ∀ j : Fin n, shiftedLogit (0 : Matrix (Fin d) (Fin d) ℝ) X istar j = 0 := by
      intro j; simp [shiftedLogit, attnLogit]
    simp_rw [h0, Real.exp_zero]
    have hpt : ∀ j : Fin n,
        (if X j = X istar then (1 : ℝ) else 0) + (if X j ≠ X istar then (1 : ℝ) else 0) = 1 := by
      intro j; by_cases hj : X j = X istar <;> simp [hj]
    have hm : (matchCount X istar : ℝ) = ∑ j : Fin n, if X j = X istar then (1 : ℝ) else 0 := by
      dsimp only [matchCount]; rw [← Finset.sum_filter]; simp
    rw [hm, ← Finset.sum_add_distrib]
    simp_rw [hpt]
    simp
  rw [hsum]

lemma iclCELoss_zero_le_log_n {d n : ℕ} (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (0 : Matrix (Fin d) (Fin d) ℝ) X istar ≤ Real.log (n : ℝ) := by
  rw [iclCELoss_zero_eq]
  have hm_ge1 : (1 : ℝ) ≤ (matchCount X istar : ℝ) := by
    exact_mod_cast matchCount_pos X istar
  have hlog_nn : 0 ≤ Real.log (matchCount X istar : ℝ) := Real.log_nonneg hm_ge1
  linarith

/-- Exact expected match count over the uniform Rademacher prompt ensemble:
`𝔼[|M|] = 1 + (n - 1) * 2^{-d}`. -/
theorem pop_matchCount_exact {d n : ℕ} (hn : 0 < n) :
    (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ) =
      1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d := by
  have hinner : ∀ istar : Fin n,
      ∑ X : Fin n → Fin d → Bool, (matchCount X istar : ℝ) =
        ((2 : ℝ) ^ d) ^ n + ((n : ℝ) - 1) * ((2 : ℝ) ^ d) ^ (n - 1) := by
    intro istar
    have hmc : ∀ X : Fin n → Fin d → Bool,
        (matchCount X istar : ℝ) = ∑ j : Fin n, if X j = X istar then (1 : ℝ) else 0 := by
      intro X; dsimp only [matchCount]; rw [← Finset.sum_filter]; simp
    simp_rw [hmc]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin n,
        ∑ X : Fin n → Fin d → Bool, (if X j = X istar then (1 : ℝ) else 0) =
          if j = istar then ((2 : ℝ) ^ d) ^ n else ((2 : ℝ) ^ d) ^ (n - 1) := by
      intro j
      by_cases hj : j = istar
      · subst hj
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hc : Fintype.card (Fin n → Fin d → Bool) = (2 ^ d) ^ n := by
          simp [Fintype.card_pi, Fintype.card_bool]
        exact_mod_cast hc
      · rw [if_neg hj]
        let e := Equiv.piSplitAt j (fun _ : Fin n => Fin d → Bool)
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
        have hfix : ∀ rest : ∀ l : {l : Fin n // l ≠ j}, Fin d → Bool,
            ∑ x : Fin d → Bool,
              (if e.symm (x, rest) j = e.symm (x, rest) istar then (1 : ℝ) else 0) = 1 := by
          intro rest
          have hne_i : istar ≠ j := Ne.symm hj
          let target : Fin d → Bool := rest ⟨istar, hne_i⟩
          rw [Finset.sum_eq_single target]
          · simp [e, target, hne_i]
          · intro x _ hx
            have h1 : e.symm (x, rest) j = x := by simp [e]
            have h2 : e.symm (x, rest) istar = target := by simp [e, target, hne_i]
            rw [h1, h2, if_neg hx]
          · intro ht; exact (ht (Finset.mem_univ target)).elim
        simp_rw [hfix]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hc : Fintype.card (∀ l : {l : Fin n // l ≠ j}, Fin d → Bool) = (2 ^ d) ^ (n - 1) := by
          simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
          rw [Fintype.card_subtype_compl, Fintype.card_fin,
            show Fintype.card {l : Fin n // l = j} = 1 from
              Fintype.card_eq_one_iff.mpr ⟨⟨j, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩,
            Fintype.card_fin]
        exact_mod_cast hc
    simp_rw [hterm]
    have hsub : ∀ j : Fin n,
        (if j = istar then ((2 : ℝ) ^ d) ^ n else ((2 : ℝ) ^ d) ^ (n - 1)) =
          ((2 : ℝ) ^ d) ^ (n - 1) +
            (if j = istar then ((2 : ℝ) ^ d) ^ n - ((2 : ℝ) ^ d) ^ (n - 1) else 0) := by
      intro j; by_cases hj : j = istar <;> simp [hj]
    simp_rw [hsub]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ istar]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  have hcard_pos := card_prompt_pos (d := d) hn
  rw [Fintype.sum_prod_type_right]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Fintype.card (Prompt d n) : ℝ) = ((2 : ℝ) ^ d) ^ n * (n : ℝ) by
    rw [card_prompt_eq]; push_cast; ring]
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : ((2 : ℝ) ^ d) ^ n = ((2 : ℝ) ^ d) ^ (n - 1) * (2 : ℝ) ^ d := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hpm_ne : ((2 : ℝ) ^ d) ^ (n - 1) ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [h2d_ne, hn_ne, hpm_ne]
  rw [hpow]
  ring

/-- Zero-attention population baseline lower bound via Jensen (`log_le_sub_one_of_pos`):
`log (n / (1 + (n - 1) * 2^{-d})) ≤ iclPopCELoss d n 0`. -/
theorem iclPopCELoss_zero_lower {d n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / (1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d)) ≤
      iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) := by
  set C : ℝ := (Fintype.card (Prompt d n) : ℝ)
  have hC_pos : 0 < C := card_prompt_pos hn
  set μ : ℝ := C⁻¹ * ∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ)
  have hμ_eq : μ = 1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d := pop_matchCount_exact hn
  have hμ_pos : 0 < μ := by
    rw [hμ_eq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn : 0 ≤ ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d := by
      exact mul_nonneg (by linarith) (by positivity)
    linarith
  have hjensen : C⁻¹ * ∑ p : Prompt d n, Real.log (matchCount p.1 p.2 : ℝ) ≤ Real.log μ := by
    have hpt : ∀ p : Prompt d n,
        Real.log (matchCount p.1 p.2 : ℝ) - Real.log μ ≤ (matchCount p.1 p.2 : ℝ) / μ - 1 := by
      intro p
      have hm_pos : (0 : ℝ) < (matchCount p.1 p.2 : ℝ) := by
        exact_mod_cast matchCount_pos p.1 p.2
      have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hμ_pos)
      rwa [Real.log_div hm_pos.ne' hμ_pos.ne'] at h
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hC_pos.le)
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have hsimp_r : C⁻¹ * ((∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ)) / μ - C) = 0 := by
      have : C⁻¹ * ((∑ p : Prompt d n, (matchCount p.1 p.2 : ℝ)) / μ) = μ / μ := by
        dsimp only [μ]; ring
      rw [mul_sub, this, div_self hμ_pos.ne', inv_mul_cancel₀ hC_ne, sub_self]
    have hsimp_l : C⁻¹ * ((∑ p : Prompt d n, Real.log (matchCount p.1 p.2 : ℝ)) - C * Real.log μ) =
        C⁻¹ * (∑ p : Prompt d n, Real.log (matchCount p.1 p.2 : ℝ)) - Real.log μ := by
      field_simp [hC_ne]
    rw [hsimp_l, hsimp_r] at hmul
    linarith
  have hpop_eq : iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) =
      Real.log (n : ℝ) - C⁻¹ * ∑ p : Prompt d n, Real.log (matchCount p.1 p.2 : ℝ) := by
    dsimp only [iclPopCELoss]
    simp_rw [iclCELoss_zero_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
    have : C⁻¹ * (C * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
    rw [this]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hpop_eq, Real.log_div hn_pos.ne' (by rw [← hμ_eq]; exact hμ_pos.ne'), ← hμ_eq]
  linarith

/-- Whenever `n ≤ 2^d`, zero attention suffers at least `log (n / 2)` population CE loss. -/
theorem iclPopCELoss_zero_lower_of_le_pow {d n : ℕ} (hn : 0 < n) (hle : n ≤ 2 ^ d) :
    Real.log ((n : ℝ) / 2) ≤ iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) := by
  have hden_le : 1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d ≤ 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hle_r : (n : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hle
    have hprod : ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d ≤ 1 := by
      rw [inv_pow, mul_inv_le_iff₀ hpow_pos, one_mul]
      linarith
    linarith
  have hden_pos : 0 < 1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnn : 0 ≤ ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d := mul_nonneg (by linarith) (by positivity)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv : (n : ℝ) / 2 ≤ (n : ℝ) / (1 + ((n : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ d) :=
    div_le_div_of_nonneg_left hn_pos.le hden_pos hden_le
  exact (Real.log_le_log (by positivity) hdiv).trans (iclPopCELoss_zero_lower hn)

/-- Deterministic scalar upper bound: for any `β ≥ 0` and any prompt `(X, i*)`,
`iclCELoss (β • 1) X i* ≤ (n - 1) * exp (-2 * β)` (Hamming gap `≥ 1` between distinct keys). -/
theorem iclCELoss_scalar_upper {d n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar ≤
      ((n : ℝ) - 1) * Real.exp (-2 * β) := by
  have hgap : ∀ j : Fin n, X j ≠ X istar →
      shiftedLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar j ≤ -2 * β := by
    intro j hne
    have hdiff : ∃ a0 : Fin d, X j a0 ≠ X istar a0 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    rcases hdiff with ⟨a0, ha0⟩
    have hdot : ∀ x y : Fin d → Bool,
        attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) (fun _ => x) y istar =
          β * ∑ a : Fin d, sgnB (x a) * sgnB (y a) := by
      intro x y
      dsimp only [attnLogit]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    have hs_eq : shiftedLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar j =
        β * ∑ a : Fin d, (sgnB (X j a) * sgnB (X istar a) - 1) := by
      dsimp only [shiftedLogit, attnLogit]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq := sgnB_mul_self (X istar a)
      calc sgnB (X j a) * β * sgnB (X istar a) - sgnB (X istar a) * β * sgnB (X istar a)
          = β * (sgnB (X j a) * sgnB (X istar a) - sgnB (X istar a) * sgnB (X istar a)) := by ring
        _ = β * (sgnB (X j a) * sgnB (X istar a) - 1) := by rw [hsq]
    have hterm_np : ∀ a : Fin d, sgnB (X j a) * sgnB (X istar a) - 1 ≤ 0 := fun a => by
      cases X j a <;> cases X istar a <;> norm_num [sgnB]
    have hterm_a0 : sgnB (X j a0) * sgnB (X istar a0) - 1 = -2 := by
      cases h1 : X j a0 <;> cases h2 : X istar a0
      · exact (ha0 (h1.trans h2.symm)).elim
      · norm_num [sgnB]
      · norm_num [sgnB]
      · exact (ha0 (h1.trans h2.symm)).elim
    have hsum_le : ∑ a : Fin d, (sgnB (X j a) * sgnB (X istar a) - 1) ≤ -2 := by
      have hle := Finset.single_le_sum (s := Finset.univ)
        (f := fun a : Fin d => -(sgnB (X j a) * sgnB (X istar a) - 1))
        (fun a _ => by linarith [hterm_np a]) (Finset.mem_univ a0)
      dsimp only at hle
      rw [Finset.sum_neg_distrib, hterm_a0] at hle
      linarith
    rw [hs_eq]
    calc β * ∑ a : Fin d, (sgnB (X j a) * sgnB (X istar a) - 1)
        ≤ β * (-2) := mul_le_mul_of_nonneg_left hsum_le hβ
      _ = -2 * β := by ring
  rw [iclCELoss_eq_lse_shift]
  set M : ℝ := (matchCount X istar : ℝ)
  have hM_ge1 : 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt (matchCount_pos X istar)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  set S : ℝ := ∑ j : Fin n,
    if X j ≠ X istar then Real.exp (shiftedLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X istar j)
    else 0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => by
    split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  have hS_le : S ≤ ((n : ℝ) - 1) * Real.exp (-2 * β) := by
    calc S ≤ ∑ j : Fin n, (if j ≠ istar then Real.exp (-2 * β) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hne : X j ≠ X istar
          · have hji : j ≠ istar := fun h => hne (by rw [h])
            rw [if_pos hne, if_pos hji]
            exact Real.exp_le_exp.mpr (hgap j hne)
          · rw [if_neg hne]
            split_ifs; exact (Real.exp_pos _).le; exact le_rfl
      _ = ((n : ℝ) - 1) * Real.exp (-2 * β) := by
          have hpt : ∀ j : Fin n,
              (if j ≠ istar then Real.exp (-2 * β) else 0) =
                Real.exp (-2 * β) - (if j = istar then Real.exp (-2 * β) else 0) := by
            intro j; by_cases hj : j = istar <;> simp [hj]
          simp_rw [hpt]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ istar]
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
  have hlog_eq : Real.log (M + S) - Real.log M = Real.log (1 + S / M) := by
    rw [← Real.log_div (by linarith) hM_pos.ne']
    congr 1; field_simp [hM_pos.ne']
  rw [hlog_eq]
  have h1 : Real.log (1 + S / M) ≤ S / M := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + S / M by positivity)
    linarith
  have h2 : S / M ≤ S := div_le_self hS_nn hM_ge1
  linarith

/-! ### Part 2: Global Convexity, `4 d²`-Smoothness & `2 d`-Lipschitzness -/

private noncomputable def lseLine {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ j : Fin n, Real.exp (a j + t * b j))

private noncomputable def lseLineMean {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ j : Fin n, b j * Real.exp (a j + t * b j)) /
    (∑ j : Fin n, Real.exp (a j + t * b j))

private lemma hasDerivAt_lseLine {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (lseLine a b) (lseLineMean a b t) t := by
  have hterm : ∀ j : Fin n,
      HasDerivAt (fun s => Real.exp (a j + s * b j)) (b j * Real.exp (a j + t * b j)) t := by
    intro j
    have hlin : HasDerivAt (fun s => a j + s * b j) (b j) t := by
      have := ((hasDerivAt_id t).mul_const (b j)).const_add (a j)
      simpa only [one_mul] using this
    convert hlin.exp using 1; ring
  have hsum : HasDerivAt (fun s => ∑ j : Fin n, Real.exp (a j + s * b j))
      (∑ j : Fin n, b j * Real.exp (a j + t * b j)) t :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hZ_pos : 0 < ∑ j : Fin n, Real.exp (a j + t * b j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact hsum.log hZ_pos.ne'

private lemma hasDerivAt_lseLineMean {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (lseLineMean a b)
      (let Z := ∑ j : Fin n, Real.exp (a j + t * b j)
       let μ := lseLineMean a b t
       ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2) t := by
  have hexp_d : ∀ j : Fin n,
      HasDerivAt (fun s => Real.exp (a j + s * b j)) (b j * Real.exp (a j + t * b j)) t := by
    intro j
    have hlin : HasDerivAt (fun s => a j + s * b j) (b j) t := by
      have := ((hasDerivAt_id t).mul_const (b j)).const_add (a j)
      simpa only [one_mul] using this
    convert hlin.exp using 1; ring
  have hZ_d : HasDerivAt (fun s => ∑ j : Fin n, Real.exp (a j + s * b j))
      (∑ j : Fin n, b j * Real.exp (a j + t * b j)) t :=
    HasDerivAt.fun_sum fun j _ => hexp_d j
  have hN_d : HasDerivAt (fun s => ∑ j : Fin n, b j * Real.exp (a j + s * b j))
      (∑ j : Fin n, b j ^ 2 * Real.exp (a j + t * b j)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    convert (hexp_d j).const_mul (b j) using 1; ring
  set Z := ∑ j : Fin n, Real.exp (a j + t * b j)
  set N := ∑ j : Fin n, b j * Real.exp (a j + t * b j)
  set Q2 := ∑ j : Fin n, b j ^ 2 * Real.exp (a j + t * b j)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hq := hN_d.div hZ_d hZ_pos.ne'
  convert hq using 1
  dsimp only [lseLineMean]
  set μ := N / Z
  have hvar : ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 =
      Q2 / Z - μ ^ 2 := by
    have hpt : ∀ j : Fin n,
        (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 =
          (b j ^ 2 * Real.exp (a j + t * b j)) / Z -
            2 * μ * ((b j * Real.exp (a j + t * b j)) / Z) +
            μ ^ 2 * (Real.exp (a j + t * b j) / Z) := fun j => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, div_self hZ_pos.ne']
    change Q2 / Z - 2 * μ * μ + μ ^ 2 * 1 = Q2 / Z - μ ^ 2
    ring
  rw [hvar]
  change Q2 / Z - (N / Z) ^ 2 = (Q2 * Z - N * N) / Z ^ 2
  field_simp [hZ_pos.ne']

private lemma lseLine_convex_smooth_lip {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    {B : ℝ} (hB : ∀ j : Fin n, |b j| ≤ B) :
    lseLine a b 0 + lseLineMean a b 0 ≤ lseLine a b 1 ∧
      lseLine a b 1 ≤ lseLine a b 0 + lseLineMean a b 0 + B ^ 2 / 2 ∧
      |lseLine a b 1 - lseLine a b 0| ≤ B := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg (b ⟨0, hn⟩)) (hB ⟨0, hn⟩)
  have hvar_bounds : ∀ t : ℝ,
      0 ≤ deriv (lseLineMean a b) t ∧ deriv (lseLineMean a b) t ≤ B ^ 2 := by
    intro t
    rw [(hasDerivAt_lseLineMean hn a b t).deriv]
    set Z := ∑ j : Fin n, Real.exp (a j + t * b j)
    set μ := lseLineMean a b t
    have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hnn : 0 ≤ ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (div_nonneg (Real.exp_pos _).le hZ_pos.le) (sq_nonneg _)
    have hup : ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 ≤ B ^ 2 := by
      have hvar : ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 =
          (∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * b j ^ 2) - μ ^ 2 := by
        have hpt : ∀ j : Fin n,
            (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2 =
              (Real.exp (a j + t * b j) / Z) * b j ^ 2 -
                2 * μ * ((b j * Real.exp (a j + t * b j)) / Z) +
                μ ^ 2 * (Real.exp (a j + t * b j) / Z) := fun j => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.sum_div, div_self hZ_pos.ne']
        change (∑ j, Real.exp (a j + t * b j) / Z * b j ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = _
        ring
      rw [hvar]
      have hsq_le : ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * b j ^ 2 ≤ B ^ 2 := by
        calc ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * b j ^ 2
            ≤ ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * B ^ 2 := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_
                (div_nonneg (Real.exp_pos _).le hZ_pos.le)
              have hj := abs_le.mp (hB j)
              nlinarith
          _ = B ^ 2 := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hZ_pos.ne', one_mul]
      linarith [sq_nonneg μ]
    exact ⟨hnn, hup⟩
  have hmean_abs : ∀ t : ℝ, |lseLineMean a b t| ≤ B := by
    intro t
    set Z := ∑ j : Fin n, Real.exp (a j + t * b j)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    dsimp only [lseLineMean]
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc |∑ j : Fin n, b j * Real.exp (a j + t * b j)|
        ≤ ∑ j : Fin n, |b j * Real.exp (a j + t * b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, B * Real.exp (a j + t * b j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hB j) (Real.exp_pos _).le
      _ = B * Z := (Finset.mul_sum _ _ _).symm
  have hmean_mono : MonotoneOn (lseLineMean a b) (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hasDerivAt_lseLineMean hn a b t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_lseLineMean hn a b t).differentiableAt.differentiableWithinAt)
      (fun t _ => (hvar_bounds t).1)
  have hmean_sub_anti : MonotoneOn (fun t => B ^ 2 * t - lseLineMean a b t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro t _
      exact (((continuousAt_const.mul continuousAt_id).sub
        (hasDerivAt_lseLineMean hn a b t).continuousAt)).continuousWithinAt
    · intro t _
      exact (((differentiableAt_const _).mul differentiableAt_id).sub
        (hasDerivAt_lseLineMean hn a b t).differentiableAt).differentiableWithinAt
    · intro t _
      have hd1 : HasDerivAt (fun s => B ^ 2 * s) (B ^ 2) t := by
        simpa only [mul_one] using (hasDerivAt_id t).const_mul (B ^ 2)
      have hd : HasDerivAt (fun s => B ^ 2 * s - lseLineMean a b s)
          (B ^ 2 - (let Z := ∑ j : Fin n, Real.exp (a j + t * b j)
            let μ := lseLineMean a b t
            ∑ j : Fin n, (Real.exp (a j + t * b j) / Z) * (b j - μ) ^ 2)) t :=
        hd1.sub (hasDerivAt_lseLineMean hn a b t)
      rw [hd.deriv]
      have hup := (hvar_bounds t).2
      rw [(hasDerivAt_lseLineMean hn a b t).deriv] at hup
      linarith
  have hconv : lseLine a b 0 + lseLineMean a b 0 ≤ lseLine a b 1 := by
    let g := fun t => lseLine a b t - t * lseLineMean a b 0
    have hgd : ∀ t, HasDerivAt g (lseLineMean a b t - lseLineMean a b 0) t := fun t => by
      convert (hasDerivAt_lseLine hn a b t).sub ((hasDerivAt_id t).mul_const (lseLineMean a b 0))
        using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hgd t).deriv]
          have hmt := hmean_mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
          linarith)
    have := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [g] at this; linarith
  have hsmooth : lseLine a b 1 ≤ lseLine a b 0 + lseLineMean a b 0 + B ^ 2 / 2 := by
    let g := fun t => t * lseLineMean a b 0 + B ^ 2 / 2 * t ^ 2 - lseLine a b t
    have hgd : ∀ t, HasDerivAt g (lseLineMean a b 0 + B ^ 2 * t - lseLineMean a b t) t := fun t => by
      have h1 : HasDerivAt (fun s => s * lseLineMean a b 0) (lseLineMean a b 0) t := by
        simpa only [one_mul] using (hasDerivAt_id t).mul_const (lseLineMean a b 0)
      have h2 : HasDerivAt (fun s => B ^ 2 / 2 * s ^ 2) (B ^ 2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (B ^ 2 / 2) using 1; ring
      exact (h1.add h2).sub (hasDerivAt_lseLine hn a b t)
    have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (hgd t).continuousAt.continuousWithinAt)
        (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hgd t).deriv]
          have hmt := hmean_sub_anti ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
          simp only [mul_zero, zero_sub] at hmt
          linarith)
    have := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [g] at this; linarith
  have hlip : |lseLine a b 1 - lseLine a b 0| ≤ B := by
    have hup : lseLine a b 1 - lseLine a b 0 ≤ B := by
      let g := fun t => B * t - lseLine a b t
      have hgd : ∀ t, HasDerivAt g (B - lseLineMean a b t) t := fun t => by
        simpa only [mul_one] using
          ((hasDerivAt_id t).const_mul B).sub (hasDerivAt_lseLine hn a b t)
      have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t _ => by rw [(hgd t).deriv]; linarith [(abs_le.mp (hmean_abs t)).2])
      have := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      dsimp only [g] at this; linarith
    have hlo : -B ≤ lseLine a b 1 - lseLine a b 0 := by
      let g := fun t => lseLine a b t + B * t
      have hgd : ∀ t, HasDerivAt g (lseLineMean a b t + B) t := fun t => by
        simpa only [mul_one] using
          (hasDerivAt_lseLine hn a b t).add ((hasDerivAt_id t).const_mul B)
      have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t _ => by rw [(hgd t).deriv]; linarith [(abs_le.mp (hmean_abs t)).1])
      have := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      dsimp only [g] at this; linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  exact ⟨hconv, hsmooth, hlip⟩

private lemma shiftedLogit_add_smul {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (X : Fin n → Fin d → Bool) (istar j : Fin n) :
    shiftedLogit (Q + t • H) X istar j =
      shiftedLogit Q X istar j + t * shiftedLogit H X istar j := by
  have hat : ∀ l : Fin n,
      attnLogit (Q + t • H) X (X istar) l =
        attnLogit Q X (X istar) l + t * attnLogit H X (X istar) l := fun l => by
    dsimp only [attnLogit]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  dsimp only [shiftedLogit]
  rw [hat j, hat istar]; ring

private lemma iclCELoss_eq_lseLine {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss (Q + t • H) X istar =
      lseLine (shiftedLogit Q X istar) (shiftedLogit H X istar) t -
        Real.log (matchCount X istar : ℝ) := by
  have hm_pos : (0 : ℝ) < (matchCount X istar : ℝ) := by
    exact_mod_cast matchCount_pos X istar
  have hZ_pos : 0 < ∑ l : Fin n, Real.exp (shiftedLogit (Q + t • H) X istar l) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨istar, Finset.mem_univ istar⟩
  dsimp only [iclCELoss, lseLine]
  rw [matchProb_eq_count_div_shifted, Real.log_div hm_pos.ne' hZ_pos.ne']
  have hcongr : ∑ l : Fin n, Real.exp (shiftedLogit (Q + t • H) X istar l) =
      ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l + t * shiftedLogit H X istar l) :=
    Finset.sum_congr rfl fun l _ => by rw [shiftedLogit_add_smul]
  rw [hcongr]; ring

private lemma lseLineMean_zero_eq_frobInner {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    lseLineMean (shiftedLogit Q X istar) (shiftedLogit H X istar) 0 =
      frobInner (iclCEGrad Q X istar) H := by
  dsimp only [lseLineMean]
  simp only [zero_mul, add_zero]
  rw [Finset.sum_div]
  have hpt : ∀ j : Fin n,
      shiftedLogit H X istar j * Real.exp (shiftedLogit Q X istar j) /
          ∑ l : Fin n, Real.exp (shiftedLogit Q X istar l) =
        if X j ≠ X istar then
          attnProb Q X (X istar) j *
            ∑ a : Fin d, ∑ b : Fin d, ((sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b)) * H a b
        else 0 := fun j => by
    have hshift : shiftedLogit H X istar j =
        ∑ a : Fin d, ∑ b : Fin d, ((sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b)) * H a b := by
      dsimp only [shiftedLogit, attnLogit]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    by_cases hne : X j ≠ X istar
    · rw [if_pos hne, mul_div_assoc, mul_comm (shiftedLogit H X istar j),
        ← attnProb_eq_shifted, hshift]
    · push_neg at hne
      rw [if_neg (not_not.mpr hne)]
      have h0 : shiftedLogit H X istar j = 0 := shiftedLogit_eq_zero_of_eq H X istar j hne
      rw [h0, zero_mul, zero_div]
  simp_rw [hpt]
  rw [frobInner_eq_sum, Fintype.sum_prod_type]
  have hexp : ∀ j : Fin n,
      (if X j ≠ X istar then
        attnProb Q X (X istar) j *
          ∑ a : Fin d, ∑ b : Fin d, ((sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b)) * H a b
       else 0) =
      ∑ a : Fin d, ∑ b : Fin d,
        (if X j ≠ X istar then
          attnProb Q X (X istar) j * ((sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b))
         else 0) * H a b := fun j => by
    by_cases hne : X j ≠ X istar
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · simp [hne]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]; rfl

private lemma abs_shiftedLogit_le {d n : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar j : Fin n) :
    |shiftedLogit H X istar j| ≤ 2 * (d : ℝ) * frobNorm H := by
  let U : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun a b => (sgnB (X j a) - sgnB (X istar a)) * sgnB (X istar b)
  have heq : shiftedLogit H X istar j = frobInner U H := by
    dsimp only [shiftedLogit, attnLogit]
    rw [← Finset.sum_sub_distrib, frobInner_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [U, Matrix.of_apply]; ring
  have hU_sq : frobNorm U ^ 2 ≤ (2 * (d : ℝ)) ^ 2 := by
    rw [M31.frobNorm_sq_eq_sum]
    have hpt : ∀ a b : Fin d, U a b ^ 2 ≤ 4 := fun a b => by
      simp only [U, Matrix.of_apply]
      cases X j a <;> cases X istar a <;> cases X istar b <;> norm_num [sgnB]
    calc ∑ a : Fin d, ∑ b : Fin d, U a b ^ 2
        ≤ ∑ _a : Fin d, ∑ _b : Fin d, (4 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
      _ = (2 * (d : ℝ)) ^ 2 := by simp; ring
  have hU_le : frobNorm U ≤ 2 * (d : ℝ) := by
    have hsr := Real.sqrt_le_sqrt hU_sq
    rwa [Real.sqrt_sq (frobNorm_nonneg U), Real.sqrt_sq (by positivity)] at hsr
  have hpos : frobInner U H ≤ 2 * (d : ℝ) * frobNorm H :=
    (M31.frobInner_le_mul_frobNorm U H).trans
      (mul_le_mul_of_nonneg_right hU_le (frobNorm_nonneg H))
  have hneg : -frobInner U H ≤ 2 * (d : ℝ) * frobNorm H := by
    have hfi : -frobInner U H = frobInner U (-H) := by
      simp only [frobInner_eq_sum, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    have hfn : frobNorm (-H) = frobNorm H := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using frobNorm_smul (-1 : ℝ) H
    rw [hfi]
    exact (M31.frobInner_le_mul_frobNorm U (-H)).trans
      (by rw [hfn]; exact mul_le_mul_of_nonneg_right hU_le (frobNorm_nonneg H))
  rw [heq]
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-- Exact directional derivative of `iclCELoss` in any matrix direction `H`. -/
theorem hasDerivAt_iclCELoss_dir {d n : ℕ} (Q H : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    HasDerivAt (fun t : ℝ => iclCELoss (Q + t • H) X istar)
      (frobInner (iclCEGrad Q X istar) H) 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  have hfun : (fun t : ℝ => iclCELoss (Q + t • H) X istar) =
      fun t : ℝ => lseLine (shiftedLogit Q X istar) (shiftedLogit H X istar) t -
        Real.log (matchCount X istar : ℝ) :=
    funext fun t => iclCELoss_eq_lseLine Q H t X istar
  rw [hfun, ← lseLineMean_zero_eq_frobInner Q H X istar]
  exact (hasDerivAt_lseLine hn (shiftedLogit Q X istar) (shiftedLogit H X istar) 0).sub_const _

/-- Exact entrywise partial derivative of `iclCELoss` at entry `(a, b)`. -/
theorem hasDerivAt_iclCELoss_entry {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) (a b : Fin d) :
    HasDerivAt
      (fun t : ℝ => iclCELoss (Q + t • Matrix.of (fun r c => if r = a ∧ c = b then (1 : ℝ) else 0))
        X istar)
      (iclCEGrad Q X istar a b) 0 := by
  let E : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c => if r = a ∧ c = b then 1 else 0
  have hd := hasDerivAt_iclCELoss_dir Q E X istar
  have hfi : frobInner (iclCEGrad Q X istar) E = iclCEGrad Q X istar a b := by
    rw [frobInner_eq_sum, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [E]
      · intro c _ hc; simp [E, hc]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [E, hr]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rwa [hfi] at hd

/-- Global convexity of `iclCELoss` on all of `ℝ^{d × d}` for every prompt `(X, i*)`. -/
theorem iclCELoss_convex {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) ≤ iclCELoss Q' X istar := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  have h := (lseLine_convex_smooth_lip hn (shiftedLogit Q X istar) (shiftedLogit (Q' - Q) X istar)
    (fun j => abs_shiftedLogit_le (Q' - Q) X istar j)).1
  have h0 := iclCELoss_eq_lseLine Q (Q' - Q) 0 X istar
  have h1 := iclCELoss_eq_lseLine Q (Q' - Q) 1 X istar
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h0 h1
  rw [h0, h1, ← lseLineMean_zero_eq_frobInner Q (Q' - Q) X istar]
  linarith

/-- Global `4 d²`-smoothness of `iclCELoss` in Frobenius norm for every prompt `(X, i*)`. -/
theorem iclCELoss_smooth {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    iclCELoss Q' X istar ≤
      iclCELoss Q X istar + frobInner (iclCEGrad Q X istar) (Q' - Q) +
        (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2 := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  have h := (lseLine_convex_smooth_lip hn (shiftedLogit Q X istar) (shiftedLogit (Q' - Q) X istar)
    (fun j => abs_shiftedLogit_le (Q' - Q) X istar j)).2.1
  have h0 := iclCELoss_eq_lseLine Q (Q' - Q) 0 X istar
  have h1 := iclCELoss_eq_lseLine Q (Q' - Q) 1 X istar
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h0 h1
  rw [h0, h1, ← lseLineMean_zero_eq_frobInner Q (Q' - Q) X istar]
  have hsq : (2 * (d : ℝ) * frobNorm (Q' - Q)) ^ 2 / 2 =
      (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2 := by ring
  linarith

/-- Global `2 d`-Lipschitzness of `iclCELoss` in Frobenius norm for every prompt `(X, i*)`. -/
theorem iclCELoss_lipschitz {d n : ℕ} (Q Q' : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    |iclCELoss Q' X istar - iclCELoss Q X istar| ≤ 2 * (d : ℝ) * frobNorm (Q' - Q) := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  have h := (lseLine_convex_smooth_lip hn (shiftedLogit Q X istar) (shiftedLogit (Q' - Q) X istar)
    (fun j => abs_shiftedLogit_le (Q' - Q) X istar j)).2.2
  have h0 := iclCELoss_eq_lseLine Q (Q' - Q) 0 X istar
  have h1 := iclCELoss_eq_lseLine Q (Q' - Q) 1 X istar
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h0 h1
  rw [h0, h1, sub_sub_sub_cancel_right]
  exact h

/-- Explicit range bound on any Frobenius ball: `0 ≤ iclCELoss Q X i* ≤ log n + 2 d ‖Q‖_F`. -/
theorem iclCELoss_ball_bound {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    0 ≤ iclCELoss Q X istar ∧
      iclCELoss Q X istar ≤ Real.log (n : ℝ) + 2 * (d : ℝ) * frobNorm Q := by
  refine ⟨iclCELoss_nonneg Q X istar, ?_⟩
  have hlip := (abs_le.mp (iclCELoss_lipschitz 0 Q X istar)).2
  rw [sub_zero] at hlip
  linarith [iclCELoss_zero_le_log_n X istar]

/-! ### Part 3: Exact Population Gradient Symmetry & Identity QK Alignment -/

/-- Flipping coordinate `a` of every key in a prompt (involution preserving all pairwise dot products). -/
private def flipPromptCoord {d n : ℕ} (a : Fin d) : Prompt d n ≃ Prompt d n :=
  let flipVec : (Fin d → Bool) → (Fin d → Bool) := fun x c => if c = a then !x c else x c
  have hinv : ∀ x, flipVec (flipVec x) = x := fun x => funext fun c => by
    dsimp only [flipVec]; split_ifs <;> simp
  { toFun := fun p => (fun j => flipVec (p.1 j), p.2)
    invFun := fun p => (fun j => flipVec (p.1 j), p.2)
    left_inv := fun p => Prod.ext (funext fun j => hinv (p.1 j)) rfl
    right_inv := fun p => Prod.ext (funext fun j => hinv (p.1 j)) rfl }

/-- Swapping coordinates `a` and `b` of every key in a prompt (involution preserving scalar logits). -/
private def swapPromptCoord {d n : ℕ} (a b : Fin d) : Prompt d n ≃ Prompt d n :=
  let swapVec : (Fin d → Bool) → (Fin d → Bool) := fun x c => x (Equiv.swap a b c)
  have hinv : ∀ x, swapVec (swapVec x) = x := fun x => funext fun c => by
    dsimp only [swapVec]; rw [Equiv.swap_apply_self]
  { toFun := fun p => (fun j => swapVec (p.1 j), p.2)
    invFun := fun p => (fun j => swapVec (p.1 j), p.2)
    left_inv := fun p => Prod.ext (funext fun j => hinv (p.1 j)) rfl
    right_inv := fun p => Prod.ext (funext fun j => hinv (p.1 j)) rfl }

private lemma attnLogit_scalar_flip {d n : ℕ} (β : ℝ) (a : Fin d) (p : Prompt d n) (j : Fin n) :
    attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ))
      (flipPromptCoord a p).1 ((flipPromptCoord a p).1 (flipPromptCoord a p).2) j =
      attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 (p.1 p.2) j := by
  dsimp only [attnLogit, flipPromptCoord, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hrc : r = c
  · subst hrc
    by_cases hra : r = a
    · subst hra; simp only [↓reduceIte, sgnB_not]; ring
    · simp [hra]
  · simp [Matrix.one_apply, hrc]

private lemma attnProb_scalar_flip {d n : ℕ} (β : ℝ) (a : Fin d) (p : Prompt d n) (j : Fin n) :
    attnProb (β • (1 : Matrix (Fin d) (Fin d) ℝ))
      (flipPromptCoord a p).1 ((flipPromptCoord a p).1 (flipPromptCoord a p).2) j =
      attnProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 (p.1 p.2) j := by
  dsimp only [attnProb]
  simp_rw [attnLogit_scalar_flip β a p]

private lemma attnLogit_scalar_swap {d n : ℕ} (β : ℝ) (a b : Fin d) (p : Prompt d n) (j : Fin n) :
    attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ))
      (swapPromptCoord a b p).1 ((swapPromptCoord a b p).1 (swapPromptCoord a b p).2) j =
      attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 (p.1 p.2) j := by
  have hscal : ∀ (X : Fin n → Fin d → Bool) (xq : Fin d → Bool),
      attnLogit (β • (1 : Matrix (Fin d) (Fin d) ℝ)) X xq j =
        β * ∑ r : Fin d, sgnB (X j r) * sgnB (xq r) := fun X xq => by
    dsimp only [attnLogit]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hscal, hscal]
  congr 1
  exact Equiv.sum_comp (Equiv.swap a b) (fun r => sgnB (p.1 j r) * sgnB (p.1 p.2 r))

private lemma attnProb_scalar_swap {d n : ℕ} (β : ℝ) (a b : Fin d) (p : Prompt d n) (j : Fin n) :
    attnProb (β • (1 : Matrix (Fin d) (Fin d) ℝ))
      (swapPromptCoord a b p).1 ((swapPromptCoord a b p).1 (swapPromptCoord a b p).2) j =
      attnProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 (p.1 p.2) j := by
  dsimp only [attnProb]
  simp_rw [attnLogit_scalar_swap β a b p]

/-- Exact population gradient at `Q = 0`: `∇_Q L_pop(0) = -((n - 1) / n) • I_d` for ALL `d, n ≥ 1`. -/
theorem iclPopCEGrad_zero {d n : ℕ} (hn : 0 < n) :
    iclPopCEGrad d n (0 : Matrix (Fin d) (Fin d) ℝ) =
      -(((n : ℝ) - 1) / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext a b
  have hcard_pos := card_prompt_pos (d := d) hn
  have hprob0 : ∀ (X : Fin n → Fin d → Bool) (xq : Fin d → Bool) (j : Fin n),
      attnProb (0 : Matrix (Fin d) (Fin d) ℝ) X xq j = (n : ℝ)⁻¹ := fun X xq j => by
    simp [attnProb, attnLogit, one_div]
  dsimp only [iclPopCEGrad, Matrix.of_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hgrad_pt : ∀ p : Prompt d n,
        iclCEGrad (0 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 a a =
          (n : ℝ)⁻¹ * ∑ j : Fin n,
            if j ≠ p.2 then sgnB (p.1 j a) * sgnB (p.1 p.2 a) - 1 else 0 := fun p => by
      dsimp only [iclCEGrad, Matrix.of_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hprob0]
      by_cases hne : p.1 j ≠ p.1 p.2
      · have hji : j ≠ p.2 := fun h => hne (by rw [h])
        rw [if_pos hne, if_pos hji]
        have hsq := sgnB_mul_self (p.1 p.2 a)
        calc (n : ℝ)⁻¹ * ((sgnB (p.1 j a) - sgnB (p.1 p.2 a)) * sgnB (p.1 p.2 a))
            = (n : ℝ)⁻¹ * (sgnB (p.1 j a) * sgnB (p.1 p.2 a) -
                sgnB (p.1 p.2 a) * sgnB (p.1 p.2 a)) := by ring
          _ = (n : ℝ)⁻¹ * (sgnB (p.1 j a) * sgnB (p.1 p.2 a) - 1) := by rw [hsq]
      · push_neg at hne
        rw [if_neg (not_not.mpr hne)]
        by_cases hji : j ≠ p.2
        · rw [if_pos hji, hne, sgnB_mul_self, sub_self, mul_zero]
        · rw [if_neg hji, mul_zero]
    simp_rw [hgrad_pt]
    rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
    have hinner : ∀ istar : Fin n,
        ∑ X : Fin n → Fin d → Bool, ∑ j : Fin n,
          (if j ≠ istar then sgnB (X j a) * sgnB (X istar a) - 1 else 0) =
          -((n : ℝ) - 1) * ((2 : ℝ) ^ d) ^ n := fun istar => by
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin n,
          ∑ X : Fin n → Fin d → Bool,
            (if j ≠ istar then sgnB (X j a) * sgnB (X istar a) - 1 else 0) =
            if j ≠ istar then -(((2 : ℝ) ^ d) ^ n) else 0 := fun j => by
        by_cases hji : j ≠ istar
        · simp_rw [if_pos hji]
          rw [Finset.sum_sub_distrib]
          let e : (Fin n → Fin d → Bool) ≃ (Fin n → Fin d → Bool) :=
            let flipOne : (Fin n → Fin d → Bool) → (Fin n → Fin d → Bool) :=
              fun X l c => if l = j ∧ c = a then !(X l c) else X l c
            { toFun := flipOne
              invFun := flipOne
              left_inv := fun X => funext fun l => funext fun c => by
                dsimp only [flipOne]; split_ifs <;> simp
              right_inv := fun X => funext fun l => funext fun c => by
                dsimp only [flipOne]; split_ifs <;> simp }
          have hzero : ∑ X : Fin n → Fin d → Bool, sgnB (X j a) * sgnB (X istar a) = 0 := by
            have hneg : ∑ X : Fin n → Fin d → Bool, sgnB (X j a) * sgnB (X istar a) =
                -∑ X : Fin n → Fin d → Bool, sgnB (X j a) * sgnB (X istar a) := by
              rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp e]
              refine Finset.sum_congr rfl fun X _ => ?_
              have h1 : e X j a = !(X j a) := by simp [e]
              have h2 : e X istar a = X istar a := by simp [e, Ne.symm hji]
              rw [h1, h2, sgnB_not, neg_mul]
            linarith
          rw [hzero, zero_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          have hc : Fintype.card (Fin n → Fin d → Bool) = (2 ^ d) ^ n := by
            simp [Fintype.card_pi, Fintype.card_bool]
          rw [show (Fintype.card (Fin n → Fin d → Bool) : ℝ) = ((2 : ℝ) ^ d) ^ n by
            exact_mod_cast hc]
        · simp [hji]
      simp_rw [hterm]
      have hpt : ∀ j : Fin n,
          (if j ≠ istar then -(((2 : ℝ) ^ d) ^ n) else 0) =
            -(((2 : ℝ) ^ d) ^ n) - (if j = istar then -(((2 : ℝ) ^ d) ^ n) else 0) := by
        intro j; by_cases hj : j = istar <;> simp [hj]
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ istar]
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (Fintype.card (Prompt d n) : ℝ) = ((2 : ℝ) ^ d) ^ n * (n : ℝ) by
      rw [card_prompt_eq]; push_cast; ring]
    have h2dn_ne : ((2 : ℝ) ^ d) ^ n ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [h2dn_ne, hn_ne]
  · simp only [hab, ↓reduceIte, mul_zero]
    have hzero : ∑ p : Prompt d n,
        iclCEGrad (0 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 a b = 0 := by
      have hneg : ∑ p : Prompt d n, iclCEGrad (0 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 a b =
          -∑ p : Prompt d n, iclCEGrad (0 : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 a b := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (flipPromptCoord a)]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [iclCEGrad, Matrix.of_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (flipPromptCoord a p).1 j ≠ (flipPromptCoord a p).1 (flipPromptCoord a p).2 ↔
            p.1 j ≠ p.1 p.2 := by
          constructor
          · intro h heq; apply h; simp [flipPromptCoord, heq]
          · intro h heq; apply h
            funext c
            have hc := congrFun heq c
            dsimp only [flipPromptCoord, Equiv.coe_fn_mk] at hc
            split_ifs at hc with hca
            · exact Bool.not_inj hc
            · exact hc
        by_cases hne : p.1 j ≠ p.1 p.2
        · rw [if_pos (hiff.mpr hne), if_pos hne]
          have hp := attnProb_scalar_flip 0 a p j
          simp only [zero_smul] at hp
          rw [hp]
          have h1 : (flipPromptCoord a p).1 j a = !(p.1 j a) := by simp [flipPromptCoord]
          have h2 : (flipPromptCoord a p).1 (flipPromptCoord a p).2 a = !(p.1 p.2 a) := by
            simp [flipPromptCoord]
          have h3 : (flipPromptCoord a p).1 (flipPromptCoord a p).2 b = p.1 p.2 b := by
            simp [flipPromptCoord, Ne.symm hab]
          rw [h1, h2, h3, sgnB_not, sgnB_not]; ring
        · rw [if_neg (mt hiff.mp hne), if_neg hne, neg_zero]
      linarith
    rw [hzero, mul_zero]

/-- Exact population gradient symmetry along the scalar ray `Q = β • 1`:
`∇_Q L_pop(β • 1) = -g(β) • I_d` with `2 d⁻¹ 𝔼[1 - matchProb (β • 1)] ≤ g(β) ≤ 2`. -/
theorem iclPopCEGrad_scalar_diag {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (β : ℝ) :
    ∃ g : ℝ,
      iclPopCEGrad d n (β • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        -g • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      (2 / (d : ℝ)) *
          ((Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, (1 - matchProb (β • (1 : Matrix (Fin d) (Fin d) ℝ)) p.1 p.2)) ≤ g ∧
      g ≤ 2 := by
  set Q : Matrix (Fin d) (Fin d) ℝ := β • (1 : Matrix (Fin d) (Fin d) ℝ)
  set C : ℝ := (Fintype.card (Prompt d n) : ℝ)
  have hC_pos : 0 < C := card_prompt_pos hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hoff : ∀ a b : Fin d, a ≠ b → iclPopCEGrad d n Q a b = 0 := fun a b hab => by
    dsimp only [iclPopCEGrad, Matrix.of_apply]
    have hzero : ∑ p : Prompt d n, iclCEGrad Q p.1 p.2 a b = 0 := by
      have hneg : ∑ p : Prompt d n, iclCEGrad Q p.1 p.2 a b =
          -∑ p : Prompt d n, iclCEGrad Q p.1 p.2 a b := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (flipPromptCoord a)]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp only [iclCEGrad, Matrix.of_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : (flipPromptCoord a p).1 j ≠ (flipPromptCoord a p).1 (flipPromptCoord a p).2 ↔
            p.1 j ≠ p.1 p.2 := by
          constructor
          · intro h heq; apply h; simp [flipPromptCoord, heq]
          · intro h heq; apply h
            funext c
            have hc := congrFun heq c
            dsimp only [flipPromptCoord, Equiv.coe_fn_mk] at hc
            split_ifs at hc with hca
            · exact Bool.not_inj hc
            · exact hc
        by_cases hne : p.1 j ≠ p.1 p.2
        · rw [if_pos (hiff.mpr hne), if_pos hne, attnProb_scalar_flip β a p j]
          have h1 : (flipPromptCoord a p).1 j a = !(p.1 j a) := by simp [flipPromptCoord]
          have h2 : (flipPromptCoord a p).1 (flipPromptCoord a p).2 a = !(p.1 p.2 a) := by
            simp [flipPromptCoord]
          have h3 : (flipPromptCoord a p).1 (flipPromptCoord a p).2 b = p.1 p.2 b := by
            simp [flipPromptCoord, Ne.symm hab]
          rw [h1, h2, h3, sgnB_not, sgnB_not]; ring
        · rw [if_neg (mt hiff.mp hne), if_neg hne, neg_zero]
      linarith
    rw [hzero, mul_zero]
  have hdiag : ∀ a b : Fin d, iclPopCEGrad d n Q a a = iclPopCEGrad d n Q b b := fun a b => by
    dsimp only [iclPopCEGrad, Matrix.of_apply]
    congr 1
    rw [← Equiv.sum_comp (swapPromptCoord a b)]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [iclCEGrad, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (swapPromptCoord a b p).1 j ≠
        (swapPromptCoord a b p).1 (swapPromptCoord a b p).2 ↔ p.1 j ≠ p.1 p.2 := by
      constructor
      · intro h heq; apply h; simp [swapPromptCoord, heq]
      · intro h heq; apply h
        funext c
        have hc := congrFun heq (Equiv.swap a b c)
        dsimp only [swapPromptCoord, Equiv.coe_fn_mk] at hc
        rwa [Equiv.swap_apply_self] at hc
    by_cases hne : p.1 j ≠ p.1 p.2
    · rw [if_pos (hiff.mpr hne), if_pos hne, attnProb_scalar_swap β a b p j]
      dsimp only [swapPromptCoord, Equiv.coe_fn_mk]
      simp only [Equiv.swap_apply_left]
    · rw [if_neg (mt hiff.mp hne), if_neg hne]
  let a0 : Fin d := ⟨0, hd⟩
  let g : ℝ := -iclPopCEGrad d n Q a0 a0
  have hmat : iclPopCEGrad d n Q = -g • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one, g, neg_neg]
      exact hdiag a a0
    · simp only [Matrix.smul_apply, Matrix.one_apply, hab, ↓reduceIte, smul_eq_mul, mul_zero]
      exact hoff a b hab
  have htrace_eq : (d : ℝ) * g =
      C⁻¹ * ∑ p : Prompt d n, ∑ j : Fin n,
        if p.1 j ≠ p.1 p.2 then
          attnProb Q p.1 (p.1 p.2) j *
            ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
        else 0 := by
    have hd_sum : (d : ℝ) * g = -∑ a : Fin d, iclPopCEGrad d n Q a a := by
      have : ∑ a : Fin d, iclPopCEGrad d n Q a a = (d : ℝ) * (-g) := by
        calc ∑ a : Fin d, iclPopCEGrad d n Q a a
            = ∑ _a : Fin d, (-g) := Finset.sum_congr rfl fun a _ => by
                dsimp only [g]; rw [neg_neg]; exact hdiag a a0
          _ = (d : ℝ) * (-g) := by simp
      linarith
    rw [hd_sum]
    dsimp only [iclPopCEGrad, Matrix.of_apply]
    rw [← Finset.mul_sum, ← mul_neg, Finset.sum_comm, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [iclCEGrad, Matrix.of_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hne : p.1 j ≠ p.1 p.2
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, ← Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      rw [← mul_neg]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq := sgnB_mul_self (p.1 p.2 a)
      linarith
    · simp [hne]
  have h1m : ∀ p : Prompt d n,
      (∑ j : Fin n, if p.1 j ≠ p.1 p.2 then attnProb Q p.1 (p.1 p.2) j else 0) =
        1 - matchProb Q p.1 p.2 := fun p => by
    have hsum1 := attnProb_sum_eq_one hn Q p.1 (p.1 p.2)
    have hpt : ∀ j : Fin n,
        (if p.1 j = p.1 p.2 then attnProb Q p.1 (p.1 p.2) j else 0) +
          (if p.1 j ≠ p.1 p.2 then attnProb Q p.1 (p.1 p.2) j else 0) =
          attnProb Q p.1 (p.1 p.2) j := fun j => by
      by_cases hj : p.1 j = p.1 p.2 <;> simp [hj]
    dsimp only [matchProb]
    have hadd := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun j : Fin n => if p.1 j = p.1 p.2 then attnProb Q p.1 (p.1 p.2) j else 0)
      (g := fun j : Fin n => if p.1 j ≠ p.1 p.2 then attnProb Q p.1 (p.1 p.2) j else 0)
    simp_rw [hpt] at hadd
    linarith
  have hdg_lo : 2 * (C⁻¹ * ∑ p : Prompt d n, (1 - matchProb Q p.1 p.2)) ≤ (d : ℝ) * g := by
    rw [htrace_eq]
    have hsum_lo : ∑ p : Prompt d n, 2 * (1 - matchProb Q p.1 p.2) ≤
        ∑ p : Prompt d n, ∑ j : Fin n,
          if p.1 j ≠ p.1 p.2 then
            attnProb Q p.1 (p.1 p.2) j *
              ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
          else 0 := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← h1m p, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hne : p.1 j ≠ p.1 p.2
      · rw [if_pos hne, if_pos hne, mul_comm 2]
        refine mul_le_mul_of_nonneg_left ?_ (attnProb_pos Q p.1 (p.1 p.2) j).le
        have hdiff : ∃ r : Fin d, p.1 j r ≠ p.1 p.2 r := by
          by_contra hall; push_neg at hall; exact hne (funext hall)
        rcases hdiff with ⟨r, hr⟩
        have hnn : ∀ a : Fin d, 0 ≤ 1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a) := fun a => by
          cases p.1 j a <;> cases p.1 p.2 a <;> norm_num [sgnB]
        have hr_eq : 1 - sgnB (p.1 j r) * sgnB (p.1 p.2 r) = 2 := by
          cases h1 : p.1 j r <;> cases h2 : p.1 p.2 r
          · exact (hr (h1.trans h2.symm)).elim
          · norm_num [sgnB]
          · norm_num [sgnB]
          · exact (hr (h1.trans h2.symm)).elim
        calc (2 : ℝ) = 1 - sgnB (p.1 j r) * sgnB (p.1 p.2 r) := hr_eq.symm
          _ ≤ ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a)) :=
              Finset.single_le_sum (fun a _ => hnn a) (Finset.mem_univ r)
      · rw [if_neg hne, if_neg hne, mul_zero]
    rw [← Finset.mul_sum] at hsum_lo
    have hmul := mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hC_pos.le)
    linarith
  have hdg_hi : (d : ℝ) * g ≤ 2 * (d : ℝ) := by
    rw [htrace_eq]
    have hsum_hi : ∑ p : Prompt d n, ∑ j : Fin n,
          (if p.1 j ≠ p.1 p.2 then
            attnProb Q p.1 (p.1 p.2) j *
              ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
          else 0) ≤ C * (2 * (d : ℝ)) := by
      have hpt : ∀ p : Prompt d n,
          ∑ j : Fin n, (if p.1 j ≠ p.1 p.2 then
            attnProb Q p.1 (p.1 p.2) j *
              ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
          else 0) ≤ 2 * (d : ℝ) := fun p => by
        calc ∑ j : Fin n, (if p.1 j ≠ p.1 p.2 then
              attnProb Q p.1 (p.1 p.2) j *
                ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
            else 0)
            ≤ ∑ j : Fin n, attnProb Q p.1 (p.1 p.2) j * (2 * (d : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hne : p.1 j ≠ p.1 p.2
              · rw [if_pos hne]
                refine mul_le_mul_of_nonneg_left ?_ (attnProb_pos Q p.1 (p.1 p.2) j).le
                calc ∑ a : Fin d, (1 - sgnB (p.1 j a) * sgnB (p.1 p.2 a))
                    ≤ ∑ _a : Fin d, (2 : ℝ) :=
                      Finset.sum_le_sum fun a _ => by
                        cases p.1 j a <;> cases p.1 p.2 a <;> norm_num [sgnB]
                  _ = 2 * (d : ℝ) := by simp; ring
              · rw [if_neg hne]
                exact mul_nonneg (attnProb_pos Q p.1 (p.1 p.2) j).le (by positivity)
          _ = 2 * (d : ℝ) := by rw [← Finset.sum_mul, attnProb_sum_eq_one hn, one_mul]
      calc _ ≤ ∑ _p : Prompt d n, (2 * (d : ℝ)) := Finset.sum_le_sum fun p _ => hpt p
        _ = C * (2 * (d : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hC_pos.le)
    calc C⁻¹ * _ ≤ C⁻¹ * (C * (2 * (d : ℝ))) := hmul
      _ = 2 * (d : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  refine ⟨g, hmat, ?_, ?_⟩
  · have := div_le_div_of_nonneg_right hdg_lo hd_pos.le
    rw [mul_div_cancel_left₀ g hd_pos.ne'] at this
    calc (2 / (d : ℝ)) * (C⁻¹ * ∑ p : Prompt d n, (1 - matchProb Q p.1 p.2))
        = (2 * (C⁻¹ * ∑ p : Prompt d n, (1 - matchProb Q p.1 p.2))) / (d : ℝ) := by ring
      _ ≤ g := this
  · have := (mul_le_mul_iff_right₀ hd_pos).mp (by linarith : (d : ℝ) * g ≤ (d : ℝ) * 2)
    exact this

/-! ### Part 4: Value-Copy MSE & Top-1 Retrieval Guarantees -/

/-- Exact Rademacher expectation equality between 1-layer softmax value-copy MSE and `valueCopyMSE`. -/
theorem valueCopyMSE_eq_bExp {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    bExp (fun v : Fin n → Bool =>
      ((∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j))) - sgnB (v istar)) ^ 2) =
      valueCopyMSE Q X istar := by
  let coef : Fin n → ℝ := fun j =>
    if j = istar then matchProb Q X istar - 1
    else if X j ≠ X istar then attnProb Q X (X istar) j
    else 0
  have hlin : ∀ v : Fin n → Bool,
      (∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j))) - sgnB (v istar) =
        ∑ j : Fin n, coef j * sgnB (v j) := fun v => by
    have hsplit : ∑ j : Fin n, attnProb Q X (X istar) j *
          (if X j = X istar then sgnB (v istar) else sgnB (v j)) =
        matchProb Q X istar * sgnB (v istar) +
          ∑ j : Fin n, if X j ≠ X istar then attnProb Q X (X istar) j * sgnB (v j) else 0 := by
      have hpt : ∀ j : Fin n,
          attnProb Q X (X istar) j * (if X j = X istar then sgnB (v istar) else sgnB (v j)) =
            (if X j = X istar then attnProb Q X (X istar) j else 0) * sgnB (v istar) +
              (if X j ≠ X istar then attnProb Q X (X istar) j * sgnB (v j) else 0) := fun j => by
        by_cases hj : X j = X istar <;> simp [hj]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
    rw [hsplit]
    have hcoef_sum : ∑ j : Fin n, coef j * sgnB (v j) =
        (matchProb Q X istar - 1) * sgnB (v istar) +
          ∑ j : Fin n, if X j ≠ X istar then attnProb Q X (X istar) j * sgnB (v j) else 0 := by
      have hpt : ∀ j : Fin n,
          coef j * sgnB (v j) =
            (if j = istar then (matchProb Q X istar - 1) * sgnB (v istar) else 0) +
              (if X j ≠ X istar then attnProb Q X (X istar) j * sgnB (v j) else 0) := fun j => by
        dsimp only [coef]
        by_cases hji : j = istar
        · subst hji; simp
        · by_cases hne : X j ≠ X istar <;> simp [hji, hne]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ istar]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hcoef_sum]; ring
  have hdot : bExp (fun v : Fin n → Bool => (∑ j : Fin n, coef j * sgnB (v j)) ^ 2) =
      ∑ j : Fin n, coef j ^ 2 := by
    have horth : ∀ a b : Fin n,
        bExp (fun v : Fin n → Bool => sgnB (v a) * sgnB (v b)) = if a = b then 1 else 0 := by
      intro a b
      by_cases h : a = b
      · subst h; simp only [↓reduceIte, sgnB_mul_self]; exact bExp_const 1
      · simp only [h, ↓reduceIte]
        have hw : (fun v : Fin n → Bool => sgnB (v a) * sgnB (v b)) =
            walsh ({a, b} : Finset (Fin n)) :=
          funext fun v => by rw [walsh, Finset.prod_pair h]
        rw [hw, bExp_walsh]
        exact if_neg (Finset.insert_ne_empty a {b})
    have hexp : (fun v : Fin n → Bool => (∑ j : Fin n, coef j * sgnB (v j)) ^ 2) =
        fun v => ∑ a : Fin n, ∑ b : Fin n, (coef a * coef b) * (sgnB (v a) * sgnB (v b)) := by
      funext v; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, bExp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bExp_sum]
    calc ∑ b : Fin n, bExp (fun v => (coef a * coef b) * (sgnB (v a) * sgnB (v b)))
        = ∑ b : Fin n, (coef a * coef b) * bExp (fun v => sgnB (v a) * sgnB (v b)) :=
            Finset.sum_congr rfl fun b _ => bExp_smul _ _
      _ = ∑ b : Fin n, (coef a * coef b) * (if a = b then 1 else 0) :=
            Finset.sum_congr rfl fun b _ => by rw [horth]
      _ = coef a ^ 2 := by simp [sq]
  simp_rw [hlin]
  rw [hdot]
  dsimp only [valueCopyMSE]
  have hpt : ∀ j : Fin n,
      coef j ^ 2 =
        (if j = istar then (1 - matchProb Q X istar) ^ 2 else 0) +
          (if X j ≠ X istar then (attnProb Q X (X istar) j) ^ 2 else 0) := fun j => by
    dsimp only [coef]
    by_cases hji : j = istar
    · subst hji; simp; ring
    · by_cases hne : X j ≠ X istar <;> simp [hji, hne]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ istar]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Pointwise bridge: `valueCopyMSE Q X i* ≤ 2 * iclCELoss Q X i*`. -/
theorem valueCopyMSE_le_two_ce {d n : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin n → Fin d → Bool) (istar : Fin n) :
    valueCopyMSE Q X istar ≤ 2 * iclCELoss Q X istar := by
  have hn : 0 < n := Nat.zero_lt_of_lt istar.isLt
  set m := matchProb Q X istar
  have hm_pos : 0 < m := matchProb_pos Q X istar
  have hm_le1 : m ≤ 1 := matchProb_le_one Q X istar
  have hsq1 : (1 - m) ^ 2 ≤ 1 - m := by nlinarith
  have hrest_sum : ∑ j : Fin n, (if X j ≠ X istar then attnProb Q X (X istar) j else 0) = 1 - m := by
    have hsum1 := attnProb_sum_eq_one hn Q X (X istar)
    have hpt : ∀ j : Fin n,
        (if X j = X istar then attnProb Q X (X istar) j else 0) +
          (if X j ≠ X istar then attnProb Q X (X istar) j else 0) =
          attnProb Q X (X istar) j := fun j => by by_cases hj : X j = X istar <;> simp [hj]
    have hadd := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun j : Fin n => if X j = X istar then attnProb Q X (X istar) j else 0)
      (g := fun j : Fin n => if X j ≠ X istar then attnProb Q X (X istar) j else 0)
    simp_rw [hpt] at hadd
    dsimp only [m, matchProb]; linarith
  have hsq2 : ∑ j : Fin n, (if X j ≠ X istar then (attnProb Q X (X istar) j) ^ 2 else 0) ≤ 1 - m := by
    calc ∑ j : Fin n, (if X j ≠ X istar then (attnProb Q X (X istar) j) ^ 2 else 0)
        ≤ ∑ j : Fin n, (if X j ≠ X istar then attnProb Q X (X istar) j else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hne : X j ≠ X istar
          · rw [if_pos hne, if_pos hne]
            have hp_pos := attnProb_pos Q X (X istar) j
            have hp_le1 : attnProb Q X (X istar) j ≤ 1 :=
              (Finset.single_le_sum (fun l _ => (attnProb_pos Q X (X istar) l).le)
                (Finset.mem_univ j)).trans_eq (attnProb_sum_eq_one hn Q X (X istar))
            nlinarith
          · rw [if_neg hne, if_neg hne]
      _ = 1 - m := hrest_sum
  have hlog : 1 - m ≤ iclCELoss Q X istar := by
    dsimp only [iclCELoss]
    have := Real.log_le_sub_one_of_pos hm_pos
    linarith
  dsimp only [valueCopyMSE]
  linarith

/-- Markov Top-1 retrieval guarantee: `Pr(matchProb ≤ 1/2) ≤ iclPopCELoss / log 2`. -/
theorem prob_match_le_half_le_ce_div_log2 {d n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    ((Finset.univ.filter (fun p : Prompt d n => matchProb Q p.1 p.2 ≤ 1 / 2)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ≤
      iclPopCELoss d n Q / Real.log 2 := by
  have hC_pos : 0 < (Fintype.card (Prompt d n) : ℝ) := card_prompt_pos hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := Finset.univ.filter (fun p : Prompt d n => matchProb Q p.1 p.2 ≤ 1 / 2)
  have hsum : (A.card : ℝ) * Real.log 2 ≤ ∑ p : Prompt d n, iclCELoss Q p.1 p.2 := by
    calc (A.card : ℝ) * Real.log 2
        = ∑ _p ∈ A, Real.log 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ A, iclCELoss Q p.1 p.2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hle := (Finset.mem_filter.mp hp).2
          have hm_pos := matchProb_pos Q p.1 p.2
          have hl := Real.log_le_log hm_pos hle
          have hneg : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
            rw [one_div, Real.log_inv]
          dsimp only [iclCELoss]; linarith
      _ ≤ ∑ p : Prompt d n, iclCELoss Q p.1 p.2 :=
          Finset.sum_le_univ_sum_of_nonneg fun p => iclCELoss_nonneg Q p.1 p.2
  rw [div_le_div_iff₀ hC_pos hlog2_pos]
  dsimp only [iclPopCELoss]
  calc (A.card : ℝ) * Real.log 2
      ≤ ∑ p : Prompt d n, iclCELoss Q p.1 p.2 := hsum
    _ = ((Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, iclCELoss Q p.1 p.2) *
          (Fintype.card (Prompt d n) : ℝ) := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]

/-! ### Part 5: Unconstrained Full-Matrix Empirical GD & Automatic Ball Confinement -/

lemma iclEmpCELoss_convex {d n K : ℕ} (S : Fin K → Prompt d n)
    (Q Q' : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S Q + frobInner (iclEmpCEGrad S Q) (Q' - Q) ≤ iclEmpCELoss S Q' := by
  dsimp only [iclEmpCELoss]
  have hfi : frobInner (iclEmpCEGrad S Q) (Q' - Q) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, frobInner (iclCEGrad Q (S k).1 (S k).2) (Q' - Q) := by
    simp only [frobInner_eq_sum, iclEmpCEGrad, Matrix.of_apply]
    trans ∑ p : Fin d × Fin d, (K : ℝ)⁻¹ *
        ∑ k : Fin K, iclCEGrad Q (S k).1 (S k).2 p.1 p.2 * (Q' - Q) p.1 p.2
    · refine Finset.sum_congr rfl fun p _ => by rw [mul_assoc, Finset.sum_mul]
    · rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hfi, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ => iclCELoss_convex Q Q' (S k).1 (S k).2) (by positivity)

lemma iclEmpCELoss_smooth {d n K : ℕ} (S : Fin K → Prompt d n)
    (Q Q' : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S Q' ≤
      iclEmpCELoss S Q + frobInner (iclEmpCEGrad S Q) (Q' - Q) +
        (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2 := by
  dsimp only [iclEmpCELoss]
  have hfi : frobInner (iclEmpCEGrad S Q) (Q' - Q) =
      (K : ℝ)⁻¹ * ∑ k : Fin K, frobInner (iclCEGrad Q (S k).1 (S k).2) (Q' - Q) := by
    simp only [frobInner_eq_sum, iclEmpCEGrad, Matrix.of_apply]
    trans ∑ p : Fin d × Fin d, (K : ℝ)⁻¹ *
        ∑ k : Fin K, iclCEGrad Q (S k).1 (S k).2 p.1 p.2 * (Q' - Q) p.1 p.2
    · refine Finset.sum_congr rfl fun p _ => by rw [mul_assoc, Finset.sum_mul]
    · rw [← Finset.mul_sum, Finset.sum_comm]
  by_cases hK : K = 0
  · subst hK; simp; positivity
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    have hconst : (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2 =
        (K : ℝ)⁻¹ * ∑ _k : Fin K, (4 * (d : ℝ) ^ 2 / 2) * frobNorm (Q' - Q) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    rw [hfi, hconst, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => iclCELoss_smooth Q Q' (S k).1 (S k).2) (by positivity)

lemma iclEmpCELoss_lipschitz {d n K : ℕ} (S : Fin K → Prompt d n)
    (Q Q' : Matrix (Fin d) (Fin d) ℝ) :
    |iclEmpCELoss S Q' - iclEmpCELoss S Q| ≤ 2 * (d : ℝ) * frobNorm (Q' - Q) := by
  by_cases hK : K = 0
  · subst hK; simp [iclEmpCELoss]; exact mul_nonneg (by positivity) (frobNorm_nonneg _)
  · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    dsimp only [iclEmpCELoss]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
    calc (K : ℝ)⁻¹ * |∑ k : Fin K, (iclCELoss Q' (S k).1 (S k).2 - iclCELoss Q (S k).1 (S k).2)|
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, |iclCELoss Q' (S k).1 (S k).2 - iclCELoss Q (S k).1 (S k).2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (2 * (d : ℝ) * frobNorm (Q' - Q)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ => iclCELoss_lipschitz Q Q' (S k).1 (S k).2) (by positivity)
      _ = 2 * (d : ℝ) * frobNorm (Q' - Q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

/-- Exact one-step monotone descent for unconstrained full `d × d` matrix GD. -/
theorem icl_emp_gd_descent {d n K : ℕ} (S : Fin K → Prompt d n) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (Q : Matrix (Fin d) (Fin d) ℝ) :
    iclEmpCELoss S (iclGDStep S η Q) ≤
      iclEmpCELoss S Q - (η / 2) * frobNorm (iclEmpCEGrad S Q) ^ 2 := by
  have hsm := iclEmpCELoss_smooth S Q (iclGDStep S η Q)
  have hdiff : iclGDStep S η Q - Q = -η • iclEmpCEGrad S Q := by
    dsimp only [iclGDStep]; ext a b; simp [sub_eq_add_neg]
  rw [hdiff] at hsm
  have hfi : frobInner (iclEmpCEGrad S Q) (-η • iclEmpCEGrad S Q) =
      -η * frobNorm (iclEmpCEGrad S Q) ^ 2 := by
    rw [frobNorm_sq, frobInner_eq_sum, frobInner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  have hfn : frobNorm (-η • iclEmpCEGrad S Q) ^ 2 = η ^ 2 * frobNorm (iclEmpCEGrad S Q) ^ 2 := by
    rw [frobNorm_smul, abs_neg, abs_of_pos hη_pos]; ring
  rw [hfi, hfn] at hsm
  have hLη : 4 * (d : ℝ) ^ 2 * η ≤ 1 := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd2_pos : 0 < 4 * (d : ℝ) ^ 2 := by positivity
      calc 4 * (d : ℝ) ^ 2 * η ≤ 4 * (d : ℝ) ^ 2 * (1 / (4 * (d : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hη_le hd2_pos.le
        _ = 1 := mul_one_div_cancel hd2_pos.ne'
  have hg_nn : 0 ≤ frobNorm (iclEmpCEGrad S Q) ^ 2 := sq_nonneg _
  nlinarith

/-- Unconstrained full `d × d` matrix empirical GD from `Q₀ = 0` achieves exact `O(1 / T)` loss rate
AND automatic Frobenius ball confinement `‖Q_T‖_F ≤ 3 √d β` (no projection or regularization!). -/
theorem icl_emp_gd_loss_and_norm_bound {d n K T : ℕ} (hn : 0 < n) (hT : 0 < T)
    (S : Fin K → Prompt d n)
    {η β : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2)) (hβ : 0 ≤ β) :
    let QT := iclGDIter S η T (0 : Matrix (Fin d) (Fin d) ℝ)
    iclEmpCELoss S QT ≤
        ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) ∧
      (2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 →
        frobNorm QT ≤ 3 * Real.sqrt (d : ℝ) * β) := by
  let Qstar : Matrix (Fin d) (Fin d) ℝ := β • (1 : Matrix (Fin d) (Fin d) ℝ)
  let Qseq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t => iclGDIter S η t 0
  set Lstar : ℝ := iclEmpCELoss S Qstar
  have hLstar_le : Lstar ≤ ((n : ℝ) - 1) * Real.exp (-2 * β) := by
    by_cases hK : K = 0
    · subst hK
      simp only [Lstar, iclEmpCELoss, Nat.cast_zero, inv_zero, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    · have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
      dsimp only [Lstar, iclEmpCELoss]
      calc (K : ℝ)⁻¹ * ∑ k : Fin K, iclCELoss Qstar (S k).1 (S k).2
          ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, (((n : ℝ) - 1) * Real.exp (-2 * β)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ => iclCELoss_scalar_upper hβ (S k).1 (S k).2)
              (by positivity)
        _ = ((n : ℝ) - 1) * Real.exp (-2 * β) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  have hstep : ∀ t : ℕ,
      frobNorm (Qseq (t + 1) - Qstar) ^ 2 - frobNorm (Qseq t - Qstar) ^ 2 ≤
        2 * η * (Lstar - iclEmpCELoss S (Qseq (t + 1))) := fun t => by
    have hdesc := icl_emp_gd_descent S hη_pos hη_le (Qseq t)
    have hconv := iclEmpCELoss_convex S (Qseq t) Qstar
    have hexp : frobNorm (Qseq (t + 1) - Qstar) ^ 2 =
        frobNorm (Qseq t - Qstar) ^ 2 - 2 * η * frobInner (iclEmpCEGrad S (Qseq t)) (Qseq t - Qstar) +
          η ^ 2 * frobNorm (iclEmpCEGrad S (Qseq t)) ^ 2 := by
      have hd : Qseq (t + 1) - Qstar = (Qseq t - Qstar) - η • iclEmpCEGrad S (Qseq t) := by
        dsimp only [Qseq, iclGDIter, iclGDStep]; ext a b; simp; ring
      rw [hd, frobNorm_sq, frobNorm_sq, frobNorm_sq]
      simp only [frobInner_eq_sum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hflip : -frobInner (iclEmpCEGrad S (Qseq t)) (Qseq t - Qstar) =
        frobInner (iclEmpCEGrad S (Qseq t)) (Qstar - Qseq t) := by
      simp only [frobInner_eq_sum, Matrix.sub_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h1 : η ^ 2 * frobNorm (iclEmpCEGrad S (Qseq t)) ^ 2 ≤
        2 * η * (iclEmpCELoss S (Qseq t) - iclEmpCELoss S (Qseq (t + 1))) := by
      change iclEmpCELoss S (Qseq (t + 1)) ≤
        iclEmpCELoss S (Qseq t) - η / 2 * frobNorm (iclEmpCEGrad S (Qseq t)) ^ 2 at hdesc
      nlinarith
    have h2 : -2 * η * frobInner (iclEmpCEGrad S (Qseq t)) (Qseq t - Qstar) ≤
        2 * η * (Lstar - iclEmpCELoss S (Qseq t)) := by
      have := mul_le_mul_of_nonneg_left (show frobInner (iclEmpCEGrad S (Qseq t)) (Qstar - Qseq t) ≤
        Lstar - iclEmpCELoss S (Qseq t) by linarith) (by positivity : 0 ≤ 2 * η)
      rw [show -2 * η * frobInner (iclEmpCEGrad S (Qseq t)) (Qseq t - Qstar) =
        2 * η * (-frobInner (iclEmpCEGrad S (Qseq t)) (Qseq t - Qstar)) by ring, hflip]
      exact this
    linarith
  have htel : frobNorm (Qseq T - Qstar) ^ 2 - frobNorm (Qseq 0 - Qstar) ^ 2 ≤
      2 * η * ∑ t ∈ Finset.range T, (Lstar - iclEmpCELoss S (Qseq (t + 1))) := by
    have h := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => hstep t
    rw [Finset.sum_range_sub (fun t => frobNorm (Qseq t - Qstar) ^ 2) T, ← Finset.mul_sum] at h
    exact h
  have hQ0_sq : frobNorm (Qseq 0 - Qstar) ^ 2 = (d : ℝ) * β ^ 2 := by
    change frobNorm (0 - Qstar) ^ 2 = (d : ℝ) * β ^ 2
    rw [zero_sub, M31.frobNorm_sq_eq_sum]
    calc ∑ a : Fin d, ∑ b : Fin d, (-Qstar a b) ^ 2
        = ∑ a : Fin d, ∑ b : Fin d, (if a = b then β ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp only [Qstar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hab : a = b <;> simp [hab]
      _ = (d : ℝ) * β ^ 2 := by simp
  have hmono : ∀ a b : ℕ, a ≤ b → iclEmpCELoss S (Qseq b) ≤ iclEmpCELoss S (Qseq a) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hd := icl_emp_gd_descent S hη_pos hη_le (Qseq m)
      have hnn : 0 ≤ (η / 2) * frobNorm (iclEmpCEGrad S (Qseq m)) ^ 2 := by positivity
      exact (hd.trans (by linarith)).trans ih
  have hloss : iclEmpCELoss S (Qseq T) ≤
      ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) := by
    have hsum_lo : (T : ℝ) * (iclEmpCELoss S (Qseq T) - Lstar) ≤
        ∑ t ∈ Finset.range T, (iclEmpCELoss S (Qseq (t + 1)) - Lstar) := by
      calc (T : ℝ) * (iclEmpCELoss S (Qseq T) - Lstar)
          = ∑ _t ∈ Finset.range T, (iclEmpCELoss S (Qseq T) - Lstar) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, (iclEmpCELoss S (Qseq (t + 1)) - Lstar) :=
            Finset.sum_le_sum fun t ht => by
              have hle : t + 1 ≤ T := Finset.mem_range.mp ht
              linarith [hmono (t + 1) T hle]
    have hneg_sum : ∑ t ∈ Finset.range T, (Lstar - iclEmpCELoss S (Qseq (t + 1))) =
        -∑ t ∈ Finset.range T, (iclEmpCELoss S (Qseq (t + 1)) - Lstar) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    have hkey : 2 * η * (T : ℝ) * (iclEmpCELoss S (Qseq T) - Lstar) ≤ (d : ℝ) * β ^ 2 := by
      rw [hQ0_sq, hneg_sum] at htel
      have hnn : 0 ≤ frobNorm (Qseq T - Qstar) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsum_lo (by positivity : 0 ≤ 2 * η)
      linarith
    have hden_pos : 0 < 2 * η * (T : ℝ) := by
      have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      positivity
    have hdiv := (le_div_iff₀' hden_pos).mpr hkey
    linarith
  have hnorm : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 →
      frobNorm (Qseq T) ≤ 3 * Real.sqrt (d : ℝ) * β := fun hcond => by
    have hsum_hi : ∑ t ∈ Finset.range T, (Lstar - iclEmpCELoss S (Qseq (t + 1))) ≤
        (T : ℝ) * Lstar := by
      calc _ ≤ ∑ _t ∈ Finset.range T, Lstar := Finset.sum_le_sum fun t _ => by
            have hnn : 0 ≤ iclEmpCELoss S (Qseq (t + 1)) := by
              dsimp only [iclEmpCELoss]
              exact mul_nonneg (by positivity)
                (Finset.sum_nonneg fun k _ => iclCELoss_nonneg _ _ _)
            linarith
        _ = (T : ℝ) * Lstar := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdist_sq : frobNorm (Qseq T - Qstar) ^ 2 ≤ (2 * Real.sqrt (d : ℝ) * β) ^ 2 := by
      rw [hQ0_sq] at htel
      have hmul := mul_le_mul_of_nonneg_left hsum_hi (by positivity : 0 ≤ 2 * η)
      have hLmul := mul_le_mul_of_nonneg_left hLstar_le (by positivity : 0 ≤ 2 * η * (T : ℝ))
      have htarget : (2 * Real.sqrt (d : ℝ) * β) ^ 2 = 4 * (d : ℝ) * β ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      have hdβ_nn : 0 ≤ (d : ℝ) * β ^ 2 := by positivity
      linarith
    have hdist : frobNorm (Qseq T - Qstar) ≤ 2 * Real.sqrt (d : ℝ) * β := by
      have hsr := Real.sqrt_le_sqrt hdist_sq
      rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
    have hQstar_norm : frobNorm Qstar = Real.sqrt (d : ℝ) * β := by
      have hsq : frobNorm Qstar ^ 2 = (Real.sqrt (d : ℝ) * β) ^ 2 := by
        have h0q : frobNorm (Qseq 0 - Qstar) = frobNorm Qstar := by
          change frobNorm (0 - Qstar) = frobNorm Qstar
          rw [zero_sub]
          simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using frobNorm_smul (-1 : ℝ) Qstar
        rw [← h0q, hQ0_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      have hsr := Real.sqrt_le_sqrt hsq.le
      rw [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
      have hsr2 := Real.sqrt_le_sqrt hsq.ge
      rw [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hsr2
      exact le_antisymm hsr hsr2
    calc frobNorm (Qseq T) = frobNorm ((Qseq T - Qstar) + Qstar) := by rw [sub_add_cancel]
      _ ≤ frobNorm (Qseq T - Qstar) + frobNorm Qstar := frobNorm_add_le _ _
      _ ≤ 2 * Real.sqrt (d : ℝ) * β + Real.sqrt (d : ℝ) * β := by linarith
      _ = 3 * Real.sqrt (d : ℝ) * β := by ring
  exact ⟨hloss, hnorm⟩

/-! ### Part 6: Self-Contained Finite-Space Hoeffding & `ℓ_∞`-Grid Uniform Convergence -/

private lemma finite_one_sample_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, |g ω| ≤ B)
    (hmean : ∑ ω : Ω, g ω = 0) (s : ℝ) :
    (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, Real.exp (s * g ω) ≤ Real.exp (s ^ 2 * B ^ 2 / 2) := by
  have hC_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpt : ∀ ω : Ω, Real.exp (s * g ω) ≤
      (Real.exp (s * B) + Real.exp (-(s * B))) / 2 +
        (Real.exp (s * B) - Real.exp (-(s * B))) / (2 * B) * g ω := fun ω => by
    have hgw := abs_le.mp (hbound ω)
    let a : ℝ := (B + g ω) / (2 * B)
    let b : ℝ := (B - g ω) / (2 * B)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hx : a * (s * B) + b * (-(s * B)) = s * g ω := by simp only [a, b]; field_simp; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (s * B)) (Set.mem_univ (-(s * B))) ha hb hab
    simp only [smul_eq_mul] at hconv
    rw [hx] at hconv
    have hlin : a * Real.exp (s * B) + b * Real.exp (-(s * B)) =
        (Real.exp (s * B) + Real.exp (-(s * B))) / 2 +
          (Real.exp (s * B) - Real.exp (-(s * B))) / (2 * B) * g ω := by
      simp only [a, b]; field_simp; ring
    linarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hmean, mul_zero, add_zero] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hC_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at hmul
  have hcosh := TheoryLab.Support.cosh_le_exp_half_sq (s * B)
  have hsq : (s * B) ^ 2 / 2 = s ^ 2 * B ^ 2 / 2 := by ring
  rw [hsq] at hcosh
  exact hmul.trans hcosh

private lemma finite_prod_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (g : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, |g ω| ≤ B)
    (hmean : ∑ ω : Ω, g ω = 0) (s : ℝ) :
    ∀ K : ℕ,
      ((Fintype.card Ω : ℝ) ^ K)⁻¹ * ∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, g (S k)) ≤
        Real.exp ((K : ℝ) * s ^ 2 * B ^ 2 / 2)
  | 0 => by simp
  | K + 1 => by
    have hsplit : ∑ S : Fin (K + 1) → Ω, Real.exp (s * ∑ k : Fin (K + 1), g (S k)) =
        (∑ ω : Ω, Real.exp (s * g ω)) *
          (∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, g (S k))) := by
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (K + 1) => Ω)), Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_add,
        Real.exp_add, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
    rw [hsplit, pow_succ', mul_inv]
    calc ((Fintype.card Ω : ℝ)⁻¹ * ((Fintype.card Ω : ℝ) ^ K)⁻¹) *
            ((∑ ω : Ω, Real.exp (s * g ω)) *
              (∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, g (S k))))
        = ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, Real.exp (s * g ω)) *
            (((Fintype.card Ω : ℝ) ^ K)⁻¹ *
              ∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, g (S k))) := by ring
      _ ≤ Real.exp (s ^ 2 * B ^ 2 / 2) * Real.exp ((K : ℝ) * s ^ 2 * B ^ 2 / 2) :=
          mul_le_mul (finite_one_sample_mgf g hB hbound hmean s)
            (finite_prod_mgf g hB hbound hmean s K)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
            (Real.exp_pos _).le
      _ = Real.exp (((K + 1 : ℕ) : ℝ) * s ^ 2 * B ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Self-contained two-sided finite-product Hoeffding inequality for `[0, B]`-valued functions. -/
theorem finite_hoeffding_two_sided {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {B : ℝ} (hB : 0 < B) (hbound : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B)
    (K : ℕ) (hK : 0 < K) {τ : ℝ} (hτ : 0 ≤ τ) :
    let μ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
    ((Finset.univ.filter (fun S : Fin K → Ω =>
        τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|)).card : ℝ) /
        (Fintype.card Ω : ℝ) ^ K ≤
      2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2)) := by
  classical
  have hC_pos : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set μ : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, f ω
  have hμ_nn : 0 ≤ μ := mul_nonneg (by positivity) (Finset.sum_nonneg fun ω _ => (hbound ω).1)
  have hμ_le : μ ≤ B := by
    calc μ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, B :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => (hbound ω).2) (by positivity)
      _ = B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hC_pos.ne', one_mul]
  let g : Ω → ℝ := fun ω => f ω - μ
  have hg_bd : ∀ ω, |g ω| ≤ B := fun ω => abs_le.mpr
    ⟨by linarith [(hbound ω).1], by linarith [(hbound ω).2]⟩
  have hg_mean : ∑ ω : Ω, g ω = 0 := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card Ω : ℝ) * μ = ∑ ω : Ω, f ω := by
      dsimp only [μ]; rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
    linarith
  have hone : ∀ (h : Ω → ℝ), (∀ ω, |h ω| ≤ B) → ∑ ω : Ω, h ω = 0 →
      ((Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, h (S k))).card : ℝ) /
          (Fintype.card Ω : ℝ) ^ K ≤
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2)) := fun h hbd hmn => by
    set s : ℝ := τ / B ^ 2
    have hs_nn : 0 ≤ s := div_nonneg hτ (sq_nonneg B)
    let A := Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, h (S k))
    have hmark : ((A.card : ℝ) / (Fintype.card Ω : ℝ) ^ K) * Real.exp (s * ((K : ℝ) * τ)) ≤
        ((Fintype.card Ω : ℝ) ^ K)⁻¹ * ∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, h (S k)) := by
      have hsum : ∑ _S ∈ A, Real.exp (s * ((K : ℝ) * τ)) ≤
          ∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, h (S k)) := by
        calc ∑ _S ∈ A, Real.exp (s * ((K : ℝ) * τ))
            ≤ ∑ S ∈ A, Real.exp (s * ∑ k : Fin K, h (S k)) :=
              Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 hs_nn)
          _ ≤ ∑ S : Fin K → Ω, Real.exp (s * ∑ k : Fin K, h (S k)) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((Fintype.card Ω : ℝ) ^ K)⁻¹)
      calc ((A.card : ℝ) / (Fintype.card Ω : ℝ) ^ K) * Real.exp (s * ((K : ℝ) * τ))
          = ((Fintype.card Ω : ℝ) ^ K)⁻¹ * ((A.card : ℝ) * Real.exp (s * ((K : ℝ) * τ))) := by ring
        _ ≤ _ := hmul
    have hcomb := hmark.trans (finite_prod_mgf h hB hbd hmn s K)
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(s * ((K : ℝ) * τ)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at hmul
    refine hmul.trans_eq ?_
    congr 1; simp only [s]; field_simp [hB.ne']; ring
  have hsub : Finset.univ.filter (fun S : Fin K → Ω =>
      τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|) ⊆
      (Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, g (S k))) ∪
      (Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, (-g (S k)))) := by
    intro S hS
    have hle := (Finset.mem_filter.mp hS).2
    have hsum_g : ∑ k : Fin K, g (S k) = (∑ k : Fin K, f (S k)) - (K : ℝ) * μ := by
      dsimp only [g]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hscaled : (K : ℝ) * τ ≤ |∑ k : Fin K, g (S k)| := by
      have hm := mul_le_mul_of_nonneg_left hle hK_pos.le
      have heq : (K : ℝ) * ((K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ) = ∑ k : Fin K, g (S k) := by
        rw [hsum_g, mul_sub, ← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
      calc (K : ℝ) * τ ≤ (K : ℝ) * |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ| := hm
        _ = |(K : ℝ) * ((K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ)| := by
            rw [abs_mul, abs_of_pos hK_pos]
        _ = |∑ k : Fin K, g (S k)| := by rw [heq]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [le_abs] at hscaled
    rcases hscaled with h1 | h2
    · exact Or.inl h1
    · refine Or.inr ?_; rw [Finset.sum_neg_distrib]; exact h2
  have hcard : ((Finset.univ.filter (fun S : Fin K → Ω =>
      τ ≤ |(K : ℝ)⁻¹ * (∑ k : Fin K, f (S k)) - μ|)).card : ℝ) ≤
      ((Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, g (S k))).card : ℝ) +
      ((Finset.univ.filter (fun S : Fin K → Ω => (K : ℝ) * τ ≤ ∑ k : Fin K, (-g (S k)))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) ^ K)
  rw [add_div] at hdiv
  have h1 := hone g hg_bd hg_mean
  have h2 := hone (fun ω => -g ω) (fun ω => by rw [abs_neg]; exact hg_bd ω)
    (by rw [Finset.sum_neg_distrib, hg_mean, neg_zero])
  linarith

private noncomputable def gridPt (R : ℝ) (m : ℕ) (k : Fin (2 * m + 1)) : ℝ :=
  ((k.val : ℝ) - (m : ℝ)) * (R / (m : ℝ))

private noncomputable def gridMat {d : ℕ} (R : ℝ) (m : ℕ)
    (c : Fin d → Fin d → Fin (2 * m + 1)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => gridPt R m (c a b)

/-- Explicit `ℓ_∞`-grid covering of `{Q ∈ ℝ^{d × d} : ‖Q‖_F ≤ R}` restricted to `‖Q'‖_F ≤ 2 R`. -/
noncomputable def frobBallNet (d : ℕ) (R : ℝ) (m : ℕ) : Finset (Matrix (Fin d) (Fin d) ℝ) :=
  open Classical in
  (Finset.univ.image (gridMat (d := d) R m)).filter (fun Q' => frobNorm Q' ≤ 2 * R)

lemma frobBallNet_card_le (d : ℕ) (R : ℝ) (m : ℕ) :
    (frobBallNet d R m).card ≤ (2 * m + 1) ^ (d * d) := by
  classical
  calc (frobBallNet d R m).card
      ≤ (Finset.univ.image (gridMat (d := d) R m)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin d → Fin d → Fin (2 * m + 1))).card := Finset.card_image_le
    _ = (2 * m + 1) ^ (d * d) := by
        simp [Finset.card_univ, Fintype.card_pi, pow_mul]

lemma frobBallNet_cover {d m : ℕ} {R : ℝ} (hR : 0 < R) (hmd : d ≤ m) (hm : 0 < m)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : frobNorm Q ≤ R) :
    ∃ Q' ∈ frobBallNet d R m, frobNorm (Q - Q') ≤ (d : ℝ) * R / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hstep_pos : 0 < R / (m : ℝ) := div_pos hR hm_pos
  have hentry : ∀ a b : Fin d, ∃ k : Fin (2 * m + 1), |Q a b - gridPt R m k| ≤ R / (m : ℝ) := by
    intro a b
    have hab_sq : Q a b ^ 2 ≤ R ^ 2 := by
      have h1 : Q a b ^ 2 ≤ ∑ c : Fin d, Q a c ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg (Q a c)) (Finset.mem_univ b)
      have h2 : ∑ c : Fin d, Q a c ^ 2 ≤ ∑ r : Fin d, ∑ c : Fin d, Q r c ^ 2 :=
        Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg (Q r c))
          (Finset.mem_univ a)
      have h3 : frobNorm Q ^ 2 ≤ R ^ 2 := by nlinarith [frobNorm_nonneg Q]
      rw [M31.frobNorm_sq_eq_sum] at h3
      exact (h1.trans h2).trans h3
    have hab_le : |Q a b| ≤ R := by
      have hsr := Real.sqrt_le_sqrt hab_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR.le] at hsr
    set u : ℝ := Q a b * ((m : ℝ) / R)
    have hu_abs : |u| ≤ (m : ℝ) := by
      rw [abs_mul, abs_of_pos (div_pos hm_pos hR)]
      calc |Q a b| * ((m : ℝ) / R) ≤ R * ((m : ℝ) / R) :=
            mul_le_mul_of_nonneg_right hab_le (by positivity)
        _ = (m : ℝ) := mul_div_cancel₀ _ hR.ne'
    have hu_lo : -(m : ℝ) ≤ u := (abs_le.mp hu_abs).1
    have hu_hi : u ≤ (m : ℝ) := (abs_le.mp hu_abs).2
    let z : ℤ := ⌊u⌋
    have hz_lo : -(m : ℤ) ≤ z := Int.le_floor.mpr (by exact_mod_cast hu_lo)
    have hz_hi : z ≤ (m : ℤ) := by
      have hz_le_r : (z : ℝ) ≤ (m : ℝ) := (Int.floor_le u).trans hu_hi
      exact_mod_cast hz_le_r
    let k : Fin (2 * m + 1) := ⟨(z + (m : ℤ)).toNat, by omega⟩
    refine ⟨k, ?_⟩
    have hk_real : (k.val : ℝ) - (m : ℝ) = (z : ℝ) := by
      have hz_nn : 0 ≤ z + (m : ℤ) := by omega
      have hcast : (k.val : ℤ) = z + (m : ℤ) := Int.toNat_of_nonneg hz_nn
      have hcast_r : (k.val : ℝ) = (z : ℝ) + (m : ℝ) := by exact_mod_cast hcast
      linarith
    have hdiff_u : |u - (z : ℝ)| ≤ 1 := by
      have h1 : (z : ℝ) ≤ u := Int.floor_le u
      have h2 : u < (z : ℝ) + 1 := Int.lt_floor_add_one u
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hscale : Q a b - gridPt R m k = (u - (z : ℝ)) * (R / (m : ℝ)) := by
      dsimp only [gridPt]
      rw [hk_real]
      dsimp only [u]
      field_simp [hR.ne', hm_pos.ne']
    rw [hscale, abs_mul, abs_of_pos hstep_pos]
    calc |u - (z : ℝ)| * (R / (m : ℝ)) ≤ 1 * (R / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiff_u hstep_pos.le
      _ = R / (m : ℝ) := one_mul _
  choose c hc using hentry
  let Q' : Matrix (Fin d) (Fin d) ℝ := gridMat R m c
  have hdist_sq : frobNorm (Q - Q') ^ 2 ≤ ((d : ℝ) * R / (m : ℝ)) ^ 2 := by
    rw [M31.frobNorm_sq_eq_sum]
    calc ∑ a : Fin d, ∑ b : Fin d, (Q - Q') a b ^ 2
        ≤ ∑ _a : Fin d, ∑ _b : Fin d, (R / (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          simp only [Matrix.sub_apply, Q', gridMat, Matrix.of_apply]
          have h := abs_le.mp (hc a b)
          nlinarith
      _ = ((d : ℝ) * R / (m : ℝ)) ^ 2 := by simp; ring
  have hdist : frobNorm (Q - Q') ≤ (d : ℝ) * R / (m : ℝ) := by
    have hsr := Real.sqrt_le_sqrt hdist_sq
    rwa [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
  have hQ'_norm : frobNorm Q' ≤ 2 * R := by
    have hδ_le : (d : ℝ) * R / (m : ℝ) ≤ R := by
      rw [div_le_iff₀ hm_pos]
      have hmd_r : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmd
      rw [mul_comm R (m : ℝ)]
      exact mul_le_mul_of_nonneg_right hmd_r hR.le
    have hswap : frobNorm (Q' - Q) = frobNorm (Q - Q') := by
      have : Q' - Q = (-1 : ℝ) • (Q - Q') := by ext a b; simp
      rw [this, frobNorm_smul, abs_neg, abs_one, one_mul]
    calc frobNorm Q' = frobNorm (Q + (Q' - Q)) := by rw [add_sub_cancel]
      _ ≤ frobNorm Q + frobNorm (Q' - Q) := frobNorm_add_le _ _
      _ = frobNorm Q + frobNorm (Q - Q') := by rw [hswap]
      _ ≤ R + R := by linarith
      _ = 2 * R := by ring
  refine ⟨Q', ?_, hdist⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, hQ'_norm⟩

attribute [local instance] Classical.propDecidable

/-- Uniform convergence of fresh-prompt-per-task empirical CE loss over `{Q : ‖Q‖_F ≤ R}`. -/
theorem icl_uniform_conv_frob_ball {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n) (hK : 0 < K)
    (hmd : d ≤ m) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) :
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ ≤
            |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2)) := by
  classical
  have hm : 0 < m := lt_of_lt_of_le hd hmd
  haveI : Nonempty (Prompt d n) := ⟨(fun _ _ => false, ⟨0, hn⟩)⟩
  set B : ℝ := Real.log (n : ℝ) + 4 * (d : ℝ) * R
  have hB_pos : 0 < B := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  set δ : ℝ := (d : ℝ) * R / (m : ℝ)
  let N := frobBallNet d R m
  let badNet (Q' : Matrix (Fin d) (Fin d) ℝ) :=
    Finset.univ.filter (fun S : Fin K → Prompt d n =>
      τ ≤ |iclEmpCELoss S Q' - iclPopCELoss d n Q'|)
  have hpop_lip : ∀ Q Q' : Matrix (Fin d) (Fin d) ℝ,
      |iclPopCELoss d n Q - iclPopCELoss d n Q'| ≤ 2 * (d : ℝ) * frobNorm (Q - Q') := fun Q Q' => by
    have hC_pos : 0 < (Fintype.card (Prompt d n) : ℝ) := card_prompt_pos hn
    dsimp only [iclPopCELoss]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hC_pos)]
    calc (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            |∑ p : Prompt d n, (iclCELoss Q p.1 p.2 - iclCELoss Q' p.1 p.2)|
        ≤ (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, |iclCELoss Q p.1 p.2 - iclCELoss Q' p.1 p.2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ _p : Prompt d n, (2 * (d : ℝ) * frobNorm (Q - Q')) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p _ => iclCELoss_lipschitz Q' Q p.1 p.2) (by positivity)
      _ = 2 * (d : ℝ) * frobNorm (Q - Q') := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hC_pos.ne', one_mul]
  have hsub : Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
        4 * (d : ℝ) * δ + τ ≤ |iclPopCELoss d n Q - iclEmpCELoss S Q|) ⊆
      N.biUnion badNet := by
    intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨Q, hQ, hbad⟩
    rcases frobBallNet_cover hR hmd hm hQ with ⟨Q', hQ'_mem, hdist⟩
    refine Finset.mem_biUnion.mpr ⟨Q', hQ'_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩⟩
    have htri : |iclPopCELoss d n Q - iclEmpCELoss S Q| ≤
        |iclPopCELoss d n Q - iclPopCELoss d n Q'| +
          |iclPopCELoss d n Q' - iclEmpCELoss S Q'| +
          |iclEmpCELoss S Q' - iclEmpCELoss S Q| := by
      have h1 := abs_add_le (iclPopCELoss d n Q - iclPopCELoss d n Q')
        (iclPopCELoss d n Q' - iclEmpCELoss S Q)
      have h2 := abs_add_le (iclPopCELoss d n Q' - iclEmpCELoss S Q')
        (iclEmpCELoss S Q' - iclEmpCELoss S Q)
      rw [sub_add_sub_cancel] at h1 h2
      linarith
    have hL1 : |iclPopCELoss d n Q - iclPopCELoss d n Q'| ≤ 2 * (d : ℝ) * δ :=
      (hpop_lip Q Q').trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hdist_sym : frobNorm (Q' - Q) ≤ δ := by
      have : Q' - Q = (-1 : ℝ) • (Q - Q') := by ext a b; simp
      rw [this, frobNorm_smul, abs_neg, abs_one, one_mul]; exact hdist
    have hL2 : |iclEmpCELoss S Q' - iclEmpCELoss S Q| ≤ 2 * (d : ℝ) * δ :=
      (iclEmpCELoss_lipschitz S Q Q').trans (mul_le_mul_of_nonneg_left hdist_sym (by positivity))
    rw [abs_sub_comm (iclEmpCELoss S Q') (iclPopCELoss d n Q')]
    linarith
  have hcard_le : ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
        4 * (d : ℝ) * δ + τ ≤ |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) ≤
      ∑ Q' ∈ N, ((badNet Q').card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hdiv := div_le_div_of_nonneg_right hcard_le
    (by positivity : (0 : ℝ) ≤ (Fintype.card (Prompt d n) : ℝ) ^ K)
  rw [Finset.sum_div] at hdiv
  calc _ ≤ ∑ Q' ∈ N, ((badNet Q').card : ℝ) / (Fintype.card (Prompt d n) : ℝ) ^ K := hdiv
    _ ≤ ∑ _Q' ∈ N, (2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))) := by
        refine Finset.sum_le_sum fun Q' hQ' => ?_
        have hQ'_norm : frobNorm Q' ≤ 2 * R := (Finset.mem_filter.mp hQ').2
        have hbd : ∀ p : Prompt d n, 0 ≤ iclCELoss Q' p.1 p.2 ∧ iclCELoss Q' p.1 p.2 ≤ B := fun p => by
          have hb := iclCELoss_ball_bound Q' p.1 p.2
          refine ⟨hb.1, hb.2.trans ?_⟩
          dsimp only [B]
          have := mul_le_mul_of_nonneg_left hQ'_norm (by positivity : 0 ≤ 2 * (d : ℝ))
          linarith
        exact finite_hoeffding_two_sided (fun p : Prompt d n => iclCELoss Q' p.1 p.2) hB_pos hbd
          K hK hτ.le
    _ = (N.card : ℝ) * (2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * m + 1 : ℝ) ^ (d * d)) * (2 * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast frobBallNet_card_le d R m
    _ = 2 * ((2 * m + 1 : ℝ) ^ (d * d)) * Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2)) := by ring

/-! ### Part 7: End-to-End Fresh-Prompt-Per-Task PAC Discovery -/

/-- General fresh-prompt-per-task PAC theorem for unconstrained full `d × d` matrix GD from `Q₀ = 0`
on 1-layer nonlinear softmax attention. -/
theorem icl_softmax_fresh_prompt_meta_gd_pac {d n K T m : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hK : 0 < K) (hT : 0 < T) (hmd : d ≤ m)
    {η β τ : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / (4 * (d : ℝ) ^ 2))
    (hβ_pos : 0 < β) (hτ_pos : 0 < τ)
    (hball : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2) :
    let R := 3 * Real.sqrt (d : ℝ) * β
    let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
    let eps := ((n : ℝ) - 1) * Real.exp (-2 * β) +
      (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
      4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + τ
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
          ((Finset.univ.filter (fun p : Prompt d n =>
              matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤
      2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
        Real.exp (-((K : ℝ) * τ ^ 2) / (2 * B ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set R : ℝ := 3 * Real.sqrt (d : ℝ) * β
  have hR_pos : 0 < R := by
    have : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    positivity
  set δ : ℝ := (d : ℝ) * R / (m : ℝ)
  set eps : ℝ := ((n : ℝ) - 1) * Real.exp (-2 * β) +
    (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) + 4 * (d : ℝ) * δ + τ
  have hsub : Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
        ((Finset.univ.filter (fun p : Prompt d n =>
            matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
        (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps)) ⊆
      Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * δ + τ ≤ |iclPopCELoss d n Q - iclEmpCELoss S Q|) := by
    intro S hS
    have hnot := (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
    by_contra hgood
    push_neg at hgood
    have hgd := icl_emp_gd_loss_and_norm_bound hn hT S hη_pos hη_le hβ_pos.le
    set QT := iclGDIter S η T 0
    have hQT_norm : frobNorm QT ≤ R := hgd.2 hball
    have hgap := (abs_lt.mp (hgood QT hQT_norm)).2
    have hpop_le : iclPopCELoss d n QT ≤ eps := by
      dsimp only [eps]; linarith [hgd.1]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hret_le : ((Finset.univ.filter (fun p : Prompt d n =>
        matchProb QT p.1 p.2 ≤ 1 / 2)).card : ℝ) / (Fintype.card (Prompt d n) : ℝ) ≤
        eps / Real.log 2 :=
      (prob_match_le_half_le_ce_div_log2 hn QT).trans
        (div_le_div_of_nonneg_right hpop_le hlog2_pos.le)
    have hmse_le : (Fintype.card (Prompt d n) : ℝ)⁻¹ *
        ∑ p : Prompt d n, valueCopyMSE QT p.1 p.2 ≤ 2 * eps := by
      calc (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, valueCopyMSE QT p.1 p.2
          ≤ (Fintype.card (Prompt d n) : ℝ)⁻¹ * ∑ p : Prompt d n, (2 * iclCELoss QT p.1 p.2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p _ => valueCopyMSE_le_two_ce QT p.1 p.2) (by positivity)
        _ = 2 * iclPopCELoss d n QT := by rw [← Finset.mul_sum]; dsimp only [iclPopCELoss]; ring
        _ ≤ 2 * eps := by linarith
    exact hnot ⟨hpop_le, hret_le, hmse_le⟩
  have hcard_le : ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ eps ∧
        ((Finset.univ.filter (fun p : Prompt d n =>
            matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) ≤ eps / Real.log 2 ∧
        (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 2 * eps))).card : ℝ) ≤
      ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ∃ Q : Matrix (Fin d) (Fin d) ℝ, frobNorm Q ≤ R ∧
          4 * (d : ℝ) * δ + τ ≤ |iclPopCELoss d n Q - iclEmpCELoss S Q|)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hcard_le (by positivity)).trans
    (icl_uniform_conv_frob_ball hd hn hK hmd hR_pos hτ_pos)

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp ((1 : ℝ) / 2) < 2 := by
    nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
  calc (1 : ℝ) / 2 = Real.log (Real.exp ((1 : ℝ) / 2)) := (Real.log_exp _).symm
    _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt

/-- Explicit end-to-end separation corollary: for ALL `d, n` with `4 ≤ n ≤ 2^d` and `η = 1/(4 d²)`,
unconstrained full `d × d` matrix GD from `Q₀ = 0` on `K` fresh prompts strictly beats zero
attention (`≤ 1/4 < 1/2 < log 2 ≤ iclPopCELoss d n 0`), attains Top-1 retrieval accuracy `> 1/2`,
and drives value-copy MSE `≤ 1/2`, with failure probability `≤ γ`. -/
theorem icl_softmax_beats_zero_pac {d n K : ℕ} (hd : 0 < d) (hn4 : 4 ≤ n) (hle : n ≤ 2 ^ d)
    {γ : ℝ} (hγ : 0 < γ)
    (hK_ge : let β := Real.log (4 * (n : ℝ))
             let R := 3 * Real.sqrt (d : ℝ) * β
             let m := Nat.ceil (64 * (d : ℝ) ^ 2 * R) + d
             let B := Real.log (n : ℝ) + 4 * (d : ℝ) * R
             512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) ≤ (K : ℝ)) :
    let η := 1 / (4 * (d : ℝ) ^ 2)
    let β := Real.log (4 * (n : ℝ))
    let T := Nat.ceil (8 * (d : ℝ) * β ^ 2 / η) + 1
    ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2))).card : ℝ) /
        (Fintype.card (Prompt d n) : ℝ) ^ K ≤ γ := by
  have hn : 0 < n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  set η : ℝ := 1 / (4 * (d : ℝ) ^ 2)
  have hη_pos : 0 < η := by positivity
  set β : ℝ := Real.log (4 * (n : ℝ))
  have hβ_gt1 : 1 < β := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he : Real.exp 1 < 4 * (n : ℝ) := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (4 * (n : ℝ)) := Real.log_lt_log (Real.exp_pos 1) he
  have hβ_pos : 0 < β := lt_trans one_pos hβ_gt1
  set T : ℕ := Nat.ceil (8 * (d : ℝ) * β ^ 2 / η) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  set R : ℝ := 3 * Real.sqrt (d : ℝ) * β
  have hR_pos : 0 < R := by
    have := Real.sqrt_pos.mpr hd_pos; positivity
  set m : ℕ := Nat.ceil (64 * (d : ℝ) ^ 2 * R) + d
  have hmd : d ≤ m := Nat.le_add_left d _
  set B : ℝ := Real.log (n : ℝ) + 4 * (d : ℝ) * R
  have hB_pos : 0 < B := by
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hK_pos : 0 < K := by
    have hpos : (0 : ℝ) < 512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) := by positivity
    exact_mod_cast lt_of_lt_of_le hpos hK_ge
  have hsq_n : 4 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hn4_r hn_pos.le
  have hexp_beta2 : Real.exp (-2 * β) = ((4 * (n : ℝ)) ^ 2)⁻¹ := by
    have : -2 * β = -(2 * β) := by ring
    rw [this, Real.exp_neg]
    congr 1
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), sq]
  have hexp_sharp : ((n : ℝ) - 1) * Real.exp (-2 * β) ≤ 1 / 64 := by
    rw [hexp_beta2, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hexp_term : ((n : ℝ) - 1) * Real.exp (-2 * β) ≤ 1 / 16 := by linarith
  have hT_lo : 8 * (d : ℝ) * β ^ 2 / η ≤ (T : ℝ) := by
    have h1 := Nat.le_ceil (8 * (d : ℝ) * β ^ 2 / η)
    push_cast [T]; linarith
  have hT_hi : (T : ℝ) ≤ 8 * (d : ℝ) * β ^ 2 / η + 2 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 8 * (d : ℝ) * β ^ 2 / η by positivity)
    push_cast [T]; linarith
  have hopt_term : (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) ≤ 1 / 16 := by
    have hden_pos : 0 < 2 * η * (T : ℝ) := by
      have : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      positivity
    rw [div_le_iff₀ hden_pos]
    have := mul_le_mul_of_nonneg_left hT_lo (by positivity : 0 ≤ 2 * η)
    have hsimp : 2 * η * (8 * (d : ℝ) * β ^ 2 / η) = 16 * (d : ℝ) * β ^ 2 := by
      field_simp [hη_pos.ne']; ring
    linarith
  have hball : 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β)) ≤ (d : ℝ) * β ^ 2 := by
    have h1 : 2 * η * (T : ℝ) ≤ 16 * (d : ℝ) * β ^ 2 + 4 * η := by
      have := mul_le_mul_of_nonneg_left hT_hi (by positivity : 0 ≤ 2 * η)
      have hsimp : 2 * η * (8 * (d : ℝ) * β ^ 2 / η + 2) = 16 * (d : ℝ) * β ^ 2 + 4 * η := by
        field_simp [hη_pos.ne']; ring
      linarith
    have hη_le_db : 4 * η ≤ 4 * ((d : ℝ) * β ^ 2) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hβ1 : 1 ≤ β ^ 2 := one_le_pow₀ hβ_gt1.le
      have h1_db : 1 ≤ (d : ℝ) * β ^ 2 := one_le_mul_of_one_le_of_one_le hd1 hβ1
      have hη_le1 : η ≤ 1 := by
        dsimp only [η]
        rw [div_le_one (by positivity)]
        have hd_sq : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
        linarith
      linarith

    have hcoeff_nn : 0 ≤ ((n : ℝ) - 1) * Real.exp (-2 * β) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    have hT_le20 : 2 * η * (T : ℝ) ≤ 20 * ((d : ℝ) * β ^ 2) := by linarith
    have hdb_nn : 0 ≤ 20 * ((d : ℝ) * β ^ 2) := by positivity
    calc 2 * η * (T : ℝ) * (((n : ℝ) - 1) * Real.exp (-2 * β))
        ≤ (20 * ((d : ℝ) * β ^ 2)) * (1 / 64) :=
          mul_le_mul hT_le20 hexp_sharp hcoeff_nn hdb_nn
      _ ≤ (d : ℝ) * β ^ 2 := by linarith
  have hgrid_term : 4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) ≤ 1 / 16 := by
    have hm_lo : 64 * (d : ℝ) ^ 2 * R ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (64 * (d : ℝ) ^ 2 * R)
      push_cast [m]; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lo
    have hrew : 4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) = (4 * (d : ℝ) ^ 2 * R) / (m : ℝ) := by ring
    rw [hrew, div_le_iff₀ hm_pos]
    linarith
  have heps_le : ((n : ℝ) - 1) * Real.exp (-2 * β) +
      (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
      4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + (1 / 16 : ℝ) ≤ 1 / 4 := by
    linarith
  have hzero_gt : (1 : ℝ) / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) := by
    have hlo := iclPopCELoss_zero_lower_of_le_pow hn hle
    have hdiv : (2 : ℝ) ≤ (n : ℝ) / 2 := by linarith
    have hl2 : Real.log 2 ≤ Real.log ((n : ℝ) / 2) := Real.log_le_log (by norm_num) hdiv
    linarith [half_lt_log_two]
  have hpac := icl_softmax_fresh_prompt_meta_gd_pac hd hn hK_pos hT_pos hmd hη_pos le_rfl hβ_pos
    (by norm_num : (0 : ℝ) < 1 / 16) hball
  have hsub : Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
        1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
        (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
            (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) ∧
        (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)) ⊆
      Finset.univ.filter (fun S : Fin K → Prompt d n =>
        ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤
              ((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
                4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + 1 / 16 ∧
          ((Finset.univ.filter (fun p : Prompt d n =>
              matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
              (Fintype.card (Prompt d n) : ℝ) ≤
            (((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
                4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + 1 / 16) / Real.log 2 ∧
          (Fintype.card (Prompt d n) : ℝ)⁻¹ *
              ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤
            2 * (((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
                4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + 1 / 16))) := by
    intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
    intro ⟨h1, h2, h3⟩
    apply (Finset.mem_filter.mp hS).2
    have hpop : iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 := h1.trans heps_le
    have hlog2_gt := half_lt_log_two
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hbad_lt : ((Finset.univ.filter (fun p : Prompt d n =>
        matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
          (Fintype.card (Prompt d n) : ℝ) < 1 / 2 := by
      have h1_4 : (((n : ℝ) - 1) * Real.exp (-2 * β) + (d : ℝ) * β ^ 2 / (2 * η * (T : ℝ)) +
          4 * (d : ℝ) * ((d : ℝ) * R / (m : ℝ)) + 1 / 16) / Real.log 2 ≤ (1 / 4 : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right heps_le hlog2_pos.le
      have hlt : (1 / 4 : ℝ) / Real.log 2 < 1 / 2 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith
      exact (h2.trans h1_4).trans_lt hlt
    have hcompl : ((Finset.univ.filter (fun p : Prompt d n =>
        (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) +
        ((Finset.univ.filter (fun p : Prompt d n =>
          matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) =
        (Fintype.card (Prompt d n) : ℝ) := by
      have hnat : (Finset.univ.filter (fun p : Prompt d n =>
          (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card +
          (Finset.univ.filter (fun p : Prompt d n =>
            matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card =
          Fintype.card (Prompt d n) := by
        simpa only [not_lt] using
          Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.univ)
            (p := fun p : Prompt d n => (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)
      exact_mod_cast hnat
    have hC_pos : 0 < (Fintype.card (Prompt d n) : ℝ) := card_prompt_pos hn
    have hret_gt : (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
        (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
          (Fintype.card (Prompt d n) : ℝ) := by
      have hsum1 : ((Finset.univ.filter (fun p : Prompt d n =>
          (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) +
          ((Finset.univ.filter (fun p : Prompt d n =>
            matchProb (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) = 1 := by
        rw [← add_div, hcompl, div_self hC_pos.ne']
      linarith
    exact ⟨hpop, hzero_gt, hret_gt, h3.trans (by linarith)⟩
  have htail_le : 2 * ((2 * m + 1 : ℝ) ^ (d * d)) *
      Real.exp (-((K : ℝ) * (1 / 16 : ℝ) ^ 2) / (2 * B ^ 2)) ≤ γ := by
    set X : ℝ := ((K : ℝ) * (1 / 16 : ℝ) ^ 2) / (2 * B ^ 2)
    have hX_ge : 2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ ≤ X := by
      have h512 : X = (K : ℝ) / (512 * B ^ 2) := by dsimp only [X]; ring
      rw [h512, le_div_iff₀ (by positivity)]
      linarith
    have hexp_ge : 2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ ≤ Real.exp X :=
      (by linarith [Real.add_one_le_exp X] : X ≤ Real.exp X).trans' hX_ge
    have hmul : (2 * ((2 * m + 1 : ℝ) ^ (d * d)) / γ) * Real.exp (-X) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-X)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have hfin := mul_le_mul_of_nonneg_left hmul hγ.le
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at hfin
    rw [show -((K : ℝ) * (1 / 16 : ℝ) ^ 2) / (2 * B ^ 2) = -X by dsimp only [X]; ring]
    exact hfin
  have hcard : ((Finset.univ.filter (fun S : Fin K → Prompt d n =>
      ¬ (iclPopCELoss d n (iclGDIter S η T 0) ≤ 1 / 4 ∧
        1 / 4 < iclPopCELoss d n (0 : Matrix (Fin d) (Fin d) ℝ) ∧
        (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt d n =>
            (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
            (Fintype.card (Prompt d n) : ℝ) ∧
        (Fintype.card (Prompt d n) : ℝ)⁻¹ *
            ∑ p : Prompt d n, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2))).card : ℝ) ≤ _ := by
    exact_mod_cast Finset.card_le_card hsub
  exact ((div_le_div_of_nonneg_right hcard (by positivity)).trans hpac).trans htail_le

/-! ### Part 8: Concrete `d = 2, n = 4` Witness & Non-Vacuity Check -/

/-- Concrete `d = 2, n = 4` witness verifying exact diagonal population gradient `-(3/4) • 1`,
scalar separation `< 1/16 < log 2 ≤ L_pop(0)`, non-diagonal single-prompt gradient `![![-1,-1],![-1,-1]]`
with strict 1-step full-matrix GD descent, and non-vacuous `∃ K S` realization of
`icl_softmax_beats_zero_pac`. -/
theorem m34_softmax_icl_witness :
    Real.log 2 ≤ iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCEGrad 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
        -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 / 16 ∧
      (1 : ℝ) / 16 < Real.log 2 ∧
      (let X0 : Fin 4 → Fin 2 → Bool :=
         ![![false, false], ![false, true], ![true, false], ![true, true]]
       iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] ∧
         iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
           iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) ∧
      (∃ (K : ℕ) (S : Fin K → Prompt 2 4),
        let η := (1 : ℝ) / 16
        let β := Real.log 16
        let T := Nat.ceil (16 * β ^ 2 / η) + 1
        iclPopCELoss 2 4 (iclGDIter S η T 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2) := by
  have h1 : Real.log 2 ≤ iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have := iclPopCELoss_zero_lower_of_le_pow (d := 2) (n := 4) (by omega) (by norm_num)
    norm_num at this
    exact this
  have h2 : iclPopCEGrad 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
      -(3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h := iclPopCEGrad_zero (d := 2) (n := 4) (by omega)
    norm_num at h
    rw [neg_smul]
    exact h
  have h3 : iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) < 1 / 16 := by
    have hC_pos : 0 < (Fintype.card (Prompt 2 4) : ℝ) := card_prompt_pos (d := 2) (n := 4) (by omega)
    have hpt : ∀ p : Prompt 2 4,
        iclCELoss ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p.1 p.2 ≤ 3 * Real.exp (-4) := by
      intro p
      have := iclCELoss_scalar_upper (d := 2) (n := 4) (β := 2) (by norm_num) p.1 p.2
      norm_num at this
      exact this
    have hpop : iclPopCELoss 2 4 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 3 * Real.exp (-4) := by
      dsimp only [iclPopCELoss]
      calc (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, iclCELoss ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) p.1 p.2
          ≤ (Fintype.card (Prompt 2 4) : ℝ)⁻¹ * ∑ _p : Prompt 2 4, (3 * Real.exp (-4)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hpt p) (by positivity)
        _ = 3 * Real.exp (-4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hC_pos.ne', one_mul]
    have he4 : (48 : ℝ) < Real.exp 4 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [hpow]
      have h2 : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1.le 2
      have h4 : (2.71 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith [show (48 : ℝ) < (2.71 : ℝ) ^ 4 by norm_num]
    have hlt : 3 * Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg]
      rw [show (3 : ℝ) * (Real.exp 4)⁻¹ = 3 / Real.exp 4 by ring]
      rw [div_lt_div_iff₀ (Real.exp_pos 4) (by norm_num : (0 : ℝ) < 16)]
      linarith
    exact hpop.trans_lt hlt
  have h4 : (1 : ℝ) / 16 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have h5 : let X0 : Fin 4 → Fin 2 → Bool :=
         ![![false, false], ![false, true], ![true, false], ![true, true]]
       iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] ∧
         iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
           iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 := by
    let X0 : Fin 4 → Fin 2 → Bool :=
      ![![false, false], ![false, true], ![true, false], ![true, true]]
    have hprob : ∀ j : Fin 4, attnProb (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 (X0 0) j = 1 / 4 := by
      intro j; simp [attnProb, attnLogit]
    have hne1 : X0 1 ≠ X0 0 := fun h => by
      have := congrFun h 1; simp [X0] at this
    have hne2 : X0 2 ≠ X0 0 := fun h => by
      have := congrFun h 0; simp [X0] at this
    have hne3 : X0 3 ≠ X0 0 := fun h => by
      have := congrFun h 0; simp [X0] at this
    have hg : iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 = ![![(-1 : ℝ), -1], ![-1, -1]] := by
      ext a b
      dsimp only [iclCEGrad, Matrix.of_apply]
      rw [Fin.sum_univ_four]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hne1, hne2, hne3, not_false_eq_true, hprob]
      fin_cases a <;> fin_cases b <;> simp [X0, sgnB] <;> norm_num
    have hdesc : iclCELoss (0 - (1 / 32 : ℝ) • iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0) X0 0 <
        iclCELoss (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0 := by
      let G := iclCEGrad (0 : Matrix (Fin 2) (Fin 2) ℝ) X0 0
      have hsm := iclCELoss_smooth (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 - (1 / 32 : ℝ) • G) X0 0
      have hdiff : 0 - (1 / 32 : ℝ) • G - 0 = -(1 / 32 : ℝ) • G := by
        ext a b; simp [sub_eq_add_neg]
      rw [hdiff] at hsm
      have hG_sq : frobNorm G ^ 2 = 4 := by
        rw [M31.frobNorm_sq_eq_sum]
        have : G = ![![(-1 : ℝ), -1], ![-1, -1]] := hg
        rw [this, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num
      have hfi : frobInner G (-(1 / 32 : ℝ) • G) = -(1 / 8 : ℝ) := by
        have : frobInner G (-(1 / 32 : ℝ) • G) = -(1 / 32 : ℝ) * frobNorm G ^ 2 := by
          rw [frobNorm_sq, frobInner_eq_sum, frobInner_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
        rw [this, hG_sq]; norm_num
      have hfn : frobNorm (-(1 / 32 : ℝ) • G) ^ 2 = 1 / 256 := by
        rw [frobNorm_smul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32), mul_pow, hG_sq]
        norm_num
      rw [hfi, hfn] at hsm
      rw [zero_sub]
      norm_num at hsm
      linarith
    exact ⟨hg, hdesc⟩
  have h6 : ∃ (K : ℕ) (S : Fin K → Prompt 2 4),
      let η := (1 : ℝ) / 16
      let β := Real.log 16
      let T := Nat.ceil (16 * β ^ 2 / η) + 1
      iclPopCELoss 2 4 (iclGDIter S η T 0) ≤ 1 / 4 ∧
        1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
            (1 : ℝ) / 2 < matchProb (iclGDIter S η T 0) p.1 p.2)).card : ℝ) /
            (Fintype.card (Prompt 2 4) : ℝ) ∧
        (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
            ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S η T 0) p.1 p.2 ≤ 1 / 2 := by
    let β : ℝ := Real.log (4 * (4 : ℝ))
    let R : ℝ := 3 * Real.sqrt (2 : ℝ) * β
    let m : ℕ := Nat.ceil (64 * (2 : ℝ) ^ 2 * R) + 2
    let B : ℝ := Real.log (4 : ℝ) + 4 * (2 : ℝ) * R
    let K : ℕ := Nat.ceil (512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (2 * 2)) / (1 / 2 : ℝ)))
    have hK_ge : 512 * B ^ 2 * (2 * ((2 * m + 1 : ℝ) ^ (2 * 2)) / (1 / 2 : ℝ)) ≤ (K : ℝ) :=
      Nat.le_ceil _
    have hpac := icl_softmax_beats_zero_pac (d := 2) (n := 4) (K := K) (γ := 1 / 2)
      (by omega) (by omega) (by norm_num) (by norm_num) hK_ge
    let bad := Finset.univ.filter (fun S : Fin K → Prompt 2 4 =>
      ¬ (iclPopCELoss 2 4 (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
            (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
                (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
                (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) p.1 p.2 ≤ 1 / 2))
    have hlt_univ : bad.card < (Finset.univ : Finset (Fin K → Prompt 2 4)).card := by
      have hcard_pos : (0 : ℝ) < (Fintype.card (Prompt 2 4) : ℝ) ^ K := by
        have := card_prompt_pos (d := 2) (n := 4) (by omega); positivity
      have h1 : (bad.card : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card (Prompt 2 4) : ℝ) ^ K :=
        (div_le_iff₀ hcard_pos).mp hpac
      have h2 : (bad.card : ℝ) < (Fintype.card (Prompt 2 4) : ℝ) ^ K := by linarith
      have h3 : Fintype.card (Fin K → Prompt 2 4) = Fintype.card (Prompt 2 4) ^ K := by
        simp [Fintype.card_pi]
      rw [Finset.card_univ, h3]
      exact_mod_cast h2
    have hne : ∃ S : Fin K → Prompt 2 4, S ∉ bad := by
      by_contra hall
      push_neg at hall
      have heq : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [heq] at hlt_univ
      exact lt_irrefl _ hlt_univ
    rcases hne with ⟨S, hnot⟩
    have hok : iclPopCELoss 2 4 (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
            (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) ≤ 1 / 4 ∧
          1 / 4 < iclPopCELoss 2 4 (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
          (1 : ℝ) / 2 < ((Finset.univ.filter (fun p : Prompt 2 4 =>
              (1 : ℝ) / 2 < matchProb (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
                (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) p.1 p.2)).card : ℝ) /
              (Fintype.card (Prompt 2 4) : ℝ) ∧
          (Fintype.card (Prompt 2 4) : ℝ)⁻¹ *
              ∑ p : Prompt 2 4, valueCopyMSE (iclGDIter S (1 / (4 * (2 : ℝ) ^ 2))
                (Nat.ceil (8 * (2 : ℝ) * β ^ 2 / (1 / (4 * (2 : ℝ) ^ 2))) + 1) 0) p.1 p.2 ≤ 1 / 2 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
    refine ⟨K, S, ?_⟩
    simpa only [β, show (1 : ℝ) / (4 * (2 : ℝ) ^ 2) = 1 / 16 by norm_num,
      show (8 : ℝ) * (2 : ℝ) = 16 by norm_num, show (4 : ℝ) * (4 : ℝ) = 16 by norm_num] using hok
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end TheoryLab.NNSubRiemannian.M34SoftmaxICL
