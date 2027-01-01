import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.M38TwoLayerInductionHead

/-!
# M40 (`M-5` | `M38 × C01`):
# Multi-Lag Causal Induction Heads, Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance &
# Asymmetric Escape, and Duplicate-Token Conflicting-Target Bayes Floor

Advances `FRAMEWORK.md` **`M-5`** (*"open: multi-lag `a(Δ)`, factored `(W_Q, W_K, W_V, W_O)`
from asymmetric random init, duplicate-token/noisy prompts"*), directly building on
`C01MatrixFactorization` and `M38TwoLayerInductionHead`:

1. **Multi-Lag Positional Attention (`a : Fin m → ℝ`)**:
   - Exact causal previous-token logits `a ⟨k - j, _⟩` (lag 1 is index `0`, distractor lags `Δ ≥ 1`),
     exact `HasDerivAt` gradients (`hasDerivAt_mlPopCE_a`, `hasDerivAt_mlPopCE_beta`,
     `hasDerivAt_mlPopCE_w`), and shift invariance (`mlGradA_sum_zero`).
   - **Master Lag-1 Dominance Theorem (`mlPopCE_grad_signs_and_lag1_dominance`)**: For ALL
     `m ≥ 2, d > m`, `β > 0, w > 0`, and ANY lag profile `a` with `∀ Δ, a Δ ≤ a 0`:
     `mlGradW < 0`, `mlGradB < 0`, `mlGradA 0 < 0`, AND `∀ Δ ≠ 0, mlGradA 0 < mlGradA Δ`
     (the lag-1 margin `a 0 - a Δ` strictly grows at every GD step!).
   - **Sharp Distractor Counterexample (`mlGradA_distractor_negative_counterexample`)**: At
     `m = 3, d = 4, a = ![0, log 10, 0], β = 2, w = 4`, **`mlGradA 2 < 0`** — refuting naive
     monotone distractor suppression (`∀ Δ ≥ 1, ∂L/∂a_Δ > 0`) when lag 2 dominates lag 1!
2. **Factored `(Q₂, K₂)` and `(W_O, W_V)` `C01` Balance, Zero-Init Saddle & Asymmetric Escape**:
   - `factored_ind_imbalance_const`: Direct reuse of `C01.imbalance_const_of_horizFlow_open`
     showing `W₁ W₁ᵀ - W₂ᵀ W₂` is identically conserved on any open connected interval for any
     rectangular factorization `B = W₂B W₁B`, `W = W₂W W₁W` under continuous-time horizontal flow.
   - `factored_zero_init_saddle`: Exact factored zero-init trap (`(0, 0)` stays stuck forever at
     `L = log d`, contrasting sharply with `M38`'s unfactored `(0, 0, 0)` escape!).
   - `factored_multiLag_3stage_and_global_conv`: Coupled multi-lag rank-1 factored GD
     `(a, q, k, u, v)` (`β = q k`, `w = u v`) from asymmetric init
     `(a = 0, q₀ > 0, k₀ = 0, u₀ > 0, v₀ = 0)` with ANY fixed `η > 0`: exact 3-stage emergence
     (`w₁ > 0 → β₂ > 0 → ∀ Δ ≠ 0, a₃ 0 > a₃ Δ`), permanent lag-1 dominance `∀ t ≥ 3, a_t 0 > a_t Δ`,
     exact `100%` Top-1 accuracy for all `t ≥ 2`, `w_t → +∞`, and `mlPopCE → 0`!
3. **Duplicate-Token / Conflicting-Target Prompts**:
   - `dupToken_ce_eq_entropy_add_kl`: Exact decomposition
     `dupCE p r q₁ q₂ = binEntropy π + kl` (`π = p / (p + r)`) proving the sharp Bayes floor
     `binEntropy π` (with strict inequality whenever `q₁ ≠ π` or `q₂ ≠ 1 - π`).
   - `dupToken_top1_phase_transition`: Exact Top-1 phase transition at `p > r` (`π > 1/2 > 1 - π`).
4. **Comprehensive Witness (`m40_multilag_factored_dup_witness`)**.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd

open TheoryLab.NNSubRiemannian

/-! ## Section 1: Multi-Lag Positional Layer-1 & Layer-2 Induction Model -/

/-- Causal Layer-1 attention weight at shifted query position `k` (`0..m-1`) attending over
context position `j ≤ k` with relative-lag logit `a ⟨k - j, _⟩` (lag 1 is index `0`). -/
noncomputable def mlAttn1 {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (j : Fin (k.val + 1)) : ℝ :=
  Real.exp (a ⟨k.val - j.val, by omega⟩) /
    ∑ t : Fin (k.val + 1), Real.exp (a ⟨k.val - t.val, by omega⟩)

lemma mlAttn1_Z_pos {m : ℕ} (a : Fin m → ℝ) (k : Fin m) :
    0 < ∑ t : Fin (k.val + 1), Real.exp (a ⟨k.val - t.val, by omega⟩) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

lemma mlAttn1_pos {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (j : Fin (k.val + 1)) :
    0 < mlAttn1 a k j :=
  div_pos (Real.exp_pos _) (mlAttn1_Z_pos a k)

lemma mlAttn1_sum_one {m : ℕ} (a : Fin m → ℝ) (k : Fin m) :
    ∑ j : Fin (k.val + 1), mlAttn1 a k j = 1 := by
  unfold mlAttn1
  rw [← Finset.sum_div, div_self (mlAttn1_Z_pos a k).ne']

lemma mlAttn1_le_one {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (j : Fin (k.val + 1)) :
    mlAttn1 a k j ≤ 1 := by
  rw [← mlAttn1_sum_one a k]
  exact Finset.single_le_sum (fun t _ => (mlAttn1_pos a k t).le) (Finset.mem_univ j)

/-- Attention-weight overlap `s_{u,k}(a) = ⟨e_{x_u}, h_{k+1}^{attn}(a)⟩`. -/
noncomputable def mlSVal {m : ℕ} (a : Fin m → ℝ) (u k : Fin m) : ℝ :=
  if h : u.val ≤ k.val then mlAttn1 a k ⟨u.val, by omega⟩ else 0

lemma mlSVal_nonneg {m : ℕ} (a : Fin m → ℝ) (u k : Fin m) : 0 ≤ mlSVal a u k := by
  unfold mlSVal; split_ifs with h
  · exact (mlAttn1_pos a k ⟨u.val, by omega⟩).le
  · exact le_rfl

lemma mlSVal_le_one {m : ℕ} (a : Fin m → ℝ) (u k : Fin m) : mlSVal a u k ≤ 1 := by
  unfold mlSVal; split_ifs with h
  · exact mlAttn1_le_one a k ⟨u.val, by omega⟩
  · exact zero_le_one

lemma mlAttn1_eq_by_lag {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (j : Fin (k.val + 1)) :
    mlAttn1 a k j =
      Real.exp (a ⟨k.val - j.val, by omega⟩) /
        ∑ r ∈ Finset.range (k.val + 1),
          Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) := by
  unfold mlAttn1
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (k.val + 1)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht_lt : t.val < k.val + 1 := t.isLt
  have hk_lt : k.val < m := k.isLt
  have hlt : t.val < m := by omega
  simp only [Fin.revPerm_apply, Fin.val_rev, hlt, ↓reduceDIte]
  congr 2; ext; dsimp only; omega

/-- Under lag-1 dominance (`∀ Δ, a Δ ≤ a 0`), the diagonal overlap `mlSVal a u u` strictly
exceeds every off-diagonal overlap `mlSVal a u k` (`k ≠ u`)! -/
theorem mlSVal_diag_gt_off {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) {u k : Fin m} (hk : k ≠ u) :
    mlSVal a u k < mlSVal a u u := by
  have hdiag : mlSVal a u u = mlAttn1 a u ⟨u.val, by omega⟩ := by
    simp [mlSVal]
  rw [hdiag]
  by_cases huk : u.val ≤ k.val
  · have hlt : u.val < k.val := lt_of_le_of_ne huk (fun h => hk (Fin.ext h.symm))
    have hoff : mlSVal a u k = mlAttn1 a k ⟨u.val, by omega⟩ := by simp [mlSVal, huk]
    rw [hoff, mlAttn1_eq_by_lag, mlAttn1_eq_by_lag]
    have hnum_le : Real.exp (a ⟨k.val - u.val, by omega⟩) ≤ Real.exp (a ⟨0, hm⟩) :=
      Real.exp_le_exp.mpr (hdom _)
    have hnum_eq : Real.exp (a ⟨u.val - u.val, by omega⟩) = Real.exp (a ⟨0, hm⟩) := by
      congr 2; ext; simp
    rw [hnum_eq]
    have hsub : Finset.range (u.val + 1) ⊂ Finset.range (k.val + 1) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.range_mono (by omega), fun h => by
          have := congrArg Finset.card h; simp at this; omega⟩
    have hden_lt :
        ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) <
        ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
      Finset.sum_lt_sum_of_subset hsub.subset
        (Finset.mem_range.mpr (show u.val + 1 < k.val + 1 by omega))
        (by simp only [Finset.mem_range, not_lt]; omega)
        (Real.exp_pos _)
        (fun _ _ _ => (Real.exp_pos _).le)
    have hdu_pos :
        0 < ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hdk_pos :
        0 < ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
      hdu_pos.trans hden_lt
    calc Real.exp (a ⟨k.val - u.val, by omega⟩) /
            ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0)
        ≤ Real.exp (a ⟨0, hm⟩) /
            ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
          div_le_div_of_nonneg_right hnum_le hdk_pos.le
      _ < Real.exp (a ⟨0, hm⟩) /
            ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
          div_lt_div_of_pos_left (Real.exp_pos _) hdu_pos hden_lt
  · simp [mlSVal, huk, mlAttn1_pos]

/-- Explicit derivative `∂ mlSVal a u k / ∂ a_Δ`. -/
noncomputable def mlSValDeriv {m : ℕ} (a : Fin m → ℝ) (Δ u k : Fin m) : ℝ :=
  if h : u.val ≤ k.val then
    if hΔ : Δ.val ≤ k.val then
      mlAttn1 a k ⟨u.val, by omega⟩ *
        ((if k.val - u.val = Δ.val then (1 : ℝ) else 0) -
          mlAttn1 a k ⟨k.val - Δ.val, by omega⟩)
    else 0
  else 0

lemma hasDerivAt_mlSVal_a {m : ℕ} (a : Fin m → ℝ) (Δ u k : Fin m) :
    HasDerivAt (fun x => mlSVal (Function.update a Δ x) u k) (mlSValDeriv a Δ u k) (a Δ) := by
  unfold mlSVal mlSValDeriv
  by_cases huk : u.val ≤ k.val
  · simp only [huk, ↓reduceDIte]
    by_cases hΔ : Δ.val ≤ k.val
    · simp only [hΔ, ↓reduceDIte]
      set Z := ∑ t : Fin (k.val + 1), Real.exp (a ⟨k.val - t.val, by omega⟩)
      have hZ_pos : 0 < Z := mlAttn1_Z_pos a k
      have hnum : HasDerivAt
          (fun x => Real.exp (Function.update a Δ x ⟨k.val - u.val, by omega⟩))
          (if k.val - u.val = Δ.val then Real.exp (a Δ) else 0) (a Δ) := by
        by_cases heq : k.val - u.val = Δ.val
        · have hf : (⟨k.val - u.val, by omega⟩ : Fin m) = Δ := Fin.ext heq
          have heq_fn : (fun x => Real.exp (Function.update a Δ x ⟨k.val - u.val, by omega⟩)) =
              Real.exp := by funext x; rw [hf, Function.update_self]
          simp only [heq, ↓reduceIte]
          rw [heq_fn]
          exact Real.hasDerivAt_exp (a Δ)
        · have hf : (⟨k.val - u.val, by omega⟩ : Fin m) ≠ Δ := fun h => heq (congrArg Fin.val h)
          simp only [heq, ↓reduceIte, Function.update_of_ne hf]
          exact hasDerivAt_const _ _
      have hterm : ∀ t : Fin (k.val + 1), HasDerivAt
          (fun x => Real.exp (Function.update a Δ x ⟨k.val - t.val, by omega⟩))
          (if t.val = k.val - Δ.val then Real.exp (a Δ) else 0) (a Δ) := fun t => by
        have ht_lt : t.val ≤ k.val := Nat.lt_succ_iff.mp t.isLt
        by_cases heq : t.val = k.val - Δ.val
        · have hf : (⟨k.val - t.val, by omega⟩ : Fin m) = Δ := Fin.ext (by dsimp only; omega)
          have heq_fn : (fun x => Real.exp (Function.update a Δ x ⟨k.val - t.val, by omega⟩)) =
              Real.exp := by funext x; rw [hf, Function.update_self]
          simp only [heq, ↓reduceIte]
          rw [heq_fn]
          exact Real.hasDerivAt_exp (a Δ)
        · have hf : (⟨k.val - t.val, by omega⟩ : Fin m) ≠ Δ := fun h => by
            have hv : k.val - t.val = Δ.val := congrArg Fin.val h
            omega
          simp only [heq, ↓reduceIte, Function.update_of_ne hf]
          exact hasDerivAt_const _ _
      have hden : HasDerivAt
          (fun x => ∑ t : Fin (k.val + 1), Real.exp (Function.update a Δ x ⟨k.val - t.val, by omega⟩))
          (Real.exp (a Δ)) (a Δ) := by
        have hs : HasDerivAt
            (fun x => ∑ t : Fin (k.val + 1), Real.exp (Function.update a Δ x ⟨k.val - t.val, by omega⟩))
            (∑ t : Fin (k.val + 1), if t.val = k.val - Δ.val then Real.exp (a Δ) else 0) (a Δ) :=
          HasDerivAt.fun_sum (u := Finset.univ) fun t _ => hterm t
        have hsum_eq : (∑ t : Fin (k.val + 1), if t.val = k.val - Δ.val then Real.exp (a Δ) else 0) =
            Real.exp (a Δ) := by
          rw [Finset.sum_eq_single (⟨k.val - Δ.val, by omega⟩ : Fin (k.val + 1))]
          · simp
          · intro t _ ht
            have hne : t.val ≠ k.val - Δ.val := fun h => ht (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [hsum_eq] at hs
      have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hZ_pos.ne')
      have heq_fn : (fun x => mlAttn1 (Function.update a Δ x) k ⟨u.val, by omega⟩) =
          (fun x => Real.exp (Function.update a Δ x ⟨k.val - u.val, by omega⟩) /
            ∑ t : Fin (k.val + 1), Real.exp (Function.update a Δ x ⟨k.val - t.val, by omega⟩)) := rfl
      rw [heq_fn]
      convert hdiv using 1
      simp only [Function.update_eq_self]
      unfold mlAttn1
      have hD : (⟨k.val - (k.val - Δ.val), by omega⟩ : Fin m) = Δ := Fin.ext (by dsimp only; omega)
      rw [hD]
      have hZdef : ∑ t : Fin (k.val + 1), Real.exp (a ⟨k.val - t.val, by omega⟩) = Z := rfl
      rw [hZdef]
      by_cases heq : k.val - u.val = Δ.val
      · simp only [heq, ↓reduceIte, Fin.eta]
        field_simp [hZ_pos.ne']
      · simp only [heq, ↓reduceIte]
        field_simp [hZ_pos.ne']; ring
    · simp only [hΔ, ↓reduceDIte]
      have hconst : (fun x => mlAttn1 (Function.update a Δ x) k ⟨u.val, by omega⟩) =
          fun _ => mlAttn1 a k ⟨u.val, by omega⟩ := by
        funext x; unfold mlAttn1
        have hne : ∀ t : Fin (k.val + 1), (⟨k.val - t.val, by omega⟩ : Fin m) ≠ Δ := fun t h => by
          have ht_lt : t.val ≤ k.val := Nat.lt_succ_iff.mp t.isLt
          have hv : k.val - t.val = Δ.val := congrArg Fin.val h
          omega
        congr 1
        · rw [Function.update_of_ne (hne ⟨u.val, by omega⟩)]
        · refine Finset.sum_congr rfl fun t _ => by rw [Function.update_of_ne (hne t)]
      rw [hconst]; exact hasDerivAt_const _ _
  · simp only [huk, ↓reduceDIte]
    exact hasDerivAt_const _ _

/-- Layer-2 induction-head attention weight `p_k(a, β)`. -/
noncomputable def mlAttn2 {m : ℕ} (a : Fin m → ℝ) (β : ℝ) (u k : Fin m) : ℝ :=
  Real.exp (β * mlSVal a u k) / ∑ j : Fin m, Real.exp (β * mlSVal a u j)

lemma mlAttn2_pos {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (β : ℝ) (u k : Fin m) :
    0 < mlAttn2 a β u k :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

lemma mlAttn2_sum_one {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (β : ℝ) (u : Fin m) :
    ∑ k : Fin m, mlAttn2 a β u k = 1 := by
  unfold mlAttn2
  rw [← Finset.sum_div, div_self
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩).ne']

lemma mlAttn2_le_one {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (β : ℝ) (u k : Fin m) :
    mlAttn2 a β u k ≤ 1 := by
  rw [← mlAttn2_sum_one hm a β u]
  exact Finset.single_le_sum (fun j _ => (mlAttn2_pos hm a β u j).le) (Finset.mem_univ k)

lemma mlAttn2_diag_gt {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {β : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) (hβ : 0 < β) {u k : Fin m} (hk : k ≠ u) :
    mlAttn2 a β u k < mlAttn2 a β u u := by
  unfold mlAttn2
  have hZ : 0 < ∑ j : Fin m, Real.exp (β * mlSVal a u j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (mlSVal_diag_gt_off hm hdom hk) hβ)) hZ

lemma mlAttn2_diag_ge_inv_m {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ} {β : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) (hβ : 0 ≤ β) (u : Fin m) :
    1 / (m : ℝ) ≤ mlAttn2 a β u u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum : ∑ k : Fin m, mlAttn2 a β u k ≤ (m : ℝ) * mlAttn2 a β u u := by
    calc ∑ k : Fin m, mlAttn2 a β u k
        ≤ ∑ _k : Fin m, mlAttn2 a β u u := Finset.sum_le_sum fun k _ => by
          by_cases hk : k = u
          · subst hk; exact le_rfl
          · unfold mlAttn2
            have hZ : 0 < ∑ j : Fin m, Real.exp (β * mlSVal a u j) :=
              Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
            exact div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (mlSVal_diag_gt_off hm hdom hk).le hβ)) hZ.le
      _ = (m : ℝ) * mlAttn2 a β u u := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [mlAttn2_sum_one hm a β u] at hsum
  exact (div_le_iff₀ hm_pos).mpr (by linarith)

/-- Output softmax partition function `Z`, key probabilities `q_k`, non-key probability `q_off`,
per-position loss, and population cross-entropy `mlPopCE`. -/
noncomputable def mlOutZ (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) : ℝ :=
  ((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * mlAttn2 a β u k)

noncomputable def mlOutQ (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u k : Fin m) : ℝ :=
  Real.exp (w * mlAttn2 a β u k) / mlOutZ m d a β w u

noncomputable def mlOutQOff (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) : ℝ :=
  1 / mlOutZ m d a β w u

noncomputable def mlLossAt (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) : ℝ :=
  Real.log (mlOutZ m d a β w u) - w * mlAttn2 a β u u

noncomputable def mlPopCE (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m, mlLossAt m d a β w u

/-- Unified master gap `Δ_u = p_u - ∑_k p_k q_k`. -/
noncomputable def mlDelta (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) : ℝ :=
  mlAttn2 a β u u - ∑ k : Fin m, mlAttn2 a β u k * mlOutQ m d a β w u k

/-- Exact analytical gradients of `mlPopCE` with respect to `(a, β, w)`. -/
noncomputable def mlGradW (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ u : Fin m, (-mlDelta m d a β w u)

noncomputable def mlGradB (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) : ℝ :=
  (w / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
    mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u) *
      mlSVal a u k

noncomputable def mlGradA (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (Δ : Fin m) : ℝ :=
  (w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
    mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u) *
      mlSValDeriv a Δ u k

lemma mlOutZ_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) :
    0 < mlOutZ m d a β w u := by
  have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hs : 0 < ∑ k : Fin m, Real.exp (w * mlAttn2 a β u k) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  unfold mlOutZ; linarith

lemma mlOutQ_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) (u k : Fin m) :
    0 < mlOutQ m d a β w u k :=
  div_pos (Real.exp_pos _) (mlOutZ_pos hm hmd a β w u)

lemma mlOutQOff_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) :
    0 < mlOutQOff m d a β w u :=
  div_pos one_pos (mlOutZ_pos hm hmd a β w u)

lemma mlOutQ_sum_eq {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) :
    ∑ k : Fin m, mlOutQ m d a β w u k = 1 - ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u := by
  have hZ := (mlOutZ_pos hm hmd a β w u).ne'
  unfold mlOutQ mlOutQOff
  rw [← Finset.sum_div]; unfold mlOutZ at hZ ⊢; field_simp [hZ]; ring

lemma mlLossAt_nonneg {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) :
    0 ≤ mlLossAt m d a β w u := by
  unfold mlLossAt
  have hle : Real.exp (w * mlAttn2 a β u u) ≤ mlOutZ m d a β w u := by
    unfold mlOutZ
    have h1 := Finset.single_le_sum (f := fun k => Real.exp (w * mlAttn2 a β u k))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ u)
    have h2 : (0 : ℝ) ≤ (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
    linarith
  have := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at this; linarith

lemma mlPopCE_nonneg {m d : ℕ} (hm : 0 < m) (hmd : m < d) (a : Fin m → ℝ) (β w : ℝ) :
    0 ≤ mlPopCE m d a β w :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => mlLossAt_nonneg hm hmd a β w u)

/-- Exact master lower bound `Δ_u ≥ p_u (d - m) q_off > 0` for ALL `a ∈ ℝ^m`, `β ≥ 0`, `w ≥ 0`. -/
theorem mlDelta_lower_and_pos {m d : ℕ} (hm : 0 < m) (hmd : m < d) {a : Fin m → ℝ}
    {β w : ℝ} (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm⟩) (hβ : 0 ≤ β) (u : Fin m) :
    mlAttn2 a β u u * ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u ≤ mlDelta m d a β w u ∧
    0 < mlDelta m d a β w u := by
  have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  have hsum_le : ∑ k : Fin m, mlAttn2 a β u k * mlOutQ m d a β w u k ≤
      mlAttn2 a β u u * ∑ k : Fin m, mlOutQ m d a β w u k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (mlOutQ_pos hm hmd a β w u k).le
    by_cases hk : k = u
    · subst hk; exact le_rfl
    · unfold mlAttn2
      have hZ : 0 < ∑ j : Fin m, Real.exp (β * mlSVal a u j) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (mlSVal_diag_gt_off hm hdom hk).le hβ)) hZ.le
  have hlow : mlAttn2 a β u u * ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u ≤
      mlDelta m d a β w u := by
    unfold mlDelta
    have hqs := mlOutQ_sum_eq hm hmd a β w u
    have hp_nn := (mlAttn2_pos hm a β u u).le
    calc mlAttn2 a β u u * ((d : ℝ) - (m : ℝ)) * mlOutQOff m d a β w u
        = mlAttn2 a β u u * (1 - ∑ k : Fin m, mlOutQ m d a β w u k) := by rw [hqs]; ring
      _ = mlAttn2 a β u u - mlAttn2 a β u u * ∑ k : Fin m, mlOutQ m d a β w u k := by ring
      _ ≤ mlAttn2 a β u u - ∑ k : Fin m, mlAttn2 a β u k * mlOutQ m d a β w u k := by linarith
  exact ⟨hlow, lt_of_lt_of_le (mul_pos (mul_pos (mlAttn2_pos hm a β u u) hdm)
    (mlOutQOff_pos hm hmd a β w u)) hlow⟩

/-- Exact chain-rule helper for differentiating `mlLossAt` along any scalar parameter `t`. -/
private lemma hasDerivAt_mlLossAt_of_sVal {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (s : ℝ → Fin m → ℝ) (ds : Fin m → ℝ) (β w t₀ : ℝ) (u : Fin m)
    (hs : ∀ k : Fin m, HasDerivAt (fun t => s t k) (ds k) t₀) :
    let p : Fin m → ℝ := fun k => Real.exp (β * s t₀ k) / ∑ j : Fin m, Real.exp (β * s t₀ j)
    let Z : ℝ := ((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (w * p k)
    let q : Fin m → ℝ := fun k => Real.exp (w * p k) / Z
    let Δ : ℝ := p u - ∑ k : Fin m, p k * q k
    HasDerivAt
      (fun t => Real.log (((d : ℝ) - (m : ℝ)) +
        ∑ k : Fin m, Real.exp (w * (Real.exp (β * s t k) /
          ∑ j : Fin m, Real.exp (β * s t j)))) -
        w * (Real.exp (β * s t u) / ∑ j : Fin m, Real.exp (β * s t j)))
      (w * β * ∑ k : Fin m, p k * ((q k - if k = u then 1 else 0) + Δ) * ds k) t₀ := by
  intro p Z q Δ
  have hZp_pos : 0 < ∑ j : Fin m, Real.exp (β * s t₀ j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hZ_pos : 0 < Z := by
    have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
    have hs' : 0 < ∑ k : Fin m, Real.exp (w * p k) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    dsimp only [Z]; linarith
  have hsum_d : HasDerivAt (fun t => ∑ j : Fin m, Real.exp (β * s t j))
      (∑ j : Fin m, β * ds j * Real.exp (β * s t₀ j)) t₀ := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (Real.hasDerivAt_exp (β * s t₀ j)).comp t₀ ((hs j).const_mul β)
    convert h1 using 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hp_d : ∀ k : Fin m, HasDerivAt
      (fun t => Real.exp (β * s t k) / ∑ j : Fin m, Real.exp (β * s t j))
      (β * p k * (ds k - ∑ j : Fin m, p j * ds j)) t₀ := fun k => by
    have hnum := (Real.hasDerivAt_exp (β * s t₀ k)).comp t₀ ((hs k).const_mul β)
    have hdiv := hnum.div hsum_d hZp_pos.ne'
    convert hdiv using 1
    dsimp only [p]
    set Zp := ∑ j : Fin m, Real.exp (β * s t₀ j)
    have hZp_ne : Zp ≠ 0 := hZp_pos.ne'
    have hfact : ∑ j : Fin m, β * ds j * Real.exp (β * s t₀ j) =
        β * ∑ j : Fin m, Real.exp (β * s t₀ j) * ds j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hsum_simp : ∑ j : Fin m, (Real.exp (β * s t₀ j) / Zp) * ds j =
        (∑ j : Fin m, Real.exp (β * s t₀ j) * ds j) / Zp := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hfact, hsum_simp]; field_simp [hZp_ne]; dsimp only [Function.comp_apply]; ring
  have hZ_d : HasDerivAt
      (fun t => ((d : ℝ) - (m : ℝ)) +
        ∑ k : Fin m, Real.exp (w * (Real.exp (β * s t k) /
          ∑ j : Fin m, Real.exp (β * s t j))))
      (∑ k : Fin m, w * (β * p k * (ds k - ∑ j : Fin m, p j * ds j)) * Real.exp (w * p k)) t₀ := by
    have hsum2 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (Real.hasDerivAt_exp (w * p k)).comp t₀ ((hp_d k).const_mul w)
    have hadd := hsum2.const_add ((d : ℝ) - (m : ℝ))
    convert hadd using 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hloss := (hZ_d.log hZ_pos.ne').sub ((hp_d u).const_mul w)
  convert hloss using 1
  have hqsum :
      (∑ k : Fin m, w * (β * p k * (ds k - ∑ j : Fin m, p j * ds j)) * Real.exp (w * p k)) / Z -
        w * (β * p u * (ds u - ∑ j : Fin m, p j * ds j)) =
      w * β * ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) * (ds k - ∑ j : Fin m, p j * ds j) := by
    rw [Finset.sum_div]
    have h1 : ∀ k : Fin m,
        w * (β * p k * (ds k - ∑ j : Fin m, p j * ds j)) * Real.exp (w * p k) / Z =
        w * β * (p k * q k * (ds k - ∑ j : Fin m, p j * ds j)) := fun k => by
      dsimp only [q]; ring
    simp_rw [h1, ← Finset.mul_sum]
    have h2 : ∑ k : Fin m, p k * (if k = u then (1 : ℝ) else 0) *
          (ds k - ∑ j : Fin m, p j * ds j) =
        p u * (ds u - ∑ j : Fin m, p j * ds j) := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hsplit : ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) *
          (ds k - ∑ j : Fin m, p j * ds j) =
        ∑ k : Fin m, p k * q k * (ds k - ∑ j : Fin m, p j * ds j) -
        ∑ k : Fin m, p k * (if k = u then 1 else 0) * (ds k - ∑ j : Fin m, p j * ds j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, h2]; ring
  rw [hqsum]
  congr 1
  have hsum_coef : ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) = -Δ := by
    dsimp only [Δ]
    have hsplit : ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) =
        ∑ k : Fin m, p k * q k - ∑ k : Fin m, p k * (if k = u then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have hiu : ∑ k : Fin m, p k * (if k = u then (1 : ℝ) else 0) = p u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hsplit, hiu]; ring
  have hA : ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) * (ds k - ∑ j : Fin m, p j * ds j) =
      ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) * ds k +
      Δ * ∑ j : Fin m, p j * ds j := by
    have hsplit : ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) *
          (ds k - ∑ j : Fin m, p j * ds j) =
        ∑ k : Fin m, p k * (q k - if k = u then 1 else 0) * ds k -
        (∑ k : Fin m, p k * (q k - if k = u then 1 else 0)) * (∑ j : Fin m, p j * ds j) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hsum_coef]; ring
  rw [hA, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **M40 Theorem 1a (`hasDerivAt_mlPopCE_a`)**: Exact derivative of `mlPopCE` w.r.t. lag `a Δ`. -/
theorem hasDerivAt_mlPopCE_a {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) (Δ : Fin m) :
    HasDerivAt (fun x => mlPopCE m d (Function.update a Δ x) β w) (mlGradA m d a β w Δ) (a Δ) := by
  have hu : ∀ u : Fin m,
      HasDerivAt (fun x => mlLossAt m d (Function.update a Δ x) β w u)
        (w * β * ∑ k : Fin m,
          mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) +
            mlDelta m d a β w u) * mlSValDeriv a Δ u k) (a Δ) := fun u => by
    have h := hasDerivAt_mlLossAt_of_sVal hm hmd
      (fun x k => mlSVal (Function.update a Δ x) u k)
      (fun k => mlSValDeriv a Δ u k) β w (a Δ) u
      (fun k => hasDerivAt_mlSVal_a a Δ u k)
    simpa only [Function.update_eq_self, mlLossAt, mlOutZ, mlAttn2, mlOutQ, mlDelta] using h
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hu u).const_mul (1 / (m : ℝ))
  have hval : (1 / (m : ℝ)) * ∑ u : Fin m, (w * β * ∑ k : Fin m,
      mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) +
        mlDelta m d a β w u) * mlSValDeriv a Δ u k) = mlGradA m d a β w Δ := by
    unfold mlGradA; rw [← Finset.mul_sum]; ring
  rw [hval] at hs
  exact hs

/-- **M40 Theorem 1b (`hasDerivAt_mlPopCE_beta`)**: Exact derivative of `mlPopCE` w.r.t. `β`. -/
theorem hasDerivAt_mlPopCE_beta {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun b => mlPopCE m d a b w) (mlGradB m d a β w) β := by
  have hu : ∀ u : Fin m,
      HasDerivAt (fun b => mlLossAt m d a b w u)
        (w * ∑ k : Fin m,
          mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) +
            mlDelta m d a β w u) * mlSVal a u k) β := fun u => by
    have h := hasDerivAt_mlLossAt_of_sVal hm hmd
      (fun b k => b * mlSVal a u k) (fun k => mlSVal a u k) 1 w β u
      (fun k => by simpa using (hasDerivAt_id β).mul_const (mlSVal a u k))
    simpa only [one_mul, mul_one, mlLossAt, mlOutZ, mlAttn2, mlOutQ, mlDelta] using h
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hu u).const_mul (1 / (m : ℝ))
  have hval : (1 / (m : ℝ)) * ∑ u : Fin m, (w * ∑ k : Fin m,
      mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) +
        mlDelta m d a β w u) * mlSVal a u k) = mlGradB m d a β w := by
    unfold mlGradB; rw [← Finset.mul_sum]; ring
  rw [hval] at hs
  exact hs

/-- **M40 Theorem 1c (`hasDerivAt_mlPopCE_w`)**: Exact derivative of `mlPopCE` w.r.t. `w`. -/
theorem hasDerivAt_mlPopCE_w {m d : ℕ} (hm : 0 < m) (hmd : m < d)
    (a : Fin m → ℝ) (β w : ℝ) :
    HasDerivAt (fun v => mlPopCE m d a β v) (mlGradW m d a β w) w := by
  have hu : ∀ u : Fin m,
      HasDerivAt (fun v => mlLossAt m d a β v u) (-mlDelta m d a β w u) w := fun u => by
    have hZ_pos := mlOutZ_pos hm hmd a β w u
    have hterm_d : ∀ k : Fin m, HasDerivAt (fun v => Real.exp (v * mlAttn2 a β u k))
        (mlAttn2 a β u k * Real.exp (w * mlAttn2 a β u k)) w := fun k => by
      have h1 := (Real.hasDerivAt_exp (w * mlAttn2 a β u k)).comp w
        (by simpa using (hasDerivAt_id w).mul_const (mlAttn2 a β u k))
      convert h1 using 1; ring
    have hsum_d : HasDerivAt (fun v => ((d : ℝ) - (m : ℝ)) +
          ∑ k : Fin m, Real.exp (v * mlAttn2 a β u k))
        (∑ k : Fin m, mlAttn2 a β u k * Real.exp (w * mlAttn2 a β u k)) w :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm_d k).const_add ((d : ℝ) - (m : ℝ))
    have hd := (hsum_d.log hZ_pos.ne').sub
      (by simpa using (hasDerivAt_id w).mul_const (mlAttn2 a β u u))
    have hval : (∑ k : Fin m, mlAttn2 a β u k * Real.exp (w * mlAttn2 a β u k)) /
        mlOutZ m d a β w u - mlAttn2 a β u u = -mlDelta m d a β w u := by
      unfold mlDelta mlOutQ; rw [Finset.sum_div]; simp_rw [mul_div_assoc]; ring
    exact hval ▸ hd
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun u _ => hu u).const_mul (1 / (m : ℝ))

/-- Exact Layer-1 softmax shift invariance `∑ Δ, mlGradA m d a β w Δ = 0`. -/
theorem mlGradA_sum_zero {m d : ℕ} (a : Fin m → ℝ) (β w : ℝ) :
    ∑ Δ : Fin m, mlGradA m d a β w Δ = 0 := by
  unfold mlGradA
  rw [← Finset.mul_sum]
  have hinner : ∀ u k : Fin m, ∑ Δ : Fin m, mlSValDeriv a Δ u k = 0 := fun u k => by
    by_cases huk : u.val ≤ k.val
    · have hsum_d : ∑ Δ : Fin m, mlSValDeriv a Δ u k =
          mlAttn1 a k ⟨u.val, by omega⟩ *
            (∑ Δ : Fin m, (if Δ.val ≤ k.val then
              (if k.val - u.val = Δ.val then (1 : ℝ) else 0) -
                mlAttn1 a k ⟨k.val - Δ.val, by omega⟩
             else 0)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Δ _ => ?_
        unfold mlSValDeriv; simp only [huk, ↓reduceDIte]
        split_ifs <;> ring
      rw [hsum_d]
      have h1 : ∑ Δ : Fin m, (if Δ.val ≤ k.val then
            (if k.val - u.val = Δ.val then (1 : ℝ) else 0) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨k.val - u.val, by omega⟩]
        · simp [show k.val - u.val ≤ k.val by omega]
        · intro Δ _ hΔ
          have hne : k.val - u.val ≠ Δ.val := fun h => hΔ (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ Δ : Fin m, (if hΔ : Δ.val ≤ k.val then
            mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ else 0) = 1 := by
        rw [← mlAttn1_sum_one a k]
        have hf : ∑ Δ : Fin m, (if hΔ : Δ.val ≤ k.val then
              mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ else 0) =
            ∑ Δ ∈ Finset.univ.filter (fun Δ : Fin m => Δ.val ≤ k.val),
              (if hΔ : Δ.val ≤ k.val then mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ else 0) :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun Δ _ hΔ => by
            have : ¬ Δ.val ≤ k.val := by simpa using hΔ
            simp [this]).symm
        rw [hf]
        refine Finset.sum_nbij'
          (fun Δ => if hΔ : Δ.val ≤ k.val then ⟨k.val - Δ.val, by omega⟩ else ⟨0, by omega⟩)
          (fun j => ⟨k.val - j.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro Δ hΔ
          have hle : Δ.val ≤ k.val := (Finset.mem_filter.mp hΔ).2
          ext; simp [hle]; omega
        · intro j _
          have hle : k.val - j.val ≤ k.val := by omega
          ext; simp [hle]; omega
        · intro Δ hΔ
          have hle : Δ.val ≤ k.val := (Finset.mem_filter.mp hΔ).2
          simp [hle]
      have hsplit : ∑ Δ : Fin m, (if Δ.val ≤ k.val then
            (if k.val - u.val = Δ.val then (1 : ℝ) else 0) -
              mlAttn1 a k ⟨k.val - Δ.val, by omega⟩
           else 0) =
          (∑ Δ : Fin m, if Δ.val ≤ k.val then
            (if k.val - u.val = Δ.val then (1 : ℝ) else 0) else 0) -
          (∑ Δ : Fin m, if hΔ : Δ.val ≤ k.val then
            mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun Δ _ => ?_
        by_cases hΔ : Δ.val ≤ k.val <;> simp [hΔ]
      rw [hsplit, h1, h2, sub_self, mul_zero]
    · exact Finset.sum_eq_zero fun Δ _ => by simp [mlSValDeriv, huk]
  have h0 : ∑ u : Fin m, ∑ k : Fin m,
      mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u) *
        ∑ Δ : Fin m, mlSValDeriv a Δ u k = 0 :=
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun k _ => by rw [hinner u k, mul_zero]
  have hswap : ∑ Δ : Fin m, ∑ u : Fin m, ∑ k : Fin m,
      mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u) *
        mlSValDeriv a Δ u k =
      ∑ u : Fin m, ∑ k : Fin m,
      mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u) *
        ∑ Δ : Fin m, mlSValDeriv a Δ u k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hswap, h0, mul_zero]

/-! ## Section 2: Master Lag-1 Dominance Signs & Distractor Counterexample -/

private lemma sum_neg_of_nonpos {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    {a : α} (ha : a ∈ s) (hlt : f a < 0) (hle : ∀ x ∈ s, f x ≤ 0) :
    ∑ x ∈ s, f x < 0 := by
  rw [← Finset.add_sum_erase s f ha]
  have hrest : ∑ x ∈ s.erase a, f x ≤ 0 :=
    Finset.sum_nonpos fun x hx => hle x (Finset.mem_of_mem_erase hx)
  linarith


private lemma ml_dLds_diag_neg_any {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d) {a : Fin m → ℝ}
    {β w : ℝ} (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) (hβ : 0 ≤ β) (u : Fin m) :
    ((mlOutQ m d a β w u u - 1) + mlDelta m d a β w u < 0) := by
  have hm_pos : 0 < m := by omega
  have hq_lt : mlOutQ m d a β w u u < 1 := by
    have hsum := mlOutQ_sum_eq hm_pos hmd a β w u
    have hdm : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
    have hle : mlOutQ m d a β w u u ≤ ∑ k : Fin m, mlOutQ m d a β w u k :=
      Finset.single_le_sum (fun k _ => (mlOutQ_pos hm_pos hmd a β w u k).le) (Finset.mem_univ u)
    nlinarith [mlOutQOff_pos hm_pos hmd a β w u]
  have hp_lt : mlAttn2 a β u u < 1 := by
    have hex : ∃ k : Fin m, k ≠ u := by
      by_cases h0 : u.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : (1 : ℕ) = u.val := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, hm_pos⟩, fun h => by have hv : (0 : ℕ) = u.val := congrArg Fin.val h; omega⟩
    rcases hex with ⟨k, hk⟩
    have hsum := mlAttn2_sum_one hm_pos a β u
    have hle : mlAttn2 a β u u + mlAttn2 a β u k ≤ ∑ j : Fin m, mlAttn2 a β u j := by
      calc mlAttn2 a β u u + mlAttn2 a β u k
          = ∑ j ∈ ({u, k} : Finset (Fin m)), mlAttn2 a β u j := by
            rw [Finset.sum_pair hk.symm]
        _ ≤ ∑ j : Fin m, mlAttn2 a β u j :=
            Finset.sum_le_univ_sum_of_nonneg fun j => (mlAttn2_pos hm_pos a β u j).le
    linarith [mlAttn2_pos hm_pos a β u k]
  have hsum_ge : mlAttn2 a β u u * mlOutQ m d a β w u u ≤
      ∑ k : Fin m, mlAttn2 a β u k * mlOutQ m d a β w u k :=
    Finset.single_le_sum
      (fun k _ => mul_nonneg (mlAttn2_pos hm_pos a β u k).le (mlOutQ_pos hm_pos hmd a β w u k).le)
      (Finset.mem_univ u)
  clear hdom hβ
  unfold mlDelta; nlinarith

private noncomputable def mlCoef (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (u k : Fin m) : ℝ :=
  mlAttn2 a β u k * ((mlOutQ m d a β w u k - if k = u then 1 else 0) + mlDelta m d a β w u)

private lemma mlCoef_sum_zero {m d : ℕ} (hm_pos : 0 < m) (a : Fin m → ℝ) (β w : ℝ) (u : Fin m) :
    ∑ k : Fin m, mlCoef m d a β w u k = 0 := by
  unfold mlCoef mlDelta
  have hsplit : ∑ k : Fin m, mlAttn2 a β u k *
        ((mlOutQ m d a β w u k - if k = u then 1 else 0) +
          (mlAttn2 a β u u - ∑ j : Fin m, mlAttn2 a β u j * mlOutQ m d a β w u j)) =
      (∑ k : Fin m, mlAttn2 a β u k * mlOutQ m d a β w u k) -
      (∑ k : Fin m, mlAttn2 a β u k * (if k = u then 1 else 0)) +
      (∑ k : Fin m, mlAttn2 a β u k) *
        (mlAttn2 a β u u - ∑ j : Fin m, mlAttn2 a β u j * mlOutQ m d a β w u j) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hiu : ∑ k : Fin m, mlAttn2 a β u k * (if k = u then (1 : ℝ) else 0) =
      mlAttn2 a β u u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hsplit, mlAttn2_sum_one hm_pos a β u, one_mul, hiu]; ring

private lemma mlAttn1_lag_le_lag0 {m : ℕ} (hm_pos : 0 < m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm_pos⟩) (k Δ : Fin m) (hΔk : Δ.val ≤ k.val) :
    mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ ≤ mlAttn1 a k ⟨k.val, by omega⟩ := by
  unfold mlAttn1
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (mlAttn1_Z_pos a k).le
  have h1 : (⟨k.val - (k.val - Δ.val), by omega⟩ : Fin m) = Δ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨k.val - k.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ :=
    Fin.ext (by dsimp only; omega)
  have ha1 : a ⟨k.val - (k.val - Δ.val), by omega⟩ = a Δ := congrArg a h1
  have ha2 : a ⟨k.val - k.val, by omega⟩ = a ⟨0, hm_pos⟩ := congrArg a h2
  linarith [hdom Δ]

private lemma mlA0_term_neg {m d : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ} {β w : ℝ}
    {c : Fin m → Fin m → ℝ}
    (hc_diag_neg : ∀ u : Fin m, c u u < 0)
    (hc_off_pos : ∀ u k : Fin m, k ≠ u → 0 < c u k)
    (u : Fin m) :
    ∑ k : Fin m, c u k * mlSValDeriv a ⟨0, by omega⟩ u k < 0 := by
  have hm_pos : 0 < m := by omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  have hdiag : c u u * mlSValDeriv a ⟨0, hm_pos⟩ u u ≤ 0 := by
    have hd_nn : 0 ≤ mlSValDeriv a ⟨0, hm_pos⟩ u u := by
      unfold mlSValDeriv; simp only [le_refl, Nat.zero_le, ↓reduceDIte, Nat.sub_self,
        Nat.sub_zero, ↓reduceIte]
      exact mul_nonneg (mlAttn1_pos a u _).le (sub_nonneg.mpr (mlAttn1_le_one a u _))
    exact mul_nonpos_of_nonpos_of_nonneg (hc_diag_neg u).le hd_nn
  have hoff_le : ∀ k ∈ Finset.univ.erase u,
      c u k * mlSValDeriv a ⟨0, hm_pos⟩ u k ≤ 0 := fun k hk => by
    have hne : k ≠ u := Finset.ne_of_mem_erase hk
    have hd_np : mlSValDeriv a ⟨0, hm_pos⟩ u k ≤ 0 := by
      unfold mlSValDeriv
      by_cases huk : u.val ≤ k.val
      · have hsub_ne : k.val - u.val ≠ 0 := by
          have : k.val ≠ u.val := fun h => hne (Fin.ext h); omega
        simp only [huk, Nat.zero_le, ↓reduceDIte, hsub_ne, ↓reduceIte, zero_sub, mul_neg]
        exact neg_nonpos.mpr (mul_nonneg (mlAttn1_pos a k _).le (mlAttn1_pos a k _).le)
      · simp [huk]
    exact mul_nonpos_of_nonneg_of_nonpos (hc_off_pos u k hne).le hd_np
  have hex_strict :
      c u u * mlSValDeriv a ⟨0, hm_pos⟩ u u < 0 ∨
      ∃ k ∈ Finset.univ.erase u, c u k * mlSValDeriv a ⟨0, hm_pos⟩ u k < 0 := by
    by_cases hu0 : u.val = 0
    · right
      have hne : (⟨1, by omega⟩ : Fin m) ≠ u := fun h => by
        have hv : (1 : ℕ) = u.val := congrArg Fin.val h; omega
      refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, ?_⟩
      have hd_neg : mlSValDeriv a ⟨0, hm_pos⟩ u ⟨1, by omega⟩ < 0 := by
        unfold mlSValDeriv
        simp only [hu0, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, one_ne_zero, ↓reduceIte,
          zero_sub, mul_neg]
        exact neg_neg_of_pos (mul_pos (mlAttn1_pos a ⟨1, by omega⟩ _)
          (mlAttn1_pos a ⟨1, by omega⟩ _))
      exact mul_neg_of_pos_of_neg (hc_off_pos u _ hne) hd_neg
    · left
      have hd_pos : 0 < mlSValDeriv a ⟨0, hm_pos⟩ u u := by
        unfold mlSValDeriv; simp only [le_refl, Nat.zero_le, ↓reduceDIte, Nat.sub_self,
          Nat.sub_zero, ↓reduceIte]
        have hp_lt : mlAttn1 a u ⟨u.val, by omega⟩ < 1 := by
          have hsum := mlAttn1_sum_one a u
          have hne : (⟨u.val, by omega⟩ : Fin (u.val + 1)) ≠ ⟨0, by omega⟩ := fun h => by
            have hv : u.val = 0 := congrArg Fin.val h; omega
          have hle : mlAttn1 a u ⟨u.val, by omega⟩ + mlAttn1 a u ⟨0, by omega⟩ ≤
              ∑ j : Fin (u.val + 1), mlAttn1 a u j := by
            calc mlAttn1 a u ⟨u.val, by omega⟩ + mlAttn1 a u ⟨0, by omega⟩
                = ∑ j ∈ ({⟨u.val, by omega⟩, ⟨0, by omega⟩} : Finset (Fin (u.val + 1))),
                    mlAttn1 a u j := (Finset.sum_pair hne).symm
              _ ≤ ∑ j : Fin (u.val + 1), mlAttn1 a u j :=
                  Finset.sum_le_univ_sum_of_nonneg fun j => (mlAttn1_pos a u j).le
          linarith [mlAttn1_pos a u ⟨0, by omega⟩]
        exact mul_pos (mlAttn1_pos a u _) (sub_pos.mpr hp_lt)
      exact mul_neg_of_neg_of_pos (hc_diag_neg u) hd_pos
  rcases hex_strict with hdl | ⟨k, hk, hkl⟩
  · linarith [Finset.sum_nonpos hoff_le]
  · linarith [sum_neg_of_nonpos hk hkl hoff_le]

private lemma mlAdiff_term_neg {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩)
    {c : Fin m → Fin m → ℝ}
    (hc_diag_neg : ∀ u : Fin m, c u u < 0)
    (hc_off_pos : ∀ u k : Fin m, k ≠ u → 0 < c u k)
    {Δ : Fin m} (hΔ_ne : Δ ≠ ⟨0, by omega⟩) (u : Fin m) :
    ∑ k : Fin m, c u k * (mlSValDeriv a ⟨0, by omega⟩ u k - mlSValDeriv a Δ u k) < 0 := by
  have hm_pos : 0 < m := by omega
  have hΔ_pos : 0 < Δ.val := Nat.pos_of_ne_zero (fun h => hΔ_ne (Fin.ext h))
  have hterm_le : ∀ k : Fin m,
      c u k * (mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k) ≤ 0 := fun k => by
    by_cases hk : k = u
    · rw [hk]
      have h0_eq : mlSValDeriv a ⟨0, hm_pos⟩ u u =
          mlAttn1 a u ⟨u.val, by omega⟩ * (1 - mlAttn1 a u ⟨u.val, by omega⟩) := by
        unfold mlSValDeriv
        simp only [le_refl, Nat.zero_le, ↓reduceDIte, Nat.sub_self, Nat.sub_zero, ↓reduceIte]
      have h0_nn : 0 ≤ mlSValDeriv a ⟨0, hm_pos⟩ u u := by
        rw [h0_eq]
        exact mul_nonneg (mlAttn1_pos a u _).le (sub_nonneg.mpr (mlAttn1_le_one a u _))
      have hΔ_np : mlSValDeriv a Δ u u ≤ 0 := by
        unfold mlSValDeriv
        by_cases hΔu : Δ.val ≤ u.val
        · have hne0 : (0 : ℕ) ≠ Δ.val := hΔ_pos.ne
          simp only [le_refl, hΔu, ↓reduceDIte, Nat.sub_self, hne0, ↓reduceIte, zero_sub, mul_neg]
          exact neg_nonpos.mpr (mul_nonneg (mlAttn1_pos a u _).le (mlAttn1_pos a u _).le)
        · simp only [le_refl, hΔu, ↓reduceDIte]
      exact mul_nonpos_of_nonpos_of_nonneg (hc_diag_neg u).le (sub_nonneg.mpr (hΔ_np.trans h0_nn))
    · have hd_le : mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k ≤ 0 := by
        by_cases huk : u.val ≤ k.val
        · have hsub_ne0 : k.val - u.val ≠ 0 := by
            have : k.val ≠ u.val := fun h => hk (Fin.ext h); omega
          have h0_eq : mlSValDeriv a ⟨0, hm_pos⟩ u k =
              mlAttn1 a k ⟨u.val, by omega⟩ * (0 - mlAttn1 a k ⟨k.val, by omega⟩) := by
            unfold mlSValDeriv
            simp only [huk, Nat.zero_le, ↓reduceDIte, hsub_ne0, ↓reduceIte, Nat.sub_zero]
          by_cases hΔk : Δ.val ≤ k.val
          · have hp_le : mlAttn1 a k ⟨k.val - Δ.val, by omega⟩ ≤
                mlAttn1 a k ⟨k.val, by omega⟩ :=
              mlAttn1_lag_le_lag0 hm_pos hdom k Δ hΔk
            have hΔ_eq : mlSValDeriv a Δ u k =
                mlAttn1 a k ⟨u.val, by omega⟩ *
                  ((if k.val - u.val = Δ.val then (1 : ℝ) else 0) -
                    mlAttn1 a k ⟨k.val - Δ.val, by omega⟩) := by
              unfold mlSValDeriv; simp only [huk, hΔk, ↓reduceDIte]
            rw [h0_eq, hΔ_eq]
            have hif : 0 ≤ (if k.val - u.val = Δ.val then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            have hpu : 0 ≤ mlAttn1 a k ⟨u.val, by omega⟩ := (mlAttn1_pos a k _).le
            nlinarith
          · have hΔ_eq : mlSValDeriv a Δ u k = 0 := by
              unfold mlSValDeriv; simp only [huk, hΔk, ↓reduceDIte]
            rw [h0_eq, hΔ_eq, sub_zero]
            have hpu : 0 ≤ mlAttn1 a k ⟨u.val, by omega⟩ := (mlAttn1_pos a k _).le
            have hpk : 0 ≤ mlAttn1 a k ⟨k.val, by omega⟩ := (mlAttn1_pos a k _).le
            nlinarith
        · simp [mlSValDeriv, huk]
      exact mul_nonpos_of_nonneg_of_nonpos (hc_off_pos u k hk).le hd_le
  have hex_lt : ∃ k : Fin m,
      c u k * (mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k) < 0 := by
    by_cases hu0 : u.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have hne : (⟨1, by omega⟩ : Fin m) ≠ u := fun h => by
        have hv : (1 : ℕ) = u.val := congrArg Fin.val h; omega
      have h0_eq : mlSValDeriv a ⟨0, hm_pos⟩ u ⟨1, by omega⟩ =
          mlAttn1 a ⟨1, by omega⟩ ⟨0, by omega⟩ * (0 - mlAttn1 a ⟨1, by omega⟩ ⟨1, by omega⟩) := by
        unfold mlSValDeriv
        simp only [hu0, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, one_ne_zero, ↓reduceIte]
      have hd_neg : mlSValDeriv a ⟨0, hm_pos⟩ u ⟨1, by omega⟩ -
          mlSValDeriv a Δ u ⟨1, by omega⟩ < 0 := by
        by_cases hΔ1 : Δ.val ≤ 1
        · have hΔ_eq : Δ.val = 1 := by omega
          have hΔ_val : mlSValDeriv a Δ u ⟨1, by omega⟩ =
              mlAttn1 a ⟨1, by omega⟩ ⟨0, by omega⟩ *
                (1 - mlAttn1 a ⟨1, by omega⟩ ⟨0, by omega⟩) := by
            unfold mlSValDeriv
            simp only [hu0, Nat.zero_le, le_refl, ↓reduceDIte, hΔ_eq, Nat.sub_zero, Nat.sub_self,
              ↓reduceIte]
          have hp_le : mlAttn1 a ⟨1, by omega⟩ ⟨0, by omega⟩ ≤
              mlAttn1 a ⟨1, by omega⟩ ⟨1, by omega⟩ := by
            have hraw := mlAttn1_lag_le_lag0 hm_pos hdom ⟨1, by omega⟩ Δ hΔ1
            have hidx : (⟨1 - Δ.val, by omega⟩ : Fin ((⟨1, by omega⟩ : Fin m).val + 1)) =
                ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hidx] at hraw
          rw [h0_eq, hΔ_val]
          have hp0 : 0 < mlAttn1 a ⟨1, by omega⟩ ⟨0, by omega⟩ := mlAttn1_pos a ⟨1, by omega⟩ _
          nlinarith
        · have hΔ_val : mlSValDeriv a Δ u ⟨1, by omega⟩ = 0 := by
            unfold mlSValDeriv; simp only [hu0, Nat.zero_le, hΔ1, ↓reduceDIte]
          rw [h0_eq, hΔ_val, sub_zero, zero_sub, mul_neg]
          exact neg_neg_of_pos (mul_pos (mlAttn1_pos a ⟨1, by omega⟩ _)
            (mlAttn1_pos a ⟨1, by omega⟩ _))
      exact mul_neg_of_pos_of_neg (hc_off_pos u _ hne) hd_neg
    · refine ⟨u, ?_⟩
      have hd_pos : 0 < mlSValDeriv a ⟨0, hm_pos⟩ u u - mlSValDeriv a Δ u u := by
        have hp_lt : mlAttn1 a u ⟨u.val, by omega⟩ < 1 := by
          have hsum := mlAttn1_sum_one a u
          have hne : (⟨u.val, by omega⟩ : Fin (u.val + 1)) ≠ ⟨0, by omega⟩ := fun h => by
            have hv : u.val = 0 := congrArg Fin.val h; omega
          have hle : mlAttn1 a u ⟨u.val, by omega⟩ + mlAttn1 a u ⟨0, by omega⟩ ≤
              ∑ j : Fin (u.val + 1), mlAttn1 a u j := by
            calc mlAttn1 a u ⟨u.val, by omega⟩ + mlAttn1 a u ⟨0, by omega⟩
                = ∑ j ∈ ({⟨u.val, by omega⟩, ⟨0, by omega⟩} : Finset (Fin (u.val + 1))),
                    mlAttn1 a u j := (Finset.sum_pair hne).symm
              _ ≤ ∑ j : Fin (u.val + 1), mlAttn1 a u j :=
                  Finset.sum_le_univ_sum_of_nonneg fun j => (mlAttn1_pos a u j).le
          linarith [mlAttn1_pos a u ⟨0, by omega⟩]
        have h0p : 0 < mlSValDeriv a ⟨0, hm_pos⟩ u u := by
          unfold mlSValDeriv; simp only [le_refl, Nat.zero_le, ↓reduceDIte, Nat.sub_self,
            Nat.sub_zero, ↓reduceIte]
          exact mul_pos (mlAttn1_pos a u _) (sub_pos.mpr hp_lt)
        have hΔn : mlSValDeriv a Δ u u ≤ 0 := by
          unfold mlSValDeriv
          by_cases hΔu : Δ.val ≤ u.val
          · have hne0 : (0 : ℕ) ≠ Δ.val := hΔ_pos.ne
            simp only [le_refl, hΔu, ↓reduceDIte, Nat.sub_self, hne0, ↓reduceIte, zero_sub, mul_neg]
            exact neg_nonpos.mpr (mul_nonneg (mlAttn1_pos a u _).le (mlAttn1_pos a u _).le)
          · simp only [le_refl, hΔu, ↓reduceDIte]
        linarith
      exact mul_neg_of_neg_of_pos (hc_diag_neg u) hd_pos
  rcases hex_lt with ⟨k, hk⟩
  exact sum_neg_of_nonpos (Finset.mem_univ k) hk (fun j _ => hterm_le j)

private lemma mlGradB_eq_mlCoef (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) :
    mlGradB m d a β w =
      (w / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m, mlCoef m d a β w u k * mlSVal a u k := by
  unfold mlGradB mlCoef; rfl

private lemma mlGradA_eq_mlCoef (m d : ℕ) (a : Fin m → ℝ) (β w : ℝ) (Δ : Fin m) :
    mlGradA m d a β w Δ =
      (w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
        mlCoef m d a β w u k * mlSValDeriv a Δ u k := by
  unfold mlGradA mlCoef; rfl

private lemma mlB_term_neg {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) {c : Fin m → Fin m → ℝ}
    (hc_sum_zero : ∀ u : Fin m, ∑ k : Fin m, c u k = 0)
    (hc_off_pos : ∀ u k : Fin m, k ≠ u → 0 < c u k) (u : Fin m) :
    ∑ k : Fin m, c u k * mlSVal a u k < 0 := by
  have hm_pos : 0 < m := by omega
  have hshift : ∑ k : Fin m, c u k * mlSVal a u k =
      ∑ k : Fin m, c u k * (mlSVal a u k - mlSVal a u u) := by
    have : ∑ k : Fin m, c u k * (mlSVal a u k - mlSVal a u u) =
        (∑ k : Fin m, c u k * mlSVal a u k) - (∑ k : Fin m, c u k) * mlSVal a u u := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hc_sum_zero u, zero_mul, sub_zero]
  rw [hshift, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), sub_self, mul_zero,
    zero_add]
  have hne : (Finset.univ.erase u).Nonempty := by
    by_cases h0 : u.val = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h => by have hv : (1 : ℕ) = u.val := congrArg Fin.val h; omega, Finset.mem_univ _⟩⟩
    · exact ⟨⟨0, hm_pos⟩, Finset.mem_erase.mpr
        ⟨fun h => by have hv : (0 : ℕ) = u.val := congrArg Fin.val h; omega, Finset.mem_univ _⟩⟩
  rcases hne with ⟨k₀, hk₀⟩
  exact sum_neg_of_nonpos hk₀
    (mul_neg_of_pos_of_neg (hc_off_pos u k₀ (Finset.ne_of_mem_erase hk₀))
      (sub_neg.mpr (mlSVal_diag_gt_off hm_pos hdom (Finset.ne_of_mem_erase hk₀))))
    (fun k hk => (mul_neg_of_pos_of_neg (hc_off_pos u k (Finset.ne_of_mem_erase hk))
      (sub_neg.mpr (mlSVal_diag_gt_off hm_pos hdom (Finset.ne_of_mem_erase hk)))).le)

private lemma mlPopCE_grad_signs_of_coef {m d : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ} {β w : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (c : Fin m → Fin m → ℝ)
    (hc_sum_zero : ∀ u : Fin m, ∑ k : Fin m, c u k = 0)
    (hc_diag_neg : ∀ u : Fin m, c u u < 0)
    (hc_off_pos : ∀ u k : Fin m, k ≠ u → 0 < c u k) :
    ((w / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m, c u k * mlSVal a u k) ≤ 0 ∧
    (0 < w → (w / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m, c u k * mlSVal a u k < 0) ∧
    ((w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
      c u k * mlSValDeriv a ⟨0, by omega⟩ u k) ≤ 0 ∧
    (0 < β → 0 < w → (w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
      c u k * mlSValDeriv a ⟨0, by omega⟩ u k < 0) ∧
    (0 < β → 0 < w → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      (w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
        c u k * mlSValDeriv a ⟨0, by omega⟩ u k <
      (w * β / (m : ℝ)) * ∑ u : Fin m, ∑ k : Fin m,
        c u k * mlSValDeriv a Δ u k) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hB_t : ∀ u, ∑ k : Fin m, c u k * mlSVal a u k < 0 :=
    mlB_term_neg hm hdom hc_sum_zero hc_off_pos
  have hB_s : ∑ u : Fin m, ∑ k : Fin m, c u k * mlSVal a u k < 0 :=
    sum_neg_of_nonpos (Finset.mem_univ ⟨0, hm_pos⟩) (hB_t ⟨0, hm_pos⟩) (fun u _ => (hB_t u).le)
  have hA0_t : ∀ u, ∑ k : Fin m, c u k * mlSValDeriv a ⟨0, hm_pos⟩ u k < 0 :=
    mlA0_term_neg (d := d) (β := β) (w := w) hm hc_diag_neg hc_off_pos
  have hA0_s : ∑ u : Fin m, ∑ k : Fin m, c u k * mlSValDeriv a ⟨0, hm_pos⟩ u k < 0 :=
    sum_neg_of_nonpos (Finset.mem_univ ⟨0, hm_pos⟩) (hA0_t ⟨0, hm_pos⟩) (fun u _ => (hA0_t u).le)
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) hB_s.le,
    fun hwp => mul_neg_of_pos_of_neg (by positivity) hB_s,
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hA0_s.le,
    fun hβp hwp => mul_neg_of_pos_of_neg (by positivity) hA0_s,
    fun hβp hwp Δ hΔ_ne => ?_⟩
  have hdt : ∀ u, ∑ k : Fin m, c u k * (mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k) < 0 :=
    mlAdiff_term_neg hm hdom hc_diag_neg hc_off_pos hΔ_ne
  have hds : ∑ u : Fin m, ∑ k : Fin m,
      c u k * (mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k) < 0 :=
    sum_neg_of_nonpos (Finset.mem_univ ⟨0, hm_pos⟩) (hdt ⟨0, hm_pos⟩) (fun u _ => (hdt u).le)
  have hsub : (w * β / (m : ℝ)) * (∑ u, ∑ k, c u k * mlSValDeriv a ⟨0, hm_pos⟩ u k) -
      (w * β / (m : ℝ)) * (∑ u, ∑ k, c u k * mlSValDeriv a Δ u k) =
      (w * β / (m : ℝ)) * ∑ u, ∑ k,
        c u k * (mlSValDeriv a ⟨0, hm_pos⟩ u k - mlSValDeriv a Δ u k) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  linarith [mul_neg_of_pos_of_neg (by positivity : 0 < w * β / (m : ℝ)) hds]

/-- **M40 Theorem 2a (`mlPopCE_grad_signs_and_lag1_dominance`)**:
For ALL `m ≥ 2`, `d > m`, lag profile `a` with `∀ Δ, a Δ ≤ a 0`, and `β, w ≥ 0`:
1. `mlGradW < 0` unconditionally (even at `β = w = 0`!);
2. `mlGradB ≤ 0` (`< 0` for `w > 0`);
3. `mlGradA 0 ≤ 0` (`< 0` for `β > 0, w > 0`);
4. **Lag-1 dominance gap growth**: `∀ Δ ≠ 0, mlGradA 0 < mlGradA Δ` whenever `β > 0, w > 0`! -/
theorem mlPopCE_grad_signs_and_lag1_dominance {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {a : Fin m → ℝ} {β w : ℝ}
    (hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, by omega⟩) (hβ : 0 ≤ β) (hw : 0 ≤ w) :
    mlGradW m d a β w < 0 ∧
    mlGradB m d a β w ≤ 0 ∧
    (0 < w → mlGradB m d a β w < 0) ∧
    mlGradA m d a β w ⟨0, by omega⟩ ≤ 0 ∧
    (0 < β → 0 < w → mlGradA m d a β w ⟨0, by omega⟩ < 0) ∧
    (0 < β → 0 < w → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      mlGradA m d a β w ⟨0, by omega⟩ < mlGradA m d a β w Δ) := by
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hΔp : ∀ u, 0 < mlDelta m d a β w u := fun u => (mlDelta_lower_and_pos hm_pos hmd hdom hβ u).2
  have hgW : mlGradW m d a β w < 0 := by
    unfold mlGradW
    have hs : ∑ u : Fin m, (-mlDelta m d a β w u) < 0 :=
      sum_neg_of_nonpos (Finset.mem_univ ⟨0, hm_pos⟩) (neg_neg_of_pos (hΔp ⟨0, hm_pos⟩))
        (fun u _ => (neg_neg_of_pos (hΔp u)).le)
    exact mul_neg_of_pos_of_neg (by positivity) hs
  have hcore := mlPopCE_grad_signs_of_coef (d := d) hm hdom hβ hw (mlCoef m d a β w)
    (fun u => mlCoef_sum_zero hm_pos a β w u)
    (fun u => by
      unfold mlCoef; simp only [↓reduceIte]
      exact mul_neg_of_pos_of_neg (mlAttn2_pos hm_pos a β u u)
        (ml_dLds_diag_neg_any hm hmd hdom hβ u))
    (fun u k hk => by
      unfold mlCoef; simp only [hk, ↓reduceIte]
      exact mul_pos (mlAttn2_pos hm_pos a β u k)
        (by linarith [mlOutQ_pos hm_pos hmd a β w u k, hΔp u]))
  refine ⟨hgW, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mlGradB_eq_mlCoef]; exact hcore.1
  · intro hwp; rw [mlGradB_eq_mlCoef]; exact hcore.2.1 hwp
  · rw [mlGradA_eq_mlCoef]; exact hcore.2.2.1
  · intro hβp hwp; rw [mlGradA_eq_mlCoef]; exact hcore.2.2.2.1 hβp hwp
  · intro hβp hwp Δ hΔ_ne
    rw [mlGradA_eq_mlCoef, mlGradA_eq_mlCoef]
    exact hcore.2.2.2.2 hβp hwp Δ hΔ_ne

private lemma exp_le_quad_unit {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound (x := x) (n := 2) (by rwa [abs_of_nonneg h0]) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one,
    abs_of_nonneg h0, Nat.factorial_two, Nat.cast_ofNat] at hb
  have hlt := (abs_sub_le_iff.mp hb).1
  have hcoef : x ^ 2 * ((2 : ℕ).succ / (2 * 2)) ≤ x ^ 2 := by
    have : ((2 : ℕ).succ : ℝ) / (2 * 2) = 3 / 4 := by norm_num
    rw [this]; nlinarith [sq_nonneg x]
  linarith

private lemma exp_ge_quad_nonneg {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg h0 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, div_one] at this
  exact this

set_option maxHeartbeats 1200000 in
/-- **M40 Theorem 2b (`mlGradA_distractor_negative_counterexample`)**:
Sharp counterexample refuting naive monotone distractor suppression (`∀ Δ ≥ 1, ∂L/∂a_Δ > 0`)!
At `m = 3, d = 4, a = ![0, Real.log 10, 0], β = 2, w = 4` (lag 2 dominates lag 1),
**`mlGradA 3 4 a 2 4 2 < 0`** strictly (increasing distractor lag 3 helps reduce lag-2
contamination at `u = 1` more than it hurts `u = 0` and `u = 2`). -/
theorem mlGradA_distractor_negative_counterexample :
    let a : Fin 3 → ℝ := ![0, Real.log 10, 0]
    mlGradA 3 4 a 2 4 ⟨2, by omega⟩ < 0 := by
  intro a
  have he_lo : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lo' : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2_lo : (7.38 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have he2_hi : Real.exp 2 ≤ 7.4 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexp10 : Real.exp (Real.log 10) = 10 := Real.exp_log (by norm_num)
  have hs_k2 : ∀ u : Fin 3, mlAttn1 a ⟨2, by omega⟩ ⟨u.val, by dsimp only; omega⟩ =
      match u.val with | 0 => 1 / 12 | 1 => 5 / 6 | _ => 1 / 12 := fun u => by
    unfold mlAttn1
    have hZ : ∑ t : Fin 3, Real.exp (a ⟨2 - t.val, by omega⟩) = 12 := by
      rw [Fin.sum_univ_three]; dsimp only [a]; norm_num [hexp10]
    rw [hZ]; fin_cases u <;> dsimp only [a] <;> norm_num [hexp10]
  have hs_k1 : ∀ u : Fin 2, mlAttn1 a ⟨1, by omega⟩ u =
      match u.val with | 0 => 10 / 11 | _ => 1 / 11 := fun u => by
    unfold mlAttn1
    have hZ : ∑ t : Fin 2, Real.exp (a ⟨1 - t.val, by omega⟩) = 11 := by
      rw [Fin.sum_univ_two]; dsimp only [a]; norm_num [hexp10]
    rw [hZ]; fin_cases u <;> dsimp only [a] <;> norm_num [hexp10]
  have hs_00 : mlSVal a ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    unfold mlSVal mlAttn1; norm_num
  have hs_01 : mlSVal a ⟨0, by omega⟩ ⟨1, by omega⟩ = 10 / 11 := by
    unfold mlSVal; simp only [Nat.zero_le, ↓reduceDIte]; exact hs_k1 ⟨0, by omega⟩
  have hs_02 : mlSVal a ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 / 12 := by
    unfold mlSVal; simp only [Nat.zero_le, ↓reduceDIte]; exact hs_k2 ⟨0, by omega⟩
  have hs_10 : mlSVal a ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by unfold mlSVal; norm_num
  have hs_11 : mlSVal a ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 / 11 := by
    unfold mlSVal; simp only [le_refl, ↓reduceDIte]; exact hs_k1 ⟨1, by omega⟩
  have hs_12 : mlSVal a ⟨1, by omega⟩ ⟨2, by omega⟩ = 5 / 6 := by
    unfold mlSVal; simp only [show (1 : ℕ) ≤ 2 by omega, ↓reduceDIte]; exact hs_k2 ⟨1, by omega⟩
  have hs_20 : mlSVal a ⟨2, by omega⟩ ⟨0, by omega⟩ = 0 := by unfold mlSVal; norm_num
  have hs_21 : mlSVal a ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by unfold mlSVal; norm_num
  have hs_22 : mlSVal a ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 / 12 := by
    unfold mlSVal; simp only [le_refl, ↓reduceDIte]; exact hs_k2 ⟨2, by omega⟩
  have hsd : ∀ u k : Fin 3, mlSValDeriv a ⟨2, by omega⟩ u k =
      if k = ⟨2, by omega⟩ then
        match u.val with | 0 => 11 / 144 | 1 => -10 / 144 | _ => -1 / 144
      else 0 := fun u k => by
    unfold mlSValDeriv
    fin_cases k <;> fin_cases u <;> simp only [Fin.mk_eq_mk] <;>
      try (norm_num; done)
    · have := hs_k2 ⟨0, by omega⟩; simp at this ⊢; rw [this]; norm_num
    · have h1 := hs_k2 ⟨1, by omega⟩; have h0 := hs_k2 ⟨0, by omega⟩
      simp at h1 h0 ⊢; rw [h1, h0]; norm_num
    · have h2 := hs_k2 ⟨2, by omega⟩; have h0 := hs_k2 ⟨0, by omega⟩
      simp at h2 h0 ⊢; rw [h2, h0]; norm_num
  -- Bound the three query contributions `t u = p2(u, 2) * ((q2(u) - δ_{u,2}) + Δ_u)`
  have he_sixth_hi : Real.exp (1 / 6) ≤ 6 / 5 := by
    have := exp_le_quad_unit (x := 1 / 6) (by norm_num) (by norm_num); linarith
  have he_2_11_hi : Real.exp (2 / 11) ≤ 122 / 100 := by
    have := exp_le_quad_unit (x := 2 / 11) (by norm_num) (by norm_num); linarith
  have he_20_11_lo : (4.9 : ℝ) ≤ Real.exp (20 / 11) := by
    have hsplit : Real.exp (20 / 11) = Real.exp 1 * Real.exp (9 / 11) := by
      rw [← Real.exp_add]; norm_num
    have h1 := Real.add_one_le_exp (9 / 11 : ℝ)
    nlinarith
  have he_5_3_lo : (5.1 : ℝ) ≤ Real.exp (5 / 3) := by
    have hsplit : Real.exp (5 / 3) = Real.exp 1 * Real.exp (2 / 3) := by
      rw [← Real.exp_add]; norm_num
    have h1 := exp_ge_quad_nonneg (x := 2 / 3) (by norm_num)
    nlinarith
  -- u = 0: p2(0, 2) ≤ 1/11 and q2(0, 2) + Δ_0 ≤ 1
  have hu0_bd : mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ *
      ((mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ - 0) +
        mlDelta 3 4 a 2 4 ⟨0, by omega⟩) ≤ 1 / 11 := by
    have hZ0 : (13.2 : ℝ) ≤ ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨0, by omega⟩ j) := by
      rw [Fin.sum_univ_three]
      change (13.2 : ℝ) ≤ Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨0, by omega⟩) +
        Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨1, by omega⟩) +
        Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨2, by omega⟩)
      rw [hs_00, hs_01, hs_02]
      have : (1 : ℝ) ≤ Real.exp (2 * (1 / 12)) := Real.one_le_exp (by norm_num)
      have h20 : (4.9 : ℝ) ≤ Real.exp (2 * (10 / 11)) := by
        simpa [show (2 : ℝ) * (10 / 11) = 20 / 11 by norm_num] using he_20_11_lo
      linarith [show (2 : ℝ) * 1 = 2 by norm_num]
    have hp02 : mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ ≤ 1 / 11 := by
      unfold mlAttn2; rw [hs_02, show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num]
      calc Real.exp (1 / 6) / ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨0, by omega⟩ j)
          ≤ (6 / 5) / 13.2 := div_le_div₀ (by norm_num) he_sixth_hi (by norm_num) hZ0
        _ = 1 / 11 := by norm_num
    have hp00_le : mlAttn2 a 2 ⟨0, by omega⟩ ⟨0, by omega⟩ ≤ 3 / 5 := by
      unfold mlAttn2; rw [hs_00, show (2 : ℝ) * 1 = 2 by norm_num]
      have hZ0' : Real.exp 2 + 5.9 ≤ ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨0, by omega⟩ j) := by
        rw [Fin.sum_univ_three]
        change _ ≤ Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨0, by omega⟩) +
          Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨1, by omega⟩) +
          Real.exp (2 * mlSVal a ⟨0, by omega⟩ ⟨2, by omega⟩)
        rw [hs_00, hs_01, hs_02]
        have : (1 : ℝ) ≤ Real.exp (2 * (1 / 12)) := Real.one_le_exp (by norm_num)
        have h20 : (4.9 : ℝ) ≤ Real.exp (2 * (10 / 11)) := by
          simpa [show (2 : ℝ) * (10 / 11) = 20 / 11 by norm_num] using he_20_11_lo
        linarith
      rw [div_le_iff₀ (lt_of_lt_of_le (by linarith [he2_lo]) hZ0')]
      nlinarith [he2_hi]
    have hq02_le : mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ ≤ 2 / 5 := by
      unfold mlOutQ mlOutZ
      have hp02_le : 4 * mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ ≤ 4 / 11 := by linarith
      have he_num : Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩) ≤ 3 / 2 := by
        have h1 := Real.exp_le_exp.mpr hp02_le
        have h2 := exp_le_quad_unit (x := 4 / 11) (by norm_num) (by norm_num)
        linarith
      have hden_ge : (4 : ℝ) ≤ ((4 : ℝ) - 3) +
          ∑ k : Fin 3, Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ k) := by
        rw [Fin.sum_univ_three]
        have h0 : (1 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ 0) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ _).le)
        have h1 : (1 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ 1) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ _).le)
        have h2 : (1 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ 2) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ _).le)
        linarith
      calc Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩) /
              (((4 : ℝ) - 3) + ∑ k : Fin 3, Real.exp (4 * mlAttn2 a 2 ⟨0, by omega⟩ k))
          ≤ (3 / 2) / 4 := div_le_div₀ (by norm_num) he_num (by norm_num) hden_ge
        _ ≤ 2 / 5 := by norm_num
    have hΔ0_le : mlDelta 3 4 a 2 4 ⟨0, by omega⟩ ≤ 3 / 5 := by
      unfold mlDelta
      have hnn : 0 ≤ ∑ k : Fin 3, mlAttn2 a 2 ⟨0, by omega⟩ k *
          mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ k).le
          (mlOutQ_pos (by norm_num : 0 < 3) (by norm_num : 3 < 4) a 2 4 _ k).le
      linarith
    have hfac_nn : 0 ≤ mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ +
        mlDelta 3 4 a 2 4 ⟨0, by omega⟩ := by
      have hq := (mlOutQ_pos (by norm_num : 0 < 3) (by norm_num : 3 < 4) a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩).le
      have hΔ : 0 ≤ mlDelta 3 4 a 2 4 ⟨0, by omega⟩ := by
        unfold mlDelta
        have hsum_le : ∑ k : Fin 3, mlAttn2 a 2 ⟨0, by omega⟩ k *
              mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ k ≤
            mlAttn2 a 2 ⟨0, by omega⟩ ⟨0, by omega⟩ *
              ∑ k : Fin 3, mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ k := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right ?_ (mlOutQ_pos (by norm_num : 0 < 3) (by norm_num : 3 < 4) a 2 4 _ k).le
          unfold mlAttn2
          have hZp : 0 < ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨0, by omega⟩ j) :=
            Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZp.le
          fin_cases k
          · exact le_rfl
          · rw [hs_00, hs_01]; norm_num
          · rw [hs_00, hs_02]; norm_num
        have hqs := mlOutQ_sum_eq (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 ⟨0, by omega⟩
        have hqoff := (mlOutQOff_pos (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 ⟨0, by omega⟩).le
        have hqsum_le : ∑ k : Fin 3, mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ k ≤ 1 := by
          rw [hqs]; norm_num; exact hqoff
        have hmul_le := mul_le_mul_of_nonneg_left hqsum_le
          (mlAttn2_pos (by norm_num : 0 < 3) a 2 ⟨0, by omega⟩ ⟨0, by omega⟩).le
        linarith
      linarith
    have hmul : mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ *
        (mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ + mlDelta 3 4 a 2 4 ⟨0, by omega⟩) ≤
        (1 / 11) * 1 :=
      mul_le_mul hp02 (by linarith) hfac_nn (by norm_num)
    linarith
  -- u = 2: -1 * t 2 ≤ 2/5
  have hu2_bd : -(mlAttn2 a 2 ⟨2, by omega⟩ ⟨2, by omega⟩ *
      ((mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ ⟨2, by omega⟩ - 1) +
        mlDelta 3 4 a 2 4 ⟨2, by omega⟩)) ≤ 2 / 5 := by
    have hp22 : mlAttn2 a 2 ⟨2, by omega⟩ ⟨2, by omega⟩ ≤ 2 / 5 := by
      unfold mlAttn2
      have hZ2 : (3 : ℝ) ≤ ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨2, by omega⟩ j) := by
        rw [Fin.sum_univ_three]
        change _ ≤ Real.exp (2 * mlSVal a ⟨2, by omega⟩ ⟨0, by omega⟩) +
          Real.exp (2 * mlSVal a ⟨2, by omega⟩ ⟨1, by omega⟩) +
          Real.exp (2 * mlSVal a ⟨2, by omega⟩ ⟨2, by omega⟩)
        rw [hs_20, hs_21, hs_22]
        have h1 : (1 : ℝ) ≤ Real.exp (2 * (1 / 12)) := Real.one_le_exp (by norm_num)
        rw [mul_zero, Real.exp_zero]; linarith
      rw [hs_22, show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num]
      calc Real.exp (1 / 6) / ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨2, by omega⟩ j)
          ≤ (6 / 5) / 3 := div_le_div₀ (by norm_num) he_sixth_hi (by norm_num) hZ2
        _ = 2 / 5 := by norm_num
    have hΔ2_nn : 0 ≤ mlDelta 3 4 a 2 4 ⟨2, by omega⟩ := by
      unfold mlDelta
      have hsum_le : ∑ k : Fin 3, mlAttn2 a 2 ⟨2, by omega⟩ k *
            mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ k ≤
          mlAttn2 a 2 ⟨2, by omega⟩ ⟨2, by omega⟩ *
            ∑ k : Fin 3, mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ k := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right ?_ (mlOutQ_pos (by norm_num : 0 < 3) (by norm_num : 3 < 4) a 2 4 _ k).le
        unfold mlAttn2
        have hZp : 0 < ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨2, by omega⟩ j) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZp.le
        fin_cases k
        · rw [hs_20, hs_22]; norm_num
        · rw [hs_21, hs_22]; norm_num
        · exact le_rfl
      have hqs := mlOutQ_sum_eq (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 ⟨2, by omega⟩
      have hqoff := (mlOutQOff_pos (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 ⟨2, by omega⟩).le
      have hqsum_le : ∑ k : Fin 3, mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ k ≤ 1 := by
        rw [hqs]; norm_num; exact hqoff
      have hmul_le := mul_le_mul_of_nonneg_left hqsum_le
        (mlAttn2_pos (by norm_num : 0 < 3) a 2 ⟨2, by omega⟩ ⟨2, by omega⟩).le
      linarith
    have hq22 := (mlOutQ_pos (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 ⟨2, by omega⟩ ⟨2, by omega⟩).le
    have hp22_nn := (mlAttn2_pos (by norm_num : 0 < 3) a 2 ⟨2, by omega⟩ ⟨2, by omega⟩).le
    have hneg_bd : -((mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ ⟨2, by omega⟩ - 1) +
        mlDelta 3 4 a 2 4 ⟨2, by omega⟩) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg_bd hp22_nn
    linarith
  -- u = 1: p2(1, 2) ≥ 66/100 and q2(1, 2) + Δ_1 ≥ 23/100, so p2*(q2+Δ1) > 3/20!
  have hu1_bd : (3 / 20 : ℝ) < mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ *
      ((mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ - 0) +
        mlDelta 3 4 a 2 4 ⟨1, by omega⟩) := by
    have he_2_3_hi : Real.exp (2 / 3) ≤ 1.95 := by
      by_contra hgt; push_neg at hgt
      have hcb : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (1.95 : ℝ) ^ 2 ≤ Real.exp (2 / 3) ^ 2 := by nlinarith
      have hcube : (1.95 : ℝ) ^ 3 < Real.exp (2 / 3) ^ 3 := by nlinarith
      linarith [he2_hi]
    have he_5_3_hi : Real.exp (5 / 3) ≤ 5.4 := by
      have hsplit : Real.exp (5 / 3) = Real.exp 1 * Real.exp (2 / 3) := by
        rw [← Real.exp_add]; norm_num
      have hpos := (Real.exp_pos (2 / 3)).le
      nlinarith [he_hi, he_2_3_hi]
    have hZ1_eq : ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨1, by omega⟩ j) =
        1 + Real.exp (2 / 11) + Real.exp (5 / 3) := by
      rw [Fin.sum_univ_three]
      change Real.exp (2 * mlSVal a ⟨1, by omega⟩ ⟨0, by omega⟩) +
        Real.exp (2 * mlSVal a ⟨1, by omega⟩ ⟨1, by omega⟩) +
        Real.exp (2 * mlSVal a ⟨1, by omega⟩ ⟨2, by omega⟩) = _
      rw [hs_10, hs_11, hs_12]
      norm_num
    have hZ1_lo : (7.1 : ℝ) ≤ ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨1, by omega⟩ j) := by
      rw [hZ1_eq]; linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 / 11 by norm_num), he_5_3_lo]
    have hZ1_hi : ∑ j : Fin 3, Real.exp (2 * mlSVal a ⟨1, by omega⟩ j) ≤ 7.62 := by
      rw [hZ1_eq]; linarith [he_2_11_hi, he_5_3_hi]
    have hp12_lo : (66 / 100 : ℝ) ≤ mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      unfold mlAttn2; rw [hs_12, show (2 : ℝ) * (5 / 6) = 5 / 3 by norm_num]
      exact (div_le_div_iff₀ (by norm_num) (lt_of_lt_of_le (by norm_num) hZ1_lo)).mpr
        (by nlinarith [he_5_3_lo, hZ1_hi])
    have hp10_hi : mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≤ 1 / 7 := by
      unfold mlAttn2; rw [hs_10, mul_zero, Real.exp_zero]
      exact (div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) hZ1_lo) (by norm_num)).mpr (by linarith)
    have hp10_lo : (13 / 100 : ℝ) ≤ mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ := by
      unfold mlAttn2; rw [hs_10, mul_zero, Real.exp_zero]
      exact (div_le_div_iff₀ (by norm_num) (lt_of_lt_of_le (by norm_num) hZ1_lo)).mpr (by linarith)
    have hp11_hi : mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ ≤ 18 / 100 := by
      unfold mlAttn2; rw [hs_11, show (2 : ℝ) * (1 / 11) = 2 / 11 by norm_num]
      exact (div_le_div_iff₀ (lt_of_lt_of_le (by norm_num) hZ1_lo) (by norm_num)).mpr
        (by linarith [he_2_11_hi, hZ1_lo])
    have hp11_lo : (13 / 100 : ℝ) ≤ mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ := by
      unfold mlAttn2; rw [hs_11, show (2 : ℝ) * (1 / 11) = 2 / 11 by norm_num]
      exact (div_le_div_iff₀ (by norm_num) (lt_of_lt_of_le (by norm_num) hZ1_lo)).mpr
        (by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 / 11 by norm_num), hZ1_hi])
    have he4p2_lo : (13.5 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩) := by
      have h1 : Real.exp 2 * Real.exp (64 / 100) ≤
          Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h2 := exp_ge_quad_nonneg (x := 64 / 100) (by norm_num)
      have hprod : (13.5 : ℝ) ≤ Real.exp 2 * (1 + 64 / 100 + (64 / 100) ^ 2 / 2) := by
        nlinarith [he2_lo]
      have hstep := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 2).le
      linarith
    have he4p0_hi : Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩) ≤ 2 := by
      have h1 := Real.exp_le_exp.mpr (show 4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ ≤ 4 / 7 by linarith)
      have h2 := exp_le_quad_unit (x := 4 / 7) (by norm_num) (by norm_num)
      linarith
    have he4p1_hi : Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩) ≤ 2.3 := by
      have h1 := Real.exp_le_exp.mpr (show 4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ ≤ 72 / 100 by linarith)
      have h2 := exp_le_quad_unit (x := 72 / 100) (by norm_num) (by norm_num)
      linarith
    have hZout_lo : Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩) + 3 ≤
        mlOutZ 3 4 a 2 4 ⟨1, by omega⟩ := by
      unfold mlOutZ; rw [Fin.sum_univ_three]
      change _ ≤ ((4 : ℝ) - 3) +
        (Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩) +
         Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩) +
         Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩))
      have h0 : (1 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ _).le)
      have h1 : (1 : ℝ) ≤ Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩) :=
        Real.one_le_exp (mul_nonneg (by norm_num) (mlAttn2_pos (by norm_num : 0 < 3) a 2 _ _).le)
      linarith
    have hZout_hi : mlOutZ 3 4 a 2 4 ⟨1, by omega⟩ ≤
        Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩) + 5.3 := by
      unfold mlOutZ; rw [Fin.sum_univ_three]
      change ((4 : ℝ) - 3) + (Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩) + Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩) + Real.exp (4 * mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩)) ≤ _
      linarith
    have hZout_p : 0 < mlOutZ 3 4 a 2 4 ⟨1, by omega⟩ :=
      mlOutZ_pos (m := 3) (d := 4) (by norm_num) (by norm_num) a 2 4 _
    have hq2_lo : (7 / 10 : ℝ) ≤ mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ := by
      unfold mlOutQ
      exact (div_le_div_iff₀ (by norm_num) hZout_p).mpr (by linarith [he4p2_lo, hZout_hi])
    have hq0_hi : mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩ ≤ 1 / 8 := by
      unfold mlOutQ
      exact (div_le_div_iff₀ hZout_p (by norm_num)).mpr (by linarith [he4p0_hi, he4p2_lo, hZout_lo])
    have hq1_hi : mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩ ≤ 1 / 7 := by
      unfold mlOutQ
      exact (div_le_div_iff₀ hZout_p (by norm_num)).mpr (by linarith [he4p1_hi, he4p2_lo, hZout_lo])
    have hfac_lo : (23 / 100 : ℝ) ≤
        mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ + mlDelta 3 4 a 2 4 ⟨1, by omega⟩ := by
      unfold mlDelta
      have hps : mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ +
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ +
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 := by
        simpa [Fin.sum_univ_three] using mlAttn2_sum_one (by norm_num : 0 < 3) a 2 ⟨1, by omega⟩
      have hsum_q : ∑ k : Fin 3, mlAttn2 a 2 ⟨1, by omega⟩ k *
            mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ k =
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩ +
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩ +
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ :=
        Fin.sum_univ_three _
      rw [hsum_q]
      have hrew : mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ +
          (mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ -
            (mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩ +
             mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩ +
             mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩)) =
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ *
            (mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ -
              mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩) +
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ *
            (1 + mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ -
              mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩) := by
        have h1mp : 1 - mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ =
            mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ + mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ := by
          linarith [hps]
        calc _ = (1 - mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩) *
                  mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ +
                mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ -
                mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩ -
                mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ * mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩ := by ring
          _ = _ := by rw [h1mp]; ring
      rw [hrew]
      have ht0 : (13 / 100 : ℝ) * (7 / 10 - 1 / 8) ≤
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨0, by omega⟩ *
            (mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ -
              mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨0, by omega⟩) :=
        mul_le_mul hp10_lo (by linarith) (by norm_num) (by linarith)
      have ht1 : (13 / 100 : ℝ) * (1 + 7 / 10 - 1 / 7) ≤
          mlAttn2 a 2 ⟨1, by omega⟩ ⟨1, by omega⟩ *
            (1 + mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ -
              mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨1, by omega⟩) :=
        mul_le_mul hp11_lo (by linarith) (by norm_num) (by linarith)
      linarith
    have hprod := mul_le_mul hp12_lo hfac_lo (by norm_num) (by linarith)
    linarith
  -- Assemble `mlGradA 3 4 a 2 4 2`
  unfold mlGradA
  have hsum_eq : ∑ u : Fin 3, ∑ k : Fin 3,
      mlAttn2 a 2 u k * ((mlOutQ 3 4 a 2 4 u k - if k = u then 1 else 0) +
        mlDelta 3 4 a 2 4 u) * mlSValDeriv a ⟨2, by omega⟩ u k =
      (11 / 144 : ℝ) * (mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ - 0) + mlDelta 3 4 a 2 4 ⟨0, by omega⟩)) -
      (10 / 144 : ℝ) * (mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ - 0) + mlDelta 3 4 a 2 4 ⟨1, by omega⟩)) -
      (1 / 144 : ℝ) * (mlAttn2 a 2 ⟨2, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ ⟨2, by omega⟩ - 1) + mlDelta 3 4 a 2 4 ⟨2, by omega⟩)) := by
    rw [Fin.sum_univ_three]
    have hrow : ∀ u : Fin 3, ∑ k : Fin 3,
        mlAttn2 a 2 u k * ((mlOutQ 3 4 a 2 4 u k - if k = u then 1 else 0) +
          mlDelta 3 4 a 2 4 u) * mlSValDeriv a ⟨2, by omega⟩ u k =
        mlAttn2 a 2 u ⟨2, by omega⟩ *
          ((mlOutQ 3 4 a 2 4 u ⟨2, by omega⟩ - if (⟨2, by omega⟩ : Fin 3) = u then 1 else 0) +
            mlDelta 3 4 a 2 4 u) *
          (match u.val with | 0 => 11 / 144 | 1 => -10 / 144 | _ => -1 / 144) := fun u => by
      rw [Finset.sum_eq_single ⟨2, by omega⟩]
      · rw [hsd u ⟨2, by omega⟩, if_pos rfl]
      · intro k _ hk; rw [hsd u k, if_neg hk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow 0, hrow 1, hrow 2]
    change mlAttn2 a 2 ⟨0, _⟩ ⟨2, _⟩ * ((mlOutQ 3 4 a 2 4 ⟨0, _⟩ ⟨2, _⟩ - 0) + mlDelta 3 4 a 2 4 ⟨0, _⟩) * (11 / 144) + mlAttn2 a 2 ⟨1, _⟩ ⟨2, _⟩ * ((mlOutQ 3 4 a 2 4 ⟨1, _⟩ ⟨2, _⟩ - 0) + mlDelta 3 4 a 2 4 ⟨1, _⟩) * (-10 / 144) + mlAttn2 a 2 ⟨2, _⟩ ⟨2, _⟩ * ((mlOutQ 3 4 a 2 4 ⟨2, _⟩ ⟨2, _⟩ - 1) + mlDelta 3 4 a 2 4 ⟨2, _⟩) * (-1 / 144) = _
    ring
  rw [hsum_eq]
  have hneg_sum : (11 / 144 : ℝ) * (mlAttn2 a 2 ⟨0, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨0, by omega⟩ ⟨2, by omega⟩ - 0) + mlDelta 3 4 a 2 4 ⟨0, by omega⟩)) -
      (10 / 144 : ℝ) * (mlAttn2 a 2 ⟨1, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨1, by omega⟩ ⟨2, by omega⟩ - 0) + mlDelta 3 4 a 2 4 ⟨1, by omega⟩)) -
      (1 / 144 : ℝ) * (mlAttn2 a 2 ⟨2, by omega⟩ ⟨2, by omega⟩ *
        ((mlOutQ 3 4 a 2 4 ⟨2, by omega⟩ ⟨2, by omega⟩ - 1) + mlDelta 3 4 a 2 4 ⟨2, by omega⟩)) < 0 := by
    linarith [hu0_bd, hu1_bd, hu2_bd]
  exact mul_neg_of_pos_of_neg (by norm_num) hneg_sum

/-! ## Section 3: Factored `(Q₂, K₂, W_O, W_V)` `C01` Balance, Zero-Init Saddle & Asymmetric Escape -/

/-- **M40 Theorem 3a (`factored_ind_imbalance_const`)**: Direct cross-pillar application of
`C01MatrixFactorization.imbalance_const_of_horizFlow_open`: for ANY factored attention/value-output
parameterization `(W₁B, W₂B)` (`B = W₂B W₁B`) and `(W₁W, W₂W)` (`W = W₂W W₁W`) of arbitrary
rectangular inner ranks `(r_B, r_W)` under continuous-time gradient flow on any open preconnected
interval `s ⊆ ℝ` (with arbitrary time-varying loss gradients `U_B, U_W`), BOTH `C01` imbalance
matrices are identically conserved! -/
theorem factored_ind_imbalance_const
    {d rB rW : Type*} [Fintype d] [Fintype rB] [Fintype rW]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁B : ℝ → Matrix rB d ℝ) (W₂B : ℝ → Matrix d rB ℝ) (UB : ℝ → Matrix d d ℝ)
    (W₁W : ℝ → Matrix rW d ℝ) (W₂W : ℝ → Matrix d rW ℝ) (UW : ℝ → Matrix d d ℝ)
    (h1B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁B τ i j) (horizStep1 (W₂B t) (UB t) i j) t)
    (h2B : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂B τ i j) (horizStep2 (W₁B t) (UB t) i j) t)
    (h1W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁W τ i j) (horizStep1 (W₂W t) (UW t) i j) t)
    (h2W : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂W τ i j) (horizStep2 (W₁W t) (UW t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (W₁B t₁) (W₂B t₁) = imbalance (W₁B t₂) (W₂B t₂) ∧
    imbalance (W₁W t₁) (W₂W t₁) = imbalance (W₁W t₂) (W₂W t₂) :=
  ⟨imbalance_const_of_horizFlow_open hs hs' W₁B W₂B UB h1B h2B ht₁ ht₂,
   imbalance_const_of_horizFlow_open hs hs' W₁W W₂W UW h1W h2W ht₁ ht₂⟩

/-- Coupled multi-lag rank-1 factored GD state `(a, q, k, u, v)` (`β = q * k`, `w = u * v`). -/
noncomputable def factIndGD (m d : ℕ) (η : ℝ) (q₀ k₀ u₀ v₀ : ℝ) :
    ℕ → (Fin m → ℝ) × ℝ × ℝ × ℝ × ℝ
  | 0 => (fun _ => 0, q₀, k₀, u₀, v₀)
  | t + 1 =>
    let (a, q, k, u, v) := factIndGD m d η q₀ k₀ u₀ v₀ t
    let β := q * k
    let w := u * v
    let ga := fun Δ => mlGradA m d a β w Δ
    let gb := mlGradB m d a β w
    let gw := mlGradW m d a β w
    (fun Δ => a Δ - η * ga Δ, q - η * (k * gb), k - η * (q * gb),
      u - η * (v * gw), v - η * (u * gw))

/-- **M40 Theorem 3b (`factored_zero_init_saddle`)**: Exact zero-init saddle! Unlike `M38`'s
unfactored `(α, B, W)` GD (which escapes `(0, 0, 0)` in 1 step), factored GD initialized at
`(a = 0, q = 0, k = 0, u = 0, v = 0)` remains frozen at `(0, 0, 0, 0, 0)` with loss `log d`
for ALL `t : ℕ` and ALL `η : ℝ`! -/
theorem factored_zero_init_saddle {m d : ℕ} (hm : 0 < m) (hmd : m < d) (η : ℝ) :
    ∀ t : ℕ,
      factIndGD m d η 0 0 0 0 t = (fun _ => 0, 0, 0, 0, 0) ∧
      mlPopCE m d (factIndGD m d η 0 0 0 0 t).1 0 0 = Real.log (d : ℝ) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hloss : mlPopCE m d (fun _ => 0) 0 0 = Real.log (d : ℝ) := by
    unfold mlPopCE mlLossAt mlOutZ mlAttn2
    have hsum_e : ∀ u : Fin m, ∑ k : Fin m, Real.exp (0 : ℝ) = (m : ℝ) := fun _ => by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h0 : ∀ u : Fin m, Real.log (((d : ℝ) - (m : ℝ)) + ∑ k : Fin m, Real.exp (0 * (Real.exp (0 * mlSVal (fun _ => 0) u k) / ∑ j : Fin m, Real.exp (0 * mlSVal (fun _ => 0) u j)))) - 0 * (Real.exp (0 * mlSVal (fun _ => 0) u u) / ∑ j : Fin m, Real.exp (0 * mlSVal (fun _ => 0) u j)) = Real.log (d : ℝ) := fun u => by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_zero]
      congr 1; ring
    simp_rw [h0]
    have hdm : ((d : ℝ) - (m : ℝ)) + (m : ℝ) = (d : ℝ) := by ring
    simp [hdm, Finset.sum_const, nsmul_eq_mul]; field_simp [hm_r.ne']
  have hstate : ∀ t : ℕ, factIndGD m d η 0 0 0 0 t = (fun _ => 0, 0, 0, 0, 0) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [factIndGD, ih, mul_zero, zero_mul, sub_zero, mlGradA, zero_div]
  intro t
  exact ⟨hstate t, by rw [hstate t]; exact hloss⟩

set_option maxHeartbeats 1200000 in
/-- **M40 Theorem 3c (`factored_multiLag_3stage_and_global_conv`)**:
For ALL `m ≥ 2`, `d > m`, ANY fixed step size `η > 0`, and ANY asymmetric rank-1 initialization
`(a = 0, q₀ > 0, k₀ = 0, u₀ > 0, v₀ = 0)`:
1. **Stage 1 (`t = 1`)**: copying factor escapes (`v₁ > 0`, `w₁ > 0`), while `β₁ = 0`, `a₁ = 0`;
2. **Stage 2 (`t = 2`)**: matching factor escapes (`k₂ > 0`, `β₂ > 0`), while `a₂ = 0`, AND
   **exact `100%` Top-1 accuracy** (all `t ≥ 2`: `∀ k ≠ u, p_k < p_u`!);
3. **Stage 3 (`t = 3`)**: lag-1 positional attention breaks symmetry strictly above ALL distractor
   lags (`∀ Δ ≠ 0, a₃ 0 > a₃ Δ`), maintained permanently for all `t ≥ 3`;
4. **Global convergence**: `w_t → +∞` and **`mlPopCE → 0`** (strictly beating `M38`'s `log m`
   1-layer barrier)! -/
theorem factored_multiLag_3stage_and_global_conv {m d : ℕ} (hm : 2 ≤ m) (hmd : m < d)
    {η q₀ u₀ : ℝ} (hη : 0 < η) (hq₀ : 0 < q₀) (hu₀ : 0 < u₀) :
    let tr := factIndGD m d η q₀ 0 u₀ 0
    (0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧ (tr 1).2.1 * (tr 1).2.2.1 = 0 ∧
      (tr 1).1 = fun _ => 0) ∧
    (0 < (tr 2).2.1 * (tr 2).2.2.1 ∧ (tr 2).1 = fun _ => 0) ∧
    (∀ t : ℕ, 3 ≤ t → ∀ Δ : Fin m, Δ ≠ ⟨0, by omega⟩ →
      (tr t).1 Δ < (tr t).1 ⟨0, by omega⟩) ∧
    (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin m, k ≠ u →
      mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
        mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
    Filter.Tendsto (fun t => (tr t).2.2.2.1 * (tr t).2.2.2.2) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun t =>
      mlPopCE m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
      Filter.atTop (nhds 0) := by
  intro tr
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdm_pos : (0 : ℝ) < (d : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hmd; linarith
  -- Invariant: `a 0 ≥ a Δ`, `q ≥ q₀ > 0`, `k ≥ 0`, `u ≥ u₀ > 0`, `v ≥ 0`
  have hinv : ∀ t : ℕ,
      (∀ Δ : Fin m, (tr t).1 Δ ≤ (tr t).1 ⟨0, hm_pos⟩) ∧
      q₀ ≤ (tr t).2.1 ∧ 0 ≤ (tr t).2.2.1 ∧
      u₀ ≤ (tr t).2.2.2.1 ∧ 0 ≤ (tr t).2.2.2.2 := fun t => by
    induction t with
    | zero => exact ⟨fun _ => le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
    | succ t ih =>
      rcases ih with ⟨hdom, hq, hk, hu, hv⟩
      have hβ_nn : 0 ≤ (tr t).2.1 * (tr t).2.2.1 := mul_nonneg (hq₀.le.trans hq) hk
      have hw_nn : 0 ≤ (tr t).2.2.2.1 * (tr t).2.2.2.2 := mul_nonneg (hu₀.le.trans hu) hv
      have hsg := mlPopCE_grad_signs_and_lag1_dominance hm hmd hdom hβ_nn hw_nn
      refine ⟨fun Δ => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hΔ : Δ = ⟨0, hm_pos⟩
        · subst hΔ; exact le_rfl
        · change (tr t).1 Δ - η * mlGradA m d (tr t).1 _ _ Δ ≤
            (tr t).1 ⟨0, hm_pos⟩ - η * mlGradA m d (tr t).1 _ _ ⟨0, hm_pos⟩
          by_cases hβp : 0 < (tr t).2.1 * (tr t).2.2.1
          · by_cases hwp : 0 < (tr t).2.2.2.1 * (tr t).2.2.2.2
            · linarith [hdom Δ, mul_lt_mul_of_pos_left (hsg.2.2.2.2.2 hβp hwp Δ hΔ) hη]
            · have hw0 : (tr t).2.2.2.1 * (tr t).2.2.2.2 = 0 := le_antisymm (not_lt.mp hwp) hw_nn
              have hA0 : ∀ i : Fin m, mlGradA m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
                  ((tr t).2.2.2.1 * (tr t).2.2.2.2) i = 0 := fun i => by
                unfold mlGradA; rw [hw0]; simp
              rw [hA0 Δ, hA0 ⟨0, hm_pos⟩]; linarith [hdom Δ]
          · have hβ0 : (tr t).2.1 * (tr t).2.2.1 = 0 := le_antisymm (not_lt.mp hβp) hβ_nn
            have hA0 : ∀ i : Fin m, mlGradA m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
                ((tr t).2.2.2.1 * (tr t).2.2.2.2) i = 0 := fun i => by
              unfold mlGradA; rw [hβ0]; simp
            rw [hA0 Δ, hA0 ⟨0, hm_pos⟩]; linarith [hdom Δ]
      · change q₀ ≤ (tr t).2.1 - η * ((tr t).2.2.1 * mlGradB m d _ _ _)
        have : (tr t).2.2.1 * mlGradB m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk hsg.2.1
        nlinarith
      · change 0 ≤ (tr t).2.2.1 - η * ((tr t).2.1 * mlGradB m d _ _ _)
        have : (tr t).2.1 * mlGradB m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hq₀.le.trans hq) hsg.2.1
        nlinarith
      · change u₀ ≤ (tr t).2.2.2.1 - η * ((tr t).2.2.2.2 * mlGradW m d _ _ _)
        have : (tr t).2.2.2.2 * mlGradW m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv hsg.1.le
        nlinarith
      · change 0 ≤ (tr t).2.2.2.2 - η * ((tr t).2.2.2.1 * mlGradW m d _ _ _)
        have : (tr t).2.2.2.1 * mlGradW m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hu₀.le.trans hu) hsg.1.le
        nlinarith
  -- Stage 1
  have hst1 : 0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧ (tr 1).2.1 * (tr 1).2.2.1 = 0 ∧
      (tr 1).1 = fun _ => 0 := by
    have hsg0 := mlPopCE_grad_signs_and_lag1_dominance hm hmd (hinv 0).1 le_rfl le_rfl
    have hu1 : (tr 1).2.2.2.1 = u₀ := by simp [tr, factIndGD]
    have hv1 : 0 < (tr 1).2.2.2.2 := by
      have hveq : (tr 1).2.2.2.2 = 0 - η * (u₀ * mlGradW m d (fun _ => 0) 0 0) := by
        simp [tr, factIndGD]
      have hpos : 0 < η * (u₀ * (-mlGradW m d (fun _ => 0) 0 0)) :=
        mul_pos hη (mul_pos hu₀ (neg_pos.mpr hsg0.1))
      rw [hveq]; linarith
    have hq1 : (tr 1).2.1 = q₀ := by simp [tr, factIndGD]
    have hk1 : (tr 1).2.2.1 = 0 := by simp [tr, factIndGD, mlGradB]
    have ha1 : (tr 1).1 = fun _ => 0 := by ext; simp [tr, factIndGD, mlGradA]
    exact ⟨by rw [hu1]; exact mul_pos hu₀ hv1, by rw [hk1, mul_zero], ha1⟩
  -- Stage 2
  have hst2 : 0 < (tr 2).2.1 * (tr 2).2.2.1 ∧ (tr 2).1 = fun _ => 0 := by
    have hsg1 := mlPopCE_grad_signs_and_lag1_dominance (β := (tr 1).2.1 * (tr 1).2.2.1)
      (w := (tr 1).2.2.2.1 * (tr 1).2.2.2.2) hm hmd (hinv 1).1 (by rw [hst1.2.1]) hst1.1.le
    have hgb1 : mlGradB m d (tr 1).1 ((tr 1).2.1 * (tr 1).2.2.1)
        ((tr 1).2.2.2.1 * (tr 1).2.2.2.2) < 0 := hsg1.2.2.1 hst1.1
    have hq2_p : 0 < (tr 2).2.1 := hq₀.trans_le (hinv 2).2.1
    have hk2_p : 0 < (tr 2).2.2.1 := by
      have h2 : (tr 2).2.2.1 = (tr 1).2.2.1 - η * ((tr 1).2.1 * mlGradB m d (tr 1).1
          ((tr 1).2.1 * (tr 1).2.2.1) ((tr 1).2.2.2.1 * (tr 1).2.2.2.2)) := rfl
      have hq1_p : 0 < (tr 1).2.1 := hq₀.trans_le (hinv 1).2.1
      have hpos : 0 < η * ((tr 1).2.1 * (-mlGradB m d (tr 1).1 ((tr 1).2.1 * (tr 1).2.2.1)
          ((tr 1).2.2.2.1 * (tr 1).2.2.2.2))) :=
        mul_pos hη (mul_pos hq1_p (neg_pos.mpr hgb1))
      rw [mul_neg, mul_neg] at hpos
      rw [h2]; linarith [(hinv 1).2.2.1]
    have ha2 : (tr 2).1 = fun _ => 0 := by
      ext Δ; change (tr 1).1 Δ - η * mlGradA m d (tr 1).1 ((tr 1).2.1 * (tr 1).2.2.1) _ Δ = 0
      rw [hst1.2.2, hst1.2.1]; simp [mlGradA]
    exact ⟨mul_pos hq2_p hk2_p, ha2⟩
  -- Monotonicity of `q, k, u, v` (hence `β, w`)
  have hmono_step : ∀ t : ℕ,
      (tr t).2.1 ≤ (tr (t + 1)).2.1 ∧ (tr t).2.2.1 ≤ (tr (t + 1)).2.2.1 ∧
      (tr t).2.2.2.1 ≤ (tr (t + 1)).2.2.2.1 ∧ (tr t).2.2.2.2 ≤ (tr (t + 1)).2.2.2.2 := fun t => by
    rcases hinv t with ⟨hdom, hq, hk, hu, hv⟩
    have hsg := mlPopCE_grad_signs_and_lag1_dominance hm hmd hdom
      (mul_nonneg (hq₀.le.trans hq) hk) (mul_nonneg (hu₀.le.trans hu) hv)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (tr t).2.1 ≤ (tr t).2.1 - η * ((tr t).2.2.1 * mlGradB m d _ _ _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hk hsg.2.1]
    · change (tr t).2.2.1 ≤ (tr t).2.2.1 - η * ((tr t).2.1 * mlGradB m d _ _ _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hq₀.le.trans hq) hsg.2.1]
    · change (tr t).2.2.2.1 ≤ (tr t).2.2.2.1 - η * ((tr t).2.2.2.2 * mlGradW m d _ _ _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hv hsg.1.le]
    · change (tr t).2.2.2.2 ≤ (tr t).2.2.2.2 - η * ((tr t).2.2.2.1 * mlGradW m d _ _ _)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hu₀.le.trans hu) hsg.1.le]
  have hmono_q : Monotone (fun t => (tr t).2.1) := monotone_nat_of_le_succ fun t => (hmono_step t).1
  have hmono_k : Monotone (fun t => (tr t).2.2.1) := monotone_nat_of_le_succ fun t => (hmono_step t).2.1
  have hmono_u : Monotone (fun t => (tr t).2.2.2.1) := monotone_nat_of_le_succ fun t => (hmono_step t).2.2.1
  have hmono_v : Monotone (fun t => (tr t).2.2.2.2) := monotone_nat_of_le_succ fun t => (hmono_step t).2.2.2
  have hmono_β : Monotone (fun t => (tr t).2.1 * (tr t).2.2.1) := fun s t hst =>
    mul_le_mul (hmono_q hst) (hmono_k hst) (hinv s).2.2.1 (hq₀.le.trans (hinv t).2.1)
  have hmono_w : Monotone (fun t => (tr t).2.2.2.1 * (tr t).2.2.2.2) := fun s t hst =>
    mul_le_mul (hmono_u hst) (hmono_v hst) (hinv s).2.2.2.2 (hu₀.le.trans (hinv t).2.2.2.1)
  have hβ_ge2 : ∀ t : ℕ, 2 ≤ t → (tr 2).2.1 * (tr 2).2.2.1 ≤ (tr t).2.1 * (tr t).2.2.1 :=
    fun t ht => hmono_β ht
  have hw_ge1 : ∀ t : ℕ, 1 ≤ t → (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ≤ (tr t).2.2.2.1 * (tr t).2.2.2.2 :=
    fun t ht => hmono_w ht
  -- Stage 3 & permanent strict lag-1 dominance (plus monotone lag-1 margin for all `t ≥ 3`)
  have hst3 : ∀ t : ℕ, 3 ≤ t → ∀ Δ : Fin m, Δ ≠ ⟨0, hm_pos⟩ →
      (tr t).1 Δ < (tr t).1 ⟨0, hm_pos⟩ := fun t ht Δ hΔ => by
    induction t, ht using Nat.le_induction with
    | base =>
      have hsg2 := mlPopCE_grad_signs_and_lag1_dominance hm hmd (hinv 2).1 hst2.1.le
        (hst1.1.le.trans (hw_ge1 2 (by norm_num)))
      have hgap := hsg2.2.2.2.2.2 hst2.1 (lt_of_lt_of_le hst1.1 (hw_ge1 2 (by norm_num))) Δ hΔ
      have h3Δ : (tr 3).1 Δ = (tr 2).1 Δ - η * mlGradA m d (tr 2).1
          ((tr 2).2.1 * (tr 2).2.2.1) ((tr 2).2.2.2.1 * (tr 2).2.2.2.2) Δ := rfl
      have h30 : (tr 3).1 ⟨0, hm_pos⟩ = (tr 2).1 ⟨0, hm_pos⟩ - η * mlGradA m d (tr 2).1
          ((tr 2).2.1 * (tr 2).2.2.1) ((tr 2).2.2.2.1 * (tr 2).2.2.2.2) ⟨0, hm_pos⟩ := rfl
      have h20 : (tr 2).1 Δ = 0 := congrFun hst2.2 Δ
      have h2z : (tr 2).1 ⟨0, hm_pos⟩ = 0 := congrFun hst2.2 ⟨0, hm_pos⟩
      rw [h3Δ, h30, h20, h2z]; linarith [mul_lt_mul_of_pos_left hgap hη]
    | succ t ht ih =>
      have hβp : 0 < (tr t).2.1 * (tr t).2.2.1 := lt_of_lt_of_le hst2.1 (hβ_ge2 t (by omega))
      have hwp : 0 < (tr t).2.2.2.1 * (tr t).2.2.2.2 := lt_of_lt_of_le hst1.1 (hw_ge1 t (by omega))
      have hsg := mlPopCE_grad_signs_and_lag1_dominance hm hmd (hinv t).1 hβp.le hwp.le
      have hgap := hsg.2.2.2.2.2 hβp hwp Δ hΔ
      have hsΔ : (tr (t + 1)).1 Δ = (tr t).1 Δ - η * mlGradA m d (tr t).1
          ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2) Δ := rfl
      have hs0 : (tr (t + 1)).1 ⟨0, hm_pos⟩ = (tr t).1 ⟨0, hm_pos⟩ - η * mlGradA m d (tr t).1
          ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2) ⟨0, hm_pos⟩ := rfl
      rw [hsΔ, hs0]; linarith [ih, mul_lt_mul_of_pos_left hgap hη]
  have hmargin_ge3 : ∀ t : ℕ, 3 ≤ t → ∀ Δ : Fin m, Δ ≠ ⟨0, hm_pos⟩ →
      (tr 3).1 ⟨0, hm_pos⟩ - (tr 3).1 Δ ≤ (tr t).1 ⟨0, hm_pos⟩ - (tr t).1 Δ := fun t ht Δ hΔ => by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have hβp : 0 < (tr t).2.1 * (tr t).2.2.1 := lt_of_lt_of_le hst2.1 (hβ_ge2 t (by omega))
      have hwp : 0 < (tr t).2.2.2.1 * (tr t).2.2.2.2 := lt_of_lt_of_le hst1.1 (hw_ge1 t (by omega))
      have hsg := mlPopCE_grad_signs_and_lag1_dominance hm hmd (hinv t).1 hβp.le hwp.le
      have hgap := hsg.2.2.2.2.2 hβp hwp Δ hΔ
      have hsΔ : (tr (t + 1)).1 Δ = (tr t).1 Δ - η * mlGradA m d (tr t).1
          ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2) Δ := rfl
      have hs0 : (tr (t + 1)).1 ⟨0, hm_pos⟩ = (tr t).1 ⟨0, hm_pos⟩ - η * mlGradA m d (tr t).1
          ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2) ⟨0, hm_pos⟩ := rfl
      rw [hsΔ, hs0]; linarith [ih, mul_lt_mul_of_pos_left hgap hη]
  -- Exact 100% Top-1 for all `t ≥ 2`
  have htop1 : ∀ t : ℕ, 2 ≤ t → ∀ u k : Fin m, k ≠ u →
      mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
        mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u := fun t ht u k hk =>
    mlAttn2_diag_gt hm_pos (hinv t).1 (lt_of_lt_of_le hst2.1 (hβ_ge2 t ht)) hk
  -- Divergence `w_t → +∞`
  have hw_div : Filter.Tendsto (fun t => (tr t).2.2.2.1 * (tr t).2.2.2.2) Filter.atTop Filter.atTop := by
    by_contra hnot
    have hbdd : ∃ W : ℝ, 0 ≤ W ∧ ∀ t : ℕ, (tr t).2.2.2.1 * (tr t).2.2.2.2 ≤ W := by
      rw [Filter.tendsto_atTop_atTop] at hnot; push_neg at hnot
      rcases hnot with ⟨W, hW⟩
      refine ⟨max W 0, le_max_right _ _, fun t => ?_⟩
      by_contra hgt; push_neg at hgt
      rcases hW t with ⟨t', ht'1, ht'2⟩
      linarith [hmono_w ht'1, le_max_left W 0]
    rcases hbdd with ⟨W, hW_nn, hW_le⟩
    set cW : ℝ := ((d : ℝ) - (m : ℝ)) * Real.exp (-W) / ((m : ℝ) * (d : ℝ))
    have hcW_pos : 0 < cW := by dsimp only [cW]; positivity
    have hgrad_le : ∀ t : ℕ, cW ≤
        -mlGradW m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2) := by
      intro t
      have hβ_nn : 0 ≤ (tr t).2.1 * (tr t).2.2.1 :=
        mul_nonneg (hq₀.le.trans (hinv t).2.1) (hinv t).2.2.1
      have hw_nn : 0 ≤ (tr t).2.2.2.1 * (tr t).2.2.2.2 :=
        mul_nonneg (hu₀.le.trans (hinv t).2.2.2.1) (hinv t).2.2.2.2
      have hZ_le : ∀ u : Fin m, mlOutZ m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) u ≤ (d : ℝ) * Real.exp W := fun u => by
        unfold mlOutZ
        have hs_le : ∑ k : Fin m, Real.exp ((tr t).2.2.2.1 * (tr t).2.2.2.2 *
              mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k) ≤ (m : ℝ) * Real.exp W := by
          calc _ ≤ ∑ _k : Fin m, Real.exp W := Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr
                (by nlinarith [hW_le t, mlAttn2_le_one hm_pos (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k, hw_nn])
            _ = (m : ℝ) * Real.exp W := by simp [Finset.sum_const, nsmul_eq_mul]
        have he1 := Real.one_le_exp hW_nn
        have hdm_e : ((d : ℝ) - (m : ℝ)) * 1 ≤ ((d : ℝ) - (m : ℝ)) * Real.exp W :=
          mul_le_mul_of_nonneg_left he1 hdm_pos.le
        linarith
      have hpt : ∀ u : Fin m, cW ≤ mlDelta m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
            ((tr t).2.2.2.1 * (tr t).2.2.2.2) u := fun u => by
        have h1 := (mlDelta_lower_and_pos (w := (tr t).2.2.2.1 * (tr t).2.2.2.2)
          hm_pos hmd (hinv t).1 hβ_nn u).1
        have hp_lo := mlAttn2_diag_ge_inv_m hm_pos (hinv t).1 hβ_nn u
        have hq_lo : Real.exp (-W) / (d : ℝ) ≤
            mlOutQOff m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
              ((tr t).2.2.2.1 * (tr t).2.2.2.2) u := by
          unfold mlOutQOff
          calc Real.exp (-W) / (d : ℝ)
              = 1 / ((d : ℝ) * Real.exp W) := by rw [Real.exp_neg]; field_simp [hd_r.ne']
            _ ≤ 1 / mlOutZ m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
                  ((tr t).2.2.2.1 * (tr t).2.2.2.2) u :=
                div_le_div_of_nonneg_left zero_le_one (mlOutZ_pos hm_pos hmd _ _ _ u) (hZ_le u)
        have hmid : (1 / (m : ℝ)) * ((d : ℝ) - (m : ℝ)) * (Real.exp (-W) / (d : ℝ)) ≤
            mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u * ((d : ℝ) - (m : ℝ)) *
              mlOutQOff m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1)
                ((tr t).2.2.2.1 * (tr t).2.2.2.2) u :=
          mul_le_mul (mul_le_mul_of_nonneg_right hp_lo hdm_pos.le) hq_lo (by positivity)
            (mul_nonneg (mlAttn2_pos hm_pos _ _ u u).le hdm_pos.le)
        have hcW_eq : cW = (1 / (m : ℝ)) * ((d : ℝ) - (m : ℝ)) * (Real.exp (-W) / (d : ℝ)) := by
          dsimp only [cW]; ring
        rw [hcW_eq]
        exact hmid.trans h1
      unfold mlGradW; rw [← mul_neg, ← Finset.sum_neg_distrib]; simp_rw [neg_neg]
      calc cW = (1 / (m : ℝ)) * ∑ _u : Fin m, cW := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hm_r.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) (by positivity)
    have hlow : ∀ t : ℕ, (t : ℝ) * (η * u₀ ^ 2 * cW) ≤ (tr t).2.2.2.1 * (tr t).2.2.2.2 := fun t => by
      induction t with
      | zero => simp [tr, factIndGD]
      | succ t ih =>
        set u := (tr t).2.2.2.1; set v := (tr t).2.2.2.2
        set g := -mlGradW m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) (u * v)
        have hstep_w : (tr (t + 1)).2.2.2.1 * (tr (t + 1)).2.2.2.2 =
            u * v + η * (u ^ 2 + v ^ 2) * g + η ^ 2 * u * v * g ^ 2 := by
          have hgu : mlGradW m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) (u * v) = -g := by
            dsimp only [g]; ring
          dsimp only [tr, factIndGD]; rw [hgu]; ring
        have hg_ge : cW ≤ g := hgrad_le t
        have hg_nn : 0 ≤ g := hcW_pos.le.trans hg_ge
        have hu_ge : u₀ ≤ u := (hinv t).2.2.2.1
        have hv_nn : 0 ≤ v := (hinv t).2.2.2.2
        have hu2 : u₀ ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
        rw [hstep_w]; push_cast
        nlinarith [mul_le_mul hu2 hg_ge hcW_pos.le (by positivity),
          mul_nonneg (mul_nonneg (sq_nonneg η) (mul_nonneg (hu₀.le.trans hu_ge) hv_nn)) (sq_nonneg g)]
    obtain ⟨t, ht⟩ := exists_nat_gt (W / (η * u₀ ^ 2 * cW))
    have := (div_lt_iff₀ (show 0 < η * u₀ ^ 2 * cW by positivity)).mp ht
    linarith [hlow t, hW_le t]
  -- Global loss convergence `mlPopCE → 0`
  have hloss_zero : Filter.Tendsto (fun t =>
      mlPopCE m d (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
      Filter.atTop (nhds 0) := by
    set β₂ := (tr 2).2.1 * (tr 2).2.2.1
    have hβ₂_pos : 0 < β₂ := hst2.1
    -- Uniform strictly positive lag-1 margin `δ₃ = min_{Δ ≠ 0} (a₃ 0 - a₃ Δ) > 0` for all `t ≥ 3`!
    have hne_off : (Finset.univ.erase (⟨0, hm_pos⟩ : Fin m)).Nonempty :=
      ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => absurd (congrArg Fin.val h) Nat.one_ne_zero, Finset.mem_univ _⟩⟩
    set δ₃ : ℝ := (Finset.univ.erase (⟨0, hm_pos⟩ : Fin m)).inf' hne_off
      (fun Δ => (tr 3).1 ⟨0, hm_pos⟩ - (tr 3).1 Δ)
    have hδ₃_pos : 0 < δ₃ := by
      dsimp only [δ₃]
      exact (Finset.lt_inf'_iff hne_off).mpr fun Δ hΔ =>
        sub_pos.mpr (hst3 3 le_rfl Δ (Finset.ne_of_mem_erase hΔ))
    set γ : ℝ := (1 - Real.exp (-δ₃)) / (m : ℝ)
    have hγ_pos : 0 < γ :=
      div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ₃_pos))) hm_r
    -- For all `t ≥ 3` and `k ≠ u`, `mlSVal a_t u u - mlSVal a_t u k ≥ γ`!
    have hs_gap : ∀ {t : ℕ}, 3 ≤ t → ∀ {u k : Fin m}, k ≠ u →
        γ ≤ mlSVal (tr t).1 u u - mlSVal (tr t).1 u k := by
      intro t ht u k hk
      set a := (tr t).1
      have hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm_pos⟩ := (hinv t).1
      have hdiag : mlSVal a u u = mlAttn1 a u ⟨u.val, by omega⟩ := by simp [mlSVal]
      have hS_pos : ∀ r : ℕ, 0 < ∑ j ∈ Finset.range (r + 1),
          Real.exp (if hj : j < m then a ⟨j, hj⟩ else 0) := fun r =>
        Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hden_le : ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) ≤
          (m : ℝ) * Real.exp (a ⟨0, hm_pos⟩) := by
        have h1 : ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) ≤
            ((u.val : ℝ) + 1) * Real.exp (a ⟨0, hm_pos⟩) := by
          calc _ ≤ ∑ _r ∈ Finset.range (u.val + 1), Real.exp (a ⟨0, hm_pos⟩) :=
                Finset.sum_le_sum fun r hrm => by
                  have hr_lt : r < m := by have := Finset.mem_range.mp hrm; omega
                  simp only [hr_lt, ↓reduceDIte]
                  exact Real.exp_le_exp.mpr (hdom ⟨r, hr_lt⟩)
            _ = ((u.val : ℝ) + 1) * Real.exp (a ⟨0, hm_pos⟩) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        have hu_le : (u.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast u.isLt
        exact h1.trans (mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le)
      have hsu_lo : 1 / (m : ℝ) ≤ mlSVal a u u := by
        rw [hdiag, mlAttn1_eq_by_lag,
          show (⟨u.val - u.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ by ext; simp]
        exact (div_le_div_iff₀ hm_r (hS_pos u.val)).mpr (by linarith)
      by_cases huk : u.val ≤ k.val
      · have hlt : u.val < k.val := lt_of_le_of_ne huk (fun h => hk (Fin.ext h.symm))
        have hΔ_ne : (⟨k.val - u.val, by omega⟩ : Fin m) ≠ ⟨0, hm_pos⟩ :=
          fun h => by have hv : k.val - u.val = 0 := congrArg Fin.val h; omega
        have hmargin : δ₃ ≤ a ⟨0, hm_pos⟩ - a ⟨k.val - u.val, by omega⟩ :=
          (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hΔ_ne, Finset.mem_univ _⟩)).trans
            (hmargin_ge3 t ht ⟨k.val - u.val, by omega⟩ hΔ_ne)
        have hnum_le : Real.exp (a ⟨k.val - u.val, by omega⟩) ≤
            Real.exp (-δ₃) * Real.exp (a ⟨0, hm_pos⟩) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hden_le_k :
            ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) ≤
            ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
            (fun _ _ _ => (Real.exp_pos _).le)
        have hsk_le : mlSVal a u k ≤ Real.exp (-δ₃) * mlSVal a u u := by
          rw [hdiag, show mlSVal a u k = mlAttn1 a k ⟨u.val, by omega⟩ by simp [mlSVal, huk],
            mlAttn1_eq_by_lag, mlAttn1_eq_by_lag,
            show (⟨u.val - u.val, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ by ext; simp,
            mul_div_assoc']
          calc Real.exp (a ⟨k.val - u.val, by omega⟩) /
                  ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0)
              ≤ (Real.exp (-δ₃) * Real.exp (a ⟨0, hm_pos⟩)) /
                  ∑ r ∈ Finset.range (k.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
                div_le_div_of_nonneg_right hnum_le (hS_pos k.val).le
            _ ≤ (Real.exp (-δ₃) * Real.exp (a ⟨0, hm_pos⟩)) /
                  ∑ r ∈ Finset.range (u.val + 1), Real.exp (if hr : r < m then a ⟨r, hr⟩ else 0) :=
                div_le_div_of_nonneg_left (by positivity) (hS_pos u.val) hden_le_k
        have h1me_nn : 0 ≤ 1 - Real.exp (-δ₃) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ₃_pos.le))
        calc γ = (1 - Real.exp (-δ₃)) * (1 / (m : ℝ)) := by dsimp only [γ]; ring
          _ ≤ (1 - Real.exp (-δ₃)) * mlSVal a u u := mul_le_mul_of_nonneg_left hsu_lo h1me_nn
          _ ≤ mlSVal a u u - mlSVal a u k := by linarith
      · have h0 : mlSVal a u k = 0 := by simp [mlSVal, huk]
        rw [h0, sub_zero]
        have hγ_le : γ ≤ 1 / (m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-δ₃)]) hm_r.le
        exact hγ_le.trans hsu_lo
    set δ₀ : ℝ := (1 / (m : ℝ)) * (1 - Real.exp (-(β₂ * γ)))
    have hδ₀_pos : 0 < δ₀ := mul_pos (by positivity)
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ₂_pos hγ_pos))))
    let upper : ℕ → ℝ := fun t =>
      ((d : ℝ) - (m : ℝ)) * Real.exp (-((tr t).2.2.2.1 * (tr t).2.2.2.2) / (m : ℝ)) +
      ((m : ℝ) - 1) * Real.exp (-δ₀ * ((tr t).2.2.2.1 * (tr t).2.2.2.2))
    have hup_zero : Filter.Tendsto upper Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t =>
          ((d : ℝ) - (m : ℝ)) * Real.exp (-((tr t).2.2.2.1 * (tr t).2.2.2.2) / (m : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp hw_div).atBot_div_const hm_r)).const_mul
          ((d : ℝ) - (m : ℝ))
      have h2 : Filter.Tendsto (fun t =>
          ((m : ℝ) - 1) * Real.exp (-δ₀ * ((tr t).2.2.2.1 * (tr t).2.2.2.2)))
          Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun t => -δ₀ * ((tr t).2.2.2.1 * (tr t).2.2.2.2))
            Filter.atTop Filter.atBot := by
          simpa only [neg_mul] using
            Filter.tendsto_neg_atTop_atBot.comp (hw_div.const_mul_atTop hδ₀_pos)
        simpa using (Real.tendsto_exp_atBot.comp ht).const_mul ((m : ℝ) - 1)
      simpa [upper] using h1.add h2
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun t => mlPopCE_nonneg hm_pos hmd _ _ _) ?_ hup_zero
    filter_upwards [Filter.eventually_ge_atTop 3] with t ht
    set a := (tr t).1
    set β := (tr t).2.1 * (tr t).2.2.1
    set w := (tr t).2.2.2.1 * (tr t).2.2.2.2
    have hdom : ∀ Δ : Fin m, a Δ ≤ a ⟨0, hm_pos⟩ := (hinv t).1
    have hβ_lo : β₂ ≤ β := hβ_ge2 t (by omega)
    have hw0 : 0 ≤ w := hst1.1.le.trans (hw_ge1 t (by omega))
    have hpt : ∀ u : Fin m, mlLossAt m d a β w u ≤ upper t := fun u => by
      have hlog : mlLossAt m d a β w u ≤
          ((d : ℝ) - (m : ℝ)) * Real.exp (-w * mlAttn2 a β u u) +
          ∑ k ∈ Finset.univ.erase u, Real.exp (-w * (mlAttn2 a β u u - mlAttn2 a β u k)) := by
        unfold mlLossAt
        have hrew : mlOutZ m d a β w u * Real.exp (-w * mlAttn2 a β u u) =
            1 + (((d : ℝ) - (m : ℝ)) * Real.exp (-w * mlAttn2 a β u u) +
              ∑ k ∈ Finset.univ.erase u,
                Real.exp (-w * (mlAttn2 a β u u - mlAttn2 a β u k))) := by
          unfold mlOutZ
          rw [add_mul, Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          have hh : Real.exp (w * mlAttn2 a β u u) * Real.exp (-w * mlAttn2 a β u u) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          rw [hh]
          have hr : ∑ k ∈ Finset.univ.erase u,
              Real.exp (w * mlAttn2 a β u k) * Real.exp (-w * mlAttn2 a β u u) =
              ∑ k ∈ Finset.univ.erase u, Real.exp (-w * (mlAttn2 a β u u - mlAttn2 a β u k)) :=
            Finset.sum_congr rfl fun k _ => by rw [← Real.exp_add]; congr 1; ring
          rw [hr]; ring
        have hZ_p := mlOutZ_pos hm_pos hmd a β w u
        have hle := Real.log_le_sub_one_of_pos (mul_pos hZ_p (Real.exp_pos (-w * mlAttn2 a β u u)))
        rw [Real.log_mul hZ_p.ne' (Real.exp_pos _).ne', Real.log_exp, hrew] at hle
        linarith
      have hp_lo := mlAttn2_diag_ge_inv_m hm_pos hdom (hβ₂_pos.le.trans hβ_lo) u
      have ht1 : ((d : ℝ) - (m : ℝ)) * Real.exp (-w * mlAttn2 a β u u) ≤
          ((d : ℝ) - (m : ℝ)) * Real.exp (-w / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          have := mul_le_mul_of_nonneg_left hp_lo hw0
          rw [mul_one_div] at this; rw [neg_mul, neg_div]; exact neg_le_neg this)) hdm_pos.le
      have ht2 : ∑ k ∈ Finset.univ.erase u,
            Real.exp (-w * (mlAttn2 a β u u - mlAttn2 a β u k)) ≤
          ((m : ℝ) - 1) * Real.exp (-δ₀ * w) := by
        calc _ ≤ ∑ _k ∈ Finset.univ.erase u, Real.exp (-δ₀ * w) :=
              Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr (by
                have hne : k ≠ u := Finset.ne_of_mem_erase hk
                have hsg := hs_gap ht hne
                have hrat : mlAttn2 a β u k =
                    mlAttn2 a β u u * Real.exp (-β * (mlSVal a u u - mlSVal a u k)) := by
                  unfold mlAttn2; rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
                have hexp_le : Real.exp (-β * (mlSVal a u u - mlSVal a u k)) ≤
                    Real.exp (-(β₂ * γ)) :=
                  Real.exp_le_exp.mpr (by
                    have h1 := mul_le_mul hβ_lo hsg hγ_pos.le (hβ₂_pos.le.trans hβ_lo)
                    linarith)
                have hgap_p : δ₀ ≤ mlAttn2 a β u u - mlAttn2 a β u k := by
                  calc δ₀ = (1 / (m : ℝ)) * (1 - Real.exp (-(β₂ * γ))) := rfl
                    _ ≤ mlAttn2 a β u u * (1 - Real.exp (-β * (mlSVal a u u - mlSVal a u k))) :=
                        mul_le_mul hp_lo (by linarith)
                          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
                            (neg_nonpos.mpr (mul_nonneg hβ₂_pos.le hγ_pos.le))))
                          (mlAttn2_pos hm_pos a β u u).le
                    _ = mlAttn2 a β u u - mlAttn2 a β u k := by rw [hrat]; ring
                nlinarith)
          _ = ((m : ℝ) - 1) * Real.exp (-δ₀ * w) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      exact hlog.trans (add_le_add ht1 ht2)
    unfold mlPopCE
    calc (1 / (m : ℝ)) * ∑ u : Fin m, mlLossAt m d a β w u
        ≤ (1 / (m : ℝ)) * ∑ _u : Fin m, upper t :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hpt u) (by positivity)
      _ = upper t := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_r.ne']
  exact ⟨hst1, hst2, hst3, htop1, hw_div, hloss_zero⟩

/-! ## Section 4: Duplicate-Token / Conflicting-Target Prompts & Bayes Entropy Floor -/

/-- Binary Shannon entropy `H(π) = -π log π - (1 - π) log (1 - π)`. -/
noncomputable def binEntropy (π : ℝ) : ℝ :=
  -π * Real.log π - (1 - π) * Real.log (1 - π)

/-- Duplicate-token conflicting-target expected cross-entropy under target weights `(p, r)`
for predicted probabilities `(q₁, q₂)` (`q₁, q₂ > 0, q₁ + q₂ ≤ 1`). -/
noncomputable def dupCE (p r q₁ q₂ : ℝ) : ℝ :=
  (p / (p + r)) * (-Real.log q₁) + (r / (p + r)) * (-Real.log q₂)

/-- **M40 Theorem 4a (`dupToken_ce_eq_entropy_add_kl`)**: Exact excess-risk identity and sharp
Bayes floor for duplicate-token conflicting-target induction prompts!
For ALL `p, r > 0` and ALL valid probability assignments `q₁ > 0, q₂ > 0, q₁ + q₂ ≤ 1`:
- `dupCE p r q₁ q₂ = binEntropy π + (π log(π/q₁) + (1-π) log((1-π)/q₂))`, `π = p / (p + r)`;
- `dupCE p r q₁ q₂ ≥ binEntropy π`;
- equality holds **iff** `q₁ = π ∧ q₂ = 1 - π`! -/
theorem dupToken_ce_eq_entropy_add_kl {p r q₁ q₂ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hsum : q₁ + q₂ ≤ 1) :
    let π := p / (p + r)
    let kl := π * Real.log (π / q₁) + (1 - π) * Real.log ((1 - π) / q₂)
    dupCE p r q₁ q₂ = binEntropy π + kl ∧
    binEntropy π ≤ dupCE p r q₁ q₂ ∧
    (dupCE p r q₁ q₂ = binEntropy π ↔ q₁ = π ∧ q₂ = 1 - π) := by
  intro π kl
  have hpr : 0 < p + r := by linarith
  have hπ_pos : 0 < π := div_pos hp hpr
  have h1π_eq : 1 - π = r / (p + r) := by dsimp only [π]; field_simp [hpr.ne']; ring
  have h1π_pos : 0 < 1 - π := by rw [h1π_eq]; exact div_pos hr hpr
  have hid : dupCE p r q₁ q₂ = binEntropy π + kl := by
    unfold dupCE binEntropy
    dsimp only [kl]
    rw [← h1π_eq, Real.log_div hπ_pos.ne' hq₁.ne', Real.log_div h1π_pos.ne' hq₂.ne']
    ring
  have hkl_ge : 0 ≤ kl := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq₁ hπ_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq₂ h1π_pos)
    have hneg1 : Real.log (π / q₁) = -Real.log (q₁ / π) := by
      rw [← Real.log_inv, inv_div]
    have hneg2 : Real.log ((1 - π) / q₂) = -Real.log (q₂ / (1 - π)) := by
      rw [← Real.log_inv, inv_div]
    dsimp only [kl]; rw [hneg1, hneg2]
    have ha : π * (q₁ / π - 1) = q₁ - π := by field_simp [hπ_pos.ne']
    have hb : (1 - π) * (q₂ / (1 - π) - 1) = q₂ - (1 - π) := by field_simp [h1π_pos.ne']
    nlinarith
  refine ⟨hid, by linarith, ?_⟩
  constructor
  · intro heq
    have hkl0 : kl = 0 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq₁ hπ_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq₂ h1π_pos)
    have hneg1 : Real.log (π / q₁) = -Real.log (q₁ / π) := by
      rw [← Real.log_inv, inv_div]
    have hneg2 : Real.log ((1 - π) / q₂) = -Real.log (q₂ / (1 - π)) := by
      rw [← Real.log_inv, inv_div]
    dsimp only [kl] at hkl0; rw [hneg1, hneg2] at hkl0
    have ha : π * (q₁ / π - 1) = q₁ - π := by field_simp [hπ_pos.ne']
    have hb : (1 - π) * (q₂ / (1 - π) - 1) = q₂ - (1 - π) := by field_simp [h1π_pos.ne']
    have h1_eq : Real.log (q₁ / π) = q₁ / π - 1 := by nlinarith
    have h2_eq : Real.log (q₂ / (1 - π)) = q₂ / (1 - π) - 1 := by nlinarith
    have hr1 : q₁ / π = 1 := by
      by_contra hne
      exact absurd h1_eq (ne_of_lt (Real.log_lt_sub_one_of_pos (div_pos hq₁ hπ_pos) hne))
    have hr2 : q₂ / (1 - π) = 1 := by
      by_contra hne
      exact absurd h2_eq (ne_of_lt (Real.log_lt_sub_one_of_pos (div_pos hq₂ h1π_pos) hne))
    exact ⟨(div_eq_one_iff_eq hπ_pos.ne').mp hr1, (div_eq_one_iff_eq h1π_pos.ne').mp hr2⟩
  · rintro ⟨rfl, rfl⟩
    rw [hid]; dsimp only [kl]
    simp [div_self hπ_pos.ne', div_self h1π_pos.ne']

/-- **M40 Theorem 4b (`dupToken_top1_phase_transition`)**: Under duplicate-token conflict `(p, r)`
(`p, r > 0`), predicting the majority target `y₁` beats `y₂` strictly iff `p > r` (with exact
Top-1 accuracy `p/(p+r) > 1/2 > r/(p+r)`). -/
theorem dupToken_top1_phase_transition {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    (p > r → 1 / 2 < p / (p + r) ∧ r / (p + r) < 1 / 2) ∧
    (p = r → p / (p + r) = 1 / 2 ∧ r / (p + r) = 1 / 2) ∧
    (p < r → p / (p + r) < 1 / 2 ∧ 1 / 2 < r / (p + r)) := by
  have hpr : 0 < p + r := by linarith
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  · rw [div_lt_div_iff₀ hpr (by norm_num)]; linarith
  · subst h; field_simp [hp.ne']; ring
  · subst h; field_simp [hp.ne']; ring
  · rw [div_lt_div_iff₀ hpr (by norm_num)]; linarith
  · rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith

/-! ## Section 5: Comprehensive Concrete Witness -/

/-- **M40 Comprehensive Witness (`m40_multilag_factored_dup_witness`)**:
1. **`m = 3, d = 4, η = 1` asymmetric factored escape vs. zero-init saddle**:
   - `(0, 0, 0, 0)` stays frozen at loss `log 4` forever;
   - `(q₀ = 1, k₀ = 0, u₀ = 1, v₀ = 0)` executes all 3 stages (`w₁ > 0 → β₂ > 0 → ∀ Δ ≠ 0,
     a₃ 0 > a₃ Δ`), hits exact `100%` Top-1 for all `t ≥ 2`, and `mlPopCE → 0`!
2. **Sharp distractor counterexample**: `m = 3, d = 4, a = ![0, log 10, 0], β = 2, w = 4` gives
   `mlGradA 2 < 0`!
3. **Duplicate-token conflicting-target witness (`p = 3/4, r = 1/4`)**: exact Bayes floor
   `binEntropy (3/4)`, strict suboptimality of uniform `(1/2, 1/2)`, and `3/4 > 1/2 > 1/4`
   Top-1 transition! -/
theorem m40_multilag_factored_dup_witness :
    (∀ t : ℕ, mlPopCE 3 4 (factIndGD 3 4 1 0 0 0 0 t).1 0 0 = Real.log 4) ∧
    (let tr := factIndGD 3 4 1 1 0 1 0
     0 < (tr 1).2.2.2.1 * (tr 1).2.2.2.2 ∧
     0 < (tr 2).2.1 * (tr 2).2.2.1 ∧
     (∀ Δ : Fin 3, Δ ≠ ⟨0, by omega⟩ → (tr 3).1 Δ < (tr 3).1 ⟨0, by omega⟩) ∧
     (∀ t : ℕ, 2 ≤ t → ∀ u k : Fin 3, k ≠ u →
       mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u k <
         mlAttn2 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) u u) ∧
     Filter.Tendsto (fun t =>
       mlPopCE 3 4 (tr t).1 ((tr t).2.1 * (tr t).2.2.1) ((tr t).2.2.2.1 * (tr t).2.2.2.2))
       Filter.atTop (nhds 0)) ∧
    (mlGradA 3 4 ![0, Real.log 10, 0] 2 4 ⟨2, by omega⟩ < 0) ∧
    (dupCE (3 / 4) (1 / 4) (3 / 4) (1 / 4) = binEntropy (3 / 4) ∧
      binEntropy (3 / 4) < dupCE (3 / 4) (1 / 4) (1 / 2) (1 / 2) ∧
      (1 / 2 : ℝ) < (3 / 4 : ℝ) / (3 / 4 + 1 / 4) ∧ (1 / 4 : ℝ) / (3 / 4 + 1 / 4) < 1 / 2) := by
  have hconv := factored_multiLag_3stage_and_global_conv (m := 3) (d := 4)
    (by norm_num) (by norm_num) (η := 1) (q₀ := 1) (u₀ := 1) one_pos one_pos one_pos
  have hdup_opt := dupToken_ce_eq_entropy_add_kl (p := 3 / 4) (r := 1 / 4) (q₁ := 3 / 4) (q₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdup_unif := dupToken_ce_eq_entropy_add_kl (p := 3 / 4) (r := 1 / 4) (q₁ := 1 / 2) (q₂ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdup_pt := dupToken_top1_phase_transition (p := 3 / 4) (r := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨fun t => (factored_zero_init_saddle (m := 3) (d := 4) (by norm_num) (by norm_num) 1 t).2,
    ⟨hconv.1.1, hconv.2.1.1, hconv.2.2.1 3 le_rfl, hconv.2.2.2.1, hconv.2.2.2.2.2⟩,
    mlGradA_distractor_negative_counterexample,
    ⟨?_, ?_, (hdup_pt.1 (by norm_num)).1, (hdup_pt.1 (by norm_num)).2⟩⟩
  · have hopt := hdup_opt.2.2.mpr ⟨by norm_num, by norm_num⟩
    rwa [show (3 / 4 : ℝ) / (3 / 4 + 1 / 4) = 3 / 4 by norm_num] at hopt
  · have hlt := hdup_unif.2.1
    rw [show (3 / 4 : ℝ) / (3 / 4 + 1 / 4) = 3 / 4 by norm_num] at hlt
    exact lt_of_le_of_ne hlt fun heq => by
      have heq' : dupCE (3 / 4) (1 / 4) (1 / 2) (1 / 2) =
          binEntropy ((3 / 4 : ℝ) / (3 / 4 + 1 / 4)) := by
        rw [show (3 / 4 : ℝ) / (3 / 4 + 1 / 4) = 3 / 4 by norm_num]; exact heq.symm
      have hq := (hdup_unif.2.2.mp heq').1
      norm_num at hq

end TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd


