import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# D43 (`D-5` | `D36 × M34`):
# Coupled Softmax-Attention vs. Lookup-Memorizer Grokking Transition &
# Universal `λ > 0` Stationary-Point Generalization Theorem

Advances `FRAMEWORK.md` **`D-5`** (*"open: coupled multi-layer Transformer/attention Grokking
without decoupled basis coordinates"*), studying a **non-orthogonally coupled** 1-layer
softmax-attention retrieval logit `β` and readout `w` competing directly against `N` per-prompt
lookup-table memorizers `M : Fin N → ℝ` inside the shared residual `w * p_T(β) + M_i - 1`:

$$\mathcal{L}_\lambda(\beta, w, M) =
  \frac{1}{2 N} \sum_{i=0}^{N-1} (w \, p_T(\beta) + M_i - 1)^2 +
  \frac{\lambda}{2} \left(\beta^2 + w^2 + \sum_{i=0}^{N-1} M_i^2\right),
  \qquad p_T(\beta) = \frac{e^\beta}{e^\beta + T - 1}.$$

1. **Exact Softmax Attention Calculus & `(N + 2) → 3` Symmetry Reduction**:
   - `attnProb_bounds`, `attnProb_ge_inv_T`, `hasDerivAt_attnProb`: exact `p_T'(β) = p_T(β)(1 - p_T(β))`;
   - `hasDerivAt_attnGrokLoss_beta`, `hasDerivAt_attnGrokLoss_w`, `hasDerivAt_attnGrokLoss_mem`:
     exact partial derivatives of the full `(N + 2)`-parameter coupled loss;
   - `attnGrok_fullGD_symmetry_reduction`: exact reduction from full `(N + 2)`-parameter GD+WD
     under uniform memorizer init `M₀ i = m₀` to the 3-variable system `attnGrokRedStep`.

2. **Exact Pure-Memorization vs. Attention Regularized-Loss Crossover (`O((log T)²)` Complexity)**:
   - `attnGrok_pure_mem_opt`: unique pure-memorization minimizer `m* = 1/(1 + λN)` with loss
     `λN / (2(1 + λN))` and test loss `1/2`;
   - `attnGrok_global_min_generalizes`: explicit `B = log((1 - δ)(T - 1)/δ)` witness proves that
     whenever `(1 + λN)(B² + (1 - δ)⁻²) < δ² N`, **every** global minimizer achieves
     `attnGrokTestLoss < δ² / 2` (exponential `O((log T)²)` sample-complexity advantage in `T`!).

3. **Zero-Weight-Decay Permanent Memorization Trap From Exact Zero `(0, 0, 0)`**:
   - `attnGrok_no_wd_memorization_trap`: for ALL `T ≥ 4 N`, `N ≥ 1`, `0 < η ≤ N / 2`, `λ = 0`,
     starting from exact `(0, 0, 0)`, proves `trainLoss(t) ≤ ½(1 - η/N)^{2t} → 0` while
     `β_t ≤ 4 N² / T²`, `w_t ≤ 2 N / T`, `p_T(β_t) ≤ 2 / T`, and **`testLoss(t) ≥ 9 / 32`**
     for **ALL `t : ℕ`** (permanent non-generalization!).

4. **Universal `λ > 0` Stationary-Point Generalization Theorem (Zero Saddle Traps!)**:
   - `attnGrok_every_crit_pt_generalizes`: for ALL `N ≥ 1, T ≥ 2, λ > 0`, **every** critical point
     `(β, w, M)` of the full `(N + 2)`-parameter coupled loss (even without assuming symmetry or
     positivity!) automatically satisfies `M_i = M_j`, `β, w, M_i, e > 0`, `p_T(β) > 1/T`,
     `w * p_T(β) / m = N * p_T(β)²`, exact lower bound
     `w * p_T(β) > N / (T² (1 + λ N) + N)`, and exact memorizer suppression
     `m < T² / (T² (1 + λ N) + N)`.

5. **Concrete Separation Witness (`d43_attention_grokking_witness`)**:
   Contrasts `λ = 0` (`N = 1, T = 4, η = 1/2`: `trainLoss(t) ≤ ½(1/2)^{2t} → 0`, `testLoss(t) ≥ 9/32`
   forever) against `λ = 1/1600, N = 160, T = 4` (every critical point achieves `w p_T > 9/10`,
   `m < 1/10`, `testLoss < 1/200`) and `λ = 1/1000, N = 1000, T = 4` (`O((log T)²)` global-min
   crossover `L_attn < L_mem*`).
-/

open scoped BigOperators
open Real Filter Topology

namespace D43AttnGrok

/-! ### 1. Softmax Attention Probability & Full `(N + 2)`-Parameter Coupled Loss -/

/-- Attention probability on the true matching key among `T` candidates (`1` match + `T - 1` distractors). -/
noncomputable def attnProb (T : ℕ) (β : ℝ) : ℝ :=
  Real.exp β / (Real.exp β + ((T : ℝ) - 1))

lemma attnProb_den_pos {T : ℕ} (hT : 2 ≤ T) (β : ℝ) :
    0 < Real.exp β + ((T : ℝ) - 1) := by
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  linarith [Real.exp_pos β]

lemma attnProb_pos {T : ℕ} (hT : 2 ≤ T) (β : ℝ) : 0 < attnProb T β :=
  div_pos (Real.exp_pos β) (attnProb_den_pos hT β)

lemma attnProb_lt_one {T : ℕ} (hT : 2 ≤ T) (β : ℝ) : attnProb T β < 1 := by
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  rw [attnProb, div_lt_one (attnProb_den_pos hT β)]
  linarith

lemma attnProb_ge_inv_T {T : ℕ} (hT : 2 ≤ T) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (T : ℝ) ≤ attnProb T β := by
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have he : 1 ≤ Real.exp β := Real.one_le_exp hβ
  rw [attnProb, div_le_div_iff₀ (by linarith) (attnProb_den_pos hT β)]
  nlinarith

lemma attnProb_gt_inv_T {T : ℕ} (hT : 2 ≤ T) {β : ℝ} (hβ : 0 < β) :
    1 / (T : ℝ) < attnProb T β := by
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have he : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
  rw [attnProb, div_lt_div_iff₀ (by linarith) (attnProb_den_pos hT β)]
  nlinarith

lemma attnProb_le_two_div_T {T : ℕ} (hT : 2 ≤ T) {β : ℝ} (hβ : β ≤ 1 / 4) :
    attnProb T β ≤ 2 / (T : ℝ) := by
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have he_le : Real.exp β ≤ 2 := by
    calc Real.exp β ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hβ
      _ ≤ 1 / (1 - (1 / 4 : ℝ)) := by
          have h1 : Real.exp (-(1 / 4 : ℝ)) ≥ 1 - (1 / 4 : ℝ) := by
            linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
          have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 4)]
          have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith
      _ ≤ 2 := by norm_num
  rw [attnProb, div_le_div_iff₀ (attnProb_den_pos hT β) (by linarith)]
  nlinarith

/-- Exact softmax-sigmoid derivative `p_T'(β) = p_T(β) (1 - p_T(β))`. -/
theorem hasDerivAt_attnProb {T : ℕ} (hT : 2 ≤ T) (β : ℝ) :
    HasDerivAt (attnProb T) (attnProb T β * (1 - attnProb T β)) β := by
  have hden := attnProb_den_pos hT β
  have he := Real.hasDerivAt_exp β
  have hq := he.div (he.add_const ((T : ℝ) - 1)) hden.ne'
  have hval : (Real.exp β * (Real.exp β + ((T : ℝ) - 1)) - Real.exp β * Real.exp β) /
      (Real.exp β + ((T : ℝ) - 1)) ^ 2 = attnProb T β * (1 - attnProb T β) := by
    unfold attnProb; field_simp [hden.ne']
  rwa [hval] at hq

/-- Full `(N + 2)`-parameter coupled empirical training loss (with `L₂` weight decay). -/
noncomputable def attnGrokLoss (N T : ℕ) (lam β w : ℝ) (M : Fin N → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (w * attnProb T β + M i - 1) ^ 2 +
  (lam / 2) * (β ^ 2 + w ^ 2 + ∑ i : Fin N, (M i) ^ 2)

/-- Unseen test loss (lookup memorizer fires `0` on unseen prompts). -/
noncomputable def attnGrokTestLoss (T : ℕ) (β w : ℝ) : ℝ :=
  (1 / 2) * (w * attnProb T β - 1) ^ 2

/-- Average residual `r̄ = (1 / N) ∑_i (w * p_T(β) + M_i - 1)`. -/
noncomputable def attnGrokMeanRes (N T : ℕ) (β w : ℝ) (M : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (w * attnProb T β + M i - 1)

theorem hasDerivAt_attnGrokLoss_beta {N T : ℕ} (hN : 0 < N) (hT : 2 ≤ T)
    (lam β w : ℝ) (M : Fin N → ℝ) :
    HasDerivAt (fun b => attnGrokLoss N T lam b w M)
      (w * (attnProb T β * (1 - attnProb T β)) * attnGrokMeanRes N T β w M + lam * β) β := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp := hasDerivAt_attnProb hT β
  have hsum : HasDerivAt (fun b => ∑ i : Fin N, (w * attnProb T b + M i - 1) ^ 2)
      (∑ i : Fin N, 2 * (w * attnProb T β + M i - 1) * (w * (attnProb T β * (1 - attnProb T β)))) β := by
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun b => (w * attnProb T b + M i - 1) ^ 2)
          (2 * (w * attnProb T β + M i - 1) * (w * (attnProb T β * (1 - attnProb T β)))) β := by
      intro i _
      have hin := ((hp.const_mul w).add_const (M i)).sub_const 1
      convert hin.pow 2 using 1; ring
    exact HasDerivAt.fun_sum ht
  have hreg : HasDerivAt (fun b => (lam / 2) * (b ^ 2 + w ^ 2 + ∑ i : Fin N, (M i) ^ 2))
      (lam * β) β := by
    have h1 := ((hasDerivAt_pow 2 β).add_const (w ^ 2)).add_const (∑ i : Fin N, (M i) ^ 2)
    convert h1.const_mul (lam / 2) using 1; ring
  have htot := (hsum.const_mul (1 / (2 * (N : ℝ)))).add hreg
  have hval : 1 / (2 * (N : ℝ)) *
      ∑ i : Fin N, 2 * (w * attnProb T β + M i - 1) * (w * (attnProb T β * (1 - attnProb T β))) +
      lam * β =
      w * (attnProb T β * (1 - attnProb T β)) * attnGrokMeanRes N T β w M + lam * β := by
    simp only [attnGrokMeanRes, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp [hN_ne]
  rwa [hval] at htot

theorem hasDerivAt_attnGrokLoss_w {N T : ℕ} (hN : 0 < N)
    (lam β w : ℝ) (M : Fin N → ℝ) :
    HasDerivAt (fun u => attnGrokLoss N T lam β u M)
      (attnProb T β * attnGrokMeanRes N T β w M + lam * w) w := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : HasDerivAt (fun u => ∑ i : Fin N, (u * attnProb T β + M i - 1) ^ 2)
      (∑ i : Fin N, 2 * (w * attnProb T β + M i - 1) * attnProb T β) w := by
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun u => (u * attnProb T β + M i - 1) ^ 2)
          (2 * (w * attnProb T β + M i - 1) * attnProb T β) w := by
      intro i _
      have hin := (((hasDerivAt_id w).mul_const (attnProb T β)).add_const (M i)).sub_const 1
      convert hin.pow 2 using 1; dsimp only [id]; ring
    exact HasDerivAt.fun_sum ht
  have hreg : HasDerivAt (fun u => (lam / 2) * (β ^ 2 + u ^ 2 + ∑ i : Fin N, (M i) ^ 2))
      (lam * w) w := by
    have h1 := ((hasDerivAt_pow 2 w).const_add (β ^ 2)).add_const (∑ i : Fin N, (M i) ^ 2)
    convert h1.const_mul (lam / 2) using 1; ring
  have htot := (hsum.const_mul (1 / (2 * (N : ℝ)))).add hreg
  have hval : 1 / (2 * (N : ℝ)) *
      ∑ i : Fin N, 2 * (w * attnProb T β + M i - 1) * attnProb T β + lam * w =
      attnProb T β * attnGrokMeanRes N T β w M + lam * w := by
    simp only [attnGrokMeanRes, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp [hN_ne]
  rwa [hval] at htot

theorem hasDerivAt_attnGrokLoss_mem {N T : ℕ} (hN : 0 < N)
    (lam β w : ℝ) (M : Fin N → ℝ) (i₀ : Fin N) :
    HasDerivAt (fun z => attnGrokLoss N T lam β w (Function.update M i₀ z))
      ((1 / (N : ℝ)) * (w * attnProb T β + M i₀ - 1) + lam * M i₀) (M i₀) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : HasDerivAt
      (fun z => ∑ i : Fin N, (w * attnProb T β + Function.update M i₀ z i - 1) ^ 2)
      (2 * (w * attnProb T β + M i₀ - 1)) (M i₀) := by
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun z => (w * attnProb T β + Function.update M i₀ z i - 1) ^ 2)
          (if i = i₀ then 2 * (w * attnProb T β + M i₀ - 1) else 0) (M i₀) := by
      intro i _
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        have hin := ((hasDerivAt_id (M i)).const_add (w * attnProb T β)).sub_const 1
        convert hin.pow 2 using 1; dsimp only [id]; ring
      · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
        exact hasDerivAt_const _ _
    simpa using HasDerivAt.fun_sum ht
  have hsumM : HasDerivAt (fun z => ∑ i : Fin N, (Function.update M i₀ z i) ^ 2)
      (2 * M i₀) (M i₀) := by
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun z => (Function.update M i₀ z i) ^ 2)
          (if i = i₀ then 2 * M i₀ else 0) (M i₀) := by
      intro i _
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        simpa using hasDerivAt_pow 2 (M i)
      · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
        exact hasDerivAt_const _ _
    simpa using HasDerivAt.fun_sum ht
  have hreg := (hsumM.const_add (β ^ 2 + w ^ 2)).const_mul (lam / 2)
  have htot := (hsum.const_mul (1 / (2 * (N : ℝ)))).add hreg
  have hval : 1 / (2 * (N : ℝ)) * (2 * (w * attnProb T β + M i₀ - 1)) + lam / 2 * (2 * M i₀) =
      1 / (N : ℝ) * (w * attnProb T β + M i₀ - 1) + lam * M i₀ := by
    field_simp [hN_ne]
  rwa [hval] at htot

/-- Full `(N + 2)`-parameter GD+WD step. -/
noncomputable def attnGrokFullStep (N T : ℕ) (η lam : ℝ) (s : ℝ × ℝ × (Fin N → ℝ)) :
    ℝ × ℝ × (Fin N → ℝ) :=
  let (β, w, M) := s
  let rbar := attnGrokMeanRes N T β w M
  let p := attnProb T β
  let β' := (1 - η * lam) * β - η * w * p * (1 - p) * rbar
  let w' := (1 - η * lam) * w - η * p * rbar
  let M' := fun i => (1 - η * lam) * M i - (η / (N : ℝ)) * (w * p + M i - 1)
  (β', w', M')

/-- Reduced 3-variable `(β, w, m)` GD+WD step. -/
noncomputable def attnGrokRedStep (N T : ℕ) (η lam : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (β, w, m) := s
  let e := 1 - w * attnProb T β - m
  let p := attnProb T β
  let β' := (1 - η * lam) * β + η * w * p * (1 - p) * e
  let w' := (1 - η * lam) * w + η * p * e
  let m' := (1 - η * lam) * m + (η / (N : ℝ)) * e
  (β', w', m')

/-- Exact `(N + 2) → 3` permutation-symmetry reduction of full GD+WD under uniform `M₀`. -/
theorem attnGrok_fullGD_symmetry_reduction {N T : ℕ} (hN : 0 < N)
    (η lam β₀ w₀ m₀ : ℝ) :
    ∀ t : ℕ,
      let full := (attnGrokFullStep N T η lam)^[t] (β₀, w₀, fun _ => m₀)
      let red := (attnGrokRedStep N T η lam)^[t] (β₀, w₀, m₀)
      full = (red.1, red.2.1, fun _ => red.2.2) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    set red := (attnGrokRedStep N T η lam)^[t] (β₀, w₀, m₀)
    have hmean : attnGrokMeanRes N T red.1 red.2.1 (fun _ => red.2.2) =
        -(1 - red.2.1 * attnProb T red.1 - red.2.2) := by
      unfold attnGrokMeanRes
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne]; ring
    simp only [attnGrokFullStep, attnGrokRedStep, hmean]
    refine Prod.ext (by ring) (Prod.ext (by ring) (funext fun _ => by ring))

/-! ### 2. Exact Pure-Memorization vs. Attention Regularized-Loss Crossover -/

/-- Exact pure-memorization optimum (`β = 0, w = 0`): `m* = 1/(1 + λN)`, loss `λN/(2(1 + λN))`. -/
theorem attnGrok_pure_mem_opt {N T : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam) :
    let mStar := 1 / (1 + lam * (N : ℝ))
    attnGrokLoss N T lam 0 0 (fun _ => mStar) = lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ∧
    attnGrokTestLoss T 0 0 = 1 / 2 ∧
    (∀ M : Fin N → ℝ,
      lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ≤ attnGrokLoss N T lam 0 0 M) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < 1 + lam * (N : ℝ) := by positivity
  refine ⟨?_, by unfold attnGrokTestLoss; ring, ?_⟩
  · unfold attnGrokLoss
    simp only [zero_mul, zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne', hden.ne']; ring
  · intro M
    have hpt : ∀ i : Fin N, lam / (1 + lam * (N : ℝ)) ≤
        (1 / (N : ℝ)) * (M i - 1) ^ 2 + lam * (M i) ^ 2 := by
      intro i
      have hsq : 0 ≤ (1 + lam * (N : ℝ)) * (M i - 1 / (1 + lam * (N : ℝ))) ^ 2 :=
        mul_nonneg hden.le (sq_nonneg _)
      have heq : (1 / (N : ℝ)) * (M i - 1) ^ 2 + lam * (M i) ^ 2 -
          lam / (1 + lam * (N : ℝ)) =
          ((1 + lam * (N : ℝ)) / (N : ℝ)) * (M i - 1 / (1 + lam * (N : ℝ))) ^ 2 := by
        field_simp [hN_pos.ne', hden.ne']; ring
      have hnn : 0 ≤ ((1 + lam * (N : ℝ)) / (N : ℝ)) * (M i - 1 / (1 + lam * (N : ℝ))) ^ 2 := by
        rw [div_mul_eq_mul_div]; exact div_nonneg hsq hN_pos.le
      linarith only [hnn, heq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hpt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    unfold attnGrokLoss
    simp only [zero_mul, zero_add, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    linarith [show lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) =
        (1 / 2) * ((N : ℝ) * (lam / (1 + lam * (N : ℝ)))) by field_simp [hden.ne'],
      show (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (M i - 1) ^ 2 + (lam / 2) * ∑ i : Fin N, (M i) ^ 2 =
        (1 / 2) * (1 / (N : ℝ) * ∑ i : Fin N, (M i - 1) ^ 2 + lam * ∑ i : Fin N, (M i) ^ 2) by
        field_simp [hN_pos.ne']]

/-- Exponential `O((log T)²)` sample-complexity crossover: if `(1 + λN)(B² + (1-δ)⁻²) < δ² N`
with `B = log((1 - δ)(T - 1)/δ)`, then **every** global minimizer strictly generalizes
(`attnGrokTestLoss < δ² / 2`) while pure memorization is stuck at `1 / 2`. -/
theorem attnGrok_global_min_generalizes {N T : ℕ} {lam δ : ℝ}
    (hN : 0 < N) (hT : 2 ≤ T) (hlam : 0 < lam) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcross :
      let B := Real.log ((1 - δ) * ((T : ℝ) - 1) / δ)
      (1 + lam * (N : ℝ)) * (B ^ 2 + (1 / (1 - δ)) ^ 2) < δ ^ 2 * (N : ℝ)) :
    let B := Real.log ((1 - δ) * ((T : ℝ) - 1) / δ)
    attnGrokLoss N T lam B (1 / (1 - δ)) 0 < lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) ∧
    ∀ (β w : ℝ) (M : Fin N → ℝ),
      attnGrokLoss N T lam β w M ≤ attnGrokLoss N T lam B (1 / (1 - δ)) 0 →
      attnGrokTestLoss T β w < δ ^ 2 / 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT' : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hden : 0 < 1 + lam * (N : ℝ) := by positivity
  set B := Real.log ((1 - δ) * ((T : ℝ) - 1) / δ)
  have hexpB : Real.exp B = (1 - δ) * ((T : ℝ) - 1) / δ :=
    Real.exp_log (div_pos (mul_pos (by linarith) (by linarith)) hδ0)
  have hpB : attnProb T B = 1 - δ := by
    unfold attnProb; rw [hexpB]
    have hTm1 : (T : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hδ0.ne', (show 1 - δ ≠ 0 by linarith), hTm1]
    ring
  have hlossB : attnGrokLoss N T lam B (1 / (1 - δ)) 0 =
      (lam / 2) * (B ^ 2 + (1 / (1 - δ)) ^ 2) := by
    unfold attnGrokLoss
    rw [hpB, show (1 / (1 - δ)) * (1 - δ) = 1 by field_simp [(show 1 - δ ≠ 0 by linarith)]]
    simp
  have hlt_mem : attnGrokLoss N T lam B (1 / (1 - δ)) 0 <
      lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) := by
    rw [hlossB, lt_div_iff₀ (mul_pos (by norm_num) hden)]
    have h1 : (lam / 2) * (B ^ 2 + (1 / (1 - δ)) ^ 2) * (2 * (1 + lam * (N : ℝ))) =
        lam * ((1 + lam * (N : ℝ)) * (B ^ 2 + (1 / (1 - δ)) ^ 2)) := by ring
    rw [h1]
    have hδ_sq1 : δ ^ 2 < 1 := by nlinarith only [hδ0, hδ1]
    have hδ_sq : δ ^ 2 * (N : ℝ) < (N : ℝ) := by
      have := mul_lt_mul_of_pos_right hδ_sq1 hN_pos; linarith only [this]
    have hlt := lt_trans hcross hδ_sq
    have := mul_lt_mul_of_pos_left hlt hlam
    linarith only [this]
  refine ⟨hlt_mem, ?_⟩
  intro β w M hle
  -- Eliminate M coordinatewise: (1/(2N))(r_i)² + (λ/2) M_i² ≥ λ/(2(1+λN)) (w p - 1)²
  have hminM : (lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ)))) * (w * attnProb T β - 1) ^ 2 ≤
      attnGrokLoss N T lam β w M := by
    set c := 1 - w * attnProb T β
    have hpt : ∀ i : Fin N, lam / (1 + lam * (N : ℝ)) * c ^ 2 ≤
        (1 / (N : ℝ)) * (M i - c) ^ 2 + lam * (M i) ^ 2 := by
      intro i
      have hsq : 0 ≤ (1 + lam * (N : ℝ)) * (M i - c / (1 + lam * (N : ℝ))) ^ 2 :=
        mul_nonneg hden.le (sq_nonneg _)
      have heq : (1 / (N : ℝ)) * (M i - c) ^ 2 + lam * (M i) ^ 2 -
          lam / (1 + lam * (N : ℝ)) * c ^ 2 =
          ((1 + lam * (N : ℝ)) / (N : ℝ)) * (M i - c / (1 + lam * (N : ℝ))) ^ 2 := by
        field_simp [hN_pos.ne', hden.ne']; ring
      have hnn : 0 ≤ ((1 + lam * (N : ℝ)) / (N : ℝ)) * (M i - c / (1 + lam * (N : ℝ))) ^ 2 := by
        rw [div_mul_eq_mul_div]; exact div_nonneg hsq hN_pos.le
      linarith only [hnn, heq]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hpt i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hsum_eq : ∑ i : Fin N, (w * attnProb T β + M i - 1) ^ 2 =
        ∑ i : Fin N, (M i - c) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; simp only [c]; ring
    have hc2 : c ^ 2 = (w * attnProb T β - 1) ^ 2 := by simp only [c]; ring
    unfold attnGrokLoss
    rw [hsum_eq]
    have hbw : 0 ≤ (lam / 2) * (β ^ 2 + w ^ 2) := by positivity
    linarith [show (lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ)))) * (w * attnProb T β - 1) ^ 2 =
        (1 / 2) * ((N : ℝ) * (lam / (1 + lam * (N : ℝ)) * c ^ 2)) by
        rw [hc2]; field_simp [hden.ne'],
      show (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (M i - c) ^ 2 + (lam / 2) * ∑ i : Fin N, (M i) ^ 2 =
        (1 / 2) * (1 / (N : ℝ) * ∑ i : Fin N, (M i - c) ^ 2 + lam * ∑ i : Fin N, (M i) ^ 2) by
        field_simp [hN_pos.ne']]
  have hcomb : (lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ)))) * (w * attnProb T β - 1) ^ 2 ≤
      (lam / 2) * (B ^ 2 + (1 / (1 - δ)) ^ 2) := by
    rw [← hlossB]; exact le_trans hminM hle
  have hsq_lt : (w * attnProb T β - 1) ^ 2 < δ ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hcross (show 0 < lam / (2 * (1 + lam * (N : ℝ))) by positivity)
    have hlhs := lt_of_le_of_lt hcomb (by
      calc (lam / 2) * (B ^ 2 + (1 / (1 - δ)) ^ 2)
          = (lam / (2 * (1 + lam * (N : ℝ)))) *
              ((1 + lam * (N : ℝ)) * (B ^ 2 + (1 / (1 - δ)) ^ 2)) := by
            field_simp [hden.ne']
        _ < (lam / (2 * (1 + lam * (N : ℝ)))) * (δ ^ 2 * (N : ℝ)) := hmul
        _ = (lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ)))) * δ ^ 2 := by ring)
    have hfac_pos : 0 < lam * (N : ℝ) / (2 * (1 + lam * (N : ℝ))) := by positivity
    exact (mul_lt_mul_iff_of_pos_left hfac_pos).mp hlhs
  unfold attnGrokTestLoss; linarith

/-! ### 3. Zero-Weight-Decay Permanent Memorization Trap From Exact Zero `(0, 0, 0)` -/

set_option maxHeartbeats 600000 in
/-- Under `λ = 0`, for ALL `T ≥ 4 N`, `N ≥ 1`, `0 < η ≤ N / 2`, starting from exact `(0, 0, 0)`,
the full `(N + 2)`-parameter coupled GD trajectory rapidly memorizes (`L_train → 0` exponentially)
while attention **permanently fails** (`L_test(t) ≥ 9/32` for ALL `t : ℕ`). -/
theorem attnGrok_no_wd_memorization_trap {N T : ℕ} {η : ℝ}
    (hN : 0 < N) (hTN : 4 * N ≤ T) (hη0 : 0 < η) (hηN : η ≤ (N : ℝ) / 2) :
    ∀ t : ℕ,
      let full := (attnGrokFullStep N T η 0)^[t] (0, 0, fun _ => 0)
      attnGrokLoss N T 0 full.1 full.2.1 full.2.2 ≤ (1 / 2) * (1 - η / (N : ℝ)) ^ (2 * t) ∧
      full.1 ≤ 4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2 ∧
      full.2.1 ≤ 2 * (N : ℝ) / (T : ℝ) ∧
      9 / 32 ≤ attnGrokTestLoss T full.1 full.2.1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hT_ge : 4 * (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTN
  have hT2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have h1m_nn : 0 ≤ 1 - η / (N : ℝ) := by
    have : η / (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ hN_pos).mpr (by linarith)
    linarith
  have hinv : ∀ t : ℕ,
      let s := (attnGrokRedStep N T η 0)^[t] (0, 0, 0)
      let e := 1 - s.2.1 * attnProb T s.1 - s.2.2
      0 ≤ s.1 ∧ s.1 ≤ (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * s.2.2 ∧
      0 ≤ s.2.1 ∧ s.2.1 ≤ (2 * (N : ℝ) / (T : ℝ)) * s.2.2 ∧
      0 ≤ s.2.2 ∧ s.2.2 ≤ 1 ∧
      0 ≤ e ∧ e ≤ (1 - η / (N : ℝ)) ^ t := by
    intro t
    induction t with
    | zero =>
      simp
    | succ t ih =>
      obtain ⟨hβ0, hβm, hw0, hwm, hm0, hm1, he0, hee⟩ := ih
      set s := (attnGrokRedStep N T η 0)^[t] (0, 0, 0)
      set e := 1 - s.2.1 * attnProb T s.1 - s.2.2
      set p := attnProb T s.1
      have hp_pos : 0 < p := attnProb_pos hT2 s.1
      have hp_lt1 : p < 1 := attnProb_lt_one hT2 s.1
      have hβ_le_q : s.1 ≤ 1 / 4 := by
        have hNT : (N : ℝ) / (T : ℝ) ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
        calc s.1 ≤ (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * s.2.2 := hβm
          _ ≤ (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * 1 := by
              exact mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ = 4 * ((N : ℝ) / (T : ℝ)) ^ 2 := by ring
          _ ≤ 4 * (1 / 4) ^ 2 := by
              gcongr
          _ = 1 / 4 := by norm_num
      have hp_le : p ≤ 2 / (T : ℝ) := attnProb_le_two_div_T hT2 hβ_le_q
      have hw_le : s.2.1 ≤ 2 * (N : ℝ) / (T : ℝ) :=
        le_trans hwm (by simpa using mul_le_mul_of_nonneg_left hm1 (by positivity))
      set s' := attnGrokRedStep N T η 0 s
      have hβ'_eq : s'.1 = s.1 + η * s.2.1 * p * (1 - p) * e := by
        simp only [s', attnGrokRedStep, e, p]; ring
      have hw'_eq : s'.2.1 = s.2.1 + η * p * e := by
        simp only [s', attnGrokRedStep, e, p]; ring
      have hm'_eq : s'.2.2 = s.2.2 + (η / (N : ℝ)) * e := by
        simp only [s', attnGrokRedStep, e]; ring
      have hβ'0 : 0 ≤ s'.1 := by
        rw [hβ'_eq]; exact add_nonneg hβ0 (by positivity [show 0 ≤ 1 - p by linarith])
      have hw'0 : 0 ≤ s'.2.1 := by rw [hw'_eq]; exact add_nonneg hw0 (by positivity)
      have hm'0 : 0 ≤ s'.2.2 := by rw [hm'_eq]; exact add_nonneg hm0 (by positivity)
      have hw'm : s'.2.1 ≤ (2 * (N : ℝ) / (T : ℝ)) * s'.2.2 := by
        rw [hw'_eq, hm'_eq, mul_add]
        have hstep : η * p * e ≤ (2 * (N : ℝ) / (T : ℝ)) * ((η / (N : ℝ)) * e) := by
          have : (2 * (N : ℝ) / (T : ℝ)) * ((η / (N : ℝ)) * e) = η * (2 / (T : ℝ)) * e := by
            field_simp [hN_pos.ne']
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hη0.le) he0
        linarith
      have hβ'm : s'.1 ≤ (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * s'.2.2 := by
        rw [hβ'_eq, hm'_eq, mul_add]
        have hstep : η * s.2.1 * p * (1 - p) * e ≤
            (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * ((η / (N : ℝ)) * e) := by
          have heq : (4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2) * ((η / (N : ℝ)) * e) =
              η * (2 * (N : ℝ) / (T : ℝ)) * (2 / (T : ℝ)) * e := by
            field_simp [hN_pos.ne']; ring
          rw [heq]
          have h1 : s.2.1 * p * (1 - p) ≤ (2 * (N : ℝ) / (T : ℝ)) * (2 / (T : ℝ)) := by
            calc s.2.1 * p * (1 - p) ≤ s.2.1 * p * 1 := by
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = s.2.1 * p := mul_one _
              _ ≤ (2 * (N : ℝ) / (T : ℝ)) * (2 / (T : ℝ)) :=
                  mul_le_mul hw_le hp_le hp_pos.le (by positivity)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hη0.le) he0
          linarith
        linarith
      -- Bound p' - p using MVT on attnProb (derivative p(1-p) ≤ p ≤ 2/T on [s.1, s'.1])
      have hΔβ_nn : 0 ≤ s'.1 - s.1 := by
        rw [hβ'_eq]; linarith [show 0 ≤ η * s.2.1 * p * (1 - p) * e by
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw0) hp_pos.le) (by linarith)) he0]
      have hΔβ_le : s'.1 - s.1 ≤ (η * s.2.1 * (2 / (T : ℝ))) * e := by
        rw [hβ'_eq]
        have h1' : s.2.1 * p * (1 - p) ≤ s.2.1 * (2 / (T : ℝ)) := by
          calc s.2.1 * p * (1 - p) ≤ s.2.1 * p * 1 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = s.2.1 * p := mul_one _
            _ ≤ s.2.1 * (2 / (T : ℝ)) := mul_le_mul_of_nonneg_left hp_le hw0
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hη0.le) he0]
      have hΔp_nn : 0 ≤ attnProb T s'.1 - p := by
        have hmono : Monotone (attnProb T) :=
          monotone_of_deriv_nonneg (fun b => (hasDerivAt_attnProb hT2 b).differentiableAt)
            (fun b => by
              rw [(hasDerivAt_attnProb hT2 b).deriv]
              exact mul_nonneg (attnProb_pos hT2 b).le (by linarith [attnProb_lt_one hT2 b]))
        linarith [hmono (show s.1 ≤ s'.1 by linarith)]
      have hΔp_le : attnProb T s'.1 - p ≤ (1 / 4) * (s'.1 - s.1) := by
        have hbound : ∀ b ∈ (Set.univ : Set ℝ), ‖deriv (attnProb T) b‖ ≤ 1 / 4 := fun b _ => by
          rw [(hasDerivAt_attnProb hT2 b).deriv, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (attnProb_pos hT2 b).le (by linarith [attnProb_lt_one hT2 b]))]
          nlinarith [sq_nonneg (attnProb T b - 1 / 2)]
        have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 1 / 4)
          (fun b _ => (hasDerivAt_attnProb hT2 b).differentiableAt)
          hbound convex_univ (Set.mem_univ s.1) (Set.mem_univ s'.1)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΔp_nn, abs_of_nonneg hΔβ_nn] at hmv
        exact hmv
      -- Bound residual e' = e - (η/N) e - η p² e - w'(p' - p) ∈ [0, (1 - η/N) e]
      set e' := 1 - s'.2.1 * attnProb T s'.1 - s'.2.2
      have he'_eq : e' = e - ((η / (N : ℝ)) * e + η * p ^ 2 * e +
          s'.2.1 * (attnProb T s'.1 - p)) := by
        simp only [e', e, hw'_eq, hm'_eq]; ring
      have he'_le : e' ≤ (1 - η / (N : ℝ)) * e := by
        have ht1 : 0 ≤ η * p ^ 2 * e := by positivity
        have ht2 : 0 ≤ s'.2.1 * (attnProb T s'.1 - p) := mul_nonneg hw'0 hΔp_nn
        linarith [he'_eq]
      have hNT : (N : ℝ) / (T : ℝ) ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
      have hinc_le : η * p ^ 2 * e + s'.2.1 * (attnProb T s'.1 - p) ≤ (η / (N : ℝ)) * e := by
        have hpart1 : p ^ 2 ≤ 1 / (4 * (N : ℝ)) := by
          calc p ^ 2 ≤ (2 / (T : ℝ)) ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le 2
            _ = 4 / (T : ℝ) ^ 2 := by ring
            _ ≤ 4 / (4 * (N : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (pow_le_pow_left₀ (by positivity) hT_ge 2)
            _ = 1 / (4 * (N : ℝ) ^ 2) := by ring
            _ ≤ 1 / (4 * (N : ℝ)) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                nlinarith
        have hpart2 : s'.2.1 * (attnProb T s'.1 - p) ≤ (η / (4 * (N : ℝ))) * e := by
          have hw'_le : s'.2.1 ≤ 1 := by
            have h1 : s'.2.1 ≤ 2 * (N : ℝ) / (T : ℝ) * (s.2.2 + (η / (N : ℝ)) * e) := by
              rwa [← hm'_eq]
            have hm'le2 : s.2.2 + (η / (N : ℝ)) * e ≤ 2 := by
              have : (η / (N : ℝ)) * e ≤ 1 := by
                have h1 : η / (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ hN_pos).mpr (by linarith)
                have h2 : e ≤ 1 := by linarith [mul_nonneg hw0 hp_pos.le]
                nlinarith
              linarith
            calc s'.2.1 ≤ (2 * (N : ℝ) / (T : ℝ)) * 2 :=
                  le_trans h1 (mul_le_mul_of_nonneg_left hm'le2 (by positivity))
              _ = 4 * ((N : ℝ) / (T : ℝ)) := by ring
              _ ≤ 1 := by linarith
          calc s'.2.1 * (attnProb T s'.1 - p)
              ≤ 1 * ((1 / 4) * (s'.1 - s.1)) :=
                mul_le_mul hw'_le hΔp_le hΔp_nn (by norm_num)
            _ ≤ (1 / 4) * ((η * s.2.1 * (2 / (T : ℝ))) * e) := by linarith
            _ ≤ (1 / 4) * ((η * (2 * (N : ℝ) / (T : ℝ)) * (2 / (T : ℝ))) * e) := by
                gcongr
            _ = η * ((N : ℝ) / (T : ℝ) ^ 2) * e := by ring
            _ ≤ η * (1 / (4 * (N : ℝ))) * e := by
                have hNT2 : (N : ℝ) / (T : ℝ) ^ 2 ≤ 1 / (4 * (N : ℝ)) := by
                  rw [div_le_div_iff₀ (sq_pos_of_pos hT_pos) (by positivity)]
                  have hTsq : (4 * (N : ℝ)) ^ 2 ≤ (T : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hT_ge 2
                  linarith only [hTsq, sq_nonneg (N : ℝ)]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNT2 hη0.le) he0
            _ = (η / (4 * (N : ℝ))) * e := by ring
        have hp1_mul : η * p ^ 2 * e ≤ (η / (4 * (N : ℝ))) * e := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpart1 hη0.le) he0
          linarith [show η * (1 / (4 * (N : ℝ))) * e = (η / (4 * (N : ℝ))) * e by ring]
        have : (η / (4 * (N : ℝ))) * e + (η / (4 * (N : ℝ))) * e = (η / (2 * (N : ℝ))) * e := by ring
        have hhalf : (η / (2 * (N : ℝ))) * e ≤ (η / (N : ℝ)) * e := by
          apply mul_le_mul_of_nonneg_right _ he0
          exact div_le_div_of_nonneg_left hη0.le hN_pos (by linarith)
        linarith
      have he'0 : 0 ≤ e' := by
        have h2η : 2 * (η / (N : ℝ)) ≤ 1 := by
          have h1 : η / (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ hN_pos).mpr (by linarith only [hηN])
          linarith only [h1]
        have h2e := mul_le_mul_of_nonneg_right h2η he0
        linarith only [he'_eq, hinc_le, h2e]
      have hm'1 : s'.2.2 ≤ 1 := by
        have : s'.2.1 * attnProb T s'.1 ≥ 0 := mul_nonneg hw'0 (attnProb_pos hT2 s'.1).le
        linarith [show e' = 1 - s'.2.1 * attnProb T s'.1 - s'.2.2 from rfl]
      have he'_pow : e' ≤ (1 - η / (N : ℝ)) ^ (t + 1) := by
        rw [pow_succ']
        exact le_trans he'_le (mul_le_mul_of_nonneg_left hee h1m_nn)
      rw [Function.iterate_succ_apply']
      exact ⟨hβ'0, hβ'm, hw'0, hw'm, hm'0, hm'1, he'0, he'_pow⟩
  intro t
  change attnGrokLoss N T 0 ((attnGrokFullStep N T η 0)^[t] (0, 0, fun _ => 0)).1 _ _ ≤ _ ∧ _ ∧ _ ∧ _
  have hred0 := attnGrok_fullGD_symmetry_reduction (N := N) (T := T) hN η 0 0 0 0 t
  rw [hred0]
  obtain ⟨hβ0, hβm, hw0, hwm, hm0, hm1, he0, hee⟩ := hinv t
  set s := (attnGrokRedStep N T η 0)^[t] (0, 0, 0)
  have hβ_le : s.1 ≤ 4 * (N : ℝ) ^ 2 / (T : ℝ) ^ 2 :=
    le_trans hβm (by simpa using mul_le_mul_of_nonneg_left hm1 (by positivity))
  have hw_le : s.2.1 ≤ 2 * (N : ℝ) / (T : ℝ) :=
    le_trans hwm (by simpa using mul_le_mul_of_nonneg_left hm1 (by positivity))
  have hloss : attnGrokLoss N T 0 s.1 s.2.1 (fun _ => s.2.2) ≤
      (1 / 2) * (1 - η / (N : ℝ)) ^ (2 * t) := by
    unfold attnGrokLoss
    simp only [zero_div, zero_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsimp : 1 / (2 * (N : ℝ)) * ((N : ℝ) * (s.2.1 * attnProb T s.1 + s.2.2 - 1) ^ 2) =
        (1 / 2) * (1 - s.2.1 * attnProb T s.1 - s.2.2) ^ 2 := by
      field_simp [hN_pos.ne']; ring
    rw [hsimp]
    have hsq := pow_le_pow_left₀ he0 hee 2
    rw [← pow_mul, mul_comm t 2] at hsq
    linarith
  have hNT : (N : ℝ) / (T : ℝ) ≤ 1 / 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  have hβ_q : s.1 ≤ 1 / 4 := by
    calc s.1 ≤ 4 * ((N : ℝ) / (T : ℝ)) ^ 2 := by convert hβ_le using 1; ring
      _ ≤ 4 * (1 / 4) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  have hp_le : attnProb T s.1 ≤ 2 / (T : ℝ) := attnProb_le_two_div_T hT2 hβ_q
  have hwp_le : s.2.1 * attnProb T s.1 ≤ 1 / 4 := by
    calc s.2.1 * attnProb T s.1
        ≤ (2 * (N : ℝ) / (T : ℝ)) * (2 / (T : ℝ)) :=
          mul_le_mul hw_le hp_le (attnProb_pos hT2 s.1).le (by positivity)
      _ = 4 * ((N : ℝ) / (T : ℝ)) * (1 / (T : ℝ)) := by ring
      _ ≤ 4 * (1 / 4) * (1 / 4) := by
          have hT4 : (4 : ℝ) ≤ (T : ℝ) := by
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
          have h1T : 1 / (T : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT4
          gcongr
      _ = 1 / 4 := by norm_num
  have htest : 9 / 32 ≤ attnGrokTestLoss T s.1 s.2.1 := by
    unfold attnGrokTestLoss
    nlinarith [mul_nonneg hw0 (attnProb_pos hT2 s.1).le]
  exact ⟨hloss, hβ_le, hw_le, htest⟩

/-! ### 4. Universal `λ > 0` Stationary-Point Generalization Theorem -/

/-- **Zero-saddle-trap theorem for `λ > 0`**: at **EVERY** critical point `(β, w, M)` of the full
`(N + 2)`-parameter coupled loss (NO symmetry or sign assumption!), all memorizers equalize
(`M i = M j`), all variables are strictly positive (`β, w, M i, e > 0`), `w * p_T(β) / m = N * p_T(β)²`,
and `w * p_T(β) > N / (T² (1 + λ N) + N)` while `m < T² / (T² (1 + λ N) + N)`. -/
theorem attnGrok_every_crit_pt_generalizes {N T : ℕ} {lam β w : ℝ} {M : Fin N → ℝ}
    (hN : 0 < N) (hT : 2 ≤ T) (hlam : 0 < lam)
    (hβ : w * (attnProb T β * (1 - attnProb T β)) * attnGrokMeanRes N T β w M + lam * β = 0)
    (hw : attnProb T β * attnGrokMeanRes N T β w M + lam * w = 0)
    (hM : ∀ i : Fin N, (1 / (N : ℝ)) * (w * attnProb T β + M i - 1) + lam * M i = 0) :
    ∃ m : ℝ,
      (∀ i, M i = m) ∧
      0 < β ∧ 0 < w ∧ 0 < m ∧
      w * attnProb T β = (N : ℝ) * (attnProb T β) ^ 2 * m ∧
      (N : ℝ) / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ)) < w * attnProb T β ∧
      m < (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden : 0 < 1 + lam * (N : ℝ) := by positivity
  set p := attnProb T β
  have hp_pos : 0 < p := attnProb_pos hT β
  have hp_lt1 : p < 1 := attnProb_lt_one hT β
  -- Step 1: all memorizers equalize automatically
  set m := (1 - w * p) / (1 + lam * (N : ℝ))
  have hM_eq : ∀ i : Fin N, M i = m := by
    intro i
    have hi := hM i
    have hmul : (1 + lam * (N : ℝ)) * M i = 1 - w * p := by
      field_simp [hN_pos.ne'] at hi; linarith
    exact (eq_div_iff hden.ne').mpr (by linarith)
  -- Step 2: express mean residual e = -r̄ = λ N m and w = N p m
  have hrbar : attnGrokMeanRes N T β w M = -(lam * (N : ℝ) * m) := by
    unfold attnGrokMeanRes
    simp only [hM_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (1 + lam * (N : ℝ)) * m = 1 - w * p := mul_div_cancel₀ _ hden.ne'
    field_simp [hN_pos.ne']; linarith
  have hw_eq : w = (N : ℝ) * p * m := by
    rw [hrbar] at hw
    have : lam * (w - (N : ℝ) * p * m) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hlam.ne']
  -- Step 3: strict positivity of m, w, β
  have hm_pos : 0 < m := by
    have hsum : (1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2) * m = 1 := by
      have h1 : (1 + lam * (N : ℝ)) * m = 1 - w * p := mul_div_cancel₀ _ hden.ne'
      rw [hw_eq] at h1; linarith
    have hcoeff : 0 < 1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2 := by positivity
    nlinarith
  have hw_pos : 0 < w := by rw [hw_eq]; positivity
  have hβ_pos : 0 < β := by
    rw [hrbar] at hβ
    have : lam * β = w * p * (1 - p) * (lam * (N : ℝ) * m) := by linarith
    have hrhs : 0 < w * p * (1 - p) * (lam * (N : ℝ) * m) :=
      mul_pos (mul_pos (mul_pos hw_pos hp_pos) (by linarith)) (by positivity)
    nlinarith
  -- Step 4: exact ratio & universal T²/(T²(1+λN)+N) bounds
  have hwp_eq : w * p = (N : ℝ) * p ^ 2 * m := by rw [hw_eq]; ring
  have hsum : (1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2) * m = 1 := by
    have h1 : (1 + lam * (N : ℝ)) * m = 1 - w * p := mul_div_cancel₀ _ hden.ne'
    rw [hwp_eq] at h1; linarith
  have hp_gt : 1 / (T : ℝ) < p := attnProb_gt_inv_T hT hβ_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hp2_gt : 1 / (T : ℝ) ^ 2 < p ^ 2 := by
    have := pow_lt_pow_left₀ hp_gt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [div_pow, one_pow] at this
  have hD_pos : 0 < (T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ) := by positivity
  have hC_pos : 0 < 1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2 := by positivity
  have hm_lt : m < (T : ℝ) ^ 2 / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ)) := by
    rw [show m = 1 / (1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2) by
      exact (eq_div_iff hC_pos.ne').mpr (by linarith)]
    rw [div_lt_div_iff₀ hC_pos hD_pos]
    have := mul_lt_mul_of_pos_left hp2_gt (mul_pos (sq_pos_of_pos hT_pos) hN_pos)
    have hsimp : (T : ℝ) ^ 2 * (N : ℝ) * (1 / (T : ℝ) ^ 2) = (N : ℝ) := by
      field_simp [hT_pos.ne']
    nlinarith
  have hwp_gt : (N : ℝ) / ((T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) + (N : ℝ)) < w * p := by
    rw [hwp_eq, show (N : ℝ) * p ^ 2 * m =
      (N : ℝ) * p ^ 2 / (1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2) by
      rw [show m = 1 / (1 + lam * (N : ℝ) + (N : ℝ) * p ^ 2) by
        exact (eq_div_iff hC_pos.ne').mpr (by linarith)]; ring]
    rw [div_lt_div_iff₀ hD_pos hC_pos]
    have := mul_lt_mul_of_pos_left hp2_gt (mul_pos (mul_pos hN_pos (sq_pos_of_pos hT_pos)) hden)
    have hsimp : (N : ℝ) * (T : ℝ) ^ 2 * (1 + lam * (N : ℝ)) * (1 / (T : ℝ) ^ 2) =
        (N : ℝ) * (1 + lam * (N : ℝ)) := by field_simp [hT_pos.ne']
    nlinarith
  exact ⟨m, hM_eq, hβ_pos, hw_pos, hm_pos, hwp_eq, hwp_gt, hm_lt⟩

/-! ### 5. Concrete Quantitative Separation Witness -/

/-- Three-way quantitative Grokking witness:
1. `λ = 0` (`N = 1, T = 4, η = 1/2`): exponential memorization `≤ ½ (1/2)^{2t} → 0` while
   `testLoss(t) ≥ 9/32` forever;
2. `λ = 1/1600` (`N = 160, T = 4`): **every** critical point of the full `162`-parameter loss
   generalizes (`w * p_T > 9/10`, `m < 1/10`, `testLoss < 1/200`);
3. `λ = 1/1000` (`N = 1000, T = 4, δ = 1/5`): global-min crossover `L_attn < L_mem*` and
   `testLoss < 1/50`. -/
theorem d43_attention_grokking_witness :
    (∀ t : ℕ,
      let full := (attnGrokFullStep 1 4 (1 / 2) 0)^[t] (0, 0, fun _ => 0)
      attnGrokLoss 1 4 0 full.1 full.2.1 full.2.2 ≤ (1 / 2) * (1 / 2 : ℝ) ^ (2 * t) ∧
      9 / 32 ≤ attnGrokTestLoss 4 full.1 full.2.1) ∧
    (∀ (β w : ℝ) (M : Fin 160 → ℝ),
      w * (attnProb 4 β * (1 - attnProb 4 β)) * attnGrokMeanRes 160 4 β w M +
        (1 / 1600 : ℝ) * β = 0 →
      attnProb 4 β * attnGrokMeanRes 160 4 β w M + (1 / 1600 : ℝ) * w = 0 →
      (∀ i, (1 / (160 : ℝ)) * (w * attnProb 4 β + M i - 1) + (1 / 1600 : ℝ) * M i = 0) →
      9 / 10 < w * attnProb 4 β ∧ attnGrokTestLoss 4 β w < 1 / 200) ∧
    (let B := Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ))
     attnGrokLoss 1000 4 (1 / 1000) B (5 / 4) 0 < (1 / 1000 : ℝ) * 1000 / (2 * (1 + (1 / 1000 : ℝ) * 1000)) ∧
     ∀ (β w : ℝ) (M : Fin 1000 → ℝ),
       attnGrokLoss 1000 4 (1 / 1000) β w M ≤ attnGrokLoss 1000 4 (1 / 1000) B (5 / 4) 0 →
       attnGrokTestLoss 4 β w < 1 / 50) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have h := attnGrok_no_wd_memorization_trap (N := 1) (T := 4) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) t
    have h1 := h.1
    rw [show (1 : ℝ) - (1 / 2 : ℝ) / ((1 : ℕ) : ℝ) = 1 / 2 by norm_num] at h1
    exact ⟨h1, h.2.2.2⟩
  · intro β w M hβ hw hM
    obtain ⟨m, _, _, _, _, _, hwp_gt, _⟩ :=
      attnGrok_every_crit_pt_generalizes (N := 160) (T := 4) (lam := 1 / 1600)
        (by norm_num) (by norm_num) (by norm_num) hβ hw hM
    have hnum : (9 / 10 : ℝ) < (160 : ℝ) / ((4 : ℝ) ^ 2 * (1 + (1 / 1600 : ℝ) * 160) + 160) := by
      norm_num
    have hwp_gt' : (9 / 10 : ℝ) < w * attnProb 4 β := lt_trans hnum hwp_gt
    -- Also w * p < 1 because 1 - w*p = (1 + λN) m > 0!
    have hwp_lt1 : w * attnProb 4 β < 1 := by
      have h1 : ∀ i : Fin 160, M i = (1 - w * attnProb 4 β) / (1 + (1 / 1600 : ℝ) * 160) := by
        intro i; have hi := hM i; rw [eq_div_iff (by norm_num : (1 + (1 / 1600 : ℝ) * 160) ≠ 0)]; linarith
      obtain ⟨m', hm'_eq, _, _, hm'_pos, _, _, _⟩ :=
        attnGrok_every_crit_pt_generalizes (N := 160) (T := 4) (lam := 1 / 1600)
          (by norm_num) (by norm_num) (by norm_num) hβ hw hM
      have h0 := h1 ⟨0, by norm_num⟩
      rw [hm'_eq ⟨0, by norm_num⟩] at h0
      have : 0 < (1 - w * attnProb 4 β) / (1 + (1 / 1600 : ℝ) * 160) := by linarith
      have hden_pos : (0 : ℝ) < 1 + (1 / 1600 : ℝ) * 160 := by norm_num
      nlinarith [(div_pos_iff_of_pos_right hden_pos).mp this]
    exact ⟨hwp_gt', by unfold attnGrokTestLoss; nlinarith⟩
  · -- log(12) < 3 since 12 < 2^4 < e^3 (using e > 1 + 1 + 1/2 = 5/2 => e^3 > 125/8 = 15.625 > 12!)
    have hlog12_lt : Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ)) < 3 := by
      rw [show (1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ) = 12 by norm_num]
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      have hcube : (5 / 2 : ℝ) ^ 3 ≤ Real.exp 3 := by
        calc (5 / 2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (12 : ℝ) < (5 / 2 : ℝ) ^ 3 by norm_num]
    have hlog12_nn : 0 ≤ Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ)) := by
      apply Real.log_nonneg; norm_num
    have hcross : (1 + (1 / 1000 : ℝ) * (1000 : ℝ)) *
        (Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ)) ^ 2 +
          (1 / (1 - (1 / 5 : ℝ))) ^ 2) < (1 / 5 : ℝ) ^ 2 * (1000 : ℝ) := by
      have hsq : Real.log ((1 - (1 / 5 : ℝ)) * ((4 : ℝ) - 1) / (1 / 5 : ℝ)) ^ 2 < 9 := by
        nlinarith
      nlinarith
    have hres := attnGrok_global_min_generalizes (N := 1000) (T := 4) (lam := 1 / 1000) (δ := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcross
    have h54 : (1 : ℝ) / (1 - (1 / 5 : ℝ)) = 5 / 4 := by norm_num
    have h1000 : ((1000 : ℕ) : ℝ) = (1000 : ℝ) := by norm_num
    have h1 := hres.1
    rw [h54, h1000] at h1
    refine ⟨h1, fun β w M hle => ?_⟩
    have h2 := hres.2 β w M (by rwa [h54])
    linarith

end D43AttnGrok
