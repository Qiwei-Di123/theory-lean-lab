import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# M14 (`M04 × M13 × A01 × A04 × D13` | Deepens `M-4`, `M-5`, `A-1`, `D-4`):
# `GRPO` Group-Relative Advantage Invariance, Max-Entropy Ceiling & Exact Bernoulli `Pinsker` Inequality

Formalizes three foundational RLVR / information-theoretic alignment laws (DeepSeek-R1 / `DPO` bridge):

1. **`GRPO` (DeepSeekMath / DeepSeek-R1) Group-Relative Advantage Law (`grpo_group_advantage_law`)**:
   - For any group of `G ≥ 1` rewards `r : Fin G → ℝ` with mean `μ = (1/G) ∑ r_i` and
     std `σ = √((1/G) ∑ (r_i - μ)²)`, defines `grpoAdv r i = (r_i - μ) / σ`.
   - Proves whenever `σ > 0`:
     - Exact zero-mean centering `∑_i grpoAdv r i = 0`;
     - Exact unit-variance normalization `(1/G) ∑_i (grpoAdv r i)² = 1`;
     - **Exact affine shift & positive-scale invariance**:
       `∀ a > 0, ∀ b : ℝ, grpoAdv (fun i => a * r i + b) = grpoAdv r`!
     - **Exact binary pass/fail closed form** when `c` of `G` rollouts score `1` and `G - c` score `0`
       (`0 < c < G`): success advantage **`√((G - c) / c)`**, failure advantage **`-√(c / (G - c))`**!
     - **Zero-variance collapse**: when all rewards tie (`∀ i, r i = c₀`), `σ = 0` and `grpoAdv r i = 0`.

2. **Maximum-Entropy Uniform Ceiling (`entropy_uniform_ceiling`)**:
   - For any `K ≥ 1` and positive distribution `p : Fin K → ℝ` (`∀ i, 0 < p i`, `∑ p i = 1`):
     - Exact duality `shannonEnt_m14 p = log K - ∑ p_i log (p_i / (1/K))`;
     - Exact bounds **`0 ≤ shannonEnt_m14 p ≤ log K`** (with `shannonEnt_m14 (fun _ => 1/K) = log K`);
     - **Exact equality characterization**: `shannonEnt_m14 p = log K ↔ ∀ i, p i = 1 / (K : ℝ)`!

3. **Exact Bernoulli `Pinsker` Inequality (`pinsker_kl_lower_bound`)**:
   - For `p, q ∈ (0, 1)`, defines `klBern p q = p log(p/q) + (1-p) log((1-p)/(1-q))`.
   - Proves via exact second-derivative convexity (`g''(t) = (1 - 2t)² / (t(1-t)) ≥ 0`!) that
     **`2 * (p - q)² ≤ klBern p q`** identically for ALL `p, q ∈ (0, 1)` — bounding total-variation
     policy shift `|p - q| ≤ √(KL / 2)` directly from `D13`'s RLHF/DPO KL budget!

4. **Concrete Quantitative Witnesses (`grpo_entropy_pinsker_m14_witness`)**:
   - `GRPO` (`G = 4, c = 1` pass: `r = (1, 0, 0, 0)`): success **`√3`**, failure **`-1/√3`**,
     mean `0`, variance `1`;
   - Entropy (`K = 4`): uniform `= log 4`, skewed `(1/2, 1/4, 1/8, 1/8) = (7/4) log 2 < log 4`;
   - Pinsker (`p = 3/4, q = 1/2`): `1/8 ≤ klBern (3/4) (1/2)`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `GRPO` Group-Relative Advantage Invariance & Binary Closed Form -/

section GRPO

/-- Group mean `(1 / G) ∑ r_i`. -/
noncomputable def groupMean {G : ℕ} (r : Fin G → ℝ) : ℝ :=
  (∑ i : Fin G, r i) / (G : ℝ)

/-- Group variance `(1 / G) ∑ (r_i - μ)²`. -/
noncomputable def groupVar {G : ℕ} (r : Fin G → ℝ) : ℝ :=
  (∑ i : Fin G, (r i - groupMean r) ^ 2) / (G : ℝ)

/-- Group standard deviation `√(groupVar r)`. -/
noncomputable def groupStd {G : ℕ} (r : Fin G → ℝ) : ℝ :=
  Real.sqrt (groupVar r)

/-- `GRPO` normalized advantage `(r_i - μ) / σ` (returns `0` on tied zero-variance groups). -/
noncomputable def grpoAdv {G : ℕ} (r : Fin G → ℝ) (i : Fin G) : ℝ :=
  (r i - groupMean r) / groupStd r

/-- **M14 Theorem 1 (`GRPO` Centering, Unit Variance, Affine Invariance & Binary Rollout Formula)**:
1. Zero-variance collapse: if `∀ i, r i = c₀` (`G ≥ 1`), then `groupVar r = 0`, `groupStd r = 0`,
   and `∀ i, grpoAdv r i = 0`;
2. Whenever `0 < G` and `0 < groupVar r`:
   - `∑ i, grpoAdv r i = 0` and `(∑ i, (grpoAdv r i) ^ 2) / G = 1`;
   - **Exact affine shift & positive-scale invariance**:
     `∀ a > 0, ∀ b : ℝ, grpoAdv (fun i => a * r i + b) = grpoAdv r`!
3. **Exact binary pass/fail closed form** for indicator `r : Fin G → ℝ` (`r i ∈ {0, 1}`) with
   `c = (univ.filter (fun i => r i = 1)).card` satisfying `0 < c < G`:
   - `r i = 1 → grpoAdv r i = √(((G : ℝ) - c) / c)`;
   - `r i = 0 → grpoAdv r i = -√((c : ℝ) / ((G : ℝ) - c))`! -/
theorem grpo_group_advantage_law {G : ℕ} (hG : 0 < G) (r : Fin G → ℝ) :
    ((∀ c₀ : ℝ, (∀ i, r i = c₀) →
        groupVar r = 0 ∧ groupStd r = 0 ∧ ∀ i, grpoAdv r i = 0)) ∧
    (0 < groupVar r →
      (∑ i : Fin G, grpoAdv r i = 0) ∧
      ((∑ i : Fin G, (grpoAdv r i) ^ 2) / (G : ℝ) = 1) ∧
      (∀ a b : ℝ, 0 < a → grpoAdv (fun i => a * r i + b) = grpoAdv r)) ∧
    (∀ (S : Finset (Fin G)), 0 < S.card → S.card < G →
      let rb : Fin G → ℝ := fun i => if i ∈ S then 1 else 0
      let c : ℝ := (S.card : ℝ)
      (∀ i ∈ S, grpoAdv rb i = Real.sqrt (((G : ℝ) - c) / c)) ∧
      (∀ i ∉ S, grpoAdv rb i = -Real.sqrt (c / ((G : ℝ) - c)))) := by
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  refine ⟨?_, ?_, ?_⟩
  · intro c₀ hall
    have hmean : groupMean r = c₀ := by
      unfold groupMean
      have : ∑ i : Fin G, r i = (G : ℝ) * c₀ := by
        calc ∑ i : Fin G, r i = ∑ _i : Fin G, c₀ := Finset.sum_congr rfl fun i _ => hall i
          _ = (G : ℝ) * c₀ := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      rw [this]; field_simp [hGpos.ne']
    have hvar : groupVar r = 0 := by
      unfold groupVar; rw [hmean]
      simp [hall]
    have hstd : groupStd r = 0 := by unfold groupStd; rw [hvar, Real.sqrt_zero]
    exact ⟨hvar, hstd, fun i => by unfold grpoAdv; rw [hstd, div_zero]⟩
  · intro hvp
    have hσ : 0 < groupStd r := Real.sqrt_pos.mpr hvp
    have hsum0 : ∑ i : Fin G, grpoAdv r i = 0 := by
      unfold grpoAdv
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (∑ i : Fin G, r i) - (G : ℝ) * groupMean r = 0 := by
        unfold groupMean; field_simp [hGpos.ne']; ring
      rw [this, zero_div]
    have hvar1 : (∑ i : Fin G, (grpoAdv r i) ^ 2) / (G : ℝ) = 1 := by
      unfold grpoAdv
      simp only [div_pow, ← Finset.sum_div]
      rw [show (∑ i : Fin G, (r i - groupMean r) ^ 2) / groupStd r ^ 2 / (G : ℝ) =
          groupVar r / groupStd r ^ 2 by unfold groupVar; ring]
      rw [groupStd, Real.sq_sqrt hvp.le, div_self hvp.ne']
    refine ⟨hsum0, hvar1, ?_⟩
    intro a b ha
    have hmean_aff : groupMean (fun i => a * r i + b) = a * groupMean r + b := by
      unfold groupMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hGpos.ne']
    have hvar_aff : groupVar (fun i => a * r i + b) = a ^ 2 * groupVar r := by
      unfold groupVar; rw [hmean_aff]
      rw [show ∑ i : Fin G, (a * r i + b - (a * groupMean r + b)) ^ 2 =
          a ^ 2 * ∑ i : Fin G, (r i - groupMean r) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring]
      ring
    have hstd_aff : groupStd (fun i => a * r i + b) = a * groupStd r := by
      unfold groupStd
      rw [hvar_aff, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    ext i
    unfold grpoAdv
    rw [hmean_aff, hstd_aff]
    field_simp [ha.ne', hσ.ne']; ring
  · intro S hc0 hcG rb c
    have hc_pos : 0 < c := Nat.cast_pos.mpr hc0
    have hGc_pos : 0 < (G : ℝ) - c := by
      have : (S.card : ℝ) < (G : ℝ) := by exact_mod_cast hcG
      dsimp only [c]; linarith
    have hmean : groupMean rb = c / (G : ℝ) := by
      unfold groupMean
      have hsum : ∑ i : Fin G, rb i = c := by
        dsimp only [rb, c]
        simp
      rw [hsum]
    have hsum_sq : ∑ i : Fin G, (rb i - groupMean rb) ^ 2 =
        c * ((G : ℝ) - c) / (G : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin G => i ∈ S)]
      have hcard_in : (Finset.univ.filter fun i : Fin G => i ∈ S).card = S.card := by
        simp [Finset.filter_mem_eq_inter]
      have hcard_out : ((Finset.univ.filter fun i : Fin G => i ∉ S).card : ℝ) = (G : ℝ) - c := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i : Fin G => i ∈ S)
        rw [hcard_in, Finset.card_univ, Fintype.card_fin] at htot
        have : (S.card : ℝ) + ((Finset.univ.filter fun i : Fin G => i ∉ S).card : ℝ) = (G : ℝ) := by
          exact_mod_cast htot
        dsimp only [c]; linarith
      have hin : ∑ i ∈ Finset.univ.filter (fun i : Fin G => i ∈ S), (rb i - groupMean rb) ^ 2 =
          c * (1 - c / (G : ℝ)) ^ 2 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin G => i ∈ S), (rb i - groupMean rb) ^ 2
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin G => i ∈ S), (1 - c / (G : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hmean]; simp [rb, (Finset.mem_filter.mp hi).2]
          _ = c * (1 - c / (G : ℝ)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_in]
      have hout : ∑ i ∈ Finset.univ.filter (fun i : Fin G => i ∉ S), (rb i - groupMean rb) ^ 2 =
          ((G : ℝ) - c) * (0 - c / (G : ℝ)) ^ 2 := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin G => i ∉ S), (rb i - groupMean rb) ^ 2
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin G => i ∉ S), (0 - c / (G : ℝ)) ^ 2 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hmean]; simp [rb, (Finset.mem_filter.mp hi).2]
          _ = ((G : ℝ) - c) * (0 - c / (G : ℝ)) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard_out]
      rw [hin, hout]; field_simp [hGpos.ne']; ring
    have hstd : groupStd rb = Real.sqrt (c * ((G : ℝ) - c)) / (G : ℝ) := by
      unfold groupStd groupVar
      rw [hsum_sq, show c * ((G : ℝ) - c) / (G : ℝ) / (G : ℝ) =
          c * ((G : ℝ) - c) / (G : ℝ) ^ 2 by ring]
      rw [Real.sqrt_div (by positivity), Real.sqrt_sq hGpos.le]
    constructor
    · intro i hi
      unfold grpoAdv
      rw [hmean, hstd]; simp only [rb, hi, if_true]
      rw [show 1 - c / (G : ℝ) = ((G : ℝ) - c) / (G : ℝ) by field_simp [hGpos.ne']]
      rw [div_div_div_cancel_right₀ hGpos.ne', Real.sqrt_mul hc_pos.le,
        Real.sqrt_div hGc_pos.le]
      have hsc := Real.sqrt_pos.mpr hc_pos
      have hsGc := Real.sqrt_pos.mpr hGc_pos
      have hsq : Real.sqrt ((G : ℝ) - c) ^ 2 = (G : ℝ) - c := Real.sq_sqrt hGc_pos.le
      field_simp [hsc.ne', hsGc.ne']; linarith
    · intro i hi
      unfold grpoAdv
      rw [hmean, hstd]; simp only [rb, hi, if_false]
      rw [show 0 - c / (G : ℝ) = -c / (G : ℝ) by ring]
      rw [div_div_div_cancel_right₀ hGpos.ne', Real.sqrt_mul hc_pos.le,
        Real.sqrt_div hc_pos.le]
      have hsc := Real.sqrt_pos.mpr hc_pos
      have hsGc := Real.sqrt_pos.mpr hGc_pos
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
      field_simp [hsc.ne', hsGc.ne']; linarith

end GRPO

/-! ### 2. Maximum-Entropy Uniform Ceiling (`A01 × A04 × D13`) -/

section MaxEntropy

/-- Shannon entropy `H(p) = -∑ p_i log p_i`. -/
noncomputable def shannonEnt_m14 {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  -∑ i : Fin K, p i * Real.log (p i)

/-- **M14 Theorem 2 (Exact Maximum-Entropy Uniform Ceiling & Equality iff Uniform)**:
For any `K ≥ 1` and positive distribution `p : Fin K → ℝ` (`∀ i, 0 < p i`, `∑ p i = 1`):
1. Exact KL duality: `shannonEnt_m14 p = log K - ∑ p_i * log (p_i / (1 / K))`;
2. Exact bounds: `0 ≤ shannonEnt_m14 p ∧ shannonEnt_m14 p ≤ Real.log K`;
3. Uniform attainment: `shannonEnt_m14 (fun _ => 1 / K) = Real.log K`;
4. Exact uniqueness: `shannonEnt_m14 p = Real.log K ↔ ∀ i, p i = 1 / (K : ℝ)`! -/
theorem entropy_uniform_ceiling {K : ℕ} (hK : 0 < K) (p : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin K, p i = 1) :
    (shannonEnt_m14 p = Real.log (K : ℝ) - ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ)))) ∧
    (0 ≤ shannonEnt_m14 p ∧ shannonEnt_m14 p ≤ Real.log (K : ℝ)) ∧
    (shannonEnt_m14 (fun _ : Fin K => 1 / (K : ℝ)) = Real.log (K : ℝ)) ∧
    (shannonEnt_m14 p = Real.log (K : ℝ) ↔ ∀ i, p i = 1 / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hq_pos : 0 < (1 : ℝ) / (K : ℝ) := div_pos one_pos hKpos
  have hdual : shannonEnt_m14 p = Real.log (K : ℝ) -
      ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ))) := by
    unfold shannonEnt_m14
    have hconst : Real.log (K : ℝ) = ∑ i : Fin K, p i * Real.log (K : ℝ) := by
      rw [← Finset.sum_mul, hsum, one_mul]
    rw [hconst, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (hp i).ne' hq_pos.ne', one_div, Real.log_inv]
    ring
  have hkl_term : ∀ i : Fin K, p i - 1 / (K : ℝ) ≤ p i * Real.log (p i / (1 / (K : ℝ))) := by
    intro i
    have h := Real.log_le_sub_one_of_pos (div_pos hq_pos (hp i))
    have hinv : Real.log ((1 / (K : ℝ)) / p i) = -Real.log (p i / (1 / (K : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h
    have hmul := mul_le_mul_of_nonneg_left h (hp i).le
    have hsimp : p i * ((1 / (K : ℝ)) / p i - 1) = 1 / (K : ℝ) - p i := by
      field_simp [(hp i).ne']
    linarith
  have hsum_q : ∑ _i : Fin K, (1 : ℝ) / (K : ℝ) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, hKpos.ne']
  have hkl_nn : 0 ≤ ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ))) := by
    calc (0 : ℝ) = ∑ i : Fin K, (p i - 1 / (K : ℝ)) := by
          rw [Finset.sum_sub_distrib, hsum, hsum_q, sub_self]
      _ ≤ ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ))) :=
          Finset.sum_le_sum fun i _ => hkl_term i
  have hH_nn : 0 ≤ shannonEnt_m14 p := by
    unfold shannonEnt_m14
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have hpi_le : p i ≤ 1 := by
      calc p i ≤ ∑ j : Fin K, p j := Finset.single_le_sum (fun j _ => (hp j).le) (Finset.mem_univ i)
        _ = 1 := hsum
    have hlog_le : Real.log (p i) ≤ 0 := Real.log_nonpos (hp i).le hpi_le
    nlinarith [hp i]
  have hunif : shannonEnt_m14 (fun _ : Fin K => 1 / (K : ℝ)) = Real.log (K : ℝ) := by
    unfold shannonEnt_m14
    simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv, hKpos.ne']
  refine ⟨hdual, ⟨hH_nn, by linarith⟩, hunif, ?_⟩
  constructor
  · intro heq
    have hkl0 : ∑ i : Fin K, p i * Real.log (p i / (1 / (K : ℝ))) = 0 := by linarith
    have hdiff0 : ∑ i : Fin K, (p i * Real.log (p i / (1 / (K : ℝ))) - (p i - 1 / (K : ℝ))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hkl0, hsum, hsum_q]; ring
    have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.mpr (hkl_term i)).mp hdiff0
    intro i
    have hi : p i * Real.log (p i / (1 / (K : ℝ))) = p i - 1 / (K : ℝ) :=
      sub_eq_zero.mp (hpt0 i (Finset.mem_univ i))
    by_contra hne
    have hrat_ne : (1 / (K : ℝ)) / p i ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq (hp i).ne').mp h1).symm
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos hq_pos (hp i)) hrat_ne
    have hinv : Real.log ((1 / (K : ℝ)) / p i) = -Real.log (p i / (1 / (K : ℝ))) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict (hp i)
    have hsimp : p i * ((1 / (K : ℝ)) / p i - 1) = 1 / (K : ℝ) - p i := by
      field_simp [(hp i).ne']
    linarith
  · intro hall
    have : p = fun _ => 1 / (K : ℝ) := funext hall
    rw [this, hunif]

end MaxEntropy

/-! ### 3. Exact Bernoulli `Pinsker` Inequality (`D13 × A04`) -/

section Pinsker

/-- Bernoulli KL divergence `p log(p / q) + (1 - p) log((1 - p) / (1 - q))`. -/
noncomputable def klBern (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- **M14 Theorem 3 (Exact Bernoulli `Pinsker` Inequality `2 (p - q)² ≤ KL(p ‖ q)`)**:
For ALL `p, q ∈ (0, 1)`, proved via exact convexity of
`g(t) = klBern t q - 2 (t - q)²` (`g(q) = 0`, `g'(q) = 0`,
`g''(t) = (1 - 2 t)² / (t (1 - t)) ≥ 0` on `(0, 1)`!):
1. Exact first and second derivatives `HasDerivAt`;
2. Exact global bound **`2 * (p - q)² ≤ klBern p q`**! -/
theorem pinsker_kl_lower_bound {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klBern p q := by
  let g : ℝ → ℝ := fun t => klBern t q - 2 * (t - q) ^ 2
  let g' : ℝ → ℝ := fun t => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) - 4 * (t - q)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log (x / q)) (Real.log (t / q) + 1) t := by
      have hl : HasDerivAt (fun x : ℝ => Real.log (x / q)) (t⁻¹) t := by
        have h := (Real.hasDerivAt_log (div_pos ht0 hq0).ne').comp t
          ((hasDerivAt_id t).div_const q)
        convert h using 1; field_simp [ht0.ne', hq0.ne']
      convert (hasDerivAt_id t).mul hl using 1
      dsimp only [id_eq]; field_simp [ht0.ne']
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - q)))
        (-Real.log ((1 - t) / (1 - q)) - 1) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have hl : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - q))) (-(1 - t)⁻¹) t := by
        have h := (Real.hasDerivAt_log (div_pos ht1 (by linarith : 0 < 1 - q)).ne').comp t
          (hsub.div_const (1 - q))
        convert h using 1; field_simp [ht1.ne', (by linarith : 1 - q ≠ 0)]
      convert hsub.mul hl using 1
      field_simp [ht1.ne']; ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * (x - q) ^ 2) (4 * (t - q)) t := by
      have h := (((hasDerivAt_id t).sub_const q).pow 2).const_mul 2
      convert h using 1; dsimp only [id_eq]; ring
    convert (h1.add h2).sub h3 using 1
    dsimp only [g']; ring
  have hg'_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x / q)) t⁻¹ t := by
      have h := (Real.hasDerivAt_log (div_pos ht0 hq0).ne').comp t
        ((hasDerivAt_id t).div_const q)
      convert h using 1; field_simp [ht0.ne', hq0.ne']
    have h2 : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - q))) (-(1 - t)⁻¹) t := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h := (Real.hasDerivAt_log (div_pos ht1 (by linarith : 0 < 1 - q)).ne').comp t
        (hsub.div_const (1 - q))
      convert h using 1; field_simp [ht1.ne', (by linarith : 1 - q ≠ 0)]
    have h3 : HasDerivAt (fun x : ℝ => 4 * (x - q)) 4 t := by
      simpa using ((hasDerivAt_id t).sub_const q).const_mul 4
    convert (h1.sub h2).sub h3 using 1
    field_simp [ht0.ne', ht1.ne']; ring
  have hg'_mono : MonotoneOn g' (Set.Ioo (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun t ht => (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg'_deriv t (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using ht
        rw [(hg'_deriv t hmem).deriv]
        exact div_nonneg (sq_nonneg _) (mul_pos hmem.1 (by linarith [hmem.2])).le)
  have hgq : g q = 0 := by
    simp [g, klBern, div_self hq0.ne', div_self (by linarith : 1 - q ≠ 0)]
  have hg'q : g' q = 0 := by
    simp [g', div_self hq0.ne', div_self (by linarith : 1 - q ≠ 0)]
  have hg_ge : 0 ≤ g p := by
    rcases le_total q p with hqp | hpq
    · have hmono : MonotoneOn g (Set.Icc q p) :=
        monotoneOn_of_deriv_nonneg (convex_Icc q p)
          (fun t ht => (hg_deriv t ⟨lt_of_lt_of_le hq0 ht.1, lt_of_le_of_lt ht.2 hp1⟩).continuousAt.continuousWithinAt)
          (fun t ht => by
            have hmem : t ∈ Set.Ioo q p := by simpa [interior_Icc] using ht
            exact (hg_deriv t ⟨lt_trans hq0 hmem.1, lt_trans hmem.2 hp1⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have hmem : t ∈ Set.Ioo q p := by simpa [interior_Icc] using ht
            have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hq0 hmem.1, lt_trans hmem.2 hp1⟩
            rw [(hg_deriv t htI).deriv]
            have := hg'_mono ⟨hq0, hq1⟩ htI hmem.1.le
            linarith)
      rw [← hgq]
      exact hmono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
    · have hanti : AntitoneOn g (Set.Icc p q) :=
        antitoneOn_of_deriv_nonpos (convex_Icc p q)
          (fun t ht => (hg_deriv t ⟨lt_of_lt_of_le hp0 ht.1, lt_of_le_of_lt ht.2 hq1⟩).continuousAt.continuousWithinAt)
          (fun t ht => by
            have hmem : t ∈ Set.Ioo p q := by simpa [interior_Icc] using ht
            exact (hg_deriv t ⟨lt_trans hp0 hmem.1, lt_trans hmem.2 hq1⟩).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have hmem : t ∈ Set.Ioo p q := by simpa [interior_Icc] using ht
            have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hp0 hmem.1, lt_trans hmem.2 hq1⟩
            rw [(hg_deriv t htI).deriv]
            have := hg'_mono htI ⟨hq0, hq1⟩ hmem.2.le
            linarith)
      rw [← hgq]
      exact hanti ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  dsimp only [g] at hg_ge; linarith

end Pinsker

/-! ### 4. Concrete Quantitative Witnesses (`grpo_entropy_pinsker_m14_witness`) -/

section Witnesses

/-- **M14 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `GRPO` (`G = 4`, 1 success at index `0`, 3 failures): exact success advantage **`√3`**,
   failure advantage **`-1 / √3`**, zero sum, unit variance;
2. Entropy ceiling (`K = 4`): uniform `= log 4`, skewed `(1/2, 1/4, 1/8, 1/8) < log 4`;
3. Bernoulli `Pinsker` (`p = 3/4, q = 1/2`): **`1/8 ≤ klBern (3/4) (1/2)`**. -/
theorem grpo_entropy_pinsker_m14_witness :
    (let rb : Fin 4 → ℝ := fun i => if i ∈ ({⟨0, by norm_num⟩} : Finset (Fin 4)) then 1 else 0;
      grpoAdv rb ⟨0, by norm_num⟩ = Real.sqrt 3 ∧
      grpoAdv rb ⟨1, by norm_num⟩ = -Real.sqrt (1 / 3) ∧
      ∑ i : Fin 4, grpoAdv rb i = 0 ∧
      (∑ i : Fin 4, (grpoAdv rb i) ^ 2) / 4 = 1) ∧
    (shannonEnt_m14 (fun _ : Fin 4 => (1 : ℝ) / 4) = Real.log 4 ∧
      shannonEnt_m14 ![1 / 2, 1 / 4, 1 / 8, 1 / 8] < Real.log 4) ∧
    ((1 : ℝ) / 8 ≤ klBern (3 / 4) (1 / 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro rb
    have hgrpo := (grpo_group_advantage_law (G := 4) (by norm_num) rb).2.2
      ({⟨0, by norm_num⟩} : Finset (Fin 4)) (by simp) (by simp)
    have hpos_var : 0 < groupVar rb := by
      have hm : groupMean rb = 1 / 4 := by
        simp [groupMean, rb]
      unfold groupVar; rw [hm]; simp [rb, Fin.sum_univ_four]; norm_num
    have hnorm := (grpo_group_advantage_law (G := 4) (by norm_num) rb).2.1 hpos_var
    refine ⟨?_, ?_, hnorm.1, hnorm.2.1⟩
    · have h := hgrpo.1 ⟨0, by norm_num⟩ (by simp)
      rw [h]; norm_num
    · have h := hgrpo.2 ⟨1, by norm_num⟩ (by decide)
      rw [h]; norm_num
  · have hent := entropy_uniform_ceiling (K := 4) (by norm_num) ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
      (fun i => by fin_cases i <;> norm_num)
      (by simp [Fin.sum_univ_four]; norm_num)
    refine ⟨by simpa using hent.2.2.1, ?_⟩
    have hne : shannonEnt_m14 ![1 / 2, 1 / 4, 1 / 8, 1 / 8] ≠ Real.log 4 := by
      intro heq
      have hall := hent.2.2.2.mp heq
      have h0 := hall ⟨0, by norm_num⟩
      norm_num at h0
    exact lt_of_le_of_ne (by simpa using hent.2.1.2) hne
  · have hp := pinsker_kl_lower_bound (p := 3 / 4) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at hp ⊢; exact hp

end Witnesses

end TheoryLab.NNSubRiemannian
