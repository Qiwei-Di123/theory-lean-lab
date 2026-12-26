import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# D15 (`D04 × D13 × A01 × A04 × M14 × M15` | Deepens `D-2`, `D-3`, `D-4`):
# Discrete KL Data Processing Inequality, `InfoNCE` Contrastive Margin & Robbins–Monro Harmonic Schedule

Formalizes three core learning-dynamics & information-theoretic pillars:

1. **Discrete Log-Sum Inequality & KL Data Processing Inequality (`log_sum_ineq`, `kl_data_processing_ineq`)**:
   - Proves the discrete log-sum inequality directly from Gibbs's inequality `log x ≤ x - 1`:
     for ANY finite index set `s`, `a_i ≥ 0`, `b_i > 0` with `∑ a_i > 0, ∑ b_i > 0`,
     `(∑ a_i) * log((∑ a_i) / (∑ b_i)) ≤ ∑ a_i * log(a_i / b_i)` (strict if some `a_i > 0` has
     `a_i / b_i ≠ (∑ a_j) / (∑ b_j)`!).
   - Deduces exact nonnegativity `0 ≤ klDiv p q`, exact zero-KL equality `klDiv p p = 0`, and the
     universal finite-alphabet **KL Data Processing Inequality**
     **`klDiv (markovPush T p) (markovPush T q) ≤ klDiv p q`** for ANY row-stochastic Markov
     kernel `T : ι → κ → ℝ` (allowing sparse `T i j = 0` entries as long as pushed masses are `> 0`).

2. **`InfoNCE` Contrastive Loss Margin & Mutual-Information Bound (`infonce_margin_and_mi_bound`)**:
   - Defines `infoNCEProb τ s i₀ = exp(s i₀ / τ) / ∑_j exp(s j / τ)` and
     `infoNCELoss τ s i₀ = -log(infoNCEProb τ s i₀)`.
   - Proves for ALL `K ≥ 1`, `τ > 0`, `s : Fin K → ℝ`, `i₀ : Fin K`:
     - `0 < p_{i₀} ≤ 1`, `0 ≤ infoNCELoss` (strictly `> 0` for `K ≥ 2`), and exact shift invariance;
     - Exact uniform collapse: `(∀ j, s j = s i₀) → p_{i₀} = 1/K ∧ infoNCELoss = log K`;
     - Exact margin bound: `(∀ j ≠ i₀, s i₀ - s j ≥ m) → infoNCELoss ≤ log(1 + (K - 1) e^{-m/τ})`,
       vanishing `→ 0` as `m / τ → ∞`;
     - Exact Oord et al. (2018) MI surrogate identity `log K - infoNCELoss = log(K * p_{i₀})`,
       bounded `≤ log K`, and `≥ 0 ↔ 1/K ≤ p_{i₀}`.

3. **Concrete Robbins–Monro Harmonic Schedule Bounds (`robbins_monro_harmonic_bounds`)**:
   - Complements `D04`'s abstract `∑ η_k = ∞` theorem with exact finite-horizon inequalities:
     - Dyadic divergence: `∀ m : ℕ, 1 + m / 2 ≤ harmonicSum (2 ^ m)` (hence unbounded `→ +∞`);
     - Square-summable ceiling: `∀ T ≥ 1, invSqSum T ≤ 2 - 1 / T ∧ invSqSum T < 2`;
     - Geometric-decay contrast (`0 ≤ γ < 1`): `∑_{k=0}^{T-1} γ^k = (1 - γ^T)/(1 - γ) < 1/(1 - γ)`.

4. **Concrete Quantitative Witnesses (`kl_infonce_rm_d15_witness`)**:
   - Binary symmetric channel (`ε = 1/4`) pushing `p = (4/5, 1/5), q = (1/2, 1/2)` to
     `Tp = (13/20, 7/20), Tq = (1/2, 1/2)` with **strict** KL contraction `D_KL(Tp ‖ Tq) < D_KL(p ‖ q)`;
   - `InfoNCE` (`K = 4, τ = 1, s = (log 3, 0, 0, 0)`) attaining exact tightness `loss = log 2`,
     MI surrogate `= log 2`;
   - Robbins–Monro `m = 4, T = 16`: `3 ≤ H_16` and `∑_{k=1}^{16} 1/k² ≤ 31/16 < 2`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Discrete Log-Sum Inequality & KL Data Processing Inequality (`D13 × M14 × A01`) -/

section KLDataProcessing

/-- Discrete KL divergence `∑_i p_i * log(p_i / q_i)`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- Pushforward of a distribution `p` along a row-stochastic Markov kernel `T : ι → κ → ℝ`. -/
def markovPush {ι κ : Type*} [Fintype ι] (T : ι → κ → ℝ) (p : ι → ℝ) (j : κ) : ℝ :=
  ∑ i : ι, p i * T i j

/-- **Discrete Log-Sum Inequality (with strict-case condition)**:
For any finite set `s`, nonnegative `a`, strictly positive `b`, with positive sums `A = ∑ a_i > 0`
and `B = ∑ b_i > 0`:
1. `A * log(A / B) ≤ ∑_{i ∈ s} a_i * log(a_i / b_i)`;
2. If some `i₀ ∈ s` has `0 < a i₀` and `a i₀ / b i₀ ≠ A / B`, the inequality is **strict**! -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i)
    (hA : 0 < ∑ i ∈ s, a i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) ∧
    ((∃ i₀ ∈ s, 0 < a i₀ ∧ a i₀ / b i₀ ≠ (∑ i ∈ s, a i) / (∑ i ∈ s, b i)) →
      (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) <
        ∑ i ∈ s, a i * Real.log (a i / b i)) := by
  set A : ℝ := ∑ i ∈ s, a i
  set B : ℝ := ∑ i ∈ s, b i
  have hpoint : ∀ i ∈ s,
      a i - (A / B) * b i ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
    intro i hi
    by_cases h0 : a i = 0
    · rw [h0]; simp only [zero_mul, zero_sub, sub_zero, neg_nonpos]
      exact mul_nonneg (div_nonneg hA.le hB.le) (hb i hi).le
    · have hai : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm h0)
      have hbi : 0 < b i := hb i hi
      have hratio_pos : 0 < (b i / B) / (a i / A) :=
        div_pos (div_pos hbi hB) (div_pos hai hA)
      have hgibbs := Real.log_le_sub_one_of_pos hratio_pos
      have hlog_eq : Real.log ((b i / B) / (a i / A)) = Real.log (A / B) - Real.log (a i / b i) := by
        rw [show (b i / B) / (a i / A) = (A / B) / (a i / b i) by field_simp [hA.ne', hB.ne', hai.ne', hbi.ne']]
        exact Real.log_div (div_pos hA hB).ne' (div_pos hai hbi).ne'
      rw [hlog_eq] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs hai.le
      have hrhs : a i * ((b i / B) / (a i / A) - 1) = (A / B) * b i - a i := by
        field_simp [hA.ne', hB.ne', hai.ne']
      rw [hrhs] at hmul
      linarith
  have hsum_lhs : ∑ i ∈ s, (a i - (A / B) * b i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change A - (A / B) * B = 0
    field_simp [hB.ne']; ring
  have hsum_rhs : ∑ i ∈ s, (a i * Real.log (a i / b i) - a i * Real.log (A / B)) =
      (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log (A / B) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  refine ⟨?_, ?_⟩
  · have h := Finset.sum_le_sum hpoint
    rw [hsum_lhs, hsum_rhs] at h
    linarith
  · rintro ⟨i₀, hi₀, ha₀, hne⟩
    have hb₀ : 0 < b i₀ := hb i₀ hi₀
    have hratio_pos : 0 < (b i₀ / B) / (a i₀ / A) :=
      div_pos (div_pos hb₀ hB) (div_pos ha₀ hA)
    have hratio_ne : (b i₀ / B) / (a i₀ / A) ≠ 1 := by
      intro heq
      have h1 : (A / B) / (a i₀ / b i₀) = 1 := by
        rw [← heq]; field_simp [hA.ne', hB.ne', ha₀.ne', hb₀.ne']
      exact hne ((div_eq_one_iff_eq (div_pos ha₀ hb₀).ne').mp h1).symm
    have hgibbs_lt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
    have hlog_eq : Real.log ((b i₀ / B) / (a i₀ / A)) = Real.log (A / B) - Real.log (a i₀ / b i₀) := by
      rw [show (b i₀ / B) / (a i₀ / A) = (A / B) / (a i₀ / b i₀) by field_simp [hA.ne', hB.ne', ha₀.ne', hb₀.ne']]
      exact Real.log_div (div_pos hA hB).ne' (div_pos ha₀ hb₀).ne'
    rw [hlog_eq] at hgibbs_lt
    have hmul_lt := mul_lt_mul_of_pos_left hgibbs_lt ha₀
    have hrhs : a i₀ * ((b i₀ / B) / (a i₀ / A) - 1) = (A / B) * b i₀ - a i₀ := by
      field_simp [hA.ne', hB.ne', ha₀.ne']
    rw [hrhs] at hmul_lt
    have hstrict : a i₀ - (A / B) * b i₀ <
        a i₀ * Real.log (a i₀ / b i₀) - a i₀ * Real.log (A / B) := by linarith
    have h := Finset.sum_lt_sum hpoint ⟨i₀, hi₀, hstrict⟩
    rw [hsum_lhs, hsum_rhs] at h
    linarith

/-- **O15/D15 Theorem 1 (Discrete KL Data Processing Inequality, Nonnegativity & Zero-KL Equality)**:
For ANY finite alphabets `ι, κ`, strictly positive distributions `p, q : ι → ℝ`, and ANY
row-stochastic Markov kernel `T : ι → κ → ℝ` (`T i j ≥ 0`, `∑_j T i j = 1`, pushed masses `> 0`):
1. Zero-KL self-divergence: `klDiv p p = 0`;
2. Gibbs nonnegativity (when `∑ p = ∑ q = 1`): `0 ≤ klDiv p q`;
3. Exact **KL Data Processing Inequality**: `klDiv (markovPush T p) (markovPush T q) ≤ klDiv p q`! -/
theorem kl_data_processing_ineq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : ι → κ → ℝ) (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hT_nn : ∀ i j, 0 ≤ T i j)
    (hT_row : ∀ i, ∑ j : κ, T i j = 1)
    (hTp : ∀ j, 0 < markovPush T p j)
    (hTq : ∀ j, 0 < markovPush T q j) :
    klDiv p p = 0 ∧
    (∑ i : ι, p i = ∑ i : ι, q i → 0 ≤ klDiv p q) ∧
    klDiv (markovPush T p) (markovPush T q) ≤ klDiv p q := by
  refine ⟨?_, ?_, ?_⟩
  · unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (hp i).ne', Real.log_one, mul_zero]
  · intro hsum
    rcases isEmpty_or_nonempty ι with hE | ⟨⟨i₀⟩⟩
    · simp [klDiv]
    · have hsum_p : 0 < ∑ i : ι, p i :=
        lt_of_lt_of_le (hp i₀) (Finset.single_le_sum (fun k _ => (hp k).le) (Finset.mem_univ i₀))
      have hsum_q : 0 < ∑ i : ι, q i := by linarith
      have hls := (log_sum_ineq Finset.univ p q (fun i _ => (hp i).le) (fun i _ => hq i) hsum_p hsum_q).1
      rw [hsum, div_self hsum_q.ne', Real.log_one, mul_zero] at hls
      exact hls
  · have hcol : ∀ j : κ,
        markovPush T p j * Real.log (markovPush T p j / markovPush T q j) ≤
          ∑ i : ι, (p i * T i j) * Real.log (p i / q i) := by
      intro j
      let sj : Finset ι := Finset.univ.filter fun i => 0 < T i j
      have ha_sum : ∑ i ∈ sj, p i * T i j = markovPush T p j := by
        unfold markovPush
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have h0 : T i j = 0 := by
          simp only [sj, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          linarith [hT_nn i j]
        simp [h0]
      have hb_sum : ∑ i ∈ sj, q i * T i j = markovPush T q j := by
        unfold markovPush
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have h0 : T i j = 0 := by
          simp only [sj, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          linarith [hT_nn i j]
        simp [h0]
      have hls := (log_sum_ineq sj (fun i => p i * T i j) (fun i => q i * T i j)
        (fun i _ => mul_nonneg (hp i).le (hT_nn i j))
        (fun i hi => mul_pos (hq i) (Finset.mem_filter.mp hi).2)
        (by rw [ha_sum]; exact hTp j)
        (by rw [hb_sum]; exact hTq j)).1
      rw [ha_sum, hb_sum] at hls
      calc markovPush T p j * Real.log (markovPush T p j / markovPush T q j)
          ≤ ∑ i ∈ sj, (p i * T i j) * Real.log ((p i * T i j) / (q i * T i j)) := hls
        _ = ∑ i ∈ sj, (p i * T i j) * Real.log (p i / q i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hTpos : 0 < T i j := (Finset.mem_filter.mp hi).2
            rw [mul_div_mul_right _ _ hTpos.ne']
        _ = ∑ i : ι, (p i * T i j) * Real.log (p i / q i) := by
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            have h0 : T i j = 0 := by
              simp only [sj, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
              linarith [hT_nn i j]
            simp [h0]
    unfold klDiv
    calc ∑ j : κ, markovPush T p j * Real.log (markovPush T p j / markovPush T q j)
        ≤ ∑ j : κ, ∑ i : ι, (p i * T i j) * Real.log (p i / q i) := Finset.sum_le_sum fun j _ => hcol j
      _ = ∑ i : ι, ∑ j : κ, (p i * T i j) * Real.log (p i / q i) := Finset.sum_comm
      _ = ∑ i : ι, p i * Real.log (p i / q i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hrew : ∑ j : κ, (p i * T i j) * Real.log (p i / q i) =
              p i * (∑ j : κ, T i j) * Real.log (p i / q i) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hrew, hT_row i, mul_one]

end KLDataProcessing

/-! ### 2. `InfoNCE` Contrastive Margin & MI Lower Bound (`A04 × D13 × M14`) -/

section InfoNCE

/-- Temperature-scaled `InfoNCE` softmax probability of positive key `i₀`. -/
noncomputable def infoNCEProb {K : ℕ} (τ : ℝ) (s : Fin K → ℝ) (i₀ : Fin K) : ℝ :=
  Real.exp (s i₀ / τ) / ∑ j : Fin K, Real.exp (s j / τ)

/-- `InfoNCE` contrastive cross-entropy loss `-log(infoNCEProb τ s i₀)`. -/
noncomputable def infoNCELoss {K : ℕ} (τ : ℝ) (s : Fin K → ℝ) (i₀ : Fin K) : ℝ :=
  -Real.log (infoNCEProb τ s i₀)

/-- **D15 Theorem 2 (`InfoNCE` Contrastive Margin, Uniform Collapse & MI Surrogate Bound)**:
For ANY `K ≥ 1`, temperature `τ > 0`, logits `s : Fin K → ℝ`, and positive index `i₀ : Fin K`:
1. `0 < infoNCEProb τ s i₀ ≤ 1` and `0 ≤ infoNCELoss τ s i₀` (strict `> 0` for `K ≥ 2`);
2. Exact logit shift invariance: `∀ c : ℝ, infoNCELoss τ (fun j => s j + c) i₀ = infoNCELoss τ s i₀`;
3. Exact uniform collapse: `(∀ j, s j = s i₀) → infoNCEProb τ s i₀ = 1 / K ∧ infoNCELoss τ s i₀ = log K`;
4. Exact margin upper bound: `(∀ j ≠ i₀, m ≤ s i₀ - s j) → infoNCELoss τ s i₀ ≤ log(1 + (K - 1) e^{-m/τ})`;
5. Exact vanishing limit as `m / τ → +∞`: `log(1 + (K - 1) e^{-x}) → 0`;
6. Exact Oord et al. (2018) MI surrogate: `log K - infoNCELoss τ s i₀ = log(K * p_{i₀})`,
   bounded `≤ log K`, and `0 ≤ log K - infoNCELoss τ s i₀ ↔ 1 / K ≤ p_{i₀}`. -/
theorem infonce_margin_and_mi_bound {K : ℕ} (hK : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ)
    (s : Fin K → ℝ) (i₀ : Fin K) :
    (0 < infoNCEProb τ s i₀ ∧ infoNCEProb τ s i₀ ≤ 1 ∧ 0 ≤ infoNCELoss τ s i₀ ∧
      (2 ≤ K → 0 < infoNCELoss τ s i₀)) ∧
    (∀ c : ℝ, infoNCELoss τ (fun j => s j + c) i₀ = infoNCELoss τ s i₀) ∧
    ((∀ j : Fin K, s j = s i₀) →
      infoNCEProb τ s i₀ = 1 / (K : ℝ) ∧ infoNCELoss τ s i₀ = Real.log (K : ℝ)) ∧
    (∀ m : ℝ, (∀ j : Fin K, j ≠ i₀ → m ≤ s i₀ - s j) →
      infoNCELoss τ s i₀ ≤ Real.log (1 + ((K : ℝ) - 1) * Real.exp (-m / τ))) ∧
    Tendsto (fun x : ℝ => Real.log (1 + ((K : ℝ) - 1) * Real.exp (-x))) atTop (nhds 0) ∧
    (Real.log (K : ℝ) - infoNCELoss τ s i₀ = Real.log ((K : ℝ) * infoNCEProb τ s i₀) ∧
      Real.log (K : ℝ) - infoNCELoss τ s i₀ ≤ Real.log (K : ℝ) ∧
      (0 ≤ Real.log (K : ℝ) - infoNCELoss τ s i₀ ↔ 1 / (K : ℝ) ≤ infoNCEProb τ s i₀)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_pos : 0 < Real.exp (s i₀ / τ) := Real.exp_pos _
  have hden_pos : 0 < ∑ j : Fin K, Real.exp (s j / τ) :=
    lt_of_lt_of_le hnum_pos
      (Finset.single_le_sum (f := fun j => Real.exp (s j / τ)) (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i₀))
  have hp_pos : 0 < infoNCEProb τ s i₀ := div_pos hnum_pos hden_pos
  have hp_le1 : infoNCEProb τ s i₀ ≤ 1 := by
    unfold infoNCEProb
    rw [div_le_one hden_pos]
    exact Finset.single_le_sum (f := fun j => Real.exp (s j / τ))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hloss_nn : 0 ≤ infoNCELoss τ s i₀ := by
    unfold infoNCELoss
    exact neg_nonneg.mpr (Real.log_nonpos hp_pos.le hp_le1)
  refine ⟨⟨hp_pos, hp_le1, hloss_nn, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro hK2
    have hcard : 1 < (Finset.univ : Finset (Fin K)).card := by simp; omega
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_ne hcard i₀
    have hpair : Real.exp (s i₀ / τ) + Real.exp (s j₁ / τ) ≤ ∑ j : Fin K, Real.exp (s j / τ) := by
      have hsub : ({i₀, j₁} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Real.exp (s j / τ))
        hsub (fun j _ _ => (Real.exp_pos _).le)
      rwa [Finset.sum_pair hj₁.symm] at this
    have hp_lt1 : infoNCEProb τ s i₀ < 1 := by
      unfold infoNCEProb
      rw [div_lt_one hden_pos]
      linarith [Real.exp_pos (s j₁ / τ)]
    unfold infoNCELoss
    exact neg_pos.mpr (Real.log_neg hp_pos hp_lt1)
  · intro c
    unfold infoNCELoss infoNCEProb
    congr 1
    have hrew : ∀ j : Fin K, Real.exp ((s j + c) / τ) = Real.exp (s j / τ) * Real.exp (c / τ) :=
      fun j => by rw [add_div, Real.exp_add]
    simp_rw [hrew, ← Finset.sum_mul]
    rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
  · intro heq
    have hsum : ∑ j : Fin K, Real.exp (s j / τ) = (K : ℝ) * Real.exp (s i₀ / τ) := by
      have hcongr : ∑ j : Fin K, Real.exp (s j / τ) = ∑ _j : Fin K, Real.exp (s i₀ / τ) :=
        Finset.sum_congr rfl fun j _ => by rw [heq j]
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp : infoNCEProb τ s i₀ = 1 / (K : ℝ) := by
      unfold infoNCEProb; rw [hsum]; field_simp [hnum_pos.ne', hK_pos.ne']
    refine ⟨hp, ?_⟩
    unfold infoNCELoss; rw [hp, one_div, Real.log_inv, neg_neg]
  · intro m hm
    have hinv_eq : (infoNCEProb τ s i₀)⁻¹ =
        1 + ∑ j ∈ Finset.univ.erase i₀, Real.exp ((s j - s i₀) / τ) := by
      unfold infoNCEProb
      rw [inv_div, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [div_self hnum_pos.ne']
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [← Real.exp_sub, sub_div]
    have hsum_le : ∑ j ∈ Finset.univ.erase i₀, Real.exp ((s j - s i₀) / τ) ≤
        ((K : ℝ) - 1) * Real.exp (-m / τ) := by
      have hterm : ∀ j ∈ Finset.univ.erase i₀,
          Real.exp ((s j - s i₀) / τ) ≤ Real.exp (-m / τ) := by
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff_of_pos_right hτ]
        linarith [hm j hne]
      calc ∑ j ∈ Finset.univ.erase i₀, Real.exp ((s j - s i₀) / τ)
          ≤ ∑ _j ∈ Finset.univ.erase i₀, Real.exp (-m / τ) := Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase i₀).card : ℝ) * Real.exp (-m / τ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) - 1) * Real.exp (-m / τ) := by
            congr 1
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            have : (1 : ℕ) ≤ K := hK
            rw [Nat.cast_sub this, Nat.cast_one]
    have hloss_eq : infoNCELoss τ s i₀ = Real.log (infoNCEProb τ s i₀)⁻¹ := by
      unfold infoNCELoss; rw [Real.log_inv]
    rw [hloss_eq]
    exact Real.log_le_log (inv_pos.mpr hp_pos) (by linarith [hinv_eq, hsum_le])
  · have hexp0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hinner : Tendsto (fun x : ℝ => 1 + ((K : ℝ) - 1) * Real.exp (-x)) atTop
        (nhds (1 + ((K : ℝ) - 1) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hexp0)
    have hinner1 : Tendsto (fun x : ℝ => 1 + ((K : ℝ) - 1) * Real.exp (-x)) atTop (nhds 1) := by
      simpa using hinner
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hinner1
    simpa [Real.log_one] using hlog
  · unfold infoNCELoss
    rw [Real.log_mul hK_pos.ne' hp_pos.ne']; ring
  · linarith
  · unfold infoNCELoss
    rw [show Real.log (K : ℝ) - -Real.log (infoNCEProb τ s i₀) =
          Real.log ((K : ℝ) * infoNCEProb τ s i₀) by rw [Real.log_mul hK_pos.ne' hp_pos.ne']; ring]
    rw [Real.log_nonneg_iff (mul_pos hK_pos hp_pos)]
    rw [div_le_iff₀ hK_pos]
    constructor <;> intro h <;> linarith

end InfoNCE

/-! ### 3. Concrete Robbins–Monro Harmonic Schedule Bounds (`D04 × D14`) -/

section RobbinsMonro

/-- Partial harmonic sum `H_n = ∑_{k=1}^{n} 1/k`. -/
noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1)

/-- Partial inverse-square sum `∑_{k=1}^{n} 1/k²`. -/
noncomputable def invSqSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 : ℝ) / (((k : ℝ) + 1) ^ 2)

/-- **D15 Theorem 3 (Concrete Robbins–Monro Harmonic Schedule vs. Geometric Decay)**:
1. Exact dyadic divergence: `∀ m : ℕ, 1 + (m : ℝ) / 2 ≤ harmonicSum (2 ^ m)`;
2. Exact square-summable ceiling: `∀ T : ℕ, 1 ≤ T → invSqSum T ≤ 2 - 1 / T ∧ invSqSum T < 2`;
3. Geometric-decay contrast: for `0 ≤ γ < 1` and all `T : ℕ`,
   `∑_{k=0}^{T-1} γ^k = (1 - γ^T) / (1 - γ) ≤ 1 / (1 - γ)` (strict `<` if `0 < γ ∨ T = 0`;
   note Lean caught the `γ = 0, T ≥ 1` equality `0^0 = 1 = 1/(1-0)`!). -/
theorem robbins_monro_harmonic_bounds :
    (∀ m : ℕ, 1 + (m : ℝ) / 2 ≤ harmonicSum (2 ^ m)) ∧
    (∀ T : ℕ, 1 ≤ T → invSqSum T ≤ 2 - 1 / (T : ℝ) ∧ invSqSum T < 2) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ T : ℕ,
      ∑ k ∈ Finset.range T, γ ^ k = (1 - γ ^ T) / (1 - γ) ∧
      ∑ k ∈ Finset.range T, γ ^ k ≤ 1 / (1 - γ) ∧
      (0 < γ ∨ T = 0 → ∑ k ∈ Finset.range T, γ ^ k < 1 / (1 - γ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m
    induction m with
    | zero =>
      simp [harmonicSum]
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have hsplit : harmonicSum (2 ^ (k + 1)) =
          harmonicSum (2 ^ k) + ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 1) := by
        unfold harmonicSum
        rw [hpow, Finset.sum_range_add]
      have htail : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 1) := by
        have hterm : ∀ j ∈ Finset.range (2 ^ k),
            (1 : ℝ) / ((2 : ℝ) ^ (k + 1)) ≤ (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 1) := by
          intro j hj
          have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
          have hden_pos : (0 : ℝ) < ((2 ^ k + j : ℕ) : ℝ) + 1 := by positivity
          have hle : ((2 ^ k + j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
            have : 2 ^ k + j + 1 ≤ 2 ^ (k + 1) := by rw [hpow]; omega
            exact_mod_cast this
          exact one_div_le_one_div_of_le hden_pos hle
        calc (1 / 2 : ℝ)
            = (2 : ℝ) ^ k * ((1 : ℝ) / ((2 : ℝ) ^ (k + 1))) := by
                rw [pow_succ]; field_simp [pow_ne_zero k (two_ne_zero' ℝ)]
          _ = ∑ _j ∈ Finset.range (2 ^ k), (1 : ℝ) / ((2 : ℝ) ^ (k + 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (((2 ^ k + j : ℕ) : ℝ) + 1) :=
                Finset.sum_le_sum hterm
      rw [hsplit]; push_cast at htail ⊢; linarith
  · intro T hT
    have hbound : ∀ n : ℕ, 1 ≤ n → invSqSum n ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp [invSqSum]; norm_num
        | succ j =>
          have hk_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hk1_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
              1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) := by
            have hcast : ((j + 1 : ℕ) : ℝ) + 1 = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
            rw [hcast, div_sub_div _ _ hk_pos.ne' hk1_pos.ne']
            have hnum : 1 * ((j + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) * 1 = 1 := by push_cast; ring
            rw [hnum]
            exact one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos) (by push_cast; nlinarith)
          have hrec : invSqSum (j + 2) =
              invSqSum (j + 1) + (1 : ℝ) / (((j + 1 : ℕ) : ℝ) + 1) ^ 2 := by
            unfold invSqSum; rw [Finset.sum_range_succ]
          rw [hrec]
          linarith [ih (by omega), hstep]
    have hle := hbound T hT
    have hpos : (0 : ℝ) < 1 / (T : ℝ) := div_pos one_pos (Nat.cast_pos.mpr (by omega))
    exact ⟨hle, by linarith⟩
  · intro γ hγ0 hγ1 T
    have h1mγ : 0 < 1 - γ := by linarith
    have heq : ∑ k ∈ Finset.range T, γ ^ k = (1 - γ ^ T) / (1 - γ) := by
      rw [geom_sum_eq (ne_of_lt hγ1)]
      field_simp [h1mγ.ne', (sub_ne_zero.mpr (ne_of_lt hγ1))]
      ring
    have hle : ∑ k ∈ Finset.range T, γ ^ k ≤ 1 / (1 - γ) := by
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 T]) h1mγ.le
    have hlt : 0 < γ ∨ T = 0 → ∑ k ∈ Finset.range T, γ ^ k < 1 / (1 - γ) := by
      rintro (hγp | rfl)
      · rw [heq]; exact div_lt_div_of_pos_right (by linarith [pow_pos hγp T]) h1mγ
      · simp [h1mγ]
    exact ⟨heq, hle, hlt⟩

end RobbinsMonro

/-! ### 4. Concrete Quantitative Witnesses (`kl_infonce_rm_d15_witness`) -/

section Witnesses

/-- **D15 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Binary symmetric channel (`ε = 1/4`) pushing `p = (4/5, 1/5), q = (1/2, 1/2)` to
   `Tp = (13/20, 7/20), Tq = (1/2, 1/2)` with **strict** KL contraction
   `klDiv (markovPush T p) (markovPush T q) < klDiv p q`;
2. `InfoNCE` (`K = 4, τ = 1, s = (log 3, 0, 0, 0), i₀ = 0`): exact `infoNCEProb = 1/2`,
   `infoNCELoss = log 2`, exact margin tightness `log(1 + 3 e^{-log 3}) = log 2`,
   and MI surrogate `log 4 - infoNCELoss = log 2`;
3. Robbins–Monro `m = 4, T = 16`: `3 ≤ harmonicSum 16` and `invSqSum 16 ≤ 31/16 < 2`. -/
theorem kl_infonce_rm_d15_witness :
    (let T : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let p : Fin 2 → ℝ := ![4 / 5, 1 / 5]
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     markovPush T p 0 = 13 / 20 ∧ markovPush T p 1 = 7 / 20 ∧
     klDiv (markovPush T p) (markovPush T q) < klDiv p q) ∧
    (let s : Fin 4 → ℝ := ![Real.log 3, 0, 0, 0]
     infoNCEProb 1 s 0 = 1 / 2 ∧
     infoNCELoss 1 s 0 = Real.log 2 ∧
     Real.log (1 + ((4 : ℝ) - 1) * Real.exp (-Real.log 3 / 1)) = Real.log 2 ∧
     Real.log (4 : ℝ) - infoNCELoss 1 s 0 = Real.log 2) ∧
    (3 ≤ harmonicSum 16 ∧ invSqSum 16 ≤ 31 / 16 ∧ invSqSum 16 < 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T p q
    have hTp0 : markovPush T p 0 = 13 / 20 := by
      simp [markovPush, T, p, Fin.sum_univ_two]; norm_num
    have hTp1 : markovPush T p 1 = 7 / 20 := by
      simp [markovPush, T, p, Fin.sum_univ_two]; norm_num
    have hTq0 : markovPush T q 0 = 1 / 2 := by
      simp [markovPush, T, q, Fin.sum_univ_two]; norm_num
    have hTq1 : markovPush T q 1 = 1 / 2 := by
      simp [markovPush, T, q, Fin.sum_univ_two]; norm_num
    -- Column 0 is strictly contracting via log_sum_ineq; column 1 is non-increasing.
    have hcol0_lt : markovPush T p 0 * Real.log (markovPush T p 0 / markovPush T q 0) <
        ∑ i : Fin 2, (p i * T i 0) * Real.log (p i / q i) := by
      have ha_sum : ∑ i : Fin 2, p i * T i 0 = markovPush T p 0 := rfl
      have hb_sum : ∑ i : Fin 2, q i * T i 0 = markovPush T q 0 := rfl
      have hls := (log_sum_ineq Finset.univ (fun i : Fin 2 => p i * T i 0) (fun i : Fin 2 => q i * T i 0)
        (fun i _ => by fin_cases i <;> simp [p, T] <;> norm_num)
        (fun i _ => by fin_cases i <;> simp [q, T])
        (by rw [ha_sum, hTp0]; norm_num)
        (by rw [hb_sum, hTq0]; norm_num)).2
        ⟨0, Finset.mem_univ 0, by simp [p, T],
          by rw [ha_sum, hb_sum, hTp0, hTq0]; simp [p, q, T]; norm_num⟩
      rw [ha_sum, hb_sum] at hls
      have hrew : ∑ i : Fin 2, (p i * T i 0) * Real.log ((p i * T i 0) / (q i * T i 0)) =
          ∑ i : Fin 2, (p i * T i 0) * Real.log (p i / q i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hTpos : T i 0 ≠ 0 := by fin_cases i <;> simp [T]
        rw [mul_div_mul_right _ _ hTpos]
      rwa [hrew] at hls
    have hcol1_le : markovPush T p 1 * Real.log (markovPush T p 1 / markovPush T q 1) ≤
        ∑ i : Fin 2, (p i * T i 1) * Real.log (p i / q i) := by
      have ha_sum : ∑ i : Fin 2, p i * T i 1 = markovPush T p 1 := rfl
      have hb_sum : ∑ i : Fin 2, q i * T i 1 = markovPush T q 1 := rfl
      have hls := (log_sum_ineq Finset.univ (fun i : Fin 2 => p i * T i 1) (fun i : Fin 2 => q i * T i 1)
        (fun i _ => by fin_cases i <;> simp [p, T] <;> norm_num)
        (fun i _ => by fin_cases i <;> simp [q, T])
        (by rw [ha_sum, hTp1]; norm_num)
        (by rw [hb_sum, hTq1]; norm_num)).1
      rw [ha_sum, hb_sum] at hls
      have hrew : ∑ i : Fin 2, (p i * T i 1) * Real.log ((p i * T i 1) / (q i * T i 1)) =
          ∑ i : Fin 2, (p i * T i 1) * Real.log (p i / q i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hTpos : T i 1 ≠ 0 := by fin_cases i <;> simp [T]
        rw [mul_div_mul_right _ _ hTpos]
      rwa [hrew] at hls
    have hrow : ∀ i : Fin 2, T i 0 + T i 1 = 1 := fun i => by fin_cases i <;> simp [T] <;> norm_num
    have hkl_rhs : (∑ i : Fin 2, (p i * T i 0) * Real.log (p i / q i)) +
        (∑ i : Fin 2, (p i * T i 1) * Real.log (p i / q i)) = klDiv p q := by
      unfold klDiv
      simp only [Fin.sum_univ_two]
      linear_combination p 0 * Real.log (p 0 / q 0) * hrow 0 + p 1 * Real.log (p 1 / q 1) * hrow 1
    have hkl_lhs : klDiv (markovPush T p) (markovPush T q) =
        markovPush T p 0 * Real.log (markovPush T p 0 / markovPush T q 0) +
        markovPush T p 1 * Real.log (markovPush T p 1 / markovPush T q 1) := by
      unfold klDiv; simp [Fin.sum_univ_two]
    exact ⟨hTp0, hTp1, by linarith⟩
  · intro s
    have hp : infoNCEProb 1 s 0 = 1 / 2 := by
      unfold infoNCEProb
      simp [s, Fin.sum_univ_four, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num
    have hloss : infoNCELoss 1 s 0 = Real.log 2 := by
      unfold infoNCELoss; rw [hp, one_div, Real.log_inv, neg_neg]
    have hmarg : Real.log (1 + ((4 : ℝ) - 1) * Real.exp (-Real.log 3 / 1)) = Real.log 2 := by
      rw [div_one, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    have hmi : Real.log (4 : ℝ) - infoNCELoss 1 s 0 = Real.log 2 := by
      rw [hloss, show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    exact ⟨hp, hloss, hmarg, hmi⟩
  · have hrm := robbins_monro_harmonic_bounds
    have hH := hrm.1 4
    have hS := hrm.2.1 16 (by norm_num)
    norm_num at hH hS
    exact ⟨hH, hS.1, hS.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
