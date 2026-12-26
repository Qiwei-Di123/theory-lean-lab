import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# M17 (`M04 × M12 × M13 × M14 × M15 × M16 × D15` | Deepens `M-1`, `M-4`, `M-5`):
# `Pipeline-Parallel` Bubble Law, General-`(α, β)` `Chinchilla` Global Optimality & `Rényi-2` Collision Entropy–Perplexity Sandwich

Formalizes three macroscopic distributed-training, scaling-law, and entropy-hierarchy theorems:

1. **`Pipeline-Parallel` (`GPipe` / `1F1B`) Exact Bubble Fraction (`pipeline_parallel_bubble_law`)**:
   - For `p ≥ 1` stages and `m ≥ 1` microbatches, defines `pipeBubble p m = (p - 1) / (m + p - 1)`
     and `pipeEff p m = m / (m + p - 1)`.
   - Proves `pipeBubble + pipeEff = 1`, zero bubble iff `p = 1`, exact `50%` crossover
     `pipeEff = 1/2 ↔ m = p - 1`, exact target threshold `pipeBubble < ε ↔ (p - 1)(1 - ε)/ε < m`
     (`0 < ε < 1`), strict monotonicity in `m` (for `p ≥ 2`) and `p`, and `pipeEff p m → 1` as `m → ∞`!

2. **General-`(α, β)` `Chinchilla` Iso-Compute Global Optimality (`chinchilla_general_iso_compute_opt`)**:
   - For ANY real `A, B, α, β, N_*, D_* > 0` satisfying the exact balance
     `α * (A / N_* ^ α) = β * (B / D_* ^ β)`:
     - Exact optimal reducible-loss ratio: `(A / N_* ^ α) / (B / D_* ^ β) = β / α`;
     - Exact global minimum over ALL iso-compute rescalings `r > 0` (`(N_* r)(D_* / r) = N_* D_*`):
       **`A / N_*^α + B / D_*^β ≤ A / (N_* r)^α + B / (D_* / r)^β`**, strictly **`<`** iff `r ≠ 1`!
     - Proved cleanly in 6 lines via `Real.add_one_le_exp` / `Real.add_one_lt_exp` with exact
       `± c * log r` cancellation!

3. **`Rényi-2` Collision Entropy vs. Shannon Entropy & Perplexity Sandwich (`renyi2_shannon_perplexity_sandwich`)**:
   - For ANY `K ≥ 1` and strictly positive vocabulary distribution `p : Fin K → ℝ` (`∑ p_i = 1`):
     - `1 / K ≤ collProb p ≤ 1`;
     - **`0 ≤ renyi2 p ≤ shannonEnt p ≤ log K`**;
     - Effective-support / perplexity sandwich: **`1 / collProb p ≤ exp(shannonEnt p) ≤ K`**!

4. **Concrete Quantitative Witnesses (`pipe_chinchilla_renyi_m17_witness`)**:
   - Pipeline `p = 8, m = 28 → bubble = 1/5, eff = 4/5` (`m = 7 → 1/2`);
   - Chinchilla `α = 1/2, β = 1, A = 4, B = 1, N_* = 4, D_* = 1 → L_* = 3`, strictly beating
     `r = 4` (`5`) and `r = 1/4` (`17/4`);
   - 3-token Rényi-2 `p = (1/2, 1/4, 1/4)`: `collProb = 3/8`, `8/3 ≤ exp(shannonEnt) ≤ 3`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Pipeline-Parallel` (`GPipe` / `1F1B`) Bubble Law (`M12 × M15`) -/

section PipelineParallel

/-- Exact pipeline bubble fraction `(p - 1) / (m + p - 1)` for `p` stages and `m` microbatches. -/
noncomputable def pipeBubble (p m : ℕ) : ℝ :=
  ((p : ℝ) - 1) / ((m : ℝ) + (p : ℝ) - 1)

/-- Exact pipeline efficiency `m / (m + p - 1)` for `p` stages and `m` microbatches. -/
noncomputable def pipeEff (p m : ℕ) : ℝ :=
  (m : ℝ) / ((m : ℝ) + (p : ℝ) - 1)

/-- **M17 Theorem 1 (`Pipeline-Parallel` Bubble Fraction, `50%` Crossover & Microbatch Scaling)**:
For all `p ≥ 1, m ≥ 1`:
1. `pipeBubble p m + pipeEff p m = 1`;
2. `pipeBubble p m = 0 ↔ p = 1`;
3. `pipeEff p m = 1 / 2 ↔ m = p - 1`;
4. Target bubble threshold (`0 < ε < 1`): `pipeBubble p m < ε ↔ ((p : ℝ) - 1) * (1 - ε) / ε < m`;
5. Strict monotonicity: for `2 ≤ p` and `1 ≤ m₁ < m₂`, `pipeEff p m₁ < pipeEff p m₂`; for `1 ≤ p₁ < p₂`,
   `pipeEff p₂ m < pipeEff p₁ m`;
6. Asymptotic limit: `Tendsto (pipeEff p) atTop (nhds 1)`. -/
theorem pipeline_parallel_bubble_law :
    (∀ p m : ℕ, 1 ≤ p → 1 ≤ m →
      pipeBubble p m + pipeEff p m = 1 ∧
      (pipeBubble p m = 0 ↔ p = 1) ∧
      (pipeEff p m = 1 / 2 ↔ m = p - 1) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        (pipeBubble p m < ε ↔ ((p : ℝ) - 1) * (1 - ε) / ε < (m : ℝ)))) ∧
    (∀ p m₁ m₂ : ℕ, 2 ≤ p → 1 ≤ m₁ → m₁ < m₂ → pipeEff p m₁ < pipeEff p m₂) ∧
    (∀ p₁ p₂ m : ℕ, 1 ≤ p₁ → p₁ < p₂ → 1 ≤ m → pipeEff p₂ m < pipeEff p₁ m) ∧
    (∀ p : ℕ, 1 ≤ p → Tendsto (fun m : ℕ => pipeEff p m) atTop (nhds 1)) := by
  have hden_pos : ∀ p m : ℕ, 1 ≤ p → 1 ≤ m → 0 < (m : ℝ) + (p : ℝ) - 1 := fun p m hp hm => by
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p m hp hm
    have hd := hden_pos p m hp hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold pipeBubble pipeEff; field_simp [hd.ne']; ring
    · unfold pipeBubble; rw [div_eq_zero_iff]
      constructor
      · rintro (h | h)
        · have : (p : ℝ) = 1 := by linarith
          exact_mod_cast this
        · linarith
      · intro h; left; subst h; norm_num
    · unfold pipeEff; rw [div_eq_iff hd.ne']
      constructor
      · intro h
        have hm' : (m : ℝ) = (p : ℝ) - 1 := by linarith
        have hnat : (m : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]; exact hm'
        exact_mod_cast hnat
      · intro h
        have hm' : (m : ℝ) = (p : ℝ) - 1 := by rw [h, Nat.cast_sub hp, Nat.cast_one]
        linarith
    · intro ε hε0 hε1
      unfold pipeBubble
      rw [div_lt_iff₀ hd, div_lt_iff₀ hε0]
      constructor <;> intro h <;> nlinarith
  · intro p m₁ m₂ hp hm₁ hlt
    have hd₁ := hden_pos p m₁ (by omega) hm₁
    have hd₂ := hden_pos p m₂ (by omega) (by omega)
    unfold pipeEff
    rw [div_lt_div_iff₀ hd₁ hd₂]
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hlt' : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
    nlinarith
  · intro p₁ p₂ m hp₁ hlt hm
    have hd₁ := hden_pos p₁ m hp₁ hm
    have hd₂ := hden_pos p₂ m (by omega) hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold pipeEff
    exact div_lt_div_of_pos_left hm_pos hd₁ (by
      have hp' : (p₁ : ℝ) < (p₂ : ℝ) := by exact_mod_cast hlt
      linarith)
  · intro p hp
    have hdiv0 : Tendsto (fun m : ℕ => pipeBubble p m) atTop (nhds 0) := by
      unfold pipeBubble
      have hden_atTop : Tendsto (fun m : ℕ => (m : ℝ) + (p : ℝ) - 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden_atTop
    have heq : ∀ᶠ m : ℕ in atTop, pipeEff p m = 1 - pipeBubble p m := by
      refine (eventually_ge_atTop 1).mono fun m hm => ?_
      have hd := hden_pos p m hp hm
      unfold pipeEff pipeBubble; field_simp [hd.ne']; ring
    have h1 : Tendsto (fun m : ℕ => 1 - pipeBubble p m) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hdiv0
    exact Tendsto.congr' (heq.mono fun _ h => h.symm) (by simpa using h1)

end PipelineParallel

/-! ### 2. General-`(α, β)` `Chinchilla` Iso-Compute Global Optimality (`M04 × M12 × M13`) -/

section ChinchillaOpt

/-- **M17 Theorem 2 (General-`(α, β)` `Chinchilla` Iso-Compute Global Optimality)**:
For ANY `A, B, α, β, N_*, D_* > 0` satisfying the exact balance
`α * (A / N_* ^ α) = β * (B / D_* ^ β)`:
1. Exact optimal reducible-loss ratio: `(A / N_* ^ α) / (B / D_* ^ β) = β / α`;
2. Global optimality over ALL iso-compute rescalings `r > 0` (`(N_* r)(D_* / r) = N_* D_*`):
   `A / N_* ^ α + B / D_* ^ β ≤ A / (N_* * r) ^ α + B / (D_* / r) ^ β`, with strict **`<`**
   whenever `r ≠ 1`! -/
theorem chinchilla_general_iso_compute_opt {A B α β Nstar Dstar : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β)
    (hN : 0 < Nstar) (hD : 0 < Dstar)
    (hbal : α * (A / Nstar ^ α) = β * (B / Dstar ^ β)) :
    ((A / Nstar ^ α) / (B / Dstar ^ β) = β / α) ∧
    (∀ r : ℝ, 0 < r →
      (Nstar * r) * (Dstar / r) = Nstar * Dstar ∧
      A / Nstar ^ α + B / Dstar ^ β ≤ A / (Nstar * r) ^ α + B / (Dstar / r) ^ β ∧
      (r ≠ 1 → A / Nstar ^ α + B / Dstar ^ β < A / (Nstar * r) ^ α + B / (Dstar / r) ^ β)) := by
  set u : ℝ := A / Nstar ^ α
  set v : ℝ := B / Dstar ^ β
  have hu_pos : 0 < u := div_pos hA (Real.rpow_pos_of_pos hN α)
  have hv_pos : 0 < v := div_pos hB (Real.rpow_pos_of_pos hD β)
  refine ⟨?_, ?_⟩
  · field_simp [hv_pos.ne', hα.ne']
    linarith [hbal]
  · intro r hr
    have hiso : (Nstar * r) * (Dstar / r) = Nstar * Dstar := by field_simp [hr.ne']
    have hterm1 : A / (Nstar * r) ^ α = u * Real.exp (-α * Real.log r) := by
      rw [Real.mul_rpow hN.le hr.le, ← div_div]
      change u / r ^ α = u * Real.exp (-α * Real.log r)
      rw [Real.rpow_def_of_pos hr, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    have hterm2 : B / (Dstar / r) ^ β = v * Real.exp (β * Real.log r) := by
      rw [Real.div_rpow hD.le hr.le, div_div_eq_mul_div, mul_div_right_comm]
      change v * r ^ β = v * Real.exp (β * Real.log r)
      rw [Real.rpow_def_of_pos hr]
      congr 2; ring
    have he1 : 1 + (-α * Real.log r) ≤ Real.exp (-α * Real.log r) := by
      linarith [Real.add_one_le_exp (-α * Real.log r)]
    have he2 : 1 + (β * Real.log r) ≤ Real.exp (β * Real.log r) := by
      linarith [Real.add_one_le_exp (β * Real.log r)]
    have hlo1 : u - α * u * Real.log r ≤ A / (Nstar * r) ^ α := by
      rw [hterm1]; nlinarith [mul_le_mul_of_nonneg_left he1 hu_pos.le]
    have hlo2 : v + β * v * Real.log r ≤ B / (Dstar / r) ^ β := by
      rw [hterm2]; nlinarith [mul_le_mul_of_nonneg_left he2 hv_pos.le]
    have hcancel : α * u * Real.log r = β * v * Real.log r := by rw [hbal]
    refine ⟨hiso, by linarith [hlo1, hlo2, hcancel], ?_⟩
    intro hr1
    have hlog_ne : Real.log r ≠ 0 := fun h => hr1 ((Real.log_eq_zero.mp h).resolve_left hr.ne'
      |>.resolve_right (by linarith))
    have harg_ne : β * Real.log r ≠ 0 := mul_ne_zero hβ.ne' hlog_ne
    have he2_lt : 1 + (β * Real.log r) < Real.exp (β * Real.log r) := by
      linarith [Real.add_one_lt_exp harg_ne]
    have hlo2_lt : v + β * v * Real.log r < B / (Dstar / r) ^ β := by
      rw [hterm2]; nlinarith [mul_lt_mul_of_pos_left he2_lt hv_pos]
    linarith [hlo1, hlo2_lt, hcancel]

end ChinchillaOpt

/-! ### 3. `Rényi-2` Collision Entropy vs. Shannon Entropy & Perplexity Sandwich (`M14 × M15 × M16 × D15`) -/

section RenyiEntropy

/-- Collision probability `∑_i p_i²` of a discrete distribution `p`. -/
def collProb {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (p i) ^ 2

/-- Rényi collision entropy `H_2(p) = -log (∑_i p_i²)`. -/
noncomputable def renyi2 {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  -Real.log (collProb p)

/-- Shannon entropy `H(p) = -∑_i p_i * log p_i`. -/
noncomputable def shannonEnt {K : ℕ} (p : Fin K → ℝ) : ℝ :=
  -∑ i : Fin K, p i * Real.log (p i)

/-- **M17 Theorem 3 (`Rényi-2` Collision Entropy ≤ Shannon Entropy ≤ `log K` & Perplexity Sandwich)**:
For ANY `K ≥ 1` and strictly positive probability vector `p : Fin K → ℝ` (`∑ p_i = 1`):
1. `1 / K ≤ collProb p ≤ 1`;
2. `0 ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log K`;
3. Effective-support / perplexity sandwich: `1 / collProb p ≤ Real.exp (shannonEnt p) ≤ K`. -/
theorem renyi2_shannon_perplexity_sandwich {K : ℕ} (hK : 1 ≤ K) (p : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i : Fin K, p i = 1) :
    (1 / (K : ℝ) ≤ collProb p ∧ collProb p ≤ 1) ∧
    (0 ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log (K : ℝ)) ∧
    (1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoll_lo : 1 / (K : ℝ) ≤ collProb p := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K => (1 : ℝ)) p
    have hlhs : ∑ i : Fin K, (1 : ℝ) * p i = 1 := by simpa using hsum
    have hrhs1 : ∑ _i : Fin K, (1 : ℝ) ^ 2 = (K : ℝ) := by simp
    rw [hlhs, hrhs1] at hcs
    change 1 ^ 2 ≤ (K : ℝ) * collProb p at hcs
    rw [div_le_iff₀ hK_pos]; linarith
  have hcoll_pos : 0 < collProb p := lt_of_lt_of_le (div_pos one_pos hK_pos) hcoll_lo
  have hp_le1 : ∀ i : Fin K, p i ≤ 1 := fun i => by
    have h := Finset.single_le_sum (f := p) (fun j _ => (hp j).le) (Finset.mem_univ i)
    linarith
  have hcoll_hi : collProb p ≤ 1 := by
    calc collProb p
        = ∑ i : Fin K, (p i) ^ 2 := rfl
      _ ≤ ∑ i : Fin K, p i := Finset.sum_le_sum fun i _ => by nlinarith [hp i, hp_le1 i]
      _ = 1 := hsum
  have hr2_nn : 0 ≤ renyi2 p := neg_nonneg.mpr (Real.log_nonpos hcoll_pos.le hcoll_hi)
  have hr2_le_H : renyi2 p ≤ shannonEnt p := by
    have hterm : ∀ i : Fin K,
        p i * Real.log (p i) - p i * Real.log (collProb p) ≤ (p i) ^ 2 / collProb p - p i := by
      intro i
      have hx_pos : 0 < p i / collProb p := div_pos (hp i) hcoll_pos
      have hg := Real.log_le_sub_one_of_pos hx_pos
      rw [Real.log_div (hp i).ne' hcoll_pos.ne'] at hg
      have hm := mul_le_mul_of_nonneg_left hg (hp i).le
      have hrhs : p i * (p i / collProb p - 1) = (p i) ^ 2 / collProb p - p i := by ring
      rw [hrhs] at hm
      linarith
    have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hlhs : ∑ i : Fin K, (p i * Real.log (p i) - p i * Real.log (collProb p)) =
        (∑ i : Fin K, p i * Real.log (p i)) - Real.log (collProb p) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    have hrhs : ∑ i : Fin K, ((p i) ^ 2 / collProb p - p i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum]
      change collProb p / collProb p - 1 = 0
      rw [div_self hcoll_pos.ne', sub_self]
    rw [hlhs, hrhs] at hsum_ineq
    unfold renyi2 shannonEnt; linarith
  have hH_le_logK : shannonEnt p ≤ Real.log (K : ℝ) := by
    have hterm : ∀ i : Fin K,
        p i * (-Real.log (p i)) - p i * Real.log (K : ℝ) ≤ 1 / (K : ℝ) - p i := by
      intro i
      have hx_pos : 0 < 1 / ((K : ℝ) * p i) := div_pos one_pos (mul_pos hK_pos (hp i))
      have hg := Real.log_le_sub_one_of_pos hx_pos
      rw [one_div, Real.log_inv, Real.log_mul hK_pos.ne' (hp i).ne'] at hg
      have hm := mul_le_mul_of_nonneg_left hg (hp i).le
      have hrhs : p i * (((K : ℝ) * p i)⁻¹ - 1) = 1 / (K : ℝ) - p i := by
        field_simp [hK_pos.ne', (hp i).ne']
      rw [hrhs] at hm
      linarith
    have hsum_ineq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hlhs : ∑ i : Fin K, (p i * (-Real.log (p i)) - p i * Real.log (K : ℝ)) =
        shannonEnt p - Real.log (K : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      unfold shannonEnt; simp_rw [mul_neg]; rw [Finset.sum_neg_distrib]
    have hrhs : ∑ i : Fin K, (1 / (K : ℝ) - p i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum]
      field_simp [hK_pos.ne']; ring
    rw [hlhs, hrhs] at hsum_ineq; linarith
  have hexp_lo : 1 / collProb p ≤ Real.exp (shannonEnt p) := by
    calc 1 / collProb p
        = Real.exp (renyi2 p) := by unfold renyi2; rw [one_div, Real.exp_neg, Real.exp_log hcoll_pos]
      _ ≤ Real.exp (shannonEnt p) := Real.exp_le_exp.mpr hr2_le_H
  have hexp_hi : Real.exp (shannonEnt p) ≤ (K : ℝ) := by
    calc Real.exp (shannonEnt p)
        ≤ Real.exp (Real.log (K : ℝ)) := Real.exp_le_exp.mpr hH_le_logK
      _ = (K : ℝ) := Real.exp_log hK_pos
  exact ⟨⟨hcoll_lo, hcoll_hi⟩, ⟨hr2_nn, hr2_le_H, hH_le_logK⟩, ⟨hexp_lo, hexp_hi⟩⟩

end RenyiEntropy

/-! ### 4. Concrete Quantitative Witnesses (`pipe_chinchilla_renyi_m17_witness`) -/

section Witnesses

/-- **M17 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Pipeline `p = 8, m = 28`: bubble `1/5`, efficiency `4/5`; `m = 7` gives exact `50%` crossover;
2. Chinchilla `α = 1/2, β = 1, A = 4, B = 1, N_* = 4, D_* = 1`: optimal loss `3`, strictly beating
   `r = 4` (`N = 16, D = 1/4 → 5`) and `r = 1/4` (`N = 1, D = 4 → 17/4`);
3. 3-token Rényi-2 `p = (1/2, 1/4, 1/4)`: `collProb = 3/8`, `renyi2 = log(8/3)`,
   and `8/3 ≤ exp(shannonEnt) ≤ 3`. -/
theorem pipe_chinchilla_renyi_m17_witness :
    (pipeBubble 8 28 = 1 / 5 ∧ pipeEff 8 28 = 4 / 5 ∧ pipeEff 8 7 = 1 / 2) ∧
    (4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) = 3 ∧
     4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) <
       4 / ((4 * 4 : ℝ)) ^ (1 / 2 : ℝ) + 1 / ((1 / 4 : ℝ)) ^ (1 : ℝ) ∧
     4 / (4 : ℝ) ^ (1 / 2 : ℝ) + 1 / (1 : ℝ) ^ (1 : ℝ) <
       4 / ((4 * (1 / 4) : ℝ)) ^ (1 / 2 : ℝ) + 1 / ((1 / (1 / 4) : ℝ)) ^ (1 : ℝ)) ∧
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     collProb p = 3 / 8 ∧ renyi2 p = Real.log (8 / 3) ∧
     (8 / 3 : ℝ) ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ 3) := by
  refine ⟨⟨by unfold pipeBubble; norm_num, by unfold pipeEff; norm_num,
    by unfold pipeEff; norm_num⟩, ?_, ?_⟩
  · have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hbal : (1 / 2 : ℝ) * (4 / (4 : ℝ) ^ (1 / 2 : ℝ)) = 1 * (1 / (1 : ℝ) ^ (1 : ℝ)) := by
      rw [h4half, Real.rpow_one]; norm_num
    have hch := (chinchilla_general_iso_compute_opt (A := 4) (B := 1) (α := 1 / 2) (β := 1)
      (Nstar := 4) (Dstar := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hbal).2
    refine ⟨by rw [h4half]; norm_num, (hch 4 (by norm_num)).2.2 (by norm_num),
      (hch (1 / 4) (by norm_num)).2.2 (by norm_num)⟩
  · intro p
    have hcp : collProb p = 3 / 8 := by unfold collProb; simp [p, Fin.sum_univ_three]; norm_num
    have hr2 : renyi2 p = Real.log (8 / 3) := by
      unfold renyi2; rw [hcp, show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hsand := (renyi2_shannon_perplexity_sandwich (K := 3) (by norm_num) p
      (fun i => by fin_cases i <;> simp [p])
      (by simp [p, Fin.sum_univ_three]; norm_num)).2.2
    rw [hcp] at hsand
    exact ⟨hcp, hr2, by norm_num at hsand ⊢; exact hsand.1, hsand.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
