import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# O12 (`O01 × O02 × O05 × O11` | Deepens `O-1`, `O-3`, `O-4`):
# `Adafactor` Factored Preconditioner Exactness, Global Gradient Clipping Descent & Cosine Decay Envelope

Formalizes three foundational workhorse mechanisms of modern LLM training stacks:

1. **`Adafactor` (Shazeer & Stern 2018) Rank-1 Factored Second-Moment Approximation (`adafactor_marginals_rank1_and_mem`)**:
   - For any matrix `V ∈ ℝ^{m×n}` with row sums `r_i`, column sums `c_j`, and total `S > 0`,
     defines `V̂_{ij} = r_i * c_j / S`.
   - Proves exact marginal preservation (`∑_j V̂_{ij} = r_i`, `∑_i V̂_{ij} = c_j`, `∑_{i,j} V̂_{ij} = S`),
     non-negativity preservation, exact zero-error reconstruction `V̂ = V` for every positive rank-1
     matrix `V_{ij} = u_i * v_j`, and strict memory compression `m + n < m * n` for all `m, n ≥ 3`.

2. **Global Gradient Clipping (Pascanu et al. 2013) Descent & Trust-Region Law (`gradClip_norm_inner_and_descent`)**:
   - Over ANY real inner product space `E` and threshold `B > 0`, defines
     `gradClip_o12 B g = min 1 (B / ‖g‖) • g` (gracefully returning `0` at `g = 0`).
   - Proves exact norm cap `‖gradClip_o12 B g‖ = min ‖g‖ B ≤ B`, exact directional inner product
     `⟪g, gradClip_o12 B g⟫ = min ‖g‖ B * ‖g‖ ≥ 0` (strictly positive for `g ≠ 0`), and the
     `L`-smooth monotonic descent inequality
     `fnext ≤ fx - (η / 2) * (min ‖g‖ B * ‖g‖)` for every `0 < η ≤ L⁻¹` — guaranteeing monotonic
     progress even under arbitrarily large gradient spikes `‖g‖ → ∞`!

3. **Cosine Decay Schedule Exact Envelope (`cosineLR_endpoints_bounds_and_antitone`)**:
   - Defines `cosineLR η_min η_max T t = η_min + (η_max - η_min) * (1 + cos(π t / T)) / 2`.
   - Proves exact endpoints `η_max`, `(η_max + η_min) / 2`, `η_min`, exact `AntitoneOn` monotonicity
     on `[0, T]`, and sharp envelope `η_min ≤ cosineLR t ≤ η_max`.

4. **Concrete Quantitative Witnesses (`adafactor_clip_cosine_o12_witness`)**:
   - `3 × 3` rank-1 exact `Adafactor` reconstruction (`6 < 9`) vs. `2 × 2` rank-2 mismatch (`1/2 ≠ 1`);
   - `100 × 100` exact `50×` memory compression (`10000 = 50 * 200`);
   - Spike clipping at `g = 1000 : ℝ, B = 1, L = 2, η = 1/2` (`‖clip‖ = 1`, guaranteed drop `250`);
   - Cosine midpoint `η_min = 1/10, η_max = 1, T = 100 → 11/20`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Adafactor` Rank-1 Factored Second-Moment Approximation (`O01 × O05`) -/

section Adafactor

/-- Row sum `r_i = ∑_j V_{ij}`. -/
def matRowSum {m n : ℕ} (V : Fin m → Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, V i j

/-- Column sum `c_j = ∑_i V_{ij}`. -/
def matColSum {m n : ℕ} (V : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, V i j

/-- Total sum `S = ∑_{i,j} V_{ij}`. -/
def matTotalSum {m n : ℕ} (V : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, V i j

/-- `Adafactor` rank-1 factored reconstruction `V̂_{ij} = r_i c_j / S`. -/
noncomputable def adafactorApprox {m n : ℕ} (V : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  matRowSum V i * matColSum V j / matTotalSum V

/-- **O12 Theorem 1 (`Adafactor` Exact Marginals, Rank-1 Exactness & Strict `O(m+n)` Compression)**:
1. For any `V` with `S = matTotalSum V > 0`: exact row sums, column sums, and total sum match `V`,
   and `V ≥ 0 → adafactorApprox V ≥ 0`;
2. Every positive rank-1 matrix `V_{ij} = u_i v_j` (`m, n ≥ 1`) is reconstructed with **zero error**;
3. For all `m, n ≥ 3`, factored storage strictly beats full storage: `m + n < m * n`! -/
theorem adafactor_marginals_rank1_and_mem :
    (∀ {m n : ℕ} (V : Fin m → Fin n → ℝ), 0 < matTotalSum V →
      (∀ i : Fin m, matRowSum (adafactorApprox V) i = matRowSum V i) ∧
      (∀ j : Fin n, matColSum (adafactorApprox V) j = matColSum V j) ∧
      matTotalSum (adafactorApprox V) = matTotalSum V ∧
      ((∀ i j, 0 ≤ V i j) → ∀ i j, 0 ≤ adafactorApprox V i j)) ∧
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
      (∀ i, 0 < u i) → (∀ j, 0 < v j) →
      ∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
    (∀ m n : ℕ, 3 ≤ m → 3 ≤ n → m + n < m * n) := by
  refine ⟨?_, ?_, fun m n hm hn => by nlinarith⟩
  · intro m n V hS
    have hsum_col : ∑ j : Fin n, matColSum V j = matTotalSum V := by
      unfold matColSum matTotalSum
      exact Finset.sum_comm
    have hsum_row : ∑ i : Fin m, matRowSum V i = matTotalSum V := rfl
    have hrow : ∀ i : Fin m, matRowSum (adafactorApprox V) i = matRowSum V i := fun i => by
      unfold matRowSum adafactorApprox
      rw [← Finset.sum_div, ← Finset.mul_sum, hsum_col]
      exact mul_div_cancel_right₀ _ hS.ne'
    have hcol : ∀ j : Fin n, matColSum (adafactorApprox V) j = matColSum V j := fun j => by
      unfold matColSum adafactorApprox
      rw [← Finset.sum_div, ← Finset.sum_mul, hsum_row]
      exact mul_div_cancel_left₀ _ hS.ne'
    refine ⟨hrow, hcol, ?_, fun hnn i j => ?_⟩
    · unfold matTotalSum
      change ∑ i : Fin m, matRowSum (adafactorApprox V) i = matTotalSum V
      simp_rw [hrow]; exact hsum_row
    · unfold adafactorApprox
      exact div_nonneg
        (mul_nonneg (Finset.sum_nonneg fun b _ => hnn i b)
          (Finset.sum_nonneg fun a _ => hnn a j))
        hS.le
  · intro m n hm hn u v hu hv i j
    have hU_pos : 0 < ∑ a : Fin m, u a :=
      Finset.sum_pos (fun a _ => hu a) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hV_pos : 0 < ∑ b : Fin n, v b :=
      Finset.sum_pos (fun b _ => hv b) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    unfold adafactorApprox matRowSum matColSum matTotalSum
    have hr : ∑ b : Fin n, u i * v b = u i * ∑ b : Fin n, v b := (Finset.mul_sum ..).symm
    have hc : ∑ a : Fin m, u a * v j = (∑ a : Fin m, u a) * v j := (Finset.sum_mul ..).symm
    have htot : ∑ a : Fin m, ∑ b : Fin n, u a * v b = (∑ a : Fin m, u a) * (∑ b : Fin n, v b) := by
      simp_rw [← Finset.mul_sum]; exact (Finset.sum_mul ..).symm
    rw [hr, hc, htot]
    field_simp [hU_pos.ne', hV_pos.ne']

end Adafactor

/-! ### 2. Global Gradient Clipping Descent & Trust Region (`O02 × O11`) -/

section GradClip

/-- Global `ℓ₂`/Hilbert gradient clipping `clip(g, B) = min(1, B / ‖g‖) • g` (zero at `g = 0`). -/
noncomputable def gradClip_o12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ) (g : E) : E :=
  min 1 (B / ‖g‖) • g

/-- **O12 Theorem 2 (Global Gradient Clipping Exact Norm, Direction & `L`-Smooth Monotonic Descent)**:
In ANY real inner product space `E` with threshold `B > 0`:
1. Exact norm cap: `‖gradClip_o12 B g‖ = min ‖g‖ B ≤ B`;
2. Exact directional inner product: `⟪g, gradClip_o12 B g⟫ = min ‖g‖ B * ‖g‖ ≥ 0` (and `> 0` if `g ≠ 0`);
3. `L`-smooth descent for ANY `0 < η ≤ L⁻¹` and arbitrarily huge gradient spike `g`:
   `fnext ≤ fx - (η / 2) * (min ‖g‖ B * ‖g‖)`! -/
theorem gradClip_norm_inner_and_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : ℝ} (hB : 0 < B) (g : E) :
    ‖gradClip_o12 B g‖ = min ‖g‖ B ∧
    ‖gradClip_o12 B g‖ ≤ B ∧
    inner ℝ g (gradClip_o12 B g) = min ‖g‖ B * ‖g‖ ∧
    (g ≠ 0 → 0 < inner ℝ g (gradClip_o12 B g)) ∧
    (∀ (fx fnext η L : ℝ), 0 < L → 0 < η → η ≤ L⁻¹ →
      fnext ≤ fx - η * inner ℝ g (gradClip_o12 B g) + (L * η ^ 2 / 2) * ‖gradClip_o12 B g‖ ^ 2 →
      fnext ≤ fx - (η / 2) * (min ‖g‖ B * ‖g‖)) := by
  have hnorm : ‖gradClip_o12 B g‖ = min ‖g‖ B := by
    unfold gradClip_o12
    by_cases hg : g = 0
    · simp [hg, hB.le]
    · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
      have hc_nn : 0 ≤ min 1 (B / ‖g‖) := le_min (by norm_num) (div_nonneg hB.le hgn.le)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
      by_cases hle : ‖g‖ ≤ B
      · rw [min_eq_left ((one_le_div hgn).mpr hle), min_eq_left hle, one_mul]
      · push_neg at hle
        rw [min_eq_right ((div_le_one hgn).mpr hle.le), min_eq_right hle.le,
          div_mul_cancel₀ B hgn.ne']
  have hinner : inner ℝ g (gradClip_o12 B g) = min ‖g‖ B * ‖g‖ := by
    unfold gradClip_o12
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hg : g = 0
    · simp [hg]
    · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
      by_cases hle : ‖g‖ ≤ B
      · rw [min_eq_left ((one_le_div hgn).mpr hle), min_eq_left hle]; ring
      · push_neg at hle
        rw [min_eq_right ((div_le_one hgn).mpr hle.le), min_eq_right hle.le]
        field_simp [hgn.ne']
  refine ⟨hnorm, hnorm ▸ min_le_right _ _, hinner, fun hg => ?_, ?_⟩
  · rw [hinner]
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    exact mul_pos (lt_min hgn hB) hgn
  · intro fx fnext η L hL hη hηL hdesc
    rw [hnorm, hinner] at hdesc
    have hLη : L * η ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hηL hL.le
      rwa [mul_inv_cancel₀ hL.ne'] at this
    have hm_nn : 0 ≤ min ‖g‖ B := le_min (norm_nonneg g) hB.le
    have hquad : (L * η ^ 2 / 2) * (min ‖g‖ B) ^ 2 ≤ (η / 2) * (min ‖g‖ B * ‖g‖) := by
      have h1 : L * η ^ 2 * (min ‖g‖ B) ^ 2 ≤ η * (min ‖g‖ B) ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hLη (mul_nonneg hη.le (sq_nonneg (min ‖g‖ B)))
        linarith
      have h2 : η * (min ‖g‖ B) ^ 2 ≤ η * (min ‖g‖ B * ‖g‖) := by
        have h := mul_le_mul_of_nonneg_left (min_le_left ‖g‖ B) (mul_nonneg hη.le hm_nn)
        nlinarith
      linarith
    linarith

end GradClip

/-! ### 3. Cosine Decay Schedule Exact Envelope (`O08 × O09`) -/

section CosineDecay

/-- Standard cosine-annealing learning-rate schedule
`η_cos(t) = η_min + (η_max - η_min) * (1 + cos(π t / T)) / 2`. -/
noncomputable def cosineLR (η_min η_max T t : ℝ) : ℝ :=
  η_min + (η_max - η_min) * (1 + Real.cos (Real.pi * t / T)) / 2

/-- **O12 Theorem 3 (Cosine Decay Exact Endpoints, Monotonicity & Envelope)**:
For `T > 0` and `η_min ≤ η_max`:
1. Exact values `cosineLR 0 = η_max`, `cosineLR (T/2) = (η_max + η_min)/2`, `cosineLR T = η_min`;
2. `AntitoneOn (cosineLR η_min η_max T) (Set.Icc 0 T)`;
3. Exact envelope `∀ t ∈ [0, T], η_min ≤ cosineLR t ∧ cosineLR t ≤ η_max`! -/
theorem cosineLR_endpoints_bounds_and_antitone {η_min η_max T : ℝ}
    (hT : 0 < T) (hη : η_min ≤ η_max) :
    cosineLR η_min η_max T 0 = η_max ∧
    cosineLR η_min η_max T (T / 2) = (η_max + η_min) / 2 ∧
    cosineLR η_min η_max T T = η_min ∧
    AntitoneOn (cosineLR η_min η_max T) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T,
      η_min ≤ cosineLR η_min η_max T t ∧ cosineLR η_min η_max T t ≤ η_max) := by
  have h0 : cosineLR η_min η_max T 0 = η_max := by
    unfold cosineLR; simp; ring
  have hmid : cosineLR η_min η_max T (T / 2) = (η_max + η_min) / 2 := by
    unfold cosineLR
    have harg : Real.pi * (T / 2) / T = Real.pi / 2 := by field_simp [hT.ne']
    rw [harg, Real.cos_pi_div_two]; ring
  have h1 : cosineLR η_min η_max T T = η_min := by
    unfold cosineLR
    have harg : Real.pi * T / T = Real.pi := by field_simp [hT.ne']
    rw [harg, Real.cos_pi]; ring
  have hanti : AntitoneOn (cosineLR η_min η_max T) (Set.Icc 0 T) := by
    intro a ha b hb hab
    unfold cosineLR
    have harg_a : Real.pi * a / T ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg (mul_nonneg Real.pi_pos.le ha.1) hT.le,
        (div_le_iff₀ hT).mpr (by nlinarith [Real.pi_pos, ha.2])⟩
    have harg_b : Real.pi * b / T ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg (mul_nonneg Real.pi_pos.le hb.1) hT.le,
        (div_le_iff₀ hT).mpr (by nlinarith [Real.pi_pos, hb.2])⟩
    have harg_le : Real.pi * a / T ≤ Real.pi * b / T :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab Real.pi_pos.le) hT.le
    have hcos_le : Real.cos (Real.pi * b / T) ≤ Real.cos (Real.pi * a / T) :=
      Real.strictAntiOn_cos.antitoneOn harg_a harg_b harg_le
    nlinarith
  refine ⟨h0, hmid, h1, hanti, fun t ht => ?_⟩
  have hlo := hanti ht ⟨hT.le, le_rfl⟩ ht.2
  have hhi := hanti ⟨le_rfl, hT.le⟩ ht ht.1
  rw [h1] at hlo
  rw [h0] at hhi
  exact ⟨hlo, hhi⟩

end CosineDecay

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **O12 Concrete Witnesses**:
1. **`Adafactor`**: `3 × 3` rank-1 matrix `u = (1, 2, 3), v = (1, 1, 2)` reconstructed with **zero error**
   (`6 < 9`), `2 × 2` identity fails exact rank-1 (`1/2 ≠ 1`), and `100 × 100` achieves `50×` compression;
2. **Global Gradient Clipping**: spike `g = 1000 : ℝ` clipped at `B = 1` gives `‖clip‖ = 1` and
   guaranteed `L = 2, η = 1/2` descent drop `250`;
3. **Cosine Decay**: `η_min = 1/10, η_max = 1, T = 100` hits `11/20` at midpoint `t = 50`! -/
theorem adafactor_clip_cosine_o12_witness :
    ((let u : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3
      let v : Fin 3 → ℝ := fun j => match j with | 0 => 1 | 1 => 1 | 2 => 2
      (∀ i j, adafactorApprox (fun a b => u a * v b) i j = u i * v j) ∧
        3 + 3 < 3 * 3) ∧
     (let I2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
      adafactorApprox I2 0 0 = 1 / 2 ∧ adafactorApprox I2 0 0 ≠ I2 0 0) ∧
     (100 * 100 = 50 * (100 + 100))) ∧
    (‖gradClip_o12 1 (1000 : ℝ)‖ = 1 ∧
      ∀ fx fnext : ℝ,
        fnext ≤ fx - (1 / 2) * inner ℝ (1000 : ℝ) (gradClip_o12 1 (1000 : ℝ)) +
          (2 * (1 / 2 : ℝ) ^ 2 / 2) * ‖gradClip_o12 1 (1000 : ℝ)‖ ^ 2 →
        fnext ≤ fx - 250) ∧
    (cosineLR (1 / 10) 1 100 50 = 11 / 20) := by
  refine ⟨⟨?_, ?_, by norm_num⟩, ?_, ?_⟩
  · dsimp only
    let u : Fin 3 → ℝ := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3
    let v : Fin 3 → ℝ := fun j => match j with | 0 => 1 | 1 => 1 | 2 => 2
    have hu : ∀ i : Fin 3, 0 < u i := by intro i; fin_cases i <;> norm_num [u]
    have hv : ∀ j : Fin 3, 0 < v j := by intro j; fin_cases j <;> norm_num [v]
    exact ⟨fun i j => adafactor_marginals_rank1_and_mem.2.1 (by norm_num) (by norm_num) u v hu hv i j,
      by norm_num⟩
  · dsimp only
    let I2 : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
    have hval : adafactorApprox I2 0 0 = 1 / 2 := by
      unfold adafactorApprox matRowSum matColSum matTotalSum
      simp [I2]
    exact ⟨hval, by rw [hval]; norm_num [I2]⟩
  · have hc := gradClip_norm_inner_and_descent (E := ℝ) (B := 1) (by norm_num) (1000 : ℝ)
    refine ⟨by simpa [Real.norm_eq_abs] using hc.1, fun fx fnext hdesc => ?_⟩
    have hd := hc.2.2.2.2 fx fnext (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) hdesc
    norm_num [Real.norm_eq_abs] at hd
    exact hd
  · have hm := (cosineLR_endpoints_bounds_and_antitone (η_min := 1 / 10) (η_max := 1) (T := 100)
      (by norm_num) (by norm_num)).2.1
    norm_num at hm
    exact hm

end TheoryLab.NNSubRiemannian
