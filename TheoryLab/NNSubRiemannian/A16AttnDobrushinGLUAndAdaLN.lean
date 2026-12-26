import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-!
# A16 (`A01 × A03 × A07 × A08 × A14 × D03` | Deepens `A-1`, `A-3`, `A-4`, `A-5`):
# Normed-Space Attention Dobrushin Contraction, `Sigmoid-GLU` Gradient Highway & `AdaLN-Zero` (DiT) Identity Init

Formalizes three general, high-dimensional neural architecture theorems:

1. **Arbitrary Normed-Space Attention Dobrushin Contraction & Hilbert Energy Law
   (`attention_dobrushin_contraction`, `attention_doubly_stochastic_energy`)**:
   - Over ANY real normed space `E`, sequence length `T`, values `V : Fin T → E`, and row-stochastic
     attention matrix `P : Fin T → Fin T → ℝ` (`P i j ≥ 0`, `∑_j P i j = 1`):
     - Exact convex-hull norm non-expansion: `(∀ j, ‖V j‖ ≤ R) → ‖attnOut P V i‖ ≤ R`;
     - Exact translation equivariance: `attnOut P (fun j => V j + c) i = attnOut P V i + c`;
     - Exact **Dobrushin pairwise diameter contraction**:
       `(∀ j k, ‖V j - V k‖ ≤ D) → ‖attnOut P V i₁ - attnOut P V i₂‖ ≤ (1 - rowOverlap (P i₁) (P i₂)) * D`
       where `rowOverlap p q = ∑_j min (p j) (q j)`!
   - Over ANY real inner-product space `E`, for any **doubly-stochastic** `P` (`∑_i P i j = 1`):
     - Exact Hilbert energy contraction: **`∑_i ‖attnOut P V i‖² ≤ ∑_j ‖V_j‖²`**!

2. **`Sigmoid-GLU` Norm-Preservation & Gradient-Highway Bound (`sigmoid_glu_highway_and_bilinear`)**:
   - For `sgluSig x = 1 / (1 + exp (-x))` and `sigmoidGLU u v = sgluSig u * v`:
     - Global boundedness `0 < sgluSig u < 1` and `|sigmoidGLU u v| ≤ |v|` (strict `<` if `v ≠ 0`);
     - Coordinatewise `ℝ^d` energy contraction `∑ (sigmoidGLU (u i) (v i))² ≤ ∑ (v i)²`;
     - Exact value-highway derivative: `HasDerivAt (sigmoidGLU u) (sgluSig u) v` with `|sgluSig u| < 1`;
     - Exact gate derivative bounded by `|v| / 4`: `HasDerivAt (fun u => sigmoidGLU u v) (sgluSig u * (1 - sgluSig u) * v) u`
       and `|sgluSig u * (1 - sgluSig u) * v| ≤ |v| / 4`;
     - Exact bilinear Lipschitz inequality `|u₁ v₁ - u₂ v₂| ≤ |u₁| |v₁ - v₂| + |v₂| |u₁ - u₂|`.

3. **`AdaLN-Zero` (DiT, Peebles & Xie 2023) Identity-Init Symmetry Breaking (`adaln_zero_identity_and_symmetry_breaking`)**:
   - Over ANY real normed space `E`, for `adaLNZero h hNorm α γ β = h + α • ((1 + γ) • hNorm + β)`:
     - Exact identity preservation at `α = 0`: `adaLNZero h hNorm 0 γ β = h`;
     - Exact `α`-derivative `(1 + γ) • hNorm + β`;
     - Exact `γ`-derivative `α • hNorm` (zero-locked at `α = 0`, unlocked whenever `α ≠ 0 ∧ hNorm ≠ 0`);
     - Exact `β`-Fréchet derivative `α • id` (zero-locked at `α = 0`, unlocked whenever `α ≠ 0`).

4. **Concrete Quantitative Witnesses (`attn_glu_adaln_a16_witness`)**:
   - `2×2` attention `P = ![![3/4, 1/4], ![1/4, 3/4]]` on `V = ((0, 0), (4, 0))` attaining **exact**
     Dobrushin tightness (`4 → 2 = (1/2) * 4`) and strict Hilbert energy drop (`16 → 10`);
   - `Sigmoid-GLU` on `ℝ²` (`u = (0, 0), v = (3, -4)`): exact output energy `25/4 < 25`;
   - `AdaLN-Zero` on `ℝ²`: `α = 0` identity & zero lock vs. `α = 1/2` giving `γ`-derivative `(1, 0) ≠ 0`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Arbitrary Normed-Space Attention Dobrushin Contraction (`A01 × A07 × D03`) -/

section AttentionDobrushin

/-- Attention-weighted output `(P V)_i = ∑_j P_{ij} • V_j` in any real vector space `E`. -/
def attnOut {T : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E) (i : Fin T) : E :=
  ∑ j : Fin T, P i j • V j

/-- Row overlap `∑_j min (p j) (q j)` (complement of the Dobrushin ergodicity coefficient). -/
def rowOverlap {T : ℕ} (p q : Fin T → ℝ) : ℝ :=
  ∑ j : Fin T, min (p j) (q j)

/-- **A16 Theorem 1a (Normed-Space Attention Convex-Hull, Shift Equivariance & Dobrushin Contraction)**:
Over ANY real normed space `E`, for any row-stochastic attention matrix `P : Fin T → Fin T → ℝ`
(`P i j ≥ 0`, `∑_j P i j = 1`) and values `V : Fin T → E`:
1. Convex-hull norm bound: `(∀ j, ‖V j‖ ≤ R) → ‖attnOut P V i‖ ≤ R`;
2. Exact translation equivariance: `attnOut P (fun j => V j + c) i = attnOut P V i + c`;
3. Exact Dobrushin pairwise diameter contraction:
   `(∀ j k, ‖V j - V k‖ ≤ D) → ‖attnOut P V i₁ - attnOut P V i₂‖ ≤ (1 - rowOverlap (P i₁) (P i₂)) * D`. -/
theorem attention_dobrushin_contraction {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j) (hP_row : ∀ i, ∑ j : Fin T, P i j = 1) :
    (∀ (i : Fin T) (R : ℝ), (∀ j, ‖V j‖ ≤ R) → ‖attnOut P V i‖ ≤ R) ∧
    (∀ (i : Fin T) (c : E), attnOut P (fun j => V j + c) i = attnOut P V i + c) ∧
    (∀ (i₁ i₂ : Fin T) (D : ℝ), (∀ j k, ‖V j - V k‖ ≤ D) →
      ‖attnOut P V i₁ - attnOut P V i₂‖ ≤ (1 - rowOverlap (P i₁) (P i₂)) * D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i R hR
    calc ‖attnOut P V i‖
        ≤ ∑ j : Fin T, ‖P i j • V j‖ := norm_sum_le _ _
      _ = ∑ j : Fin T, P i j * ‖V j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP_nn i j)]
      _ ≤ ∑ j : Fin T, P i j * R :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hR j) (hP_nn i j)
      _ = (∑ j : Fin T, P i j) * R := (Finset.sum_mul _ _ _).symm
      _ = R := by rw [hP_row i, one_mul]
  · intro i c
    unfold attnOut
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hP_row i, one_smul]
  · intro i₁ i₂ D hD
    let p' : Fin T → ℝ := fun j => P i₁ j - min (P i₁ j) (P i₂ j)
    let q' : Fin T → ℝ := fun j => P i₂ j - min (P i₁ j) (P i₂ j)
    set S : ℝ := 1 - rowOverlap (P i₁) (P i₂)
    have hp'_nn : ∀ j, 0 ≤ p' j := fun j => sub_nonneg.mpr (min_le_left _ _)
    have hq'_nn : ∀ j, 0 ≤ q' j := fun j => sub_nonneg.mpr (min_le_right _ _)
    have hsum_p' : ∑ j : Fin T, p' j = S := by
      dsimp only [S, p']; unfold rowOverlap
      rw [Finset.sum_sub_distrib, hP_row i₁]
    have hsum_q' : ∑ j : Fin T, q' j = S := by
      dsimp only [S, q']; unfold rowOverlap
      rw [Finset.sum_sub_distrib, hP_row i₂]
    have hS_nn : 0 ≤ S := by rw [← hsum_p']; exact Finset.sum_nonneg fun j _ => hp'_nn j
    have hdiff_eq : attnOut P V i₁ - attnOut P V i₂ =
        ∑ j : Fin T, p' j • V j - ∑ k : Fin T, q' k • V k := by
      unfold attnOut
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [p', q']
      rw [sub_smul, sub_smul]
      abel
    rw [hdiff_eq]
    by_cases hS0 : S = 0
    · have hp0 : ∀ j, p' j = 0 := fun j =>
        le_antisymm (by
          have hle := Finset.single_le_sum (fun m _ => hp'_nn m) (Finset.mem_univ j)
          linarith [hsum_p', hS0]) (hp'_nn j)
      have hq0 : ∀ j, q' j = 0 := fun j =>
        le_antisymm (by
          have hle := Finset.single_le_sum (fun m _ => hq'_nn m) (Finset.mem_univ j)
          linarith [hsum_q', hS0]) (hq'_nn j)
      simp [hp0, hq0, hS0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hscaled : S • (∑ j : Fin T, p' j • V j - ∑ k : Fin T, q' k • V k) =
          ∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) • (V j - V k) := by
        have h1 : S • ∑ j : Fin T, p' j • V j = ∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) • V j := by
          rw [← hsum_q', Finset.sum_smul]
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm]
        have h2 : S • ∑ k : Fin T, q' k • V k = ∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) • V k := by
          rw [← hsum_p', Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]
        rw [smul_sub, h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
      have hnorm_scaled : S * ‖∑ j : Fin T, p' j • V j - ∑ k : Fin T, q' k • V k‖ ≤ S * (S * D) := by
        have hlhs : S * ‖∑ j : Fin T, p' j • V j - ∑ k : Fin T, q' k • V k‖ =
            ‖S • (∑ j : Fin T, p' j • V j - ∑ k : Fin T, q' k • V k)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos]
        rw [hlhs, hscaled]
        calc ‖∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) • (V j - V k)‖
            ≤ ∑ j : Fin T, ‖∑ k : Fin T, (p' j * q' k) • (V j - V k)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin T, ∑ k : Fin T, ‖(p' j * q' k) • (V j - V k)‖ :=
              Finset.sum_le_sum fun j _ => norm_sum_le _ _
          _ = ∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) * ‖V j - V k‖ := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp'_nn j) (hq'_nn k))]
          _ ≤ ∑ j : Fin T, ∑ k : Fin T, (p' j * q' k) * D := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
              exact mul_le_mul_of_nonneg_left (hD j k) (mul_nonneg (hp'_nn j) (hq'_nn k))
          _ = (∑ j : Fin T, p' j) * ((∑ k : Fin T, q' k) * D) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = S * (S * D) := by rw [hsum_p', hsum_q']
      exact le_of_mul_le_mul_left hnorm_scaled hS_pos

/-- **A16 Theorem 1b (Doubly-Stochastic Attention Hilbert Energy Contraction)**:
Over ANY real inner-product space `E`, if `P` is doubly stochastic (`P i j ≥ 0`, row sums `= 1`,
column sums `= 1`), then `∑_i ‖attnOut P V i‖² ≤ ∑_j ‖V_j‖²`! -/
theorem attention_doubly_stochastic_energy {T : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin T → Fin T → ℝ) (V : Fin T → E)
    (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_row : ∀ i, ∑ j : Fin T, P i j = 1)
    (hP_col : ∀ j, ∑ i : Fin T, P i j = 1) :
    ∑ i : Fin T, ‖attnOut P V i‖ ^ 2 ≤ ∑ j : Fin T, ‖V j‖ ^ 2 := by
  have hrow_jensen : ∀ i : Fin T, ‖attnOut P V i‖ ^ 2 ≤ ∑ j : Fin T, P i j * ‖V j‖ ^ 2 := by
    intro i
    set μ : E := attnOut P V i
    have hnn : 0 ≤ ∑ j : Fin T, P i j * ‖V j - μ‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hP_nn i j) (sq_nonneg _)
    have hexp : ∑ j : Fin T, P i j * ‖V j - μ‖ ^ 2 =
        (∑ j : Fin T, P i j * ‖V j‖ ^ 2) - ‖μ‖ ^ 2 := by
      have hterm : ∀ j : Fin T, P i j * ‖V j - μ‖ ^ 2 =
          P i j * ‖V j‖ ^ 2 - 2 * inner ℝ (P i j • V j) μ + P i j * ‖μ‖ ^ 2 := fun j => by
        rw [norm_sub_sq_real, inner_smul_left]
        simp only [conj_trivial]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hP_row i, one_mul, ← sum_inner]
      change (∑ j : Fin T, P i j * ‖V j‖ ^ 2) - 2 * inner ℝ μ μ + ‖μ‖ ^ 2 = _
      rw [real_inner_self_eq_norm_sq]; ring
    linarith
  calc ∑ i : Fin T, ‖attnOut P V i‖ ^ 2
      ≤ ∑ i : Fin T, ∑ j : Fin T, P i j * ‖V j‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow_jensen i
    _ = ∑ j : Fin T, ∑ i : Fin T, P i j * ‖V j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin T, ‖V j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, hP_col j, one_mul]

end AttentionDobrushin

/-! ### 2. `Sigmoid-GLU` Norm-Preservation & Gradient-Highway Bound (`A02 × A07 × A14 × A15`) -/

section SigmoidGLU

/-- Standard logistic sigmoid gate `1 / (1 + exp (-x))`. -/
noncomputable def sgluSig (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- Sigmoid-gated linear unit `sgluSig u * v`. -/
noncomputable def sigmoidGLU (u v : ℝ) : ℝ := sgluSig u * v

/-- **A16 Theorem 2 (`Sigmoid-GLU` Norm Preservation, Gradient Highway & Bilinear Lipschitz Law)**:
1. `0 < sgluSig u ∧ sgluSig u < 1`;
2. Global contraction `|sigmoidGLU u v| ≤ |v|` (strict `<` if `v ≠ 0`) and `ℝ^d` energy contraction
   `∑ (sigmoidGLU (u i) (v i))² ≤ ∑ (v i)²`;
3. Value gradient highway: `HasDerivAt (sigmoidGLU u) (sgluSig u) v` with `|sgluSig u| < 1`;
4. Gate derivative bound: `HasDerivAt (fun u => sigmoidGLU u v) (sgluSig u * (1 - sgluSig u) * v) u`
   with `|sgluSig u * (1 - sgluSig u) * v| ≤ |v| / 4`;
5. Exact bilinear product Lipschitz bound: `|u₁ * v₁ - u₂ * v₂| ≤ |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂|`. -/
theorem sigmoid_glu_highway_and_bilinear :
    (∀ u : ℝ, 0 < sgluSig u ∧ sgluSig u < 1) ∧
    (∀ u v : ℝ, |sigmoidGLU u v| ≤ |v| ∧ (v ≠ 0 → |sigmoidGLU u v| < |v|)) ∧
    (∀ {d : ℕ} (u v : Fin d → ℝ),
      ∑ i : Fin d, (sigmoidGLU (u i) (v i)) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2) ∧
    (∀ u v : ℝ, HasDerivAt (fun x => sigmoidGLU u x) (sgluSig u) v ∧ |sgluSig u| < 1) ∧
    (∀ u v : ℝ,
      HasDerivAt (fun x => sigmoidGLU x v) (sgluSig u * (1 - sgluSig u) * v) u ∧
      |sgluSig u * (1 - sgluSig u) * v| ≤ |v| / 4) ∧
    (∀ u₁ u₂ v₁ v₂ : ℝ, |u₁ * v₁ - u₂ * v₂| ≤ |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂|) := by
  have hsig : ∀ u : ℝ, 0 < sgluSig u ∧ sgluSig u < 1 := fun u => by
    unfold sgluSig
    have hden : 0 < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    exact ⟨div_pos one_pos hden, (div_lt_one hden).mpr (by linarith [Real.exp_pos (-u)])⟩
  have hsig_deriv : ∀ u : ℝ, HasDerivAt sgluSig (sgluSig u * (1 - sgluSig u)) u := by
    intro u
    have hden_pos : 0 < 1 + Real.exp (-u) := by linarith [Real.exp_pos (-u)]
    have hexp : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_neg u).exp
      exact h1.const_add 1
    have hq := (hasDerivAt_const u (1 : ℝ)).div hexp hden_pos.ne'
    have hval : (0 * (1 + Real.exp (-u)) - 1 * -Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2 =
        sgluSig u * (1 - sgluSig u) := by
      unfold sgluSig
      field_simp [hden_pos.ne']; ring
    rw [hval] at hq
    exact hq
  refine ⟨hsig, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold sigmoidGLU
    rw [abs_mul, abs_of_pos (hsig u).1]
    exact ⟨by nlinarith [(hsig u).2, abs_nonneg v],
      fun hv => by nlinarith [(hsig u).2, abs_pos.mpr hv]⟩
  · intro d u v
    refine Finset.sum_le_sum fun i _ => ?_
    unfold sigmoidGLU
    have hsq : (sgluSig (u i)) ^ 2 ≤ 1 := by nlinarith [(hsig (u i)).1, (hsig (u i)).2]
    nlinarith [sq_nonneg (v i)]
  · intro u v
    unfold sigmoidGLU
    have h := (hasDerivAt_id v).const_mul (sgluSig u)
    refine ⟨by simpa using h, by rw [abs_of_pos (hsig u).1]; exact (hsig u).2⟩
  · intro u v
    unfold sigmoidGLU
    have hd := (hsig_deriv u).mul_const v
    have ht_nn : 0 ≤ sgluSig u * (1 - sgluSig u) :=
      mul_nonneg (hsig u).1.le (by linarith [(hsig u).2])
    have ht_le : sgluSig u * (1 - sgluSig u) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (sgluSig u - 1 / 2)]
    refine ⟨hd, ?_⟩
    rw [abs_mul, abs_of_nonneg ht_nn]
    nlinarith [abs_nonneg v]
  · intro u₁ u₂ v₁ v₂
    calc |u₁ * v₁ - u₂ * v₂|
        = |u₁ * (v₁ - v₂) + v₂ * (u₁ - u₂)| := by ring_nf
      _ ≤ |u₁ * (v₁ - v₂)| + |v₂ * (u₁ - u₂)| := abs_add_le _ _
      _ = |u₁| * |v₁ - v₂| + |v₂| * |u₁ - u₂| := by rw [abs_mul, abs_mul]

end SigmoidGLU

/-! ### 3. `AdaLN-Zero` (DiT) Identity-Init Symmetry Breaking (`A03 × A08 × A14`) -/

section AdaLNZero

/-- `AdaLN-Zero` (Peebles & Xie 2023, DiT) gated residual modulation in any real normed space `E`:
`h + α • ((1 + γ) • hNorm + β)`. -/
def adaLNZero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h hNorm : E) (α γ : ℝ) (β : E) : E :=
  h + α • ((1 + γ) • hNorm + β)

/-- **A16 Theorem 3 (`AdaLN-Zero` Identity Initialization & Zero-Derivative Symmetry Breaking)**:
Over ANY real normed space `E`:
1. Exact identity map at `α = 0`: `adaLNZero h hNorm 0 γ β = h`;
2. Exact `α`-derivative `(1 + γ) • hNorm + β` (for all `α, γ, β`);
3. Exact `γ`-derivative `α • hNorm`: vanishes identically at `α = 0`, and is nonzero whenever
   `α ≠ 0 ∧ hNorm ≠ 0`;
4. Exact `β`-Fréchet derivative `α • id`: vanishes identically at `α = 0`, and is nonzero whenever
   `α ≠ 0` (on any nontrivial `E`). -/
theorem adaln_zero_identity_and_symmetry_breaking {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h hNorm β : E) (α γ : ℝ) :
    adaLNZero h hNorm 0 γ β = h ∧
    HasDerivAt (fun a : ℝ => adaLNZero h hNorm a γ β) ((1 + γ) • hNorm + β) α ∧
    HasDerivAt (fun g : ℝ => adaLNZero h hNorm α g β) (α • hNorm) γ ∧
    (α = 0 → α • hNorm = 0) ∧
    (α ≠ 0 → hNorm ≠ 0 → α • hNorm ≠ 0) ∧
    HasFDerivAt (fun b : E => adaLNZero h hNorm α γ b)
      (α • ContinuousLinearMap.id ℝ E) β ∧
    (α = 0 → (α • ContinuousLinearMap.id ℝ E) = 0) := by
  refine ⟨by simp [adaLNZero], ?_, ?_, fun h0 => by simp [h0],
    fun hα hn => smul_ne_zero hα hn, ?_, fun h0 => by simp [h0]⟩
  · unfold adaLNZero
    have h1 := ((hasDerivAt_id α).smul_const ((1 + γ) • hNorm + β)).const_add h
    simpa using h1
  · unfold adaLNZero
    have h1 : HasDerivAt (fun g : ℝ => 1 + g) 1 γ := by
      simpa using (hasDerivAt_id γ).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun g : ℝ => (1 + g) • hNorm + β) hNorm γ := by
      simpa using (h1.smul_const hNorm).add_const β
    have h3 : HasDerivAt (fun g : ℝ => h + α • ((1 + g) • hNorm + β)) (α • hNorm) γ := by
      simpa using (h2.const_smul α).const_add h
    exact h3
  · unfold adaLNZero
    have h1 : HasFDerivAt (fun b : E => (1 + γ) • hNorm + b) (ContinuousLinearMap.id ℝ E) β := by
      simpa using (hasFDerivAt_id β).const_add ((1 + γ) • hNorm)
    simpa using (h1.const_smul α).const_add h

end AdaLNZero

/-! ### 4. Concrete Quantitative Witnesses (`attn_glu_adaln_a16_witness`) -/

section Witnesses

/-- **A16 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `2×2` attention `P = ![![3/4, 1/4], ![1/4, 3/4]]` on `V = ((0, 0), (4, 0))` in `ℝ²`:
   overlap `1/2`, **exact** Dobrushin tightness `‖(PV)_0 - (PV)_1‖ = 2 = (1 - 1/2) * 4`,
   and strict Hilbert energy drop `∑ ‖(PV)_i‖² = 10 < 16 = ∑ ‖V_j‖²`;
2. `Sigmoid-GLU` on `ℝ²` (`u = (0, 0), v = (3, -4)`): `sgluSig 0 = 1/2`, output energy `25/4 < 25`;
3. `AdaLN-Zero` on `ℝ²` (`h = (1, 2), hNorm = (2, 0), β = (0, 1), γ = 0`): identity at `α = 0`
   with zero `γ`-derivative, and unlocked `γ`-derivative `(1, 0) ≠ 0` at `α = 1/2`. -/
theorem attn_glu_adaln_a16_witness :
    (let P : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
     let v0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
     let v1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 0]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![v0, v1]
     rowOverlap (P 0) (P 1) = 1 / 2 ∧
     ‖attnOut P V 0 - attnOut P V 1‖ = 2 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 = 10 ∧
     ∑ j : Fin 2, ‖V j‖ ^ 2 = 16 ∧
     ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 < ∑ j : Fin 2, ‖V j‖ ^ 2) ∧
    (sgluSig 0 = 1 / 2 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 = 25 / 4 ∧
     ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 <
       ∑ i : Fin 2, ((![3, -4] : Fin 2 → ℝ) i) ^ 2) ∧
    (let h : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     let hNorm : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
     let β : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
     adaLNZero h hNorm 0 0 β = h ∧
     (1 / 2 : ℝ) • hNorm ≠ 0 ∧
     ((1 / 2 : ℝ) • hNorm) 0 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P v0 v1 V
    have hov : rowOverlap (P 0) (P 1) = 1 / 2 := by
      unfold rowOverlap; simp [P, Fin.sum_univ_two]; norm_num
    have hdiff_sq : ‖attnOut P V 0 - attnOut P V 1‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [attnOut, P, V, v0, v1, Fin.sum_univ_two]; norm_num
    have hdiff : ‖attnOut P V 0 - attnOut P V 1‖ = 2 := by
      nlinarith [norm_nonneg (attnOut P V 0 - attnOut P V 1)]
    have he_out : ∑ i : Fin 2, ‖attnOut P V i‖ ^ 2 = 10 := by
      rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [attnOut, P, V, v0, v1, Fin.sum_univ_two]; norm_num
    have he_in : ∑ j : Fin 2, ‖V j‖ ^ 2 = 16 := by
      rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [V, v0, v1, Fin.sum_univ_two]; norm_num
    exact ⟨hov, hdiff, he_out, he_in, by linarith⟩
  · have hs0 : sgluSig 0 = 1 / 2 := by unfold sgluSig; norm_num
    have hout : ∑ i : Fin 2, (sigmoidGLU (![0, 0] i) (![3, -4] i)) ^ 2 = 25 / 4 := by
      simp [sigmoidGLU, hs0, Fin.sum_univ_two]; norm_num
    have hin : ∑ i : Fin 2, ((![3, -4] : Fin 2 → ℝ) i) ^ 2 = 25 := by
      simp [Fin.sum_univ_two]; norm_num
    exact ⟨hs0, hout, by linarith⟩
  · intro h hNorm β
    have h1 := (adaln_zero_identity_and_symmetry_breaking h hNorm β (1 / 2) 0).1
    have hne : hNorm ≠ 0 := by
      intro heq
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
      simp [hNorm] at this
    have h2 := (adaln_zero_identity_and_symmetry_breaking h hNorm β (1 / 2) 0).2.2.2.2.1 (by norm_num) hne
    have h3 : ((1 / 2 : ℝ) • hNorm) 0 = 1 := by simp [hNorm]
    exact ⟨h1, h2, h3⟩

end Witnesses

end TheoryLab.NNSubRiemannian
