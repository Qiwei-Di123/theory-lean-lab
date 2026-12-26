import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# O18 (`O01 × O04 × O05 × O12 × O15 × O16 × O17` | Deepens `O-1`, `O-2`, `O-3`, `O-5`):
# Hilbert `Gradient Clipping` Projection Optimality, `AdaGrad` Telescoping Bound & `Newton–Schulz` Quadratic Polar Convergence

Formalizes three foundational optimization primitives:

1. **Hilbert-Space `Gradient Clipping` Exact `ℓ₂` Ball Projection (`hilbert_grad_clip_projection`)**:
   - Over ANY real inner-product space `E` and clip radius `C > 0`, defines
     `gradClip C g = if ‖g‖ ≤ C then g else (C / ‖g‖) • g`.
   - Proves:
     - Exact ball containment: `‖gradClip C g‖ ≤ C` (equality iff `C ≤ ‖g‖`);
     - Obtuse-angle variational inequality: `∀ v, ‖v‖ ≤ C → ⟪g - gradClip C g, v - gradClip C g⟫_ℝ ≤ 0`;
     - Exact **closest-point projection**: `∀ v, ‖v‖ ≤ C → ‖g - gradClip C g‖ ≤ ‖g - v‖`
       (strict **`<`** whenever `C < ‖g‖ ∧ v ≠ gradClip C g`!);
     - Positive alignment: `⟪g, gradClip C g⟫_ℝ = min ‖g‖ C * ‖g‖`!

2. **`AdaGrad` Cumulative Inverse-Sqrt Telescoping Lemma (`adagrad_telescoping_bound`)**:
   - Duchi–Hazan–Singer (2011) core lemma! For ANY nonnegative sequence `g : ℕ → ℝ` (`g k ≥ 0`),
     damping `ε > 0`, and cumulative sum `cumSum g t = ∑_{k < t} g k`:
     - Exact one-step bound: `g t / √(ε + cumSum g (t + 1)) ≤ 2 * (√(ε + cumSum g (t + 1)) - √(ε + cumSum g t))`;
     - Exact telescoping bound:
       **`∑_{t < T} g t / √(ε + cumSum g (t + 1)) ≤ 2 * (√(ε + cumSum g T) - √ε) ≤ 2 * √(cumSum g T)`**!

3. **`Newton–Schulz` (`NS-3`) Polar Iteration Exact Quadratic Convergence (`newton_schulz_ns3_quadratic`)**:
   - For `ns3Step x = x * (3 - x²) / 2`:
     - Exact algebraic error factorization: **`1 - ns3Step x = (1 - x)² * (2 + x) / 2`**;
     - Fixed point `ns3Step 1 = 1`;
     - Monotone forward invariance on `[0, 1]`: `x ≤ ns3Step x ∧ ns3Step x ≤ 1`;
     - Exact quadratic convergence bound: **`0 ≤ 1 - ns3Step x ≤ (3 / 2) * (1 - x)²`**!

4. **Concrete Quantitative Witnesses (`clip_adagrad_ns3_o18_witness`)**:
   - `gradClip 5 (6, 8) = (3, 4)` in `ℝ²`, strictly closer to `(6, 8)` than `(0, 5)` (`25 < 45`);
   - `AdaGrad` (`T = 4, g ≡ 1, ε = 1`): `∑ ≤ 2(√5 - 1) ≤ 4`;
   - `NS-3` (`x₀ = 1/2`): `x₁ = 11/16`, error `1/2 → 5/16 ≤ 3/8`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert-Space `Gradient Clipping` Projection Optimality (`O12 × O15 × O17`) -/

section GradClip

/-- Global `ℓ₂`-ball gradient clipping operator in any real normed space `E`. -/
noncomputable def gradClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℝ) (g : E) : E :=
  if ‖g‖ ≤ C then g else (C / ‖g‖) • g

/-- **O18 Theorem 1 (Hilbert-Space `Gradient Clipping` Exact `ℓ₂` Ball Projection Optimality)**:
Over ANY real inner-product space `E`, threshold `C > 0`, and gradient `g : E`:
1. `‖gradClip C g‖ ≤ C` and `(‖gradClip C g‖ = C ↔ C ≤ ‖g‖)`;
2. Variational inequality: `∀ v, ‖v‖ ≤ C → ⟪g - gradClip C g, v - gradClip C g⟫_ℝ ≤ 0`;
3. Exact closest-point optimality: `∀ v, ‖v‖ ≤ C → ‖g - gradClip C g‖ ≤ ‖g - v‖`
   (and strict `<` whenever `C < ‖g‖ ∧ v ≠ gradClip C g`);
4. Exact positive alignment: `⟪g, gradClip C g⟫_ℝ = min ‖g‖ C * ‖g‖`. -/
theorem hilbert_grad_clip_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (g : E) :
    (‖gradClip C g‖ ≤ C ∧ (‖gradClip C g‖ = C ↔ C ≤ ‖g‖)) ∧
    (∀ v : E, ‖v‖ ≤ C → inner ℝ (g - gradClip C g) (v - gradClip C g) ≤ 0) ∧
    (∀ v : E, ‖v‖ ≤ C → ‖g - gradClip C g‖ ≤ ‖g - v‖ ∧
      (C < ‖g‖ → v ≠ gradClip C g → ‖g - gradClip C g‖ < ‖g - v‖)) ∧
    (inner ℝ g (gradClip C g) = min ‖g‖ C * ‖g‖) := by
  by_cases hle : ‖g‖ ≤ C
  · have hclip : gradClip C g = g := if_pos hle
    refine ⟨⟨by rwa [hclip], by rw [hclip]; exact ⟨fun h => h.ge, fun h => le_antisymm hle h⟩⟩,
      fun v _ => by simp [hclip],
      fun v _ => ⟨by simp [hclip], fun hlt => by linarith⟩,
      by rw [hclip, real_inner_self_eq_norm_sq, min_eq_left hle, sq]⟩
  · have hlt : C < ‖g‖ := lt_of_not_ge hle
    have hg_pos : 0 < ‖g‖ := lt_trans hC hlt
    have hclip : gradClip C g = (C / ‖g‖) • g := if_neg hle
    have hnorm : ‖gradClip C g‖ = C := by
      rw [hclip, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hC hg_pos),
        div_mul_cancel₀ _ hg_pos.ne']
    have hvi : ∀ v : E, ‖v‖ ≤ C → inner ℝ (g - gradClip C g) (v - gradClip C g) ≤ 0 := by
      intro v hv
      have hdiff : g - gradClip C g = (1 - C / ‖g‖) • g := by
        rw [hclip, sub_smul, one_smul]
      have hα_pos : 0 < 1 - C / ‖g‖ := by
        have : C / ‖g‖ < 1 := (div_lt_one hg_pos).mpr hlt
        linarith
      rw [hdiff, inner_smul_left, inner_sub_right, hclip, inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hcs : inner ℝ g v ≤ ‖g‖ * ‖v‖ := real_inner_le_norm g v
      have hterm : inner ℝ g v - (C / ‖g‖) * ‖g‖ ^ 2 ≤ 0 := by
        have heq : (C / ‖g‖) * ‖g‖ ^ 2 = C * ‖g‖ := by field_simp [hg_pos.ne']
        nlinarith [hcs, hv, heq, hg_pos]
      exact mul_nonpos_of_nonneg_of_nonpos hα_pos.le hterm
    refine ⟨⟨by rw [hnorm], ⟨fun _ => hlt.le, fun _ => hnorm⟩⟩, hvi, ?_, ?_⟩
    · intro v hv
      have hrew : g - v = (g - gradClip C g) - (v - gradClip C g) := by abel
      have hexp : ‖g - v‖ ^ 2 = ‖g - gradClip C g‖ ^ 2 -
          2 * inner ℝ (g - gradClip C g) (v - gradClip C g) + ‖v - gradClip C g‖ ^ 2 := by
        rw [hrew, norm_sub_sq_real]
      have hvi_v := hvi v hv
      have hsq_le : ‖g - gradClip C g‖ ^ 2 ≤ ‖g - v‖ ^ 2 := by
        nlinarith [sq_nonneg ‖v - gradClip C g‖]
      refine ⟨by nlinarith [norm_nonneg (g - gradClip C g), norm_nonneg (g - v)], ?_⟩
      intro _ hne
      have hpos : 0 < ‖v - gradClip C g‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      nlinarith [norm_nonneg (g - gradClip C g), norm_nonneg (g - v)]
    · rw [hclip, inner_smul_right, real_inner_self_eq_norm_sq, min_eq_right hlt.le]
      field_simp [hg_pos.ne']

end GradClip

/-! ### 2. `AdaGrad` Cumulative Inverse-Sqrt Telescoping Lemma (`O01 × O05 × O10 × O17`) -/

section AdaGrad

/-- Cumulative squared-gradient energy `S_t = ∑_{k < t} g k`. -/
def cumEnergy (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, g k

/-- **O18 Theorem 2 (`AdaGrad` Duchi–Hazan–Singer Inverse-Sqrt Telescoping Lemma)**:
For ANY nonnegative sequence `g : ℕ → ℝ` (`g k ≥ 0`) and damping `ε > 0`:
1. One-step bound: `g t / √(ε + cumEnergy g (t + 1)) ≤ 2 * (√(ε + cumEnergy g (t + 1)) - √(ε + cumEnergy g t))`;
2. Telescoping sum: `∑_{t < T} g t / √(ε + cumEnergy g (t + 1)) ≤ 2 * (√(ε + cumEnergy g T) - √ε)`;
3. Damping-free envelope: `∑_{t < T} g t / √(ε + cumEnergy g (t + 1)) ≤ 2 * √(cumEnergy g T)`. -/
theorem adagrad_telescoping_bound (g : ℕ → ℝ) {ε : ℝ}
    (hg : ∀ k, 0 ≤ g k) (hε : 0 < ε) :
    (∀ t : ℕ, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g (t + 1)) - Real.sqrt (ε + cumEnergy g t))) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g T) - Real.sqrt ε)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * Real.sqrt (cumEnergy g T)) := by
  have hS_nn : ∀ t : ℕ, 0 ≤ cumEnergy g t := fun t => Finset.sum_nonneg fun k _ => hg k
  have hstep : ∀ t : ℕ, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g (t + 1)) - Real.sqrt (ε + cumEnergy g t)) := by
    intro t
    have hrec : cumEnergy g (t + 1) = cumEnergy g t + g t := Finset.sum_range_succ g t
    have hpos1 : 0 < ε + cumEnergy g (t + 1) := by linarith [hS_nn (t + 1)]
    have hpos0 : 0 < ε + cumEnergy g t := by linarith [hS_nn t]
    set a : ℝ := Real.sqrt (ε + cumEnergy g (t + 1))
    set b : ℝ := Real.sqrt (ε + cumEnergy g t)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hpos1
    have hb_le_a : b ≤ a := Real.sqrt_le_sqrt (by linarith [hrec, hg t])
    have hdiff_sq : a ^ 2 - b ^ 2 = g t := by
      rw [Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos0.le, hrec]; ring
    rw [div_le_iff₀ ha_pos]
    nlinarith [hdiff_sq, hb_le_a, ha_pos]
  have htele : ∀ T : ℕ, ∑ t ∈ Finset.range T, g t / Real.sqrt (ε + cumEnergy g (t + 1)) ≤
      2 * (Real.sqrt (ε + cumEnergy g T) - Real.sqrt ε) := by
    intro T
    induction T with
    | zero => simp [cumEnergy]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih, hstep k]
  refine ⟨hstep, htele, ?_⟩
  intro T
  have hsub : Real.sqrt (ε + cumEnergy g T) - Real.sqrt ε ≤ Real.sqrt (cumEnergy g T) := by
    have hsq : (Real.sqrt (ε + cumEnergy g T)) ^ 2 ≤ (Real.sqrt ε + Real.sqrt (cumEnergy g T)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [hS_nn T]), add_sq, Real.sq_sqrt hε.le,
        Real.sq_sqrt (hS_nn T)]
      nlinarith [Real.sqrt_nonneg ε, Real.sqrt_nonneg (cumEnergy g T)]
    nlinarith [Real.sqrt_nonneg (ε + cumEnergy g T), Real.sqrt_nonneg ε,
      Real.sqrt_nonneg (cumEnergy g T)]
  linarith [htele T, hsub]

end AdaGrad

/-! ### 3. `Newton–Schulz` (`NS-3`) Polar Iteration Quadratic Convergence (`O04 × O15`) -/

section NewtonSchulz

/-- Scalar cubic Newton–Schulz polar map `x * (3 - x²) / 2`. -/
noncomputable def ns3Step (x : ℝ) : ℝ :=
  x * (3 - x ^ 2) / 2

/-- **O18 Theorem 3 (`Newton–Schulz` `NS-3` Exact Error Factorization & Quadratic Convergence)**:
1. Exact algebraic identity: `∀ x : ℝ, 1 - ns3Step x = (1 - x)² * (2 + x) / 2`;
2. Fixed point: `ns3Step 1 = 1`;
3. Forward-invariant monotone climb on `[0, 1]`: `x ≤ ns3Step x ∧ ns3Step x ≤ 1`;
4. Quadratic error contraction on `[0, 1]`: **`0 ≤ 1 - ns3Step x ∧ 1 - ns3Step x ≤ (3 / 2) * (1 - x)²`**. -/
theorem newton_schulz_ns3_quadratic :
    (∀ x : ℝ, 1 - ns3Step x = (1 - x) ^ 2 * (2 + x) / 2) ∧
    (ns3Step 1 = 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      x ≤ ns3Step x ∧ ns3Step x ≤ 1 ∧
      0 ≤ 1 - ns3Step x ∧ 1 - ns3Step x ≤ (3 / 2) * (1 - x) ^ 2) := by
  have hfac : ∀ x : ℝ, 1 - ns3Step x = (1 - x) ^ 2 * (2 + x) / 2 := fun x => by
    unfold ns3Step; ring
  refine ⟨hfac, by unfold ns3Step; norm_num, ?_⟩
  intro x hx0 hx1
  have hclimb : x ≤ ns3Step x := by
    unfold ns3Step
    have : x * (3 - x ^ 2) / 2 - x = x * (1 - x ^ 2) / 2 := by ring
    have hnn : 0 ≤ x * (1 - x ^ 2) / 2 := by nlinarith
    linarith
  have herr_nn : 0 ≤ 1 - ns3Step x := by
    rw [hfac x]; positivity
  have herr_hi : 1 - ns3Step x ≤ (3 / 2) * (1 - x) ^ 2 := by
    rw [hfac x]; nlinarith [sq_nonneg (1 - x)]
  exact ⟨hclimb, by linarith, herr_nn, herr_hi⟩

end NewtonSchulz

/-! ### 4. Concrete Quantitative Witnesses (`clip_adagrad_ns3_o18_witness`) -/

section Witnesses

/-- **O18 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `gradClip 5 (6, 8) = (3, 4)` in `ℝ²`, strictly closer to `(6, 8)` than `(0, 5)` (`‖·‖²: 25 < 45`);
2. `AdaGrad` (`T = 4, g ≡ 1, ε = 1`): `∑_{t < 4} 1 / √(1 + (t + 1)) ≤ 2(√5 - 1) ≤ 4`;
3. `NS-3` (`x₀ = 1/2`): `x₁ = 11/16`, error drops `1/2 → 5/16 ≤ 3/8`. -/
theorem clip_adagrad_ns3_o18_witness :
    (let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 5]
     gradClip 5 g = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4] ∧
     ‖g - gradClip 5 g‖ < ‖g - v‖) ∧
    (∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤
       2 * (Real.sqrt 5 - 1) ∧
     ∑ t ∈ Finset.range 4, (1 : ℝ) / Real.sqrt (1 + cumEnergy (fun _ => (1 : ℝ)) (t + 1)) ≤ 4) ∧
    (ns3Step (1 / 2) = 11 / 16 ∧
     1 - ns3Step (1 / 2) = 5 / 16 ∧
     1 - ns3Step (1 / 2) ≤ (3 / 2) * (1 - (1 / 2 : ℝ)) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g v
    have hg_norm : ‖g‖ = 10 := by
      have hsq : ‖g‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [g, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg g]
    have hclip : gradClip 5 g = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4] := by
      unfold gradClip
      rw [if_neg (by rw [hg_norm]; norm_num), hg_norm]
      ext i; fin_cases i <;> simp [g] <;> norm_num
    have hv_norm : ‖v‖ ≤ 5 := by
      have hsq : ‖v‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [v, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg v]
    have hne : v ≠ gradClip 5 g := by
      intro heq
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) heq
      rw [hclip] at h0; simp [v] at h0
    have hlt := ((hilbert_grad_clip_projection (E := EuclideanSpace ℝ (Fin 2)) (C := 5)
      (by norm_num) g).2.2.1 v hv_norm).2 (by rw [hg_norm]; norm_num) hne
    exact ⟨hclip, hlt⟩
  · have ha := adagrad_telescoping_bound (fun _ => (1 : ℝ)) (ε := 1) (fun _ => by norm_num) (by norm_num)
    have hc4 : cumEnergy (fun _ => (1 : ℝ)) 4 = 4 := by unfold cumEnergy; simp
    have h1 := ha.2.1 4
    have h2 := ha.2.2 4
    rw [hc4] at h1 h2
    refine ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2⟩
  · have hns := (newton_schulz_ns3_quadratic.2.2 (1 / 2) (by norm_num) (by norm_num)).2.2.2
    exact ⟨by unfold ns3Step; norm_num, by unfold ns3Step; norm_num, hns⟩

end Witnesses

end TheoryLab.NNSubRiemannian
