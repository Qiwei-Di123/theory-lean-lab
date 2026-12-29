import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# M37 (`M-7` | Level-2 Frontier: Information Theory, Bottleneck & Rate-Distortion):
# Gaussian Rate-Distortion Reverse Water-Filling, Shannon Data-Processing Chain Rule
# & Exact Information Bottleneck Second-Order Phase Transition

First module in the Level-2 Information Theory, Bottleneck & Rate-Distortion frontier (`M-7`):

1. **`gaussian_rate_distortion_reverse_waterfilling`**:
   - For ANY dimension `n`, variances `v : Fin n → ℝ` (`∀ i, 0 < v i`), and water-level `θ > 0`,
     define the reverse water-filling distortion allocation `d^*(θ)_i = min θ (v i)` and total
     distortion budget `D(θ) = ∑ i, d^*(θ)_i`:
     - Exact rate-distortion function `R(d) = (1/2) ∑ i, log (v i / d i)`.
     - **Global optimality & exact deficit**: for ANY feasible `d : Fin n → ℝ` with
       `∀ i, 0 < d i ∧ d i ≤ v i` and `∑ i, d i ≤ D(θ)`:
       `(D(θ) - ∑ i, d i) / (2 * θ) ≤ R(d) - R(d^*(θ))`, hence `R(d^*(θ)) ≤ R(d)`!
     - **Unique global minimizer iff**: `R(d) = R(d^*(θ)) ↔ ∀ i, d i = d^*(θ)_i`!
     - **Exact mode-pruning cutoff**: mode `i` receives zero rate (`½ log (v i / d^*_i) = 0`)
       **iff** `v i ≤ θ` (pruned!), and strictly positive rate (`½ log (v i / θ) > 0`)
       **iff** `θ < v i` (active!).

2. **`shannon_data_processing_inequality`**:
   - For ANY finite Markov chain `X → Y → Z` given by joint `pXY : X → Y → ℝ` (`≥ 0`, sum `1`)
     and row-stochastic transition kernel `K : Y → Z → ℝ` (`≥ 0`, `∑ z, K y z = 1`):
     - Define `pXYZ x y z = pXY x y * K y z`, marginals `pX`, `pY`, `pZ`, `pXZ`, mutual
       informations `I(X; Y)`, `I(X; Z)`, and conditional mutual information `I(X; Y | Z)`.
     - **Exact chain rule identity**: `I(X; Y) - I(X; Z) = I(X; Y | Z)`.
     - **Exact nonnegativity (Gibbs / DPI)**: `0 ≤ I(X; Y | Z)`, hence **`I(X; Z) ≤ I(X; Y)`**!
     - **Exact lossless-compression iff**:
       `I(X; Z) = I(X; Y) ↔ ∀ x y z, 0 < pXYZ x y z → pXYZ x y z * pZ z = pXZ x z * pYZ y z`
       (i.e. `X ⊥ Y | Z`, `Z` is a sufficient statistic for `X`!).

3. **`gaussian_information_bottleneck_phase_transition`**:
   - For ANY signal-target squared correlation `ρ2 ∈ (0, 1)` (i.e. `ρ² ∈ (0, 1)`) and channel
     precision/SNR `α ≥ 0`:
     - Rate `ibRate α = (1/2) log (1 + α)`.
     - Relevance `ibRel ρ2 α = (1/2) log ((1 + α) / (1 + (1 - ρ2) * α))`.
     - IB Lagrangian `ibLag ρ2 β α = ibRel ρ2 α - β⁻¹ * ibRate α`.
   - Exact derivative `HasDerivAt (ibLag ρ2 β) ((1 / (2 * (1 + α))) * (ρ2 / (1 + (1 - ρ2) * α) - β⁻¹)) α`.
   - **Sharp 2nd-order phase transition at `β_c = 1 / ρ²`**:
     - **Subcritical & critical (`0 < β ≤ 1 / ρ2`)**: `ibLag ρ2 β` is strictly decreasing on
       `[0, ∞)`, so complete compression **`α* = 0`** (`R = 0`, `I(T; Y) = 0`) is the **UNIQUE**
       global maximizer!
     - **Supercritical (`1 / ρ2 < β`)**: unique interior global maximizer
       **`α*(β) = (β * ρ2 - 1) / (1 - ρ2) > 0`**, with exact relevance
       `ibRel ρ2 (α*(β)) = (1/2) log ((1 - β⁻¹) / (1 - ρ2))` (strictly positive, strictly
       increasing in `β`, converging to full information `½ log (1 / (1 - ρ2))` as `β → ∞`
       and continuously vanishing to `0` as `β → (1/ρ2)⁺`!).

4. **`info_bottleneck_waterfilling_m37_witness`**:
   - Reverse water-filling witness `v = ![4, 1, 1/4]`, `θ = 1` (`D = 9/4`): mode `0` active
     (rate `log 2`), modes `1, 2` pruned (rate `0`), strictly beating feasible allocation
     `d = ![5/4, 3/4, 1/4]` (`R(d*) = log 2 < R(d) = (1/2) log (64/15)`!).
   - Gaussian IB phase transition witness `ρ2 = 1/2` (exact `β_c = 2`):
     - At `β = 2`: `α = 0` strictly beats every `α > 0` (`ibLag (1/2) 2 α < 0`).
     - At `β = 4`: unique optimum `α* = 2`, exact `R* = ½ log 3`, `I* = ½ log (3/2)`.
-/

namespace TheoryLab.NNSubRiemannian.M37

open BigOperators Filter Topology

/-- Gaussian rate-distortion sum `(1/2) ∑ i, log (v i / d i)`. -/
noncomputable def gaussRate {n : ℕ} (v d : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin n, Real.log (v i / d i)

/-- Reverse water-filling distortion allocation `min θ (v i)`. -/
def waterFill {n : ℕ} (v : Fin n → ℝ) (θ : ℝ) (i : Fin n) : ℝ :=
  min θ (v i)

/-- Discrete KL-based mutual information helper `∑ a, ∑ b, p a b * log (p a b / (pa a * pb b))`
(using Lean's `Real.log 0 = 0`, so zero-mass terms vanish identically). -/
noncomputable def mutualInfo {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, p x y * Real.log (p x y / ((∑ y' : Y, p x y') * (∑ x' : X, p x' y)))

/-- Conditional mutual information `I(X; Y | Z)` for a joint `p : X → Y → Z → ℝ`. -/
noncomputable def condMutualInfo {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (p : X → Y → Z → ℝ) : ℝ :=
  ∑ x : X, ∑ y : Y, ∑ z : Z,
    p x y z * Real.log ((p x y z * ∑ x' : X, ∑ y' : Y, p x' y' z) /
      ((∑ y' : Y, p x y' z) * (∑ x' : X, p x' y z)))

/-- Gaussian Information Bottleneck rate `R(α) = ½ log (1 + α)`. -/
noncomputable def ibRate (α : ℝ) : ℝ := (1 / 2) * Real.log (1 + α)

/-- Gaussian Information Bottleneck relevance `I(T; Y) = ½ log ((1 + α)/(1 + (1 - ρ²) α))`. -/
noncomputable def ibRel (ρ2 α : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + α) / (1 + (1 - ρ2) * α))

/-- Gaussian Information Bottleneck Lagrangian `I(T; Y) - β⁻¹ R(α)`. -/
noncomputable def ibLag (ρ2 β α : ℝ) : ℝ := ibRel ρ2 α - β⁻¹ * ibRate α

/-! ### Theorem 1: Gaussian Rate-Distortion Exact Reverse Water-Filling -/

/-- Exact global optimality, strict uniqueness, deficit lower bound, and mode-pruning cutoff
for Gaussian reverse water-filling `d^*(θ)_i = min θ (v i)`. -/
theorem gaussian_rate_distortion_reverse_waterfilling {n : ℕ}
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {θ : ℝ} (hθ : 0 < θ) :
    let dStar := waterFill v θ
    let D := ∑ i : Fin n, dStar i
    -- (a) Feasibility & exact mode-pruning cutoff
    (∀ i, 0 < dStar i ∧ dStar i ≤ v i) ∧
    (∀ i, (1 / 2) * Real.log (v i / dStar i) = 0 ↔ v i ≤ θ) ∧
    (∀ i, 0 < (1 / 2) * Real.log (v i / dStar i) ↔ θ < v i) ∧
    -- (b) Global optimality, deficit lower bound & unique minimizer iff
    (∀ d : Fin n → ℝ, (∀ i, 0 < d i ∧ d i ≤ v i) → (∑ i : Fin n, d i) ≤ D →
      (D - ∑ i : Fin n, d i) / (2 * θ) ≤ gaussRate v d - gaussRate v dStar ∧
      gaussRate v dStar ≤ gaussRate v d ∧
      (gaussRate v d = gaussRate v dStar ↔ ∀ i, d i = dStar i)) := by
  intro dStar D
  have hds_pos : ∀ i, 0 < dStar i := fun i => lt_min hθ (hv i)
  have hds_le_v : ∀ i, dStar i ≤ v i := fun i => min_le_right θ (v i)
  have hds_le_θ : ∀ i, dStar i ≤ θ := fun i => min_le_left θ (v i)
  refine ⟨fun i => ⟨hds_pos i, hds_le_v i⟩, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h0
      have hl0 : Real.log (v i / dStar i) = 0 := by linarith
      have hrat : v i / dStar i = 1 := by
        have hpos := div_pos (hv i) (hds_pos i)
        by_contra hne
        have := Real.log_pos (lt_of_le_of_ne ((one_le_div (hds_pos i)).mpr (hds_le_v i)) (Ne.symm hne))
        linarith
      have heq : v i = dStar i := (div_eq_one_iff_eq (hds_pos i).ne').mp hrat
      rw [heq]; exact hds_le_θ i
    · intro hle
      have : dStar i = v i := min_eq_right hle
      rw [this, div_self (hv i).ne', Real.log_one, mul_zero]
  · intro i
    constructor
    · intro hpos
      by_contra hnot; push_neg at hnot
      have : dStar i = v i := min_eq_right hnot
      rw [this, div_self (hv i).ne', Real.log_one, mul_zero] at hpos
      exact lt_irrefl _ hpos
    · intro hlt
      have : dStar i = θ := min_eq_left hlt.le
      rw [this]
      exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hθ).mpr hlt))
  · intro d hd hsum
    have hpt1 : ∀ i : Fin n, 1 - d i / dStar i ≤ Real.log (v i / d i) - Real.log (v i / dStar i) := by
      intro i
      have hlog_eq : Real.log (v i / d i) - Real.log (v i / dStar i) = -Real.log (d i / dStar i) := by
        rw [← Real.log_div (div_pos (hv i) (hd i).1).ne' (div_pos (hv i) (hds_pos i)).ne',
          ← Real.log_inv]
        congr 1; field_simp [(hv i).ne', (hd i).1.ne', (hds_pos i).ne']
      rw [hlog_eq]
      linarith [Real.log_le_sub_one_of_pos (div_pos (hd i).1 (hds_pos i))]
    have hpt2 : ∀ i : Fin n, (dStar i - d i) / θ ≤ 1 - d i / dStar i := by
      intro i
      by_cases hle : v i ≤ θ
      · have hds : dStar i = v i := min_eq_right hle
        have hdiff_nn : 0 ≤ dStar i - d i := by rw [hds]; linarith [(hd i).2]
        calc (dStar i - d i) / θ
            ≤ (dStar i - d i) / dStar i :=
              div_le_div_of_nonneg_left hdiff_nn (hds_pos i) (hds_le_θ i)
          _ = 1 - d i / dStar i := by field_simp [(hds_pos i).ne']
      · have hds : dStar i = θ := min_eq_left (le_of_not_ge hle)
        rw [hds]; field_simp [hθ.ne']; rfl
    have hdef : (D - ∑ i : Fin n, d i) / (2 * θ) ≤ gaussRate v d - gaussRate v dStar := by
      have hsum1 : ∑ i : Fin n, (dStar i - d i) / θ ≤
          ∑ i : Fin n, (Real.log (v i / d i) - Real.log (v i / dStar i)) :=
        Finset.sum_le_sum fun i _ => le_trans (hpt2 i) (hpt1 i)
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum1
      unfold gaussRate
      change (D - ∑ i, d i) / (2 * θ) ≤ _
      have hmul : (1 / 2) * ((D - ∑ i, d i) / θ) = (D - ∑ i, d i) / (2 * θ) := by ring
      linarith
    have hgap_nn : 0 ≤ (D - ∑ i : Fin n, d i) / (2 * θ) :=
      div_nonneg (sub_nonneg.mpr hsum) (by positivity)
    refine ⟨hdef, by linarith, ?_, fun hall => ?_⟩
    · intro heq
      have hdiff0 : ∑ i : Fin n,
          ((Real.log (v i / d i) - Real.log (v i / dStar i)) - (dStar i - d i) / θ) = 0 := by
        have hsum_d : 0 ≤ ∑ i : Fin n, (dStar i - d i) / θ := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib]; exact div_nonneg (sub_nonneg.mpr hsum) hθ.le
        have hsum_l : ∑ i : Fin n, (Real.log (v i / d i) - Real.log (v i / dStar i)) = 0 := by
          rw [Finset.sum_sub_distrib]; unfold gaussRate at heq; linarith
        have hge := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => le_trans (hpt2 i) (hpt1 i)
        rw [Finset.sum_sub_distrib, hsum_l]; linarith
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (le_trans (hpt2 j) (hpt1 j))).mp hdiff0 i (Finset.mem_univ i)
      have hlog_eq : Real.log (v i / d i) - Real.log (v i / dStar i) = 1 - d i / dStar i := by
        linarith [hpt1 i, hpt2 i, hi0]
      have hlog_neg : -Real.log (d i / dStar i) = 1 - d i / dStar i := by
        have heq_l : Real.log (v i / d i) - Real.log (v i / dStar i) = -Real.log (d i / dStar i) := by
          rw [← Real.log_div (div_pos (hv i) (hd i).1).ne' (div_pos (hv i) (hds_pos i)).ne',
            ← Real.log_inv]
          congr 1; field_simp [(hv i).ne', (hd i).1.ne', (hds_pos i).ne']
        linarith
      have hrat : d i / dStar i = 1 := by
        by_contra hne
        have := Real.log_lt_sub_one_of_pos (div_pos (hd i).1 (hds_pos i)) hne
        linarith
      exact (div_eq_one_iff_eq (hds_pos i).ne').mp hrat
    · unfold gaussRate
      exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => by rw [hall i])

/-! ### Theorem 2: Exact Shannon Data-Processing Inequality & Chain Rule -/

/-- Exact finite-alphabet Shannon Data-Processing Inequality (`I(X; Z) ≤ I(X; Y)`) via exact
chain rule `I(X; Y) - I(X; Z) = I(X; Y | Z) ≥ 0`, with exact sufficiency iff `X ⊥ Y | Z`. -/
theorem shannon_data_processing_inequality {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (pXY : X → Y → ℝ) (K : Y → Z → ℝ)
    (hpXY : ∀ x y, 0 ≤ pXY x y) (hK : ∀ y z, 0 ≤ K y z)
    (hK_sum : ∀ y, ∑ z : Z, K y z = 1) :
    let pXYZ : X → Y → Z → ℝ := fun x y z => pXY x y * K y z
    let pXZ : X → Z → ℝ := fun x z => ∑ y : Y, pXYZ x y z
    let pYZ : Y → Z → ℝ := fun y z => ∑ x : X, pXYZ x y z
    let pZ : Z → ℝ := fun z => ∑ x : X, ∑ y : Y, pXYZ x y z
    -- (a) Exact chain rule I(X; Y) - I(X; Z) = I(X; Y | Z)
    mutualInfo pXY - mutualInfo pXZ = condMutualInfo pXYZ ∧
    -- (b) Nonnegativity & Data-Processing Inequality I(X; Z) ≤ I(X; Y)
    0 ≤ condMutualInfo pXYZ ∧
    mutualInfo pXZ ≤ mutualInfo pXY ∧
    -- (c) Exact equality iff X ⊥ Y | Z (Z is a sufficient statistic for X)
    (mutualInfo pXZ = mutualInfo pXY ↔
      ∀ x y z, 0 < pXYZ x y z → pXYZ x y z * pZ z = pXZ x z * pYZ y z) := by
  intro pXYZ pXZ pYZ pZ
  let pX : X → ℝ := fun x => ∑ y : Y, pXY x y
  let pY : Y → ℝ := fun y => ∑ x : X, pXY x y
  have hpXYZ_nn : ∀ x y z, 0 ≤ pXYZ x y z := fun x y z => mul_nonneg (hpXY x y) (hK y z)
  have hmargX : ∀ x, ∑ z : Z, pXZ x z = pX x := fun x => by
    dsimp only [pXZ, pX, pXYZ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hK_sum y, mul_one]
  have hmargY : ∀ y z, pYZ y z = pY y * K y z := fun y z => by
    dsimp only [pYZ, pY, pXYZ]; rw [← Finset.sum_mul]
  have hIXY_eq : mutualInfo pXY = ∑ x : X, ∑ y : Y, ∑ z : Z,
      pXYZ x y z * Real.log (pXY x y / (pX x * pY y)) := by
    unfold mutualInfo
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    calc pXY x y * Real.log (pXY x y / (pX x * pY y))
        = (∑ z : Z, pXY x y * K y z) * Real.log (pXY x y / (pX x * pY y)) := by
          rw [← Finset.mul_sum, hK_sum y, mul_one]
      _ = ∑ z : Z, pXYZ x y z * Real.log (pXY x y / (pX x * pY y)) := Finset.sum_mul _ _ _
  have hIXZ_eq : mutualInfo pXZ = ∑ x : X, ∑ y : Y, ∑ z : Z,
      pXYZ x y z * Real.log (pXZ x z / (pX x * pZ z)) := by
    unfold mutualInfo
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : ∀ z, ∑ x' : X, pXZ x' z = pZ z := fun z => by
      dsimp only [pXZ, pZ]
    simp_rw [hmargX x, h1]
    calc ∑ z : Z, (∑ y : Y, pXYZ x y z) * Real.log (pXZ x z / (pX x * pZ z))
        = ∑ z : Z, ∑ y : Y, pXYZ x y z * Real.log (pXZ x z / (pX x * pZ z)) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
      _ = ∑ y : Y, ∑ z : Z, pXYZ x y z * Real.log (pXZ x z / (pX x * pZ z)) := Finset.sum_comm
  have hchain_pt : ∀ x y z,
      pXYZ x y z * Real.log (pXY x y / (pX x * pY y)) -
        pXYZ x y z * Real.log (pXZ x z / (pX x * pZ z)) =
      pXYZ x y z * Real.log ((pXYZ x y z * pZ z) / (pXZ x z * pYZ y z)) := by
    intro x y z
    by_cases h0 : pXYZ x y z = 0
    · simp [h0]
    · have hp_pos : 0 < pXYZ x y z := lt_of_le_of_ne (hpXYZ_nn x y z) (Ne.symm h0)
      have hpXY_pos : 0 < pXY x y := pos_of_mul_pos_left hp_pos (hK y z)
      have hK_pos : 0 < K y z := pos_of_mul_pos_right hp_pos (hpXY x y)
      have hpX_pos : 0 < pX x := lt_of_lt_of_le hpXY_pos
        (Finset.single_le_sum (fun y' _ => hpXY x y') (Finset.mem_univ y))
      have hpY_pos : 0 < pY y := lt_of_lt_of_le hpXY_pos
        (Finset.single_le_sum (fun x' _ => hpXY x' y) (Finset.mem_univ x))
      have hpXZ_pos : 0 < pXZ x z := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun y' _ => hpXYZ_nn x y' z) (Finset.mem_univ y))
      have hpYZ_pos : 0 < pYZ y z := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun x' _ => hpXYZ_nn x' y z) (Finset.mem_univ x))
      have hpZ_pos : 0 < pZ z := lt_of_lt_of_le hpXZ_pos
        (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => hpXYZ_nn x' y' z)
          (Finset.mem_univ x))
      rw [← mul_sub, ← Real.log_div (div_pos hpXY_pos (mul_pos hpX_pos hpY_pos)).ne'
        (div_pos hpXZ_pos (mul_pos hpX_pos hpZ_pos)).ne']
      congr 2
      rw [hmargY y z]
      change (pXY x y / (pX x * pY y)) / (pXZ x z / (pX x * pZ z)) =
        (pXY x y * K y z * pZ z) / (pXZ x z * (pY y * K y z))
      field_simp [hpX_pos.ne', hpY_pos.ne', hpZ_pos.ne', hpXZ_pos.ne', hK_pos.ne']
  have hchain : mutualInfo pXY - mutualInfo pXZ = condMutualInfo pXYZ := by
    rw [hIXY_eq, hIXZ_eq]
    unfold condMutualInfo
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => hchain_pt x y z
  -- Gibbs inequality on each (x, y, z)
  have hpt_gibbs : ∀ x y z,
      pXYZ x y z - (if pZ z = 0 then 0 else pXZ x z * pYZ y z / pZ z) ≤
      pXYZ x y z * Real.log ((pXYZ x y z * pZ z) / (pXZ x z * pYZ y z)) := by
    intro x y z
    by_cases h0 : pXYZ x y z = 0
    · simp only [h0, zero_mul, zero_sub]
      split_ifs
      · linarith
      · have hnn : 0 ≤ pXZ x z * pYZ y z / pZ z :=
          div_nonneg (mul_nonneg (Finset.sum_nonneg fun y' _ => hpXYZ_nn x y' z)
            (Finset.sum_nonneg fun x' _ => hpXYZ_nn x' y z))
            (Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun y' _ => hpXYZ_nn x' y' z)
        linarith
    · have hp_pos : 0 < pXYZ x y z := lt_of_le_of_ne (hpXYZ_nn x y z) (Ne.symm h0)
      have hpXZ_pos : 0 < pXZ x z := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun y' _ => hpXYZ_nn x y' z) (Finset.mem_univ y))
      have hpYZ_pos : 0 < pYZ y z := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun x' _ => hpXYZ_nn x' y z) (Finset.mem_univ x))
      have hpZ_pos : 0 < pZ z := lt_of_lt_of_le hpXZ_pos
        (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => hpXYZ_nn x' y' z)
          (Finset.mem_univ x))
      simp only [hpZ_pos.ne', ↓reduceIte]
      have hlog := Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hpXZ_pos hpYZ_pos) (mul_pos hp_pos hpZ_pos))
      have hinv : Real.log ((pXZ x z * pYZ y z) / (pXYZ x y z * pZ z)) =
          -Real.log ((pXYZ x y z * pZ z) / (pXZ x z * pYZ y z)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : pXYZ x y z * ((pXZ x z * pYZ y z) / (pXYZ x y z * pZ z) - 1) =
          pXZ x z * pYZ y z / pZ z - pXYZ x y z := by field_simp [hp_pos.ne', hpZ_pos.ne']
      linarith
  have hsum_q : ∑ x : X, ∑ y : Y, ∑ z : Z,
      (pXYZ x y z - (if pZ z = 0 then 0 else pXZ x z * pYZ y z / pZ z)) = 0 := by
    have hswap : ∀ f : X → Y → Z → ℝ,
        ∑ x : X, ∑ y : Y, ∑ z : Z, f x y z = ∑ z : Z, ∑ x : X, ∑ y : Y, f x y z := fun f => by
      calc ∑ x : X, ∑ y : Y, ∑ z : Z, f x y z
          = ∑ x : X, ∑ z : Z, ∑ y : Y, f x y z := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z : Z, ∑ x : X, ∑ y : Y, f x y z := Finset.sum_comm
    rw [hswap]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : pZ z = 0
    · simp only [hz, ↓reduceIte, sub_zero]
      exact hz
    · simp only [hz, ↓reduceIte]
      simp_rw [Finset.sum_sub_distrib]
      have hq : ∑ x : X, ∑ y : Y, pXZ x z * pYZ y z / pZ z = pZ z := by
        calc ∑ x : X, ∑ y : Y, pXZ x z * pYZ y z / pZ z
            = (∑ x : X, pXZ x z * (∑ y : Y, pYZ y z)) / pZ z := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = ((∑ x : X, pXZ x z) * (∑ y : Y, pYZ y z)) / pZ z := by rw [← Finset.sum_mul]
          _ = (pZ z * pZ z) / pZ z := by
              have h1 : ∑ x : X, pXZ x z = pZ z := rfl
              have h2 : ∑ y : Y, pYZ y z = pZ z := Finset.sum_comm
              rw [h1, h2]
          _ = pZ z := mul_div_cancel_right₀ _ hz
      rw [hq]; exact sub_self (pZ z)
  have hcmi_nn : 0 ≤ condMutualInfo pXYZ := by
    have hle := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
        Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt_gibbs x y z
    rw [hsum_q] at hle
    exact hle
  refine ⟨hchain, hcmi_nn, by linarith, ?_, ?_⟩
  · intro heq x y z hp_pos
    have hcmi0 : condMutualInfo pXYZ = 0 := by linarith
    have hgap0 : ∑ a : X, ∑ b : Y, ∑ c : Z,
        (pXYZ a b c * Real.log ((pXYZ a b c * pZ c) / (pXZ a c * pYZ b c)) -
          (pXYZ a b c - (if pZ c = 0 then 0 else pXZ a c * pYZ b c / pZ c))) = 0 := by
      simp_rw [Finset.sum_sub_distrib] at hsum_q ⊢; rw [hsum_q, sub_zero]; exact hcmi0
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        sub_nonneg.mpr (hpt_gibbs a b c)).mp hgap0 x (Finset.mem_univ x)
    have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => sub_nonneg.mpr (hpt_gibbs x b c)).mp ha0 y (Finset.mem_univ y)
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      sub_nonneg.mpr (hpt_gibbs x y c)).mp hb0 z (Finset.mem_univ z)
    have hpXZ_pos : 0 < pXZ x z := lt_of_lt_of_le hp_pos
      (Finset.single_le_sum (fun y' _ => hpXYZ_nn x y' z) (Finset.mem_univ y))
    have hpYZ_pos : 0 < pYZ y z := lt_of_lt_of_le hp_pos
      (Finset.single_le_sum (fun x' _ => hpXYZ_nn x' y z) (Finset.mem_univ x))
    have hpZ_pos : 0 < pZ z := lt_of_lt_of_le hpXZ_pos
      (Finset.single_le_sum (fun x' _ => Finset.sum_nonneg fun y' _ => hpXYZ_nn x' y' z)
        (Finset.mem_univ x))
    simp only [hpZ_pos.ne', ↓reduceIte] at hc0
    have hrat : (pXZ x z * pYZ y z) / (pXYZ x y z * pZ z) = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos
        (div_pos (mul_pos hpXZ_pos hpYZ_pos) (mul_pos hp_pos hpZ_pos)) hne
      have hinv : Real.log ((pXZ x z * pYZ y z) / (pXYZ x y z * pZ z)) =
          -Real.log ((pXYZ x y z * pZ z) / (pXZ x z * pYZ y z)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlt
      have hmul := mul_lt_mul_of_pos_left hlt hp_pos
      have hsimp : pXYZ x y z * ((pXZ x z * pYZ y z) / (pXYZ x y z * pZ z) - 1) =
          pXZ x z * pYZ y z / pZ z - pXYZ x y z := by field_simp [hp_pos.ne', hpZ_pos.ne']
      linarith
    exact ((div_eq_one_iff_eq (mul_pos hp_pos hpZ_pos).ne').mp hrat).symm
  · intro hind
    have hcmi0 : condMutualInfo pXYZ = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
        by_cases h0 : pXYZ x y z = 0
        · simp [h0]
        · have hp_pos : 0 < pXYZ x y z := lt_of_le_of_ne (hpXYZ_nn x y z) (Ne.symm h0)
          have hpXZ_pos : 0 < pXZ x z := lt_of_lt_of_le hp_pos
            (Finset.single_le_sum (fun y' _ => hpXYZ_nn x y' z) (Finset.mem_univ y))
          have hpYZ_pos : 0 < pYZ y z := lt_of_lt_of_le hp_pos
            (Finset.single_le_sum (fun x' _ => hpXYZ_nn x' y z) (Finset.mem_univ x))
          rw [hind x y z hp_pos, div_self (mul_pos hpXZ_pos hpYZ_pos).ne', Real.log_one, mul_zero]
    linarith

/-! ### Theorem 3: Exact Gaussian Information Bottleneck Second-Order Phase Transition -/

/-- Exact Gaussian Information Bottleneck phase transition at critical tradeoff `β_c = 1 / ρ²`:
- Exact derivative `HasDerivAt (ibLag ρ2 β) ((1/(2(1+α))) * (ρ2/(1+(1-ρ2)α) - β⁻¹)) α`.
- Subcritical/critical (`0 < β ≤ 1/ρ²`): `α* = 0` uniquely maximizes `ibLag ρ2 β` on `[0, ∞)`.
- Supercritical (`1/ρ² < β`): `α* = (βρ² - 1)/(1 - ρ²) > 0` uniquely maximizes `ibLag ρ2 β`
  on `[0, ∞)`, with exact relevance `½ log ((1 - β⁻¹) / (1 - ρ²))` approaching `I(X; Y)` as
  `β → ∞` and vanishing continuously as `β → (1/ρ²)⁺`. -/
theorem gaussian_information_bottleneck_phase_transition {ρ2 : ℝ}
    (hρ0 : 0 < ρ2) (hρ1 : ρ2 < 1) :
    -- (a) Exact derivative for all α ≥ 0 and β > 0
    (∀ β α : ℝ, 0 < β → 0 ≤ α →
      HasDerivAt (ibLag ρ2 β)
        ((1 / (2 * (1 + α))) * (ρ2 / (1 + (1 - ρ2) * α) - β⁻¹)) α) ∧
    -- (b) Subcritical & critical (0 < β ≤ 1/ρ²): unique maximizer α* = 0 (complete compression)
    (∀ β : ℝ, 0 < β → β ≤ ρ2⁻¹ →
      ∀ α : ℝ, 0 < α → ibLag ρ2 β α < ibLag ρ2 β 0) ∧
    -- (c) Supercritical (β > 1/ρ²): unique interior maximizer α* = (βρ² - 1)/(1 - ρ²) > 0
    (∀ β : ℝ, ρ2⁻¹ < β →
      let αStar := (β * ρ2 - 1) / (1 - ρ2)
      0 < αStar ∧
      (∀ α : ℝ, 0 ≤ α → α ≠ αStar → ibLag ρ2 β α < ibLag ρ2 β αStar) ∧
      ibRel ρ2 αStar = (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)) ∧
      0 < ibRel ρ2 αStar) ∧
    -- (d) Exact critical vanishing & lossless limit
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      (nhdsWithin ρ2⁻¹ (Set.Ioi ρ2⁻¹)) (nhds 0) ∧
    Tendsto (fun β : ℝ => ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)))
      atTop (nhds ((1 / 2) * Real.log (1 / (1 - ρ2)))) := by
  have h1ρ : 0 < 1 - ρ2 := sub_pos.mpr hρ1
  have hderiv : ∀ β α : ℝ, 0 < β → 0 ≤ α →
      HasDerivAt (ibLag ρ2 β)
        ((1 / (2 * (1 + α))) * (ρ2 / (1 + (1 - ρ2) * α) - β⁻¹)) α := by
    intro β α hβ hα
    have h1a : 0 < 1 + α := by linarith
    have hda : 0 < 1 + (1 - ρ2) * α := by positivity
    have hd_r : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + α)) α := by
      simpa using ((hasDerivAt_id α).const_add 1).log h1a.ne'
    have hd_d : HasDerivAt (fun x : ℝ => Real.log (1 + (1 - ρ2) * x))
        ((1 - ρ2) / (1 + (1 - ρ2) * α)) α := by
      have hlin : HasDerivAt (fun x : ℝ => 1 + (1 - ρ2) * x) (1 - ρ2) α := by
        simpa using ((hasDerivAt_id α).const_mul (1 - ρ2)).const_add 1
      simpa [div_eq_mul_inv] using hlin.log hda.ne'
    have hev : ibLag ρ2 β =ᶠ[nhds α] fun x =>
        (1 / 2) * (Real.log (1 + x) - Real.log (1 + (1 - ρ2) * x)) -
        β⁻¹ * ((1 / 2) * Real.log (1 + x)) := by
      have hopen1 : ∀ᶠ x in nhds α, 0 < 1 + x :=
        ((continuous_const.add continuous_id).continuousAt.eventually (Ioi_mem_nhds h1a))
      have hopen2 : ∀ᶠ x in nhds α, 0 < 1 + (1 - ρ2) * x :=
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
          (Ioi_mem_nhds hda))
      filter_upwards [hopen1, hopen2] with x hx1 hx2
      simp only [ibLag, ibRel, ibRate, Real.log_div hx1.ne' hx2.ne']
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hcomb := ((hd_r.sub hd_d).const_mul (1 / 2)).sub ((hd_r.const_mul (1 / 2)).const_mul β⁻¹)
    convert hcomb using 1
    field_simp [h1a.ne', hda.ne', hβ.ne']
    ring
  have hrel_star : ∀ β : ℝ, ρ2⁻¹ < β →
      ibRel ρ2 ((β * ρ2 - 1) / (1 - ρ2)) = (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)) := by
    intro β hβ
    have hβ_pos : 0 < β := lt_trans (inv_pos.mpr hρ0) hβ
    have hβρ : 1 < β * ρ2 := by
      have := mul_lt_mul_of_pos_right hβ hρ0; simpa [hρ0.ne'] using this
    unfold ibRel
    congr 2
    field_simp [h1ρ.ne', hβ_pos.ne']
    ring
  refine ⟨hderiv, ?_, ?_, ?_, ?_⟩
  · -- Subcritical & critical: strict decrease on [0, ∞)
    intro β hβ hβle α hα
    have hneg : ∀ x ∈ Set.Ioo (0 : ℝ) α, deriv (ibLag ρ2 β) x < 0 := by
      intro x hx
      rw [(hderiv β x hβ hx.1.le).deriv]
      have hfac1 : 0 < 1 / (2 * (1 + x)) := by have := hx.1; positivity
      have hfac2 : ρ2 / (1 + (1 - ρ2) * x) < β⁻¹ := by
        have hden : 1 < 1 + (1 - ρ2) * x := by nlinarith [hx.1]
        have hlt1 : ρ2 / (1 + (1 - ρ2) * x) < ρ2 := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        have hle2 : ρ2 ≤ β⁻¹ := (le_inv_comm₀ hβ hρ0).mp hβle
        linarith
      exact mul_neg_of_pos_of_neg hfac1 (sub_neg.mpr hfac2)
    have hcont : ContinuousOn (ibLag ρ2 β) (Set.Icc 0 α) := fun x hx =>
      (hderiv β x hβ hx.1).continuousAt.continuousWithinAt
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 α) hcont
      (fun x hx => hneg x (by simpa [interior_Icc] using hx))
    exact hanti ⟨le_rfl, hα.le⟩ ⟨hα.le, le_rfl⟩ hα
  · -- Supercritical: unique interior maximizer α*
    intro β hβ αStar
    have hβ_pos : 0 < β := lt_trans (inv_pos.mpr hρ0) hβ
    have hβρ : 1 < β * ρ2 := by
      have := mul_lt_mul_of_pos_right hβ hρ0; simpa [hρ0.ne'] using this
    have hαS_pos : 0 < αStar := div_pos (sub_pos.mpr hβρ) h1ρ
    have hrel_eq := hrel_star β hβ
    have hrel_pos : 0 < ibRel ρ2 αStar := by
      rw [hrel_eq]
      have hgt1 : 1 < (1 - β⁻¹) / (1 - ρ2) := by
        rw [one_lt_div h1ρ]
        have : β⁻¹ < ρ2 := (inv_lt_comm₀ hρ0 hβ_pos).mp hβ
        linarith
      exact mul_pos (by norm_num) (Real.log_pos hgt1)
    have hsign : ∀ x : ℝ, 0 ≤ x →
        (x < αStar → 0 < deriv (ibLag ρ2 β) x) ∧ (αStar < x → deriv (ibLag ρ2 β) x < 0) := by
      intro x hx
      rw [(hderiv β x hβ_pos hx).deriv]
      have hfac1 : 0 < 1 / (2 * (1 + x)) := by positivity
      have hda : 0 < 1 + (1 - ρ2) * x := by positivity
      have hdiff : ρ2 / (1 + (1 - ρ2) * x) - β⁻¹ =
          (1 - ρ2) * (αStar - x) / (β * (1 + (1 - ρ2) * x)) := by
        dsimp only [αStar]; field_simp [hβ_pos.ne', hda.ne', h1ρ.ne']; ring
      rw [hdiff]
      constructor
      · intro hlt; exact mul_pos hfac1 (div_pos (mul_pos h1ρ (sub_pos.mpr hlt)) (mul_pos hβ_pos hda))
      · intro hgt; exact mul_neg_of_pos_of_neg hfac1
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1ρ (sub_neg.mpr hgt)) (mul_pos hβ_pos hda))
    have hcont : ContinuousOn (ibLag ρ2 β) (Set.Ici 0) := fun x hx =>
      (hderiv β x hβ_pos hx).continuousAt.continuousWithinAt
    refine ⟨hαS_pos, ?_, hrel_eq, hrel_pos⟩
    intro α hα hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc α αStar)
        (hcont.mono fun x hx => le_trans hα hx.1)
        (fun x hx => (hsign x (le_trans hα (by simp [interior_Icc] at hx; linarith))).1
          (by simp [interior_Icc] at hx; exact hx.2))
      exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hanti := strictAntiOn_of_deriv_neg (convex_Icc αStar α)
        (hcont.mono fun x hx => le_trans hαS_pos.le hx.1)
        (fun x hx => (hsign x (le_trans hαS_pos.le (by simp [interior_Icc] at hx; linarith))).2
          (by simp [interior_Icc] at hx; exact hx.1))
      exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  · -- Limit at critical β → (1/ρ²)⁺ equals 0
    have hlim_arg : Tendsto (fun β : ℝ => (1 - β⁻¹) / (1 - ρ2))
        (nhdsWithin ρ2⁻¹ (Set.Ioi ρ2⁻¹)) (nhds 1) := by
      have hcont : ContinuousAt (fun β : ℝ => (1 - β⁻¹) / (1 - ρ2)) ρ2⁻¹ :=
        (continuousAt_const.sub (continuousAt_inv₀ (inv_pos.mpr hρ0).ne')).div_const _
      have hval : (1 - (ρ2⁻¹)⁻¹) / (1 - ρ2) = 1 := by
        rw [inv_inv, div_self h1ρ.ne']
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi ρ2⁻¹))
      rw [hval] at h; exact h
    have hlim_log : Tendsto (fun β : ℝ => (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)))
        (nhdsWithin ρ2⁻¹ (Set.Ioi ρ2⁻¹)) (nhds 0) := by
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim_arg).const_mul (1 / 2)
      simpa using this
    exact hlim_log.congr' (by
      filter_upwards [self_mem_nhdsWithin] with β hβ
      exact (hrel_star β (Set.mem_Ioi.mp hβ)).symm)
  · -- Limit at β → ∞ equals ½ log (1 / (1 - ρ²))
    have hlim_inv : Tendsto (fun β : ℝ => β⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hlim_arg : Tendsto (fun β : ℝ => (1 - β⁻¹) / (1 - ρ2)) atTop (nhds (1 / (1 - ρ2))) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hlim_inv).div_const (1 - ρ2)
      simpa using h
    have hlim_log : Tendsto (fun β : ℝ => (1 / 2) * Real.log ((1 - β⁻¹) / (1 - ρ2)))
        atTop (nhds ((1 / 2) * Real.log (1 / (1 - ρ2)))) :=
      ((Real.continuousAt_log (div_pos one_pos h1ρ).ne').tendsto.comp hlim_arg).const_mul (1 / 2)
    exact hlim_log.congr' (by
      filter_upwards [Filter.eventually_gt_atTop ρ2⁻¹] with β hβ
      exact (hrel_star β hβ).symm)

/-! ### Theorem 4: Concrete Reverse Water-Filling & Gaussian IB Phase-Transition Witnesses -/

/-- Concrete witnesses:
1. Reverse water-filling on `v = ![4, 1, 1/4]` at `θ = 1` (`D = 9/4`): mode `0` active
   (rate `log 2`), modes `1, 2` pruned (rate `0`), strictly beating `d = ![5/4, 3/4, 1/4]`.
2. Gaussian IB at `ρ² = 1/2` (`β_c = 2`): complete compression at `β = 2`, vs unique interior
   optimum `α* = 2` at `β = 4` with `R* = ½ log 3` and `I* = ½ log (3/2)`. -/
theorem info_bottleneck_waterfilling_m37_witness :
    let v : Fin 3 → ℝ := ![4, 1, 1 / 4]
    let dAlt : Fin 3 → ℝ := ![5 / 4, 3 / 4, 1 / 4]
    waterFill v 1 = ![1, 1, 1 / 4] ∧
    (∑ i : Fin 3, waterFill v 1 i) = 9 / 4 ∧
    gaussRate v (waterFill v 1) = Real.log 2 ∧
    gaussRate v (waterFill v 1) < gaussRate v dAlt ∧
    (∀ α : ℝ, 0 < α → ibLag (1 / 2) 2 α < ibLag (1 / 2) 2 0) ∧
    (∀ α : ℝ, 0 ≤ α → α ≠ 2 → ibLag (1 / 2) 4 α < ibLag (1 / 2) 4 2) ∧
    ibRate 2 = (1 / 2) * Real.log 3 ∧
    ibRel (1 / 2) 2 = (1 / 2) * Real.log (3 / 2) := by
  intro v dAlt
  have hwf : waterFill v 1 = ![1, 1, 1 / 4] := by
    ext i; fin_cases i <;> simp [waterFill, v]; norm_num
  have hsum_wf : ∑ i : Fin 3, waterFill v 1 i = 9 / 4 := by
    rw [hwf]; simp [Fin.sum_univ_three]; norm_num
  have hrate_wf : gaussRate v (waterFill v 1) = Real.log 2 := by
    rw [hwf]; unfold gaussRate
    simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h4 : (4 : ℝ) / 1 = 2 ^ 2 := by norm_num
    have h1 : (1 : ℝ) / 1 = 1 := by norm_num
    have hq : (1 / 4 : ℝ) / (1 / 4) = 1 := by norm_num
    rw [h4, h1, hq, Real.log_pow, Real.log_one]; push_cast; ring
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i => by fin_cases i <;> simp [v]
  have hT1 := gaussian_rate_distortion_reverse_waterfilling v hv_pos one_pos
  have hlt_rate : gaussRate v (waterFill v 1) < gaussRate v dAlt := by
    have hd_feas : ∀ i : Fin 3, 0 < dAlt i ∧ dAlt i ≤ v i := fun i => by
      fin_cases i <;> simp [dAlt, v] <;> norm_num
    have hd_sum : ∑ i : Fin 3, dAlt i ≤ ∑ i : Fin 3, waterFill v 1 i := by
      rw [hsum_wf]; simp [Fin.sum_univ_three, dAlt]; norm_num
    obtain ⟨_, hle, hiff⟩ := hT1.2.2.2 dAlt hd_feas hd_sum
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 := hiff.mp heq.symm 0
    rw [hwf] at h0; simp [dAlt] at h0; norm_num at h0
  have hT3 := gaussian_information_bottleneck_phase_transition (ρ2 := 1 / 2)
    (by norm_num) (by norm_num)
  have hsub2 := hT3.2.1 2 (by norm_num) (by norm_num)
  have hsup4 := (hT3.2.2.1 4 (by norm_num)).2.1
  norm_num at hsup4
  exact ⟨hwf, hsum_wf, hrate_wf, hlt_rate, hsub2, hsup4,
    by unfold ibRate; norm_num, by unfold ibRel; norm_num⟩

end TheoryLab.NNSubRiemannian.M37
