import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# A46 (`A-12` | NEW Level-2 Frontier: Modern Hopfield Networks, Dense Associative Memory & Attention Equivalence)

Formalizes the core mathematical laws of continuous modern Hopfield networks (Ramsauer et al.,
2021), their exact equivalence to Transformer scaled dot-product self-attention via CCCP,
exponential metastable retrieval & packing capacity separation vs. classical `O(d)` Hebbian
memory, and classical discrete binary Hopfield Lyapunov descent & spurious states:

1. **Continuous Hopfield Energy, Exact Gradient & Self-Attention CCCP (`modern_hopfield_attention_and_cccp`)**:
   - In ANY real inner product space `E`, defines
     `hopfieldEnergy β X ξ = -β⁻¹ * log (∑ i, exp (β * ⟪X i, ξ⟫)) + (1 / 2) * ‖ξ‖²`
     and `hopfieldUpdate β X ξ = ∑ i, softmax(β Xᵀ ξ)_i • X i` (Transformer scaled dot-product
     self-attention with query `ξ`, keys = values = `X`, scale `β`).
   - Proves exact Fréchet derivative `HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ`,
     so stationary points are **exact fixed points of softmax self-attention**.
   - Proves convexity of `hopfieldLSE` via the Gibbs/KL inequality, global two-sided energy bounds
     (including Ramsauer's nonnegative shifted energy `E_R(ξ) ≥ ½(‖ξ‖ - R)² ≥ 0`), global ball
     invariance `‖hopfieldUpdate β X ξ‖ ≤ R`, **exact CCCP monotonic descent**
     `E(T ξ) ≤ E(ξ) - ½ ‖T ξ - ξ‖²`, and finite-horizon summable step-size bound
     `∑_{t < K} ‖ξ_{t+1} - ξ_t‖² ≤ 2 (E(ξ₀) + β⁻¹ log M + ½ R²)`.

2. **Metastable Contraction, Exponential Retrieval Accuracy & Packing Capacity Separation (`hopfield_metastable_contraction_and_capacity`)**:
   - Exact exponential separation error bound `‖T ξ - X i‖ ≤ 2 R (M - 1) exp(-β Δ)` whenever
     `∀ j ≠ i, ⟪X i, ξ⟫ - ⟪X j, ξ⟫ ≥ Δ`.
   - Exact local Lipschitz / contraction bound `‖T b - T a‖ ≤ 4 β R² (M - 1) exp(-β (Δ - 2 R r)) ‖b - a‖`
     on `Metric.closedBall (X i) r` via 1D MVT along the segment + covariance/variance bound,
     yielding a **unique metastable fixed point `ξ* ∈ closedBall (X i) r`** in any complete real
     inner product space `E` with geometric convergence and exponential error `≤ 2 R (M - 1) exp(-β (Δ - 2 R r))`.
   - **Exponential vs. linear capacity separation** (all `d : ℕ`, `0 < ρ < 1`): via elementary
     Hoeffding/Chernoff bound `(e^t + e^{-t})/2 ≤ e^{t²/2}` and greedy sphere packing on `{-1,+1}^d`,
     for ANY `M` with `(M - 1 : ℕ) < exp(d ρ² / 2)` there exist `M` unit vectors in
     `EuclideanSpace ℝ (Fin d)` with pairwise inner product `≤ ρ` (separation `Δ = 1 - ρ`),
     whereas any pairwise orthogonal nonzero family in `EuclideanSpace ℝ (Fin d)` satisfies `M ≤ d`.

3. **Classical Binary Hopfield Lyapunov Descent, Spurious States & Hebbian Storage (`classical_hopfield_lyapunov_and_spurious_states`)**:
   - For symmetric zero-diagonal `W : Matrix (Fin n) (Fin n) ℝ`, proves exact single-bit flip
     difference `E(flip s k) - E(s) = 2 * s k * localField W s k`, guaranteed finite termination
     from any binary state at a local minimum (`∀ i, 0 ≤ s* i * localField W s* i`), exact
     antipodal symmetry `E(-s) = E(s)` (spurious reversed memories), and exact Hebbian orthogonal
     storage law `localField W (ξ ν) i = ((n - p) / n) * ξ ν i` (strict stability for `p < n`,
     total self-suppression collapse `0` at `p = n`!).

4. **Concrete Witnesses (`hopfield_memory_a46_witness`)**:
   - `d = 2, M = 2, β = 1` continuous Hopfield CCCP strict descent matching `tanh(1/2)` attention
     and sharp retrieval error `≤ 2 exp(-2)`.
   - `d = 64, ρ = 1/2` packing separation: `65` unit vectors with `⟪X i, X j⟫ ≤ 1/2`
     (`exp(8) > 64`) vs. orthogonal limit `M ≤ 64`.
   - `n = 4, p = 2` classical Hopfield orthogonal storage (`s_i h_i = 1/2 > 0`), antipodal spurious
     memory `E(-ξ₀) = E(ξ₀) = -1`, strict flip descent `E(ξ₀) - E(s) = -1`, and `p = 4` full
     Walsh–Hadamard zero-field collapse.
-/

open scoped BigOperators RealInnerProductSpace Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Continuous Modern Hopfield Energy, Gradient & Softmax Self-Attention CCCP -/

section ModernHopfield

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Partition function `Z(ξ) = ∑_i exp(β ⟪X i, ξ⟫)`. -/
noncomputable def hopfieldZ {M : ℕ} (β : ℝ) (X : Fin M → E) (ξ : E) : ℝ :=
  ∑ i : Fin M, Real.exp (β * ⟪X i, ξ⟫)

/-- Scaled log-sum-exp `lse(β Xᵀ ξ) = log (∑_i exp(β ⟪X i, ξ⟫))`. -/
noncomputable def hopfieldLSE {M : ℕ} (β : ℝ) (X : Fin M → E) (ξ : E) : ℝ :=
  Real.log (hopfieldZ β X ξ)

/-- Softmax attention weights `p_i(ξ) = exp(β ⟪X i, ξ⟫) / Z(ξ)`. -/
noncomputable def hopfieldAttnWeights {M : ℕ} (β : ℝ) (X : Fin M → E) (ξ : E) (i : Fin M) : ℝ :=
  Real.exp (β * ⟪X i, ξ⟫) / hopfieldZ β X ξ

/-- Modern Hopfield update `T(ξ) = ∑_i softmax(β Xᵀ ξ)_i • X i` (Transformer self-attention). -/
noncomputable def hopfieldUpdate {M : ℕ} (β : ℝ) (X : Fin M → E) (ξ : E) : E :=
  ∑ i : Fin M, hopfieldAttnWeights β X ξ i • X i

/-- Continuous modern Hopfield energy `E(ξ) = -β⁻¹ log (∑_i exp(β ⟪X i, ξ⟫)) + (1/2) ‖ξ‖²`. -/
noncomputable def hopfieldEnergy {M : ℕ} (β : ℝ) (X : Fin M → E) (ξ : E) : ℝ :=
  -β⁻¹ * hopfieldLSE β X ξ + (1 / 2) * ‖ξ‖ ^ 2

lemma hopfieldZ_pos {M : ℕ} (hM : 0 < M) (β : ℝ) (X : Fin M → E) (ξ : E) :
    0 < hopfieldZ β X ξ := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

lemma hopfieldAttnWeights_pos {M : ℕ} (hM : 0 < M) (β : ℝ) (X : Fin M → E) (ξ : E) (i : Fin M) :
    0 < hopfieldAttnWeights β X ξ i :=
  div_pos (Real.exp_pos _) (hopfieldZ_pos hM β X ξ)

lemma hopfieldAttnWeights_sum {M : ℕ} (hM : 0 < M) (β : ℝ) (X : Fin M → E) (ξ : E) :
    ∑ i : Fin M, hopfieldAttnWeights β X ξ i = 1 := by
  unfold hopfieldAttnWeights
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (hopfieldZ_pos hM β X ξ))

/-- Elementary Gibbs/KL convexity inequality for log-sum-exp:
`∑ p_i (v_i - u_i) ≤ log (∑ e^{v_i}) - log (∑ e^{u_i})` where `p = softmax(u)`. -/
lemma lse_supporting_hyperplane {M : ℕ} (hM : 0 < M) (u v : Fin M → ℝ) :
    ∑ i : Fin M, (Real.exp (u i) / ∑ j : Fin M, Real.exp (u j)) * (v i - u i) ≤
      Real.log (∑ j : Fin M, Real.exp (v j)) - Real.log (∑ j : Fin M, Real.exp (u j)) := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set Zu : ℝ := ∑ j : Fin M, Real.exp (u j)
  set Zv : ℝ := ∑ j : Fin M, Real.exp (v j)
  have hZu : 0 < Zu := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZv : 0 < Zv := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  set p : Fin M → ℝ := fun i => Real.exp (u i) / Zu
  set q : Fin M → ℝ := fun i => Real.exp (v i) / Zv
  have hp_pos : ∀ i, 0 < p i := fun i => div_pos (Real.exp_pos _) hZu
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZv
  have hp_sum : ∑ i : Fin M, p i = 1 := by
    change ∑ i : Fin M, Real.exp (u i) / Zu = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZu)
  have hq_sum : ∑ i : Fin M, q i = 1 := by
    change ∑ i : Fin M, Real.exp (v i) / Zv = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZv)
  have hkl : ∑ i : Fin M, p i * Real.log (q i / p i) ≤ 0 := by
    calc ∑ i : Fin M, p i * Real.log (q i / p i)
        ≤ ∑ i : Fin M, p i * (q i / p i - 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (hq_pos i) (hp_pos i))) (hp_pos i).le
      _ = ∑ i : Fin M, (q i - p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hpi : p i ≠ 0 := ne_of_gt (hp_pos i)
          field_simp [hpi]
      _ = (∑ i : Fin M, q i) - ∑ i : Fin M, p i := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hq_sum, hp_sum, sub_self]
  have hlog_id : ∀ i : Fin M,
      Real.log (q i / p i) = (v i - u i) - (Real.log Zv - Real.log Zu) := fun i => by
    have hq_log : Real.log (q i) = v i - Real.log Zv := by
      dsimp only [q]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZv), Real.log_exp]
    have hp_log : Real.log (p i) = u i - Real.log Zu := by
      dsimp only [p]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZu), Real.log_exp]
    rw [Real.log_div (ne_of_gt (hq_pos i)) (ne_of_gt (hp_pos i)), hq_log, hp_log]
    ring
  have hrewrite : ∑ i : Fin M, p i * Real.log (q i / p i) =
      (∑ i : Fin M, p i * (v i - u i)) - (Real.log Zv - Real.log Zu) := by
    simp_rw [hlog_id, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  linarith

/-- Convexity of `hopfieldLSE β X` (hence concavity of `-β⁻¹ * hopfieldLSE β X` for `β > 0`). -/
lemma hopfieldLSE_convex {M : ℕ} (hM : 0 < M) (β : ℝ) (X : Fin M → E) :
    ConvexOn ℝ Set.univ (hopfieldLSE β X) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  set c := s • a + t • b
  have h1 := lse_supporting_hyperplane hM (fun i => β * ⟪X i, c⟫) (fun i => β * ⟪X i, a⟫)
  have h2 := lse_supporting_hyperplane hM (fun i => β * ⟪X i, c⟫) (fun i => β * ⟪X i, b⟫)
  have hlin : s * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) +
      t * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hinner : s * ⟪X i, a⟫ + t * ⟪X i, b⟫ = ⟪X i, c⟫ := by
      simp only [c, inner_add_right, inner_smul_right]
    have hcomb : s * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) + t * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫) = 0 := by
      calc s * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) + t * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫)
          = β * (s * ⟪X i, a⟫ + t * ⟪X i, b⟫) - (s + t) * (β * ⟪X i, c⟫) := by ring
        _ = β * ⟪X i, c⟫ - 1 * (β * ⟪X i, c⟫) := by rw [hinner, hst]
        _ = 0 := by ring
    calc s * (hopfieldAttnWeights β X c i * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫)) +
          t * (hopfieldAttnWeights β X c i * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫))
        = hopfieldAttnWeights β X c i *
            (s * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) + t * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫)) := by ring
      _ = 0 := by rw [hcomb, mul_zero]
  have hs1 := mul_le_mul_of_nonneg_left h1 hs
  have ht2 := mul_le_mul_of_nonneg_left h2 ht
  change hopfieldLSE β X c ≤ s * hopfieldLSE β X a + t * hopfieldLSE β X b
  unfold hopfieldLSE hopfieldZ at *
  have hl : (s + t) * Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, c⟫)) =
      Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, c⟫)) := by rw [hst, one_mul]
  change s * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) +
      t * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫) = 0 at hlin
  change s * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, a⟫ - β * ⟪X i, c⟫) ≤
      s * (Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, a⟫)) -
        Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, c⟫))) at hs1
  change t * ∑ i : Fin M, hopfieldAttnWeights β X c i * (β * ⟪X i, b⟫ - β * ⟪X i, c⟫) ≤
      t * (Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, b⟫)) -
        Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, c⟫))) at ht2
  linarith

/-- Exact Fréchet derivative of `hopfieldEnergy β X`:
`∇E(ξ) = ξ - X softmax(β Xᵀ ξ)` (in any real inner product space `E`). -/
theorem hasFDerivAt_hopfieldEnergy {M : ℕ} (hM : 0 < M) {β : ℝ} (hβ : 0 < β)
    (X : Fin M → E) (ξ : E) :
    HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ := by
  have hexp : ∀ i : Fin M,
      HasFDerivAt (fun x : E => Real.exp (β * ⟪X i, x⟫))
        ((Real.exp (β * ⟪X i, ξ⟫) * β) • innerSL ℝ (X i)) ξ := fun i => by
    have hlin : HasFDerivAt (fun x : E => β * ⟪X i, x⟫) (β • innerSL ℝ (X i)) ξ := by
      have h0 : HasFDerivAt (fun x : E => innerSL ℝ (X i) x) (innerSL ℝ (X i)) ξ :=
        (innerSL ℝ (X i)).hasFDerivAt
      simpa only [innerSL_apply_apply] using h0.const_mul β
    simpa only [smul_smul, mul_comm] using (Real.hasDerivAt_exp (β * ⟪X i, ξ⟫)).comp_hasFDerivAt ξ hlin
  have hZ : HasFDerivAt (hopfieldZ β X)
      (∑ i : Fin M, (Real.exp (β * ⟪X i, ξ⟫) * β) • innerSL ℝ (X i)) ξ := by
    unfold hopfieldZ
    exact HasFDerivAt.fun_sum fun i _ => hexp i
  have hZ_ne : hopfieldZ β X ξ ≠ 0 := ne_of_gt (hopfieldZ_pos hM β X ξ)
  have hLSE : HasFDerivAt (hopfieldLSE β X)
      ((hopfieldZ β X ξ)⁻¹ • ∑ i : Fin M, (Real.exp (β * ⟪X i, ξ⟫) * β) • innerSL ℝ (X i)) ξ := by
    unfold hopfieldLSE
    exact (Real.hasDerivAt_log hZ_ne).comp_hasFDerivAt ξ hZ
  have hnormSq : HasFDerivAt (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ ξ) ξ := by
    have hinner := (hasFDerivAt_id ξ).inner ℝ (hasFDerivAt_id ξ)
    have hfun : (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x => (1 / 2 : ℝ) * ⟪x, x⟫ := by
      funext x; rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp [real_inner_comm v ξ]
    ring
  have hsum := (hLSE.const_mul (-β⁻¹)).add hnormSq
  refine hsum.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
    hopfieldUpdate, sum_inner, real_inner_smul_left, hopfieldAttnWeights, Finset.mul_sum]
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hcancel : ∑ i : Fin M, -β⁻¹ * ((hopfieldZ β X ξ)⁻¹ *
      (Real.exp (β * ⟪X i, ξ⟫) * β * ⟪X i, v⟫)) =
      -∑ i : Fin M, Real.exp (β * ⟪X i, ξ⟫) / hopfieldZ β X ξ * ⟪X i, v⟫ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hβne, hZ_ne]
  rw [hcancel]
  ring

/-- **A46 Theorem 1 (Modern Hopfield Energy, Self-Attention Equivalence & CCCP Descent)**:
In any real inner product space `E`, for `M > 0`, `β > 0`, and `∀ i, ‖X i‖ ≤ R` (`0 ≤ R`):
1. Exact gradient `Df(ξ) = ⟪ξ - T(ξ), ·⟫` so `∇E(ξ*) = 0 ↔ ξ* = T(ξ*)` (attention fixed point).
2. Convexity of `hopfieldLSE` (concave-convex splitting of `E`).
3. Global boundedness of `T(ξ)`: `‖T(ξ)‖ ≤ R` (all iterates `t ≥ 1` stay inside `closedBall 0 R`).
4. Global two-sided energy sandwich (incl. Ramsauer nonnegative shifted energy `E_R(ξ) ≥ ½(‖ξ‖ - R)² ≥ 0`).
5. Exact CCCP monotonic descent `E(T ξ) ≤ E(ξ) - ½ ‖T ξ - ξ‖²` and finite-horizon summable step bound
   `∑_{t < K} ‖ξ_{t+1} - ξ_t‖² ≤ 2 (E(ξ₀) + β⁻¹ log M + ½ R²)`. -/
theorem modern_hopfield_attention_and_cccp {M : ℕ} (hM : 0 < M) {β R : ℝ}
    (hβ : 0 < β) (_hR : 0 ≤ R) (X : Fin M → E) (hX : ∀ i : Fin M, ‖X i‖ ≤ R) :
    (∀ ξ : E,
      HasFDerivAt (hopfieldEnergy β X) (innerSL ℝ (ξ - hopfieldUpdate β X ξ)) ξ) ∧
    (∀ ξ : E, innerSL ℝ (ξ - hopfieldUpdate β X ξ) = 0 ↔ ξ = hopfieldUpdate β X ξ) ∧
    ConvexOn ℝ Set.univ (hopfieldLSE β X) ∧
    (∀ ξ : E, ‖hopfieldUpdate β X ξ‖ ≤ R) ∧
    (∀ ξ : E,
      (1 / 2) * (‖ξ‖ - R) ^ 2 ≤
        hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ∧
      hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ≤
        (1 / 2) * (‖ξ‖ + R) ^ 2) ∧
    (∀ ξ : E,
      hopfieldEnergy β X (hopfieldUpdate β X ξ) ≤
        hopfieldEnergy β X ξ - (1 / 2) * ‖hopfieldUpdate β X ξ - ξ‖ ^ 2) ∧
    (∀ (ξ₀ : E) (K : ℕ),
      let seq : ℕ → E := fun t => (hopfieldUpdate β X)^[t] ξ₀
      ∑ t ∈ Finset.range K, ‖seq (t + 1) - seq t‖ ^ 2 ≤
        2 * (hopfieldEnergy β X ξ₀ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2)) := by
  have hdescent : ∀ ξ : E,
      hopfieldEnergy β X (hopfieldUpdate β X ξ) ≤
        hopfieldEnergy β X ξ - (1 / 2) * ‖hopfieldUpdate β X ξ - ξ‖ ^ 2 := fun ξ => by
    set T := hopfieldUpdate β X ξ
    have hsup := lse_supporting_hyperplane hM (fun i => β * ⟪X i, ξ⟫) (fun i => β * ⟪X i, T⟫)
    have hsum_eq : ∑ i : Fin M,
        (Real.exp (β * ⟪X i, ξ⟫) / ∑ j : Fin M, Real.exp (β * ⟪X j, ξ⟫)) *
          (β * ⟪X i, T⟫ - β * ⟪X i, ξ⟫) = β * ⟪T, T - ξ⟫ := by
      have hT : ⟪T, T - ξ⟫ = ∑ i : Fin M, hopfieldAttnWeights β X ξ i * ⟪X i, T - ξ⟫ := by
        dsimp only [T, hopfieldUpdate]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_left]
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sub_right]
      unfold hopfieldAttnWeights hopfieldZ
      ring
    rw [hsum_eq] at hsup
    have hmul : -β⁻¹ * (Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, T⟫)) -
        Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, ξ⟫))) ≤ -⟪T, T - ξ⟫ := by
      have hpos : β⁻¹ * (β * ⟪T, T - ξ⟫) ≤
          β⁻¹ * (Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, T⟫)) -
            Real.log (∑ j : Fin M, Real.exp (β * ⟪X j, ξ⟫))) :=
        mul_le_mul_of_nonneg_left hsup (inv_pos.mpr hβ).le
      have hcancel : β⁻¹ * (β * ⟪T, T - ξ⟫) = ⟪T, T - ξ⟫ := by
        have hβne : β ≠ 0 := ne_of_gt hβ
        field_simp [hβne]
      linarith
    have hnorm_id : (1 / 2 : ℝ) * ‖T‖ ^ 2 - (1 / 2 : ℝ) * ‖ξ‖ ^ 2 - ⟪T, T - ξ⟫ =
        -(1 / 2 : ℝ) * ‖T - ξ‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    unfold hopfieldEnergy hopfieldLSE hopfieldZ
    linarith
  have hsnd : ∀ ξ : E,
      (1 / 2) * (‖ξ‖ - R) ^ 2 ≤
        hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ∧
      hopfieldEnergy β X ξ + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 ≤
        (1 / 2) * (‖ξ‖ + R) ^ 2 := fun ξ => by
    haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hZ_up : hopfieldZ β X ξ ≤ (M : ℝ) * Real.exp (β * R * ‖ξ‖) := by
      calc hopfieldZ β X ξ
          ≤ ∑ _i : Fin M, Real.exp (β * R * ‖ξ‖) := by
            refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
            have hcs : ⟪X i, ξ⟫ ≤ R * ‖ξ‖ := by
              calc ⟪X i, ξ⟫ ≤ ‖X i‖ * ‖ξ‖ := real_inner_le_norm (X i) ξ
                _ ≤ R * ‖ξ‖ := mul_le_mul_of_nonneg_right (hX i) (norm_nonneg ξ)
            calc β * ⟪X i, ξ⟫ ≤ β * (R * ‖ξ‖) := mul_le_mul_of_nonneg_left hcs hβ.le
              _ = β * R * ‖ξ‖ := by ring
        _ = (M : ℝ) * Real.exp (β * R * ‖ξ‖) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hZ_lo : (M : ℝ) * Real.exp (-(β * R * ‖ξ‖)) ≤ hopfieldZ β X ξ := by
      calc (M : ℝ) * Real.exp (-(β * R * ‖ξ‖))
          = ∑ _i : Fin M, Real.exp (-(β * R * ‖ξ‖)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ hopfieldZ β X ξ := by
            refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
            have hcs : -(R * ‖ξ‖) ≤ ⟪X i, ξ⟫ := by
              have h1 : ⟪-X i, ξ⟫ ≤ ‖-X i‖ * ‖ξ‖ := real_inner_le_norm (-X i) ξ
              rw [inner_neg_left, norm_neg] at h1
              have h2 : ‖X i‖ * ‖ξ‖ ≤ R * ‖ξ‖ := mul_le_mul_of_nonneg_right (hX i) (norm_nonneg ξ)
              linarith
            have h3 := mul_le_mul_of_nonneg_left hcs hβ.le
            linarith
    have hlog_up : hopfieldLSE β X ξ ≤ Real.log M + β * R * ‖ξ‖ := by
      unfold hopfieldLSE
      calc Real.log (hopfieldZ β X ξ)
          ≤ Real.log ((M : ℝ) * Real.exp (β * R * ‖ξ‖)) :=
            Real.log_le_log (hopfieldZ_pos hM β X ξ) hZ_up
        _ = Real.log M + β * R * ‖ξ‖ := by
            rw [Real.log_mul (ne_of_gt hMpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have hlog_lo : Real.log M - β * R * ‖ξ‖ ≤ hopfieldLSE β X ξ := by
      unfold hopfieldLSE
      calc Real.log M - β * R * ‖ξ‖
          = Real.log ((M : ℝ) * Real.exp (-(β * R * ‖ξ‖))) := by
            rw [Real.log_mul (ne_of_gt hMpos) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
            ring
        _ ≤ Real.log (hopfieldZ β X ξ) :=
            Real.log_le_log (mul_pos hMpos (Real.exp_pos _)) hZ_lo
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hinv_up : β⁻¹ * hopfieldLSE β X ξ ≤ β⁻¹ * Real.log M + R * ‖ξ‖ := by
      have := mul_le_mul_of_nonneg_left hlog_up (inv_pos.mpr hβ).le
      have hc : β⁻¹ * (Real.log M + β * R * ‖ξ‖) = β⁻¹ * Real.log M + R * ‖ξ‖ := by
        field_simp [hβne]
      linarith
    have hinv_lo : β⁻¹ * Real.log M - R * ‖ξ‖ ≤ β⁻¹ * hopfieldLSE β X ξ := by
      have := mul_le_mul_of_nonneg_left hlog_lo (inv_pos.mpr hβ).le
      have hc : β⁻¹ * (Real.log M - β * R * ‖ξ‖) = β⁻¹ * Real.log M - R * ‖ξ‖ := by
        field_simp [hβne]
      linarith
    unfold hopfieldEnergy
    constructor <;> nlinarith
  refine ⟨fun ξ => hasFDerivAt_hopfieldEnergy hM hβ X ξ, ?_, hopfieldLSE_convex hM β X, ?_, hsnd,
    hdescent, ?_⟩
  · intro ξ
    constructor
    · intro h
      have hself := congrArg (fun L => L (ξ - hopfieldUpdate β X ξ)) h
      simp only [innerSL_apply_apply, ContinuousLinearMap.zero_apply,
        real_inner_self_eq_norm_sq] at hself
      have hnorm : ‖ξ - hopfieldUpdate β X ξ‖ = 0 := by nlinarith [norm_nonneg (ξ - hopfieldUpdate β X ξ)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    · intro h; rw [← h, sub_self, map_zero]
  · intro ξ
    unfold hopfieldUpdate
    calc ‖∑ i : Fin M, hopfieldAttnWeights β X ξ i • X i‖
        ≤ ∑ i : Fin M, ‖hopfieldAttnWeights β X ξ i • X i‖ := norm_sum_le _ _
      _ = ∑ i : Fin M, hopfieldAttnWeights β X ξ i * ‖X i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hopfieldAttnWeights_pos hM β X ξ i).le]
      _ ≤ ∑ i : Fin M, hopfieldAttnWeights β X ξ i * R := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hX i) (hopfieldAttnWeights_pos hM β X ξ i).le
      _ = (∑ i : Fin M, hopfieldAttnWeights β X ξ i) * R := (Finset.sum_mul _ _ _).symm
      _ = R := by rw [hopfieldAttnWeights_sum hM β X ξ, one_mul]
  · intro ξ₀ K seq
    have htele : ∑ t ∈ Finset.range K, ‖seq (t + 1) - seq t‖ ^ 2 ≤
        2 * (hopfieldEnergy β X (seq 0) - hopfieldEnergy β X (seq K)) := by
      induction K with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : seq (k + 1) = hopfieldUpdate β X (seq k) := by
          dsimp only [seq]
          rw [Function.iterate_succ_apply']
        have hd := hdescent (seq k)
        rw [← hstep] at hd
        linarith
    have hlow : 0 ≤ hopfieldEnergy β X (seq K) + β⁻¹ * Real.log M + (1 / 2) * R ^ 2 := by
      have := (hsnd (seq K)).1
      nlinarith [sq_nonneg (‖seq K‖ - R)]
    have hseq0 : seq 0 = ξ₀ := rfl
    rw [hseq0] at htele
    linarith

/-! ### 2. Metastable Contraction, Exponential Retrieval Error & Packing Capacity Separation -/

/-- Exact exponential tail-weight bound under separation `Δ`:
`1 - p_i(ξ) = ∑_{j ≠ i} p_j(ξ) ≤ (M - 1) exp(-β Δ)`. -/
lemma hopfield_off_target_mass_le {M : ℕ} (_hM : 0 < M) {β Δ : ℝ}
    (hβ : 0 < β) (X : Fin M → E) (i : Fin M) (ξ : E)
    (hsep : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, ξ⟫ - ⟪X j, ξ⟫) :
    ∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j ≤
      ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ) := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      hopfieldAttnWeights β X ξ j ≤ Real.exp (-β * Δ) := fun j hj => by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hZ_ge : Real.exp (β * ⟪X i, ξ⟫) ≤ hopfieldZ β X ξ := by
      unfold hopfieldZ
      exact Finset.single_le_sum (f := fun k => Real.exp (β * ⟪X k, ξ⟫)) (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have hexp_pos : 0 < Real.exp (β * ⟪X i, ξ⟫) := Real.exp_pos _
    calc hopfieldAttnWeights β X ξ j
        = Real.exp (β * ⟪X j, ξ⟫) / hopfieldZ β X ξ := rfl
      _ ≤ Real.exp (β * ⟪X j, ξ⟫) / Real.exp (β * ⟪X i, ξ⟫) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hexp_pos hZ_ge
      _ = Real.exp (β * ⟪X j, ξ⟫ - β * ⟪X i, ξ⟫) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-β * Δ) := by
          refine Real.exp_le_exp.mpr ?_
          have h := mul_le_mul_of_nonneg_left (hsep j hji) hβ.le
          linarith
  calc ∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j
      ≤ ∑ _j ∈ Finset.univ.erase i, Real.exp (-β * Δ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase i).card : ℝ) * Real.exp (-β * Δ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- Exponential retrieval error bound:
`‖T(ξ) - X i‖ ≤ 2 R (M - 1) exp(-β Δ)`. -/
lemma hopfield_retrieval_error_le {M : ℕ} (hM : 0 < M) {β R Δ : ℝ}
    (hβ : 0 < β) (hR : 0 ≤ R) (X : Fin M → E) (hX : ∀ j : Fin M, ‖X j‖ ≤ R)
    (i : Fin M) (ξ : E) (hsep : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, ξ⟫ - ⟪X j, ξ⟫) :
    ‖hopfieldUpdate β X ξ - X i‖ ≤ 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ) := by
  have hsum : ∑ j : Fin M, hopfieldAttnWeights β X ξ j = 1 := hopfieldAttnWeights_sum hM β X ξ
  have hdiff : hopfieldUpdate β X ξ - X i =
      ∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j • (X j - X i) := by
    have h1 : hopfieldUpdate β X ξ - X i =
        ∑ j : Fin M, hopfieldAttnWeights β X ξ j • (X j - X i) := by
      unfold hopfieldUpdate
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rw [h1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  rw [hdiff]
  calc ‖∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j • (X j - X i)‖
      ≤ ∑ j ∈ Finset.univ.erase i, ‖hopfieldAttnWeights β X ξ j • (X j - X i)‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j * ‖X j - X i‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hopfieldAttnWeights_pos hM β X ξ j).le]
    _ ≤ ∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j * (2 * R) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hopfieldAttnWeights_pos hM β X ξ j).le
        calc ‖X j - X i‖ ≤ ‖X j‖ + ‖X i‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hX j) (hX i)
          _ = 2 * R := by ring
    _ = (∑ j ∈ Finset.univ.erase i, hopfieldAttnWeights β X ξ j) * (2 * R) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ)) * (2 * R) :=
        mul_le_mul_of_nonneg_right (hopfield_off_target_mass_le hM hβ X i ξ hsep) (by linarith)
    _ = 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ) := by ring

/-- Local Lipschitz bound for `hopfieldUpdate β X` on `Metric.closedBall (X i) r` via 1D MVT
along the segment + exact softmax covariance/variance bound. -/
lemma hopfield_lipschitz_on_ball {M : ℕ} (hM : 0 < M) {β R Δ r : ℝ}
    (hβ : 0 < β) (hR : 0 ≤ R) (X : Fin M → E) (hX : ∀ j : Fin M, ‖X j‖ ≤ R)
    (i : Fin M) (hsep0 : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, X i⟫ - ⟪X j, X i⟫) :
    let Δ' : ℝ := Δ - 2 * R * r
    let L : ℝ := 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ')
    ∀ a ∈ Metric.closedBall (X i) r, ∀ b ∈ Metric.closedBall (X i) r,
      ‖hopfieldUpdate β X b - hopfieldUpdate β X a‖ ≤ L * ‖b - a‖ := by
  intro Δ' L a ha b hb
  set d := b - a
  set w := hopfieldUpdate β X b - hopfieldUpdate β X a
  set γ : ℝ → E := fun t => a + t • d
  set g : ℝ → ℝ := fun t => ⟪w, hopfieldUpdate β X (γ t)⟫
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  -- Exact scalar derivative of g(t) = N(t) / Z(t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g (β * ∑ j : Fin M, hopfieldAttnWeights β X (γ t) j *
        (⟪X j, d⟫ - ⟪hopfieldUpdate β X (γ t), d⟫) *
        (⟪X j, w⟫ - ⟪hopfieldUpdate β X (γ t), w⟫)) t := fun t _ => by
    have hscore : ∀ j : Fin M,
        HasDerivAt (fun s : ℝ => β * ⟪X j, γ s⟫) (β * ⟪X j, d⟫) t := fun j => by
      have hlin : (fun s : ℝ => β * ⟪X j, γ s⟫) =
          fun s => β * ⟪X j, a⟫ + (β * ⟪X j, d⟫) * s := by
        funext s; simp only [γ, inner_add_right, inner_smul_right]; ring
      rw [hlin]
      have h1 : HasDerivAt (fun s : ℝ => (β * ⟪X j, d⟫) * s) (β * ⟪X j, d⟫) t := by
        simpa using (hasDerivAt_id t).const_mul (β * ⟪X j, d⟫)
      exact h1.const_add (β * ⟪X j, a⟫)
    have hexp : ∀ j : Fin M,
        HasDerivAt (fun s : ℝ => Real.exp (β * ⟪X j, γ s⟫))
          (Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫)) t := fun j =>
      by simpa only [Function.comp_def] using (Real.hasDerivAt_exp (β * ⟪X j, γ t⟫)).comp t (hscore j)
    have hN : HasDerivAt (fun s : ℝ => ∑ j : Fin M, Real.exp (β * ⟪X j, γ s⟫) * ⟪w, X j⟫)
        (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫) * ⟪w, X j⟫) t :=
      HasDerivAt.fun_sum fun j _ => (hexp j).mul_const ⟪w, X j⟫
    have hZ : HasDerivAt (fun s : ℝ => hopfieldZ β X (γ s))
        (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫)) t := by
      unfold hopfieldZ
      exact HasDerivAt.fun_sum fun j _ => hexp j
    have hZ_ne : hopfieldZ β X (γ t) ≠ 0 := ne_of_gt (hopfieldZ_pos hM β X (γ t))
    have hg_eq : g = fun s : ℝ =>
        (∑ j : Fin M, Real.exp (β * ⟪X j, γ s⟫) * ⟪w, X j⟫) / hopfieldZ β X (γ s) := by
      funext s
      simp only [g, hopfieldUpdate, inner_sum, real_inner_smul_right, hopfieldAttnWeights,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hg_eq]
    refine (hN.div hZ hZ_ne).congr_deriv ?_
    set p : Fin M → ℝ := hopfieldAttnWeights β X (γ t)
    set Zt : ℝ := hopfieldZ β X (γ t)
    set μd : ℝ := ⟪hopfieldUpdate β X (γ t), d⟫
    set μw : ℝ := ⟪hopfieldUpdate β X (γ t), w⟫
    have hp_sum : ∑ j : Fin M, p j = 1 := hopfieldAttnWeights_sum hM β X (γ t)
    have hμd : ∑ j : Fin M, p j * ⟪X j, d⟫ = μd := by
      dsimp only [μd, hopfieldUpdate]; rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]
    have hμw : ∑ j : Fin M, p j * ⟪X j, w⟫ = μw := by
      dsimp only [μw, hopfieldUpdate]; rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]
    have hlhs : ((∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫) * ⟪w, X j⟫) * Zt -
        (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * ⟪w, X j⟫) *
          (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫))) / Zt ^ 2 =
        β * ((∑ j : Fin M, p j * (⟪X j, d⟫ * ⟪X j, w⟫)) - μw * μd) := by
      have h1 : (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫) * ⟪w, X j⟫) / Zt =
          β * ∑ j : Fin M, p j * (⟪X j, d⟫ * ⟪X j, w⟫) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [p, hopfieldAttnWeights]; rw [real_inner_comm w (X j)]; ring
      have h2 : (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * ⟪w, X j⟫) / Zt = μw := by
        rw [← hμw, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [p, hopfieldAttnWeights]; rw [real_inner_comm w (X j)]; ring
      have h3 : (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫)) / Zt = β * μd := by
        rw [← hμd, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [p, hopfieldAttnWeights]; ring
      calc ((∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫) * ⟪w, X j⟫) * Zt -
            (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * ⟪w, X j⟫) *
              (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫))) / Zt ^ 2
          = (∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫) * ⟪w, X j⟫) / Zt -
              ((∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * ⟪w, X j⟫) / Zt) *
              ((∑ j : Fin M, Real.exp (β * ⟪X j, γ t⟫) * (β * ⟪X j, d⟫)) / Zt) := by
            field_simp [hZ_ne]
        _ = β * ∑ j : Fin M, p j * (⟪X j, d⟫ * ⟪X j, w⟫) - μw * (β * μd) := by rw [h1, h2, h3]
        _ = β * ((∑ j : Fin M, p j * (⟪X j, d⟫ * ⟪X j, w⟫)) - μw * μd) := by ring
    have hrhs : ∑ j : Fin M, p j * (⟪X j, d⟫ - μd) * (⟪X j, w⟫ - μw) =
        (∑ j : Fin M, p j * (⟪X j, d⟫ * ⟪X j, w⟫)) - μw * μd := by
      have hexp' : ∀ j : Fin M, p j * (⟪X j, d⟫ - μd) * (⟪X j, w⟫ - μw) =
          p j * (⟪X j, d⟫ * ⟪X j, w⟫) - μw * (p j * ⟪X j, d⟫) -
            μd * (p j * ⟪X j, w⟫) + μd * μw * p j := fun j => by ring
      simp_rw [hexp', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hμd, hμw, hp_sum]
      ring
    rw [hlhs, hrhs]
  -- Derivative norm bound on [0, 1] via Cauchy–Schwarz & variance-le-second-moment around X i
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖β * ∑ j : Fin M, hopfieldAttnWeights β X (γ t) j *
        (⟪X j, d⟫ - ⟪hopfieldUpdate β X (γ t), d⟫) *
        (⟪X j, w⟫ - ⟪hopfieldUpdate β X (γ t), w⟫)‖ ≤ L * ‖w‖ * ‖d‖ := fun t ht => by
    have hmem : γ t ∈ Metric.closedBall (X i) r := by
      have hconv := (convex_closedBall (X i) r) ha hb
      have h1 : (1 - t) • a + t • b = γ t := by
        dsimp only [γ, d]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [← h1]
      exact hconv (by linarith [ht.2]) ht.1 (by ring)
    have hdist : ‖γ t - X i‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hmem
    have hsep_t : ∀ j : Fin M, j ≠ i → Δ' ≤ ⟪X i, γ t⟫ - ⟪X j, γ t⟫ := fun j hji => by
      have hsplit : ⟪X i, γ t⟫ - ⟪X j, γ t⟫ =
          (⟪X i, X i⟫ - ⟪X j, X i⟫) - ⟪X j - X i, γ t - X i⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      have hcs : ⟪X j - X i, γ t - X i⟫ ≤ 2 * R * r := by
        calc ⟪X j - X i, γ t - X i⟫ ≤ ‖X j - X i‖ * ‖γ t - X i‖ := real_inner_le_norm _ _
          _ ≤ (2 * R) * r := by
              refine mul_le_mul ?_ hdist (norm_nonneg _) (by linarith)
              calc ‖X j - X i‖ ≤ ‖X j‖ + ‖X i‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hX j) (hX i)
                _ = 2 * R := by ring
      have := hsep0 j hji
      dsimp only [Δ']; linarith
    set p : Fin M → ℝ := hopfieldAttnWeights β X (γ t)
    set ε : ℝ := ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ')
    have hmass : ∑ j ∈ Finset.univ.erase i, p j ≤ ε :=
      hopfield_off_target_mass_le hM hβ X i (γ t) hsep_t
    have hp_pos : ∀ j : Fin M, 0 < p j := fun j => hopfieldAttnWeights_pos hM β X (γ t) j
    have hp_sum : ∑ j : Fin M, p j = 1 := hopfieldAttnWeights_sum hM β X (γ t)
    have hvar : ∀ u : E,
        ∑ j : Fin M, p j * (⟪X j, u⟫ - ⟪hopfieldUpdate β X (γ t), u⟫) ^ 2 ≤
          4 * R ^ 2 * ε * ‖u‖ ^ 2 := fun u => by
      set μ := ⟪hopfieldUpdate β X (γ t), u⟫
      have hμ : ∑ j : Fin M, p j * ⟪X j, u⟫ = μ := by
        dsimp only [μ, hopfieldUpdate]; rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left]
      have hbias : ∑ j : Fin M, p j * (⟪X j, u⟫ - μ) ^ 2 ≤
          ∑ j : Fin M, p j * (⟪X j, u⟫ - ⟪X i, u⟫) ^ 2 := by
        have hid : ∑ j : Fin M, p j * (⟪X j, u⟫ - ⟪X i, u⟫) ^ 2 =
            ∑ j : Fin M, p j * (⟪X j, u⟫ - μ) ^ 2 + (μ - ⟪X i, u⟫) ^ 2 := by
          have h1 : ∀ j : Fin M, p j * (⟪X j, u⟫ - ⟪X i, u⟫) ^ 2 =
              p j * (⟪X j, u⟫ - μ) ^ 2 + 2 * (μ - ⟪X i, u⟫) * (p j * ⟪X j, u⟫) -
                2 * (μ - ⟪X i, u⟫) * μ * p j + (μ - ⟪X i, u⟫) ^ 2 * p j := fun j => by ring
          calc ∑ j : Fin M, p j * (⟪X j, u⟫ - ⟪X i, u⟫) ^ 2
              = ∑ j : Fin M, p j * (⟪X j, u⟫ - μ) ^ 2 +
                  2 * (μ - ⟪X i, u⟫) * (∑ j : Fin M, p j * ⟪X j, u⟫) -
                  2 * (μ - ⟪X i, u⟫) * μ * (∑ j : Fin M, p j) +
                  (μ - ⟪X i, u⟫) ^ 2 * (∑ j : Fin M, p j) := by
                simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
                rw [Finset.sum_add_distrib]
            _ = ∑ j : Fin M, p j * (⟪X j, u⟫ - μ) ^ 2 + (μ - ⟪X i, u⟫) ^ 2 := by
                rw [hμ, hp_sum]; ring
        nlinarith [sq_nonneg (μ - ⟪X i, u⟫)]
      calc ∑ j : Fin M, p j * (⟪X j, u⟫ - μ) ^ 2
          ≤ ∑ j : Fin M, p j * (⟪X j, u⟫ - ⟪X i, u⟫) ^ 2 := hbias
        _ = ∑ j ∈ Finset.univ.erase i, p j * ⟪X j - X i, u⟫ ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            simp [inner_sub_left]
        _ ≤ ∑ j ∈ Finset.univ.erase i, p j * (4 * R ^ 2 * ‖u‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hp_pos j).le
            have habs : |⟪X j - X i, u⟫| ≤ 2 * R * ‖u‖ := by
              calc |⟪X j - X i, u⟫| ≤ ‖X j - X i‖ * ‖u‖ := abs_real_inner_le_norm _ _
                _ ≤ (2 * R) * ‖u‖ := by
                    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
                    calc ‖X j - X i‖ ≤ ‖X j‖ + ‖X i‖ := norm_sub_le _ _
                      _ ≤ R + R := add_le_add (hX j) (hX i)
                      _ = 2 * R := by ring
            have hsq := sq_le_sq' (by linarith [abs_nonneg ⟪X j - X i, u⟫]) habs
            rw [sq_abs] at hsq
            linarith
        _ = (∑ j ∈ Finset.univ.erase i, p j) * (4 * R ^ 2 * ‖u‖ ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ε * (4 * R ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = 4 * R ^ 2 * ε * ‖u‖ ^ 2 := by ring
    -- Weighted Cauchy–Schwarz: (∑ p a b)² ≤ (∑ p a²)(∑ p b²)
    set ad : Fin M → ℝ := fun j => ⟪X j, d⟫ - ⟪hopfieldUpdate β X (γ t), d⟫
    set aw : Fin M → ℝ := fun j => ⟪X j, w⟫ - ⟪hopfieldUpdate β X (γ t), w⟫
    have hcs_sq : (∑ j : Fin M, p j * ad j * aw j) ^ 2 ≤
        (∑ j : Fin M, p j * ad j ^ 2) * (∑ j : Fin M, p j * aw j ^ 2) := by
      have hrewrite : ∑ j : Fin M, p j * ad j * aw j =
          ∑ j : Fin M, (Real.sqrt (p j) * ad j) * (Real.sqrt (p j) * aw j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt (hp_pos j).le
        calc p j * ad j * aw j = (Real.sqrt (p j) * Real.sqrt (p j)) * (ad j * aw j) := by rw [hsq]; ring
          _ = (Real.sqrt (p j) * ad j) * (Real.sqrt (p j) * aw j) := by ring
      rw [hrewrite]
      calc (∑ j : Fin M, (Real.sqrt (p j) * ad j) * (Real.sqrt (p j) * aw j)) ^ 2
          ≤ (∑ j : Fin M, (Real.sqrt (p j) * ad j) ^ 2) *
              (∑ j : Fin M, (Real.sqrt (p j) * aw j) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = (∑ j : Fin M, p j * ad j ^ 2) * (∑ j : Fin M, p j * aw j ^ 2) := by
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by
              rw [mul_pow, Real.sq_sqrt (hp_pos j).le]
    have hprod_le : (∑ j : Fin M, p j * ad j * aw j) ^ 2 ≤
        (4 * R ^ 2 * ε * ‖w‖ * ‖d‖) ^ 2 := by
      calc (∑ j : Fin M, p j * ad j * aw j) ^ 2
          ≤ (∑ j : Fin M, p j * ad j ^ 2) * (∑ j : Fin M, p j * aw j ^ 2) := hcs_sq
        _ ≤ (4 * R ^ 2 * ε * ‖d‖ ^ 2) * (4 * R ^ 2 * ε * ‖w‖ ^ 2) :=
            mul_le_mul (hvar d) (hvar w)
              (Finset.sum_nonneg fun j _ => mul_nonneg (hp_pos j).le (sq_nonneg _))
              (by positivity)
        _ = (4 * R ^ 2 * ε * ‖w‖ * ‖d‖) ^ 2 := by ring
    have habs_cov : |∑ j : Fin M, p j * ad j * aw j| ≤ 4 * R ^ 2 * ε * ‖w‖ * ‖d‖ := by
      have hrhs_nn : 0 ≤ 4 * R ^ 2 * ε * ‖w‖ * ‖d‖ := by positivity
      exact (sq_le_sq₀ (abs_nonneg _) hrhs_nn).mp (by rwa [sq_abs])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβ]
    calc β * |∑ j : Fin M, p j * ad j * aw j|
        ≤ β * (4 * R ^ 2 * ε * ‖w‖ * ‖d‖) := mul_le_mul_of_nonneg_left habs_cov hβ.le
      _ = L * ‖w‖ * ‖d‖ := by dsimp only [L, ε]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => β * ∑ j : Fin M, hopfieldAttnWeights β X (γ t) j *
      (⟪X j, d⟫ - ⟪hopfieldUpdate β X (γ t), d⟫) *
      (⟪X j, w⟫ - ⟪hopfieldUpdate β X (γ t), w⟫))
    (s := Set.Icc 0 1) (x := 0) (y := 1) (C := L * ‖w‖ * ‖d‖)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg10 : g 1 - g 0 = ‖w‖ ^ 2 := by
    simp only [g, γ, one_smul, zero_smul, add_zero, d, add_sub_cancel]
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq w
  rw [hg10, Real.norm_of_nonneg (sq_nonneg _), show (1 : ℝ) - 0 = 1 by norm_num,
    Real.norm_eq_abs, abs_one, mul_one] at hmvt
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    nlinarith

/-- Elementary Hoeffding MGF bound without hyperbolic imports: `(e^t + e^{-t})/2 ≤ e^{t²/2}`. -/
lemma avg_exp_neg_exp_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → (Real.exp s + Real.exp (-s)) / 2 ≤ Real.exp (s ^ 2 / 2) := by
    intro s hs
    set g : ℝ → ℝ := fun x => (Real.exp x - Real.exp (-x)) - x * (Real.exp x + Real.exp (-x))
    have hg_d : ∀ x : ℝ, HasDerivAt g (-x * (Real.exp x - Real.exp (-x))) x := fun x => by
      have h1 := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have h3 : HasDerivAt (fun y : ℝ => y * (Real.exp y + Real.exp (-y)))
          (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x + -Real.exp (-x))) x :=
        (hasDerivAt_id x).mul (h1.add h2)
      exact ((h1.sub h2).sub h3).congr_deriv (by ring)
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hg_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hg_d x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      have he : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have hg0 : g 0 = 0 := by simp [g]
    have hg_le : ∀ x : ℝ, 0 ≤ x → g x ≤ 0 := fun x hx => by
      rw [← hg0]; exact hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    set f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
    have hf_d : ∀ x : ℝ, HasDerivAt f ((1 / 2) * Real.exp (-(x ^ 2 / 2)) * g x) x := fun x => by
      have hq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x :=
        (((hasDerivAt_pow 2 x).div_const 2).neg).congr_deriv (by ring)
      have he : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) (Real.exp (-(x ^ 2 / 2)) * (-x)) x :=
        by simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(x ^ 2 / 2))).comp x hq
      have h1 := Real.hasDerivAt_exp x
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
          ((Real.exp x + -Real.exp (-x)) / 2) x := (h1.add h2).div_const 2
      refine (he.mul hc).congr_deriv ?_
      dsimp only [g]; ring
    have hf_anti : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hf_d x).continuousAt.continuousWithinAt)
        (fun x _ => (hf_d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hf_d x).deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      have hgx := hg_le x hx0
      have hpos : 0 < Real.exp (-(x ^ 2 / 2)) := Real.exp_pos _
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hgx
    have hf0 : f 0 = 1 := by simp [f]
    have hfs : f s ≤ 1 := by
      rw [← hf0]; exact hf_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have hmul := mul_le_mul_of_nonneg_left hfs (Real.exp_pos (s ^ 2 / 2)).le
    have hcancel : Real.exp (s ^ 2 / 2) * f s = (Real.exp s + Real.exp (-s)) / 2 := by
      dsimp only [f]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have h := hnonneg (-t) (by linarith)
    simpa only [neg_neg, neg_sq, add_comm] using h

/-- Sign function `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def signBool (b : Bool) : ℝ := if b then 1 else -1

lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by cases b <;> norm_num [signBool]

/-- Normalized hypercube vector `(1 / √d) • signBool(b) ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cubeUnitVec {d : ℕ} (b : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k => (Real.sqrt d)⁻¹ * signBool (b k)

/-- **Exponential spherical packing on `{-1, +1}^d`**:
for ALL `d ≥ 1`, `0 < ρ < 1`, and `M : ℕ` with `((M - 1 : ℕ) : ℝ) < exp(d ρ² / 2)`,
there exist `M` unit vectors in `EuclideanSpace ℝ (Fin d)` with pairwise inner product `≤ ρ`
(separation `Δ = 1 - ρ`). -/
theorem hypercube_exponential_packing {d M : ℕ} (hd : 0 < d) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hcap : ((M - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2)) :
    ∃ X : Fin M → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin M, ‖X i‖ = 1) ∧
      (∀ i j : Fin M, i ≠ j → ⟪X i, X j⟫ ≤ ρ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- Step 1: exact moment generating sum over Fin d → Bool
  have hmgf : ∀ t : ℝ, ∑ b : Fin d → Bool, Real.exp (t * ∑ k : Fin d, signBool (b k)) =
      (Real.exp t + Real.exp (-t)) ^ d := fun t => by
    have hprod : ∑ b : Fin d → Bool, ∏ k : Fin d, Real.exp (t * signBool (b k)) =
        ∏ _k : Fin d, ∑ s : Bool, Real.exp (t * signBool s) :=
      (Fintype.prod_sum fun _k s => Real.exp (t * signBool s)).symm
    have hlhs : ∑ b : Fin d → Bool, Real.exp (t * ∑ k : Fin d, signBool (b k)) =
        ∑ b : Fin d → Bool, ∏ k : Fin d, Real.exp (t * signBool (b k)) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hlhs, hprod]
    simp [signBool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Step 2: Chernoff cap-size bound #{b : ∑_k s₀_k s_k > ρ d} ≤ 2^d * exp(-d ρ² / 2)
  have hcap_card : ∀ a : Fin d → Bool,
      ((Finset.univ.filter fun b : Fin d → Bool =>
        ρ * (d : ℝ) < ∑ k : Fin d, signBool (a k) * signBool (b k)).card : ℝ) ≤
        (2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ρ ^ 2 / 2)) := fun a => by
    let φ : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun b k => Bool.xor (a k) (Bool.not (b k))
        invFun := fun b k => Bool.not (Bool.xor (a k) (b k))
        left_inv := fun b => by funext k; dsimp only; cases a k <;> cases b k <;> decide
        right_inv := fun b => by funext k; dsimp only; cases a k <;> cases b k <;> decide }
    have hsign_φ : ∀ b k, signBool (φ b k) = signBool (a k) * signBool (b k) := fun b k => by
      change signBool (Bool.xor (a k) (Bool.not (b k))) = signBool (a k) * signBool (b k)
      cases a k <;> cases b k <;> norm_num [signBool]
    set bad := Finset.univ.filter fun b : Fin d → Bool =>
      ρ * (d : ℝ) < ∑ k : Fin d, signBool (a k) * signBool (b k)
    have hmarkov : (bad.card : ℝ) * Real.exp (ρ * (ρ * (d : ℝ))) ≤
        ∑ b : Fin d → Bool, Real.exp (ρ * ∑ k : Fin d, signBool (a k) * signBool (b k)) := by
      calc (bad.card : ℝ) * Real.exp (ρ * (ρ * (d : ℝ)))
          = ∑ _b ∈ bad, Real.exp (ρ * (ρ * (d : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ b ∈ bad, Real.exp (ρ * ∑ k : Fin d, signBool (a k) * signBool (b k)) := by
            refine Finset.sum_le_sum fun b hb => Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hb).2.le hρ0.le
        _ ≤ ∑ b : Fin d → Bool, Real.exp (ρ * ∑ k : Fin d, signBool (a k) * signBool (b k)) :=
            Finset.sum_le_univ_sum_of_nonneg fun b => (Real.exp_pos _).le
    have hsum_eq : ∑ b : Fin d → Bool,
        Real.exp (ρ * ∑ k : Fin d, signBool (a k) * signBool (b k)) =
        (Real.exp ρ + Real.exp (-ρ)) ^ d := by
      have hre : ∑ b : Fin d → Bool,
          Real.exp (ρ * ∑ k : Fin d, signBool (a k) * signBool (b k)) =
          ∑ b : Fin d → Bool, Real.exp (ρ * ∑ k : Fin d, signBool (φ b k)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 2; exact Finset.sum_congr rfl fun k _ => (hsign_φ b k).symm
      rw [hre, Equiv.sum_comp φ (fun c => Real.exp (ρ * ∑ k : Fin d, signBool (c k))), hmgf ρ]
    have hhoeff : (Real.exp ρ + Real.exp (-ρ)) ^ d ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) * ρ ^ 2 / 2) := by
      have h1 : Real.exp ρ + Real.exp (-ρ) ≤ 2 * Real.exp (ρ ^ 2 / 2) := by
        linarith [avg_exp_neg_exp_le_exp_half_sq ρ]
      calc (Real.exp ρ + Real.exp (-ρ)) ^ d
          ≤ (2 * Real.exp (ρ ^ 2 / 2)) ^ d :=
            pow_le_pow_left₀ (by positivity) h1 d
        _ = (2 : ℝ) ^ d * (Real.exp (ρ ^ 2 / 2)) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * (ρ ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
        _ = (2 : ℝ) ^ d * Real.exp ((d : ℝ) * ρ ^ 2 / 2) := by congr 2; ring
    have hle : (bad.card : ℝ) * Real.exp (ρ * (ρ * (d : ℝ))) ≤
        (2 : ℝ) ^ d * Real.exp ((d : ℝ) * ρ ^ 2 / 2) := by
      linarith [hmarkov, hsum_eq, hhoeff]
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(ρ * (ρ * (d : ℝ))))).le
    have hl : (bad.card : ℝ) * Real.exp (ρ * (ρ * (d : ℝ))) *
        Real.exp (-(ρ * (ρ * (d : ℝ)))) = (bad.card : ℝ) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hr : (2 : ℝ) ^ d * Real.exp ((d : ℝ) * ρ ^ 2 / 2) *
        Real.exp (-(ρ * (ρ * (d : ℝ)))) =
        (2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ρ ^ 2 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  -- Step 3: greedy packing of M codewords in Fin d → Bool
  have hgreedy : ∀ m : ℕ, m ≤ M →
      ∃ C : Fin m → (Fin d → Bool),
        ∀ i j : Fin m, i ≠ j → ∑ k : Fin d, signBool (C i k) * signBool (C j k) ≤ ρ * (d : ℝ) := by
    intro m hm
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ r ih =>
      obtain ⟨C, hC⟩ := ih (Nat.le_of_succ_le hm)
      set badOf : Fin r → Finset (Fin d → Bool) := fun i =>
        Finset.univ.filter fun b => ρ * (d : ℝ) < ∑ k : Fin d, signBool (C i k) * signBool (b k)
      set covered : Finset (Fin d → Bool) := Finset.univ.biUnion badOf
      have hcov_card : (covered.card : ℝ) < ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) := by
        have huniv : ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) = (2 : ℝ) ^ d := by
          simp [Fintype.card_bool, Fintype.card_fin]
        have hr_lt : (r : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2) := by
          have hrm : r ≤ M - 1 := by omega
          exact lt_of_le_of_lt (Nat.cast_le.mpr hrm) hcap
        have hbi : (covered.card : ℝ) ≤ ∑ i : Fin r, ((badOf i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        calc (covered.card : ℝ)
            ≤ ∑ i : Fin r, ((badOf i).card : ℝ) := hbi
          _ ≤ ∑ _i : Fin r, (2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ρ ^ 2 / 2)) :=
              Finset.sum_le_sum fun i _ => hcap_card (C i)
          _ = (r : ℝ) * ((2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ρ ^ 2 / 2))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ < Real.exp ((d : ℝ) * ρ ^ 2 / 2) *
                ((2 : ℝ) ^ d * Real.exp (-((d : ℝ) * ρ ^ 2 / 2))) := by
              refine mul_lt_mul_of_pos_right hr_lt (by positivity)
          _ = (2 : ℝ) ^ d := by
              rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ = ((Finset.univ : Finset (Fin d → Bool)).card : ℝ) := huniv.symm
      have hcov_nat : covered.card < (Finset.univ : Finset (Fin d → Bool)).card := by
        exact_mod_cast hcov_card
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcov_nat
      have hb_ok : ∀ i : Fin r, ∑ k : Fin d, signBool (C i k) * signBool (b k) ≤ ρ * (d : ℝ) := by
        intro i
        by_contra hlt
        push_neg at hlt
        exact hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩⟩)
      refine ⟨Fin.snoc C b, fun i j => ?_⟩
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun hij => absurd rfl hij) (fun j' _ => ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        simpa only [mul_comm] using hb_ok j'
      · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact hb_ok i'
        · simp only [Fin.snoc_castSucc]
          exact hC i' j' (fun heq => hij' (by rw [heq]))
  obtain ⟨C, hC⟩ := hgreedy M le_rfl
  refine ⟨fun i => cubeUnitVec (C i), fun i => ?_, fun i j hij => ?_⟩
  · have hsq : ‖cubeUnitVec (C i)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : ∀ k : Fin d, ‖(cubeUnitVec (C i)) k‖ ^ 2 = (d : ℝ)⁻¹ := fun k => by
        change ‖(Real.sqrt d)⁻¹ * signBool (C i k)‖ ^ 2 = (d : ℝ)⁻¹
        rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le, signBool_sq, mul_one]
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ (ne_of_gt hd_pos)
    nlinarith [norm_nonneg (cubeUnitVec (C i))]
  · have hin : ⟪cubeUnitVec (C i), cubeUnitVec (C j)⟫ =
        (d : ℝ)⁻¹ * ∑ k : Fin d, signBool (C i k) * signBool (C j k) := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((Real.sqrt d)⁻¹ * signBool (C j k)) * ((Real.sqrt d)⁻¹ * signBool (C i k)) =
        (d : ℝ)⁻¹ * (signBool (C i k) * signBool (C j k))
      have hs : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hd_pos.le]
      calc ((Real.sqrt d)⁻¹ * signBool (C j k)) * ((Real.sqrt d)⁻¹ * signBool (C i k))
          = ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹) * (signBool (C i k) * signBool (C j k)) := by ring
        _ = (d : ℝ)⁻¹ * (signBool (C i k) * signBool (C j k)) := by rw [hs]
    rw [hin]
    calc (d : ℝ)⁻¹ * ∑ k : Fin d, signBool (C i k) * signBool (C j k)
        ≤ (d : ℝ)⁻¹ * (ρ * (d : ℝ)) := mul_le_mul_of_nonneg_left (hC i j hij) (inv_pos.mpr hd_pos).le
      _ = ρ := by field_simp [ne_of_gt hd_pos]

/-- **A46 Theorem 2 (Metastable Contraction, Banach Retrieval & Exponential-vs-Linear Capacity)**:
1. Under separation `Δ` at `X i` (`∀ j ≠ i, Δ ≤ ⟪X i, X i⟫ - ⟪X j, X i⟫`) on `closedBall (X i) r`
   in any complete real inner product space `E`, if the self-map and contraction thresholds hold
   (`2 R (M - 1) exp(-β Δ') ≤ r` and `L = 4 β R² (M - 1) exp(-β Δ') < 1` with `Δ' = Δ - 2 R r`),
   then `T = hopfieldUpdate β X` has a **UNIQUE metastable fixed point `ξ* ∈ closedBall (X i) r`**
   (hence `∇E(ξ*) = 0`), geometric convergence `‖T^[t] ξ₀ - ξ*‖ ≤ L^t ‖ξ₀ - ξ*‖`, AND
   exponentially small retrieval error `‖ξ* - X i‖ ≤ 2 R (M - 1) exp(-β Δ')`!
2. **Exponential vs. linear capacity separation**: for all `d ≥ 1` and `0 < ρ < 1`, any `M` with
   `M - 1 < exp(d ρ² / 2)` admits `M` unit vectors in `EuclideanSpace ℝ (Fin d)` with separation
   `Δ = 1 - ρ`, whereas any pairwise orthogonal nonzero family in `EuclideanSpace ℝ (Fin d)`
   satisfies `M ≤ d`! -/
theorem hopfield_metastable_contraction_and_capacity [CompleteSpace E] {M : ℕ} (hM : 0 < M)
    {β R Δ r : ℝ} (hβ : 0 < β) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (X : Fin M → E) (hX : ∀ j : Fin M, ‖X j‖ ≤ R) (i : Fin M)
    (hsep0 : ∀ j : Fin M, j ≠ i → Δ ≤ ⟪X i, X i⟫ - ⟪X j, X i⟫)
    (hself : 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) ≤ r)
    (hcontr : 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * (Δ - 2 * R * r)) < 1) :
    let Δ' : ℝ := Δ - 2 * R * r
    let L : ℝ := 4 * β * R ^ 2 * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ')
    (∃! ξ_star : E, ξ_star ∈ Metric.closedBall (X i) r ∧ hopfieldUpdate β X ξ_star = ξ_star) ∧
    (∀ ξ_star ∈ Metric.closedBall (X i) r, hopfieldUpdate β X ξ_star = ξ_star →
      ‖ξ_star - X i‖ ≤ 2 * R * ((M - 1 : ℕ) : ℝ) * Real.exp (-β * Δ') ∧
      ∀ ξ₀ ∈ Metric.closedBall (X i) r, ∀ t : ℕ,
        ‖(hopfieldUpdate β X)^[t] ξ₀ - ξ_star‖ ≤ L ^ t * ‖ξ₀ - ξ_star‖) ∧
    (∀ {d K : ℕ}, 0 < d → ∀ {ρ : ℝ}, 0 < ρ →
      ((K - 1 : ℕ) : ℝ) < Real.exp ((d : ℝ) * ρ ^ 2 / 2) →
      ∃ Y : Fin K → EuclideanSpace ℝ (Fin d),
        (∀ a, ‖Y a‖ = 1) ∧ (∀ a b, a ≠ b → 1 - ρ ≤ ⟪Y a, Y a⟫ - ⟪Y b, Y a⟫)) ∧
    (∀ {d K : ℕ} (Y : Fin K → EuclideanSpace ℝ (Fin d)),
      (∀ a, Y a ≠ 0) → (∀ a b, a ≠ b → ⟪Y a, Y b⟫ = 0) → K ≤ d) := by
  intro Δ' L
  set T : E → E := hopfieldUpdate β X
  set B : Set E := Metric.closedBall (X i) r
  have hL_nn : 0 ≤ L := by dsimp only [L]; positivity
  have hmaps : ∀ ξ ∈ B, T ξ ∈ B := fun ξ hξ => by
    have hdist : ‖ξ - X i‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_eq_norm] using hξ
    have hsep : ∀ j : Fin M, j ≠ i → Δ' ≤ ⟪X i, ξ⟫ - ⟪X j, ξ⟫ := fun j hji => by
      have hsplit : ⟪X i, ξ⟫ - ⟪X j, ξ⟫ =
          (⟪X i, X i⟫ - ⟪X j, X i⟫) - ⟪X j - X i, ξ - X i⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      have hcs : ⟪X j - X i, ξ - X i⟫ ≤ 2 * R * r := by
        calc ⟪X j - X i, ξ - X i⟫ ≤ ‖X j - X i‖ * ‖ξ - X i‖ := real_inner_le_norm _ _
          _ ≤ (2 * R) * r := by
              refine mul_le_mul ?_ hdist (norm_nonneg _) (by linarith)
              calc ‖X j - X i‖ ≤ ‖X j‖ + ‖X i‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hX j) (hX i)
                _ = 2 * R := by ring
      dsimp only [Δ']; linarith [hsep0 j hji]
    have herr := hopfield_retrieval_error_le hM hβ hR X hX i ξ hsep
    simpa only [B, Metric.mem_closedBall, dist_eq_norm] using herr.trans hself
  have hlip : ∀ a ∈ B, ∀ b ∈ B, ‖T b - T a‖ ≤ L * ‖b - a‖ :=
    hopfield_lipschitz_on_ball hM hβ hR X hX i hsep0
  have hconv_seq : ∀ ξ_star ∈ B, T ξ_star = ξ_star → ∀ ξ₀ ∈ B, ∀ t : ℕ,
      ‖T^[t] ξ₀ - ξ_star‖ ≤ L ^ t * ‖ξ₀ - ξ_star‖ := by
    intro ξ_star hxs hfix ξ₀ h0 t
    induction t with
    | zero => simp
    | succ k ih =>
      have hmem_k : T^[k] ξ₀ ∈ B := by
        clear ih
        induction k with
        | zero => exact h0
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hmaps _ ihm
      calc ‖T^[k + 1] ξ₀ - ξ_star‖
          = ‖T (T^[k] ξ₀) - T ξ_star‖ := by rw [Function.iterate_succ_apply', hfix]
        _ ≤ L * ‖T^[k] ξ₀ - ξ_star‖ := hlip ξ_star hxs (T^[k] ξ₀) hmem_k
        _ ≤ L * (L ^ k * ‖ξ₀ - ξ_star‖) := mul_le_mul_of_nonneg_left ih hL_nn
        _ = L ^ (k + 1) * ‖ξ₀ - ξ_star‖ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Existence & uniqueness of metastable fixed point via Picard iteration
    let u : ℕ → E := fun t => T^[t] (X i)
    have hu_mem : ∀ t : ℕ, u t ∈ B := fun t => by
      induction t with
      | zero => simp [u, B, Metric.mem_closedBall, hr]
      | succ k ih =>
        dsimp only [u]
        rw [Function.iterate_succ_apply']
        exact hmaps _ ih
    have hu_step : ∀ t : ℕ, dist (u t) (u (t + 1)) ≤ L ^ t * ‖u 0 - u 1‖ := fun t => by
      rw [dist_eq_norm]
      induction t with
      | zero => simp
      | succ k ih =>
        calc ‖u (k + 1) - u (k + 2)‖
            = ‖T (u k) - T (u (k + 1))‖ := by
              simp only [u, Function.iterate_succ_apply']
          _ ≤ L * ‖u (k + 1) - u k‖ := by
              have h := hlip (u (k + 1)) (hu_mem (k + 1)) (u k) (hu_mem k)
              simpa only [norm_sub_rev] using h
          _ = L * ‖u k - u (k + 1)‖ := by rw [norm_sub_rev]
          _ ≤ L * (L ^ k * ‖u 0 - u 1‖) := mul_le_mul_of_nonneg_left ih hL_nn
          _ = L ^ (k + 1) * ‖u 0 - u 1‖ := by ring
    have hcauchy : CauchySeq u :=
      cauchySeq_of_le_geometric L ‖u 0 - u 1‖ hcontr fun t => by rw [mul_comm]; exact hu_step t
    obtain ⟨ξ_star, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hmem_star : ξ_star ∈ B := Metric.isClosed_closedBall.mem_of_tendsto hlim
      (Filter.Eventually.of_forall hu_mem)
    have hfix_star : T ξ_star = ξ_star := by
      have hT_lim : Filter.Tendsto (fun t => T (u t)) Filter.atTop (nhds (T ξ_star)) := by
        refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine ⟨N, fun t ht => ?_⟩
        rw [dist_eq_norm]
        have h1 := hlip ξ_star hmem_star (u t) (hu_mem t)
        have h2 : ‖u t - ξ_star‖ < ε := by simpa only [dist_eq_norm] using hN t ht
        calc ‖T (u t) - T ξ_star‖ ≤ L * ‖u t - ξ_star‖ := h1
          _ ≤ 1 * ‖u t - ξ_star‖ := mul_le_mul_of_nonneg_right hcontr.le (norm_nonneg _)
          _ = ‖u t - ξ_star‖ := one_mul _
          _ < ε := h2
      have hshift : Filter.Tendsto (fun t => u (t + 1)) Filter.atTop (nhds ξ_star) :=
        hlim.comp (Filter.tendsto_add_atTop_nat 1)
      have heq_fn : (fun t => T (u t)) = (fun t => u (t + 1)) := by
        funext t; dsimp only [u]; rw [Function.iterate_succ_apply']
      rw [heq_fn] at hT_lim
      exact tendsto_nhds_unique hT_lim hshift
    refine ⟨ξ_star, ⟨hmem_star, hfix_star⟩, fun y ⟨hy_mem, hy_fix⟩ => ?_⟩
    have hle : ‖y - ξ_star‖ ≤ L * ‖y - ξ_star‖ := by
      calc ‖y - ξ_star‖ = ‖T y - T ξ_star‖ := by rw [hy_fix, hfix_star]
        _ ≤ L * ‖y - ξ_star‖ := hlip ξ_star hmem_star y hy_mem
    have h0 : ‖y - ξ_star‖ = 0 := by nlinarith [norm_nonneg (y - ξ_star)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro ξ_star hxs hfix
    refine ⟨?_, hconv_seq ξ_star hxs hfix⟩
    have hdist : ‖ξ_star - X i‖ ≤ r := by
      simpa only [B, Metric.mem_closedBall, dist_eq_norm] using hxs
    have hsep : ∀ j : Fin M, j ≠ i → Δ' ≤ ⟪X i, ξ_star⟫ - ⟪X j, ξ_star⟫ := fun j hji => by
      have hsplit : ⟪X i, ξ_star⟫ - ⟪X j, ξ_star⟫ =
          (⟪X i, X i⟫ - ⟪X j, X i⟫) - ⟪X j - X i, ξ_star - X i⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      have hcs : ⟪X j - X i, ξ_star - X i⟫ ≤ 2 * R * r := by
        calc ⟪X j - X i, ξ_star - X i⟫ ≤ ‖X j - X i‖ * ‖ξ_star - X i‖ := real_inner_le_norm _ _
          _ ≤ (2 * R) * r := by
              refine mul_le_mul ?_ hdist (norm_nonneg _) (by linarith)
              calc ‖X j - X i‖ ≤ ‖X j‖ + ‖X i‖ := norm_sub_le _ _
                _ ≤ R + R := add_le_add (hX j) (hX i)
                _ = 2 * R := by ring
      dsimp only [Δ']; linarith [hsep0 j hji]
    rw [← hfix]
    exact hopfield_retrieval_error_le hM hβ hR X hX i ξ_star hsep
  · intro d K hd ρ hρ0 hcap
    obtain ⟨Y, hnorm, hip⟩ := hypercube_exponential_packing hd hρ0 hcap
    refine ⟨Y, hnorm, fun a b hab => ?_⟩
    have hself_in : ⟪Y a, Y a⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hnorm a, one_pow]
    have hba : ⟪Y b, Y a⟫ ≤ ρ := by rw [real_inner_comm]; exact hip a b hab
    linarith
  · intro d K Y hne horth
    have hli : LinearIndependent ℝ Y := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have h0 : ⟪Y a, ∑ b : Fin K, c b • Y b⟫ = 0 := by rw [hc, inner_zero_right]
      rw [inner_sum] at h0
      have hsingle : ∑ b : Fin K, ⟪Y a, c b • Y b⟫ = c a * ‖Y a‖ ^ 2 := by
        rw [Finset.sum_eq_single a]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq]
        · intro b _ hba; rw [inner_smul_right, horth a b (Ne.symm hba), mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hsingle] at h0
      have hns : ‖Y a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne a))
      exact (mul_eq_zero.mp h0).resolve_right hns
    have hle := hli.fintype_card_le_finrank
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hle

end ModernHopfield

/-! ### 3. Classical Discrete Binary Hopfield Lyapunov Descent, Spurious States & Hebbian Storage -/

/-- Binary spin state predicate `s ∈ {-1, +1}^n`. -/
def isBinaryState {n : ℕ} (s : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, s i = 1 ∨ s i = -1

/-- Classical Hopfield energy `E(s) = -(1/2) ∑_i ∑_j s_i W_{ij} s_j`. -/
noncomputable def classicalHopfieldEnergy {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) : ℝ :=
  -(1 / 2) * ∑ i : Fin n, ∑ j : Fin n, s i * W i j * s j

/-- Local field `h_i(s) = ∑_j W_{ij} s_j`. -/
def localField {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j * s j

/-- Zero-diagonal Hebbian outer-product weights `W_{ij} = (1/n) ∑_μ ξ^μ_i ξ^μ_j` (`i ≠ j`). -/
noncomputable def hebbianWeights {n p : ℕ} (ξ : Fin p → (Fin n → ℝ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else (n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j

/-- Exact single-bit flip energy identity:
`E(flip s k) - E(s) = 2 * s k * localField W s k`. -/
lemma classical_hopfield_flip_diff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW_sym : ∀ i j : Fin n, W i j = W j i) (hW_diag : ∀ i : Fin n, W i i = 0)
    (s : Fin n → ℝ) (k : Fin n) :
    classicalHopfieldEnergy W (Function.update s k (-s k)) -
      classicalHopfieldEnergy W s = 2 * s k * localField W s k := by
  set s' := Function.update s k (-s k)
  have hsplit : ∀ t : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, t i * W i j * t j =
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, t i * W i j * t j) +
          2 * t k * localField W t k := fun t => by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, t i * W i j * t j =
        (∑ j : Fin n, t k * W k j * t j) +
          ∑ i ∈ Finset.univ.erase k, ∑ j : Fin n, t i * W i j * t j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    have h2 : ∑ i ∈ Finset.univ.erase k, ∑ j : Fin n, t i * W i j * t j =
        (∑ i ∈ Finset.univ.erase k, t i * W i k * t k) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, t i * W i j * t j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)).symm
    have hrow : ∑ j : Fin n, t k * W k j * t j = t k * localField W t k := by
      unfold localField; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hcol : ∑ i ∈ Finset.univ.erase k, t i * W i k * t k = t k * localField W t k := by
      have hadd : ∑ i ∈ Finset.univ.erase k, t i * W i k * t k =
          ∑ i : Fin n, t i * W i k * t k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), hW_diag k]; ring
      rw [hadd]
      unfold localField; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsym : W i k = W k i := hW_sym i k
      rw [hsym]; ring
    linarith
  have hrest : ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, s' i * W i j * s' j =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, s i * W i j * s j := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp only [s', Function.update_of_ne hik, Function.update_of_ne hjk]
  have hfield : localField W s' k = localField W s k := by
    unfold localField
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp [hW_diag j]
    · simp [s', Function.update_of_ne hjk]
  have hsk' : s' k = -s k := Function.update_self k (-s k) s
  unfold classicalHopfieldEnergy
  rw [hsplit s', hsplit s, hrest, hfield, hsk']
  ring

/-- **A46 Theorem 3 (Classical Binary Hopfield Lyapunov Descent, Spurious States & Hebbian Storage)**:
For any symmetric zero-diagonal `W : Matrix (Fin n) (Fin n) ℝ`:
1. Exact flip energy change `E(flip s k) - E(s) = 2 s_k h_k(s)` (strict descent when `s_k h_k(s) < 0`).
2. Finite termination: from any binary state `s ∈ {-1, +1}^n`, there exists a binary local minimum
   `s* ∈ {-1, +1}^n` (`∀ i, 0 ≤ s* i * h_i(s*)`) with `E(s*) ≤ E(s)`.
3. Antipodal spurious symmetry: `E(-s) = E(s)` and `s` is a local minimum iff `-s` is.
4. Exact Hebbian orthogonal storage: for `p` pairwise orthogonal binary patterns `ξ : Fin p → Fin n → ℝ`
   (`0 < n`), `hebbianWeights ξ` is symmetric, zero-diagonal, and satisfies
   `localField (hebbianWeights ξ) (ξ ν) i = ((n - p : ℝ) / n) * ξ ν i` — strict stability for `p < n`
   and exact zero-field self-suppression at `p = n`! -/
theorem classical_hopfield_lyapunov_and_spurious_states {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hW_sym : ∀ i j : Fin n, W i j = W j i) (hW_diag : ∀ i : Fin n, W i i = 0) :
    (∀ (s : Fin n → ℝ) (k : Fin n),
      classicalHopfieldEnergy W (Function.update s k (-s k)) -
        classicalHopfieldEnergy W s = 2 * s k * localField W s k) ∧
    (∀ s : Fin n → ℝ, isBinaryState s →
      ∃ s_star : Fin n → ℝ, isBinaryState s_star ∧
        classicalHopfieldEnergy W s_star ≤ classicalHopfieldEnergy W s ∧
        ∀ i : Fin n, 0 ≤ s_star i * localField W s_star i) ∧
    (∀ s : Fin n → ℝ,
      classicalHopfieldEnergy W (-s) = classicalHopfieldEnergy W s ∧
      ((∀ i : Fin n, 0 ≤ s i * localField W s i) ↔
        (∀ i : Fin n, 0 ≤ (-s) i * localField W (-s) i))) ∧
    (∀ {p : ℕ} (ξ : Fin p → (Fin n → ℝ)), 0 < n →
      (∀ μ i, ξ μ i ^ 2 = 1) →
      (∀ μ ν, μ ≠ ν → ∑ j : Fin n, ξ μ j * ξ ν j = 0) →
      (∀ i j : Fin n, hebbianWeights ξ i j = hebbianWeights ξ j i) ∧
      (∀ i : Fin n, hebbianWeights ξ i i = 0) ∧
      (∀ (ν : Fin p) (i : Fin n),
        localField (hebbianWeights ξ) (ξ ν) i = (((n : ℝ) - (p : ℝ)) / (n : ℝ)) * ξ ν i)) := by
  refine ⟨classical_hopfield_flip_diff W hW_sym hW_diag, ?_, ?_, ?_⟩
  · -- Finite termination by strong induction on strictly lower-energy binary states
    classical
    let toVec : (Fin n → Bool) → (Fin n → ℝ) := fun b i => signBool (b i)
    let lowerCount : (Fin n → ℝ) → ℕ := fun s =>
      (Finset.univ.filter fun b : Fin n → Bool =>
        classicalHopfieldEnergy W (toVec b) < classicalHopfieldEnergy W s).card
    have haux : ∀ m : ℕ, ∀ s : Fin n → ℝ, isBinaryState s → lowerCount s ≤ m →
        ∃ s_star : Fin n → ℝ, isBinaryState s_star ∧
          classicalHopfieldEnergy W s_star ≤ classicalHopfieldEnergy W s ∧
          ∀ i : Fin n, 0 ≤ s_star i * localField W s_star i := by
      intro m
      induction m with
      | zero =>
        intro s hs hcnt
        refine ⟨s, hs, le_rfl, fun k => ?_⟩
        by_contra hneg
        push_neg at hneg
        set s' := Function.update s k (-s k)
        have hs'_bin : isBinaryState s' := fun i => by
          by_cases hik : i = k
          · subst hik; simp only [s', Function.update_self]
            rcases hs i with h | h <;> simp [h]
          · simp only [s', Function.update_of_ne hik]; exact hs i
        have hlt : classicalHopfieldEnergy W s' < classicalHopfieldEnergy W s := by
          linarith [classical_hopfield_flip_diff W hW_sym hW_diag s k]
        let b' : Fin n → Bool := fun i => decide (s' i = 1)
        have hb'_eq : toVec b' = s' := by
          funext i; rcases hs'_bin i with h | h
          · simp [toVec, b', signBool, h]
          · simp [toVec, b', signBool, h]; norm_num
        have hmem : b' ∈ Finset.univ.filter fun b : Fin n → Bool =>
            classicalHopfieldEnergy W (toVec b) < classicalHopfieldEnergy W s := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hb'_eq]; exact hlt⟩
        have hpos : 0 < lowerCount s := Finset.card_pos.mpr ⟨b', hmem⟩
        omega
      | succ r ih =>
        intro s hs hcnt
        by_cases hloc : ∀ i : Fin n, 0 ≤ s i * localField W s i
        · exact ⟨s, hs, le_rfl, hloc⟩
        · push_neg at hloc
          obtain ⟨k, hk⟩ := hloc
          set s' := Function.update s k (-s k)
          have hs'_bin : isBinaryState s' := fun i => by
            by_cases hik : i = k
            · subst hik; simp only [s', Function.update_self]
              rcases hs i with h | h <;> simp [h]
            · simp only [s', Function.update_of_ne hik]; exact hs i
          have hlt : classicalHopfieldEnergy W s' < classicalHopfieldEnergy W s := by
            linarith [classical_hopfield_flip_diff W hW_sym hW_diag s k]
          let b' : Fin n → Bool := fun i => decide (s' i = 1)
          have hb'_eq : toVec b' = s' := by
            funext i; rcases hs'_bin i with h | h
            · simp [toVec, b', signBool, h]
            · simp [toVec, b', signBool, h]; norm_num
          have hsub : (Finset.univ.filter fun b : Fin n → Bool =>
              classicalHopfieldEnergy W (toVec b) < classicalHopfieldEnergy W s') ⊂
              (Finset.univ.filter fun b : Fin n → Bool =>
              classicalHopfieldEnergy W (toVec b) < classicalHopfieldEnergy W s) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun b hb => ?_, fun heq => ?_⟩
            · rw [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.trans hlt⟩
            · have hb_in : b' ∈ Finset.univ.filter fun b : Fin n → Bool =>
                  classicalHopfieldEnergy W (toVec b) < classicalHopfieldEnergy W s := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hb'_eq]; exact hlt⟩
              rw [← heq, Finset.mem_filter, hb'_eq] at hb_in
              exact lt_irrefl _ hb_in.2
          have hcard_lt : lowerCount s' < lowerCount s := Finset.card_lt_card hsub
          obtain ⟨s_star, hb, hle, hmin⟩ := ih s' hs'_bin (by omega)
          exact ⟨s_star, hb, hle.trans hlt.le, hmin⟩
    intro s hs
    exact haux (lowerCount s) s hs le_rfl
  · intro s
    constructor
    · unfold classicalHopfieldEnergy
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.neg_apply]; ring
    · have hneg_field : ∀ i : Fin n, (-s) i * localField W (-s) i = s i * localField W s i := by
        intro i
        have h : localField W (-s) i = -localField W s i := by
          unfold localField
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; ring
        simp only [Pi.neg_apply, h]; ring
      exact forall_congr' fun i => by rw [hneg_field i]
  · intro p ξ hn hunit horth
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    refine ⟨?_, fun i => by simp [hebbianWeights], fun ν i => ?_⟩
    · intro i j
      simp only [hebbianWeights]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        congr 1; exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
    · unfold localField hebbianWeights
      have hfill : ∑ j : Fin n,
          (if i = j then 0 else (n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j =
          (∑ j : Fin n, ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j) -
            ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ i) * ξ ν i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_mul, zero_add]
        have heq : ∑ j ∈ Finset.univ.erase i,
            (if i = j then 0 else (n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j =
            ∑ j ∈ Finset.univ.erase i, ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
          simp [hij]
        rw [heq]; ring
      rw [hfill]
      have hdiag_sum : ∑ μ : Fin p, ξ μ i * ξ μ i = (p : ℝ) := by
        have : ∀ μ : Fin p, ξ μ i * ξ μ i = 1 := fun μ => by nlinarith [hunit μ i]
        simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hmain : ∑ j : Fin n, ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j = ξ ν i := by
        have hswap : ∑ j : Fin n, ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j =
            (n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ∑ j : Fin n, ξ μ j * ξ ν j := by
          calc ∑ j : Fin n, ((n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ξ μ j) * ξ ν j
              = (n : ℝ)⁻¹ * ∑ j : Fin n, ∑ μ : Fin p, ξ μ i * (ξ μ j * ξ ν j) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun μ _ => by ring
            _ = (n : ℝ)⁻¹ * ∑ μ : Fin p, ∑ j : Fin n, ξ μ i * (ξ μ j * ξ ν j) := by
                rw [Finset.sum_comm]
            _ = (n : ℝ)⁻¹ * ∑ μ : Fin p, ξ μ i * ∑ j : Fin n, ξ μ j * ξ ν j := by
                congr 1; exact Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
        rw [hswap, Finset.sum_eq_single ν]
        · have hself_n : ∑ j : Fin n, ξ ν j * ξ ν j = (n : ℝ) := by
            have : ∀ j : Fin n, ξ ν j * ξ ν j = 1 := fun j => by nlinarith [hunit ν j]
            simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
          rw [hself_n]; field_simp [hn_ne]
        · intro μ _ hμν; rw [horth μ ν hμν, mul_zero]
        · intro h; exact absurd (Finset.mem_univ ν) h
      rw [hmain, hdiag_sum]
      field_simp [hn_ne]

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **A46 Theorem 4 (Concrete Witnesses for `A46`)**:
1. `d = 2, M = 2, β = 1` continuous Hopfield CCCP strict descent (`E(T ξ) ≤ E(ξ) - 1/8`), exact
   `tanh(1/2)` self-attention output `((e^{1/2} - e^{-1/2})/(e^{1/2} + e^{-1/2}), 0)`, and sharp
   retrieval error `‖T(X₀) - X₀‖ ≤ 2 exp(-2)`.
2. Exponential vs. linear capacity at `d = 64, ρ = 1/2`: `exp(8) > 64`, so `65` unit vectors with
   pairwise inner product `≤ 1/2` exist in `ℝ^{64}`, whereas orthogonal families satisfy `M ≤ 64`.
3. `n = 4, p = 2` classical binary Hopfield orthogonal storage (`ξ₀ = (1,1,1,1)`,
   `ξ₁ = (1,1,-1,-1)`): stability `s_i h_i = 1/2 > 0`, spurious antipode `E(-ξ₀) = E(ξ₀) = -1`,
   strict single-bit flip descent `E(ξ₀) - E(1,1,1,-1) = -1`, and full `4 × 4` Walsh–Hadamard
   basis (`p = 4 = n`) exact zero-field self-suppression `h_i = 0`. -/
theorem hopfield_memory_a46_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let t0 : ℝ := (Real.exp (1 / 2) - Real.exp (-(1 / 2))) /
      (Real.exp (1 / 2) + Real.exp (-(1 / 2)))
    let ξ2 : Fin 2 → (Fin 4 → ℝ) := ![fun _ => 1, ![1, 1, -1, -1]]
    let W := hebbianWeights ξ2
    let sBad : Fin 4 → ℝ := ![1, 1, 1, -1]
    let ξ4 : Fin 4 → (Fin 4 → ℝ) :=
      ![fun _ => 1, ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]
    (hopfieldUpdate 1 X ξ = WithLp.toLp 2 ![t0, 0] ∧
      hopfieldEnergy 1 X (hopfieldUpdate 1 X ξ) ≤ hopfieldEnergy 1 X ξ - 1 / 8 ∧
      ‖hopfieldUpdate 1 X (X 0) - X 0‖ ≤ 2 * Real.exp (-2)) ∧
    ((64 : ℝ) < Real.exp ((64 : ℝ) * (1 / 2 : ℝ) ^ 2 / 2) ∧
      ∃ Y : Fin 65 → EuclideanSpace ℝ (Fin 64),
        (∀ i, ‖Y i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪Y i, Y j⟫ ≤ 1 / 2)) ∧
    ((∀ (ν : Fin 2) (i : Fin 4), ξ2 ν i * localField W (ξ2 ν) i = 1 / 2) ∧
      classicalHopfieldEnergy W (-ξ2 0) = classicalHopfieldEnergy W (ξ2 0) ∧
      classicalHopfieldEnergy W (ξ2 0) = -1 ∧
      classicalHopfieldEnergy W (ξ2 0) - classicalHopfieldEnergy W sBad = -1 ∧
      (∀ i : Fin 4, localField (hebbianWeights ξ4) (ξ4 0) i = 0)) := by
  intro X ξ t0 ξ2 W sBad ξ4
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: d = 2, M = 2, β = 1 continuous Hopfield witness
    have hXnorm : ∀ i : Fin 2, ‖X i‖ ≤ 1 := fun i => by
      have hsq : ‖X i‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases i <;> simp [X]
      nlinarith [norm_nonneg (X i)]
    have hupd : hopfieldUpdate 1 X ξ = WithLp.toLp 2 ![t0, 0] := by
      have hi0 : ⟪X 0, ξ⟫ = (1 / 2 : ℝ) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, ξ]
      have hi1 : ⟪X 1, ξ⟫ = -(1 / 2 : ℝ) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X, ξ]
      have hZ : hopfieldZ 1 X ξ = Real.exp (1 / 2) + Real.exp (-(1 / 2)) := by
        unfold hopfieldZ; rw [Fin.sum_univ_two, one_mul, one_mul, hi0, hi1]
      ext k
      change (∑ i : Fin 2, hopfieldAttnWeights 1 X ξ i • X i) k = (![t0, 0] : Fin 2 → ℝ) k
      rw [Fin.sum_univ_two]
      fin_cases k
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hopfieldAttnWeights,
          one_mul, hi0, hi1, hZ]
        simp [X, t0]; ring
      · simp [X]
    have hcccp := (modern_hopfield_attention_and_cccp (by decide : 0 < 2)
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) X hXnorm).2.2.2.2.2.1 ξ
    have hnorm_sq : (1 / 4 : ℝ) ≤ ‖hopfieldUpdate 1 X ξ - ξ‖ ^ 2 := by
      rw [hupd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h1 : ‖(WithLp.toLp 2 ![t0, 0] - ξ) 0‖ ^ 2 ≥ 0 := sq_nonneg _
      have h2 : ‖(WithLp.toLp 2 ![t0, 0] - ξ) 1‖ ^ 2 = (1 / 4 : ℝ) := by
        change ‖(0 : ℝ) - 1 / 2‖ ^ 2 = 1 / 4; norm_num
      linarith
    have hret : ‖hopfieldUpdate 1 X (X 0) - X 0‖ ≤ 2 * Real.exp (-2) := by
      have hsep : ∀ j : Fin 2, j ≠ 0 → (2 : ℝ) ≤ ⟪X 0, X 0⟫ - ⟪X j, X 0⟫ := by
        intro j hj
        fin_cases j
        · exact absurd rfl hj
        · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [X]; norm_num
      have h := hopfield_retrieval_error_le (by decide : 0 < 2)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) ≤ 1) X hXnorm 0 (X 0) hsep
      simpa using h
    exact ⟨hupd, by linarith, hret⟩
  · -- Part 2: d = 64, ρ = 1/2 exponential packing witness
    have hexp8 : (64 : ℝ) < Real.exp 8 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hexp_eq : (64 : ℝ) * (1 / 2 : ℝ) ^ 2 / 2 = 8 := by norm_num
    rw [hexp_eq]
    refine ⟨hexp8, hypercube_exponential_packing (by decide : 0 < 64) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num; exact hexp8)⟩
  · -- Part 3: n = 4, p = 2 classical Hopfield + p = 4 Walsh-Hadamard collapse
    -- Part 3 definitions in scope via dsimp only
    have h2_unit : ∀ μ i, ξ2 μ i ^ 2 = 1 := fun μ i => by
      fin_cases μ <;> fin_cases i <;> simp [ξ2]
    have h2_orth : ∀ μ ν : Fin 2, μ ≠ ν → ∑ j : Fin 4, ξ2 μ j * ξ2 ν j = 0 := by
      intro μ ν hμν
      fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν |
        (rw [Fin.sum_univ_four]; simp [ξ2])
    have h3 := (classical_hopfield_lyapunov_and_spurious_states W
      (by
        intro i j
        simp only [W, hebbianWeights]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij, mul_comm])
      (fun i => by simp [W, hebbianWeights]))
    have h2_st := (h3.2.2.2 ξ2 (by decide : 0 < 4) h2_unit h2_orth).2.2
    have h4_unit : ∀ μ i, ξ4 μ i ^ 2 = 1 := fun μ i => by
      fin_cases μ <;> fin_cases i <;> simp [ξ4]
    have h4_orth : ∀ μ ν : Fin 4, μ ≠ ν → ∑ j : Fin 4, ξ4 μ j * ξ4 ν j = 0 := by
      intro μ ν hμν
      fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν |
        (rw [Fin.sum_univ_four]; simp [ξ4])
    have h4_st := (h3.2.2.2 ξ4 (by decide : 0 < 4) h4_unit h4_orth).2.2
    have hE0 : classicalHopfieldEnergy W (ξ2 0) = -1 := by
      unfold classicalHopfieldEnergy W hebbianWeights
      simp [Fin.sum_univ_four, Fin.sum_univ_two, ξ2]
      norm_num
    have hflip : Function.update sBad 3 (-sBad 3) = ξ2 0 := by
      funext i; fin_cases i <;> simp [Function.update, sBad, ξ2]
    have hE_diff : classicalHopfieldEnergy W (ξ2 0) - classicalHopfieldEnergy W sBad = -1 := by
      rw [← hflip, h3.1 sBad 3]
      unfold localField W hebbianWeights
      simp [Fin.sum_univ_four, Fin.sum_univ_two, sBad, ξ2]
      norm_num
    refine ⟨fun ν i => ?_, (h3.2.2.1 (ξ2 0)).1, hE0, hE_diff, fun i => ?_⟩
    · rw [h2_st ν i]
      have hu : ξ2 ν i * ξ2 ν i = 1 := by nlinarith [h2_unit ν i]
      nlinarith
    · rw [h4_st 0 i]; norm_num

end TheoryLab.NNSubRiemannian
