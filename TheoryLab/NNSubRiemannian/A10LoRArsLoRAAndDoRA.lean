import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A06PrePostNormAndRankBalance

/-!
# A10 (`A03 × A06 × C01 × M01` | Deepens `A-3`, `A-4`, `A-5`):
# `LoRA` Low-Rank Adapter Geometry, `rsLoRA` (`α/√r`) Rank-Stable Scaling & `DoRA` Magnitude-Direction Decoupling

Formalizes three foundational parameter-efficient fine-tuning (`PEFT`) primitives bridging
`C01`, `A06`, and `M01`:

1. **`LoRA` (Hu et al. 2021) Exact Rank/Tangent Bottleneck & Zero-Init Asymmetry
   (`lora_rank_tangent_and_init_asymmetry`)**:
   - Models rectangular adapter updates `ΔW = s • (B * A)` (`B ∈ ℝ^{m×r}, A ∈ ℝ^{r×n}`).
   - Proves `rank(ΔW) ≤ min(r, m, n)`, exact first-order tangent-space bound
     `rank(s • (dB * A + B * dA)) ≤ 2 r` (tightening to `≤ r` at initialization `B = 0`).
   - Proves exact Frobenius-gradient pairing `⟨G, s • (dB * A + B * dA)⟩_F = ⟨s • (G * Aᵀ), dB⟩_F + ⟨s • (Bᵀ * G), dA⟩_F`,
     yielding exact zero-init preservation (`B = 0 → W₀ + ΔW = W₀`) and gradient asymmetry
     `∇_A = 0` while `∇_B = s • (G * Aᵀ) ≠ 0`!

2. **`rsLoRA` (`s = α / √r`, Kalajdzievski 2023) vs. Standard `LoRA` (`s = α / r`) Scaling Stability
   (`rslora_vs_lora_scaling`)**:
   - For orthogonal-factor adapters `A Aᵀ = σ_A² I_r`, `Bᵀ B = σ_B² I_r`, proves the exact
     Frobenius-norm law `‖s • (B * A)‖_F² = s² r σ_A² σ_B²`.
   - Deduces exact `O(1/r) → 0` adapter collapse under standard `LoRA` (`s = α / r`) vs. strictly
     rank-independent `α² σ_A² σ_B²` under `rsLoRA` (`s = α / √r`) for all `r ≥ 1`!

3. **`DoRA` (Liu et al. 2024) Magnitude-Direction Orthogonal Decoupling (`dora_decoupling_and_pythagoras`)**:
   - Reuses `A06.radNorm` and `A06.radNormDeriv` in ANY real inner product space `E`.
   - Proves `doraVec (m, v) = m • radNorm 1 v` satisfies `‖doraVec (m, v)‖ = m` (`m ≥ 0, v ≠ 0`),
     exact joint `HasFDerivAt`, exact radial-tangent orthogonality `⟪radNorm 1 v, radNormDeriv 1 v δv⟫ = 0`,
     and exact Pythagorean decoupling `‖D (δm, δv)‖² = δm² + m² ‖radNormDeriv 1 v δv‖²`!

4. **Concrete Quantitative Witnesses (`lora_rslora_dora_a10_witness`)**:
   - `m = 8, n = 8, r = 2` `LoRA` rank `≤ 2`, tangent rank `≤ 4`, `B = 0` asymmetry (`∇_A = 0, ∇_B ≠ 0`);
   - `r = 1, 16, 100` `rsLoRA` (`1`) vs. `LoRA` (`1, 1/16, 1/100`) collapse witness;
   - `d = 2` `DoRA` witness at `v = (3, 4), m = 2, δm = 1, δv = (-4, 3)` hitting exact Pythagoras `‖D‖² = 1 + 4 = 5`!
-/

open scoped BigOperators Matrix
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `LoRA` (Hu et al. 2021) Low-Rank Adapter Geometry & Zero-Init Asymmetry -/

section LoRA

/-- Low-rank adapter weight update `ΔW = s • (B * A)`. -/
def loraDelta {m n r : ℕ} (s : ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  s • (B * A)

/-- First-order tangent variation `δ(ΔW) = s • (dB * A + B * dA)`. -/
def loraTangent {m n r : ℕ} (s : ℝ)
    (B dB : Matrix (Fin m) (Fin r) ℝ) (A dA : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  s • (dB * A + B * dA)

/-- Matrix Frobenius squared norm `trace(Mᵀ * M)`. -/
def matFrobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Mᵀ * M).trace

/-- **A10 Theorem 1 (`LoRA` Rank/Tangent Bottleneck, Gradient Pairing & Zero-Init Asymmetry)**:
For arbitrary rectangular dimensions `m, n, r : ℕ` and scaling `s : ℝ`:
1. `rank(s • (B * A)) ≤ min(r, m, n)`;
2. `rank(s • (dB * A + B * dA)) ≤ 2 * r` (and `≤ r` at initialization `B = 0`);
3. Exact Frobenius gradient pairing:
   `trace(Gᵀ * loraTangent s B dB A dA) = trace((s • (G * Aᵀ))ᵀ * dB) + trace((s • (Bᵀ * G))ᵀ * dA)`;
4. Zero-init preservation `W₀ + loraDelta s 0 A = W₀` and gradient asymmetry at `B = 0`:
   `∇_A = 0` identically while `s ≠ 0 → G * Aᵀ ≠ 0 → ∇_B ≠ 0`! -/
theorem lora_rank_tangent_and_init_asymmetry {m n r : ℕ} (s : ℝ)
    (W₀ G : Matrix (Fin m) (Fin n) ℝ)
    (B dB : Matrix (Fin m) (Fin r) ℝ) (A dA : Matrix (Fin r) (Fin n) ℝ) :
    (loraDelta s B A).rank ≤ min r (min m n) ∧
    (loraTangent s B dB A dA).rank ≤ 2 * r ∧
    (loraTangent s 0 dB A dA).rank ≤ r ∧
    (Gᵀ * loraTangent s B dB A dA).trace =
      ((s • (G * Aᵀ))ᵀ * dB).trace + ((s • (Bᵀ * G))ᵀ * dA).trace ∧
    W₀ + loraDelta s 0 A = W₀ ∧
    (s • ((0 : Matrix (Fin m) (Fin r) ℝ)ᵀ * G) = 0) ∧
    (s ≠ 0 → G * Aᵀ ≠ 0 → s • (G * Aᵀ) ≠ 0) := by
  have hr_delta : ∀ (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ),
      (loraDelta s P Q).rank ≤ min r (min m n) := by
    intro P Q
    have hfac : loraDelta s P Q = (s • P) * Q := by
      unfold loraDelta; rw [Matrix.smul_mul]
    have hle_r : (loraDelta s P Q).rank ≤ r := by
      rw [hfac]
      exact le_trans (Matrix.rank_mul_le_left (s • P) Q)
        (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (s • P))
    have hle_m : (loraDelta s P Q).rank ≤ m := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_height (loraDelta s P Q)
    have hle_n : (loraDelta s P Q).rank ≤ n := by
      simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (loraDelta s P Q)
    exact le_min hle_r (le_min hle_m hle_n)
  have hr_tan : (loraTangent s B dB A dA).rank ≤ 2 * r := by
    let P : Matrix (Fin m) (Fin (r + r)) ℝ := fun i k =>
      if h : k.val < r then s * dB i ⟨k.val, h⟩ else s * B i ⟨k.val - r, by omega⟩
    let Q : Matrix (Fin (r + r)) (Fin n) ℝ := fun k j =>
      if h : k.val < r then A ⟨k.val, h⟩ j else dA ⟨k.val - r, by omega⟩ j
    have hfac : loraTangent s B dB A dA = P * Q := by
      ext i j
      unfold loraTangent
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul, mul_add,
        Finset.mul_sum]
      let e : Fin r ⊕ Fin r ≃ Fin (r + r) := finSumFinEquiv
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hlt : (e (Sum.inl k)).val < r := by simp [e, k.isLt]
        have heq : (⟨(e (Sum.inl k)).val, hlt⟩ : Fin r) = k := Fin.ext (by simp [e])
        simp only [P, Q, hlt, dite_true, heq]; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ (e (Sum.inr k)).val < r := by simp [e]
        have heq : (⟨(e (Sum.inr k)).val - r, by omega⟩ : Fin r) = k := Fin.ext (by simp [e])
        simp only [P, Q, hnot, dite_false, heq]; ring
    rw [hfac]
    have hle := le_trans (Matrix.rank_mul_le_left P Q)
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width P)
    omega
  have hr_tan0 : (loraTangent s 0 dB A dA).rank ≤ r := by
    have heq : loraTangent s 0 dB A dA = loraDelta s dB A := by
      unfold loraTangent loraDelta; simp
    rw [heq]; exact le_trans (hr_delta dB A) (min_le_left _ _)
  have hgrad : (Gᵀ * loraTangent s B dB A dA).trace =
      ((s • (G * Aᵀ))ᵀ * dB).trace + ((s • (Bᵀ * G))ᵀ * dA).trace := by
    unfold loraTangent
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add]
    have h1 : (Gᵀ * (dB * A)).trace = ((G * Aᵀ)ᵀ * dB).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc (Gᵀ * (dB * A)).trace
          = ((Gᵀ * dB) * A).trace := by rw [Matrix.mul_assoc]
        _ = (A * (Gᵀ * dB)).trace := Matrix.trace_mul_comm _ _
        _ = ((A * Gᵀ) * dB).trace := by rw [Matrix.mul_assoc]
    have h2 : (Gᵀ * (B * dA)).trace = ((Bᵀ * G)ᵀ * dA).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, h2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_add]
  refine ⟨hr_delta B A, hr_tan, hr_tan0, hgrad, by simp [loraDelta], by simp, ?_⟩
  intro hs hGA heq
  exact hGA ((smul_eq_zero.mp heq).resolve_left hs)

end LoRA

/-! ### 2. `rsLoRA` (`α / √r`) vs. Standard `LoRA` (`α / r`) High-Rank Scaling Stability -/

section RsLoRA

/-- **A10 Theorem 2 (Exact `rsLoRA` Rank-Stability vs. Standard `LoRA` `O(1/r)` Collapse)**:
For orthogonal-factor adapters `A * Aᵀ = σA² • I_r` and `Bᵀ * B = σB² • I_r`:
1. Exact Frobenius-norm law: `matFrobSq (loraDelta s B A) = s² * r * σA² * σB²`;
2. Standard `LoRA` (`s = α / r`, `r ≥ 1`): `matFrobSq = α² σA² σB² / r → 0` as `r → ∞` (collapse!);
3. **`rsLoRA`** (`s = α / √r`, `r ≥ 1`): `matFrobSq = α² σA² σB²` (**strictly `r`-independent**!). -/
theorem rslora_vs_lora_scaling {m n r : ℕ} (s α σA σB : ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (A : Matrix (Fin r) (Fin n) ℝ)
    (hA : A * Aᵀ = (σA ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (hB : Bᵀ * B = (σB ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ)) :
    matFrobSq (loraDelta s B A) = s ^ 2 * (r : ℝ) * σA ^ 2 * σB ^ 2 ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2 / (r : ℝ)) ∧
    (1 ≤ r →
      matFrobSq (loraDelta (α / Real.sqrt (r : ℝ)) B A) = α ^ 2 * σA ^ 2 * σB ^ 2) ∧
    Tendsto (fun k : ℕ => α ^ 2 * σA ^ 2 * σB ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
  have hbase : ∀ t : ℝ, matFrobSq (loraDelta t B A) = t ^ 2 * (r : ℝ) * σA ^ 2 * σB ^ 2 := by
    intro t
    unfold matFrobSq loraDelta
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.trace_smul]
    have htr : ((Aᵀ * Bᵀ) * (B * A)).trace = (r : ℝ) * σA ^ 2 * σB ^ 2 := by
      calc ((Aᵀ * Bᵀ) * (B * A)).trace
          = ((Aᵀ * (Bᵀ * B)) * A).trace := by simp [Matrix.mul_assoc]
        _ = (σB ^ 2) * (Aᵀ * A).trace := by
              rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_one]
              rfl
        _ = (σB ^ 2) * (A * Aᵀ).trace := by rw [Matrix.trace_mul_comm]
        _ = (σB ^ 2) * ((σA ^ 2) * (1 : Matrix (Fin r) (Fin r) ℝ).trace) := by
              rw [hA, Matrix.trace_smul]; rfl
        _ = (r : ℝ) * σA ^ 2 * σB ^ 2 := by
              simp [Matrix.trace_one]; ring
    rw [htr, smul_eq_mul]; ring
  refine ⟨hbase s, ?_, ?_, ?_⟩
  · intro hr
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hbase (α / (r : ℝ))]; field_simp [hrpos.ne']
  · intro hr
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hbase (α / Real.sqrt (r : ℝ)), div_pow, Real.sq_sqrt hrpos.le]
    field_simp [hrpos.ne']
  · have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (α ^ 2 * σA ^ 2 * σB ^ 2)

end RsLoRA

/-! ### 3. `DoRA` (Liu et al. 2024) Weight Magnitude–Direction Decoupling (`A06.radNorm`) -/

section DoRA

/-- `DoRA` weight-vector parameterization `doraVec (m, v) = m • radNorm 1 v` over any real inner
product space `E` (reusing `A06.radNorm`). -/
noncomputable def doraVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ × E) : E :=
  p.1 • radNorm 1 p.2

/-- **A10 Theorem 3 (`DoRA` Exact Norm Invariance, `HasFDerivAt` & Pythagorean Decoupling)**:
In ANY real inner product space `E`, for any `m : ℝ` and `v ≠ 0`:
1. Magnitude invariance: `0 ≤ m → ‖doraVec (m, v)‖ = m` (independent of direction `v ≠ 0`!);
2. Exact joint Fréchet derivative `D (δm, δv) = δm • radNorm 1 v + m • radNormDeriv 1 v δv`;
3. Exact radial–tangent orthogonality: `∀ δv, inner ℝ (radNorm 1 v) (radNormDeriv 1 v δv) = 0`;
4. Exact Pythagorean decoupling: `∀ δm δv, ‖D (δm, δv)‖² = δm² + m² * ‖radNormDeriv 1 v δv‖²`! -/
theorem dora_decoupling_and_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℝ) {v : E} (hv : v ≠ 0) :
    let D : ℝ × E →L[ℝ] E :=
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (radNorm 1 v) +
        m • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ E))
    (0 ≤ m → ‖doraVec (m, v)‖ = m) ∧
    HasFDerivAt doraVec D (m, v) ∧
    (∀ δv : E, inner ℝ (radNorm 1 v) (radNormDeriv 1 v δv) = 0) ∧
    (∀ (δm : ℝ) (δv : E), ‖D (δm, δv)‖ ^ 2 = δm ^ 2 + m ^ 2 * ‖radNormDeriv 1 v δv‖ ^ 2) := by
  intro D
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm1 : ‖radNorm 1 v‖ = 1 := norm_radNorm (by norm_num) hv
  have hnorm_m : 0 ≤ m → ‖doraVec (m, v)‖ = m := fun hm => by
    unfold doraVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, hnorm1, mul_one]
  have hfd : HasFDerivAt doraVec D (m, v) := by
    have h1 : HasFDerivAt (fun p : ℝ × E => p.1) (ContinuousLinearMap.fst ℝ ℝ E) (m, v) :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt
    have h2 : HasFDerivAt (radNorm 1 ∘ ContinuousLinearMap.snd ℝ ℝ E)
        ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ E)) (m, v) :=
      (hasFDerivAt_radNorm 1 hv).comp (m, v) (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
    have hsm := h1.smul h2
    refine hsm.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp [D, add_comm]
  have horth : ∀ δv : E, inner ℝ (radNorm 1 v) (radNormDeriv 1 v δv) = 0 := by
    intro δv
    unfold radNorm radNormDeriv
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul, one_div]
    rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hnv.ne']
    ring
  have hpyth : ∀ (δm : ℝ) (δv : E),
      ‖D (δm, δv)‖ ^ 2 = δm ^ 2 + m ^ 2 * ‖radNormDeriv 1 v δv‖ ^ 2 := by
    intro δm δv
    have hinner0 : inner ℝ (δm • radNorm 1 v) (m • radNormDeriv 1 v δv) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth δv]; simp
    have hD_eq : D (δm, δv) = δm • radNorm 1 v + m • radNormDeriv 1 v δv := rfl
    rw [hD_eq, norm_add_sq_real, hinner0, mul_zero, add_zero,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hnorm1, mul_one,
      mul_pow, sq_abs, sq_abs]
  exact ⟨hnorm_m, hfd, horth, hpyth⟩

end DoRA

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **A10 Concrete Witnesses**:
1. **`m = 8, n = 8, r = 2` `LoRA`**: rank `≤ 2`, tangent rank `≤ 4`, `B = 0` gives `∇_A = 0`
   while a concrete `(G, A)` achieves `∇_B ≠ 0`!
2. **`r = 1, 16, 100` `rsLoRA` vs. `LoRA`**: with `α = σA = σB = 1` and orthonormal row/col
   adapters, `rsLoRA` stays at `1` while standard `LoRA` collapses to `1, 1/16, 1/100`!
3. **`d = 2` `DoRA` at `v = (3, 4), m = 2, δm = 1, δv = (-4, 3)`**: exact magnitude `2`,
   exact radial–tangent orthogonality, and exact Pythagoras `‖D (1, δv)‖² = 1² + 2² · 1² = 5`! -/
theorem lora_rslora_dora_a10_witness :
    (∀ (B dB : Matrix (Fin 8) (Fin 2) ℝ) (A dA : Matrix (Fin 2) (Fin 8) ℝ),
      (loraDelta 1 B A).rank ≤ 2 ∧ (loraTangent 1 B dB A dA).rank ≤ 4 ∧
      (1 : ℝ) • ((0 : Matrix (Fin 8) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 8) (Fin 8) ℝ)) = 0) ∧
    (∃ (G : Matrix (Fin 8) (Fin 8) ℝ) (A : Matrix (Fin 2) (Fin 8) ℝ),
      (1 : ℝ) • (G * Aᵀ) ≠ 0) ∧
    (∀ r ∈ ({1, 16, 100} : Finset ℕ),
      (∀ (B : Matrix (Fin r) (Fin r) ℝ) (A : Matrix (Fin r) (Fin r) ℝ),
        A * Aᵀ = 1 → Bᵀ * B = 1 →
        matFrobSq (loraDelta (1 / Real.sqrt (r : ℝ)) B A) = 1 ∧
        matFrobSq (loraDelta (1 / (r : ℝ)) B A) = 1 / (r : ℝ))) ∧
    (let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
     let δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 3]
     let D : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
       (ContinuousLinearMap.fst ℝ ℝ _).smulRight (radNorm 1 v) +
         (2 : ℝ) • ((radNormDeriv 1 v).comp (ContinuousLinearMap.snd ℝ ℝ _))
     v ≠ 0 ∧ ‖doraVec (2, v)‖ = 2 ∧ ‖D (1, δv)‖ ^ 2 = 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B dB A dA
    have h := lora_rank_tangent_and_init_asymmetry 1 0 1 B dB A dA
    exact ⟨le_trans h.1 (min_le_left _ _), by simpa using h.2.1, h.2.2.2.2.2.1⟩
  · let G : Matrix (Fin 8) (Fin 8) ℝ := 1
    let A : Matrix (Fin 2) (Fin 8) ℝ := fun k j => if k.val = j.val then 1 else 0
    refine ⟨G, A, ?_⟩
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 2) ℝ => M 0 0) heq
    simp [G, A] at h00
  · intro r hr B A hA hB
    have hr1 : 1 ≤ r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    have hsc := rslora_vs_lora_scaling 1 1 1 1 B A (by simpa using hA) (by simpa using hB)
    exact ⟨by simpa using hsc.2.2.1 hr1, by simpa using hsc.2.1 hr1⟩
  · dsimp only
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 3]
    have hv_sq : ‖v‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v]
    have hv_norm : ‖v‖ = 5 := by
      have hrt := Real.sqrt_sq (norm_nonneg v)
      rw [hv_sq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrt
      exact hrt.symm
    have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
    have hδv_sq : ‖δv‖ ^ 2 = 25 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [δv]
    have hinner0 : inner ℝ v δv = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [v, δv]
    have hrad_eq : radNormDeriv 1 v δv = (1 / 5 : ℝ) • δv := by
      unfold radNormDeriv
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, hinner0, mul_zero, zero_smul, sub_zero, hv_norm]
    have hrad_sq : ‖radNormDeriv 1 v δv‖ ^ 2 = 1 := by
      rw [hrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5),
        mul_pow, hδv_sq]
      norm_num
    have hd := dora_decoupling_and_pythagoras (2 : ℝ) hv_ne
    refine ⟨hv_ne, hd.1 (by norm_num), ?_⟩
    have hp := hd.2.2.2 1 δv
    rw [hp, hrad_sq]; norm_num

end TheoryLab.NNSubRiemannian
