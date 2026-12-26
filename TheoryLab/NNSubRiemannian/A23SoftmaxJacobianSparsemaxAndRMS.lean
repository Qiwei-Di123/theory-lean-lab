import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A23 (`A01 × A04 × A15 × A18 × A19 × A21 × A22 × M22 × M23` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — opens Round 15):
# Exact `Softmax` Jacobian (`diag(p) - p pᵀ`), `Popoviciu` Variance & Sharp `1/2`-Operator-Norm Bound, `Sparsemax` KKT Projection Uniqueness & `1`-Lipschitzness, and `Unit-Sphere / RMSNorm` Tangent Projector (`I - û ûᵀ`)

Opens Round 15 (`A23 → O24 → D23 → M24`) with three exact geometric Jacobian / projection theorems:

1. **Exact `Softmax` Directional Jacobian, `Popoviciu` Bound & Sharp `‖J_p‖_op ≤ 1/2`
   (`softmax_jacobian_popoviciu_bound`)**:
   - Reusing `M22.smaxVec`, defines `smaxJacApp p v i = p i * (v i - ∑ j, p j * v j)` and
     `discVar p v = ∑ i, p i * (v i - ∑ j, p j * v j) ^ 2`.
   - For ANY `K ≥ 1`, logits `z`, `p = smaxVec z`, and direction `v ∈ [vMin, vMax]`:
     - Exact directional derivative: `HasDerivAt (t ↦ smaxVec (z + t • v) i) (smaxJacApp p v i) 0`;
     - Exact Fisher–Rao PSD identity: `∑ i, v i * smaxJacApp p v i = discVar p v ∧ 0 ≤ discVar p v`;
     - Popoviciu variance ceiling: `discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2`;
     - Universal eigenvalue ceiling: `discVar p v ≤ (1 / 2) * ∑ i, (v i) ^ 2`;
     - Sharp `ℓ₂` operator-norm bound (via PSD Cauchy–Schwarz, no spectral theorem!):
       **`∑ i, (smaxJacApp p v i) ^ 2 ≤ (1 / 4) * ∑ i, (v i) ^ 2`** and
       **`√(∑ i, (smaxJacApp p v i) ^ 2) ≤ (1 / 2) * √(∑ i, (v i) ^ 2)`**.

2. **`Sparsemax` (`Martins & Astudillo 2016`) KKT Simplex Projection Uniqueness, Shift Invariance & `1`-Lipschitzness
   (`sparsemax_kkt_uniqueness_and_nonexp`)**:
   - For ANY `K : ℕ`, logits `z`, and `p ∈ Δ_K` satisfying `∃ τ, ∀ i, p i = max (z i - τ) 0`:
     - Exact variational inequality: `0 ≤ ∑ i, (q i - p i) * (p i - z i)` for all `q ∈ Δ_K`;
     - Exact Pythagorean optimality & uniqueness:
       `∑ (p_i - z_i)² + ∑ (q_i - p_i)² ≤ ∑ (q_i - z_i)²` and `∑ (q_i - z_i)² ≤ ∑ (p_i - z_i)² → q = p`;
     - Exact shift invariance under `z ↦ z + c`;
     - Exact firm non-expansiveness `∑ (p_i - p'_i)² ≤ ∑ (p_i - p'_i)(z_i - z'_i)` and `1`-Lipschitzness
       `‖p - p'‖₂ ≤ ‖z - z'‖₂`!

3. **`Unit-Sphere` / `RMSNorm` Exact Tangent Orthogonal Projector `‖x‖⁻¹ (I - û ûᵀ)`
   (`unitproj_tangent_jacobian`)**:
   - Reusing `A18.unitProj`, for ANY real inner-product space `E`, `x ≠ 0`, and `v : E`:
     - Exact directional derivative: `HasDerivAt (t ↦ unitProj (x + t • v)) (‖x‖⁻¹ • (v - ⟪û, v⟫ û)) 0`;
     - Radial annihilator (Euler 0-homogeneity): `J_x = 0`;
     - Tangent orthogonality: `⟪û, J_v⟫ = 0`;
     - Exact Pythagorean norm: `‖J_v‖² = ‖x‖⁻² * (‖v‖² - ⟪û, v⟫²)`;
     - Sharp bound: **`‖J_v‖ ≤ ‖v‖ / ‖x‖`**!

4. **Concrete Quantitative Witnesses (`softmax_sparsemax_unitproj_a23_witness`)**:
   - `K = 2` tight `z = (0, 0), v = (1, -1)` attaining `‖J_p v‖₂ = (1/2) ‖v‖₂` and `Var_p(v) = 1`;
   - `K = 3` strictly sparse `Sparsemax` projection of `(2, 3/2, 0)` onto `(3/4, 1/4, 0)` (`τ = 5/4`, `p_2 = 0`),
     strictly beating uniform `(1/3, 1/3, 1/3)`;
   - `ℝ²` `unitProj` tangent derivative at `(3, 4)` killing `(3, 4)` and sending `(-4, 3)` to `(-4/25, 3/25)` with norm `1/5`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `Softmax` Jacobian, `Popoviciu` Bound & Sharp `1/2`-Operator-Norm Bound -/

section SoftmaxJacobian

/-- Softmax Jacobian-vector product `(diag(p) - p pᵀ) v`. -/
def smaxJacApp {K : ℕ} (p v : Fin K → ℝ) (i : Fin K) : ℝ :=
  p i * (v i - ∑ j : Fin K, p j * v j)

/-- Discrete variance `∑_i p_i (v_i - E_p[v])²`. -/
def discVar {K : ℕ} (p v : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * (v i - ∑ j : Fin K, p j * v j) ^ 2

/-- Universal eigenvalue ceiling `Var_p(v) ≤ (1/2) ∑ v_i²` for any simplex vector `p ∈ Δ_K`. -/
private theorem discVar_le_half_sum_sq {K : ℕ} (p v : Fin K → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsp : ∑ i : Fin K, p i = 1) :
    discVar p v ≤ (1 / 2) * ∑ i : Fin K, (v i) ^ 2 := by
  have hvar_expand : discVar p v =
      (∑ i : Fin K, p i * (v i) ^ 2) - (∑ i : Fin K, p i * v i) ^ 2 := by
    unfold discVar
    set μ := ∑ j : Fin K, p j * v j
    have hpt : ∀ i : Fin K, p i * (v i - μ) ^ 2 = p i * (v i) ^ 2 - 2 * μ * (p i * v i) + p i * μ ^ 2 :=
      fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, one_mul]
    have hμ : ∑ i : Fin K, p i * v i = μ := rfl
    rw [hμ]; ring
  by_cases hbig : ∃ i₀ : Fin K, (1 / 2 : ℝ) < p i₀
  · rcases hbig with ⟨i₀, hi₀⟩
    set p0 := p i₀
    set q := 1 - p0
    have hS_q : ∑ i ∈ Finset.univ.erase i₀, p i = q := by
      have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)
      linarith
    by_cases hq0 : q = 0
    · have hother : ∀ i ∈ Finset.univ.erase i₀, p i = 0 := fun i hi => by
        have hle : p i ≤ ∑ j ∈ Finset.univ.erase i₀, p j :=
          Finset.single_le_sum (fun j _ => hp j) hi
        linarith [hp i, hS_q]
      have hp0_one : p0 = 1 := by linarith
      have hv_eq : ∑ i : Fin K, p i * (v i) ^ 2 = (v i₀) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => p i * (v i) ^ 2) (Finset.mem_univ i₀)]
        have hz : ∑ i ∈ Finset.univ.erase i₀, p i * (v i) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hother i hi, zero_mul]
        rw [hz, add_zero]; change p0 * (v i₀) ^ 2 = (v i₀) ^ 2; rw [hp0_one, one_mul]
      have hμ_eq : ∑ i : Fin K, p i * v i = v i₀ := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => p i * v i) (Finset.mem_univ i₀)]
        have hz : ∑ i ∈ Finset.univ.erase i₀, p i * v i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hother i hi, zero_mul]
        rw [hz, add_zero]; change p0 * v i₀ = v i₀; rw [hp0_one, one_mul]
      rw [hvar_expand, hv_eq, hμ_eq, sub_self]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hp0_le1 : p0 ≤ 1 := by
        calc p0 ≤ ∑ i : Fin K, p i := Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ i₀)
          _ = 1 := hsp
      have hq_pos : 0 < q := lt_of_le_of_ne (by linarith) (Ne.symm hq0)
      have hp0_pos : 0 < p0 := by linarith
      set s := ∑ i ∈ Finset.univ.erase i₀, p i * v i
      set T := ∑ i ∈ Finset.univ.erase i₀, p i * (v i) ^ 2
      have hv_split : ∑ i : Fin K, p i * (v i) ^ 2 = p0 * (v i₀) ^ 2 + T :=
        (Finset.add_sum_erase Finset.univ (fun i => p i * (v i) ^ 2) (Finset.mem_univ i₀)).symm
      have hμ_split : ∑ i : Fin K, p i * v i = p0 * v i₀ + s :=
        (Finset.add_sum_erase Finset.univ (fun i => p i * v i) (Finset.mem_univ i₀)).symm
      have hvar_split : discVar p v =
          p0 * q * (v i₀) ^ 2 - 2 * p0 * v i₀ * s + T - s ^ 2 := by
        rw [hvar_expand, hv_split, hμ_split]
        change p0 * (v i₀) ^ 2 + T - (p0 * v i₀ + s) ^ 2 =
          p0 * (1 - p0) * (v i₀) ^ 2 - 2 * p0 * v i₀ * s + T - s ^ 2
        ring
      have hcross : -2 * p0 * v i₀ * s ≤ p0 * q * (v i₀) ^ 2 + (p0 / q) * s ^ 2 := by
        have hsq_nn : 0 ≤ (p0 / q) * (q * v i₀ + s) ^ 2 :=
          mul_nonneg (div_nonneg hp0_pos.le hq_pos.le) (sq_nonneg _)
        have hexp : (p0 / q) * (q * v i₀ + s) ^ 2 =
            p0 * q * (v i₀) ^ 2 + 2 * p0 * v i₀ * s + (p0 / q) * s ^ 2 := by
          field_simp [hq_pos.ne']; ring
        linarith
      have hcs : s ^ 2 ≤ q * T := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀)
          (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * v i)
        have hl : ∑ i ∈ Finset.univ.erase i₀, Real.sqrt (p i) * (Real.sqrt (p i) * v i) = s :=
          Finset.sum_congr rfl fun i _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
        have hr1 : ∑ i ∈ Finset.univ.erase i₀, (Real.sqrt (p i)) ^ 2 = q := by
          rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp i)]; exact hS_q
        have hr2 : ∑ i ∈ Finset.univ.erase i₀, (Real.sqrt (p i) * v i) ^ 2 = T :=
          Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hp i)]
        rwa [hl, hr1, hr2] at h
      have hcoeff_nn : 0 ≤ p0 / q - 1 := by
        have : 1 ≤ p0 / q := (one_le_div hq_pos).mpr (by linarith)
        linarith
      have hTs : T + (p0 / q - 1) * s ^ 2 ≤ 2 * p0 * T := by
        have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nn
        have heq : T + (p0 / q - 1) * (q * T) = 2 * p0 * T := by
          have h1 : (p0 / q - 1) * (q * T) = (p0 - q) * T := by field_simp [hq_pos.ne']
          rw [h1]
          have hqdef : q = 1 - p0 := rfl
          rw [hqdef]; ring
        linarith
      have hT_le : T ≤ q * ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hpi_le : p i ≤ q := by
          calc p i ≤ ∑ j ∈ Finset.univ.erase i₀, p j :=
                Finset.single_le_sum (fun j _ => hp j) hi
            _ = q := hS_q
        exact mul_le_mul_of_nonneg_right hpi_le (sq_nonneg _)
      have hpq_le : p0 * q ≤ 1 / 4 := by
        have : 0 ≤ (2 * p0 - 1) ^ 2 := sq_nonneg _
        change p0 * (1 - p0) ≤ 1 / 4; linarith
      have hsum_split : ∑ i : Fin K, (v i) ^ 2 =
          (v i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun i => (v i) ^ 2) (Finset.mem_univ i₀)).symm
      have hS_v_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hstep1 : discVar p v ≤ 2 * p0 * q * (v i₀) ^ 2 + 2 * p0 * T := by linarith
      have hstep2 : 2 * p0 * T ≤ 2 * p0 * q * ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hT_le (by linarith : 0 ≤ 2 * p0); linarith
      have hstep3 : 2 * p0 * q * (v i₀) ^ 2 + 2 * p0 * q * ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2 ≤
          (1 / 2) * ((v i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (v i) ^ 2) := by
        nlinarith [sq_nonneg (v i₀)]
      linarith
  · push_neg at hbig
    have hle : ∑ i : Fin K, p i * (v i) ^ 2 ≤ (1 / 2) * ∑ i : Fin K, (v i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hbig i) (sq_nonneg _)
    linarith [sq_nonneg (∑ i : Fin K, p i * v i)]

/-- **A23 Theorem 1 (Exact `Softmax` Jacobian, `Popoviciu` Bound & Sharp `‖J_p‖_op ≤ 1/2`)**:
Reusing `M22.smaxVec`, for ANY `K ≥ 1`, logits `z`, `p = smaxVec z`, and direction `v ∈ [vMin, vMax]`:
1. Exact directional derivative: `HasDerivAt (t ↦ smaxVec (z + t • v) i) (smaxJacApp p v i) 0`;
2. Exact Fisher–Rao PSD identity: `∑ i, v i * smaxJacApp p v i = discVar p v ∧ 0 ≤ discVar p v`;
3. Popoviciu variance ceiling: `discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2`;
4. Universal eigenvalue ceiling: `discVar p v ≤ (1 / 2) * ∑ i, (v i) ^ 2`;
5. Sharp `ℓ₂` operator-norm bound:
   **`∑ i, (smaxJacApp p v i) ^ 2 ≤ (1 / 4) * ∑ i, (v i) ^ 2`** and
   **`Real.sqrt (∑ i, (smaxJacApp p v i) ^ 2) ≤ (1 / 2) * Real.sqrt (∑ i, (v i) ^ 2)`**. -/
theorem softmax_jacobian_popoviciu_bound {K : ℕ} (hK : 1 ≤ K) (z v : Fin K → ℝ)
    (vMin vMax : ℝ) (hv : ∀ i : Fin K, vMin ≤ v i ∧ v i ≤ vMax) :
    let p := smaxVec z
    (∀ i : Fin K,
      HasDerivAt (fun t : ℝ => smaxVec (fun j => z j + t * v j) i) (smaxJacApp p v i) 0) ∧
    (∑ i : Fin K, v i * smaxJacApp p v i = discVar p v ∧ 0 ≤ discVar p v) ∧
    (discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2) ∧
    (discVar p v ≤ (1 / 2) * ∑ i : Fin K, (v i) ^ 2) ∧
    (∑ i : Fin K, (smaxJacApp p v i) ^ 2 ≤ (1 / 4) * ∑ i : Fin K, (v i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (smaxJacApp p v i) ^ 2) ≤
        (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2)) := by
  intro p
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  set Z := ∑ j : Fin K, Real.exp (z j)
  have hZpos : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hdual := (lse_entropy_legendre_duality hK z).1
  have hp_pos : ∀ i : Fin K, 0 < p i := hdual.1
  have hsp : ∑ i : Fin K, p i = 1 := hdual.2
  -- 1. Exact directional derivative
  have hderiv : ∀ i : Fin K,
      HasDerivAt (fun t : ℝ => smaxVec (fun j => z j + t * v j) i) (smaxJacApp p v i) 0 := by
    intro i
    have hnum_j : ∀ j : Fin K,
        HasDerivAt (fun t : ℝ => Real.exp (z j + t * v j)) (Real.exp (z j) * v j) 0 := by
      intro j
      have hlin : HasDerivAt (fun t : ℝ => z j + t * v j) (v j) 0 := by
        convert (hasDerivAt_const (0 : ℝ) (z j)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v j)) using 1
        simp
      simpa [zero_mul, add_zero] using (Real.hasDerivAt_exp (z j + 0 * v j)).comp 0 hlin
    have hden : HasDerivAt (fun t : ℝ => ∑ j : Fin K, Real.exp (z j + t * v j))
        (∑ j : Fin K, Real.exp (z j) * v j) 0 :=
      HasDerivAt.fun_sum fun j _ => hnum_j j
    have hq := (hnum_j i).div hden (by simpa [Z] using hZpos.ne')
    convert hq using 1
    have hsum_pv : ∑ j : Fin K, p j * v j = (∑ j : Fin K, Real.exp (z j) * v j) / Z := by
      unfold p smaxVec
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [zero_mul, add_zero]
    unfold smaxJacApp
    rw [hsum_pv]
    change (Real.exp (z i) / Z) * (v i - (∑ j : Fin K, Real.exp (z j) * v j) / Z) =
      (Real.exp (z i) * v i * Z - Real.exp (z i) * ∑ j : Fin K, Real.exp (z j) * v j) / Z ^ 2
    field_simp [hZpos.ne']
  -- 2. Exact Fisher–Rao PSD quadratic form
  have hbilin : ∀ x y : Fin K → ℝ,
      ∑ i : Fin K, x i * smaxJacApp p y i =
        (∑ i : Fin K, p i * x i * y i) - (∑ i : Fin K, p i * x i) * (∑ i : Fin K, p i * y i) := by
    intro x y
    unfold smaxJacApp
    have hpt : ∀ i : Fin K, x i * (p i * (y i - ∑ j : Fin K, p j * y j)) =
        p i * x i * y i - (p i * x i) * (∑ j : Fin K, p j * y j) := fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hpsd_id : ∀ x : Fin K → ℝ, ∑ i : Fin K, x i * smaxJacApp p x i = discVar p x := by
    intro x
    rw [hbilin x x]
    unfold discVar
    set μ := ∑ j : Fin K, p j * x j
    have hpt : ∀ i : Fin K, p i * (x i - μ) ^ 2 = p i * x i * x i - 2 * μ * (p i * x i) + p i * μ ^ 2 :=
      fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, one_mul]
    have hμ : ∑ i : Fin K, p i * x i = μ := rfl
    rw [hμ]; ring
  have hvar_nn : ∀ x : Fin K → ℝ, 0 ≤ discVar p x := fun x =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hp_pos i).le (sq_nonneg _)
  -- 3. Popoviciu variance bound
  have hpop : discVar p v ≤ (1 / 4) * (vMax - vMin) ^ 2 := by
    set m := (vMin + vMax) / 2
    set μ := ∑ j : Fin K, p j * v j
    have hshift : discVar p v = (∑ i : Fin K, p i * (v i - m) ^ 2) - (μ - m) ^ 2 := by
      unfold discVar
      change ∑ i : Fin K, p i * (v i - μ) ^ 2 = _
      have hpt : ∀ i : Fin K, p i * (v i - μ) ^ 2 =
          p i * (v i - m) ^ 2 - 2 * (μ - m) * (p i * (v i - m)) + p i * (μ - m) ^ 2 := fun i => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp, one_mul]
      have hmean : ∑ i : Fin K, p i * (v i - m) = μ - m := by
        have hsub : ∀ i : Fin K, p i * (v i - m) = p i * v i - p i * m := fun i => by ring
        simp_rw [hsub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsp, one_mul]
      rw [hmean]; ring
    have hpt_bd : ∑ i : Fin K, p i * (v i - m) ^ 2 ≤ (1 / 4) * (vMax - vMin) ^ 2 := by
      calc ∑ i : Fin K, p i * (v i - m) ^ 2
          ≤ ∑ i : Fin K, p i * ((1 / 4) * (vMax - vMin) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp_pos i).le
            have h1 := (hv i).1; have h2 := (hv i).2
            have hm_def : m = (vMin + vMax) / 2 := rfl
            rw [hm_def]; nlinarith
        _ = (∑ i : Fin K, p i) * ((1 / 4) * (vMax - vMin) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ = (1 / 4) * (vMax - vMin) ^ 2 := by rw [hsp, one_mul]
    linarith [sq_nonneg (μ - m)]
  -- 4. Universal eigenvalue ceiling 1/2
  have heig : ∀ x : Fin K → ℝ, discVar p x ≤ (1 / 2) * ∑ i : Fin K, (x i) ^ 2 := fun x =>
    discVar_le_half_sum_sq p x (fun i => (hp_pos i).le) hsp
  -- 5. Sharp operator-norm bound via PSD Cauchy–Schwarz
  have hcs_psd : ∀ x y : Fin K → ℝ,
      (∑ i : Fin K, x i * smaxJacApp p y i) ^ 2 ≤ discVar p x * discVar p y := by
    intro x y
    set b := ∑ i : Fin K, x i * smaxJacApp p y i
    have hquad : ∀ t : ℝ, 0 ≤ discVar p x + 2 * t * b + t ^ 2 * discVar p y := by
      intro t
      have hnn := hvar_nn (fun i => x i + t * y i)
      rw [← hpsd_id] at hnn
      have hadd : ∑ i : Fin K, (x i + t * y i) * smaxJacApp p (fun j => x j + t * y j) i =
          discVar p x + 2 * t * b + t ^ 2 * discVar p y := by
        rw [hbilin, ← hpsd_id x, ← hpsd_id y, hbilin x x, hbilin y y]
        have hlin1 : ∑ i : Fin K, p i * (x i + t * y i) =
            (∑ i : Fin K, p i * x i) + t * ∑ i : Fin K, p i * y i := by
          have : ∀ i : Fin K, p i * (x i + t * y i) = p i * x i + t * (p i * y i) := fun i => by ring
          simp_rw [this]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hlin2 : ∑ i : Fin K, p i * (x i + t * y i) * (x i + t * y i) =
            (∑ i : Fin K, p i * x i * x i) + 2 * t * (∑ i : Fin K, p i * x i * y i) +
            t ^ 2 * (∑ i : Fin K, p i * y i * y i) := by
          have : ∀ i : Fin K, p i * (x i + t * y i) * (x i + t * y i) =
              p i * x i * x i + 2 * t * (p i * x i * y i) + t ^ 2 * (p i * y i * y i) := fun i => by ring
          simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hb_eq : b = (∑ i : Fin K, p i * x i * y i) -
            (∑ i : Fin K, p i * x i) * (∑ i : Fin K, p i * y i) := hbilin x y
        rw [hlin1, hlin2, hb_eq]; ring
      linarith
    by_cases hy0 : discVar p y = 0
    · by_cases hb0 : b = 0
      · rw [hb0, hy0]; norm_num
      · have h := hquad (-(discVar p x + 1) / (2 * b))
        rw [hy0] at h
        have hsimp : 2 * (-(discVar p x + 1) / (2 * b)) * b = -(discVar p x + 1) := by
          field_simp [hb0]
        linarith
    · have hy_pos : 0 < discVar p y := lt_of_le_of_ne (hvar_nn y) (Ne.symm hy0)
      have h := hquad (-b / discVar p y)
      have hsimp : discVar p x + 2 * (-b / discVar p y) * b + (-b / discVar p y) ^ 2 * discVar p y =
          discVar p x - b ^ 2 / discVar p y := by field_simp [hy_pos.ne']; ring
      have hge : 0 ≤ discVar p x - b ^ 2 / discVar p y := by linarith
      have : b ^ 2 / discVar p y ≤ discVar p x := by linarith
      exact (div_le_iff₀ hy_pos).mp this
  set y := smaxJacApp p v
  have hnorm_y_sq : ∑ i : Fin K, (y i) ^ 2 = ∑ i : Fin K, y i * smaxJacApp p v i :=
    Finset.sum_congr rfl fun i _ => by rw [sq]
  have hop_sq : ∑ i : Fin K, (y i) ^ 2 ≤ (1 / 4) * ∑ i : Fin K, (v i) ^ 2 := by
    have hcs := hcs_psd y v
    rw [← hnorm_y_sq] at hcs
    have hy_bd := heig y
    have hv_bd := heig v
    have hprod : discVar p y * discVar p v ≤
        ((1 / 2) * ∑ i : Fin K, (y i) ^ 2) * ((1 / 2) * ∑ i : Fin K, (v i) ^ 2) :=
      mul_le_mul hy_bd hv_bd (hvar_nn v) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h4 : (∑ i : Fin K, (y i) ^ 2) ^ 2 ≤
        (1 / 4) * (∑ i : Fin K, (y i) ^ 2) * (∑ i : Fin K, (v i) ^ 2) := by linarith
    have hy_nn : 0 ≤ ∑ i : Fin K, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases h0 : ∑ i : Fin K, (y i) ^ 2 = 0
    · rw [h0]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hpos : 0 < ∑ i : Fin K, (y i) ^ 2 := lt_of_le_of_ne hy_nn (Ne.symm h0)
      nlinarith
  have hop_sqrt : Real.sqrt (∑ i : Fin K, (y i) ^ 2) ≤ (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2) := by
    calc Real.sqrt (∑ i : Fin K, (y i) ^ 2)
        ≤ Real.sqrt ((1 / 4) * ∑ i : Fin K, (v i) ^ 2) := Real.sqrt_le_sqrt hop_sq
      _ = Real.sqrt (1 / 4) * Real.sqrt (∑ i : Fin K, (v i) ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = (1 / 2) * Real.sqrt (∑ i : Fin K, (v i) ^ 2) := by
          have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
          rw [this, Real.sqrt_sq (by norm_num)]
  exact ⟨hderiv, ⟨hpsd_id v, hvar_nn v⟩, hpop, heig v, ⟨hop_sq, hop_sqrt⟩⟩

end SoftmaxJacobian

/-! ### 2. `Sparsemax` (`Martins & Astudillo 2016`) KKT Uniqueness & `1`-Lipschitzness -/

section SparsemaxKKT

/-- KKT optimality predicate for `Sparsemax` Euclidean projection of `z` onto the probability simplex `Δ_K`. -/
def IsSparsemaxKKT {K : ℕ} (z p : Fin K → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i : Fin K, p i = 1 ∧ ∃ τ : ℝ, ∀ i : Fin K, p i = max (z i - τ) 0

/-- **A23 Theorem 2 (`Sparsemax` KKT Simplex Projection Uniqueness, Shift Invariance & `1`-Lipschitzness)**:
For ANY `K : ℕ`:
1. Variational inequality, exact Pythagorean optimality & uniqueness on `Δ_K`;
2. Exact translation invariance `z ↦ z + c`;
3. Firm non-expansiveness `∑ (p_i - p'_i)² ≤ ∑ (p_i - p'_i)(z_i - z'_i)` & `1`-Lipschitzness `‖p - p'‖₂ ≤ ‖z - z'‖₂`! -/
theorem sparsemax_kkt_uniqueness_and_nonexp {K : ℕ} :
    (∀ z p q : Fin K → ℝ, IsSparsemaxKKT z p → (∀ i, 0 ≤ q i) → ∑ i : Fin K, q i = 1 →
      0 ≤ ∑ i : Fin K, (q i - p i) * (p i - z i) ∧
      (∑ i : Fin K, (p i - z i) ^ 2 + ∑ i : Fin K, (q i - p i) ^ 2 ≤
        ∑ i : Fin K, (q i - z i) ^ 2) ∧
      (∑ i : Fin K, (q i - z i) ^ 2 ≤ ∑ i : Fin K, (p i - z i) ^ 2 → q = p)) ∧
    (∀ z p : Fin K → ℝ, ∀ c : ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT (fun i => z i + c) p) ∧
    (∀ z z' p p' : Fin K → ℝ, IsSparsemaxKKT z p → IsSparsemaxKKT z' p' →
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (p i - p' i) * (z i - z' i) ∧
      ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (z i - z' i) ^ 2 ∧
      Real.sqrt (∑ i : Fin K, (p i - p' i) ^ 2) ≤ Real.sqrt (∑ i : Fin K, (z i - z' i) ^ 2)) := by
  have hvi : ∀ z p q : Fin K → ℝ, IsSparsemaxKKT z p → (∀ i, 0 ≤ q i) → ∑ i : Fin K, q i = 1 →
      0 ≤ ∑ i : Fin K, (q i - p i) * (p i - z i) := by
    intro z p q ⟨hp0, hsp, τ, hτ⟩ hq0 hsq
    have hpt : ∀ i : Fin K, 0 ≤ (q i - p i) * (p i - (z i - τ)) := by
      intro i
      rw [hτ i]
      by_cases h : 0 ≤ z i - τ
      · rw [max_eq_left h]; ring_nf; exact le_rfl
      · push_neg at h
        rw [max_eq_right h.le]
        have := hq0 i; nlinarith
    have hsum_nn : 0 ≤ ∑ i : Fin K, (q i - p i) * (p i - (z i - τ)) :=
      Finset.sum_nonneg fun i _ => hpt i
    have hrew : ∑ i : Fin K, (q i - p i) * (p i - (z i - τ)) =
        ∑ i : Fin K, (q i - p i) * (p i - z i) + τ * ∑ i : Fin K, (q i - p i) := by
      have : ∀ i : Fin K, (q i - p i) * (p i - (z i - τ)) =
          (q i - p i) * (p i - z i) + τ * (q i - p i) := fun i => by ring
      simp_rw [this]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ i : Fin K, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, hsq, hsp, sub_self]
    rw [hzero, mul_zero, add_zero] at hrew
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z p q hkkt hq0 hsq
    have hv := hvi z p q hkkt hq0 hsq
    have hpyth : ∑ i : Fin K, (q i - z i) ^ 2 =
        ∑ i : Fin K, (p i - z i) ^ 2 + ∑ i : Fin K, (q i - p i) ^ 2 +
        2 * ∑ i : Fin K, (q i - p i) * (p i - z i) := by
      have : ∀ i : Fin K, (q i - z i) ^ 2 =
          (p i - z i) ^ 2 + (q i - p i) ^ 2 + 2 * ((q i - p i) * (p i - z i)) := fun i => by ring
      simp_rw [this]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine ⟨hv, by linarith, ?_⟩
    intro hle
    have hsq0 : ∑ i : Fin K, (q i - p i) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (q j - p j))).mp hsq0 i
      (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · intro z p c ⟨hp0, hsp, τ, hτ⟩
    exact ⟨hp0, hsp, τ + c, fun i => by rw [hτ i]; congr 1; ring⟩
  · intro z z' p p' hkkt hkkt'
    have h1 := hvi z p p' hkkt hkkt'.1 hkkt'.2.1
    have h2 := hvi z' p' p hkkt' hkkt.1 hkkt.2.1
    have hfirm : ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (p i - p' i) * (z i - z' i) := by
      have hcomb : ∑ i : Fin K, (p i - p' i) * (z i - z' i) - ∑ i : Fin K, (p i - p' i) ^ 2 =
          (∑ i : Fin K, (p' i - p i) * (p i - z i)) +
          (∑ i : Fin K, (p i - p' i) * (p' i - z' i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hlip_sq : ∑ i : Fin K, (p i - p' i) ^ 2 ≤ ∑ i : Fin K, (z i - z' i) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin K => p i - p' i) (fun i : Fin K => z i - z' i)
      have hnn : 0 ≤ ∑ i : Fin K, (p i - p' i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (∑ i : Fin K, (p i - p' i) ^ 2) ^ 2 ≤
          (∑ i : Fin K, (p i - p' i) ^ 2) * (∑ i : Fin K, (z i - z' i) ^ 2) := by
        nlinarith [hfirm, hcs]
      by_cases h0 : ∑ i : Fin K, (p i - p' i) ^ 2 = 0
      · rw [h0]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · have hpos : 0 < ∑ i : Fin K, (p i - p' i) ^ 2 := lt_of_le_of_ne hnn (Ne.symm h0)
        nlinarith
    exact ⟨hfirm, hlip_sq, Real.sqrt_le_sqrt hlip_sq⟩

end SparsemaxKKT

/-! ### 3. `Unit-Sphere` / `RMSNorm` Exact Tangent Orthogonal Projector `‖x‖⁻¹ (I - û ûᵀ)` -/

section UnitProjTangent

/-- **A23 Theorem 3 (`Unit-Sphere` / `RMSNorm` Exact Tangent Orthogonal Projector)**:
Reusing `A18.unitProj`, for ANY real inner-product space `E`, `x ≠ 0`, and `v : E`:
letting `u = unitProj x` and `Jv = ‖x‖⁻¹ • (v - ⟪u, v⟫_ℝ • u)`:
1. Exact directional derivative: `HasDerivAt (fun t : ℝ => unitProj (x + t • v)) Jv 0`;
2. Radial annihilator (Euler 0-homogeneity): `‖x‖⁻¹ • (x - ⟪u, x⟫_ℝ • u) = 0`;
3. Tangent orthogonality: `⟪u, Jv⟫_ℝ = 0`;
4. Exact Pythagorean norm: `‖Jv‖ ^ 2 = (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (⟪u, v⟫_ℝ) ^ 2)`;
5. Sharp operator bound: **`‖Jv‖ ≤ ‖v‖ / ‖x‖`**! -/
theorem unitproj_tangent_jacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) (v : E) :
    let u := unitProj x
    let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
    HasDerivAt (fun t : ℝ => unitProj (x + t • v)) Jv 0 ∧
    ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
    inner ℝ u Jv = 0 ∧
    ‖Jv‖ ^ 2 = (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (inner ℝ u v) ^ 2) ∧
    ‖Jv‖ ≤ ‖v‖ / ‖x‖ := by
  intro u Jv
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; unfold unitProj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
  have hu_inner : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hcurve : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
    simp
  have hnsq : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2) (2 * inner ℝ x v) 0 := by
    have hfun : (fun t : ℝ => ‖x + t • v‖ ^ 2) =
        fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x v * t + ‖v‖ ^ 2 * t ^ 2 := by
      funext t
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
      have : |t| ^ 2 = t ^ 2 := sq_abs t
      rw [mul_pow, this]; ring
    rw [hfun]
    have h1 := ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ x v))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖v‖ ^ 2))
    convert h1 using 1
    simp
  have hinv_norm : HasDerivAt (fun t : ℝ => (‖x + t • v‖)⁻¹)
      (-(inner ℝ x v) / ‖x‖ ^ 3) 0 := by
    have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (‖x + t • v‖ ^ 2))
        ((1 / (2 * Real.sqrt (‖x + (0 : ℝ) • v‖ ^ 2))) * (2 * inner ℝ x v)) 0 :=
      (Real.hasDerivAt_sqrt (by simpa using (sq_pos_of_pos hnx).ne')).comp 0 hnsq
    have hnorm_eq : (fun t : ℝ => Real.sqrt (‖x + t • v‖ ^ 2)) = fun t : ℝ => ‖x + t • v‖ :=
      funext fun t => Real.sqrt_sq (norm_nonneg _)
    rw [hnorm_eq] at hsqrt
    have hnorm_d : HasDerivAt (fun t : ℝ => ‖x + t • v‖) (inner ℝ x v / ‖x‖) 0 := by
      convert hsqrt using 1
      simp [Real.sqrt_sq hnx.le]; field_simp [hnx.ne']
    have hinv := hnorm_d.inv (by simpa using hnx.ne')
    convert hinv using 1
    simp; field_simp [hnx.ne']
  have hderiv : HasDerivAt (fun t : ℝ => unitProj (x + t • v)) Jv 0 := by
    have hsmul := hinv_norm.smul hcurve
    convert hsmul using 1
    dsimp only [Jv, u]; unfold unitProj
    simp only [zero_smul, add_zero, inner_smul_left, conj_trivial]
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 1; congr 1; field_simp [hnx.ne']
  have hrad : ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 := by
    have hix : inner ℝ u x = ‖x‖ := by
      dsimp only [u]; unfold unitProj
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      field_simp [hnx.ne']
    rw [hix]
    have hxu : ‖x‖ • u = x := by
      dsimp only [u]; unfold unitProj; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    rw [hxu, sub_self, smul_zero]
  have horth : inner ℝ u Jv = 0 := by
    dsimp only [Jv]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, hu_inner, mul_one, sub_self, mul_zero]
  have hpyth : ‖Jv‖ ^ 2 = (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (inner ℝ u v) ^ 2) := by
    dsimp only [Jv]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), mul_pow,
      norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      sq_abs, inner_smul_right, real_inner_comm v u]
    ring
  have hbd : ‖Jv‖ ≤ ‖v‖ / ‖x‖ := by
    have hsq_le : ‖Jv‖ ^ 2 ≤ (‖v‖ / ‖x‖) ^ 2 := by
      rw [hpyth, div_pow]
      have h1 : ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 ≤ ‖v‖ ^ 2 := by linarith [sq_nonneg (inner ℝ u v)]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (‖x‖⁻¹))
      have heq : (‖x‖⁻¹) ^ 2 * ‖v‖ ^ 2 = ‖v‖ ^ 2 / ‖x‖ ^ 2 := by field_simp [hnx.ne']
      linarith
    nlinarith [norm_nonneg Jv, div_nonneg (norm_nonneg v) hnx.le]
  exact ⟨hderiv, hrad, horth, hpyth, hbd⟩

end UnitProjTangent

/-! ### 4. Concrete Quantitative Witnesses (`softmax_sparsemax_unitproj_a23_witness`) -/

section Witnesses

/-- **A23 Theorem 4 (Concrete Quantitative Witnesses — Round 15 Opening)**:
1. Tight `K = 2` softmax Jacobian (`z = (0, 0), v = (1, -1)`):
   `smaxJacApp p v = (1/2, -1/2)`, `discVar p v = 1 = (1/4) (1 - (-1))²`,
   and **`√(∑ (J_p v)_i²) = (1/2) √(∑ v_i²)`** (attaining the sharp `1/2` constant!);
2. Strictly sparse `K = 3` `Sparsemax` projection of `z = (2, 3/2, 0)` onto `p = (3/4, 1/4, 0)`
   (`τ = 5/4`, exact `p 2 = 0`), strictly beating uniform `(1/3, 1/3, 1/3)` in squared distance;
3. `ℝ²` `unitProj` tangent derivative at `x = (3, 4)` killing `(3, 4)` and mapping `(-4, 3)` to
   `(-4/5, 3/5)` with exact norm `1 = ‖v‖ / ‖x‖`! -/
theorem softmax_sparsemax_unitproj_a23_witness :
    (let p := smaxVec (![0, 0] : Fin 2 → ℝ)
     let v : Fin 2 → ℝ := ![1, -1]
     smaxJacApp p v 0 = 1 / 2 ∧ smaxJacApp p v 1 = -(1 / 2) ∧
     discVar p v = 1 ∧
     Real.sqrt (∑ i : Fin 2, (smaxJacApp p v i) ^ 2) =
       (1 / 2) * Real.sqrt (∑ i : Fin 2, (v i) ^ 2)) ∧
    (let z : Fin 3 → ℝ := ![2, 3 / 2, 0]
     let p : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
     let u : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     IsSparsemaxKKT z p ∧ p 2 = 0 ∧
     ∑ i : Fin 3, (p i - z i) ^ 2 < ∑ i : Fin 3, (u i - z i) ^ 2) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
     let v : EuclideanSpace ℝ (Fin 2) := e ![-4, 3]
     let u := unitProj x
     let Jv := ‖x‖⁻¹ • (v - inner ℝ u v • u)
     ‖x‖⁻¹ • (x - inner ℝ u x • u) = 0 ∧
     Jv 0 = -(4 / 5) ∧ Jv 1 = 3 / 5 ∧ ‖Jv‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let z : Fin 2 → ℝ := ![0, 0]
    let p := smaxVec z
    let v : Fin 2 → ℝ := ![1, -1]
    have hp0 : p 0 = 1 / 2 := by
      unfold p smaxVec; simp [z, Fin.sum_univ_two]; norm_num
    have hp1 : p 1 = 1 / 2 := by
      unfold p smaxVec; simp [z, Fin.sum_univ_two]; norm_num
    have hμ : ∑ j : Fin 2, p j * v j = 0 := by
      rw [Fin.sum_univ_two, hp0, hp1]; simp [v]
    have hJ0 : smaxJacApp p v 0 = 1 / 2 := by unfold smaxJacApp; rw [hμ, hp0]; simp [v]
    have hJ1 : smaxJacApp p v 1 = -(1 / 2) := by unfold smaxJacApp; rw [hμ, hp1]; simp [v]
    have hdv : discVar p v = 1 := by
      unfold discVar; rw [Fin.sum_univ_two, hμ, hp0, hp1]; simp [v]; norm_num
    have hnorm : Real.sqrt (∑ i : Fin 2, (smaxJacApp p v i) ^ 2) =
        (1 / 2) * Real.sqrt (∑ i : Fin 2, (v i) ^ 2) := by
      have hs1 : ∑ i : Fin 2, (smaxJacApp p v i) ^ 2 = 1 / 2 := by
        rw [Fin.sum_univ_two, hJ0, hJ1]; norm_num
      have hs2 : ∑ i : Fin 2, (v i) ^ 2 = 2 := by
        rw [Fin.sum_univ_two]; simp [v]; norm_num
      rw [hs1, hs2]
      calc Real.sqrt (1 / 2) = Real.sqrt ((1 / 4) * 2) := by norm_num
        _ = Real.sqrt (1 / 4) * Real.sqrt 2 := Real.sqrt_mul (by norm_num) _
        _ = (1 / 2) * Real.sqrt 2 := by
            have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
            rw [this, Real.sqrt_sq (by norm_num)]
    exact ⟨hJ0, hJ1, hdv, hnorm⟩
  · dsimp only
    let z : Fin 3 → ℝ := ![2, 3 / 2, 0]
    let p : Fin 3 → ℝ := ![3 / 4, 1 / 4, 0]
    let u : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    have hkkt : IsSparsemaxKKT z p := by
      refine ⟨fun i => by fin_cases i <;> norm_num [p],
        by simp [p, Fin.sum_univ_three]; norm_num,
        5 / 4, fun i => by fin_cases i <;> norm_num [z, p]⟩
    have hlt : ∑ i : Fin 3, (p i - z i) ^ 2 < ∑ i : Fin 3, (u i - z i) ^ 2 := by
      simp [p, z, u, Fin.sum_univ_three]; norm_num
    exact ⟨hkkt, rfl, hlt⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let x : EuclideanSpace ℝ (Fin 2) := e ![3, 4]
    let v : EuclideanSpace ℝ (Fin 2) := e ![-4, 3]
    have hnx : ‖x‖ = 5 := by
      have hsq : ‖x‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]; norm_num
      nlinarith [norm_nonneg x]
    have hx_ne : x ≠ 0 := by intro h; rw [h, norm_zero] at hnx; norm_num at hnx
    have hixv : inner ℝ x v = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [x, v, e, dotProduct, Fin.sum_univ_two]; norm_num
    have hiuv : inner ℝ (unitProj x) v = 0 := by
      unfold unitProj; rw [inner_smul_left, conj_trivial, hixv, mul_zero]
    have ht := unitproj_tangent_jacobian hx_ne v
    have hJv0 : (‖x‖⁻¹ • (v - inner ℝ (unitProj x) v • unitProj x)) 0 = -(4 / 5) := by
      rw [hiuv, zero_smul, sub_zero, hnx]; simp [v, e]; norm_num
    have hJv1 : (‖x‖⁻¹ • (v - inner ℝ (unitProj x) v • unitProj x)) 1 = 3 / 5 := by
      rw [hiuv, zero_smul, sub_zero, hnx]; simp [v, e]; norm_num
    have hJv_norm : ‖‖x‖⁻¹ • (v - inner ℝ (unitProj x) v • unitProj x)‖ = 1 := by
      have hnv : ‖v‖ = 5 := by
        have hsq : ‖v‖ ^ 2 = 25 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, e]; norm_num
        nlinarith [norm_nonneg v]
      have hsq : ‖‖x‖⁻¹ • (v - inner ℝ (unitProj x) v • unitProj x)‖ ^ 2 =
          (‖x‖⁻¹) ^ 2 * (‖v‖ ^ 2 - (inner ℝ (unitProj x) v) ^ 2) := ht.2.2.2.1
      rw [hiuv, hnx, hnv] at hsq
      rw [hiuv, hnx]
      nlinarith [norm_nonneg ((5 : ℝ)⁻¹ • (v - (0 : ℝ) • unitProj x))]
    exact ⟨ht.2.1, hJv0, hJv1, hJv_norm⟩

end Witnesses

end TheoryLab.NNSubRiemannian
