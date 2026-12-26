import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# D13 (`D01 × D04 × A01 × A04 × M13` | Deepens `D-2`, `D-3`, `D-4`):
# `DPO` Optimal Gibbs Policy & `Z`-Cancellation, Softmax Temperature Limits & Bregman Three-Point Identity

Formalizes three foundational alignment, calibration, and mirror-descent dynamics identities:

1. **`DPO` (Rafailov et al. 2023) Exact Optimal Policy & Partition-Function Cancellation
   (`dpo_optimal_policy_and_loss`)**:
   - On any finite action space `Fin K` (`K ≥ 1`), reference policy `π_ref i > 0`, reward `r : Fin K → ℝ`,
     and KL coefficient `β > 0`, maximizes `J(π) = ∑ π_i r_i - β * ∑ π_i log(π_i / π_ref_i)` over the
     positive simplex (`π_i > 0`, `∑ π_i = 1`).
   - Defines Gibbs optimum `π*_i = π_ref_i * exp(r_i / β) / Z` (`Z = ∑ π_ref_k exp(r_k / β) > 0`).
   - Proves exact variational identity: **`J(π*) - J(π) = β * KL(π ‖ π*) ≥ 0`**, with equality
     **iff `π = π*`** (unique global maximizer!) — proved purely from `log t ≤ t - 1`!
   - Proves exact `DPO` reward inversion: `r_i = β * log(π*_i / π_ref_i) + β * log Z`, so `Z`
     **cancels identically** in every preference pair `r_w - r_l = β (log(π*_w/π_ref_w) - log(π*_l/π_ref_l))`!

2. **Softmax Temperature Scaling Order-Preservation & Extremal Limits
   (`softmax_temperature_bounds`)**:
   - For any `K ≥ 1`, logits `z : Fin K → ℝ`, temperature `τ > 0`, defines
     `tempSoftmax z τ i = exp(z_i / τ) / ∑_k exp(z_k / τ)`.
   - Proves exact positivity, sum `= 1`, **strict order preservation** `z_i < z_j ↔ p_i(τ) < p_j(τ)`
     for all `τ > 0`, **zero-temperature winner-take-all** `p_j(τ) / p_i(τ) → 0` as `τ → 0⁺`
     whenever `z_j < z_i`, and **infinite-temperature uniform limit** `p_i(τ) → 1 / K` as `τ → ∞`!

3. **Bregman Divergence Three-Point Identity (`bregman_three_point_identity`)**:
   - Over ANY real inner product space `E`, potential `ψ : E → ℝ`, and gradient field `g : E → E`,
     defines `bregmanDiv ψ g x y = ψ x - ψ y - ⟪g y, x - y⟫`.
   - Proves the exact algebraic **three-point identity** (core of mirror descent & `C06`/`E06`):
     `D_ψ(x, y) + D_ψ(y, z) - D_ψ(x, z) = ⟪g z - g y, x - y⟫`!
   - Specializes to quadratic `ψ(x) = ‖x‖² / 2, g(x) = x`, recovering `D_ψ(x, y) = ‖x - y‖² / 2`
     and the exact Euclidean Law of Cosines!

4. **Concrete Quantitative Witnesses (`dpo_temp_bregman_d13_witness`)**:
   - `2`-action `DPO` (`π_ref = (1/2, 1/2), r = (log 3, 0), β = 1`): exact `π* = (3/4, 1/4)`,
     `Z = 2`, exact `Z`-cancellation `r_0 - r_1 = log 3`, and `J(π) < J(π*)` at `π = (1/2, 1/2)`;
   - Temperature `z = (2, 0)`: relative weight `e^{-2}` at `τ = 1`, `e^{-1}` at `τ = 2`;
   - Bregman quadratic identity at `(x, y, z) = (3, 1, 0)`: `2 + 1/2 - 9/2 = -2`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `DPO` Optimal Gibbs Policy & Partition-Function Cancellation -/

section DPO

/-- KL-regularized RLHF objective `J(pi) = ∑ pi_i r_i - β * ∑ pi_i log(pi_i / pi_ref_i)`. -/
noncomputable def rlhfObj {K : ℕ} (piRef r : Fin K → ℝ) (β : ℝ) (pi : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, pi i * r i) - β * ∑ i : Fin K, pi i * Real.log (pi i / piRef i)

/-- Partition function `Z = ∑ pi_ref_k * exp(r_k / β)`. -/
noncomputable def dpoZ {K : ℕ} (piRef r : Fin K → ℝ) (β : ℝ) : ℝ :=
  ∑ k : Fin K, piRef k * Real.exp (r k / β)

/-- Optimal Gibbs / RLHF policy `pi*_i = pi_ref_i * exp(r_i / β) / Z`. -/
noncomputable def dpoOptPolicy {K : ℕ} (piRef r : Fin K → ℝ) (β : ℝ) (i : Fin K) : ℝ :=
  piRef i * Real.exp (r i / β) / dpoZ piRef r β

/-- **D13 Theorem 1 (`DPO` Exact Global Optimality via Gibbs KL & `Z`-Cancellation)**:
For any `K ≥ 1`, positive reference `∀ i, 0 < piRef i`, reward `r`, and `β > 0`:
1. `0 < dpoZ`, `∀ i, 0 < pi* i`, and `∑ i, pi* i = 1`;
2. Exact objective value `rlhfObj piRef r β pi* = β * log (dpoZ piRef r β)`;
3. Exact KL gap identity for every positive distribution `pi` (`∀ i, 0 < pi i`, `∑ i, pi i = 1`):
   **`rlhfObj piRef r β pi* - rlhfObj piRef r β pi = β * ∑ i, pi i * log (pi i / pi* i)`**,
   strictly `≥ 0` with equality **iff `pi = pi*`**!
4. **Exact `DPO` reward inversion & `Z`-cancellation**:
   `r i = β * log (pi* i / piRef i) + β * log (dpoZ piRef r β)` and
   `r w - r l = β * (log (pi* w / piRef w) - log (pi* l / piRef l))`! -/
theorem dpo_optimal_policy_and_loss {K : ℕ} (hK : 0 < K)
    (piRef r : Fin K → ℝ) (hRef : ∀ i, 0 < piRef i) {β : ℝ} (hβ : 0 < β) :
    let Z := dpoZ piRef r β
    let piStar := dpoOptPolicy piRef r β
    (0 < Z ∧ (∀ i, 0 < piStar i) ∧ ∑ i : Fin K, piStar i = 1) ∧
    (rlhfObj piRef r β piStar = β * Real.log Z) ∧
    (∀ pi : Fin K → ℝ, (∀ i, 0 < pi i) → ∑ i : Fin K, pi i = 1 →
      rlhfObj piRef r β piStar - rlhfObj piRef r β pi =
        β * ∑ i : Fin K, pi i * Real.log (pi i / piStar i) ∧
      rlhfObj piRef r β pi ≤ rlhfObj piRef r β piStar ∧
      (rlhfObj piRef r β pi = rlhfObj piRef r β piStar → pi = piStar)) ∧
    ((∀ i, r i = β * Real.log (piStar i / piRef i) + β * Real.log Z) ∧
      (∀ w l, r w - r l = β * (Real.log (piStar w / piRef w) - Real.log (piStar l / piRef l)))) := by
  intro Z piStar
  have hZpos : 0 < Z :=
    Finset.sum_pos (fun k _ => mul_pos (hRef k) (Real.exp_pos _)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hpiStar_pos : ∀ i, 0 < piStar i := fun i =>
    div_pos (mul_pos (hRef i) (Real.exp_pos _)) hZpos
  have hpiStar_sum : ∑ i : Fin K, piStar i = 1 := by
    unfold piStar dpoOptPolicy
    rw [← Finset.sum_div]
    exact div_self hZpos.ne'
  have hinv : ∀ i, r i = β * Real.log (piStar i / piRef i) + β * Real.log Z := by
    intro i
    have hlog : Real.log (piStar i / piRef i) = r i / β - Real.log Z := by
      have heq : piStar i / piRef i = Real.exp (r i / β) / Z := by
        dsimp only [piStar, dpoOptPolicy, Z]
        field_simp [(hRef i).ne', hZpos.ne']
      rw [heq, Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
    rw [hlog]; field_simp [hβ.ne']; ring
  have hopt_val : rlhfObj piRef r β piStar = β * Real.log Z := by
    unfold rlhfObj
    have hterm : ∀ i : Fin K, piStar i * r i - β * (piStar i * Real.log (piStar i / piRef i)) =
        piStar i * (β * Real.log Z) := fun i => by
      rw [hinv i]; ring
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin K, (piStar i * r i - β * (piStar i * Real.log (piStar i / piRef i)))
        = ∑ i : Fin K, piStar i * (β * Real.log Z) := Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i : Fin K, piStar i) * (β * Real.log Z) := (Finset.sum_mul ..).symm
      _ = β * Real.log Z := by rw [hpiStar_sum, one_mul]
  refine ⟨⟨hZpos, hpiStar_pos, hpiStar_sum⟩, hopt_val, ?_, ⟨hinv, ?_⟩⟩
  · intro pi hpi hpisum
    have hgap : rlhfObj piRef r β piStar - rlhfObj piRef r β pi =
        β * ∑ i : Fin K, pi i * Real.log (pi i / piStar i) := by
      rw [hopt_val]
      unfold rlhfObj
      have hconst : β * Real.log Z = ∑ i : Fin K, pi i * (β * Real.log Z) := by
        rw [← Finset.sum_mul, hpisum, one_mul]
      rw [hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsplit : Real.log (pi i / piStar i) =
          Real.log (pi i / piRef i) - Real.log (piStar i / piRef i) := by
        rw [← Real.log_div (div_pos (hpi i) (hRef i)).ne' (div_pos (hpiStar_pos i) (hRef i)).ne']
        congr 1; field_simp [(hRef i).ne', (hpiStar_pos i).ne']
      rw [hinv i, hsplit]; ring
    have hkl_term_nn : ∀ i : Fin K,
        pi i - piStar i ≤ pi i * Real.log (pi i / piStar i) := by
      intro i
      have h := Real.log_le_sub_one_of_pos (div_pos (hpiStar_pos i) (hpi i))
      have hinv_log : Real.log (piStar i / pi i) = -Real.log (pi i / piStar i) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv_log] at h
      have hmul := mul_le_mul_of_nonneg_left h (hpi i).le
      have hsimp : pi i * (piStar i / pi i - 1) = piStar i - pi i := by
        field_simp [(hpi i).ne']
      linarith
    have hkl_nn : 0 ≤ ∑ i : Fin K, pi i * Real.log (pi i / piStar i) := by
      calc (0 : ℝ) = ∑ i : Fin K, (pi i - piStar i) := by
            rw [Finset.sum_sub_distrib, hpisum, hpiStar_sum, sub_self]
        _ ≤ ∑ i : Fin K, pi i * Real.log (pi i / piStar i) :=
            Finset.sum_le_sum fun i _ => hkl_term_nn i
    refine ⟨hgap, by nlinarith, ?_⟩
    intro heq
    have hkl0 : ∑ i : Fin K, pi i * Real.log (pi i / piStar i) = 0 := by nlinarith
    have hdiff0 : ∑ i : Fin K, (pi i * Real.log (pi i / piStar i) - (pi i - piStar i)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hkl0, hpisum, hpiStar_sum]; ring
    have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      sub_nonneg.mpr (hkl_term_nn i)).mp hdiff0
    ext i
    have hi : pi i * Real.log (pi i / piStar i) = pi i - piStar i :=
      sub_eq_zero.mp (hpt0 i (Finset.mem_univ i))
    by_contra hne
    have hrat_ne : piStar i / pi i ≠ 1 := by
      intro h1; exact hne ((div_eq_one_iff_eq (hpi i).ne').mp h1).symm
    have hstrict := Real.log_lt_sub_one_of_pos (div_pos (hpiStar_pos i) (hpi i)) hrat_ne
    have hinv_log : Real.log (piStar i / pi i) = -Real.log (pi i / piStar i) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv_log] at hstrict
    have hmul := mul_lt_mul_of_pos_left hstrict (hpi i)
    have hsimp : pi i * (piStar i / pi i - 1) = piStar i - pi i := by
      field_simp [(hpi i).ne']
    linarith
  · intro w l
    rw [hinv w, hinv l]; ring

end DPO

/-! ### 2. Softmax Temperature Scaling & Extremal Limits (`A01 × A04`) -/

section TempSoftmax

/-- Temperature-scaled softmax `exp(z_i / τ) / ∑_k exp(z_k / τ)`. -/
noncomputable def tempSoftmax {K : ℕ} (z : Fin K → ℝ) (τ : ℝ) (i : Fin K) : ℝ :=
  Real.exp (z i / τ) / ∑ k : Fin K, Real.exp (z k / τ)

/-- **D13 Theorem 2 (Temperature Scaling Order-Preservation, Zero-Temp & Uniform Limits)**:
For any `K ≥ 1` and logits `z : Fin K → ℝ`:
1. Positivity & sum `= 1` for all `τ : ℝ`;
2. Strict order preservation for all `τ > 0`: `z i < z j ↔ tempSoftmax z τ i < tempSoftmax z τ j`;
3. Zero-temperature winner-take-all ratio: if `z j < z i`,
   `Tendsto (fun τ => tempSoftmax z τ j / tempSoftmax z τ i) (𝓝[>] 0) (𝓝 0)`;
4. Infinite-temperature uniform collapse:
   `Tendsto (fun τ => tempSoftmax z τ i) atTop (𝓝 (1 / (K : ℝ)))`. -/
theorem softmax_temperature_bounds {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    (∀ τ : ℝ, (∀ i, 0 < tempSoftmax z τ i) ∧ ∑ i : Fin K, tempSoftmax z τ i = 1) ∧
    (∀ τ : ℝ, 0 < τ → ∀ i j : Fin K, z i < z j ↔ tempSoftmax z τ i < tempSoftmax z τ j) ∧
    (∀ i j : Fin K, z j < z i →
      Tendsto (fun τ : ℝ => tempSoftmax z τ j / tempSoftmax z τ i) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i : Fin K, Tendsto (fun τ : ℝ => tempSoftmax z τ i) atTop (𝓝 (1 / (K : ℝ)))) := by
  have hden_pos : ∀ τ : ℝ, 0 < ∑ k : Fin K, Real.exp (z k / τ) := fun τ =>
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    exact ⟨fun i => div_pos (Real.exp_pos _) (hden_pos τ), by
      unfold tempSoftmax; rw [← Finset.sum_div]; exact div_self (hden_pos τ).ne'⟩
  · intro τ hτ i j
    unfold tempSoftmax
    rw [div_lt_div_iff_of_pos_right (hden_pos τ), Real.exp_lt_exp, div_lt_div_iff_of_pos_right hτ]
  · intro i j hji
    have hrew : ∀ τ : ℝ, tempSoftmax z τ j / tempSoftmax z τ i =
        Real.exp ((z j - z i) / τ) := fun τ => by
      unfold tempSoftmax
      rw [div_div_div_cancel_right₀ (hden_pos τ).ne', ← Real.exp_sub]
      congr 1; ring
    simp_rw [hrew]
    have hneg : z j - z i < 0 := by linarith
    have hinv : Tendsto (fun τ : ℝ => τ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have harg : Tendsto (fun τ : ℝ => (z j - z i) / τ) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg hneg
    exact Real.tendsto_exp_atBot.comp harg
  · intro i
    have hlim_k : ∀ k : Fin K, Tendsto (fun τ : ℝ => Real.exp (z k / τ)) atTop (𝓝 1) := fun k => by
      have h0 : Tendsto (fun τ : ℝ => z k / τ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using Real.continuous_exp.continuousAt.tendsto.comp h0
    have hsum : Tendsto (fun τ : ℝ => ∑ k : Fin K, Real.exp (z k / τ)) atTop (𝓝 (K : ℝ)) := by
      simpa [Finset.sum_const, Fintype.card_fin] using
        tendsto_finset_sum Finset.univ (fun k _ => hlim_k k)
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (hlim_k i).div hsum hKne

end TempSoftmax

/-! ### 3. Bregman Divergence Three-Point Identity (`C06 × E06 × O02`) -/

section Bregman

/-- Bregman divergence `D_ψ(x, y) = ψ x - ψ y - ⟪g y, x - y⟫` associated with potential `ψ` and
gradient map `g`. -/
def bregmanDiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (g : E → E) (x y : E) : ℝ :=
  ψ x - ψ y - inner ℝ (g y) (x - y)

/-- **D13 Theorem 3 (Exact Bregman Three-Point Identity & Euclidean Law of Cosines)**:
1. For ANY real inner product space `E`, potential `ψ`, gradient map `g`, and points `x, y, z : E`:
   **`D_ψ(x, y) + D_ψ(y, z) - D_ψ(x, z) = ⟪g z - g y, x - y⟫`**;
2. Specializing to `ψ(x) = ‖x‖² / 2` and `g(x) = x`, proves `D_ψ(x, y) = ‖x - y‖² / 2` and
   recovers the exact Euclidean Law of Cosines `‖x - y‖² + ‖y - z‖² - ‖x - z‖² = 2 ⟪z - y, x - y⟫`! -/
theorem bregman_three_point_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (g : E → E) (x y z : E) :
    (bregmanDiv ψ g x y + bregmanDiv ψ g y z - bregmanDiv ψ g x z =
      inner ℝ (g z - g y) (x - y)) ∧
    (let ψq : E → ℝ := fun u => ‖u‖ ^ 2 / 2;
      bregmanDiv ψq id x y = ‖x - y‖ ^ 2 / 2 ∧
      ‖x - y‖ ^ 2 + ‖y - z‖ ^ 2 - ‖x - z‖ ^ 2 = 2 * inner ℝ (z - y) (x - y)) := by
  have h3pt : ∀ (ψ' : E → ℝ) (g' : E → E),
      bregmanDiv ψ' g' x y + bregmanDiv ψ' g' y z - bregmanDiv ψ' g' x z =
        inner ℝ (g' z - g' y) (x - y) := fun ψ' g' => by
    unfold bregmanDiv
    have hsplit : x - z = (x - y) + (y - z) := by abel
    rw [hsplit, inner_add_right, inner_sub_left]
    ring
  refine ⟨h3pt ψ g, ?_⟩
  intro ψq
  have hb_eq : ∀ u v : E, bregmanDiv ψq id u v = ‖u - v‖ ^ 2 / 2 := fun u v => by
    unfold bregmanDiv ψq
    have hns := norm_sub_sq_real u v
    have hinner : inner ℝ v (u - v) = inner ℝ u v - ‖v‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    dsimp only [id_eq]
    rw [hinner, hns]; ring
  refine ⟨hb_eq x y, ?_⟩
  have hq := h3pt ψq id
  rw [hb_eq x y, hb_eq y z, hb_eq x z] at hq
  dsimp only [id_eq] at hq
  linarith

end Bregman

/-! ### 4. Concrete Quantitative Witnesses (`dpo_temp_bregman_d13_witness`) -/

section Witnesses

/-- **D13 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `2`-action `DPO` (`pi_ref = (1/2, 1/2), r = (log 3, 0), β = 1`): exact `Z = 2`,
   `pi* = (3/4, 1/4)`, `Z`-cancellation `r_0 - r_1 = log 3`, and `J(pi_ref) < J(pi*)`;
2. Temperature softmax (`z = (2, 0)`): ratio `e^{-2}` at `τ = 1`, `e^{-1}` at `τ = 2`;
3. Quadratic Bregman three-point identity at `(3, 1, 0) : ℝ`: `2 + 1/2 - 9/2 = -2`. -/
theorem dpo_temp_bregman_d13_witness :
    (let piRef : Fin 2 → ℝ := fun _ => 1 / 2
      let r : Fin 2 → ℝ := ![Real.log 3, 0]
      dpoZ piRef r 1 = 2 ∧
      dpoOptPolicy piRef r 1 ⟨0, by norm_num⟩ = 3 / 4 ∧
      dpoOptPolicy piRef r 1 ⟨1, by norm_num⟩ = 1 / 4 ∧
      rlhfObj piRef r 1 piRef < rlhfObj piRef r 1 (dpoOptPolicy piRef r 1)) ∧
    (let z : Fin 2 → ℝ := ![2, 0];
      tempSoftmax z 1 ⟨1, by norm_num⟩ / tempSoftmax z 1 ⟨0, by norm_num⟩ = Real.exp (-2) ∧
      tempSoftmax z 2 ⟨1, by norm_num⟩ / tempSoftmax z 2 ⟨0, by norm_num⟩ = Real.exp (-1)) ∧
    (bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 = 2 ∧
      bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 1 + bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 1 0 -
        bregmanDiv (fun u : ℝ => u ^ 2 / 2) id 3 0 = -2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro piRef r
    have hZ : dpoZ piRef r 1 = 2 := by
      simp [dpoZ, piRef, r, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      norm_num
    have hp0 : dpoOptPolicy piRef r 1 ⟨0, by norm_num⟩ = 3 / 4 := by
      unfold dpoOptPolicy; rw [hZ]
      simp [piRef, r, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
    have hp1 : dpoOptPolicy piRef r 1 ⟨1, by norm_num⟩ = 1 / 4 := by
      unfold dpoOptPolicy; rw [hZ]
      simp [piRef, r]; norm_num
    have hdpo := dpo_optimal_policy_and_loss (by norm_num : 0 < 2) piRef r
      (fun _ => by simp [piRef]) (by norm_num : (0 : ℝ) < 1)
    have hle := (hdpo.2.2.1 piRef (fun _ => by simp [piRef])
      (by simp [piRef])).2.1
    have hne : rlhfObj piRef r 1 piRef ≠ rlhfObj piRef r 1 (dpoOptPolicy piRef r 1) := by
      intro heq
      have hpeq := (hdpo.2.2.1 piRef (fun _ => by simp [piRef])
        (by simp [piRef])).2.2 heq
      have := congr_fun hpeq ⟨0, by norm_num⟩
      rw [hp0] at this; simp [piRef] at this; norm_num at this
    exact ⟨hZ, hp0, hp1, lt_of_le_of_ne hle hne⟩
  · intro z
    constructor
    · unfold tempSoftmax
      have hpos : 0 < ∑ k : Fin 2, Real.exp (z k / 1) :=
        Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
      rw [div_div_div_cancel_right₀ hpos.ne', ← Real.exp_sub]; simp [z]
    · unfold tempSoftmax
      have hpos : 0 < ∑ k : Fin 2, Real.exp (z k / 2) :=
        Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
      rw [div_div_div_cancel_right₀ hpos.ne', ← Real.exp_sub]; simp [z]
  · refine ⟨by unfold bregmanDiv; simp; norm_num, by unfold bregmanDiv; simp; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
