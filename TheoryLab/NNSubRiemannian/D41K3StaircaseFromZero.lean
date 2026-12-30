import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D40GeneralKStaircaseGD

/-!
# D41 (`D-1` | `D38 × D40`):
# Exact General-`K` Staircase Balance Identity & End-to-End `K = 3`
# Simultaneous Discrete GD Convergence From Exact Zero `(0, 0, 0)`

Closes the `K = 3` Phase-1 escape gap of `FRAMEWORK.md` **`D-1`** (*"open: general `K ≥ 3`
Phase-1 escape from exact zero `(0, ..., 0)` into `{L ≤ δ² / 2}`"*), directly reusing
`D38Staircase` (`prefixProdW`, `staircaseLoss`, `stairNegGrad`, `leapLoss`, `leap_zero_trap`,
`staircase_pop_loss_exact`) and `D40Staircase` (`stairGDStep`, `stairNegGrad_eq_prev_mul_rem`,
`staircase_sublevel_global_exp_conv`, `staircase_unique_crit_pt_ones`):

1. **Exact All-`K` Staircase Coordinate-Energy Balance Law**
   (`staircase_coord_energy_eq`, `staircase_adj_balance_diff`):
   For ALL `K : ℕ`, ANY targets `α`, ANY `w`, and ANY adjacent indices `i, i + 1`:
   - `w_i * stairNegGrad α w i = ∑_{m ≥ i} (α_m - p_m(w)) * p_m(w)`;
   - `w_i * stairNegGrad α w i - w_{i+1} * stairNegGrad α w (i + 1) = (α_i - p_i(w)) * p_i(w)`!
   (Exact continuous-time balance ODE `d/dt (½(w_i² - w_{i+1}²)) = (α_i - p_i) p_i`!)

2. **Exact `K = 3` Gradient Formulas & 3-Phase Analytic Barrier**:
   - `k3_grad_exact`: Explicit exact match of `D38Staircase.stairNegGrad 1 w` on `Fin 3`;
   - `k3_phase1_step`: On `InK3Phase1` (`0 ≤ w₂ ≤ w₁ ≤ w₀ ≤ 1`, `w₁ ≤ 4/5`, `w₀ - w₁ ≤ 51/100`,
     `w₂ ≥ w₁² / 2 - 3 η w₁`) for ANY `0 < η ≤ 1/512`, proves exact preservation of all
     ordering & polynomial barriers AND uniform progress `g₀ ≥ 4/25`;
   - `k3_phase2_step`: On `InK3Phase2` (`1 ≤ w₀`, `w₀ - w₁ ≤ 51/100`, `0 ≤ w₂ ≤ w₁ ≤ 7/10`,
     `w₂ ≥ w₁² / 2 - 3 η w₁`) for ANY `0 < η ≤ 1/512`, proves exact preservation AND uniform
     progress `g₁ ≥ 3/20`;
   - `k3_handoff_loss_le` & `k3_handoff_1b_loss_le`: At `w₁ ≥ 7/10, w₀ ∈ [1, 122/100]` OR
     `w₀, w₁ ∈ [4/5, 1 + 3η]` (with `w₂ ≥ w₁²/2 - 3η w₁`), proves `staircaseLoss 1 w ≤ (19/20)² / 2`!

3. **End-to-End `K = 3` Simultaneous Discrete GD From Exact Zero (`staircase_k3_gd_from_zero`)**:
   Composing Phases 1 + 2 directly into `D40Staircase.staircase_sublevel_global_exp_conv`
   (`δ = 19/20`), proves there exist explicit `C_PL, η₀ > 0` such that for ALL `0 < η ≤ η₀`,
   starting from exact zero `w⁽⁰⁾ = (0, 0, 0)`:
   - Finite Phase-1+2 crossing `T ≤ 12 / η + 2` keeping causal ordering `0 ≤ w₂ ≤ w₁ ≤ w₀`!
   - Sublevel capture `L(w_T) ≤ (19/20)² / 2`;
   - Global geometric convergence `L(w_{T + s}) ≤ (1 - η / (2 C_PL))^s * (19/20)² / 2 → 0`;
   - Coordinatewise convergence `w_t → (1, 1, 1)` (learning `x₀`, `x₀ x₁`, and `x₀ x₁ x₂`
     simultaneously from exact zero!).

4. **Concrete Witness (`d41_k3_staircase_from_zero_witness`)**:
   Contrasts `K = 3` staircase on `Bool³` (exact crossing + geometric convergence to `(1, 1, 1)`)
   against pure leap-3 parity `χ_{[3]}` (permanently trapped at `0` via `D38Staircase.leap_zero_trap`,
   and `Ω(ε⁻¹)` saddle lower bound via `D38Staircase.leap_gd_powerlaw_saddle_lower`!), plus exact
   `K = 3` balance-difference identity witness.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.D41K3Staircase

/-! ### 1. Exact All-`K` Staircase Coordinate-Energy Balance Law -/

/-- Exact coordinate-energy identity: `w_i * stairNegGrad α w i = ∑_{m ≥ i} (α_m - p_m) * p_m`
for ALL `K : ℕ`, targets `α`, weights `w`, and indices `i : Fin K`. -/
theorem staircase_coord_energy_eq {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    w i * D38Staircase.stairNegGrad α w i =
      ∑ m : Fin K, if i.val ≤ m.val then (α m - D38Staircase.prefixProdW w m.val) *
        D38Staircase.prefixProdW w m.val else 0 := by
  dsimp only [D38Staircase.stairNegGrad]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases him : i.val ≤ m.val
  · simp only [him, ↓reduceIte]
    have hprod : w i * D38Staircase.prodExcept w m.val i = D38Staircase.prefixProdW w m.val := by
      dsimp only [D38Staircase.prodExcept, D38Staircase.prefixProdW]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ m.val then w j else 1)
          (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
          (fun j : Fin K => if j.val ≤ m.val ∧ j ≠ i then w j else 1) (Finset.mem_univ i)]
      simp only [him, ↓reduceIte, ne_eq, not_true_eq_false, and_false, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hne]
    calc w i * ((α m - D38Staircase.prefixProdW w m.val) * D38Staircase.prodExcept w m.val i)
        = (α m - D38Staircase.prefixProdW w m.val) * (w i * D38Staircase.prodExcept w m.val i) := by ring
      _ = (α m - D38Staircase.prefixProdW w m.val) * D38Staircase.prefixProdW w m.val := by rw [hprod]
  · simp [him]

/-- **D41 Theorem 1 (Exact All-`K` Adjacent Balance-Difference Identity)**:
For ALL `K : ℕ`, targets `α`, weights `w`, and adjacent indices `i, i + 1 < K`:
`w_i * g_i - w_{i+1} * g_{i+1} = (α_i - p_i(w)) * p_i(w)`.
In continuous-time gradient flow, `d/dt (½ (w_i² - w_{i+1}²)) = (α_i - p_i) p_i` —
so whenever `p_i ≤ α_i`, `w_i² - w_{i+1}²` is monotonically non-decreasing! -/
theorem staircase_adj_balance_diff {K : ℕ} (α w : Fin K → ℝ) (i : Fin K)
    (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    w i * D38Staircase.stairNegGrad α w i - w i1 * D38Staircase.stairNegGrad α w i1 =
      (α i - D38Staircase.prefixProdW w i.val) * D38Staircase.prefixProdW w i.val := by
  intro i1
  rw [staircase_coord_energy_eq, staircase_coord_energy_eq, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · have hno : ¬ i1.val ≤ i.val := by dsimp only [i1]; omega
    simp [hno]
  · intro m _ hm
    have hne : m.val ≠ i.val := fun h => hm (Fin.ext h)
    by_cases hle : i.val ≤ m.val
    · have hle1 : i1.val ≤ m.val := by dsimp only [i1]; omega
      simp [hle, hle1]
    · have hno1 : ¬ i1.val ≤ m.val := by dsimp only [i1]; omega
      simp [hle, hno1]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact `K = 3` gradient and loss formulas matching `D38Staircase`. -/
theorem k3_grad_and_loss_exact (w : Fin 3 → ℝ) :
    let w0 := w 0; let w1 := w 1; let w2 := w 2
    let p1 := w0 * w1; let p2 := p1 * w2
    let r1 := (1 - p1) + w2 * (1 - p2)
    D38Staircase.staircaseLoss (fun _ => 1) w =
      (1 / 2 : ℝ) * ((1 - w0) ^ 2 + (1 - p1) ^ 2 + (1 - p2) ^ 2) ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 0 = (1 - w0) + w1 * r1 ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 1 = w0 * r1 ∧
    D38Staircase.stairNegGrad (fun _ => 1) w 2 = p1 * (1 - p2) := by
  intro w0 w1 w2 p1 p2 r1
  have hp0 : D38Staircase.prefixProdW w 0 = w0 := by
    simp [D38Staircase.prefixProdW, Fin.prod_univ_three, w0]
  have hp1 : D38Staircase.prefixProdW w 1 = p1 := by
    simp [D38Staircase.prefixProdW, Fin.prod_univ_three, w0, w1, p1]
  have hp2 : D38Staircase.prefixProdW w 2 = p2 := by
    simp [D38Staircase.prefixProdW, Fin.prod_univ_three, w0, w1, w2, p1, p2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [D38Staircase.staircaseLoss, Fin.sum_univ_three, hp0, hp1, hp2]; ring
  · simp [D38Staircase.stairNegGrad, D38Staircase.prodExcept, Fin.sum_univ_three,
      Fin.prod_univ_three, hp0, hp1, hp2, w0, w1, w2, p1, p2, r1]; ring
  · simp [D38Staircase.stairNegGrad, D38Staircase.prodExcept, Fin.sum_univ_three,
      Fin.prod_univ_three, hp0, hp1, hp2, w0, w1, w2, p1, p2, r1]; ring
  · simp [D38Staircase.stairNegGrad, D38Staircase.prodExcept, Fin.sum_univ_three,
      Fin.prod_univ_three, hp0, hp1, hp2, w0, w1, w2, p1, p2, r1]; ring

/-! ### 2. Analytic 3-Phase Barrier for `K = 3` Discrete GD From Exact Zero -/

/-- Phase-1 invariant (`0 ≤ w₂ ≤ w₁ ≤ w₀ ≤ 1`, `w₁ ≤ 4/5`, linear lag `w₀ - w₁ ≤ 51/100`,
quadratic barrier `w₂ ≥ w₁² / 2 - 3 η w₁`). -/
def InK3Phase1 (η : ℝ) (w : Fin 3 → ℝ) : Prop :=
  0 ≤ w 2 ∧ w 2 ≤ w 1 ∧ w 1 ≤ w 0 ∧ w 0 ≤ 1 ∧ w 1 ≤ 4 / 5 ∧
  w 0 - w 1 ≤ 51 / 100 ∧
  w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2

/-- Phase-2 invariant (`1 ≤ w₀`, `w₀ - w₁ ≤ 51/100`, `0 ≤ w₂ ≤ w₁ ≤ 7/10`,
`w₂ ≥ w₁² / 2 - 3 η w₁`). -/
def InK3Phase2 (η : ℝ) (w : Fin 3 → ℝ) : Prop :=
  1 ≤ w 0 ∧ w 0 - w 1 ≤ 51 / 100 ∧
  0 ≤ w 2 ∧ w 2 ≤ w 1 ∧ w 1 ≤ 7 / 10 ∧
  w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2

/-- Shared 1-step preservation of the quadratic barrier `w₂ ≥ w₁² / 2 - 3 η w₁`. -/
private lemma quad_barrier_step {η w0 w1 w2 : ℝ}
    (hη0 : 0 < η) (hw0_nn : 0 ≤ w0) (hw1_nn : 0 ≤ w1) (hw1_le : w1 ≤ w0)
    (hw1_le1 : w1 ≤ 1) (hw2_nn : 0 ≤ w2) (hp2_le1 : w0 * w1 * w2 ≤ 1)
    (hp1_le1 : w0 * w1 ≤ 1) (hbar : w1 ^ 2 / 2 - 3 * η * w1 ≤ w2)
    (hg1_le3 : w0 * ((1 - w0 * w1) + w2 * (1 - w0 * w1 * w2)) ≤ 3) :
    let p1 := w0 * w1
    let p2 := p1 * w2
    let g1 := w0 * ((1 - p1) + w2 * (1 - p2))
    let g2 := p1 * (1 - p2)
    (w1 + η * g1) ^ 2 / 2 - 3 * η * (w1 + η * g1) ≤ w2 + η * g2 := by
  intro p1 p2 g1 g2
  have hg1_nn : 0 ≤ g1 := mul_nonneg hw0_nn (add_nonneg (by linarith) (mul_nonneg hw2_nn (by linarith)))
  have hg2_nn : 0 ≤ g2 := mul_nonneg (mul_nonneg hw0_nn hw1_nn) (by linarith)
  have hquad_term : 0 ≤ η ^ 2 * (3 * g1 - g1 ^ 2 / 2) :=
    mul_nonneg (sq_nonneg η) (by nlinarith)
  have hdiff_id : (w2 + η * g2) - ((w1 + η * g1) ^ 2 / 2 - 3 * η * (w1 + η * g1)) =
      (w2 - w1 ^ 2 / 2 + 3 * η * w1) + η * (g2 - w1 * g1) + η ^ 2 * (3 * g1 - g1 ^ 2 / 2) := by
    ring
  rw [← sub_nonneg, hdiff_id]
  rcases le_or_gt w2 (w1 ^ 2 / 2) with hle | hgt
  · have hw2_le_half : w2 ≤ 1 / 2 := by nlinarith
    have hw2_le_p1 : w2 ≤ p1 / 2 := by dsimp only [p1]; nlinarith
    have hg_diff : 0 ≤ g2 - w1 * g1 := by
      have hid : g2 - w1 * g1 = p1 * (p1 * (1 - w2) - w2 * (1 - p2)) := by
        dsimp only [g1, g2, p1, p2]; ring
      rw [hid]
      refine mul_nonneg (mul_nonneg hw0_nn hw1_nn) ?_
      have hp1_nn : 0 ≤ p1 := mul_nonneg hw0_nn hw1_nn
      have hp2_nn : 0 ≤ p2 := mul_nonneg hp1_nn hw2_nn
      nlinarith
    nlinarith [mul_nonneg hη0.le hg_diff]
  · have hlin : 0 ≤ η * (g2 - w1 * g1) + 3 * η * w1 := by
      have : η * (g2 - w1 * g1) + 3 * η * w1 = η * (g2 + w1 * (3 - g1)) := by ring
      rw [this]
      exact mul_nonneg hη0.le (add_nonneg hg2_nn (mul_nonneg hw1_nn (by linarith)))
    linarith

/-- **D41 Lemma 2a (Phase-1 Step Invariance & Uniform Progress `g₀ ≥ 4/25`)**:
For ANY `0 < η ≤ 1/512`, `InK3Phase1 η w` ensures `0 ≤ g₂, g₁, g₀ ≤ 3`, uniform progress
`g₀ ≥ 4/25`, and preserves `0 ≤ w₂' ≤ w₁' ≤ w₀'`, `w₀' - w₁' ≤ 51/100`, `w₂' ≥ w₁'²/2 - 3η w₁'`. -/
theorem k3_phase1_step {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw : InK3Phase1 η w) :
    let w' := D40Staircase.stairGDStep (fun _ => 1) η w
    let g0 := D38Staircase.stairNegGrad (fun _ => 1) w 0
    let g1 := D38Staircase.stairNegGrad (fun _ => 1) w 1
    let g2 := D38Staircase.stairNegGrad (fun _ => 1) w 2
    (4 / 25 : ℝ) ≤ g0 ∧ g0 ≤ 3 ∧ 0 ≤ g1 ∧ g1 ≤ 2 ∧ 0 ≤ g2 ∧ g2 ≤ 1 ∧
    w 0 ≤ w' 0 ∧ w 1 ≤ w' 1 ∧ w 2 ≤ w' 2 ∧
    0 ≤ w' 2 ∧ w' 2 ≤ w' 1 ∧ w' 1 ≤ w' 0 ∧
    w' 0 - w' 1 ≤ 51 / 100 ∧
    w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2 := by
  intro w' g0 g1 g2
  rcases hw with ⟨hw2_nn, hw21, hw10, hw01, hw1_hi, hlag, hbar⟩
  have hge := k3_grad_and_loss_exact w
  set w0 := w 0; set w1 := w 1; set w2 := w 2
  set p1 := w0 * w1; set p2 := p1 * w2
  set r1 := (1 - p1) + w2 * (1 - p2)
  have hg0_eq : g0 = (1 - w0) + w1 * r1 := hge.2.1
  have hg1_eq : g1 = w0 * r1 := hge.2.2.1
  have hg2_eq : g2 = p1 * (1 - p2) := hge.2.2.2
  have hw1_nn : 0 ≤ w1 := hw2_nn.trans hw21
  have hw0_nn : 0 ≤ w0 := hw1_nn.trans hw10
  have hw1_le1 : w1 ≤ 1 := hw10.trans hw01
  have hw2_le1 : w2 ≤ 1 := hw21.trans hw1_le1
  have hp1_nn : 0 ≤ p1 := mul_nonneg hw0_nn hw1_nn
  have hp1_le1 : p1 ≤ 1 := by dsimp only [p1]; nlinarith only [hw0_nn, hw01, hw1_nn, hw1_le1]
  have hp2_nn : 0 ≤ p2 := mul_nonneg hp1_nn hw2_nn
  have hp2_le1 : p2 ≤ 1 := by dsimp only [p2]; nlinarith only [hp1_nn, hp1_le1, hw2_nn, hw2_le1]
  have hr1_nn : 0 ≤ r1 := add_nonneg (by linarith) (mul_nonneg hw2_nn (by linarith))
  have hr1_le2 : r1 ≤ 2 := by dsimp only [r1]; nlinarith only [hp1_nn, hw2_nn, hw2_le1, hp2_nn]
  have hg0_hi : g0 ≤ 3 := by rw [hg0_eq]; nlinarith only [hw0_nn, hw1_nn, hw1_le1, hr1_nn, hr1_le2]
  have hg1_nn : 0 ≤ g1 := by rw [hg1_eq]; exact mul_nonneg hw0_nn hr1_nn
  have hg1_hi : g1 ≤ 2 := by rw [hg1_eq]; nlinarith only [hw0_nn, hw01, hr1_nn, hr1_le2]
  have hg2_nn : 0 ≤ g2 := by rw [hg2_eq]; exact mul_nonneg hp1_nn (by linarith)
  have hg2_hi : g2 ≤ 1 := by rw [hg2_eq]; nlinarith only [hp1_nn, hp1_le1, hp2_nn, hp2_le1]
  have hg0_lo : (4 / 25 : ℝ) ≤ g0 := by
    rw [hg0_eq]
    rcases le_or_gt w0 (4 / 5) with hle | hgt
    · nlinarith only [hle, hw1_nn, hr1_nn]
    · have hw1_lo : (29 / 100 : ℝ) ≤ w1 := by linarith
      have hp1_le_w1 : p1 ≤ w1 := by
        dsimp only [p1]
        have := mul_le_mul_of_nonneg_right hw01 hw1_nn
        linarith
      have hquad : (4 / 25 : ℝ) ≤ w1 * (1 - w1) := by
        have hfac : 0 ≤ (w1 - 1 / 5) * (4 / 5 - w1) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [hfac]
      have hr1_lo : 1 - w1 ≤ r1 := by
        dsimp only [r1]
        linarith [hp1_le_w1, mul_nonneg hw2_nn (show 0 ≤ 1 - p2 by linarith)]
      have hmul : w1 * (1 - w1) ≤ w1 * r1 := mul_le_mul_of_nonneg_left hr1_lo hw1_nn
      linarith [hw01, hquad, hmul]
  have hg0_nn : 0 ≤ g0 := by linarith
  have hw0'_eq : w' 0 = w0 + η * g0 := rfl
  have hw1'_eq : w' 1 = w1 + η * g1 := rfl
  have hw2'_eq : w' 2 = w2 + η * g2 := rfl
  have hw0_inc : w0 ≤ w' 0 := by rw [hw0'_eq]; linarith [mul_nonneg hη0.le hg0_nn]
  have hw1_inc : w1 ≤ w' 1 := by rw [hw1'_eq]; linarith [mul_nonneg hη0.le hg1_nn]
  have hw2_inc : w2 ≤ w' 2 := by rw [hw2'_eq]; linarith [mul_nonneg hη0.le hg2_nn]
  have h10' : w' 1 ≤ w' 0 := by
    rw [hw0'_eq, hw1'_eq, ← sub_nonneg]
    have hid : (w0 + η * g0) - (w1 + η * g1) = (w0 - w1) * (1 - η * r1) + η * (1 - w0) := by
      rw [hg0_eq, hg1_eq]; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith only [hw10]) (by nlinarith only [hη0, hη_hi, hr1_nn, hr1_le2])) (mul_nonneg hη0.le (by linarith only [hw01]))
  have h21' : w' 2 ≤ w' 1 := by
    rw [hw1'_eq, hw2'_eq, ← sub_nonneg]
    have hid : (w1 + η * g1) - (w2 + η * g2) =
        (w1 - w2) * (1 - η * w0 * (1 - p2)) + η * w0 * (1 - p1) := by
      rw [hg1_eq, hg2_eq]; dsimp only [r1, p1, p2]; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith only [hw21]) (by
        have hw0η : η * w0 ≤ 1 := by nlinarith only [hη0, hη_hi, hw0_nn, hw01]
        have hm : (η * w0) * (1 - p2) ≤ 1 * 1 := mul_le_mul hw0η (by linarith only [hp2_nn]) (by linarith only [hp2_le1]) (by norm_num)
        linarith only [hm]))
      (mul_nonneg (mul_nonneg hη0.le hw0_nn) (by linarith only [hp1_le1]))
  have hlag' : w' 0 - w' 1 ≤ 51 / 100 := by
    rw [hw0'_eq, hw1'_eq]
    rcases le_or_gt (w0 - w1) (1 / 2) with hle | hgt
    · nlinarith only [hle, hη0, hη_hi, hg0_hi, hg1_nn]
    · have hw0_lo : (1 / 2 : ℝ) ≤ w0 := by linarith
      have hp1_ub : p1 ≤ w0 * (w0 - 1 / 2) := by dsimp only [p1]; nlinarith only [hw0_nn, hgt]
      have hr1_lb : 1 - w0 * (w0 - 1 / 2) ≤ r1 := by
        dsimp only [r1]; linarith [hp1_ub, mul_nonneg hw2_nn (show 0 ≤ 1 - p2 by linarith)]
      have hhalf : 1 - w0 ≤ (1 / 2) * r1 := by
        have hpoly : 0 ≤ (2 * w0 - 1) * (2 - w0) := mul_nonneg (by linarith) (by linarith)
        nlinarith only [hpoly, hr1_lb]
      have hg_diff : g0 - g1 ≤ 0 := by
        have hid : g0 - g1 = (1 - w0) - (w0 - w1) * r1 := by rw [hg0_eq, hg1_eq]; ring
        rw [hid]; nlinarith only [hhalf, hgt, hr1_nn]
      nlinarith only [hlag, hη0, hg_diff]
  have hbar' : w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2 := by
    rw [hw1'_eq, hw2'_eq, hg1_eq, hg2_eq]
    exact quad_barrier_step hη0 hw0_nn hw1_nn hw10 hw1_le1 hw2_nn hp2_le1 hp1_le1 hbar
      (by rw [hg1_eq] at hg1_hi; linarith only [hg1_hi])
  exact ⟨hg0_lo, hg0_hi, hg1_nn, hg1_hi, hg2_nn, hg2_hi,
    hw0_inc, hw1_inc, hw2_inc, hw2_nn.trans hw2_inc, h21', h10', hlag', hbar'⟩

/-- **D41 Lemma 2b (Phase-2 Step Invariance & Uniform Progress `g₁ ≥ 3/20`)**:
For ANY `0 < η ≤ 1/512`, `InK3Phase2 η w` ensures `w₀ ≤ 121/100`, `p₁ ≤ 847/1000 < 1`,
`3/20 ≤ g₁ ≤ 3`, `0 ≤ g₂ ≤ 1`, `g₀ ≤ 3`, and preserves `1 ≤ w₀'`, `w₀' - w₁' ≤ 51/100`,
`0 ≤ w₂' ≤ w₁'`, and `w₂' ≥ w₁'² / 2 - 3 η w₁'`. -/
theorem k3_phase2_step {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw : InK3Phase2 η w) :
    let w' := D40Staircase.stairGDStep (fun _ => 1) η w
    let g0 := D38Staircase.stairNegGrad (fun _ => 1) w 0
    let g1 := D38Staircase.stairNegGrad (fun _ => 1) w 1
    let g2 := D38Staircase.stairNegGrad (fun _ => 1) w 2
    w 0 ≤ 121 / 100 ∧ g0 ≤ 3 ∧ (3 / 20 : ℝ) ≤ g1 ∧ g1 ≤ 3 ∧ 0 ≤ g2 ∧ g2 ≤ 1 ∧
    1 ≤ w' 0 ∧ w' 0 - w' 1 ≤ 51 / 100 ∧
    0 ≤ w' 2 ∧ w' 2 ≤ w' 1 ∧ w' 1 ≤ w' 0 ∧
    w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2 := by
  intro w' g0 g1 g2
  rcases hw with ⟨hw0_lo, hlag, hw2_nn, hw21, hw1_hi, hbar⟩
  have hge := k3_grad_and_loss_exact w
  set w0 := w 0; set w1 := w 1; set w2 := w 2
  set p1 := w0 * w1; set p2 := p1 * w2
  set r1 := (1 - p1) + w2 * (1 - p2)
  have hg0_eq : g0 = (1 - w0) + w1 * r1 := hge.2.1
  have hg1_eq : g1 = w0 * r1 := hge.2.2.1
  have hg2_eq : g2 = p1 * (1 - p2) := hge.2.2.2
  have hw0_hi : w0 ≤ 121 / 100 := by linarith
  have hw1_lo : (49 / 100 : ℝ) ≤ w1 := by linarith
  have hw1_nn : 0 ≤ w1 := by linarith
  have hw0_nn : 0 ≤ w0 := by linarith
  have hw1_le_w0 : w1 ≤ w0 := by linarith
  have hw1_le1 : w1 ≤ 1 := by linarith
  have hw2_le : w2 ≤ 7 / 10 := hw21.trans hw1_hi
  have hp1_nn : 0 ≤ p1 := mul_nonneg hw0_nn hw1_nn
  have hp1_hi : p1 ≤ 847 / 1000 := by dsimp only [p1]; nlinarith only [hw0_nn, hw0_hi, hw1_nn, hw1_hi]
  have hp1_le1 : p1 ≤ 1 := by linarith
  have hp2_nn : 0 ≤ p2 := mul_nonneg hp1_nn hw2_nn
  have hp2_hi : p2 ≤ 1 := by dsimp only [p2]; nlinarith only [hp1_nn, hp1_hi, hw2_nn, hw2_le]
  have hr1_lo : (153 / 1000 : ℝ) ≤ r1 := by dsimp only [r1]; linarith [hp1_hi, mul_nonneg hw2_nn (show 0 ≤ 1 - p2 by linarith)]
  have hr1_hi : r1 ≤ 17 / 10 := by dsimp only [r1]; nlinarith only [hp1_nn, hw2_nn, hw2_le, hp2_nn]
  have hg0_hi : g0 ≤ 3 := by rw [hg0_eq]; nlinarith only [hw0_lo, hw1_nn, hw1_hi, hr1_lo, hr1_hi]
  have hg1_lo : (3 / 20 : ℝ) ≤ g1 := by rw [hg1_eq]; nlinarith only [hw0_lo, hr1_lo]
  have hg1_hi : g1 ≤ 3 := by rw [hg1_eq]; nlinarith only [hw0_nn, hw0_hi, hr1_lo, hr1_hi]
  have hg2_nn : 0 ≤ g2 := by rw [hg2_eq]; exact mul_nonneg hp1_nn (by linarith)
  have hg2_hi : g2 ≤ 1 := by rw [hg2_eq]; nlinarith only [hp1_nn, hp1_le1, hp2_nn, hp2_hi]
  have hw0'_eq : w' 0 = w0 + η * g0 := rfl
  have hw1'_eq : w' 1 = w1 + η * g1 := rfl
  have hw2'_eq : w' 2 = w2 + η * g2 := rfl
  have hw0'_lo : 1 ≤ w' 0 := by
    rw [hw0'_eq]
    rcases le_or_gt w0 (107 / 100) with hle | hgt
    · have hg0_nn : 0 ≤ g0 := by rw [hg0_eq]; nlinarith only [hle, hw1_lo, hr1_lo]
      linarith [mul_nonneg hη0.le hg0_nn]
    · have hg0_lb : -(21 / 100 : ℝ) ≤ g0 := by rw [hg0_eq]; nlinarith only [hw0_hi, hw1_nn, hr1_lo]
      nlinarith only [hgt, hη0, hη_hi, hg0_lb]
  have hlag' : w' 0 - w' 1 ≤ 51 / 100 := by
    rw [hw0'_eq, hw1'_eq]
    have hg_diff : g0 - g1 ≤ 0 := by
      have hid : g0 - g1 = (1 - w0) - (w0 - w1) * r1 := by rw [hg0_eq, hg1_eq]; ring
      rw [hid]; nlinarith only [hw0_lo, hlag, hw1_hi, hr1_lo]
    nlinarith only [hlag, hη0, hg_diff]
  have h21' : w' 2 ≤ w' 1 := by
    rw [hw1'_eq, hw2'_eq, ← sub_nonneg]
    have hid : (w1 + η * g1) - (w2 + η * g2) =
        (w1 - w2) * (1 - η * w0 * (1 - p2)) + η * w0 * (1 - p1) := by
      rw [hg1_eq, hg2_eq]; dsimp only [r1, p1, p2]; ring
    rw [hid]
    exact add_nonneg (mul_nonneg (by linarith only [hw21]) (by
        have hw0η : η * w0 ≤ 1 := by nlinarith only [hη0, hη_hi, hw0_nn, hw0_hi]
        have hm : (η * w0) * (1 - p2) ≤ 1 * 1 := mul_le_mul hw0η (by linarith only [hp2_nn]) (by linarith only [hp2_hi]) (by norm_num)
        linarith only [hm]))
      (mul_nonneg (mul_nonneg hη0.le hw0_nn) (by linarith only [hp1_le1]))
  have h10' : w' 1 ≤ w' 0 := by nlinarith only [hw1_hi, hg1_hi, hη0, hη_hi, hw0'_lo, hw1'_eq]
  have hbar' : w' 1 ^ 2 / 2 - 3 * η * w' 1 ≤ w' 2 := by
    rw [hw1'_eq, hw2'_eq, hg1_eq, hg2_eq]
    exact quad_barrier_step hη0 hw0_nn hw1_nn hw1_le_w0 hw1_le1 hw2_nn hp2_hi hp1_le1 hbar
      (by rwa [hg1_eq] at hg1_hi)
  exact ⟨hw0_hi, hg0_hi, hg1_lo, hg1_hi, hg2_nn, hg2_hi,
    hw0'_lo, hlag', hw2_nn.trans (by rw [hw2'_eq]; linarith [mul_nonneg hη0.le hg2_nn]),
    h21', h10', hbar'⟩

/-- **D41 Lemma 2c (Sublevel Capture at `w₁ ≥ 7/10`)**:
At the exact exit of Phase 2 (`1 ≤ w₀ ≤ 122/100`, `7/10 ≤ w₁ ≤ 1 + 3η`,
`w₂ ≥ w₁² / 2 - 3 η w₁`, `0 < η ≤ 1/512`), `staircaseLoss 1 w ≤ (19/20)² / 2`! -/
theorem k3_handoff_loss_le {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw0_lo : 1 ≤ w 0) (hw0_hi : w 0 ≤ 122 / 100)
    (hw1_lo : 7 / 10 ≤ w 1) (hw1_hi : w 1 ≤ 1 + 3 * η)
    (hw2_le1 : w 2 ≤ 1 + 3 * η) (hbar : w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2) :
    D38Staircase.staircaseLoss (fun _ => 1) w ≤ (19 / 20 : ℝ) ^ 2 / 2 := by
  rw [(k3_grad_and_loss_exact w).1]
  have hp1_lo : (7 / 10 : ℝ) ≤ w 0 * w 1 := by nlinarith
  have hp1_hi : w 0 * w 1 ≤ 123 / 100 := by nlinarith
  have hw2_lo : (23 / 100 : ℝ) ≤ w 2 := by nlinarith
  have hp2_lo : (161 / 1000 : ℝ) ≤ w 0 * w 1 * w 2 := by nlinarith
  have hp2_hi : w 0 * w 1 * w 2 ≤ 125 / 100 := by nlinarith
  nlinarith

/-- **D41 Lemma 2d (Sublevel Capture at Phase-1b Exit `w₁ ≥ 4/5`)**:
If `w₁` reaches `4/5` before `w₀` hits `1` (`4/5 ≤ w₁ ≤ w₀ ≤ 1 + 3η`,
`w₂ ≤ w₁`, `w₂ ≥ w₁² / 2 - 3 η w₁`, `0 < η ≤ 1/512`), then
`staircaseLoss 1 w ≤ (19/20)² / 2` immediately! -/
theorem k3_handoff_1b_loss_le {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / 512)
    {w : Fin 3 → ℝ} (hw1_lo : 4 / 5 ≤ w 1) (hw10 : w 1 ≤ w 0)
    (hw0_hi : w 0 ≤ 1 + 3 * η) (hw21 : w 2 ≤ w 1)
    (hbar : w 1 ^ 2 / 2 - 3 * η * w 1 ≤ w 2) :
    D38Staircase.staircaseLoss (fun _ => 1) w ≤ (19 / 20 : ℝ) ^ 2 / 2 := by
  rw [(k3_grad_and_loss_exact w).1]
  have hw1_hi : w 1 ≤ 1 + 3 * η := hw10.trans hw0_hi
  have hw2_hi : w 2 ≤ 1 + 3 * η := hw21.trans hw1_hi
  have hp1_lo : (64 / 100 : ℝ) ≤ w 0 * w 1 := by nlinarith
  have hp1_hi : w 0 * w 1 ≤ 102 / 100 := by nlinarith
  have hw2_lo : (31 / 100 : ℝ) ≤ w 2 := by nlinarith
  have hp2_lo : (198 / 1000 : ℝ) ≤ w 0 * w 1 * w 2 := by nlinarith
  have hp2_hi : w 0 * w 1 * w 2 ≤ 104 / 100 := by nlinarith
  nlinarith

/-! ### 3. End-to-End `K = 3` Simultaneous Discrete GD From Exact Zero -/

set_option maxHeartbeats 600000 in
/-- **D41 Theorem 2 (End-to-End `K = 3` Coupled Staircase Discrete GD From Exact `(0, 0, 0)`)**:
There exist explicit constants `C_PL > 0` and `η₀ > 0` such that for ALL `0 < η ≤ η₀`,
discrete GD `w_{t+1} = stairGDStep 1 η w_t` starting from **exact zero `w₀ = (0, 0, 0)`**:
1. Crosses into the global PL sublevel set `{L ≤ (19/20)² / 2}` in finite time `T ≤ 12 / η + 2`
   while preserving exact causal ordering `0 ≤ w_t 2 ≤ w_t 1 ≤ w_t 0` for all `t ≤ T`;
2. Converges globally geometrically thereafter: `L(w_{T + s}) ≤ (1 - η / (2 C_PL))^s * (19/20)² / 2`;
3. Drives `L(w_t) → 0` and `w_t → (1, 1, 1)` (simultaneously learning `x₀`, `x₀ x₁`, and `x₀ x₁ x₂`!). -/
theorem staircase_k3_gd_from_zero :
    ∃ (C_PL η₀ : ℝ), 0 < C_PL ∧ 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        let w : ℕ → Fin 3 → ℝ := fun t => (D40Staircase.stairGDStep (fun _ => 1) η)^[t] 0
        ∃ T : ℕ, (T : ℝ) ≤ 12 / η + 2 ∧
          (∀ t ≤ T, 0 ≤ w t 2 ∧ w t 2 ≤ w t 1 ∧ w t 1 ≤ w t 0) ∧
          D38Staircase.staircaseLoss (fun _ => 1) (w T) ≤ (19 / 20 : ℝ) ^ 2 / 2 ∧
          (∀ s : ℕ, D38Staircase.staircaseLoss (fun _ => 1) (w (T + s)) ≤
            (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2)) ∧
          Tendsto (fun t => D38Staircase.staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
          Tendsto (fun t => w t 0) atTop (𝓝 1) ∧
          Tendsto (fun t => w t 1) atTop (𝓝 1) ∧
          Tendsto (fun t => w t 2) atTop (𝓝 1) := by
  have hD40 := D40Staircase.staircase_sublevel_global_exp_conv (K := 3) (by decide)
    (δ := 19 / 20) (by norm_num) (by norm_num)
  dsimp only at hD40
  rcases hD40 with ⟨hCPL, hη_sub, hsub⟩
  push_cast at hCPL hη_sub hsub
  set C_PL : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 3,
    ((max 1 ((1 - (19 / 20 : ℝ)) / (1 + 19 / 20))⁻¹) ^ 3 *
      (1 + (3 : ℝ) * (1 + (1 + 19 / 20) / (1 - 19 / 20)) ^ 3)) ^ (2 * (3 - j.val))
  set η_sub : ℝ := min
    ((2 * (3 : ℝ) * ((1 + 19 / 20) / (1 - 19 / 20)) ^ (3 + 1))⁻¹)
    ((2 * (3 : ℝ) * ((3 : ℝ) * (((1 + 19 / 20) / (1 - 19 / 20)) + 1) ^ 3 +
      (3 : ℝ) * ((1 + 19 / 20) / (1 - 19 / 20)) ^ (2 * 3) +
      (3 : ℝ) * ((3 : ℝ) * (((1 + 19 / 20) / (1 - 19 / 20)) + 1) ^ 3) ^ 2))⁻¹)
  refine ⟨C_PL, min η_sub (1 / 512), hCPL, lt_min hη_sub (by norm_num), ?_⟩
  intro η hη0 hη_le w
  have hη_sub' : η ≤ η_sub := hη_le.trans (min_le_left _ _)
  have hη_512 : η ≤ 1 / 512 := hη_le.trans (min_le_right _ _)
  have hiter_succ : ∀ t, w (t + 1) = D40Staircase.stairGDStep (fun _ => 1) η (w t) :=
    fun t => Function.iterate_succ_apply' _ t 0
  have hw0_eq : w 0 = 0 := rfl
  -- Phase 1: crossing w_t 0 ≥ 1 ∨ w_t 1 ≥ 4/5 within N₁ = Nat.ceil (7 / η) steps
  let N1 : ℕ := Nat.ceil (7 / η)
  have hP1_exist : ∃ T1 ≤ N1,
      (∀ t ≤ T1, 0 ≤ w t 2 ∧ w t 2 ≤ w t 1 ∧ w t 1 ≤ w t 0) ∧
      (1 ≤ w T1 0 ∨ 4 / 5 ≤ w T1 1) ∧
      w T1 0 ≤ 1 + 3 * η ∧ w T1 1 ≤ 1 + 3 * η ∧
      w T1 0 - w T1 1 ≤ 51 / 100 ∧ w T1 1 ^ 2 / 2 - 3 * η * w T1 1 ≤ w T1 2 := by
    by_cases hex : ∃ t ≤ N1, 1 ≤ w t 0 ∨ 4 / 5 ≤ w t 1
    · classical
      let T1 := Nat.find hex
      have hT1_spec := Nat.find_spec hex
      have hT1_le : T1 ≤ N1 := hT1_spec.1
      have hT1_exit : 1 ≤ w T1 0 ∨ 4 / 5 ≤ w T1 1 := hT1_spec.2
      have hlt_both : ∀ t < T1, w t 0 < 1 ∧ w t 1 < 4 / 5 := fun t ht => by
        by_contra hge
        have hnot : 1 ≤ w t 0 ∨ 4 / 5 ≤ w t 1 := by
          by_cases h0 : 1 ≤ w t 0
          · exact Or.inl h0
          · right; push_neg at h0; by_contra h1; push_neg at h1; exact hge ⟨h0, h1⟩
        exact Nat.find_min hex ht ⟨le_trans ht.le hT1_le, hnot⟩
      have hP1_lt : ∀ t < T1, InK3Phase1 η (w t) := by
        intro t ht
        induction t with
        | zero =>
            simp [InK3Phase1, hw0_eq]; norm_num
        | succ t ih =>
            have hst := k3_phase1_step hη0 hη_512 (ih (by omega))
            dsimp only at hst
            rw [← hiter_succ t] at hst
            have hlt := hlt_both (t + 1) ht
            exact ⟨hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1,
              hst.2.2.2.2.2.2.2.2.2.2.2.1, hlt.1.le, hlt.2.le,
              hst.2.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hT1_pos : 0 < T1 := by
        by_contra h0; push_neg at h0
        have : T1 = 0 := by omega
        rw [this, hw0_eq] at hT1_exit
        rcases hT1_exit with h | h <;> norm_num at h
      have hprev := hP1_lt (T1 - 1) (by omega)
      have hst := k3_phase1_step hη0 hη_512 hprev
      dsimp only at hst
      have hsucc : w T1 = D40Staircase.stairGDStep (fun _ => 1) η (w (T1 - 1)) := by
        have := hiter_succ (T1 - 1); rwa [Nat.sub_add_cancel hT1_pos] at this
      rw [← hsucc] at hst
      have hwT1_hi : w T1 0 ≤ 1 + 3 * η := by
        have hstep0 : w T1 0 = w (T1 - 1) 0 + η * D38Staircase.stairNegGrad (fun _ => 1) (w (T1 - 1)) 0 := by
          rw [hsucc]; rfl
        nlinarith [hprev.2.2.2.1, hst.2.1]
      have hwT1_1_le : w T1 1 ≤ 1 + 3 * η := hst.2.2.2.2.2.2.2.2.2.2.2.1.trans hwT1_hi
      refine ⟨T1, hT1_le, ?_, hT1_exit, hwT1_hi, hwT1_1_le,
        hst.2.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · exact ⟨hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.1⟩
      · have hp := hP1_lt t hlt; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · push_neg at hex
      have hP1_all : ∀ t ≤ N1, InK3Phase1 η (w t) := by
        intro t ht
        induction t with
        | zero => simp [InK3Phase1, hw0_eq]; norm_num
        | succ t ih =>
            have hst := k3_phase1_step hη0 hη_512 (ih (by omega))
            dsimp only at hst
            rw [← hiter_succ t] at hst
            have hlt := hex (t + 1) ht
            exact ⟨hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1,
              hst.2.2.2.2.2.2.2.2.2.2.2.1, hlt.1.le, hlt.2.le,
              hst.2.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hprog : ∀ t ≤ N1, (t : ℝ) * (4 * η / 25) ≤ w t 0 := by
        intro t ht
        induction t with
        | zero => simp [hw0_eq]
        | succ t ih =>
            have hst := k3_phase1_step hη0 hη_512 (hP1_all t (by omega))
            dsimp only at hst
            have hstep0 : w (t + 1) 0 = w t 0 + η * D38Staircase.stairNegGrad (fun _ => 1) (w t) 0 := by
              rw [hiter_succ t]; rfl
            have ih' := ih (by omega)
            rw [hstep0]; push_cast; nlinarith [hst.1]
      have hN1_ge : 7 / η ≤ (N1 : ℝ) := Nat.le_ceil _
      have hwN1_ge1 : 1 ≤ w N1 0 := by
        calc (1 : ℝ) ≤ 28 / 25 := by norm_num
          _ = (7 / η) * (4 * η / 25) := by field_simp [hη0.ne']; norm_num
          _ ≤ (N1 : ℝ) * (4 * η / 25) := mul_le_mul_of_nonneg_right hN1_ge (by positivity)
          _ ≤ w N1 0 := hprog N1 le_rfl
      exact absurd hwN1_ge1 (not_le_of_gt (hex N1 le_rfl).1)
  rcases hP1_exist with ⟨T1, hT1_le, hord1, hT1_exit, hwT1_0hi, hwT1_1le, hlagT1, hbarT1⟩
  -- Phase 2: if w₁ ≥ 4/5 already, immediate sublevel capture via k3_handoff_1b_loss_le;
  -- otherwise w₀ ≥ 1 and cross w_t 1 ≥ 7/10 within N₂ = Nat.ceil (5 / η) steps.
  let N2 : ℕ := Nat.ceil (5 / η)
  have hP2_exist : ∃ T : ℕ, T1 ≤ T ∧ T ≤ T1 + N2 ∧
      (∀ t ≤ T, 0 ≤ w t 2 ∧ w t 2 ≤ w t 1 ∧ w t 1 ≤ w t 0) ∧
      D38Staircase.staircaseLoss (fun _ => 1) (w T) ≤ (19 / 20 : ℝ) ^ 2 / 2 := by
    by_cases h1b : (4 / 5 : ℝ) ≤ w T1 1
    · have hordT1 := hord1 T1 le_rfl
      exact ⟨T1, le_rfl, by omega, hord1,
        k3_handoff_1b_loss_le hη0 hη_512 h1b hordT1.2.2 hwT1_0hi hordT1.2.1 hbarT1⟩
    · have hwT1_0lo : 1 ≤ w T1 0 := by
        rcases hT1_exit with h0 | h1
        · exact h0
        · exact (h1b h1).elim
      by_cases halready : (7 / 10 : ℝ) ≤ w T1 1
      · have hordT1 := hord1 T1 le_rfl
        exact ⟨T1, le_rfl, by omega, hord1,
          k3_handoff_loss_le hη0 hη_512 hwT1_0lo (by linarith) halready hwT1_1le
            (hordT1.2.1.trans hwT1_1le) hbarT1⟩
      · push_neg at halready
        by_cases hex2 : ∃ k ≤ N2, (7 / 10 : ℝ) ≤ w (T1 + k) 1
        · classical
          let K2 := Nat.find hex2
          have hK2_spec := Nat.find_spec hex2
          have hK2_le : K2 ≤ N2 := hK2_spec.1
          have hK2_ge : (7 / 10 : ℝ) ≤ w (T1 + K2) 1 := hK2_spec.2
          have hlt2 : ∀ k < K2, w (T1 + k) 1 < 7 / 10 := fun k hk => by
            by_contra hge; push_neg at hge
            exact Nat.find_min hex2 hk ⟨le_trans hk.le hK2_le, hge⟩
          have hP2_lt : ∀ k < K2, InK3Phase2 η (w (T1 + k)) := by
            intro k hk
            induction k with
            | zero =>
                have hordT1 := hord1 T1 le_rfl
                exact ⟨hwT1_0lo, hlagT1, hordT1.1, hordT1.2.1, halready.le, hbarT1⟩
            | succ k ih =>
                have hst := k3_phase2_step hη0 hη_512 (ih (by omega))
                dsimp only at hst
                have hstep : w (T1 + (k + 1)) = D40Staircase.stairGDStep (fun _ => 1) η (w (T1 + k)) := by
                  rw [← Nat.add_assoc, hiter_succ]
                rw [← hstep] at hst
                exact ⟨hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
                  hst.2.2.2.2.2.2.2.2.2.1, (hlt2 (k + 1) hk).le, hst.2.2.2.2.2.2.2.2.2.2.2⟩
          have hK2_pos : 0 < K2 := by
            by_contra h0; push_neg at h0
            have : K2 = 0 := by omega
            rw [this, Nat.add_zero] at hK2_ge; linarith
          have hprev := hP2_lt (K2 - 1) (by omega)
          have hst := k3_phase2_step hη0 hη_512 hprev
          dsimp only at hst
          have hstep : w (T1 + K2) = D40Staircase.stairGDStep (fun _ => 1) η (w (T1 + (K2 - 1))) := by
            have := hiter_succ (T1 + (K2 - 1))
            rwa [show T1 + (K2 - 1) + 1 = T1 + K2 by omega] at this
          rw [← hstep] at hst
          have hw0_end_hi : w (T1 + K2) 0 ≤ 122 / 100 := by
            have hs0 : w (T1 + K2) 0 = w (T1 + (K2 - 1)) 0 +
                η * D38Staircase.stairNegGrad (fun _ => 1) (w (T1 + (K2 - 1))) 0 := by
              rw [hstep]; rfl
            nlinarith [hst.1, hst.2.1]
          have hw1_end_hi : w (T1 + K2) 1 ≤ 1 + 3 * η := by
            have hs1 : w (T1 + K2) 1 = w (T1 + (K2 - 1)) 1 +
                η * D38Staircase.stairNegGrad (fun _ => 1) (w (T1 + (K2 - 1))) 1 := by
              rw [hstep]; rfl
            nlinarith [hprev.2.2.2.2.1, hst.2.2.2.1]
          have hloss : D38Staircase.staircaseLoss (fun _ => 1) (w (T1 + K2)) ≤ (19 / 20 : ℝ) ^ 2 / 2 :=
            k3_handoff_loss_le hη0 hη_512 hst.2.2.2.2.2.2.1 hw0_end_hi hK2_ge hw1_end_hi
              (hst.2.2.2.2.2.2.2.2.2.1.trans hw1_end_hi) hst.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨T1 + K2, by omega, by omega, ?_, hloss⟩
          intro t ht
          by_cases ht1 : t ≤ T1
          · exact hord1 t ht1
          · rcases eq_or_lt_of_le ht with rfl | hlt
            · exact ⟨hst.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1⟩
            · have hp := hP2_lt (t - T1) (by omega)
              rw [show T1 + (t - T1) = t by omega] at hp
              exact ⟨hp.2.2.1, hp.2.2.2.1, by linarith [hp.1, hp.2.2.2.2.1]⟩
        · push_neg at hex2
          have hP2_all : ∀ k ≤ N2, InK3Phase2 η (w (T1 + k)) := by
            intro k hk
            induction k with
            | zero =>
                have hordT1 := hord1 T1 le_rfl
                exact ⟨hwT1_0lo, hlagT1, hordT1.1, hordT1.2.1, halready.le, hbarT1⟩
            | succ k ih =>
                have hst := k3_phase2_step hη0 hη_512 (ih (by omega))
                dsimp only at hst
                have hstep : w (T1 + (k + 1)) = D40Staircase.stairGDStep (fun _ => 1) η (w (T1 + k)) := by
                  rw [← Nat.add_assoc, hiter_succ]
                rw [← hstep] at hst
                exact ⟨hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.1,
                  hst.2.2.2.2.2.2.2.2.2.1, (hex2 (k + 1) hk).le, hst.2.2.2.2.2.2.2.2.2.2.2⟩
          have hprog2 : ∀ k ≤ N2, (k : ℝ) * (3 * η / 20) ≤ w (T1 + k) 1 := by
            intro k hk
            induction k with
            | zero => simpa using (hord1 T1 le_rfl).1.trans (hord1 T1 le_rfl).2.1
            | succ k ih =>
                have hst := k3_phase2_step hη0 hη_512 (hP2_all k (by omega))
                dsimp only at hst
                have hs1 : w (T1 + (k + 1)) 1 = w (T1 + k) 1 +
                    η * D38Staircase.stairNegGrad (fun _ => 1) (w (T1 + k)) 1 := by
                  rw [← Nat.add_assoc, hiter_succ]; rfl
                have ih' := ih (by omega)
                rw [hs1]; push_cast; nlinarith [hst.2.2.1]
          have hN2_ge : 5 / η ≤ (N2 : ℝ) := Nat.le_ceil _
          have hwN2_ge : (7 / 10 : ℝ) ≤ w (T1 + N2) 1 := by
            calc (7 / 10 : ℝ) ≤ 3 / 4 := by norm_num
              _ = (5 / η) * (3 * η / 20) := by field_simp [hη0.ne']; norm_num
              _ ≤ (N2 : ℝ) * (3 * η / 20) := mul_le_mul_of_nonneg_right hN2_ge (by positivity)
              _ ≤ w (T1 + N2) 1 := hprog2 N2 le_rfl
          exact absurd hwN2_ge (not_le_of_gt (hex2 N2 le_rfl))
  rcases hP2_exist with ⟨T, hT1T, hT_le, hordT, hlossT⟩
  have hT_real : (T : ℝ) ≤ 12 / η + 2 := by
    have h1 : (N1 : ℝ) < 7 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (N2 : ℝ) < 5 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (T : ℝ) ≤ (N1 : ℝ) + (N2 : ℝ) := by exact_mod_cast (by omega : T ≤ N1 + N2)
    have h12 : (7 : ℝ) / η + 5 / η = 12 / η := by ring
    linarith only [h1, h2, h3, h12]
  have hwT_nn : ∀ i : Fin 3, 0 ≤ w T i := fun i => by
    have ho := hordT T le_rfl
    fin_cases i
    · exact ho.1.trans (ho.2.1.trans ho.2.2)
    · exact ho.1.trans ho.2.1
    · exact ho.1
  have hshift_eq : ∀ s, (D40Staircase.stairGDStep (fun _ => 1) η)^[s] (w T) = w (T + s) := by
    intro s
    change (D40Staircase.stairGDStep (fun _ => 1) η)^[s]
      ((D40Staircase.stairGDStep (fun _ => 1) η)^[T] 0) = _
    rw [← Function.iterate_add_apply, add_comm]
  have hq_lt1 : 1 - η / (2 * C_PL) < 1 := by
    have hpos : 0 < η / (2 * C_PL) := div_pos hη0 (by linarith only [hCPL])
    linarith only [hpos]
  have hq_nn : 0 ≤ 1 - η / (2 * C_PL) := by
    have htest := hsub hη0 hη_sub' ![1, 1, 3 / 4]
      (fun i => by fin_cases i <;> norm_num)
      (by rw [(k3_grad_and_loss_exact ![1, 1, 3 / 4]).1]; simp; norm_num)
    have h1 := htest.2.2.2 1
    have hL_nn : 0 ≤ D38Staircase.staircaseLoss (fun _ => 1)
        ((D40Staircase.stairGDStep (fun _ => 1) η)^[1] ![1, 1, 3 / 4]) := by
      rw [(k3_grad_and_loss_exact _).1]; exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    have hL0 : D38Staircase.staircaseLoss (fun _ => 1) ![1, 1, 3 / 4] = 1 / 32 := by
      rw [(k3_grad_and_loss_exact ![1, 1, 3 / 4]).1]; simp; norm_num
    rw [pow_one, hL0] at h1
    linarith only [h1, hL_nn]
  have hphase3 := hsub hη0 hη_sub' (w T) hwT_nn hlossT
  have hrate : ∀ s : ℕ, D38Staircase.staircaseLoss (fun _ => 1) (w (T + s)) ≤
      (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2) := by
    intro s
    have hs := hphase3.2.2.2 s
    rw [hshift_eq s] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hlossT (pow_nonneg hq_nn s))
  have hL_nn_all : ∀ v : Fin 3 → ℝ, 0 ≤ D38Staircase.staircaseLoss (fun _ => 1) v := fun v => by
    rw [(k3_grad_and_loss_exact v).1]
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  have hL_tend : Tendsto (fun t => D38Staircase.staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) := by
    have hpow0 : Tendsto (fun s : ℕ => (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2)) atTop (𝓝 0) := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const ((19 / 20 : ℝ) ^ 2 / 2)
      rwa [zero_mul] at ht
    have hshift : Tendsto (fun s => D38Staircase.staircaseLoss (fun _ => 1) (w (T + s))) atTop (𝓝 0) :=
      squeeze_zero (fun s => hL_nn_all (w (T + s))) hrate hpow0
    exact (tendsto_add_atTop_iff_nat T).mp (by simpa [add_comm] using hshift)
  have hsq_tend : ∀ f : ℕ → ℝ,
      (∀ t, (f t - 1) ^ 2 ≤ 2 * D38Staircase.staircaseLoss (fun _ => 1) (w t)) →
      Tendsto f atTop (𝓝 1) := by
    intro f hf
    have h0 : Tendsto (fun t => f t - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun t => Real.sqrt ((f t - 1) ^ 2)) atTop (𝓝 0) :=
        squeeze_zero (fun t => Real.sqrt_nonneg _)
          (fun t => Real.sqrt_le_sqrt (hf t))
          (by
            have h2L : Tendsto (fun t => 2 * D38Staircase.staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) := by
              simpa using hL_tend.const_mul 2
            have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2L
            rw [Real.sqrt_zero] at hcomp; exact hcomp)
      exact hsq.congr fun t => Real.sqrt_sq_eq_abs _
    simpa using h0.add_const (1 : ℝ)
  have hp0_tend : Tendsto (fun t => w t 0) atTop (𝓝 1) :=
    hsq_tend (fun t => w t 0) fun t => by
      have h := (k3_grad_and_loss_exact (w t)).1
      rw [h]; nlinarith only [sq_nonneg (1 - w t 0 * w t 1), sq_nonneg (1 - w t 0 * w t 1 * w t 2)]
  have hp1_tend : Tendsto (fun t => w t 0 * w t 1) atTop (𝓝 1) :=
    hsq_tend (fun t => w t 0 * w t 1) fun t => by
      have h := (k3_grad_and_loss_exact (w t)).1
      rw [h]; nlinarith only [sq_nonneg (1 - w t 0), sq_nonneg (1 - w t 0 * w t 1 * w t 2)]
  have hp2_tend : Tendsto (fun t => w t 0 * w t 1 * w t 2) atTop (𝓝 1) :=
    hsq_tend (fun t => w t 0 * w t 1 * w t 2) fun t => by
      have h := (k3_grad_and_loss_exact (w t)).1
      rw [h]; nlinarith only [sq_nonneg (1 - w t 0), sq_nonneg (1 - w t 0 * w t 1)]
  have hw1_tend : Tendsto (fun t => w t 1) atTop (𝓝 1) := by
    have hdiv := hp1_tend.div hp0_tend (by norm_num)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hp0_tend.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    change (w t 0 * w t 1) / w t 0 = w t 1; field_simp [ht.ne']
  have hw2_tend : Tendsto (fun t => w t 2) atTop (𝓝 1) := by
    have hdiv := hp2_tend.div hp1_tend (by norm_num)
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hp1_tend.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    change (w t 0 * w t 1 * w t 2) / (w t 0 * w t 1) = w t 2
    exact mul_div_cancel_left₀ (w t 2) ht.ne'
  exact ⟨T, hT_real, hordT, hlossT, hrate, hL_tend, hp0_tend, hw1_tend, hw2_tend⟩

/-! ### 4. Concrete `K = 3` Staircase-vs-Leap-3 Separation Witness -/

/-- **D41 Concrete Witness (`d41_k3_staircase_from_zero_witness`)**:
1. Exact all-`K` balance-difference identity at `K = 3, w = (1/2, 1/3, 1/4)`:
   `w₀ g₀ - w₁ g₁ = 1/4` and `w₁ g₁ - w₂ g₂ = 5/36`;
2. End-to-end `K = 3` staircase discrete GD from exact zero `(0, 0, 0)` converges geometrically
   to `(1, 1, 1)` (learning `χ_{[1]}, χ_{[2]}, χ_{[3]}` simultaneously on `{-1, +1}³`!);
3. Pure leap-3 parity `χ_{[3]}` stays permanently trapped at `(0, 0, 0)` with loss `1/2` forever
   (reusing `D38Staircase.leap_zero_trap`), and from `ε = 1/100` needs `T ≥ 294` steps
   (reusing `D38Staircase.leap_gd_powerlaw_saddle_lower`)! -/
theorem d41_k3_staircase_from_zero_witness :
    -- (1) Exact adjacent balance-difference identity at K = 3
    (let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 4]
     w 0 * D38Staircase.stairNegGrad (fun _ => 1) w 0 -
       w 1 * D38Staircase.stairNegGrad (fun _ => 1) w 1 = 1 / 4 ∧
     w 1 * D38Staircase.stairNegGrad (fun _ => 1) w 1 -
       w 2 * D38Staircase.stairNegGrad (fun _ => 1) w 2 = 5 / 36) ∧
    -- (2) Non-vacuous end-to-end K = 3 staircase GD from exact zero (0, 0, 0)
    (∃ (η C_PL : ℝ), 0 < η ∧ 0 < C_PL ∧
      let w : ℕ → Fin 3 → ℝ := fun t => (D40Staircase.stairGDStep (fun _ => 1) η)^[t] 0
      ∃ T : ℕ, (T : ℝ) ≤ 12 / η + 2 ∧
        D38Staircase.staircaseLoss (fun _ => 1) (w T) ≤ (19 / 20 : ℝ) ^ 2 / 2 ∧
        (∀ s : ℕ, D38Staircase.staircaseLoss (fun _ => 1) (w (T + s)) ≤
          (1 - η / (2 * C_PL)) ^ s * ((19 / 20 : ℝ) ^ 2 / 2)) ∧
        Tendsto (fun t => w t 0) atTop (𝓝 1) ∧
        Tendsto (fun t => w t 1) atTop (𝓝 1) ∧
        Tendsto (fun t => w t 2) atTop (𝓝 1)) ∧
    -- (3) Pure leap-3 parity zero trap & Ω(ε⁻¹) power-law lower bound
    (∀ η : ℝ, ∀ t : ℕ,
      D38Staircase.leapLoss (K := 3) 1 ((D38Staircase.leapGD (K := 3) η 1)^[t] 0) = 1 / 2) ∧
    (∀ T : ℕ,
      (1 / 2 : ℝ) ≤ (fun u : ℝ => u + (1 / 3 : ℝ) * (1 - u ^ 3) * u ^ 2)^[T] (1 / 100) →
      (294 : ℝ) ≤ (T : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have h0 := staircase_adj_balance_diff (fun _ => 1) (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ)
      (0 : Fin 3) (by decide)
    have h1 := staircase_adj_balance_diff (fun _ => 1) (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ)
      (1 : Fin 3) (by decide)
    have h0' : (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ) 0 * D38Staircase.stairNegGrad (fun _ => 1) ![1 / 2, 1 / 3, 1 / 4] 0 -
        (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ) 1 * D38Staircase.stairNegGrad (fun _ => 1) ![1 / 2, 1 / 3, 1 / 4] 1 = _ := h0
    have h1' : (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ) 1 * D38Staircase.stairNegGrad (fun _ => 1) ![1 / 2, 1 / 3, 1 / 4] 1 -
        (![1 / 2, 1 / 3, 1 / 4] : Fin 3 → ℝ) 2 * D38Staircase.stairNegGrad (fun _ => 1) ![1 / 2, 1 / 3, 1 / 4] 2 = _ := h1
    refine ⟨?_, ?_⟩
    · rw [h0']; simp [D38Staircase.prefixProdW]; norm_num
    · rw [h1']; simp [D38Staircase.prefixProdW, Fin.prod_univ_three]; norm_num
  · obtain ⟨C_PL, η₀, hCPL, hη₀, hconv⟩ := staircase_k3_gd_from_zero
    obtain ⟨T, hT, _, hlossT, hrate, _, hw0, hw1, hw2⟩ := hconv η₀ hη₀ le_rfl
    exact ⟨η₀, C_PL, hη₀, hCPL, T, hT, hlossT, hrate, hw0, hw1, hw2⟩
  · intro η t
    have h0 := D38Staircase.leap_zero_trap (K := 3) (by decide) η 1 t
    rw [h0]
    simp only [D38Staircase.leapLoss, D38Staircase.prefixProdW, Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.zero_apply]
    norm_num
  · intro T hT
    have h := D38Staircase.leap_gd_powerlaw_saddle_lower (K := 3) (by decide)
      (η := 1 / 3) (ε := 1 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) T hT
    linarith [show (294 : ℝ) ≤ (((1 / 100 : ℝ) ^ (3 - 2))⁻¹ - (2 : ℝ) ^ (3 - 2)) /
      (((3 - 2 : ℕ) : ℝ) * (1 / 3)) by norm_num]

end TheoryLab.NNSubRiemannian.D41K3Staircase
