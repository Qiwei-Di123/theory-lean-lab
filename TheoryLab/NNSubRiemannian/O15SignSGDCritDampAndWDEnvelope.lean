import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# O15 (`O02 × O03 × O05 × O11 × O12 × O14` | Deepens `O-1`, `O-2`, `O-3`, `O-5`):
# `SignSGD` `ℓ_∞` Duality, `Heavy-Ball` Critical Damping & Decoupled Weight-Decay Absorbing Ball

Formalizes three foundational optimization theorems connecting Finsler duality, momentum
acceleration, and decoupled regularization:

1. **Exact `SignSGD` `ℓ_∞`-Steepest-Descent Duality (`signsgd_linf_duality`)**:
   - Defines `vecSign x = if 0 < x then 1 else if x < 0 then -1 else 0`, `l1Norm_o15 g = ∑ |g_i|`,
     and `l2NormSq g = ∑ g_i²`.
   - Proves for ALL `g, d : Fin n → ℝ`:
     - Hölder bound: `(∀ i, |d i| ≤ 1) → ∑ g_i d_i ≤ l1Norm_o15 g`;
     - Exact attainment inside the `ℓ_∞` unit ball: `∀ i, |vecSign (g i)| ≤ 1` and
       `∑ g_i * vecSign (g i) = l1Norm_o15 g` (strictly `> 0` whenever `g ≠ 0`!);
     - Exact `ℓ₁` vs. `ℓ₂` norm sandwich: `√(l2NormSq g) ≤ l1Norm_o15 g ≤ √n * √(l2NormSq g)`!

2. **Heavy-Ball Momentum Exact Critical Damping (`heavy_ball_critical_damping`)**:
   - Characteristic polynomial `hbCharPoly_o15 η lam β r = r² - (1 - η * lam + β) * r + β`.
   - For ANY `0 < η * lam < 1`, setting optimal momentum **`β* = (1 - √(η * lam))²`** and
     double-root rate **`r* = 1 - √(η * lam)`**:
     - Exact factorization: `hbCharPoly_o15 η lam β* r = (r - r*)²` and discriminant `Δ = 0`;
     - Exact acceleration over GD: **`0 < r* < 1 - η * lam < 1`** (for ALL `0 < η * lam < 1`!);
     - Exact closed-form trajectory for `x_0 = 1, x_1 = 1` under Heavy-Ball recurrence
       `x (t + 2) = (1 - η * lam + β*) * x (t + 1) - β* * x t`:
       **`x t = (r*)^t * (1 + t * (1 - r*) / r*)`**!

3. **Decoupled Weight Decay Multi-Step Absorbing Ball (`decoupled_wd_absorbing_ball`)**:
   - Over ANY normed real vector space `E`, for ANY update sequence `u : ℕ → E` with `∀ t, ‖u t‖ ≤ B`
     (`B ≥ 0`), `η > 0, lam > 0, η * lam < 1`, and `w (t + 1) = (1 - η * lam) • w t - η • u t`:
     - Exact geometric envelope for ALL `t : ℕ`:
       `‖w t‖ ≤ (1 - η * lam)^t * ‖w 0‖ + (B / lam) * (1 - (1 - η * lam)^t) ≤ (1 - η * lam)^t * ‖w 0‖ + B / lam`;
     - Exact **step-size-independent forward-invariant absorbing ball**:
       `‖w 0‖ ≤ B / lam → ∀ t, ‖w t‖ ≤ B / lam`!

4. **Concrete Quantitative Witnesses (`signsgd_hb_wd_o15_witness`)**:
   - `SignSGD` on `g = (3, -4)`: `∑ g_i * sign(g_i) = 7 = ‖g‖_1 > 5 = ‖g‖_2`;
   - Heavy-Ball at `η * lam = 1/4`: `β* = 1/4`, critical rate **`1/2`** vs. GD **`3/4`**, exact `x_2 = 3/4`;
   - Weight-decay absorbing ball (`B = 1, lam = 1/2, η = 1/4`): radius **`2`** invariant for ALL `t : ℕ`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `SignSGD` `ℓ_∞` Steepest-Descent Duality (`O02 × O11`) -/

section SignSGD

/-- Elementwise sign function returning `1`, `-1`, or `0`. -/
noncomputable def vecSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- `ℓ₁` norm `∑ |g_i|`. -/
def l1Norm_o15 {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i : Fin n, |g i|

/-- Squared `ℓ₂` norm `∑ g_i²`. -/
def l2NormSq {n : ℕ} (g : Fin n → ℝ) : ℝ := ∑ i : Fin n, g i ^ 2

/-- **O15 Theorem 1 (`SignSGD` `ℓ_∞`-Unit-Ball Steepest-Descent Duality & `√n` Norm Sandwich)**:
For ALL `g, d : Fin n → ℝ`:
1. Hölder upper bound: `(∀ i, |d i| ≤ 1) → ∑ i, g i * d i ≤ l1Norm_o15 g`;
2. Exact attainment by `vecSign`: `∀ i, |vecSign (g i)| ≤ 1` and `∑ i, g i * vecSign (g i) = l1Norm_o15 g`;
3. Exact `ℓ₁–ℓ₂` norm sandwich: `√(l2NormSq g) ≤ l1Norm_o15 g ∧ l1Norm_o15 g ≤ √n * √(l2NormSq g)`! -/
theorem signsgd_linf_duality {n : ℕ} (g d : Fin n → ℝ) :
    ((∀ i, |d i| ≤ 1) → ∑ i : Fin n, g i * d i ≤ l1Norm_o15 g) ∧
    ((∀ i, |vecSign (g i)| ≤ 1) ∧ ∑ i : Fin n, g i * vecSign (g i) = l1Norm_o15 g) ∧
    (Real.sqrt (l2NormSq g) ≤ l1Norm_o15 g ∧ l1Norm_o15 g ≤ Real.sqrt (n : ℝ) * Real.sqrt (l2NormSq g)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hd
    unfold l1Norm_o15
    refine Finset.sum_le_sum fun i _ => ?_
    calc g i * d i ≤ |g i * d i| := le_abs_self _
      _ = |g i| * |d i| := abs_mul _ _
      _ ≤ |g i| * 1 := mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
      _ = |g i| := mul_one _
  · intro i; unfold vecSign; split_ifs <;> norm_num
  · unfold l1Norm_o15 vecSign
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hp hn
    · rw [abs_of_pos hp, mul_one]
    · rw [abs_of_neg hn]; ring
    · have h0 : g i = 0 := by linarith
      simp [h0]
  · have hsq : l2NormSq g ≤ l1Norm_o15 g ^ 2 := by
      unfold l2NormSq l1Norm_o15
      calc ∑ i : Fin n, g i ^ 2
          = ∑ i : Fin n, |g i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs _).symm
        _ ≤ (∑ i : Fin n, |g i|) ^ 2 := by
            refine Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _
    calc Real.sqrt (l2NormSq g)
        ≤ Real.sqrt (l1Norm_o15 g ^ 2) := Real.sqrt_le_sqrt hsq
      _ = l1Norm_o15 g := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => |g i|)
    have hsq : l1Norm_o15 g ^ 2 ≤ (n : ℝ) * l2NormSq g := by
      unfold l1Norm_o15 l2NormSq
      have hlhs : ∑ i : Fin n, (1 : ℝ) * |g i| = ∑ i : Fin n, |g i| := by simp
      have hrhs1 : ∑ _i : Fin n, (1 : ℝ) ^ 2 = (n : ℝ) := by simp
      have hrhs2 : ∑ i : Fin n, |g i| ^ 2 = ∑ i : Fin n, g i ^ 2 :=
        Finset.sum_congr rfl fun i _ => sq_abs _
      rw [hlhs, hrhs1, hrhs2] at hcs
      exact hcs
    calc l1Norm_o15 g = Real.sqrt (l1Norm_o15 g ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg _)).symm
      _ ≤ Real.sqrt ((n : ℝ) * l2NormSq g) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (n : ℝ) * Real.sqrt (l2NormSq g) := Real.sqrt_mul (Nat.cast_nonneg n) _

end SignSGD

/-! ### 2. Heavy-Ball Momentum Exact Critical Damping (`O03 × O06 × O11`) -/

section HeavyBall

/-- Heavy-Ball quadratic characteristic polynomial `r² - (1 - η * lam + β) r + β`. -/
def hbCharPoly_o15 (η lam β r : ℝ) : ℝ :=
  r ^ 2 - (1 - η * lam + β) * r + β

/-- **O15 Theorem 2 (Heavy-Ball Exact Critical Damping & Strict Acceleration over GD)**:
For ANY `0 < η * lam < 1`, setting `r* = 1 - √(η * lam)` and `β* = (r*)²`:
1. Exact double-root factorization: `∀ r, hbCharPoly_o15 η lam β* r = (r - r*)²`, discriminant `= 0`;
2. Exact acceleration over GD: **`0 < r* ∧ r* < 1 - η * lam ∧ 1 - η * lam < 1`**;
3. Exact critically damped trajectory for `x 0 = 1, x 1 = 1` and
   `x (t + 2) = (1 - η * lam + β*) * x (t + 1) - β* * x t`:
   **`∀ t : ℕ, x t = (r*) ^ t * (1 + (t : ℝ) * (1 - r*) / r*)`**! -/
theorem heavy_ball_critical_damping {η lam : ℝ} (hpos : 0 < η * lam) (hlt : η * lam < 1) :
    let rStar := 1 - Real.sqrt (η * lam)
    let βStar := rStar ^ 2
    (∀ r : ℝ, hbCharPoly_o15 η lam βStar r = (r - rStar) ^ 2) ∧
    ((1 - η * lam + βStar) ^ 2 - 4 * βStar = 0) ∧
    (0 < rStar ∧ rStar < 1 - η * lam ∧ 1 - η * lam < 1) ∧
    (∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
      (∀ t : ℕ, x (t + 2) = (1 - η * lam + βStar) * x (t + 1) - βStar * x t) →
      ∀ t : ℕ, x t = rStar ^ t * (1 + (t : ℝ) * (1 - rStar) / rStar)) := by
  intro rStar βStar
  have hs_pos : 0 < Real.sqrt (η * lam) := Real.sqrt_pos.mpr hpos
  have hs_lt1 : Real.sqrt (η * lam) < 1 := by
    calc Real.sqrt (η * lam) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpos.le hlt
      _ = 1 := Real.sqrt_one
  have hsq : Real.sqrt (η * lam) ^ 2 = η * lam := Real.sq_sqrt hpos.le
  have hcoeff : 1 - η * lam + βStar = 2 * rStar := by
    dsimp only [βStar, rStar]; linarith
  have hr_pos : 0 < rStar := by dsimp only [rStar]; linarith
  have hr_lt_gd : rStar < 1 - η * lam := by
    dsimp only [rStar]
    have : η * lam < Real.sqrt (η * lam) := by nlinarith
    linarith
  refine ⟨?_, ?_, ⟨hr_pos, hr_lt_gd, by linarith⟩, ?_⟩
  · intro r; unfold hbCharPoly_o15; rw [hcoeff]; dsimp only [βStar]; ring
  · rw [hcoeff]; dsimp only [βStar]; ring
  · intro x hx0 hx1 hrec t
    have hstrong : ∀ n : ℕ, x n = rStar ^ n * (1 + (n : ℝ) * (1 - rStar) / rStar) ∧
        x (n + 1) = rStar ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * (1 - rStar) / rStar) := by
      intro n
      induction n with
      | zero =>
        refine ⟨by simp [hx0], ?_⟩
        rw [hx1]; simp; field_simp [hr_pos.ne']; ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec k, ih.2, ih.1, hcoeff]
        dsimp only [βStar]
        rw [pow_succ rStar (k + 1), pow_succ rStar k]
        push_cast; field_simp [hr_pos.ne']; ring
    exact (hstrong t).1

end HeavyBall

/-! ### 3. Decoupled Weight Decay Absorbing Ball (`O01 × O05 × O14`) -/

section DecoupledWD

/-- **O15 Theorem 3 (Decoupled Weight Decay Multi-Step Exact Geometric Absorbing Ball)**:
Over ANY real normed space `E`, for ANY update sequence `u : ℕ → E` with `∀ t, ‖u t‖ ≤ B`
(`B ≥ 0`), `η > 0, lam > 0, η * lam < 1`, and `w (t + 1) = (1 - η * lam) • w t - η • u t`:
1. Exact finite-`t` geometric envelope:
   `‖w t‖ ≤ (1 - η * lam)^t * ‖w 0‖ + (B / lam) * (1 - (1 - η * lam)^t)`;
2. Global upper envelope: `‖w t‖ ≤ (1 - η * lam)^t * ‖w 0‖ + B / lam`;
3. Step-size-independent forward-invariant absorbing ball: `‖w 0‖ ≤ B / lam → ∀ t, ‖w t‖ ≤ B / lam`! -/
theorem decoupled_wd_absorbing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w u : ℕ → E) {η lam B : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hstab : η * lam < 1) (hB : 0 ≤ B)
    (hu : ∀ t, ‖u t‖ ≤ B)
    (hstep : ∀ t, w (t + 1) = (1 - η * lam) • w t - η • u t) :
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + (B / lam) * (1 - (1 - η * lam) ^ t)) ∧
    (∀ t : ℕ, ‖w t‖ ≤ (1 - η * lam) ^ t * ‖w 0‖ + B / lam) ∧
    (‖w 0‖ ≤ B / lam → ∀ t : ℕ, ‖w t‖ ≤ B / lam) := by
  set α : ℝ := 1 - η * lam
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; nlinarith
  have h1 : ∀ t : ℕ, ‖w t‖ ≤ α ^ t * ‖w 0‖ + (B / lam) * (1 - α ^ t) := by
    intro t
    induction t with
    | zero => simp
    | succ k ih =>
      rw [hstep k]
      have htri : ‖α • w k - η • u k‖ ≤ α * ‖w k‖ + η * ‖u k‖ := by
        calc ‖α • w k - η • u k‖
            ≤ ‖α • w k‖ + ‖η • u k‖ := norm_sub_le _ _
          _ = |α| * ‖w k‖ + |η| * ‖u k‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ = α * ‖w k‖ + η * ‖u k‖ := by rw [abs_of_pos hα0, abs_of_pos hη]
      calc ‖α • w k - η • u k‖
          ≤ α * ‖w k‖ + η * ‖u k‖ := htri
        _ ≤ α * (α ^ k * ‖w 0‖ + (B / lam) * (1 - α ^ k)) + η * B :=
            add_le_add (mul_le_mul_of_nonneg_left ih hα0.le) (mul_le_mul_of_nonneg_left (hu k) hη.le)
        _ = α ^ (k + 1) * ‖w 0‖ + (B / lam) * (1 - α ^ (k + 1)) := by
            rw [pow_succ']
            dsimp only [α]; field_simp [hlam.ne']; ring
  refine ⟨h1, ?_, ?_⟩
  · intro t
    have hnn : 0 ≤ (B / lam) * α ^ t := by positivity
    linarith [h1 t]
  · intro h0 t
    have hαt_nn : 0 ≤ α ^ t := pow_nonneg hα0.le t
    have hle : α ^ t * ‖w 0‖ ≤ α ^ t * (B / lam) := mul_le_mul_of_nonneg_left h0 hαt_nn
    linarith [h1 t]

end DecoupledWD

/-! ### 4. Concrete Quantitative Witnesses (`signsgd_hb_wd_o15_witness`) -/

section Witnesses

/-- **O15 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `SignSGD` on `g = (3, -4)`: `∑ g_i * sign(g_i) = 7 = ‖g‖_1`, `‖g‖_2 = 5 < 7`;
2. Heavy-Ball at `η * lam = 1/4`: optimal `β* = 1/4`, critical rate **`1/2`** vs. GD **`3/4`**,
   exact trajectory value `x 2 = 3/4` (`x 0 = x 1 = 1`);
3. Decoupled WD (`B = 1, lam = 1/2, η = 1/4`): absorbing ball radius **`2`** invariant for all `t`! -/
theorem signsgd_hb_wd_o15_witness :
    (let g : Fin 2 → ℝ := ![3, -4];
      ∑ i : Fin 2, g i * vecSign (g i) = 7 ∧ Real.sqrt (l2NormSq g) = 5 ∧
      Real.sqrt (l2NormSq g) < l1Norm_o15 g) ∧
    (let rStar := 1 - Real.sqrt (1 / 4 : ℝ);
      rStar = 1 / 2 ∧ rStar ^ 2 = 1 / 4 ∧ rStar < 1 - (1 / 4 : ℝ) ∧
      ∀ x : ℕ → ℝ, x 0 = 1 → x 1 = 1 →
        (∀ t, x (t + 2) = (1 - (1 / 4 : ℝ) + rStar ^ 2) * x (t + 1) - rStar ^ 2 * x t) →
        x 2 = 3 / 4) ∧
    (∀ (w u : ℕ → ℝ), (∀ t, |u t| ≤ 1) →
      (∀ t, w (t + 1) = (1 - (1 / 4 : ℝ) * (1 / 2)) * w t - (1 / 4) * u t) →
      |w 0| ≤ 2 → ∀ t, |w t| ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    have hl1 : l1Norm_o15 g = 7 := by simp [l1Norm_o15, g, Fin.sum_univ_two]; norm_num
    have hl2 : l2NormSq g = 25 := by simp [l2NormSq, g, Fin.sum_univ_two]; norm_num
    have hdu := (signsgd_linf_duality g 0).2.1.2
    refine ⟨by rw [hdu, hl1], by rw [hl2]; norm_num, by rw [hl2, hl1]; norm_num⟩
  · intro rStar
    have hr : rStar = 1 / 2 := by dsimp only [rStar]; norm_num
    have hhb := heavy_ball_critical_damping (η := 1 / 4) (lam := 1) (by norm_num) (by norm_num)
    refine ⟨hr, by rw [hr]; norm_num, by rw [hr]; norm_num, ?_⟩
    intro x hx0 hx1 hrec
    have hx2 := hhb.2.2.2 x hx0 hx1 (fun t => by
      have h := hrec t; dsimp only [rStar] at h; norm_num at h ⊢; exact h) 2
    norm_num at hx2; exact hx2
  · intro w u hu hstep h0 t
    have hwd := (decoupled_wd_absorbing_ball w u (η := 1 / 4) (lam := 1 / 2) (B := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simpa [Real.norm_eq_abs] using hu) (by simpa using hstep)).2.2
    have h := hwd (by norm_num; simpa [Real.norm_eq_abs] using h0) t
    norm_num at h; simpa [Real.norm_eq_abs] using h

end Witnesses

end TheoryLab.NNSubRiemannian
