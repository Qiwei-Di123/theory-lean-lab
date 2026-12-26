import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O10AdamBiasL2AndSAM

/-!
# O17 (`O01 × O03 × O08 × O10 × O14 × O15 × O16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`):
# Hilbert-Space `L`-Smooth Descent & `O(1/T)` Stationarity, `Polyak` Step Size Contraction & `Adam` `L_∞` Moment Envelope

Formalizes three foundational optimization convergence & boundedness theorems:

1. **Hilbert-Space `L`-Smooth Descent Lemma, `2/L` EoS Window & `O(1/T)` Stationarity
   (`hilbert_lsmooth_descent_and_stationarity`)**:
   - Over ANY real inner-product space `E`, converts the standard quadratic smoothness upper bound
     `f(x - η • g) ≤ f(x) - η ‖g‖² + (L/2) ‖η • g‖²` to `f(x - η • g) ≤ f(x) - η(1 - Lη/2) ‖g‖²`.
   - Proves exact global maximum of `η(1 - Lη/2)` at **`η* = 1/L`** (value `1/(2L)`), exact strict
     descent window `0 < η < 2/L` (and vanishing at `η = 2/L`), exact telescoping gradient-norm-sq
     sum bound, and non-convex **`O(1/T)`** stationarity:
     `∃ t ∈ Finset.range T, ‖g_t‖² ≤ 2 (f(x₀) - f_*) / (T · η (2 - Lη))` (`≤ 2L (f(x₀) - f_*) / T`
     at `η = 1/L`)!

2. **Hilbert-Space `Polyak` Step Size Pythagorean Contraction (`hilbert_polyak_step_contraction`)**:
   - Over ANY real inner-product space `E`, for `η_t = (f(x_t) - f_*) / ‖g_t‖²` (`g_t ≠ 0`,
     `f_* ≤ f(x_t)`, convexity `f(x_t) - f_* ≤ ⟪g_t, x_t - x_*⟫_ℝ`), proves exact contraction:
     **`‖(x_t - η_t • g_t) - x_*‖² ≤ ‖x_t - x_*‖² - (f(x_t) - f_*)² / ‖g_t‖²`**!
   - Under a PL / quadratic-growth ratio `(f(x_t) - f_*)² / ‖g_t‖² ≥ ρ ‖x_t - x_*‖²` (`0 ≤ ρ ≤ 1`),
     proves exact multi-step linear convergence **`‖x_T - x_*‖² ≤ (1 - ρ)^T ‖x_0 - x_*‖²`**!

3. **Stateful `EMA` / `Adam` Bounded-Gradient `L_∞` Envelope (`adam_ema_linf_envelope`)**:
   - Reuses `O01.emaIter`, `O08.emaIter_zero_eq_sum`, and `O10.emaIter_zero_const`.
   - For ANY gradient sequence `g : ℕ → ℝ` with `∀ k, |g k| ≤ G` (`G ≥ 0`), `0 ≤ β₁ < 1`,
     `0 ≤ β₂ < 1`, `ε > 0`, and `t ≥ 1`, proves:
     - `|m_t| ≤ (1 - β₁^t) G` and **`|m̂_t| ≤ G`**;
     - `0 ≤ v_t ≤ (1 - β₂^t) G²` and **`0 ≤ v̂_t ≤ G²`**;
     - **`|m̂_t| / (√v̂_t + ε) ≤ G / ε`**!

4. **Concrete Quantitative Witnesses (`smooth_polyak_adam_o17_witness`)**:
   - `L = 4`: `η* = 1/4` gives `1/8`, `η = 1/2` gives `0`, `T = 10` gives `∃ t < 10, g_t² ≤ (4/5) Δf`;
   - `Polyak` on `f(x) = 2 ‖x‖²` in `ℝ²` (`x₀ = (3, 4)`): `η₀ = 1/8`, `x₁ = (3/2, 2)`,
     `‖x₁‖² = 25/4 ≤ 75/4`;
   - `Adam` envelope (`β₁ = 9/10, β₂ = 99/100, G = 5, ε = 1/2, t = 10`): `v̂_10 ≤ 25` and
     `|m̂_10| / (√v̂_10 + 1/2) ≤ 10`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert-Space `L`-Smooth Descent Lemma & `O(1/T)` Stationarity (`O03 × O14`) -/

section SmoothDescent

/-- **O17 Theorem 1 (`L`-Smooth Descent Lemma, `2/L` EoS Window & `O(1/T)` Stationarity)**:
Over ANY real inner-product space `E` and `L > 0`:
1. Exact optimal coefficient: `∀ η : ℝ, η * (1 - L * η / 2) ≤ 1 / (2 * L)` (with equality iff
   `η = 1 / L`), strictly `> 0 ↔ 0 < η ∧ η < 2 / L`, and `= 0` at `η = 2 / L`;
2. Hilbert-space descent step: `f (x - η • g) ≤ f x - η * ‖g‖² + (L / 2) * ‖η • g‖²` implies
   `f (x - η • g) ≤ f x - η * (1 - L * η / 2) * ‖g‖²`;
3. Telescoping sum & non-convex `O(1/T)` stationarity: for any `0 < η < 2 / L`, `T ≥ 1`,
   `f_* ≤ fVal t`, `0 ≤ gNormSq t`, and `fVal (t + 1) ≤ fVal t - η * (1 - L * η / 2) * gNormSq t`,
   `∑_{t < T} gNormSq t ≤ 2 * (fVal 0 - f_*) / (η * (2 - L * η))` AND
   `∃ t ∈ Finset.range T, gNormSq t ≤ 2 * (fVal 0 - f_*) / (T * η * (2 - L * η))`
   (which equals `2 * L * (fVal 0 - f_*) / T` at `η = 1 / L`)! -/
theorem hilbert_lsmooth_descent_and_stationarity {L : ℝ} (hL : 0 < L) :
    (∀ η : ℝ, η * (1 - L * η / 2) ≤ 1 / (2 * L) ∧
      (η * (1 - L * η / 2) = 1 / (2 * L) ↔ η = 1 / L) ∧
      (0 < η * (1 - L * η / 2) ↔ 0 < η ∧ η < 2 / L)) ∧
    ((2 / L) * (1 - L * (2 / L) / 2) = 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (x g : E) (η : ℝ),
      f (x - η • g) ≤ f x - η * ‖g‖ ^ 2 + (L / 2) * ‖η • g‖ ^ 2 →
      f (x - η • g) ≤ f x - η * (1 - L * η / 2) * ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar η : ℝ) (T : ℕ),
      1 ≤ T → 0 < η → η < 2 / L →
      (∀ t : ℕ, fStar ≤ fVal t) →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - η * (1 - L * η / 2) * gNormSq t) →
      (∑ t ∈ Finset.range T, gNormSq t ≤ 2 * (fVal 0 - fStar) / (η * (2 - L * η))) ∧
      (∃ t ∈ Finset.range T,
        gNormSq t ≤ 2 * (fVal 0 - fStar) / ((T : ℝ) * η * (2 - L * η)))) := by
  refine ⟨?_, by field_simp [hL.ne']; ring, ?_, ?_⟩
  · intro η
    have hdiff : 1 / (2 * L) - η * (1 - L * η / 2) = (L / 2) * (η - 1 / L) ^ 2 := by
      field_simp [hL.ne']; ring
    refine ⟨by nlinarith [hdiff, sq_nonneg (η - 1 / L)], ?_, ?_⟩
    · constructor
      · intro heq
        have hsq : (η - 1 / L) ^ 2 = 0 := by nlinarith [hdiff]
        linarith [pow_eq_zero_iff (by norm_num) |>.mp hsq]
      · intro heq; subst heq; field_simp [hL.ne']; ring
    · constructor
      · intro hpos
        by_cases hη0 : 0 < η
        · refine ⟨hη0, ?_⟩
          have h1 : 0 < 1 - L * η / 2 := (mul_pos_iff_of_pos_left hη0).mp hpos
          rw [lt_div_iff₀ hL]; linarith
        · push_neg at hη0
          have h1 : 0 ≤ 1 - L * η / 2 := by nlinarith
          nlinarith
      · rintro ⟨hη0, hηhi⟩
        have hLη : L * η < 2 := by rwa [lt_div_iff₀ hL, mul_comm] at hηhi
        exact mul_pos hη0 (by linarith)
  · intro E _ _ f x g η hquad
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hquad
    linarith
  · intro fVal gNormSq fStar η T hT hη0 hηhi hlow hstep
    have hLη : L * η < 2 := by rwa [lt_div_iff₀ hL, mul_comm] at hηhi
    have hc_pos : 0 < η * (2 - L * η) := mul_pos hη0 (by linarith)
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n, η * (1 - L * η / 2) * gNormSq t ≤ fVal 0 - fVal n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        linarith [ih, hstep k]
    have hteleT := htele T
    have hsum_scaled : (η * (2 - L * η) / 2) * ∑ t ∈ Finset.range T, gNormSq t ≤ fVal 0 - fStar := by
      have h1 : ∑ t ∈ Finset.range T, η * (1 - L * η / 2) * gNormSq t =
          (η * (2 - L * η) / 2) * ∑ t ∈ Finset.range T, gNormSq t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      linarith [hteleT, hlow T, h1]
    have hsum_le : ∑ t ∈ Finset.range T, gNormSq t ≤ 2 * (fVal 0 - fStar) / (η * (2 - L * η)) := by
      rw [le_div_iff₀ hc_pos]
      linarith [hsum_scaled]
    refine ⟨hsum_le, ?_⟩
    by_contra hnone
    push_neg at hnone
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgt : ∑ _t ∈ Finset.range T, (2 * (fVal 0 - fStar) / ((T : ℝ) * η * (2 - L * η))) <
        ∑ t ∈ Finset.range T, gNormSq t := by
      have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      exact Finset.sum_lt_sum_of_nonempty hne fun t ht => hnone t ht
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
    have heq : (T : ℝ) * (2 * (fVal 0 - fStar) / ((T : ℝ) * η * (2 - L * η))) =
        2 * (fVal 0 - fStar) / (η * (2 - L * η)) := by
      field_simp [hTpos.ne', hc_pos.ne']
    linarith [hgt, hsum_le, heq]

end SmoothDescent

/-! ### 2. Hilbert-Space `Polyak` Step Size Contraction (`O03 × O14 × O15`) -/

section PolyakStep

/-- **O17 Theorem 2 (Hilbert-Space `Polyak` Step Size Pythagorean Contraction & Linear Rate)**:
Over ANY real inner-product space `E`:
1. One-step exact contraction: for `g ≠ 0`, `f_* ≤ fx`, and convex inequality
   `fx - f_* ≤ ⟪g, x - x_*⟫_ℝ`, setting `η = (fx - f_*) / ‖g‖²` yields
   `‖(x - η • g) - x_*‖² ≤ ‖x - x_*‖² - (fx - f_*)² / ‖g‖²`;
2. Multi-step linear rate: if `∀ t, ‖x (t + 1) - x_*‖² ≤ (1 - ρ) * ‖x t - x_*‖²` (`0 ≤ ρ ≤ 1`),
   then `∀ T : ℕ, ‖x T - x_*‖² ≤ (1 - ρ)^T * ‖x 0 - x_*‖²`. -/
theorem hilbert_polyak_step_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (x xStar g : E) (fx fStar : ℝ),
      g ≠ 0 → fStar ≤ fx → fx - fStar ≤ inner ℝ g (x - xStar) →
      let η := (fx - fStar) / ‖g‖ ^ 2
      ‖(x - η • g) - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (fx - fStar) ^ 2 / ‖g‖ ^ 2) ∧
    (∀ (x : ℕ → E) (xStar : E) {ρ : ℝ}, 0 ≤ ρ → ρ ≤ 1 →
      (∀ t : ℕ, ‖x (t + 1) - xStar‖ ^ 2 ≤ (1 - ρ) * ‖x t - xStar‖ ^ 2) →
      ∀ T : ℕ, ‖x T - xStar‖ ^ 2 ≤ (1 - ρ) ^ T * ‖x 0 - xStar‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro x xStar g fx fStar hg hlow hconv η
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hη_nn : 0 ≤ η := div_nonneg (by linarith) hg_pos.le
    have hrew : (x - η • g) - xStar = (x - xStar) - η • g := by abel
    rw [hrew, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm g (x - xStar)]
    have hmul : 2 * η * (fx - fStar) ≤ 2 * η * inner ℝ g (x - xStar) :=
      mul_le_mul_of_nonneg_left hconv (by linarith)
    have hsimp : 2 * η * (fx - fStar) - η ^ 2 * ‖g‖ ^ 2 = (fx - fStar) ^ 2 / ‖g‖ ^ 2 := by
      dsimp only [η]; field_simp [hg_pos.ne']; ring
    linarith
  · intro x xStar ρ hρ0 hρ1 hstep T
    induction T with
    | zero => simp
    | succ k ih =>
      calc ‖x (k + 1) - xStar‖ ^ 2
          ≤ (1 - ρ) * ‖x k - xStar‖ ^ 2 := hstep k
        _ ≤ (1 - ρ) * ((1 - ρ) ^ k * ‖x 0 - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - ρ) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 := by rw [pow_succ']; ring

end PolyakStep

/-! ### 3. Stateful `EMA` / `Adam` Bounded-Gradient `L_∞` Envelope (`O01 × O08 × O10 × O16`) -/

section AdamEnvelope

/-- **O17 Theorem 3 (Stateful `EMA` / `Adam` Bounded-Gradient `L_∞` Envelope)**:
Reusing `O01.emaIter`, `O08.emaIter_zero_eq_sum`, and `O10.emaIter_zero_const`, for ANY gradient
history `g : ℕ → ℝ` satisfying `∀ k, |g k| ≤ G` (`G ≥ 0`), `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, `ε > 0`,
and `t ≥ 1`:
1. `|emaIter β₁ 0 g t| ≤ (1 - β₁^t) * G` and `|m̂_t| ≤ G`;
2. `0 ≤ emaIter β₂ 0 (g²) t ≤ (1 - β₂^t) * G²` and `0 ≤ v̂_t ≤ G²`;
3. `|m̂_t| / (√v̂_t + ε) ≤ G / ε`. -/
theorem adam_ema_linf_envelope (g : ℕ → ℝ) {G β₁ β₂ ε : ℝ}
    (hG : 0 ≤ G) (hg : ∀ k, |g k| ≤ G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) {t : ℕ} (ht : 1 ≤ t) :
    let m := emaIter β₁ 0 g t
    let v := emaIter β₂ 0 (fun k => (g k) ^ 2) t
    let mHat := m / (1 - β₁ ^ t)
    let vHat := v / (1 - β₂ ^ t)
    |m| ≤ (1 - β₁ ^ t) * G ∧
    |mHat| ≤ G ∧
    0 ≤ v ∧ v ≤ (1 - β₂ ^ t) * G ^ 2 ∧
    0 ≤ vHat ∧ vHat ≤ G ^ 2 ∧
    |mHat| / (Real.sqrt vHat + ε) ≤ G / ε := by
  intro m v mHat vHat
  have h1m1 : 0 < 1 - β₁ ^ t := by linarith [pow_lt_one₀ hβ₁0 hβ₁1 (by positivity : t ≠ 0)]
  have h1m2 : 0 < 1 - β₂ ^ t := by linarith [pow_lt_one₀ hβ₂0 hβ₂1 (by positivity : t ≠ 0)]
  have hm_bound : |m| ≤ (1 - β₁ ^ t) * G := by
    dsimp only [m]
    rw [emaIter_zero_eq_sum, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β₁)]
    calc (1 - β₁) * |∑ k ∈ Finset.range t, β₁ ^ (t - 1 - k) * g k|
        ≤ (1 - β₁) * ∑ k ∈ Finset.range t, |β₁ ^ (t - 1 - k) * g k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ ≤ (1 - β₁) * ∑ k ∈ Finset.range t, β₁ ^ (t - 1 - k) * G := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by linarith)
            rw [abs_mul, abs_of_nonneg (pow_nonneg hβ₁0 _)]
            exact mul_le_mul_of_nonneg_left (hg k) (pow_nonneg hβ₁0 _)
      _ = emaIter β₁ 0 (fun _ => G) t := (emaIter_zero_eq_sum β₁ (fun _ => G) t).symm
      _ = (1 - β₁ ^ t) * G := emaIter_zero_const β₁ G (ne_of_lt hβ₁1) t
  have hmHat_bound : |mHat| ≤ G := by
    dsimp only [mHat]
    rw [abs_div, abs_of_pos h1m1, div_le_iff₀ h1m1]
    linarith [hm_bound]
  have hv_nn : 0 ≤ v := by
    dsimp only [v]; rw [emaIter_zero_eq_sum]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (pow_nonneg hβ₂0 _) (sq_nonneg _))
  have hv_bound : v ≤ (1 - β₂ ^ t) * G ^ 2 := by
    dsimp only [v]; rw [emaIter_zero_eq_sum]
    calc (1 - β₂) * ∑ k ∈ Finset.range t, β₂ ^ (t - 1 - k) * (g k) ^ 2
        ≤ (1 - β₂) * ∑ k ∈ Finset.range t, β₂ ^ (t - 1 - k) * G ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by linarith)
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ₂0 _)
            have : |g k| ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg k) 2
            rwa [sq_abs] at this
      _ = emaIter β₂ 0 (fun _ => G ^ 2) t := (emaIter_zero_eq_sum β₂ (fun _ => G ^ 2) t).symm
      _ = (1 - β₂ ^ t) * G ^ 2 := emaIter_zero_const β₂ (G ^ 2) (ne_of_lt hβ₂1) t
  have hvHat_nn : 0 ≤ vHat := div_nonneg hv_nn h1m2.le
  have hvHat_bound : vHat ≤ G ^ 2 := by
    dsimp only [vHat]; rw [div_le_iff₀ h1m2]; linarith [hv_bound]
  have hstep_bound : |mHat| / (Real.sqrt vHat + ε) ≤ G / ε := by
    have hden_pos : 0 < Real.sqrt vHat + ε := by linarith [Real.sqrt_nonneg vHat]
    calc |mHat| / (Real.sqrt vHat + ε)
        ≤ G / (Real.sqrt vHat + ε) := div_le_div_of_nonneg_right hmHat_bound hden_pos.le
      _ ≤ G / ε := div_le_div_of_nonneg_left hG hε (by linarith [Real.sqrt_nonneg vHat])
  exact ⟨hm_bound, hmHat_bound, hv_nn, hv_bound, hvHat_nn, hvHat_bound, hstep_bound⟩

end AdamEnvelope

/-! ### 4. Concrete Quantitative Witnesses (`smooth_polyak_adam_o17_witness`) -/

section Witnesses

/-- **O17 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `L = 4`: `η* = 1/4` gives `1/8`, `η = 1/2` gives `0`, and `T = 10` gives
   `∃ t ∈ Finset.range 10, gNormSq t ≤ (4 / 5) * (fVal 0 - fStar)`;
2. `Polyak` on `f(x) = 2 ‖x‖²` in `ℝ²` (`x₀ = (3, 4)`): `f(x₀) = 50`, `g₀ = (12, 16)`, `η₀ = 1/8`,
   `x₁ = (3/2, 2)`, and `‖x₁‖² = 25/4 ≤ 75/4 = ‖x₀‖² - 50²/400`;
3. `Adam` envelope (`β₁ = 9/10, β₂ = 99/100, G = 5, ε = 1/2, t = 10`):
   `v̂_10 ≤ 25` and `|m̂_10| / (√v̂_10 + 1/2) ≤ 10`. -/
theorem smooth_polyak_adam_o17_witness :
    ((1 / 4 : ℝ) * (1 - 4 * (1 / 4) / 2) = 1 / 8 ∧
     (1 / 2 : ℝ) * (1 - 4 * (1 / 2) / 2) = 0 ∧
     ∀ (fVal gNormSq : ℕ → ℝ) (fStar : ℝ),
       (∀ t, fStar ≤ fVal t) →
       (∀ t, fVal (t + 1) ≤ fVal t - (1 / 4) * (1 - 4 * (1 / 4) / 2) * gNormSq t) →
       ∃ t ∈ Finset.range 10, gNormSq t ≤ (4 / 5) * (fVal 0 - fStar)) ∧
    (let x₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let g₀ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • x₀
     let f₀ : ℝ := 2 * ‖x₀‖ ^ 2
     let η₀ : ℝ := f₀ / ‖g₀‖ ^ 2
     f₀ = 50 ∧ η₀ = 1 / 8 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 = 25 / 4 ∧
     ‖x₀ - η₀ • g₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 - f₀ ^ 2 / ‖g₀‖ ^ 2) ∧
    (∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 5) →
      let mHat := emaIter (9 / 10) 0 g 10 / (1 - (9 / 10 : ℝ) ^ 10)
      let vHat := emaIter (99 / 100) 0 (fun k => (g k) ^ 2) 10 / (1 - (99 / 100 : ℝ) ^ 10)
      vHat ≤ 25 ∧ |mHat| / (Real.sqrt vHat + 1 / 2) ≤ 10) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · intro fVal gNormSq fStar hlow hstep
    have hsm := (hilbert_lsmooth_descent_and_stationarity.{0} (L := 4) (by norm_num)).2.2.2
      fVal gNormSq fStar (1 / 4) 10 (by norm_num) (by norm_num) (by norm_num) hlow hstep
    obtain ⟨t, ht, hle⟩ := hsm.2
    refine ⟨t, ht, ?_⟩
    have heq : 2 * (fVal 0 - fStar) / ((10 : ℝ) * (1 / 4) * (2 - 4 * (1 / 4))) =
        (4 / 5) * (fVal 0 - fStar) := by ring
    exact heq ▸ hle
  · intro x₀ g₀ f₀ η₀
    have hx_sq : ‖x₀‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
    have hg_sq : ‖g₀‖ ^ 2 = 400 := by
      dsimp only [g₀]; rw [norm_smul, Real.norm_eq_abs, mul_pow, hx_sq]; norm_num
    have hf₀ : f₀ = 50 := by dsimp only [f₀]; rw [hx_sq]; norm_num
    have hη₀ : η₀ = 1 / 8 := by dsimp only [η₀]; rw [hf₀, hg_sq]; norm_num
    have hx1_sq : ‖x₀ - η₀ • g₀‖ ^ 2 = 25 / 4 := by
      rw [hη₀]; dsimp only [g₀]
      rw [smul_smul, show (1 / 8 : ℝ) * 4 = 1 / 2 by norm_num]
      rw [show x₀ - (1 / 2 : ℝ) • x₀ = (1 / 2 : ℝ) • x₀ by module]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, hx_sq]; norm_num
    have hg_ne : g₀ ≠ 0 := by intro h; rw [h, norm_zero] at hg_sq; norm_num at hg_sq
    have hconv : f₀ - 0 ≤ inner ℝ g₀ (x₀ - 0) := by
      dsimp only [g₀]; rw [sub_zero, sub_zero, inner_smul_left, real_inner_self_eq_norm_sq, hx_sq, hf₀]
      norm_num
    have hpol := (hilbert_polyak_step_contraction (E := EuclideanSpace ℝ (Fin 2))).1
      x₀ 0 g₀ f₀ 0 hg_ne (by linarith [hf₀]) hconv
    simpa [sub_zero, η₀] using (show f₀ = 50 ∧ η₀ = 1 / 8 ∧ ‖x₀ - η₀ • g₀‖ ^ 2 = 25 / 4 ∧
      ‖x₀ - η₀ • g₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 - f₀ ^ 2 / ‖g₀‖ ^ 2 from
      ⟨hf₀, hη₀, hx1_sq, by simpa [sub_zero] using hpol⟩)
  · intro g hg
    have henv := adam_ema_linf_envelope g (G := 5) (β₁ := 9 / 10) (β₂ := 99 / 100) (ε := 1 / 2)
      (by norm_num) hg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (t := 10) (by norm_num)
    exact ⟨by simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num] using henv.2.2.2.2.2.1,
      by simpa only [show (5 : ℝ) / (1 / 2) = 10 by norm_num] using henv.2.2.2.2.2.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
