import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# D16 (`D04 × D13 × D15 × A01 × O17` | Deepens `D-1`, `D-3`, `D-4`, `D-5`):
# Hilbert Strong-Convexity ⇒ `PL` Linear Rate & `κ log(1/ε)` Complexity, and Arbitrary-`K` `Hedge` `O(√T log K)` Regret

Formalizes two foundational convergence & online-learning theorems:

1. **Hilbert-Space `μ`-Strong-Convexity ⇒ `μ`-`PL`, `GD` Linear Rate & `κ log(Δf₀/ε)` Complexity
   (`hilbert_strong_convex_implies_pl_and_linear_rate`)**:
   - Over ANY real inner-product space `E`, proves the exact completion-of-squares implication:
     `f y ≥ f x + ⟪g, y - x⟫_ℝ + (μ/2) ‖y - x‖²` (`μ > 0`) ⇒ **`2 * μ * (f x - f y) ≤ ‖g‖²`**.
   - Combines with `O17`-style `1/L`-smooth descent (`0 < μ ≤ L`) to prove exact global linear
     convergence **`f(x_T) - f_* ≤ (1 - μ / L)^T * (f(x_0) - f_*)`**, exponential envelope
     `≤ exp(-T / κ) * (f(x_0) - f_*)` (`κ = L / μ`), and exact condition-number complexity:
     **`κ * log(Δf₀ / ε) ≤ T ⇒ f(x_T) - f_* ≤ ε`**!

2. **Arbitrary-`K` `Hedge` / Exponentiated-Gradient Online Regret Bound (`exp_neg_le_quad`, `hedge_online_regret_bound`)**:
   - Proves the exact elementary inequality **`exp(-u) ≤ 1 - u + u² / 2`** for ALL `u ≥ 0`.
   - For ANY `K ≥ 1`, horizon `T : ℕ`, learning rate `η > 0`, bounded losses `0 ≤ ℓ t i ≤ 1`,
     and Gibbs weights `w_t(i) = exp(-η ∑_{s < t} ℓ s i)` with `p_t(i) = w_t(i) / ∑_j w_t(j)`:
     - Exact additive online regret bound for EVERY expert `i_* : Fin K`:
       **`∑_{t < T} (∑_i p_t(i) ℓ_t(i)) - ∑_{t < T} ℓ_t(i_*) ≤ log K / η + η * T / 2`**!
     - Exact optimal learning-rate tuning (`K ≥ 2, T ≥ 1`, `η* = √(2 log K / T)`):
       **`regret ≤ √(2 * T * log K)`** (average regret `≤ √(2 log K / T)`)!

3. **Concrete Quantitative Witnesses (`sc_pl_hedge_d16_witness`)**:
   - Condition number `κ = 10` (`L = 10, μ = 1`): `(9/10)^T ≤ exp(-T/10)` and `T = 23` achieves
     exact `10×` suboptimality reduction `(9/10)^23 < 1/10`;
   - `Hedge` (`K = 4, T = 16, η = 1/2`): regret `≤ 2 log 4 + 4`; tuned `K = 4, T = 8`:
     regret `≤ √(16 log 4) = 4 √(log 4)`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert-Space `μ`-Strong-Convexity ⇒ `μ`-`PL` & Linear Rate (`D04 × O17`) -/

section StrongConvexPL

/-- **D16 Theorem 1 (Hilbert-Space `μ`-Strong-Convexity ⇒ `μ`-`PL`, `GD` Linear Rate & `κ` Complexity)**:
Over ANY real inner-product space `E`:
1. Exact `μ`-strong-convexity ⇒ `μ`-`PL`: for `μ > 0`,
   `f y ≥ f x + ⟪g, y - x⟫_ℝ + (μ/2) ‖y - x‖²` implies `2 * μ * (f x - f y) ≤ ‖g‖²`;
2. Global linear convergence for `0 < μ ≤ L` under `1/L`-smooth descent
   `fVal (t + 1) ≤ fVal t - (1 / (2 * L)) * gNormSq t` and `2 * μ * (fVal t - fStar) ≤ gNormSq t`:
   `fVal T - fStar ≤ (1 - μ / L)^T * (fVal 0 - fStar)` AND
   `fVal T - fStar ≤ exp(-(T : ℝ) / (L / μ)) * (fVal 0 - fStar)`;
3. Exact condition-number complexity (`κ = L / μ`, `Δf₀ > 0`, `ε > 0`):
   `κ * log(Δf₀ / ε) ≤ T → fVal T - fStar ≤ ε`! -/
theorem hilbert_strong_convex_implies_pl_and_linear_rate :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x y g : E) (fx fy μ : ℝ),
      0 < μ → fx + inner ℝ g (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ fy →
      2 * μ * (fx - fy) ≤ ‖g‖ ^ 2) ∧
    (∀ (fVal gNormSq : ℕ → ℝ) (fStar μ L : ℝ),
      0 < μ → μ ≤ L →
      fStar ≤ fVal 0 →
      (∀ t : ℕ, fVal (t + 1) ≤ fVal t - (1 / (2 * L)) * gNormSq t) →
      (∀ t : ℕ, 2 * μ * (fVal t - fStar) ≤ gNormSq t) →
      ∀ T : ℕ,
        fVal T - fStar ≤ (1 - μ / L) ^ T * (fVal 0 - fStar) ∧
        fVal T - fStar ≤ Real.exp (-(T : ℝ) / (L / μ)) * (fVal 0 - fStar) ∧
        (∀ ε : ℝ, 0 < ε → 0 < fVal 0 - fStar →
          (L / μ) * Real.log ((fVal 0 - fStar) / ε) ≤ (T : ℝ) →
          fVal T - fStar ≤ ε)) := by
  refine ⟨?_, ?_⟩
  · intro E _ _ x y g fx fy μ hμ hsc
    have hsq_nn : 0 ≤ ‖(y - x) + μ⁻¹ • g‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm g (y - x)] at hsq_nn
    have hmul := mul_le_mul_of_nonneg_left hsq_nn (by positivity : 0 ≤ μ / 2)
    have hsimp : (μ / 2) * (‖y - x‖ ^ 2 + 2 * (μ⁻¹ * inner ℝ g (y - x)) + (μ⁻¹ ^ 2 * ‖g‖ ^ 2)) =
        (μ / 2) * ‖y - x‖ ^ 2 + inner ℝ g (y - x) + ‖g‖ ^ 2 / (2 * μ) := by
      field_simp [hμ.ne']
    rw [hsimp] at hmul
    have hbound : fx - fy ≤ ‖g‖ ^ 2 / (2 * μ) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2 * μ)
    have hsimp2 : 2 * μ * (‖g‖ ^ 2 / (2 * μ)) = ‖g‖ ^ 2 := by field_simp [hμ.ne']
    linarith
  · intro fVal gNormSq fStar μ L hμ hμL h0_nn hdesc hpl T
    have hL : 0 < L := lt_of_lt_of_le hμ hμL
    have hκ_pos : 0 < L / μ := div_pos hL hμ
    have hratio_nn : 0 ≤ 1 - μ / L := by
      have : μ / L ≤ 1 := (div_le_one hL).mpr hμL
      linarith
    have hlin : fVal T - fStar ≤ (1 - μ / L) ^ T * (fVal 0 - fStar) := by
      induction T with
      | zero => simp
      | succ k ih =>
        have hstep : fVal (k + 1) - fStar ≤ (1 - μ / L) * (fVal k - fStar) := by
          have h1 : (1 / (2 * L)) * (2 * μ * (fVal k - fStar)) ≤ (1 / (2 * L)) * gNormSq k :=
            mul_le_mul_of_nonneg_left (hpl k) (by positivity)
          have h2 : (1 / (2 * L)) * (2 * μ * (fVal k - fStar)) = (μ / L) * (fVal k - fStar) := by
            field_simp [hL.ne']
          linarith [hdesc k, h1, h2]
        calc fVal (k + 1) - fStar
            ≤ (1 - μ / L) * (fVal k - fStar) := hstep
          _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (fVal 0 - fStar)) :=
              mul_le_mul_of_nonneg_left ih hratio_nn
          _ = (1 - μ / L) ^ (k + 1) * (fVal 0 - fStar) := by rw [pow_succ']; ring
    have hexp_step : 1 - μ / L ≤ Real.exp (-(μ / L)) := by
      linarith [Real.add_one_le_exp (-(μ / L))]
    have hpow_le : (1 - μ / L) ^ T ≤ Real.exp (-(T : ℝ) / (L / μ)) := by
      calc (1 - μ / L) ^ T
          ≤ (Real.exp (-(μ / L))) ^ T := pow_le_pow_left₀ hratio_nn hexp_step T
        _ = Real.exp ((T : ℝ) * (-(μ / L))) := (Real.exp_nat_mul _ T).symm
        _ = Real.exp (-(T : ℝ) / (L / μ)) := by
            congr 1; field_simp [hμ.ne', hL.ne']
    have hexp_bound : fVal T - fStar ≤ Real.exp (-(T : ℝ) / (L / μ)) * (fVal 0 - fStar) :=
      le_trans hlin (mul_le_mul_of_nonneg_right hpow_le (by linarith))
    refine ⟨hlin, hexp_bound, ?_⟩
    intro ε hε hΔ_pos hT_ge
    have harg : -(T : ℝ) / (L / μ) ≤ Real.log (ε / (fVal 0 - fStar)) := by
      have h1 : Real.log ((fVal 0 - fStar) / ε) ≤ (T : ℝ) / (L / μ) := by
        rw [le_div_iff₀ hκ_pos]; linarith
      have h2 : Real.log (ε / (fVal 0 - fStar)) = -Real.log ((fVal 0 - fStar) / ε) := by
        rw [Real.log_div hε.ne' hΔ_pos.ne', Real.log_div hΔ_pos.ne' hε.ne']; ring
      rw [h2, neg_div]; linarith
    have he_le : Real.exp (-(T : ℝ) / (L / μ)) ≤ ε / (fVal 0 - fStar) := by
      calc Real.exp (-(T : ℝ) / (L / μ))
          ≤ Real.exp (Real.log (ε / (fVal 0 - fStar))) := Real.exp_le_exp.mpr harg
        _ = ε / (fVal 0 - fStar) := Real.exp_log (div_pos hε hΔ_pos)
    calc fVal T - fStar
        ≤ Real.exp (-(T : ℝ) / (L / μ)) * (fVal 0 - fStar) := hexp_bound
      _ ≤ (ε / (fVal 0 - fStar)) * (fVal 0 - fStar) :=
          mul_le_mul_of_nonneg_right he_le hΔ_pos.le
      _ = ε := div_mul_cancel₀ ε hΔ_pos.ne'

end StrongConvexPL

/-! ### 2. Arbitrary-`K` `Hedge` / Exponentiated-Gradient `O(√T log K)` Regret (`D13 × D15 × A01`) -/

section HedgeRegret

/-- Elementary quadratic upper bound for `exp (-u)` on `u ≥ 0`:
`exp (-u) ≤ 1 - u + u² / 2`. -/
lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hd := hp.div_const 2
      have : 2 * x / 2 = x := by ring
      rwa [this] at hd
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hsum := (h1.add h2).sub h3
    convert hsum using 1
    ring
  have hmono : Monotone φ := by
    refine monotone_of_deriv_nonneg (fun x => (hderiv x).differentiableAt) fun x => ?_
    rw [(hderiv x).deriv]
    linarith [Real.add_one_le_exp (-x)]
  have h0 : φ 0 ≤ φ u := hmono hu
  dsimp only [φ] at h0
  norm_num at h0
  linarith

/-- Unnormalized `Hedge` / multiplicative-weights Gibbs weight at round `t`. -/
noncomputable def hedgeW {K : ℕ} (η : ℝ) (ℓ : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i)

/-- `Hedge` partition function `Z_t = ∑_i w_t(i)`. -/
noncomputable def hedgeZ {K : ℕ} (η : ℝ) (ℓ : ℕ → Fin K → ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin K, hedgeW η ℓ t i

/-- Normalized `Hedge` probability distribution `p_t(i) = w_t(i) / Z_t`. -/
noncomputable def hedgeP {K : ℕ} (η : ℝ) (ℓ : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  hedgeW η ℓ t i / hedgeZ η ℓ t

/-- **D16 Theorem 2 (Arbitrary-`K` `Hedge` / Exponentiated-Gradient `O(√T log K)` Regret Bound)**:
For ANY `K ≥ 1`, learning rate `η > 0`, bounded losses `0 ≤ ℓ t i ≤ 1`, and horizon `T : ℕ`:
1. Exact additive regret bound against EVERY expert `i_* : Fin K`:
   `∑_{t < T} (∑_i p_t(i) ℓ_t(i)) - ∑_{t < T} ℓ_t(i_*) ≤ log K / η + η * T / 2`;
2. Optimal tuning (`K ≥ 2`, `T ≥ 1`, `η* = √(2 log K / T)`):
   `regret ≤ √(2 * T * log K)` and average regret `≤ √(2 * log K / T)`! -/
theorem hedge_online_regret_bound {K : ℕ} (hK : 1 ≤ K) (ℓ : ℕ → Fin K → ℝ)
    (hℓ0 : ∀ t i, 0 ≤ ℓ t i) (hℓ1 : ∀ t i, ℓ t i ≤ 1) :
    (∀ (η : ℝ) (T : ℕ) (iStar : Fin K), 0 < η →
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) / η + η * (T : ℝ) / 2) ∧
    (2 ≤ K → ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin K,
      let ηStar := Real.sqrt (2 * Real.log (K : ℝ) / (T : ℝ))
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP ηStar ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgen : ∀ (η : ℝ) (T : ℕ) (iStar : Fin K), 0 < η →
      (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar) ≤
        Real.log (K : ℝ) / η + η * (T : ℝ) / 2 := by
    intro η T iStar hη
    have hZ_pos : ∀ t : ℕ, 0 < hedgeZ η ℓ t := fun t => by
      unfold hedgeZ
      exact lt_of_lt_of_le (Real.exp_pos _)
        (Finset.single_le_sum (f := fun i => hedgeW η ℓ t i)
          (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ iStar))
    have hZ_step : ∀ t : ℕ, hedgeZ η ℓ (t + 1) ≤
        hedgeZ η ℓ t * Real.exp (-η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2) := by
      intro t
      have hterm : ∀ i : Fin K, hedgeW η ℓ (t + 1) i ≤
          hedgeW η ℓ t i * (1 - η * ℓ t i + η ^ 2 / 2) := by
        intro i
        have hrew : hedgeW η ℓ (t + 1) i = hedgeW η ℓ t i * Real.exp (-η * ℓ t i) := by
          unfold hedgeW
          rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hq := exp_neg_le_quad (mul_nonneg hη.le (hℓ0 t i))
        have hsq : (η * ℓ t i) ^ 2 ≤ η ^ 2 := by
          rw [mul_pow]
          have : (ℓ t i) ^ 2 ≤ 1 := by nlinarith [hℓ0 t i, hℓ1 t i]
          nlinarith [sq_nonneg η]
        have hbound : Real.exp (-(η * ℓ t i)) ≤ 1 - η * ℓ t i + η ^ 2 / 2 := by linarith
        rw [hrew, show -η * ℓ t i = -(η * ℓ t i) by ring]
        exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      have hsum_le : hedgeZ η ℓ (t + 1) ≤
          hedgeZ η ℓ t * (1 - η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2) := by
        calc hedgeZ η ℓ (t + 1)
            ≤ ∑ i : Fin K, hedgeW η ℓ t i * (1 - η * ℓ t i + η ^ 2 / 2) :=
                Finset.sum_le_sum fun i _ => hterm i
          _ = (∑ i : Fin K, hedgeW η ℓ t i) * (1 + η ^ 2 / 2) -
                η * ∑ i : Fin K, hedgeW η ℓ t i * ℓ t i := by
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = hedgeZ η ℓ t * (1 - η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2) := by
                have hpt : ∑ i : Fin K, hedgeW η ℓ t i * ℓ t i =
                    hedgeZ η ℓ t * ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  unfold hedgeP; field_simp [(hZ_pos t).ne']
                unfold hedgeZ at hpt ⊢; rw [hpt]; ring
      have hexp : 1 - η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2 ≤
          Real.exp (-η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (-η * (∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) + η ^ 2 / 2)]
      exact le_trans hsum_le (mul_le_mul_of_nonneg_left hexp (hZ_pos t).le)
    have hZ_upper : ∀ n : ℕ, hedgeZ η ℓ n ≤ (K : ℝ) *
        Real.exp (-η * (∑ t ∈ Finset.range n, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) +
          (n : ℝ) * η ^ 2 / 2) := by
      intro n
      induction n with
      | zero =>
        simp [hedgeZ, hedgeW]
      | succ k ih =>
        calc hedgeZ η ℓ (k + 1)
            ≤ hedgeZ η ℓ k * Real.exp (-η * (∑ i : Fin K, hedgeP η ℓ k i * ℓ k i) + η ^ 2 / 2) :=
                hZ_step k
          _ ≤ ((K : ℝ) * Real.exp (-η * (∑ t ∈ Finset.range k, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) +
                (k : ℝ) * η ^ 2 / 2)) *
                Real.exp (-η * (∑ i : Fin K, hedgeP η ℓ k i * ℓ k i) + η ^ 2 / 2) :=
                mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
          _ = (K : ℝ) * Real.exp (-η * (∑ t ∈ Finset.range (k + 1), ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) +
                ((k + 1 : ℕ) : ℝ) * η ^ 2 / 2) := by
                rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
                congr 2; push_cast; ring
    have hZ_lower : Real.exp (-η * ∑ t ∈ Finset.range T, ℓ t iStar) ≤ hedgeZ η ℓ T :=
      Finset.single_le_sum (f := fun i => hedgeW η ℓ T i)
        (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ iStar)
    have hcomb := le_trans hZ_lower (hZ_upper T)
    have hlog := Real.log_le_log (Real.exp_pos _) hcomb
    rw [Real.log_exp, Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul : η * ((∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
        (∑ t ∈ Finset.range T, ℓ t iStar)) ≤ Real.log (K : ℝ) + η ^ 2 * (T : ℝ) / 2 := by
      linarith
    have hdiv := (le_div_iff₀' hη).mpr hmul
    calc (∑ t ∈ Finset.range T, ∑ i : Fin K, hedgeP η ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range T, ℓ t iStar)
        ≤ (Real.log (K : ℝ) + η ^ 2 * (T : ℝ) / 2) / η := hdiv
      _ = Real.log (K : ℝ) / η + η * (T : ℝ) / 2 := by field_simp [hη.ne']
  refine ⟨hgen, ?_⟩
  intro hK2 T hT iStar ηStar
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < ηStar := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hlogK_pos) hT_pos)
  have hbound := hgen ηStar T iStar hη_pos
  have heq : Real.log (K : ℝ) / ηStar + ηStar * (T : ℝ) / 2 =
      Real.sqrt (2 * (T : ℝ) * Real.log (K : ℝ)) := by
    have hsq : ηStar ^ 2 = 2 * Real.log (K : ℝ) / (T : ℝ) :=
      Real.sq_sqrt (div_pos (mul_pos (by norm_num) hlogK_pos) hT_pos).le
    have hprod_sq : (Real.log (K : ℝ) / ηStar + ηStar * (T : ℝ) / 2) ^ 2 =
        2 * (T : ℝ) * Real.log (K : ℝ) := by
      have hmul_sq : ηStar ^ 2 * (T : ℝ) = 2 * Real.log (K : ℝ) := by
        rw [hsq]; exact div_mul_cancel₀ _ hT_pos.ne'
      field_simp [hη_pos.ne']
      calc (Real.log (K : ℝ) * 2 + ηStar ^ 2 * (T : ℝ)) ^ 2
          = (Real.log (K : ℝ) * 2 + 2 * Real.log (K : ℝ)) ^ 2 := by rw [hmul_sq]
        _ = Real.log (K : ℝ) * (2 * Real.log (K : ℝ)) * (2 ^ 3) := by ring
        _ = Real.log (K : ℝ) * (ηStar ^ 2 * (T : ℝ)) * (2 ^ 3) := by rw [hmul_sq]
        _ = Real.log (K : ℝ) * ηStar ^ 2 * (T : ℝ) * 2 ^ 3 := by ring
    have hlhs_nn : 0 ≤ Real.log (K : ℝ) / ηStar + ηStar * (T : ℝ) / 2 := by positivity
    rw [← Real.sqrt_sq hlhs_nn, hprod_sq]
  linarith [hbound, heq]

end HedgeRegret

/-! ### 3. Concrete Quantitative Witnesses (`sc_pl_hedge_d16_witness`) -/

section Witnesses

/-- **D16 Theorem 3 (Concrete Quantitative Witnesses)**:
1. Condition number `κ = 10` (`L = 10, μ = 1`): `(9/10)^T ≤ exp(-T/10)` for all `T`, and
   `T = 23` gives exact `10×` suboptimality reduction `(9/10)^23 < 1/10`;
2. `Hedge` (`K = 4, T = 16, η = 1/2`): regret `≤ 2 log 4 + 4`; tuned `K = 4, T = 8`:
   regret `≤ 4 √(log 4)`. -/
theorem sc_pl_hedge_d16_witness :
    ((∀ T : ℕ, (1 - (1 : ℝ) / 10) ^ T ≤ Real.exp (-(T : ℝ) / 10)) ∧
     (9 / 10 : ℝ) ^ 23 < 1 / 10) ∧
    (∀ (ℓ : ℕ → Fin 4 → ℝ), (∀ t i, 0 ≤ ℓ t i) → (∀ t i, ℓ t i ≤ 1) →
      ∀ iStar : Fin 4,
        (∑ t ∈ Finset.range 16, ∑ i : Fin 4, hedgeP (1 / 2) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 16, ℓ t iStar) ≤ 2 * Real.log 4 + 4 ∧
        (∑ t ∈ Finset.range 8, ∑ i : Fin 4, hedgeP (Real.sqrt (2 * Real.log 4 / 8)) ℓ t i * ℓ t i) -
          (∑ t ∈ Finset.range 8, ℓ t iStar) ≤ 4 * Real.sqrt (Real.log 4)) := by
  refine ⟨⟨?_, by norm_num⟩, ?_⟩
  · intro T
    have hstep : 1 - (1 : ℝ) / 10 ≤ Real.exp (-(1 : ℝ) / 10) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 10)]
    calc (1 - (1 : ℝ) / 10) ^ T
        ≤ (Real.exp (-(1 : ℝ) / 10)) ^ T := pow_le_pow_left₀ (by norm_num) hstep T
      _ = Real.exp ((T : ℝ) * (-(1 : ℝ) / 10)) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (-(T : ℝ) / 10) := by congr 1; ring
  · intro ℓ h0 h1 iStar
    have hH := hedge_online_regret_bound (K := 4) (by norm_num) ℓ h0 h1
    refine ⟨?_, ?_⟩
    · have hb := hH.1 (1 / 2) 16 iStar (by norm_num)
      have heq : Real.log (4 : ℝ) / (1 / 2) + (1 / 2) * (16 : ℝ) / 2 = 2 * Real.log 4 + 4 := by ring
      norm_num at hb ⊢
      linarith
    · have hb := hH.2 (by norm_num) 8 (by norm_num) iStar
      have heq : Real.sqrt (2 * (8 : ℝ) * Real.log 4) = 4 * Real.sqrt (Real.log 4) := by
        rw [show (2 : ℝ) * 8 * Real.log 4 = 4 ^ 2 * Real.log 4 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      norm_num at hb ⊢
      linarith [hb, heq]

end Witnesses

end TheoryLab.NNSubRiemannian
