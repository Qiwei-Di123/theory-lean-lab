import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O18ClipAdaGradAndNS3

/-!
# O19 (`O01 × O04 × O15 × O16 × O17 × O18 × D16` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# Hilbert Firm Non-Expansive Projected Subgradient `O(1/√T)` Regret, `NS-3` Multi-Step Doubly-Exponential Rate & `GD` vs. `Heavy-Ball` Condition-Number Separation

Formalizes three clean, high-dimensional optimization theorems directly deepening `O18` and `D16`:

1. **Hilbert-Space Firm Non-Expansiveness of `gradClip` & Projected Subgradient `O(1/√T)` Regret
   (`hilbert_grad_clip_firm_nonexp`, `hilbert_proj_subgrad_regret`)**:
   - Reuses `O18.gradClip` & `O18.hilbert_grad_clip_projection`.
   - Over ANY real inner-product space `E` and clip radius `C > 0`:
     - Exact firm non-expansiveness:
       **`‖gradClip C x - gradClip C y‖² + ‖(x - gradClip C x) - (y - gradClip C y)‖² ≤ ‖x - y‖²`**,
       yielding global `1`-Lipschitzness `‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖`!
     - Projected subgradient trajectory `x (t + 1) = gradClip C (x t - η • g t)` against ANY
       comparator `x_*` with `‖x_*‖ ≤ C`:
       - Exact telescoping regret bound:
         **`∑_{t < T} ⟪g t, x t - x_*⟫_ℝ ≤ ‖x 0 - x_*‖² / (2 η) + (η / 2) * ∑_{t < T} ‖g t‖²`**;
       - Under `‖x 0 - x_*‖ ≤ D`, `∀ t < T, ‖g t‖ ≤ G` (`D > 0, G > 0, T ≥ 1`), with optimal step
         **`η* = D / (G √T)`**: exact ergodic **`O(1/√T)`** rate
         **`(1 / T) * ∑_{t < T} ⟪g t, x t - x_*⟫_ℝ ≤ D * G / √T`**!

2. **`Newton–Schulz` (`NS-3`) Multi-Step Doubly-Exponential Polar Convergence
   (`ns3_multistep_quadratic_rate`)**:
   - Reuses `O18.ns3Step` & `O18.newton_schulz_ns3_quadratic` (upgrading `O18`'s 1-step `MINOR_DIFF`).
   - Defines `ns3Iter x T = ns3Step^[T] x`.
   - Proves for ALL `x ∈ [0, 1]` and ALL `T : ℕ`:
     - Forward-invariant monotone climb: `x ≤ ns3Iter x T ∧ ns3Iter x T ≤ 1`;
     - Exact doubly-exponential error bound:
       **`0 ≤ 1 - ns3Iter x T ∧ 1 - ns3Iter x T ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ T)`**;
     - Strict contraction base **`(3 / 2) * (1 - x) < 1`** whenever `1 / 3 < x ≤ 1`!

3. **`GD` vs. `Heavy-Ball` Condition-Number Acceleration Separation
   (`gd_vs_hb_cond_separation`)**:
   - For ANY condition number `κ > 1`:
     - `ρ_GD κ = (κ - 1) / (κ + 1)` vs. `ρ_HB κ = (√κ - 1) / (√κ + 1)`;
     - Proves strict ordering **`0 < ρ_HB κ < ρ_GD κ < 1`**;
     - Proves exact gap-ratio identity and `√κ` speedup:
       **`(1 - ρ_HB κ) / (1 - ρ_GD κ) = (κ + 1) / (√κ + 1) > √κ / 2`**;
     - Proves exponential multi-step envelopes for ALL `T : ℕ`:
       `ρ_HB κ ^ T ≤ exp (-2 * T / (√κ + 1))` and `ρ_GD κ ^ T ≤ exp (-2 * T / (κ + 1))`!

4. **Concrete Quantitative Witnesses (`psgd_ns3_cond_o19_witness`)**:
   - `ℝ²` `gradClip 5` firm non-expansiveness on `(6, 8)` and `(0, 10)`: `10 + 10 = 20 ≤ 40`;
   - `NS-3` at `x = 1/2`: `ns3Iter (1/2) 1 = 11/16`, `1 - ns3Iter (1/2) 3 ≤ 2187 / 32768 < 1/14`;
   - `κ = 100`: `ρ_HB = 9/11 < 99/101 = ρ_GD`, gap ratio `101 / 11 > 9`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert Firm Non-Expansiveness of `gradClip` & Projected Subgradient `O(1/√T)` Regret -/

section ProjSubgrad

/-- **O19 Theorem 1a (Hilbert-Space Firm Non-Expansiveness of `gradClip`)**:
Reusing `O18.gradClip` & `O18.hilbert_grad_clip_projection`, over ANY real inner-product space `E`
and clip radius `C > 0`:
1. `‖gradClip C x - gradClip C y‖² + ‖(x - gradClip C x) - (y - gradClip C y)‖² ≤ ‖x - y‖²`;
2. `‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖` (`1`-Lipschitz non-expansiveness). -/
theorem hilbert_grad_clip_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x y : E) :
    ‖gradClip C x - gradClip C y‖ ^ 2 +
        ‖(x - gradClip C x) - (y - gradClip C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
    ‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖ := by
  have hpx := hilbert_grad_clip_projection (E := E) hC x
  have hpy := hilbert_grad_clip_projection (E := E) hC y
  have h1 : inner ℝ (x - gradClip C x) (gradClip C y - gradClip C x) ≤ 0 :=
    hpx.2.1 (gradClip C y) hpy.1.1
  have h2 : inner ℝ (y - gradClip C y) (gradClip C x - gradClip C y) ≤ 0 :=
    hpy.2.1 (gradClip C x) hpx.1.1
  have hcross : 0 ≤ inner ℝ ((x - gradClip C x) - (y - gradClip C y))
      (gradClip C x - gradClip C y) := by
    have ha : inner ℝ (x - gradClip C x) (gradClip C y - gradClip C x) =
        -inner ℝ (x - gradClip C x) (gradClip C x - gradClip C y) := by
      have : gradClip C y - gradClip C x = -(gradClip C x - gradClip C y) := by abel
      rw [this, inner_neg_right]
    rw [inner_sub_left]
    linarith
  have hdecomp : x - y = (gradClip C x - gradClip C y) +
      ((x - gradClip C x) - (y - gradClip C y)) := by abel
  have hfirm : ‖gradClip C x - gradClip C y‖ ^ 2 +
      ‖(x - gradClip C x) - (y - gradClip C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, real_inner_comm ((x - gradClip C x) - (y - gradClip C y))]
    linarith
  have hlip : ‖gradClip C x - gradClip C y‖ ≤ ‖x - y‖ := by
    have hnn := sq_nonneg ‖(x - gradClip C x) - (y - gradClip C y)‖
    nlinarith [norm_nonneg (gradClip C x - gradClip C y), norm_nonneg (x - y)]
  exact ⟨hfirm, hlip⟩

/-- **O19 Theorem 1b (Hilbert-Space Projected Subgradient Regret & `O(1/√T)` Ergodic Rate)**:
For `x (t + 1) = gradClip C (x t - η • g t)` (`C > 0`, `η > 0`), any comparator `x_*` with
`‖x_*‖ ≤ C`, and any `T : ℕ`:
1. Exact telescoping regret bound:
   `∑_{t < T} ⟪g t, x t - x_*⟫_ℝ ≤ ‖x 0 - x_*‖² / (2 η) + (η / 2) * ∑_{t < T} ‖g t‖²`;
2. Under `‖x 0 - x_*‖ ≤ D`, `∀ t < T, ‖g t‖ ≤ G` (`D > 0, G > 0, 1 ≤ T`), setting optimal step
   `η = D / (G * √T)` gives average regret **`≤ D * G / √T`**. -/
theorem hilbert_proj_subgrad_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 < C) (x g : ℕ → E) (xStar : E) (hxStar : ‖xStar‖ ≤ C) :
    (∀ {η : ℝ}, 0 < η → ∀ T : ℕ,
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) ∧
    (∀ {D G : ℝ} {T : ℕ}, 0 < D → 0 < G → 1 ≤ T →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        D * G / Real.sqrt T) := by
  have hfix : gradClip C xStar = xStar := if_pos hxStar
  have htele : ∀ {η : ℝ}, 0 < η → ∀ T : ℕ,
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    intro η hη T hstep
    have hsum : ∀ n : ℕ, n ≤ T →
        ∑ t ∈ Finset.range n, inner ℝ (g t) (x t - xStar) ≤
          (‖x 0 - xStar‖ ^ 2 - ‖x n - xStar‖ ^ 2) / (2 * η) +
            (η / 2) * ∑ t ∈ Finset.range n, ‖g t‖ ^ 2 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hne := (hilbert_grad_clip_firm_nonexp (E := E) hC (x k - η • g k) xStar).2
        rw [← hstep k hk, hfix] at hne
        have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖(x k - xStar) - η • g k‖ ^ 2 := by
          have heq : x k - η • g k - xStar = (x k - xStar) - η • g k := by abel
          rw [heq] at hne
          nlinarith [norm_nonneg (x (k + 1) - xStar), norm_nonneg ((x k - xStar) - η • g k)]
        have hexp : ‖(x k - xStar) - η • g k‖ ^ 2 =
            ‖x k - xStar‖ ^ 2 - 2 * η * inner ℝ (g k) (x k - xStar) + η ^ 2 * ‖g k‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hη,
            inner_smul_right, real_inner_comm (x k - xStar) (g k)]
          ring
        have h1 : inner ℝ (g k) (x k - xStar) ≤
            (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * η) +
              (η / 2) * ‖g k‖ ^ 2 := by
          have h2η : 0 < 2 * η := by linarith
          have hmul : 2 * η * inner ℝ (g k) (x k - xStar) ≤
              (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) + η ^ 2 * ‖g k‖ ^ 2 := by
            linarith
          have hdiv := (le_div_iff₀' h2η).mpr hmul
          have hrhs : ((‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) + η ^ 2 * ‖g k‖ ^ 2) / (2 * η) =
              (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * η) + (η / 2) * ‖g k‖ ^ 2 := by
            field_simp [hη.ne']
          linarith
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsub : (‖x 0 - xStar‖ ^ 2 - ‖x k - xStar‖ ^ 2) / (2 * η) +
            (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * η) =
            (‖x 0 - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) / (2 * η) := by
          field_simp [hη.ne']; ring
        linarith
    have hfin := hsum T le_rfl
    have hdrop : (‖x 0 - xStar‖ ^ 2 - ‖x T - xStar‖ ^ 2) / (2 * η) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * η) :=
      div_le_div_of_nonneg_right (by linarith [sq_nonneg ‖x T - xStar‖]) (by linarith)
    linarith
  refine ⟨htele, ?_⟩
  intro D G T hD hG hT η hD0 hGb hstep
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη_pos : 0 < η := div_pos hD (mul_pos hG hsqT_pos)
  have hb := htele hη_pos T hstep
  have hDsq : ‖x 0 - xStar‖ ^ 2 ≤ D ^ 2 := by nlinarith [norm_nonneg (x 0 - xStar)]
  have hGsum : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc ∑ t ∈ Finset.range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ Finset.range T, G ^ 2 := Finset.sum_le_sum fun t ht => by
          have hle := hGb t (Finset.mem_range.mp ht)
          nlinarith [norm_nonneg (g t)]
      _ = (T : ℝ) * G ^ 2 := by simp
  have htot : ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) ≤
      D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) := by
    have h1 := div_le_div_of_nonneg_right hDsq (show (0 : ℝ) ≤ 2 * η by linarith)
    have h2 : (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (η / 2) * ((T : ℝ) * G ^ 2) :=
      mul_le_mul_of_nonneg_left hGsum (by linarith)
    linarith
  have heval : (1 / (T : ℝ)) * (D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2)) =
      D * G / Real.sqrt T := by
    have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT_pos.le
    dsimp only [η]
    field_simp [hD.ne', hG.ne', hsqT_pos.ne', hT_pos.ne']
    nlinarith [hsq]
  have hdiv := mul_le_mul_of_nonneg_left htot (show (0 : ℝ) ≤ 1 / T by positivity)
  linarith

end ProjSubgrad

/-! ### 2. `Newton–Schulz` (`NS-3`) Multi-Step Doubly-Exponential Polar Convergence -/

section NS3MultiStep

/-- `T`-step iterate of the cubic Newton–Schulz polar map `O18.ns3Step`. -/
noncomputable def ns3Iter (x : ℝ) (T : ℕ) : ℝ :=
  ns3Step^[T] x

/-- **O19 Theorem 2 (`NS-3` Multi-Step Doubly-Exponential Polar Convergence)**:
Reusing `O18.ns3Step` & `O18.newton_schulz_ns3_quadratic`:
1. For ALL `x ∈ [0, 1]` and ALL `T : ℕ`:
   `x ≤ ns3Iter x T`, `ns3Iter x T ≤ 1`,
   `0 ≤ 1 - ns3Iter x T`, and **`1 - ns3Iter x T ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ T)`**;
2. For ALL `1 / 3 < x ≤ 1`, the contraction base satisfies **`0 ≤ (3 / 2) * (1 - x) ∧ (3 / 2) * (1 - x) < 1`**. -/
theorem ns3_multistep_quadratic_rate :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ T : ℕ,
      x ≤ ns3Iter x T ∧ ns3Iter x T ≤ 1 ∧
      0 ≤ 1 - ns3Iter x T ∧
      1 - ns3Iter x T ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ T)) ∧
    (∀ x : ℝ, 1 / 3 < x → x ≤ 1 →
      0 ≤ (3 / 2) * (1 - x) ∧ (3 / 2) * (1 - x) < 1) := by
  refine ⟨?_, fun x hlo hhi => ⟨by linarith, by linarith⟩⟩
  intro x hx0 hx1 T
  induction T with
  | zero =>
    simp only [ns3Iter, Function.iterate_zero, id_eq, pow_zero, pow_one]
    exact ⟨le_rfl, hx1, by linarith, by linarith⟩
  | succ k ih =>
    rcases ih with ⟨hlo, hhi, herr0, herr⟩
    have hnext : ns3Iter x (k + 1) = ns3Step (ns3Iter x k) := by
      simp [ns3Iter, Function.iterate_succ_apply']
    have hstep := newton_schulz_ns3_quadratic.2.2 (ns3Iter x k) (by linarith) hhi
    rw [hnext]
    refine ⟨le_trans hlo hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k * 2 := by ring
    calc 1 - ns3Step (ns3Iter x k)
        ≤ (3 / 2) * (1 - ns3Iter x k) ^ 2 := hstep.2.2.2
      _ ≤ (3 / 2) * ((2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ k)) ^ 2 := by
          have : (1 - ns3Iter x k) ^ 2 ≤ ((2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ k)) ^ 2 := by
            nlinarith [herr0]
          linarith
      _ = (2 / 3) * (((3 / 2) * (1 - x)) ^ (2 ^ k)) ^ 2 := by ring
      _ = (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ (k + 1)) := by rw [← pow_mul, hpow]

end NS3MultiStep

/-! ### 3. `GD` vs. `Heavy-Ball` Condition-Number Acceleration Separation -/

section CondSep

/-- Optimal gradient-descent contraction factor `(κ - 1) / (κ + 1)` on condition number `κ`. -/
noncomputable def gdCondRate (κ : ℝ) : ℝ :=
  (κ - 1) / (κ + 1)

/-- Optimal Heavy-Ball (Polyak) contraction factor `(√κ - 1) / (√κ + 1)` on condition number `κ`. -/
noncomputable def hbCondRate (κ : ℝ) : ℝ :=
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

/-- **O19 Theorem 3 (`GD` vs. `Heavy-Ball` Condition-Number Acceleration Separation)**:
For ANY condition number `κ > 1`:
1. Strict ordering: **`0 < hbCondRate κ ∧ hbCondRate κ < gdCondRate κ ∧ gdCondRate κ < 1`**;
2. Exact gap-ratio speedup identity & lower bound:
   **`(1 - hbCondRate κ) / (1 - gdCondRate κ) = (κ + 1) / (√κ + 1) ∧ Real.sqrt κ / 2 < (κ + 1) / (√κ + 1)`**;
3. Exponential multi-step envelopes for ALL `T : ℕ`:
   `hbCondRate κ ^ T ≤ exp (-2 * T / (√κ + 1))` and `gdCondRate κ ^ T ≤ exp (-2 * T / (κ + 1))`. -/
theorem gd_vs_hb_cond_separation {κ : ℝ} (hκ : 1 < κ) :
    (0 < hbCondRate κ ∧ hbCondRate κ < gdCondRate κ ∧ gdCondRate κ < 1) ∧
    ((1 - hbCondRate κ) / (1 - gdCondRate κ) = (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1)) ∧
    (∀ T : ℕ,
      hbCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (Real.sqrt κ + 1)) ∧
      gdCondRate κ ^ T ≤ Real.exp (-2 * (T : ℝ) / (κ + 1))) := by
  have hκ_pos : 0 < κ := by linarith
  have hs_gt : 1 < Real.sqrt κ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hκ
  have hs_pos : 0 < Real.sqrt κ := by linarith
  have hs_sq : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ_pos.le
  have hden_s : 0 < Real.sqrt κ + 1 := by linarith
  have hden_k : 0 < κ + 1 := by linarith
  have hhb_pos : 0 < hbCondRate κ := div_pos (by linarith) hden_s
  have hgd_lt1 : gdCondRate κ < 1 := (div_lt_one hden_k).mpr (by linarith)
  have hlt : hbCondRate κ < gdCondRate κ := by
    unfold hbCondRate gdCondRate
    rw [div_lt_div_iff₀ hden_s hden_k]
    have hlt_ks : Real.sqrt κ < κ := by nlinarith
    nlinarith
  have hgap_hb : 1 - hbCondRate κ = 2 / (Real.sqrt κ + 1) := by
    unfold hbCondRate; field_simp [hden_s.ne']; ring
  have hgap_gd : 1 - gdCondRate κ = 2 / (κ + 1) := by
    unfold gdCondRate; field_simp [hden_k.ne']; ring
  have hratio : (1 - hbCondRate κ) / (1 - gdCondRate κ) = (κ + 1) / (Real.sqrt κ + 1) := by
    rw [hgap_hb, hgap_gd]; field_simp [hden_s.ne', hden_k.ne']
  have hspd : Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_s]
    nlinarith [hs_sq]
  refine ⟨⟨hhb_pos, hlt, hgd_lt1⟩, ⟨hratio, hspd⟩, ?_⟩
  intro T
  have hhb_e : hbCondRate κ ≤ Real.exp (-2 / (Real.sqrt κ + 1)) := by
    have := Real.add_one_le_exp (-2 / (Real.sqrt κ + 1))
    rw [neg_div] at this ⊢; linarith [hgap_hb]
  have hgd_e : gdCondRate κ ≤ Real.exp (-2 / (κ + 1)) := by
    have := Real.add_one_le_exp (-2 / (κ + 1))
    rw [neg_div] at this ⊢; linarith [hgap_gd]
  constructor
  · calc hbCondRate κ ^ T
        ≤ (Real.exp (-2 / (Real.sqrt κ + 1))) ^ T := pow_le_pow_left₀ hhb_pos.le hhb_e T
      _ = Real.exp ((T : ℝ) * (-2 / (Real.sqrt κ + 1))) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (-2 * (T : ℝ) / (Real.sqrt κ + 1)) := by congr 1; ring
  · calc gdCondRate κ ^ T
        ≤ (Real.exp (-2 / (κ + 1))) ^ T := pow_le_pow_left₀ (by linarith) hgd_e T
      _ = Real.exp ((T : ℝ) * (-2 / (κ + 1))) := (Real.exp_nat_mul _ T).symm
      _ = Real.exp (-2 * (T : ℝ) / (κ + 1)) := by congr 1; ring

end CondSep

/-! ### 4. Concrete Quantitative Witnesses (`psgd_ns3_cond_o19_witness`) -/

section Witnesses

/-- **O19 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ℝ²` `gradClip 5` firm non-expansiveness on `(6, 8)` and `(0, 10)`: `10 + 10 = 20 ≤ 40`;
2. `NS-3` at `x = 1/2`: `ns3Iter (1/2) 1 = 11/16`, `1 - ns3Iter (1/2) 3 ≤ 2187 / 32768 < 1/14`;
3. `κ = 100`: `hbCondRate 100 = 9/11 < 99/101 = gdCondRate 100` and gap ratio `101 / 11 > 9`. -/
theorem psgd_ns3_cond_o19_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 10]
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 = 10 ∧
     ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 = 10 ∧
     ‖x - y‖ ^ 2 = 40 ∧
     ‖gradClip 5 x - gradClip 5 y‖ ^ 2 + ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 ≤
       ‖x - y‖ ^ 2) ∧
    (ns3Iter (1 / 2) 1 = 11 / 16 ∧
     1 - ns3Iter (1 / 2) 3 ≤ 2187 / 32768 ∧
     (2187 / 32768 : ℝ) < 1 / 14) ∧
    (hbCondRate 100 = 9 / 11 ∧ gdCondRate 100 = 99 / 101 ∧
     (1 - hbCondRate 100) / (1 - gdCondRate 100) = 101 / 11 ∧
     (9 : ℝ) < (1 - hbCondRate 100) / (1 - gdCondRate 100)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hxn : ‖x‖ = 10 := by
      have hsq : ‖x‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg x]
    have hyn : ‖y‖ = 10 := by
      have hsq : ‖y‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [y, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg y]
    have hcx : gradClip 5 x = (1 / 2 : ℝ) • x := by
      unfold gradClip; rw [if_neg (by rw [hxn]; norm_num), hxn]; norm_num
    have hcy : gradClip 5 y = (1 / 2 : ℝ) • y := by
      unfold gradClip; rw [if_neg (by rw [hyn]; norm_num), hyn]; norm_num
    have h1 : ‖gradClip 5 x - gradClip 5 y‖ ^ 2 = 10 := by
      rw [hcx, hcy, EuclideanSpace.norm_sq_eq]; simp [x, y, Fin.sum_univ_two]; norm_num
    have h2 : ‖(x - gradClip 5 x) - (y - gradClip 5 y)‖ ^ 2 = 10 := by
      rw [hcx, hcy, EuclideanSpace.norm_sq_eq]; simp [x, y, Fin.sum_univ_two]; norm_num
    have h3 : ‖x - y‖ ^ 2 = 40 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, y, Fin.sum_univ_two]; norm_num
    have hf := (hilbert_grad_clip_firm_nonexp.{0} (E := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (0 : ℝ) < 5) x y).1
    exact ⟨h1, h2, h3, hf⟩
  · refine ⟨by simp [ns3Iter, ns3Step]; norm_num, ?_, by norm_num⟩
    have hb := (ns3_multistep_quadratic_rate.1 (1 / 2) (by norm_num) (by norm_num) 3).2.2.2
    norm_num at hb
    linarith
  · have hsq100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : hbCondRate 100 = 9 / 11 := by unfold hbCondRate; rw [hsq100]; norm_num
    have h2 : gdCondRate 100 = 99 / 101 := by unfold gdCondRate; norm_num
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
