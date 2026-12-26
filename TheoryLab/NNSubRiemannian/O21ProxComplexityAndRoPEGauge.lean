import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O19ProjSubgradNS3IterAndCond
import TheoryLab.NNSubRiemannian.A20RoPEMHAAndVecSoftplus

/-!
# O21 (`O01 × O02 × O04 × O15 × O17 × O18 × O19 × O20 × A20` | Deepens `O-1`, `O-2`, `O-3`, `O-4`, `O-5`):
# Hilbert `Proximal-Point` Firm Non-Expansiveness & Unconditional Contraction, `GD` vs. `HB` `κ / √κ` Iteration Complexity & `RoPE × GD` Gauge Equivariance

Formalizes three tightly cross-coupled optimization theorems uniting `O19`, `O20`, and `A20`:

1. **Hilbert-Space `Proximal-Point` (`Resolvent`) Firm Non-Expansiveness & Unconditional Strong Contraction
   (`hilbert_proximal_firm_nonexp`)**:
   - Over ANY real inner-product space `E`, for ANY step `η > 0` and resolvent equations
     `u + η • T u = x`, `v + η • T v = y`:
     - If `T` is monotone (`0 ≤ ⟪T u - T v, u - v⟫_ℝ`):
       exact firm non-expansiveness **`‖u - v‖² + ‖(x - u) - (y - v)‖² ≤ ‖x - y‖²`**
       and `1`-Lipschitzness **`‖u - v‖ ≤ ‖x - y‖`**!
     - If `T` is `μ`-strongly monotone (`μ > 0`, `μ * ‖u - v‖² ≤ ⟪T u - T v, u - v⟫_ℝ`):
       unconditional strict contraction **`‖u - v‖ ≤ (1 / (1 + η * μ)) * ‖x - y‖`**
       for **ALL** `η > 0` (no `2/L` stability ceiling)!

2. **Explicit `GD` vs. `Heavy-Ball` Iteration-Complexity Law (`iter_complexity_sqrt_kappa_law`)**:
   - Reuses `O19.gdCondRate`, `O19.hbCondRate`, and `O19.gd_vs_hb_cond_separation`.
   - For ANY condition number `κ > 1` and accuracy `0 < ε < 1`:
     - `((κ + 1) / 2) * log (1 / ε) ≤ T → (gdCondRate κ) ^ T ≤ ε`;
     - `((√κ + 1) / 2) * log (1 / ε) ≤ T → (hbCondRate κ) ^ T ≤ ε`;
     - Exact threshold ratio **`= (κ + 1) / (√κ + 1) > √κ / 2`**!

3. **`RoPE × GD` Exact Orthogonal Gauge Equivariance (`rope_gd_equivariance`)**:
   - Reuses `A20.ropeApply`, `A20.ropeSqNorm`, and `A20.rope_nd_isometry_and_relpos`.
   - Proves `ropeApply ω p` commutes strictly with Euclidean gradient steps `q - η • g`
     and preserves both gradient norm² and post-step norm²!

4. **Concrete Quantitative Witnesses (`prox_complexity_rope_o21_witness`)**:
   - `ℝ²` resolvent of `T x = 2 • x` (`μ = 2, η = 1`): exact factor `1/3` (`5 = (1/9) * 45`);
   - `κ = 100, ε = exp(-2)`: `GD` threshold `= 101` vs. `HB` threshold `= 11` (`101/11 > 9×`),
     with verified `(gdCondRate 100)^101 ≤ exp(-2)` and `(hbCondRate 100)^11 ≤ exp(-2)`;
   - `F = 2` `RoPE × GD` exact equivariance!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert `Proximal-Point` Firm Non-Expansiveness & Strong Contraction -/

section ProximalPoint

/-- **O21 Theorem 1 (Hilbert-Space `Proximal-Point` / Resolvent Firm Non-Expansiveness & Contraction)**:
Over ANY real inner-product space `E`, for ANY step size `η > 0`, operator `T : E → E`,
and points satisfying `u + η • T u = x` and `v + η • T v = y`:
1. Monotone (`0 ≤ ⟪T u - T v, u - v⟫_ℝ`):
   `‖u - v‖² + ‖(x - u) - (y - v)‖² ≤ ‖x - y‖²` and `‖u - v‖ ≤ ‖x - y‖`;
2. `μ`-strongly monotone (`0 < μ`, `μ * ‖u - v‖² ≤ ⟪T u - T v, u - v⟫_ℝ`):
   **`‖u - v‖ ≤ (1 / (1 + η * μ)) * ‖x - y‖`** for ALL `η > 0`! -/
theorem hilbert_proximal_firm_nonexp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E → E) {η : ℝ} (hη : 0 < η) {u v x y : E}
    (hu : u + η • T u = x) (hv : v + η • T v = y) :
    (0 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ^ 2 + ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ∧
      ‖u - v‖ ≤ ‖x - y‖) ∧
    (∀ {μ : ℝ}, 0 < μ → μ * ‖u - v‖ ^ 2 ≤ inner ℝ (T u - T v) (u - v) →
      ‖u - v‖ ≤ (1 / (1 + η * μ)) * ‖x - y‖) := by
  have hres : (x - u) - (y - v) = η • (T u - T v) := by
    have hxu : x - u = η • T u := by rw [← hu]; abel
    have hyv : y - v = η • T v := by rw [← hv]; abel
    rw [hxu, hyv, smul_sub]
  have hdecomp : x - y = (u - v) + ((x - u) - (y - v)) := by abel
  refine ⟨?_, ?_⟩
  · intro hmono
    have hcross : 0 ≤ inner ℝ (u - v) ((x - u) - (y - v)) := by
      rw [hres, inner_smul_right, real_inner_comm]
      exact mul_nonneg hη.le hmono
    have hfirm : ‖u - v‖ ^ 2 + ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real]
      linarith
    have hlip : ‖u - v‖ ≤ ‖x - y‖ := by
      nlinarith [sq_nonneg ‖(x - u) - (y - v)‖, norm_nonneg (u - v), norm_nonneg (x - y)]
    exact ⟨hfirm, hlip⟩
  · intro μ hμ hsm
    have hden : 0 < 1 + η * μ := by linarith [mul_pos hη hμ]
    have hinner : (1 + η * μ) * ‖u - v‖ ^ 2 ≤ inner ℝ (x - y) (u - v) := by
      rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq, hres, inner_smul_left]
      simp only [conj_trivial]
      nlinarith
    have hcs : inner ℝ (x - y) (u - v) ≤ ‖x - y‖ * ‖u - v‖ := real_inner_le_norm (x - y) (u - v)
    by_cases h0 : ‖u - v‖ = 0
    · rw [h0]; exact mul_nonneg (div_nonneg zero_le_one hden.le) (norm_nonneg _)
    · have hpos : 0 < ‖u - v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : (1 + η * μ) * ‖u - v‖ ≤ ‖x - y‖ := by nlinarith
      calc ‖u - v‖
          = (1 / (1 + η * μ)) * ((1 + η * μ) * ‖u - v‖) := by field_simp [hden.ne']
        _ ≤ (1 / (1 + η * μ)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left hmul (div_nonneg zero_le_one hden.le)

end ProximalPoint

/-! ### 2. Explicit `GD` vs. `Heavy-Ball` Iteration-Complexity Law (`O19 × O20`) -/

section IterComplexity

/-- **O21 Theorem 2 (Explicit `GD` vs. `Heavy-Ball` `κ / √κ` Iteration Complexity Law)**:
Reusing `O19.gdCondRate`, `O19.hbCondRate`, and `O19.gd_vs_hb_cond_separation`, for ANY
condition number `κ > 1` and target accuracy `0 < ε < 1`:
1. `((κ + 1) / 2) * log (1 / ε) ≤ T → gdCondRate κ ^ T ≤ ε`;
2. `((√κ + 1) / 2) * log (1 / ε) ≤ T → hbCondRate κ ^ T ≤ ε`;
3. Exact complexity speedup ratio:
   `(((κ + 1) / 2) * log (1 / ε)) / (((√κ + 1) / 2) * log (1 / ε)) = (κ + 1) / (√κ + 1) > √κ / 2`! -/
theorem iter_complexity_sqrt_kappa_law {κ ε : ℝ} (hκ : 1 < κ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ T : ℕ, ((κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → gdCondRate κ ^ T ≤ ε) ∧
    (∀ T : ℕ, ((Real.sqrt κ + 1) / 2) * Real.log (1 / ε) ≤ (T : ℝ) → hbCondRate κ ^ T ≤ ε) ∧
    ((((κ + 1) / 2) * Real.log (1 / ε)) / (((Real.sqrt κ + 1) / 2) * Real.log (1 / ε)) =
        (κ + 1) / (Real.sqrt κ + 1) ∧
      Real.sqrt κ / 2 < (κ + 1) / (Real.sqrt κ + 1)) := by
  have hsep := gd_vs_hb_cond_separation hκ
  have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε1)
  have hlog_neg : -Real.log (1 / ε) = Real.log ε := by
    rw [one_div, Real.log_inv, neg_neg]
  have hdk_pos : 0 < κ + 1 := by linarith
  have hds_pos : 0 < Real.sqrt κ + 1 := by linarith [Real.sqrt_nonneg κ]
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have henv := (hsep.2.2 T).2
    have hexp_le : -2 * (T : ℝ) / (κ + 1) ≤ Real.log ε := by
      rw [← hlog_neg, div_le_iff₀ hdk_pos]
      linarith
    calc gdCondRate κ ^ T
        ≤ Real.exp (-2 * (T : ℝ) / (κ + 1)) := henv
      _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hexp_le
      _ = ε := Real.exp_log hε0
  · intro T hT
    have henv := (hsep.2.2 T).1
    have hexp_le : -2 * (T : ℝ) / (Real.sqrt κ + 1) ≤ Real.log ε := by
      rw [← hlog_neg, div_le_iff₀ hds_pos]
      linarith
    calc hbCondRate κ ^ T
        ≤ Real.exp (-2 * (T : ℝ) / (Real.sqrt κ + 1)) := henv
      _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hexp_le
      _ = ε := Real.exp_log hε0
  · refine ⟨?_, hsep.2.1.2⟩
    field_simp [hlog_pos.ne', hds_pos.ne']

end IterComplexity

/-! ### 3. `RoPE × GD` Exact Orthogonal Gauge Equivariance (`A20 × O20`) -/

section RoPEGauge

/-- Componentwise Euclidean gradient step `q - η • g` on `F` 2D RoPE pairs. -/
def ropeGDStep {F : ℕ} (η : ℝ) (q g : Fin F → ℝ × ℝ) (k : Fin F) : ℝ × ℝ :=
  ((q k).1 - η * (g k).1, (q k).2 - η * (g k).2)

/-- **O21 Theorem 3 (`RoPE × GD` Exact Orthogonal Gauge Equivariance)**:
Reusing `A20.ropeApply`, `A20.ropeSqNorm`, and `A20.rope_nd_isometry_and_relpos`:
1. Exact equivariance: `ropeApply ω p (ropeGDStep η q g) = ropeGDStep η (ropeApply ω p q) (ropeApply ω p g)`;
2. Exact gradient energy invariance: `ropeSqNorm (ropeApply ω p g) = ropeSqNorm g`;
3. Exact post-step energy invariance: `ropeSqNorm (ropeApply ω p (ropeGDStep η q g)) = ropeSqNorm (ropeGDStep η q g)`! -/
theorem rope_gd_equivariance {F : ℕ} (ω : Fin F → ℝ) (p η : ℝ) (q g : Fin F → ℝ × ℝ) :
    ropeApply ω p (ropeGDStep η q g) = ropeGDStep η (ropeApply ω p q) (ropeApply ω p g) ∧
    ropeSqNorm (ropeApply ω p g) = ropeSqNorm g ∧
    ropeSqNorm (ropeApply ω p (ropeGDStep η q g)) = ropeSqNorm (ropeGDStep η q g) := by
  have hiso := (rope_nd_isometry_and_relpos ω).1
  refine ⟨?_, hiso p g, hiso p (ropeGDStep η q g)⟩
  funext k; unfold ropeApply ropeGDStep
  ext <;> dsimp only <;> ring

end RoPEGauge

/-! ### 4. Concrete Quantitative Witnesses (`prox_complexity_rope_o21_witness`) -/

section Witnesses

/-- **O21 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ℝ²` resolvent of `T x = 2 • x` (`μ = 2, η = 1`): `u = (1, 2), x = (3, 6)` achieves exact `1/3`
   contraction (`‖u‖² = 5 = (1/9) * 45 = (1/9) * ‖x‖²`);
2. `κ = 100, ε = exp(-2)`: `GD` threshold `= 101`, `HB` threshold `= 11` (`101/11 > 9×`),
   with `(gdCondRate 100)^101 ≤ exp(-2)` and `(hbCondRate 100)^11 ≤ exp(-2)`;
3. `F = 2` `RoPE × GD` exact equivariance! -/
theorem prox_complexity_rope_o21_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 6]
     let u : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 2]
     ‖u‖ ≤ (1 / (1 + (1 : ℝ) * 2)) * ‖x‖ ∧ ‖u‖ ^ 2 = (1 / 9 : ℝ) * ‖x‖ ^ 2) ∧
    (((100 + 1 : ℝ) / 2) * Real.log (1 / Real.exp (-2)) = 101 ∧
     ((Real.sqrt 100 + 1) / 2) * Real.log (1 / Real.exp (-2)) = 11 ∧
     gdCondRate 100 ^ 101 ≤ Real.exp (-2) ∧
     hbCondRate 100 ^ 11 ≤ Real.exp (-2)) ∧
    (let ω : Fin 2 → ℝ := ![1, 2]
     let q : Fin 2 → ℝ × ℝ := ![(1, 2), (3, 4)]
     let g : Fin 2 → ℝ × ℝ := ![(2, -1), (0, 5)]
     ropeApply ω 3 (ropeGDStep (1 / 4) q g) =
       ropeGDStep (1 / 4) (ropeApply ω 3 q) (ropeApply ω 3 g) ∧
     ropeSqNorm (ropeApply ω 3 g) = 30) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u
    have hu : u + (1 : ℝ) • ((2 : ℝ) • u) = x := by
      ext i; fin_cases i <;> simp [x, u] <;> norm_num
    have hv : (0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ) • ((2 : ℝ) • 0) = 0 := by simp
    have hsm : (2 : ℝ) * ‖u - 0‖ ^ 2 ≤ inner ℝ ((2 : ℝ) • u - (2 : ℝ) • 0) (u - 0) := by
      simp only [sub_zero, smul_zero, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
      linarith
    have hc := (hilbert_proximal_firm_nonexp (fun z : EuclideanSpace ℝ (Fin 2) => (2 : ℝ) • z)
      (by norm_num : (0 : ℝ) < 1) hu hv).2 (μ := 2) (by norm_num) hsm
    simp only [sub_zero] at hc
    have hux : ‖u‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u, Fin.sum_univ_two]; norm_num
    have hxx : ‖x‖ ^ 2 = 45 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
    exact ⟨hc, by rw [hux, hxx]; norm_num⟩
  · have hlog : Real.log (1 / Real.exp (-2)) = 2 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hsq100 : Real.sqrt 100 = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hgd_th : ((100 + 1 : ℝ) / 2) * Real.log (1 / Real.exp (-2)) = 101 := by
      rw [hlog]; norm_num
    have hhb_th : ((Real.sqrt 100 + 1) / 2) * Real.log (1 / Real.exp (-2)) = 11 := by
      rw [hsq100, hlog]; norm_num
    have hcomp := iter_complexity_sqrt_kappa_law (κ := 100) (ε := Real.exp (-2))
      (by norm_num) (Real.exp_pos _) (by
        rw [Real.exp_lt_one_iff]; norm_num)
    exact ⟨hgd_th, hhb_th, hcomp.1 101 (by rw [hgd_th]; norm_num),
      hcomp.2.1 11 (by rw [hhb_th]; norm_num)⟩
  · intro ω q g
    have heq := rope_gd_equivariance ω 3 (1 / 4) q g
    refine ⟨heq.1, ?_⟩
    rw [heq.2.1]; unfold ropeSqNorm; simp [g, Fin.sum_univ_two]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
