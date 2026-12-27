import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A28LabelSmoothCausalCapAndSwiGLU
import TheoryLab.NNSubRiemannian.A32SoftcapSWAJacAndRMSNormJac

/-!
# A33 (`A32 × A28 × A24` | Deepens `A-1`, `A-3`, `A-4`, `A-5` — **opens Round 25, 164th Lean file!**):
# `SiLU` Exact Derivative & `5/4`-Lipschitz Law, Dimension-Free `SwiGLU` Directional Jacobian & `Pre-Norm` Residual Jacobian Amplification

Opens Round 25 (`A33 → O34 → D33 → M34`) by proving:

1. **`SiLU` Exact Derivative & Uniform `5/4`-Lipschitz Bound (`silu_deriv_and_lipschitz`)**:
   - Using `A28.silu28 x = x * σ x` where `σ x = (1 + exp (-x))⁻¹`:
     proves exact `HasDerivAt silu28 (σ x * (1 + x * (1 - σ x))) x`,
     sharp elementary bound `|x * σ x * (1 - σ x)| ≤ 1/4` (via `exp |x| + exp (-|x|) ≥ 2 + x²`,
     so `exp |x| + 2 + exp (-|x|) ≥ 4 + x² = 4|x| + (|x| - 2)² ≥ 4|x|`!),
     uniform derivative bound `-1/4 ≤ silu28' x ≤ 5/4` (`|silu28' x| ≤ 5/4`),
     and global Lipschitz `|silu28 x - silu28 y| ≤ (5/4) * |x - y|` via MVT!

2. **Dimension-Free `SwiGLU` FFN Directional Jacobian (`swiglu_ffn_directional_jacobian`)**:
   - For rectangular `W_gate, W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff)`
     and `W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)` with operator bounds
     `G, U, D ≥ 0`: proves exact directional derivative
     `D_ffn = W_down (silu28'(W_gate u) ⊙ (W_gate v) ⊙ (W_up u) + silu28(W_gate u) ⊙ (W_up v))`
     and dimension-free norm bound `‖D_ffn‖ ≤ (9 / 4) * D * G * U * ‖u‖ * ‖v‖` (zero `√d_ff` factor)!

3. **`Pre-Norm` `RMSNorm-ε → F` Residual Block Exact Jacobian (`prenorm_residual_jacobian_bound`)**:
   - Couples `A32.rmsnorm_eps_jacobian_and_contraction` with any branch `F` having directional
     derivative `D_F` with `‖D_F‖ ≤ L_F * ‖D_rms‖`: proves exact residual Jacobian
     `D_block = v + α • D_F`, amplification bound `‖D_block‖ ≤ (1 + |α| * L_F / √ε) * ‖v‖`,
     and `L`-layer `1/L` depth-uniform exponential cap `(1 + L_F / (L * √ε)) ^ L ≤ exp (L_F / √ε)`!

4. **Concrete Quantitative Witnesses (`silu_swiglu_prenorm_a33_witness`)**:
   - `silu28' 0 = 1/2` and global `5/4`-Lipschitz check;
   - Rectangular `d = 2, d_ff = 3` `SwiGLU` Jacobian witness (`‖D_ffn‖ ≤ 9/2`);
   - `L = 4, α = 1/4, ε = 1, L_F = 1`: `(1 + 1/4)^4 ≤ exp 1`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `SiLU` Exact Derivative & Uniform `5/4`-Lipschitz Law -/

section SiLUDeriv

/-- Sigmoid function `σ(x) = (1 + exp (-x))⁻¹`. -/
noncomputable def sigmoid33 (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹

/-- Exact derivative of `silu28`: `σ(x) * (1 + x * (1 - σ(x)))`. -/
noncomputable def siluDeriv33 (x : ℝ) : ℝ :=
  sigmoid33 x * (1 + x * (1 - sigmoid33 x))

/-- **A33 Theorem 1 (`SiLU` Exact Derivative, `|x σ(x)(1-σ(x))| ≤ 1/4`, & Global `5/4`-Lipschitz Law)**:
Uses the elementary 3-line bound `exp |x| + exp (-|x|) ≥ 2 + x² ⇒ exp |x| + 2 + exp (-|x|) ≥ 4|x|`. -/
theorem silu_deriv_and_lipschitz :
    (∀ x : ℝ, HasDerivAt silu28 (siluDeriv33 x) x) ∧
    (∀ x : ℝ, |x * sigmoid33 x * (1 - sigmoid33 x)| ≤ 1 / 4) ∧
    (∀ x : ℝ, -(1 / 4 : ℝ) ≤ siluDeriv33 x ∧ siluDeriv33 x ≤ 5 / 4) ∧
    (∀ x : ℝ, |siluDeriv33 x| ≤ 5 / 4) ∧
    (∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|) := by
  have hsig_bounds : ∀ x : ℝ, 0 < sigmoid33 x ∧ sigmoid33 x < 1 := fun x => by
    unfold sigmoid33
    have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    rw [inv_lt_one_iff₀]; right; linarith
  have hsig_deriv : ∀ x : ℝ, HasDerivAt sigmoid33 (sigmoid33 x * (1 - sigmoid33 x)) x := by
    intro x
    have hden_pos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have hden : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-Real.exp (-x)) x := by
      have h1 := ((hasDerivAt_id x).neg.exp).const_add 1
      exact h1.congr_deriv (by simp)
    have hinv := hden.inv hden_pos.ne'
    have hval : -(-Real.exp (-x)) / (1 + Real.exp (-x)) ^ 2 =
        sigmoid33 x * (1 - sigmoid33 x) := by
      unfold sigmoid33; field_simp [hden_pos.ne']; ring
    exact hinv.congr_deriv hval
  have hderiv : ∀ x : ℝ, HasDerivAt silu28 (siluDeriv33 x) x := fun x => by
    have hprod := (hasDerivAt_id x).mul (hsig_deriv x)
    have hval : 1 * sigmoid33 x + x * (sigmoid33 x * (1 - sigmoid33 x)) = siluDeriv33 x := by
      unfold siluDeriv33; ring
    exact hprod.congr_deriv hval
  have hterm_bd : ∀ x : ℝ, |x * sigmoid33 x * (1 - sigmoid33 x)| ≤ 1 / 4 := by
    intro x
    have hnn_pos : ∀ y : ℝ, 0 ≤ y → y * sigmoid33 y * (1 - sigmoid33 y) ≤ 1 / 4 := by
      intro y hy
      have hden_pos : 0 < 1 + Real.exp (-y) := by linarith [Real.exp_pos (-y)]
      have h1 : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
        have hs := Real.sum_le_exp_of_nonneg hy 4
        simp [Finset.sum_range_succ, Nat.factorial] at hs
        linarith
      have hpoly : 0 ≤ (y - 5 / 3) ^ 2 * (y + 19 / 3) + y / 3 + 11 / 27 := by
        have hsq : 0 ≤ (y - 5 / 3) ^ 2 := sq_nonneg _
        have hlin : 0 ≤ y + 19 / 3 := by linarith
        nlinarith
      have h4y : 4 * y ≤ Real.exp y + 2 + Real.exp (-y) := by
        have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos (-y)
        have hcub : 6 * (3 - 3 * y + y ^ 2 / 2 + y ^ 3 / 6) =
            (y - 5 / 3) ^ 2 * (y + 19 / 3) + y / 3 + 11 / 27 := by ring
        linarith
      have hid : y * sigmoid33 y * (1 - sigmoid33 y) =
          y * Real.exp (-y) / (1 + Real.exp (-y)) ^ 2 := by
        unfold sigmoid33; field_simp [hden_pos.ne']; ring
      rw [hid, div_le_div_iff₀ (sq_pos_of_pos hden_pos) (by norm_num)]
      have hmul : 4 * y * Real.exp (-y) ≤ (Real.exp y + 2 + Real.exp (-y)) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h4y (Real.exp_pos (-y)).le
      have hprod : (Real.exp y + 2 + Real.exp (-y)) * Real.exp (-y) =
          (1 + Real.exp (-y)) ^ 2 := by
        have h1e : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      linarith
    by_cases hx : 0 ≤ x
    · have hs := hsig_bounds x
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hx hs.1.le) (by linarith [hs.2]))]
      exact hnn_pos x hx
    · have hnx : 0 ≤ -x := by linarith
      have hsym : x * sigmoid33 x * (1 - sigmoid33 x) =
          -((-x) * sigmoid33 (-x) * (1 - sigmoid33 (-x))) := by
        unfold sigmoid33
        have hp : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
        have hn : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
        have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        simp only [neg_neg]
        field_simp [hp.ne', hn.ne']
        have hsq : Real.exp x * (Real.exp (-x) * Real.exp (-x)) = Real.exp (-x) := by
          calc Real.exp x * (Real.exp (-x) * Real.exp (-x))
              = (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
            _ = Real.exp (-x) := by rw [h1, one_mul]
        have hsq2 : Real.exp x * Real.exp x * Real.exp (-x) = Real.exp x := by
          calc Real.exp x * Real.exp x * Real.exp (-x)
              = Real.exp x * (Real.exp x * Real.exp (-x)) := by ring
            _ = Real.exp x := by rw [h1, mul_one]
        nlinarith
      rw [hsym, abs_neg]
      have hs := hsig_bounds (-x)
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnx hs.1.le) (by linarith [hs.2]))]
      exact hnn_pos (-x) hnx
  have hrange : ∀ x : ℝ, -(1 / 4 : ℝ) ≤ siluDeriv33 x ∧ siluDeriv33 x ≤ 5 / 4 := fun x => by
    have hs := hsig_bounds x
    have ht := abs_le.mp (hterm_bd x)
    have heq : siluDeriv33 x = sigmoid33 x + x * sigmoid33 x * (1 - sigmoid33 x) := by
      unfold siluDeriv33; ring
    rw [heq]; constructor <;> linarith
  have habs : ∀ x : ℝ, |siluDeriv33 x| ≤ 5 / 4 := fun x => by
    have hr := hrange x
    exact abs_le.mpr ⟨by linarith, hr.2⟩
  have hlip : ∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y| := by
    intro x y
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := silu28)
      (f' := siluDeriv33) (s := Set.univ) (C := 5 / 4)
      (fun z _ => (hderiv z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact habs z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  exact ⟨hderiv, hterm_bd, hrange, habs, hlip⟩

end SiLUDeriv

/-! ### 2. Dimension-Free `SwiGLU` FFN Directional Jacobian (`A28 × A33`) -/

section SwiGLUJac

private lemma hadamard_norm_le {d_ff : ℕ} (a b : Fin d_ff → ℝ) :
    ‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm (fun k => a k * b k)‖ ≤
      ‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm a‖ * ‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm b‖ := by
  have hsq : ‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm (fun k => a k * b k)‖ ^ 2 ≤
      (‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm a‖ * ‖(WithLp.equiv 2 (Fin d_ff → ℝ)).symm b‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : ∀ k : Fin d_ff, (a k * b k) ^ 2 = (a k) ^ 2 * (b k) ^ 2 := fun k => by ring
    change ∑ k : Fin d_ff, (a k * b k) ^ 2 ≤
      (∑ k : Fin d_ff, (a k) ^ 2) * ∑ k : Fin d_ff, (b k) ^ 2
    simp_rw [h1]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (a k))
    exact Finset.single_le_sum (fun j _ => sq_nonneg (b j)) (Finset.mem_univ k)
  nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d_ff → ℝ)).symm (fun k => a k * b k)),
    mul_nonneg (norm_nonneg ((WithLp.equiv 2 (Fin d_ff → ℝ)).symm a))
      (norm_nonneg ((WithLp.equiv 2 (Fin d_ff → ℝ)).symm b))]

/-- **A33 Theorem 2 (Dimension-Free `SwiGLU` FFN Directional Jacobian)**:
Proves exact directional derivative and dimension-free `(9 / 4) * D * G * U * ‖u‖ * ‖v‖` bound
(zero `√d_ff` factor)! -/
theorem swiglu_ffn_directional_jacobian {d d_ff : ℕ}
    (W_gate W_up : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_ff))
    (W_down : EuclideanSpace ℝ (Fin d_ff) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {G U D : ℝ} (hG : 0 ≤ G) (_hU : 0 ≤ U) (hD : 0 ≤ D)
    (hWg : ∀ x, ‖W_gate x‖ ≤ G * ‖x‖)
    (hWu : ∀ x, ‖W_up x‖ ≤ U * ‖x‖)
    (hWd : ∀ w, ‖W_down w‖ ≤ D * ‖w‖)
    (u v : EuclideanSpace ℝ (Fin d)) :
    let e := (WithLp.equiv 2 (Fin d_ff → ℝ)).symm
    let g := W_gate u
    let dg := W_gate v
    let p := W_up u
    let dp := W_up v
    let dmid : EuclideanSpace ℝ (Fin d_ff) :=
      e (fun k => siluDeriv33 (g k) * dg k * p k + silu28 (g k) * dp k)
    let Dffn : EuclideanSpace ℝ (Fin d) := W_down dmid
    HasDerivAt (fun s : ℝ => swigluFFN W_gate W_up W_down (u + s • v)) Dffn 0 ∧
    ‖Dffn‖ ≤ (9 / 4) * D * G * U * ‖u‖ * ‖v‖ := by
  intro e g dg p dp dmid Dffn
  have hsilu := silu_deriv_and_lipschitz
  have hsilu_abs : ∀ x : ℝ, |silu28 x| ≤ |x| :=
    (swiglu_ffn_dim_free_bound W_gate W_up W_down hG _hU hD hWg hWu hWd).1
  have hmid_deriv : HasDerivAt
      (fun s : ℝ => swigluVec28 (W_gate (u + s • v)) (W_up (u + s • v))) dmid 0 := by
    have hcoord : ∀ k : Fin d_ff,
        HasDerivAt (fun s : ℝ => (swigluVec28 (W_gate (u + s • v)) (W_up (u + s • v))) k)
          (dmid k) 0 := by
      intro k
      have hg_lin : HasDerivAt (fun s : ℝ => g k + s * dg k) (dg k) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (dg k)).const_add (g k)
      have hp_lin : HasDerivAt (fun s : ℝ => p k + s * dp k) (dp k) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (dp k)).const_add (p k)
      have hsg : HasDerivAt (fun s : ℝ => silu28 (g k + s * dg k))
          (siluDeriv33 (g k) * dg k) 0 := by
        have hd := (hsilu.1 (g k + 0 * dg k)).comp 0 hg_lin
        simpa only [zero_mul, add_zero] using hd
      have hprod := hsg.mul hp_lin
      have hval : siluDeriv33 (g k) * dg k * (p k + 0 * dp k) + silu28 (g k + 0 * dg k) * dp k =
          dmid k := by
        simp only [zero_mul, add_zero]; rfl
      have hprod' := hprod.congr_deriv hval
      have heq : (fun s : ℝ => (swigluVec28 (W_gate (u + s • v)) (W_up (u + s • v))) k) =
          fun s : ℝ => silu28 (g k + s * dg k) * (p k + s * dp k) := by
        funext s; simp [swigluVec28, map_add, map_smul, g, dg, p, dp]
      rw [heq]; exact hprod'
    have hpi : HasDerivAt (fun s : ℝ => fun k : Fin d_ff =>
        (swigluVec28 (W_gate (u + s • v)) (W_up (u + s • v))) k)
        (fun k : Fin d_ff => dmid k) 0 :=
      hasDerivAt_pi.mpr hcoord
    let E : (Fin d_ff → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d_ff) :=
      LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin d_ff → ℝ)).symm.toLinearMap
    exact E.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hderiv : HasDerivAt (fun s : ℝ => swigluFFN W_gate W_up W_down (u + s • v)) Dffn 0 := by
    let L : EuclideanSpace ℝ (Fin d_ff) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap W_down
    exact L.hasFDerivAt.comp_hasDerivAt 0 hmid_deriv
  set t1 : EuclideanSpace ℝ (Fin d_ff) := e (fun k => siluDeriv33 (g k) * dg k * p k)
  set t2 : EuclideanSpace ℝ (Fin d_ff) := e (fun k => silu28 (g k) * dp k)
  have hsplit : dmid = t1 + t2 := by ext k; simp [dmid, t1, t2, e]
  have ht1 : ‖t1‖ ≤ (5 / 4) * (G * U * ‖u‖ * ‖v‖) := by
    have hscale : ‖t1‖ ≤ (5 / 4) * ‖e (fun k => dg k * p k)‖ := by
      have hsq : ‖t1‖ ^ 2 ≤ ((5 / 4) * ‖e (fun k => dg k * p k)‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [Real.norm_eq_abs, sq_abs]
        change (siluDeriv33 (g k) * dg k * p k) ^ 2 ≤ (5 / 4) ^ 2 * (dg k * p k) ^ 2
        have hs : (siluDeriv33 (g k)) ^ 2 ≤ (5 / 4) ^ 2 := by
          have := hsilu.2.2.2.1 (g k)
          nlinarith [sq_abs (siluDeriv33 (g k)), abs_nonneg (siluDeriv33 (g k))]
        have hrew : (siluDeriv33 (g k) * dg k * p k) ^ 2 =
            (siluDeriv33 (g k)) ^ 2 * (dg k * p k) ^ 2 := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg (dg k * p k))
      nlinarith [norm_nonneg t1, norm_nonneg (e (fun k => dg k * p k))]
    have hhad := hadamard_norm_le (fun k => dg k) (fun k => p k)
    have hprod : ‖dg‖ * ‖p‖ ≤ G * U * ‖u‖ * ‖v‖ := by
      calc ‖dg‖ * ‖p‖ ≤ (G * ‖v‖) * (U * ‖u‖) :=
            mul_le_mul (hWg v) (hWu u) (norm_nonneg p) (mul_nonneg hG (norm_nonneg v))
        _ = G * U * ‖u‖ * ‖v‖ := by ring
    exact le_trans hscale (mul_le_mul_of_nonneg_left (le_trans hhad hprod) (by norm_num))
  have ht2 : ‖t2‖ ≤ G * U * ‖u‖ * ‖v‖ := by
    have hscale : ‖t2‖ ≤ ‖e (fun k => g k * dp k)‖ := by
      have hsq : ‖t2‖ ^ 2 ≤ ‖e (fun k => g k * dp k)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [Real.norm_eq_abs, sq_abs]
        change (silu28 (g k) * dp k) ^ 2 ≤ (g k * dp k) ^ 2
        have hs : (silu28 (g k)) ^ 2 ≤ (g k) ^ 2 := by
          have := hsilu_abs (g k)
          nlinarith [sq_abs (silu28 (g k)), sq_abs (g k), abs_nonneg (silu28 (g k))]
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg (dp k))
      nlinarith [norm_nonneg t2, norm_nonneg (e (fun k => g k * dp k))]
    have hhad := hadamard_norm_le (fun k => g k) (fun k => dp k)
    have hprod : ‖g‖ * ‖dp‖ ≤ G * U * ‖u‖ * ‖v‖ := by
      calc ‖g‖ * ‖dp‖ ≤ (G * ‖u‖) * (U * ‖v‖) :=
            mul_le_mul (hWg u) (hWu v) (norm_nonneg dp) (mul_nonneg hG (norm_nonneg u))
        _ = G * U * ‖u‖ * ‖v‖ := by ring
    exact le_trans hscale (le_trans hhad hprod)
  have hnorm : ‖Dffn‖ ≤ (9 / 4) * D * G * U * ‖u‖ * ‖v‖ := by
    have hmid_le : ‖dmid‖ ≤ (9 / 4) * (G * U * ‖u‖ * ‖v‖) := by
      rw [hsplit]
      calc ‖t1 + t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_add_le _ _
        _ ≤ (9 / 4) * (G * U * ‖u‖ * ‖v‖) := by linarith
    calc ‖W_down dmid‖ ≤ D * ‖dmid‖ := hWd dmid
      _ ≤ D * ((9 / 4) * (G * U * ‖u‖ * ‖v‖)) := mul_le_mul_of_nonneg_left hmid_le hD
      _ = (9 / 4) * D * G * U * ‖u‖ * ‖v‖ := by ring
  exact ⟨hderiv, hnorm⟩

end SwiGLUJac

/-! ### 3. `Pre-Norm` `RMSNorm-ε → F` Residual Block Exact Jacobian (`A32`) -/

section PreNormResidualJac

/-- **A33 Theorem 3 (`Pre-Norm` `RMSNorm-ε → F` Residual Block Exact Jacobian & `1/L` Depth Stability)**:
Couples `A32.rmsnorm_eps_jacobian_and_contraction` with any branch `F` whose derivative along
`D_rms` satisfies `‖D_F‖ ≤ L_F * ‖D_rms‖`, proving both the single-block amplification bound
`1 + |α| * L_F / √ε` and the `L`-layer `1/L` depth-uniform exponential cap
`(1 + L_F / (L * √ε)) ^ L ≤ exp (L_F / √ε)`. -/
theorem prenorm_residual_jacobian_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (D_F : E) {ε α L_F : ℝ} {L : ℕ}
    (hε : 0 < ε) (hLF : 0 ≤ L_F) (hL : 1 ≤ L) (x v : E)
    (hF_deriv : HasDerivAt (fun s : ℝ => F (rmsNormEpsVec ε (x + s • v))) D_F 0)
    (hF_bound : ‖D_F‖ ≤ L_F * ‖(Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
      (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x)‖) :
    HasDerivAt (fun s : ℝ => (x + s • v) + α • F (rmsNormEpsVec ε (x + s • v)))
      (v + α • D_F) 0 ∧
    (‖v + α • D_F‖ ≤ (1 + |α| * L_F / Real.sqrt ε) * ‖v‖) ∧
    ((1 + L_F / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / Real.sqrt ε)) := by
  have hrms := rmsnorm_eps_jacobian_and_contraction hε x v
  have hlin : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hderiv : HasDerivAt (fun s : ℝ => (x + s • v) + α • F (rmsNormEpsVec ε (x + s • v)))
      (v + α • D_F) 0 := hlin.add (hF_deriv.const_smul α)
  have hDrms_le : ‖(Real.sqrt (‖x‖ ^ 2 + ε))⁻¹ •
      (v - ((Real.sqrt (‖x‖ ^ 2 + ε) ^ 2)⁻¹ * inner ℝ x v) • x)‖ ≤ ‖v‖ / Real.sqrt ε :=
    le_trans hrms.2.2.2.2.1 hrms.2.2.2.2.2
  have hamp : ‖v + α • D_F‖ ≤ (1 + |α| * L_F / Real.sqrt ε) * ‖v‖ := by
    calc ‖v + α • D_F‖ ≤ ‖v‖ + ‖α • D_F‖ := norm_add_le _ _
      _ = ‖v‖ + |α| * ‖D_F‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖v‖ + |α| * (L_F * (‖v‖ / Real.sqrt ε)) := by
          linarith [mul_le_mul_of_nonneg_left (le_trans hF_bound
            (mul_le_mul_of_nonneg_left hDrms_le hLF)) (abs_nonneg α)]
      _ = (1 + |α| * L_F / Real.sqrt ε) * ‖v‖ := by ring
  have hdepth : (1 + L_F / ((L : ℝ) * Real.sqrt ε)) ^ L ≤ Real.exp (L_F / Real.sqrt ε) := by
    have hnn : 0 ≤ 1 + L_F / ((L : ℝ) * Real.sqrt ε) := by positivity
    have h1 : 1 + L_F / ((L : ℝ) * Real.sqrt ε) ≤ Real.exp (L_F / ((L : ℝ) * Real.sqrt ε)) := by
      linarith [Real.add_one_le_exp (L_F / ((L : ℝ) * Real.sqrt ε))]
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (1 + L_F / ((L : ℝ) * Real.sqrt ε)) ^ L
        ≤ (Real.exp (L_F / ((L : ℝ) * Real.sqrt ε))) ^ L := pow_le_pow_left₀ hnn h1 L
      _ = Real.exp ((L : ℝ) * (L_F / ((L : ℝ) * Real.sqrt ε))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp (L_F / Real.sqrt ε) := by congr 1; field_simp [hLpos.ne']
  exact ⟨hderiv, hamp, hdepth⟩

end PreNormResidualJac

/-! ### 4. Concrete Quantitative Witnesses (`silu_swiglu_prenorm_a33_witness`) -/

section Witnesses

/-- **A33 Theorem 4 (Concrete Quantitative Witnesses — Opens Round 25, 164th Lean File!)**:
1. `siluDeriv33 0 = 1/2` and global `5/4`-Lipschitz check;
2. Rectangular `d = 2, d_ff = 3` `SwiGLU` Jacobian witness (`‖D_ffn‖ ≤ 9/2`);
3. `L = 4, α = 1/4, ε = 1, L_F = 1`: `(1 + 1/4)^4 ≤ exp 1`! -/
theorem silu_swiglu_prenorm_a33_witness :
    (siluDeriv33 0 = 1 / 2 ∧ ∀ x y : ℝ, |silu28 x - silu28 y| ≤ (5 / 4) * |x - y|) ∧
    (let e2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let e3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
     let W_gu : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
       { toFun := fun x => e3 ![x 0, x 1, 0]
         map_add' := fun x y => by ext j; fin_cases j <;> simp [e3]
         map_smul' := fun r x => by ext j; fin_cases j <;> simp [e3] }
     let W_d : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
       { toFun := fun w => e2 ![2 * w 0, 2 * w 1]
         map_add' := fun x y => by ext j; fin_cases j <;> simp [e2] <;> ring
         map_smul' := fun r x => by ext j; fin_cases j <;> simp [e2] <;> ring }
     let u : EuclideanSpace ℝ (Fin 2) := e2 ![1, 0]
     let v : EuclideanSpace ℝ (Fin 2) := e2 ![0, 1]
     let dmid : EuclideanSpace ℝ (Fin 3) :=
       e3 (fun k => siluDeriv33 (W_gu u k) * (W_gu v k) * (W_gu u k) +
         silu28 (W_gu u k) * (W_gu v k))
     HasDerivAt (fun s : ℝ => swigluFFN W_gu W_gu W_d (u + s • v)) (W_d dmid) 0 ∧
     ‖W_d dmid‖ ≤ 9 / 2) ∧
    ((1 + (1 : ℝ) / ((4 : ℕ) : ℝ) * Real.sqrt 1) ^ 4 ≤ Real.exp 1) := by
  have hs := silu_deriv_and_lipschitz
  refine ⟨⟨by simp [siluDeriv33, sigmoid33]; norm_num, hs.2.2.2.2⟩, ?_, ?_⟩
  · intro e2 e3 W_gu W_d u v dmid
    have hWg : ∀ x, ‖W_gu x‖ ≤ 1 * ‖x‖ := fun x => by
      have hsq : ‖W_gu x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
        simp [W_gu, e3]
      nlinarith [norm_nonneg (W_gu x), norm_nonneg x]
    have hWd : ∀ w, ‖W_d w‖ ≤ 2 * ‖w‖ := fun w => by
      have hsq : ‖W_d w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
        simp [W_d, e2]; nlinarith [sq_nonneg (w 2), sq_abs (w 0), sq_abs (w 1)]
      nlinarith [norm_nonneg (W_d w), norm_nonneg w]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, e2]
      nlinarith [norm_nonneg u]
    have hv : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, e2]
      nlinarith [norm_nonneg v]
    have hth := swiglu_ffn_directional_jacobian W_gu W_gu W_d (G := 1) (U := 1) (D := 2)
      (by norm_num) (by norm_num) (by norm_num) hWg hWg hWd u v
    refine ⟨hth.1, hth.2.trans_eq (by rw [hu, hv]; norm_num)⟩
  · have h := (prenorm_residual_jacobian_bound (E := EuclideanSpace ℝ (Fin 2)) id 0
      (ε := 1) (α := 1 / 4) (L_F := 1) (L := 4) (by norm_num) (by norm_num) (by norm_num)
      0 0 (by simpa [rmsNormEpsVec] using (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2))))
      (by simp)).2.2
    simpa only [Real.sqrt_one, div_one, mul_one] using h

end Witnesses

end TheoryLab.NNSubRiemannian
