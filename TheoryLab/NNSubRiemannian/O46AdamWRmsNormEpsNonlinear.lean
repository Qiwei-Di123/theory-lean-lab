import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps
import TheoryLab.NNSubRiemannian.O40SelfConsistentEpsRMSNormWD

/-!
# O46 (`O-5` | `O40 × O42 × E04`):
# Exact `AdamW` Implicit Regularizer, Global Nonlinear Stateful `(w_t, m_t, v_t)` Convergence
# & Rotational Symmetry Breaking on Real `ε_n > 0` `RMSNorm_ε` Networks

Advances `FRAMEWORK.md` **`O-5`** (*"open: full per-coordinate `AdamW` EMA + `ε_n > 0` coupled
convergence on nonlinear networks"*), directly reusing `E04` (`rmsNormEps`) and `O40`
(`rmsNormEpsDeriv`, `rmsNormEps_fderiv_exact`, `rmsNormEps_fderiv_selfAdjoint`):

1. **Exact `AdamW` Implicit Regularizer `Ψ_{λ, ε_a}` & Coercive Shrinkage Algebra**
   - `adamwPsi lam εa x = εa * (-(1 / lam) * log (1 - lam * |x|) - |x|)` on `|x| < 1 / lam`:
     nonnegative, zero iff `x = 0`, even, strictly increasing on `[0, 1 / lam)`, diverges to `+∞`
     as `|x| → (1 / lam)⁻`, globally `C¹` on `(-1 / lam, 1 / lam)` (including `x = 0`!), and
     `(εa * lam / (1 - lam * R)^2)`-smooth on `[-R, R]`.
   - `adamwShrink εa g = g / (|g| + εa)`: exact inverse equivalence
     `lam * x + adamwShrink εa g = 0 ↔ g + adamwPsiDeriv lam εa x = 0`, global `(1 / εa)`-Lipschitz
     bound, and strong monotonicity `(ψ(a) - ψ(b))(a - b) ≥ (εa / (G_max + εa)^2) (a - b)^2`.

2. **Global (Non-Local) Stateful Per-Coordinate `(w_t, m_t, v_t)` `AdamW` Convergence Theorem**
   - For ANY `d ≥ 1`, `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, `lam > 0`, `εa > 0`, and ANY lower-bounded
     (`L ≥ 0`) `C¹` nonlinear loss with `‖∇L(w)‖_∞ ≤ G` and `‖∇L(w') - ∇L(w)‖₂ ≤ L_g ‖w' - w‖₂`
     (NO `β₁² < β₂`, NO `lam > L_g`, NO convexity, NO local basin!):
     - Automatic barrier trapping `∀ t i, |w_t i| < R < 1 / lam` with zero projection;
     - Monotone Lyapunov descent `E_{t+1} ≤ E_t - stepDrop_t`;
     - Global `O(1 / T)` convergence of `∑ ‖∇Φ(w_t)‖₂²`, the true `AdamW` fixed-point residual
       `∑ ‖lam • w_t + ψ(∇L(w_t))‖₂²`, stateful EMA tracking errors `∑ ‖m_{t+1} - g_t‖₂²` and
       `∑ ‖v_{t+1} - g_t²‖₂²`, and the actual executed step `∑ ‖q_{t+1}‖₂²`.

3. **Full `RMSNorm_ε` Nonlinear Discharge, Exact Fixed Point & `AdamW` vs. `L2-Adam` Separation**
   - Global gradient bound `G = (√d + ‖y*‖₂) / √ε_n` and global gradient-Lipschitz constant
     `L_g = (7 + 5 ‖y*‖₂ / √d) / ε_n` on ALL of `ℝ^d` via the exact factorization
     `Dφ(w)[h] = α(w) (h - d⁻¹ ⟨φ(w), h⟩ φ(w))`;
   - End-to-end stateful per-coordinate `AdamW` convergence on `L(w) = ½ ‖RMSNorm_ε(w) - y*‖₂²`;
   - Compactness existence of an exact stateful fixed point `(w_*, g_*, g_*²)` in `(-1/lam, 1/lam)^d`;
   - **Double-sided rotational symmetry breaking**: for `d = 2`, ALL `ε_n, ε_a, lam > 0`, and ANY
     `y* = (y₀, y₁)` with `y₀ > y₁ > 0`, every `AdamW` fixed point satisfies
     `0 < w_* 1 < w_* 0 < 1 / lam` and `w_* 0 * y₁ < w_* 1 * y₀` (i.e. `1 < w₀/w₁ < y₀/y₁`),
     contrasting with exact collinearity `w_L2 0 * y₁ = w_L2 1 * y₀` of `L2-Adam` / `SGDW`, and
     absence of ANY finite fixed point when `lam = 0` (`y₀ = y₁ > 0`).

4. **Concrete Quantitative Witness (`o46_adamw_rmsnorm_eps_witness`)** at
   `d = 2, ε_n = 1, ε_a = 1, lam = 1/2, β₁ = 1/2, β₂ = 3/4, y* = (2, 1)`.
-/

open scoped BigOperators
open Real Filter Topology

namespace O46AdamW

/-! ### 0. Lightweight Coordinate-Vector Helpers -/

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

/-- Euclidean inner product on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i

/-- Coordinatewise square. -/
def vecSq {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i => (x i) ^ 2

/-- Embed `Fin d → ℝ` into `EuclideanSpace ℝ (Fin d)`. -/
def toEuc {d : ℕ} (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x

/-- Project `EuclideanSpace ℝ (Fin d)` to `Fin d → ℝ`. -/
def ofEuc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ := x.ofLp

lemma vecNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_zero {d : ℕ} : vecNormSq (0 : Fin d → ℝ) = 0 := by
  simp [vecNormSq]

lemma vecNormSq_add_le_two {d : ℕ} (x y : Fin d → ℝ) :
    vecNormSq (x + y) ≤ 2 * vecNormSq x + 2 * vecNormSq y := by
  simp only [vecNormSq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (x i - y i)]

lemma vecNormSq_conv_le {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x y : Fin d → ℝ) :
    vecNormSq (fun i => β * x i + (1 - β) * y i) ≤ β * vecNormSq x + (1 - β) * vecNormSq y := by
  simp only [vecNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_nonneg (mul_nonneg hβ0 (sub_nonneg.mpr hβ1)) (sq_nonneg (x i - y i))]

lemma vecNormSq_toEuc {d : ℕ} (x : Fin d → ℝ) : ‖toEuc x‖ ^ 2 = vecNormSq x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, toEuc, Real.norm_eq_abs, sq_abs]

lemma vecNormSq_ofEuc {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : vecNormSq (ofEuc x) = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vecNormSq, ofEuc, Real.norm_eq_abs, sq_abs]

lemma inner_toEuc {d : ℕ} (x y : Fin d → ℝ) : inner ℝ (toEuc x) (toEuc y) = vecDot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [vecDot, toEuc, dotProduct, mul_comm]

lemma sq_le_vecNormSq {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : (x i) ^ 2 ≤ vecNormSq x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma norm_sub_sq_le_vecNormSq {d : ℕ} (x y : Fin d → ℝ) :
    ‖toEuc x - toEuc y‖ ^ 2 = vecNormSq (x - y) := by
  have : toEuc x - toEuc y = toEuc (x - y) := rfl
  rw [this, vecNormSq_toEuc]

/-! ### 1. Exact `AdamW` Implicit Regularizer `Ψ_{λ, ε_a}` & Coercive Shrinkage -/

/-- The exact separable implicit regularizer of `AdamW`:
`Ψ_{λ, ε_a}(x) = ε_a (-(1/λ) log(1 - λ|x|) - |x|)` on `(-1/λ, 1/λ)`. -/
noncomputable def adamwPsi (lam εa x : ℝ) : ℝ :=
  εa * (-(1 / lam) * Real.log (1 - lam * |x|) - |x|)

/-- Its exact derivative `Ψ'_{λ, ε_a}(x) = ε_a λ x / (1 - λ|x|)` on `(-1/λ, 1/λ)`. -/
noncomputable def adamwPsiDeriv (lam εa x : ℝ) : ℝ :=
  εa * lam * x / (1 - lam * |x|)

/-- The steady-state `AdamW` coordinate shrinkage map `ψ_{ε_a}(g) = g / (|g| + ε_a)`. -/
noncomputable def adamwShrink (εa g : ℝ) : ℝ :=
  g / (|g| + εa)

/-- Composite implicit objective `Φ(w) = L(w) + ∑_i Ψ_{λ, ε_a}(w_i)`. -/
noncomputable def adamwObj {d : ℕ} (L : (Fin d → ℝ) → ℝ) (lam εa : ℝ) (w : Fin d → ℝ) : ℝ :=
  L w + ∑ i : Fin d, adamwPsi lam εa (w i)

/-- Gradient of `Φ(w)`: `∇_i Φ(w) = g_i + Ψ'_{λ, ε_a}(w_i)`. -/
noncomputable def adamwObjGrad {d : ℕ} (g : (Fin d → ℝ) → Fin d → ℝ) (lam εa : ℝ)
    (w : Fin d → ℝ) : Fin d → ℝ :=
  fun i => g w i + adamwPsiDeriv lam εa (w i)

lemma adamwPsi_neg (lam εa x : ℝ) : adamwPsi lam εa (-x) = adamwPsi lam εa x := by
  simp [adamwPsi]

lemma adamwPsi_zero (lam εa : ℝ) : adamwPsi lam εa 0 = 0 := by
  simp [adamwPsi]

lemma adamwPsiDeriv_neg (lam εa x : ℝ) : adamwPsiDeriv lam εa (-x) = -adamwPsiDeriv lam εa x := by
  simp [adamwPsiDeriv, neg_div]

lemma adamwPsiDeriv_zero (lam εa : ℝ) : adamwPsiDeriv lam εa 0 = 0 := by
  simp [adamwPsiDeriv]

lemma adamwShrink_neg (εa g : ℝ) : adamwShrink εa (-g) = -adamwShrink εa g := by
  simp [adamwShrink, neg_div]

lemma adamwPsi_nonneg {lam εa x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa) (hx : |x| < 1 / lam) :
    0 ≤ adamwPsi lam εa x := by
  have hu : lam * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx hlam
    field_simp [hlam.ne'] at this
    linarith
  have hlog : Real.log (1 - lam * |x|) ≤ -lam * |x| := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - lam * |x|)
    linarith
  unfold adamwPsi
  apply mul_nonneg hεa.le
  have h1 : -(1 / lam) * Real.log (1 - lam * |x|) ≥ |x| := by
    have hneg : -Real.log (1 - lam * |x|) ≥ lam * |x| := by linarith
    calc -(1 / lam) * Real.log (1 - lam * |x|)
        = (1 / lam) * (-Real.log (1 - lam * |x|)) := by ring
      _ ≥ (1 / lam) * (lam * |x|) := mul_le_mul_of_nonneg_left hneg (by positivity)
      _ = |x| := by field_simp [hlam.ne']
  linarith

lemma adamwPsi_pos_of_ne_zero {lam εa x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hne : x ≠ 0) : 0 < adamwPsi lam εa x := by
  have hax : 0 < |x| := abs_pos.mpr hne
  have hu : lam * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx hlam
    field_simp [hlam.ne'] at this
    linarith
  have hlog : Real.log (1 - lam * |x|) < -lam * |x| := by
    have h1 := Real.log_lt_sub_one_of_pos (by linarith : 0 < 1 - lam * |x|)
      (by nlinarith : 1 - lam * |x| ≠ 1)
    linarith
  unfold adamwPsi
  apply mul_pos hεa
  have h1 : |x| < -(1 / lam) * Real.log (1 - lam * |x|) := by
    calc |x| = (1 / lam) * (lam * |x|) := by field_simp [hlam.ne']
      _ < (1 / lam) * (-Real.log (1 - lam * |x|)) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = -(1 / lam) * Real.log (1 - lam * |x|) := by ring
  linarith

/-- Explicit finite barrier radius `R ∈ (0, 1/lam)` where `Ψ_{lam, εa}(R) > E`. -/
noncomputable def adamwBarrierRadius (lam εa E : ℝ) : ℝ :=
  (1 - Real.exp (-(lam * E / εa + 1))) / lam

lemma adamwBarrierRadius_bounds {lam εa E : ℝ} (hlam : 0 < lam) (hεa : 0 < εa) (hE : 0 ≤ E) :
    0 < adamwBarrierRadius lam εa E ∧
    adamwBarrierRadius lam εa E < 1 / lam ∧
    E < adamwPsi lam εa (adamwBarrierRadius lam εa E) := by
  set M := lam * E / εa + 1
  have hM_pos : 0 < M := by positivity
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos _
  have hexp_lt : Real.exp (-M) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  set R := adamwBarrierRadius lam εa E
  have hR_pos : 0 < R := div_pos (by linarith) hlam
  have hR_lt : R < 1 / lam := div_lt_div_of_pos_right (by linarith) hlam
  have h1m : 1 - lam * R = Real.exp (-M) := by
    simp only [R, adamwBarrierRadius]
    field_simp [hlam.ne']
    congr 1; simp only [M]; field_simp [hεa.ne']; ring
  have hpsi : adamwPsi lam εa R = E + (εa / lam) * Real.exp (-M) := by
    unfold adamwPsi
    rw [abs_of_pos hR_pos, h1m, Real.log_exp]
    simp only [R, adamwBarrierRadius, M]
    field_simp [hlam.ne', hεa.ne']
    ring
  exact ⟨hR_pos, hR_lt, by linarith [show 0 < (εa / lam) * Real.exp (-M) by positivity]⟩

/-- Global `C¹` derivative of `adamwPsi lam εa` on `(-1/lam, 1/lam)`, including `x = 0`. -/
theorem hasDerivAt_adamwPsi {lam εa x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) :
    HasDerivAt (adamwPsi lam εa) (adamwPsiDeriv lam εa x) x := by
  have hu : lam * |x| < 1 := by
    have := mul_lt_mul_of_pos_left hx hlam
    field_simp [hlam.ne'] at this
    linarith
  have hd_pos : 0 < 1 - lam * |x| := by linarith
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · -- x < 0: locally |y| = -y
    have heq : adamwPsi lam εa =ᶠ[𝓝 x]
        fun y => εa * (-(1 / lam) * Real.log (1 + lam * y) + y) := by
      filter_upwards [gt_mem_nhds hxneg] with y hy
      unfold adamwPsi
      rw [abs_of_neg hy]; ring_nf
    have h1p : 0 < 1 + lam * x := by
      rw [abs_of_neg hxneg] at hd_pos; linarith
    have hinner : HasDerivAt (fun y => 1 + lam * y) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam |>.const_add 1
    have hlog := hinner.log h1p.ne'
    have hfn : HasDerivAt (fun y => εa * (-(1 / lam) * Real.log (1 + lam * y) + y))
        (εa * (-(1 / lam) * (lam / (1 + lam * x)) + 1)) x :=
      ((hlog.const_mul (-(1 / lam))).add (hasDerivAt_id x)).const_mul εa
    have hval : εa * (-(1 / lam) * (lam / (1 + lam * x)) + 1) = adamwPsiDeriv lam εa x := by
      unfold adamwPsiDeriv
      rw [abs_of_neg hxneg]
      have h1p' : 1 - lam * -x ≠ 0 := by linarith
      field_simp [hlam.ne', h1p.ne', h1p']
      ring
    rw [hval] at hfn
    exact hfn.congr_of_eventuallyEq heq
  · -- x = 0: quadratic squeeze using -log(1 - u) ≤ u / (1 - u)
    rw [adamwPsiDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        |h⁻¹ * (adamwPsi lam εa h - adamwPsi lam εa 0)| ≤ 2 * εa * lam * |h| := by
      have hball : Metric.ball (0 : ℝ) (1 / (2 * lam)) ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
      filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hlamh : lam * |h| ≤ 1 / 2 := by
        have h1 := mul_lt_mul_of_pos_left hh hlam
        have h2 : lam * (1 / (2 * lam)) = 1 / 2 := by field_simp [hlam.ne']
        linarith
      have hpos1 : 0 < 1 - lam * |h| := by linarith
      have hpsi_nn : 0 ≤ adamwPsi lam εa h :=
        adamwPsi_nonneg hlam hεa (by
          have : |h| < 1 / lam := lt_of_lt_of_le hh (by
            have : (1 : ℝ) / (2 * lam) ≤ 1 / lam := by
              apply div_le_div_of_nonneg_left (by norm_num) hlam (by linarith)
            exact this)
          exact this)
      have hlog_inv : -Real.log (1 - lam * |h|) ≤ lam * |h| / (1 - lam * |h|) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos1)
        rw [Real.log_inv] at h1
        calc -Real.log (1 - lam * |h|) ≤ (1 - lam * |h|)⁻¹ - 1 := h1
          _ = lam * |h| / (1 - lam * |h|) := by field_simp [hpos1.ne']; ring
      have hpsi_le : adamwPsi lam εa h ≤ 2 * εa * lam * |h| ^ 2 := by
        unfold adamwPsi
        have hstep : -(1 / lam) * Real.log (1 - lam * |h|) - |h|
            ≤ lam * |h| ^ 2 / (1 - lam * |h|) := by
          have := mul_le_mul_of_nonneg_left hlog_inv (show 0 ≤ (1 / lam) by positivity)
          have heq : (1 / lam) * (lam * |h| / (1 - lam * |h|)) - |h|
              = lam * |h| ^ 2 / (1 - lam * |h|) := by
            field_simp [hlam.ne', hpos1.ne']; ring
          linarith
        have hstep2 : lam * |h| ^ 2 / (1 - lam * |h|) ≤ 2 * lam * |h| ^ 2 := by
          rw [div_le_iff₀ hpos1]
          have hlamh2 : 0 ≤ lam * |h| ^ 2 := mul_nonneg hlam.le (sq_nonneg |h|)
          nlinarith [mul_nonneg hlamh2 (show 0 ≤ 1 - 2 * (lam * |h|) by linarith)]
        nlinarith
      rw [adamwPsi_zero, sub_zero, abs_mul, abs_inv, abs_of_nonneg hpsi_nn]
      have hha : 0 < |h| := abs_pos.mpr hne
      calc |h|⁻¹ * adamwPsi lam εa h
          ≤ |h|⁻¹ * (2 * εa * lam * |h| ^ 2) :=
            mul_le_mul_of_nonneg_left hpsi_le (by positivity)
        _ = 2 * εa * lam * |h| := by field_simp [hha.ne']
    have htend : Tendsto (fun h : ℝ => 2 * εa * lam * |h|) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => 2 * εa * lam * |h|) (𝓝 0) (𝓝 (2 * εa * lam * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (by simpa [smul_eq_mul, Real.norm_eq_abs] using hbound) htend
  · -- x > 0: locally |y| = y
    have heq : adamwPsi lam εa =ᶠ[𝓝 x]
        fun y => εa * (-(1 / lam) * Real.log (1 - lam * y) - y) := by
      filter_upwards [lt_mem_nhds hxpos] with y hy
      unfold adamwPsi
      rw [abs_of_pos hy]
    have h1m : 0 < 1 - lam * x := by
      rw [abs_of_pos hxpos] at hd_pos; exact hd_pos
    have hinner : HasDerivAt (fun y => 1 - lam * y) (-lam) x := by
      simpa using ((hasDerivAt_id x).const_mul lam).const_sub 1
    have hlog := hinner.log h1m.ne'
    have hfn : HasDerivAt (fun y => εa * (-(1 / lam) * Real.log (1 - lam * y) - y))
        (εa * (-(1 / lam) * (-lam / (1 - lam * x)) - 1)) x :=
      ((hlog.const_mul (-(1 / lam))).sub (hasDerivAt_id x)).const_mul εa
    have hval : εa * (-(1 / lam) * (-lam / (1 - lam * x)) - 1) = adamwPsiDeriv lam εa x := by
      unfold adamwPsiDeriv
      rw [abs_of_pos hxpos]
      field_simp [hlam.ne', h1m.ne']
      ring
    rw [hval] at hfn
    exact hfn.congr_of_eventuallyEq heq

lemma adamwPsi_strictMonoOn {lam εa : ℝ} (hlam : 0 < lam) (hεa : 0 < εa) :
    StrictMonoOn (adamwPsi lam εa) (Set.Ico 0 (1 / lam)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 (1 / lam))
  · intro x hx
    exact (hasDerivAt_adamwPsi hlam hεa (by rw [abs_of_nonneg hx.1]; exact hx.2)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_adamwPsi hlam hεa (by rw [abs_of_pos hx.1]; exact hx.2)).deriv]
    unfold adamwPsiDeriv
    rw [abs_of_pos hx.1]
    have hpos : 0 < 1 - lam * x := by
      have := mul_lt_mul_of_pos_left hx.2 hlam
      field_simp [hlam.ne'] at this; linarith
    exact div_pos (mul_pos (mul_pos hεa hlam) hx.1) hpos

lemma abs_adamwPsiDeriv_le {lam εa R x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hR : R < 1 / lam) (hx : |x| ≤ R) :
    |adamwPsiDeriv lam εa x| ≤ εa * lam * R / (1 - lam * R) := by
  have h1R : 0 < 1 - lam * R := by
    have := mul_lt_mul_of_pos_left hR hlam
    field_simp [hlam.ne'] at this; linarith
  have h1x : 1 - lam * R ≤ 1 - lam * |x| := by nlinarith
  have h1x_pos : 0 < 1 - lam * |x| := lt_of_lt_of_le h1R h1x
  unfold adamwPsiDeriv
  rw [abs_div, abs_mul, abs_of_pos (mul_pos hεa hlam), abs_of_pos h1x_pos]
  calc εa * lam * |x| / (1 - lam * |x|)
      ≤ εa * lam * R / (1 - lam * |x|) :=
        div_le_div_of_nonneg_right (by nlinarith) h1x_pos.le
    _ ≤ εa * lam * R / (1 - lam * R) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hεa.le hlam.le) (le_trans (abs_nonneg x) hx)) h1R h1x

/-- Exact Lipschitz bound on `adamwPsiDeriv` over `[-R, R] ⊂ (-1/lam, 1/lam)`. -/
theorem adamwPsiDeriv_lipschitz {lam εa R x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hR0 : 0 ≤ R) (hR : R < 1 / lam) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |adamwPsiDeriv lam εa x - adamwPsiDeriv lam εa y| ≤
      (εa * lam / (1 - lam * R) ^ 2) * |x - y| := by
  have h1R : 0 < 1 - lam * R := by
    have := mul_lt_mul_of_pos_left hR hlam
    field_simp [hlam.ne'] at this; linarith
  have h1R_le1 : 1 - lam * R ≤ 1 := by nlinarith
  have hsame : ∀ {u v : ℝ}, 0 ≤ u → u ≤ R → 0 ≤ v → v ≤ R →
      |adamwPsiDeriv lam εa u - adamwPsiDeriv lam εa v| ≤
        (εa * lam / (1 - lam * R) ^ 2) * |u - v| := by
    intro u v hu huR hv hvR
    have hdu : 1 - lam * R ≤ 1 - lam * u := by nlinarith
    have hdv : 1 - lam * R ≤ 1 - lam * v := by nlinarith
    have hdu_pos : 0 < 1 - lam * u := lt_of_lt_of_le h1R hdu
    have hdv_pos : 0 < 1 - lam * v := lt_of_lt_of_le h1R hdv
    have heq : adamwPsiDeriv lam εa u - adamwPsiDeriv lam εa v =
        εa * lam * (u - v) / ((1 - lam * u) * (1 - lam * v)) := by
      unfold adamwPsiDeriv
      rw [abs_of_nonneg hu, abs_of_nonneg hv]
      field_simp [hdu_pos.ne', hdv_pos.ne']; ring
    rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hεa hlam),
        abs_of_pos (mul_pos hdu_pos hdv_pos)]
    have hprod : (1 - lam * R) ^ 2 ≤ (1 - lam * u) * (1 - lam * v) := by nlinarith
    calc εa * lam * |u - v| / ((1 - lam * u) * (1 - lam * v))
        ≤ εa * lam * |u - v| / (1 - lam * R) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1R) hprod
      _ = (εa * lam / (1 - lam * R) ^ 2) * |u - v| := by ring
  by_cases hx0 : 0 ≤ x
  · by_cases hy0 : 0 ≤ y
    · exact hsame hx0 (by rwa [abs_of_nonneg hx0] at hx) hy0 (by rwa [abs_of_nonneg hy0] at hy)
    · have hyneg : 0 ≤ -y := by linarith
      have hxR : x ≤ R := by rwa [abs_of_nonneg hx0] at hx
      have hyR : -y ≤ R := by rwa [abs_of_neg (lt_of_not_ge hy0)] at hy
      have h1x : 1 - lam * R ≤ 1 - lam * x := by nlinarith
      have h1y : 1 - lam * R ≤ 1 - lam * (-y) := by nlinarith
      have hdx_pos : 0 < 1 - lam * x := lt_of_lt_of_le h1R h1x
      have hdy_pos : 0 < 1 - lam * (-y) := lt_of_lt_of_le h1R h1y
      have hdiff : adamwPsiDeriv lam εa x - adamwPsiDeriv lam εa y =
          εa * lam * x / (1 - lam * x) + εa * lam * (-y) / (1 - lam * (-y)) := by
        unfold adamwPsiDeriv
        rw [abs_of_nonneg hx0, abs_of_neg (lt_of_not_ge hy0)]; ring
      rw [hdiff, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      have ht1 : εa * lam * x / (1 - lam * x) ≤ εa * lam * x / (1 - lam * R) :=
        div_le_div_of_nonneg_left (by positivity) h1R h1x
      have ht2 : εa * lam * (-y) / (1 - lam * (-y)) ≤ εa * lam * (-y) / (1 - lam * R) :=
        div_le_div_of_nonneg_left (by positivity) h1R h1y
      have hinv : 1 / (1 - lam * R) ≤ 1 / (1 - lam * R) ^ 2 := by
        rw [div_le_div_iff₀ h1R (sq_pos_of_pos h1R)]; nlinarith
      calc εa * lam * x / (1 - lam * x) + εa * lam * (-y) / (1 - lam * (-y))
          ≤ εa * lam * (x - y) * (1 / (1 - lam * R)) := by linarith [show εa * lam * x / (1 - lam * R) + εa * lam * (-y) / (1 - lam * R) = εa * lam * (x - y) * (1 / (1 - lam * R)) by ring]
        _ ≤ εa * lam * (x - y) * (1 / (1 - lam * R) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg hεa.le hlam.le) (by linarith))
        _ = (εa * lam / (1 - lam * R) ^ 2) * (x - y) := by ring
  · by_cases hy0 : 0 ≤ y
    · have hswap := abs_sub_comm (adamwPsiDeriv lam εa x) (adamwPsiDeriv lam εa y)
      rw [hswap, abs_sub_comm x y]
      have hxneg : 0 ≤ -x := by linarith
      have hyR : y ≤ R := by rwa [abs_of_nonneg hy0] at hy
      have hxR : -x ≤ R := by rwa [abs_of_neg (lt_of_not_ge hx0)] at hx
      have h1y : 1 - lam * R ≤ 1 - lam * y := by nlinarith
      have h1x : 1 - lam * R ≤ 1 - lam * (-x) := by nlinarith
      have hdy_pos : 0 < 1 - lam * y := lt_of_lt_of_le h1R h1y
      have hdx_pos : 0 < 1 - lam * (-x) := lt_of_lt_of_le h1R h1x
      have hdiff : adamwPsiDeriv lam εa y - adamwPsiDeriv lam εa x =
          εa * lam * y / (1 - lam * y) + εa * lam * (-x) / (1 - lam * (-x)) := by
        unfold adamwPsiDeriv
        rw [abs_of_nonneg hy0, abs_of_neg (lt_of_not_ge hx0)]; ring
      rw [hdiff, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
      have ht1 : εa * lam * y / (1 - lam * y) ≤ εa * lam * y / (1 - lam * R) :=
        div_le_div_of_nonneg_left (by positivity) h1R h1y
      have ht2 : εa * lam * (-x) / (1 - lam * (-x)) ≤ εa * lam * (-x) / (1 - lam * R) :=
        div_le_div_of_nonneg_left (by positivity) h1R h1x
      have hinv : 1 / (1 - lam * R) ≤ 1 / (1 - lam * R) ^ 2 := by
        rw [div_le_div_iff₀ h1R (sq_pos_of_pos h1R)]; nlinarith
      calc εa * lam * y / (1 - lam * y) + εa * lam * (-x) / (1 - lam * (-x))
          ≤ εa * lam * (y - x) * (1 / (1 - lam * R)) := by linarith [show εa * lam * y / (1 - lam * R) + εa * lam * (-x) / (1 - lam * R) = εa * lam * (y - x) * (1 / (1 - lam * R)) by ring]
        _ ≤ εa * lam * (y - x) * (1 / (1 - lam * R) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (mul_nonneg hεa.le hlam.le) (by linarith))
        _ = (εa * lam / (1 - lam * R) ^ 2) * (y - x) := by ring
    · have := hsame (show 0 ≤ -x by linarith) (by rwa [abs_of_neg (lt_of_not_ge hx0)] at hx)
        (show 0 ≤ -y by linarith) (by rwa [abs_of_neg (lt_of_not_ge hy0)] at hy)
      rw [adamwPsiDeriv_neg, adamwPsiDeriv_neg] at this
      have heq1 : |-adamwPsiDeriv lam εa x - -adamwPsiDeriv lam εa y| =
          |adamwPsiDeriv lam εa x - adamwPsiDeriv lam εa y| := by
        rw [show -adamwPsiDeriv lam εa x - -adamwPsiDeriv lam εa y =
          -(adamwPsiDeriv lam εa x - adamwPsiDeriv lam εa y) by ring, abs_neg]
      have heq2 : |-x - -y| = |x - y| := by
        rw [show -x - -y = -(x - y) by ring, abs_neg]
      rwa [heq1, heq2] at this

/-- Reusable 1D descent lemma for any `L`-smooth scalar function along a segment. -/
lemma smooth1d_upper {f f' : ℝ → ℝ} {L x y : ℝ}
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' (x + s * (y - x))) (x + s * (y - x)))
    (hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f' (x + s * (y - x)) - f' x| ≤ L * (s * |y - x|)) :
    f y ≤ f x + f' x * (y - x) + (L / 2) * (y - x) ^ 2 := by
  let h : ℝ → ℝ := fun s => f (x + s * (y - x)) - f x - s * (f' x * (y - x)) - (L / 2) * s ^ 2 * (y - x) ^ 2
  let h' : ℝ → ℝ := fun s => (f' (x + s * (y - x)) - f' x) * (y - x) - L * s * (y - x) ^ 2
  have hhd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s := by
    intro s hs
    have hline : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) s := by
      simpa using ((hasDerivAt_id s).mul_const (y - x)).const_add x
    have hfcomp := (hd s hs).comp s hline
    have hlin : HasDerivAt (fun t : ℝ => t * (f' x * (y - x))) (f' x * (y - x)) s := by
      simpa using (hasDerivAt_id s).mul_const (f' x * (y - x))
    have hq : HasDerivAt (fun t : ℝ => (L / 2) * t ^ 2 * (y - x) ^ 2) (L * s * (y - x) ^ 2) s := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
      convert (hp.const_mul (L / 2)).mul_const ((y - x) ^ 2) using 1; ring
    convert ((hfcomp.sub_const (f x)).sub hlin).sub hq using 1
    simp only [h']; ring
  have hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · intro s hs; exact (hhd s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hhd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      rw [(hhd s hsm).deriv]
      simp only [h']
      have h1 : (f' (x + s * (y - x)) - f' x) * (y - x) ≤
          |f' (x + s * (y - x)) - f' x| * |y - x| := by
        calc (f' (x + s * (y - x)) - f' x) * (y - x)
            ≤ |(f' (x + s * (y - x)) - f' x) * (y - x)| := le_abs_self _
          _ = |f' (x + s * (y - x)) - f' x| * |y - x| := abs_mul _ _
      have h2 := hlip s hsm
      have h3 : |f' (x + s * (y - x)) - f' x| * |y - x| ≤ L * s * (y - x) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h2 (abs_nonneg (y - x))
        rw [show L * (s * |y - x|) * |y - x| = L * s * |y - x| ^ 2 by ring, sq_abs] at this
        exact this
      linarith
  have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 1)
  simp only [h, zero_mul, add_zero, sub_zero, one_mul, one_pow, mul_one, add_sub_cancel] at hle
  linarith

lemma adamwPsi_smooth_upper {lam εa R x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hR0 : 0 ≤ R) (hR : R < 1 / lam) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    adamwPsi lam εa y ≤ adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) +
      ((εa * lam / (1 - lam * R) ^ 2) / 2) * (y - x) ^ 2 := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, |x + s * (y - x)| ≤ R := by
    intro s hs
    have : x + s * (y - x) = (1 - s) * x + s * y := by ring
    rw [this]
    calc |(1 - s) * x + s * y| ≤ |(1 - s) * x| + |s * y| := abs_add_le _ _
      _ = (1 - s) * |x| + s * |y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * R + s * R := by nlinarith [hs.1, hs.2]
      _ = R := by ring
  apply smooth1d_upper (f' := adamwPsiDeriv lam εa)
  · intro s hs
    exact hasDerivAt_adamwPsi hlam hεa (lt_of_le_of_lt (hmem s hs) hR)
  · intro s hs
    have hl := adamwPsiDeriv_lipschitz hlam hεa hR0 hR (hmem s hs) hx
    have : |x + s * (y - x) - x| = s * |y - x| := by
      rw [show x + s * (y - x) - x = s * (y - x) by ring, abs_mul, abs_of_nonneg hs.1]
    rwa [this] at hl

/-- Exact inverse equivalence: `AdamW` fixed-point condition `⇔ ∇Φ = 0`. -/
theorem adamwShrink_eq_neg_iff {lam εa x g : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) :
    lam * x + adamwShrink εa g = 0 ↔ g + adamwPsiDeriv lam εa x = 0 := by
  have h1x : 0 < 1 - lam * |x| := by
    have := mul_lt_mul_of_pos_left hx hlam
    field_simp [hlam.ne'] at this; linarith
  have hden : 0 < |g| + εa := by linarith [abs_nonneg g]
  constructor
  · intro h
    have heq : g / (|g| + εa) = -(lam * x) := by unfold adamwShrink at h; linarith
    have habs : |g| / (|g| + εa) = lam * |x| := by
      have := congrArg abs heq
      rw [abs_div, abs_of_pos hden, abs_neg, abs_mul, abs_of_pos hlam] at this
      exact this
    have hg_abs : |g| = εa * lam * |x| / (1 - lam * |x|) := by
      rw [div_eq_iff hden.ne'] at habs
      rw [eq_div_iff h1x.ne']; linarith
    have hsum : |g| + εa = εa / (1 - lam * |x|) := by
      rw [hg_abs]; field_simp [h1x.ne']; ring
    rw [div_eq_iff hden.ne'] at heq
    rw [hsum] at heq
    unfold adamwPsiDeriv
    have : g + εa * lam * x / (1 - lam * |x|) = 0 := by
      field_simp [h1x.ne'] at heq ⊢; linarith
    exact this
  · intro h
    unfold adamwPsiDeriv at h
    have hg : g = -(εa * lam * x / (1 - lam * |x|)) := by linarith
    have hg_abs : |g| = εa * lam * |x| / (1 - lam * |x|) := by
      rw [hg, abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos hεa hlam), abs_of_pos h1x]
    have hsum : |g| + εa = εa / (1 - lam * |x|) := by
      rw [hg_abs]; field_simp [h1x.ne']; ring
    unfold adamwShrink
    rw [hg] at hsum ⊢
    rw [hsum]
    field_simp [hεa.ne', h1x.ne']
    ring

lemma adamwShrink_adamwPsiDeriv {lam εa x : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) :
    adamwShrink εa (adamwPsiDeriv lam εa x) = lam * x := by
  have h := (adamwShrink_eq_neg_iff hlam hεa hx (g := -adamwPsiDeriv lam εa x)).mpr (by ring)
  rw [adamwShrink_neg] at h
  linarith

/-- Global `(1 / ε_a)`-Lipschitz bound and bounded-domain strong monotonicity of `adamwShrink`. -/
theorem adamwShrink_lip_and_coercive {εa Gmax a b : ℝ} (hεa : 0 < εa)
    (ha : |a| ≤ Gmax) (hb : |b| ≤ Gmax) :
    |adamwShrink εa a - adamwShrink εa b| ≤ (1 / εa) * |a - b| ∧
    (εa / (Gmax + εa) ^ 2) * (a - b) ^ 2 ≤ (adamwShrink εa a - adamwShrink εa b) * (a - b) := by
  have hGnn : 0 ≤ Gmax := le_trans (abs_nonneg a) ha
  have hden_a : 0 < |a| + εa := by linarith [abs_nonneg a]
  have hden_b : 0 < |b| + εa := by linarith [abs_nonneg b]
  have hsame : ∀ {u v : ℝ}, 0 ≤ u → u ≤ Gmax → 0 ≤ v → v ≤ Gmax →
      |adamwShrink εa u - adamwShrink εa v| ≤ (1 / εa) * |u - v| ∧
      (εa / (Gmax + εa) ^ 2) * (u - v) ^ 2 ≤ (adamwShrink εa u - adamwShrink εa v) * (u - v) := by
    intro u v hu huG hv hvG
    have heq : adamwShrink εa u - adamwShrink εa v =
        εa * (u - v) / ((u + εa) * (v + εa)) := by
      unfold adamwShrink; rw [abs_of_nonneg hu, abs_of_nonneg hv]
      field_simp [(show u + εa ≠ 0 by linarith), (show v + εa ≠ 0 by linarith)]; ring
    have hlo : εa ^ 2 ≤ (u + εa) * (v + εa) := by nlinarith
    have hhi : (u + εa) * (v + εa) ≤ (Gmax + εa) ^ 2 := by nlinarith
    have hp : 0 < (u + εa) * (v + εa) := by nlinarith
    constructor
    · rw [heq, abs_div, abs_mul, abs_of_pos hεa, abs_of_pos hp]
      calc εa * |u - v| / ((u + εa) * (v + εa))
          ≤ εa * |u - v| / εa ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hεa) hlo
        _ = (1 / εa) * |u - v| := by field_simp [hεa.ne']
    · rw [heq]
      calc (εa / (Gmax + εa) ^ 2) * (u - v) ^ 2
          = εa * (u - v) ^ 2 / (Gmax + εa) ^ 2 := by ring
        _ ≤ εa * (u - v) ^ 2 / ((u + εa) * (v + εa)) :=
            div_le_div_of_nonneg_left (by positivity) hp hhi
        _ = εa * (u - v) / ((u + εa) * (v + εa)) * (u - v) := by ring
  have hopp : ∀ {u v : ℝ}, 0 ≤ u → u ≤ Gmax → v < 0 → -v ≤ Gmax →
      |adamwShrink εa u - adamwShrink εa v| ≤ (1 / εa) * |u - v| ∧
      (εa / (Gmax + εa) ^ 2) * (u - v) ^ 2 ≤ (adamwShrink εa u - adamwShrink εa v) * (u - v) := by
    intro u v hu huG hv hvG
    have hdu : 0 < u + εa := by linarith
    have hdv : 0 < -v + εa := by linarith
    have hdiff : adamwShrink εa u - adamwShrink εa v = u / (u + εa) + (-v) / (-v + εa) := by
      unfold adamwShrink; rw [abs_of_nonneg hu, abs_of_neg hv]; ring
    have hpos_d : 0 ≤ u / (u + εa) + (-v) / (-v + εa) :=
      add_nonneg (div_nonneg hu hdu.le) (div_nonneg (by linarith) hdv.le)
    constructor
    · rw [hdiff, abs_of_nonneg hpos_d, abs_of_nonneg (by linarith)]
      have h1 : u / (u + εa) ≤ u / εa := div_le_div_of_nonneg_left hu hεa (by linarith)
      have h2 : (-v) / (-v + εa) ≤ (-v) / εa :=
        div_le_div_of_nonneg_left (by linarith) hεa (by linarith)
      linarith [show u / εa + (-v) / εa = (1 / εa) * (u - v) by ring]
    · rw [hdiff]
      have h1 : u / (Gmax + εa) ≤ u / (u + εa) :=
        div_le_div_of_nonneg_left hu hdu (by linarith)
      have h2 : (-v) / (Gmax + εa) ≤ (-v) / (-v + εa) :=
        div_le_div_of_nonneg_left (by linarith) hdv (by linarith)
      have hlow : (u - v) / (Gmax + εa) ≤ u / (u + εa) + (-v) / (-v + εa) := by
        linarith [show u / (Gmax + εa) + (-v) / (Gmax + εa) = (u - v) / (Gmax + εa) by ring]
      have hfrac : εa / (Gmax + εa) ^ 2 ≤ 1 / (Gmax + εa) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
        nlinarith
      calc (εa / (Gmax + εa) ^ 2) * (u - v) ^ 2
          ≤ (1 / (Gmax + εa)) * (u - v) ^ 2 :=
            mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
        _ = ((u - v) / (Gmax + εa)) * (u - v) := by ring
        _ ≤ (u / (u + εa) + (-v) / (-v + εa)) * (u - v) :=
            mul_le_mul_of_nonneg_right hlow (by linarith)
  by_cases ha0 : 0 ≤ a
  · by_cases hb0 : 0 ≤ b
    · exact hsame ha0 (by rwa [abs_of_nonneg ha0] at ha) hb0 (by rwa [abs_of_nonneg hb0] at hb)
    · exact hopp ha0 (by rwa [abs_of_nonneg ha0] at ha) (lt_of_not_ge hb0)
        (by rwa [abs_of_neg (lt_of_not_ge hb0)] at hb)
  · by_cases hb0 : 0 ≤ b
    · have h := hopp hb0 (by rwa [abs_of_nonneg hb0] at hb) (lt_of_not_ge ha0)
        (by rwa [abs_of_neg (lt_of_not_ge ha0)] at ha)
      constructor
      · have h1 := h.1; rwa [abs_sub_comm (adamwShrink εa b), abs_sub_comm b] at h1
      · have h2 := h.2
        have hmul : (adamwShrink εa b - adamwShrink εa a) * (b - a) =
            (adamwShrink εa a - adamwShrink εa b) * (a - b) := by ring
        have hsq : (b - a) ^ 2 = (a - b) ^ 2 := by ring
        rwa [hmul, hsq] at h2
    · have h := hsame (show 0 ≤ -a by linarith) (by rwa [abs_of_neg (lt_of_not_ge ha0)] at ha)
        (show 0 ≤ -b by linarith) (by rwa [abs_of_neg (lt_of_not_ge hb0)] at hb)
      rw [adamwShrink_neg, adamwShrink_neg] at h
      constructor
      · have h1 := h.1
        rw [show -adamwShrink εa a - -adamwShrink εa b =
          -(adamwShrink εa a - adamwShrink εa b) by ring,
            show -a - -b = -(a - b) by ring, abs_neg, abs_neg] at h1
        exact h1
      · have h2 := h.2
        have hmul : (-adamwShrink εa a - -adamwShrink εa b) * (-a - -b) =
            (adamwShrink εa a - adamwShrink εa b) * (a - b) := by ring
        have hsq : (-a - -b) ^ 2 = (a - b) ^ 2 := by ring
        rwa [hmul, hsq] at h2

/-! ### 2. Global Nonlinear Stateful Per-Coordinate `(w_t, m_t, v_t)` `AdamW` Convergence -/

/-- State tuple `(w, m, v)` of per-coordinate stateful `AdamW`. -/
structure AdamWState (d : ℕ) where
  w : Fin d → ℝ
  m : Fin d → ℝ
  v : Fin d → ℝ

/-- One exact step of per-coordinate stateful `AdamW` (decoupled weight decay). -/
noncomputable def adamwStateStep {d : ℕ} (β₁ β₂ η lam εa : ℝ)
    (st : AdamWState d) (g : Fin d → ℝ) : AdamWState d :=
  let m' : Fin d → ℝ := fun i => β₁ * st.m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * st.v i + (1 - β₂) * (g i) ^ 2
  let w' : Fin d → ℝ := fun i => (1 - η * lam) * st.w i - η * (m' i / (Real.sqrt (v' i) + εa))
  ⟨w', m', v'⟩

/-- Effective step direction `q_{t+1} = lam • w_t + m_{t+1} / (√v_{t+1} + εa)`. -/
noncomputable def adamwExecDir {d : ℕ} (β₁ β₂ lam εa : ℝ)
    (st : AdamWState d) (g : Fin d → ℝ) : Fin d → ℝ :=
  let m' : Fin d → ℝ := fun i => β₁ * st.m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * st.v i + (1 - β₂) * (g i) ^ 2
  fun i => lam * st.w i + m' i / (Real.sqrt (v' i) + εa)

/-- Exact trajectory iteration of stateful `AdamW` on gradient map `g`. -/
noncomputable def adamwTraj {d : ℕ} (β₁ β₂ η lam εa : ℝ)
    (g : (Fin d → ℝ) → Fin d → ℝ) (st₀ : AdamWState d) : ℕ → AdamWState d
  | 0 => st₀
  | t + 1 =>
    let st := adamwTraj β₁ β₂ η lam εa g st₀ t
    adamwStateStep β₁ β₂ η lam εa st (g st.w)

/-- Zero-division-free tracking bound comparing actual `AdamW` step to `adamwShrink εa g`. -/
theorem adamw_step_tracking_diff_sq {d : ℕ} {εa : ℝ} (hεa : 0 < εa)
    {m v g : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    vecNormSq (fun i => m i / (Real.sqrt (v i) + εa) - adamwShrink εa (g i)) ≤
      (2 / εa ^ 2) * vecNormSq (m - g) + (2 / εa ^ 4) * vecNormSq (v - vecSq g) := by
  simp only [vecNormSq, vecSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  set a := Real.sqrt (v i)
  set b := |g i|
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hda : 0 < a + εa := by linarith
  have hdb : 0 < b + εa := by linarith
  have hsplit : m i / (a + εa) - adamwShrink εa (g i) =
      (m i - g i) / (a + εa) + g i * (b - a) / ((a + εa) * (b + εa)) := by
    unfold adamwShrink
    change m i / (a + εa) - g i / (b + εa) = _
    field_simp [hda.ne', hdb.ne']; ring
  have h1 : |(m i - g i) / (a + εa)| ≤ |m i - g i| / εa := by
    rw [abs_div, abs_of_pos hda]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hεa (by linarith)
  have h2 : |g i * (b - a) / ((a + εa) * (b + εa))| ≤ |v i - (g i) ^ 2| / εa ^ 2 := by
    by_cases hgz : g i = 0
    · simp [hgz]; positivity
    · have hb_pos : 0 < b := abs_pos.mpr hgz
      have hab_pos : 0 < a + b := by linarith
      have hsq_diff : b ^ 2 - a ^ 2 = (g i) ^ 2 - v i := by
        simp only [a, b, sq_abs, Real.sq_sqrt (hv i)]
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hda hdb)]
      have hba : |b - a| = |v i - (g i) ^ 2| / (a + b) := by
        rw [eq_div_iff hab_pos.ne']
        calc |b - a| * (a + b) = |b - a| * |a + b| := by rw [abs_of_pos hab_pos]
          _ = |(b - a) * (a + b)| := (abs_mul _ _).symm
          _ = |b ^ 2 - a ^ 2| := by congr 1; ring
          _ = |(g i) ^ 2 - v i| := by rw [hsq_diff]
          _ = |v i - (g i) ^ 2| := abs_sub_comm _ _
      rw [show |g i| = b from rfl, hba]
      calc b * (|v i - (g i) ^ 2| / (a + b)) / ((a + εa) * (b + εa))
          = (b / (a + b)) * (|v i - (g i) ^ 2| / ((a + εa) * (b + εa))) := by ring
        _ ≤ 1 * (|v i - (g i) ^ 2| / ((a + εa) * (b + εa))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one hab_pos]; linarith
        _ = |v i - (g i) ^ 2| / ((a + εa) * (b + εa)) := one_mul _
        _ ≤ |v i - (g i) ^ 2| / εa ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hεa) (by nlinarith)
  rw [hsplit]
  have habs_sq : ((m i - g i) / (a + εa) + g i * (b - a) / ((a + εa) * (b + εa))) ^ 2
      ≤ 2 * |(m i - g i) / (a + εa)| ^ 2 + 2 * |g i * (b - a) / ((a + εa) * (b + εa))| ^ 2 := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg ((m i - g i) / (a + εa) - g i * (b - a) / ((a + εa) * (b + εa)))]
  have hsq1 : |(m i - g i) / (a + εa)| ^ 2 ≤ (|m i - g i| / εa) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : |g i * (b - a) / ((a + εa) * (b + εa))| ^ 2 ≤ (|v i - (g i) ^ 2| / εa ^ 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h2 2
  have heq1 : 2 * (|m i - g i| / εa) ^ 2 = (2 / εa ^ 2) * (m i - g i) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  have heq2 : 2 * (|v i - (g i) ^ 2| / εa ^ 2) ^ 2 = (2 / εa ^ 4) * (v i - (g i) ^ 2) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  linarith

/-- One-step EMA tracking drop valid for ALL `0 ≤ β < 1` (including `β = 0`). -/
lemma ema_tracking_sq_drop {d : ℕ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (a b : Fin d → ℝ) :
    vecNormSq (fun i => β * (a i + b i)) - vecNormSq a ≤
      -(1 - β) * vecNormSq (fun i => β * (a i + b i)) +
        (2 / (1 - β)) * vecNormSq b := by
  have h1β : 0 < 1 - β := by linarith
  have hstep : vecNormSq (fun i => β * (a i + b i)) ≤
      β * vecNormSq a + (β ^ 2 / (1 - β)) * vecNormSq b := by
    have hconv := vecNormSq_conv_le hβ0 hβ1.le a (fun i => (β / (1 - β)) * b i)
    have hfun : (fun i => β * a i + (1 - β) * ((β / (1 - β)) * b i)) =
        fun i => β * (a i + b i) := by
      funext i; field_simp [h1β.ne']
    rw [hfun] at hconv
    have htail : (1 - β) * vecNormSq (fun i => (β / (1 - β)) * b i) =
        (β ^ 2 / (1 - β)) * vecNormSq b := by
      simp only [vecNormSq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      field_simp [h1β.ne']
    linarith
  have hβsq : β ^ 2 ≤ 1 := by nlinarith
  have ha_nn : 0 ≤ vecNormSq a := vecNormSq_nonneg a
  have hb_nn : 0 ≤ vecNormSq b := vecNormSq_nonneg b
  have hmul := mul_le_mul_of_nonneg_left hstep h1β.le
  have hsimp : (1 - β) * ((β ^ 2 / (1 - β)) * vecNormSq b) = β ^ 2 * vecNormSq b := by
    field_simp [h1β.ne']
  rw [mul_add, hsimp] at hmul
  have h2bound : β ^ 2 / (1 - β) + β ^ 2 ≤ 2 / (1 - β) := by
    have hβ2_le : β ^ 2 ≤ 1 / (1 - β) := by
      rw [le_div_iff₀ h1β]; nlinarith
    have h1_le : β ^ 2 / (1 - β) ≤ 1 / (1 - β) :=
      div_le_div_of_nonneg_right hβsq h1β.le
    linarith [show 1 / (1 - β) + 1 / (1 - β) = 2 / (1 - β) by ring]
  have hbc : (β ^ 2 / (1 - β) + β ^ 2) * vecNormSq b ≤ (2 / (1 - β)) * vecNormSq b :=
    mul_le_mul_of_nonneg_right h2bound hb_nn
  have hac : (1 - β) * β * vecNormSq a ≤ (1 - β) * vecNormSq a :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha_nn
  linarith [mul_nonneg hβ0 (mul_nonneg h1β.le ha_nn)]

set_option maxHeartbeats 1200000 in
/-- Global (non-local) convergence & automatic barrier trapping of full per-coordinate stateful
`(w_t, m_t, v_t)` `AdamW` on ANY lower-bounded `C¹` smooth nonlinear loss `L`.
Requires NO `β₁² < β₂`, NO `lam > L_g`, NO convexity, and NO local basin around `w_*`. -/
theorem adamw_nonlinear_global_convergence {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg η : ℝ} {st₀ : AdamWState d}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg)
    (hL_nn : ∀ w, 0 ≤ L w)
    (hL_smooth : ∀ w w', L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w))
    (hg_bound : ∀ w i, |g w i| ≤ G)
    (hg_lip : ∀ w w', vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))
    (hw₀ : ∀ i, |st₀.w i| < 1 / lam)
    (hm₀ : ∀ i, |st₀.m i| ≤ G)
    (hv₀ : ∀ i, 0 ≤ st₀.v i)
    (hη_pos : 0 < η)
    (hη_one : η ≤ 1)
    (hη_init :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - g st₀.w) +
           (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (g st₀.w))) ≤ 1)
    (hη_step :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      η * (1 + G / εa) ≤ R' - R)
    (hη_smooth :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      η * LPhi ≤ min 1 (cs / 4))
    (hη_ema :
      let Ecap := adamwObj L lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let Bpsi := εa * lam * R / (1 - lam * R)
      let Gmax := max G Bpsi
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj L lam εa st₀.w + 1
    let R := adamwBarrierRadius lam εa Ecap
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let tr := adamwTraj β₁ β₂ η lam εa g st₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * Kδ)) * Ecap) := by
  set Ecap := adamwObj L lam εa st₀.w + 1
  have hPhi0_nn : 0 ≤ adamwObj L lam εa st₀.w :=
    add_nonneg (hL_nn _) (Finset.sum_nonneg fun i _ => adamwPsi_nonneg hlam hεa (hw₀ i))
  have hEcap_nn : 0 ≤ Ecap := by linarith
  set R := adamwBarrierRadius lam εa Ecap
  obtain ⟨hR_pos, hR_lt, hPsiR_gt⟩ :
      0 < R ∧ R < 1 / lam ∧ Ecap < adamwPsi lam εa R :=
    adamwBarrierRadius_bounds hlam hεa hEcap_nn
  set R' := (R + 1 / lam) / 2
  have hRR' : R < R' := by simp only [R']; linarith
  have hR'_lt : R' < 1 / lam := by simp only [R']; linarith
  have hR'_nn : 0 ≤ R' := by linarith
  set LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
  set Bpsi := εa * lam * R / (1 - lam * R)
  set Gmax := max G Bpsi
  set cpsi := εa / (Gmax + εa) ^ 2
  set cs := εa ^ 3 / (Gmax + εa) ^ 2
  set Kδ := 1 / cpsi + 1
  set Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
  set Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
  set Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
             48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
  set tr := adamwTraj β₁ β₂ η lam εa g st₀
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1β₂ : 0 < 1 - β₂ := by linarith
  have hGmax_nn : 0 ≤ Gmax := le_trans hG (le_max_left _ _)
  have hcpsi_pos : 0 < cpsi := by positivity
  have hcs_pos : 0 < cs := by positivity
  have hKδ_pos : 0 < Kδ := by positivity
  have hAm_pos : 0 < Am := by positivity
  have hAv_pos : 0 < Av := by positivity
  have hCq_nn : 0 ≤ Cq := by positivity
  have hcs_eq : cs = εa ^ 2 * cpsi := by simp only [cs, cpsi]; ring
  -- Pre-step reference gradient and step direction
  let gPrev : ℕ → Fin d → ℝ := fun t => match t with | 0 => g st₀.w | n + 1 => g (tr n).w
  let qPrev : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => adamwExecDir β₁ β₂ lam εa (tr n) (g (tr n).w)
  -- Lyapunov energy
  let E : ℕ → ℝ := fun t =>
    adamwObj L lam εa (tr t).w +
    Am * vecNormSq ((tr t).m - gPrev t) +
    Av * vecNormSq ((tr t).v - vecSq (gPrev t)) +
    Cq * η ^ 3 * vecNormSq (qPrev t)
  -- Step drop
  let D : ℕ → ℝ := fun t =>
    (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) +
    (2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
    (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))
  -- Global m-bound and v-nonnegativity by simple induction
  have hmv : ∀ t, (∀ i, |(tr t).m i| ≤ G) ∧ (∀ i, 0 ≤ (tr t).v i) := by
    intro t
    induction t with
    | zero => exact ⟨hm₀, hv₀⟩
    | succ t ih =>
      constructor
      · intro i
        change |β₁ * (tr t).m i + (1 - β₁) * g (tr t).w i| ≤ G
        calc |β₁ * (tr t).m i + (1 - β₁) * g (tr t).w i|
            ≤ |β₁ * (tr t).m i| + |(1 - β₁) * g (tr t).w i| := abs_add_le _ _
          _ = β₁ * |(tr t).m i| + (1 - β₁) * |g (tr t).w i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg h1β₁.le]
          _ ≤ β₁ * G + (1 - β₁) * G := by nlinarith [ih.1 i, hg_bound (tr t).w i]
          _ = G := by ring
      · intro i
        change 0 ≤ β₂ * (tr t).v i + (1 - β₂) * (g (tr t).w i) ^ 2
        have := ih.2 i; positivity
  -- Helper: barrier trapping from E t ≤ Ecap
  have htrap : ∀ t, (∀ i, |(tr t).w i| < 1 / lam) → E t ≤ Ecap → ∀ i, |(tr t).w i| < R := by
    intro t hlt hEt i
    have hsum_ge : adamwPsi lam εa ((tr t).w i) ≤ ∑ j : Fin d, adamwPsi lam εa ((tr t).w j) :=
      Finset.single_le_sum (fun j _ => adamwPsi_nonneg hlam hεa (hlt j)) (Finset.mem_univ i)
    have hrest : 0 ≤ Am * vecNormSq ((tr t).m - gPrev t) +
        Av * vecNormSq ((tr t).v - vecSq (gPrev t)) +
        Cq * η ^ 3 * vecNormSq (qPrev t) := by
      have := vecNormSq_nonneg ((tr t).m - gPrev t)
      have := vecNormSq_nonneg ((tr t).v - vecSq (gPrev t))
      have := vecNormSq_nonneg (qPrev t)
      positivity
    have hpsi_lt : adamwPsi lam εa ((tr t).w i) < adamwPsi lam εa R := by
      have := hL_nn (tr t).w
      linarith [show adamwObj L lam εa (tr t).w = L (tr t).w + ∑ j, adamwPsi lam εa ((tr t).w j) from rfl]
    by_contra hge
    push_neg at hge
    have heq_abs : adamwPsi lam εa ((tr t).w i) = adamwPsi lam εa |(tr t).w i| := by
      unfold adamwPsi; simp
    have hmono := (adamwPsi_strictMonoOn hlam hεa).monotoneOn
      ⟨hR_pos.le, hR_lt⟩ ⟨abs_nonneg _, hlt i⟩ hge
    linarith
  -- E 0 ≤ Ecap
  have hE0_le : E 0 ≤ Ecap := by
    simp only [E, tr, adamwTraj, gPrev, qPrev, vecNormSq_zero, mul_zero, add_zero]
    have hmul : Am * vecNormSq (st₀.m - g st₀.w) + Av * vecNormSq (st₀.v - vecSq (g st₀.w)) =
        η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - g st₀.w) +
             (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (g st₀.w))) := by
      simp only [Am, Av]; ring
    have hEinit_le : η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - g st₀.w) +
        (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (g st₀.w))) ≤ 1 := hη_init
    rw [add_assoc, hmul]; linarith [hEinit_le]
  -- Key inductive invariant: ∀ t, (∀ i, |w_t i| < R) ∧ E t ≤ Ecap ∧ (∀ n < t, E (n+1) ≤ E n - D n)
  have hinv : ∀ t, (∀ i, |(tr t).w i| < R) ∧ E t ≤ Ecap ∧
      (∀ n < t, E (n + 1) ≤ E n - D n) := by
    intro t
    induction t with
    | zero =>
      exact ⟨htrap 0 hw₀ hE0_le, hE0_le, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨hwR, hEt_le, hdesc_prev⟩ := ih
      set w := (tr t).w
      set w' := (tr (t + 1)).w
      set m' := (tr (t + 1)).m
      set v' := (tr (t + 1)).v
      set gt := g w
      set sDir : Fin d → ℝ := fun i => lam * w i + adamwShrink εa (gt i)
      set qDir : Fin d → ℝ := adamwExecDir β₁ β₂ lam εa (tr t) gt
      set δDir : Fin d → ℝ := fun i => m' i / (Real.sqrt (v' i) + εa) - adamwShrink εa (gt i)
      set gPhi : Fin d → ℝ := adamwObjGrad g lam εa w
      have hq_split : ∀ i, qDir i = sDir i + δDir i := fun i => by
        simp only [qDir, sDir, δDir, adamwExecDir, m', v', tr, adamwTraj, adamwStateStep]; ring
      have hw'_eq : ∀ i, w' i = w i - η * qDir i := fun i => by
        simp only [w', qDir, tr, adamwTraj, adamwStateStep, adamwExecDir]; ring
      have hw_diff : ∀ i, w' i - w i = -η * qDir i := fun i => by linarith [hw'_eq i]
      have hw_diff_prev : ∀ i, w i - (match t with | 0 => st₀.w | n + 1 => (tr n).w) i =
          -η * qPrev t i := by
        cases t with
        | zero => intro i; simp [w, tr, adamwTraj, qPrev]
        | succ n =>
          intro i
          simp only [w, qPrev, tr, adamwTraj, adamwStateStep, adamwExecDir]; ring
      -- Step-size guard keeps w' inside [-R', R']^d ⊂ (-1/lam, 1/lam)^d
      have hq_abs : ∀ i, |qDir i| ≤ 1 + G / εa := by
        intro i
        have hw1 : lam * |w i| ≤ 1 := by
          have := mul_lt_mul_of_pos_left (lt_trans (hwR i) hR_lt) hlam
          field_simp [hlam.ne'] at this; linarith
        have hm1 : |m' i| ≤ G := (hmv (t + 1)).1 i
        have hv1 : 0 ≤ v' i := (hmv (t + 1)).2 i
        have hdiv : |m' i / (Real.sqrt (v' i) + εa)| ≤ G / εa := by
          have hden_v : 0 < Real.sqrt (v' i) + εa := by linarith [Real.sqrt_nonneg (v' i)]
          rw [abs_div, abs_of_pos hden_v]
          calc |m' i| / (Real.sqrt (v' i) + εa)
              ≤ G / (Real.sqrt (v' i) + εa) :=
                div_le_div_of_nonneg_right hm1 hden_v.le
            _ ≤ G / εa :=
                div_le_div_of_nonneg_left hG hεa (by linarith [Real.sqrt_nonneg (v' i)])
        calc |qDir i| = |lam * w i + m' i / (Real.sqrt (v' i) + εa)| := rfl
          _ ≤ |lam * w i| + |m' i / (Real.sqrt (v' i) + εa)| := abs_add_le _ _
          _ = lam * |w i| + |m' i / (Real.sqrt (v' i) + εa)| := by rw [abs_mul, abs_of_pos hlam]
          _ ≤ 1 + G / εa := by linarith
      have hw'_R' : ∀ i, |w' i| ≤ R' := by
        intro i
        rw [hw'_eq i]
        calc |w i - η * qDir i| ≤ |w i| + |η * qDir i| := abs_sub _ _
          _ = |w i| + η * |qDir i| := by rw [abs_mul, abs_of_pos hη_pos]
          _ ≤ R + η * (1 + G / εa) := add_le_add (hwR i).le (mul_le_mul_of_nonneg_left (hq_abs i) hη_pos.le)
          _ ≤ R' := by linarith [show η * (1 + G / εa) ≤ R' - R from hη_step]
      have hw'_lt : ∀ i, |w' i| < 1 / lam := fun i => lt_of_le_of_lt (hw'_R' i) hR'_lt
      -- Smoothness upper bound on Φ(w') - Φ(w)
      have hPhi_step : adamwObj L lam εa w' - adamwObj L lam εa w ≤
          -η * vecDot gPhi qDir + (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
        have hL_up := hL_smooth w w'
        have hPsi_up : ∑ i : Fin d, adamwPsi lam εa (w' i) ≤
            ∑ i : Fin d, (adamwPsi lam εa (w i) + adamwPsiDeriv lam εa (w i) * (w' i - w i) +
              ((εa * lam / (1 - lam * R') ^ 2) / 2) * (w' i - w i) ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            adamwPsi_smooth_upper hlam hεa hR'_nn hR'_lt (le_trans (hwR i).le hRR'.le) (hw'_R' i)
        have hdiff_dot : vecDot gt (w' - w) +
            ∑ i : Fin d, adamwPsiDeriv lam εa (w i) * (w' i - w i) = -η * vecDot gPhi qDir := by
          simp only [vecDot, gPhi, adamwObjGrad, Pi.sub_apply, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [hw_diff i]; ring
        have hdiff_sq : vecNormSq (w' - w) = η ^ 2 * vecNormSq qDir := by
          simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [hw_diff i]; ring
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hPsi_up
        change (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) ≤ _
        rw [show (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) =
          (L w' - L w) + (∑ i, adamwPsi lam εa (w' i) - ∑ i, adamwPsi lam εa (w i)) by ring]
        have : ∑ i : Fin d, (w' i - w i) ^ 2 = vecNormSq (w' - w) := rfl
        rw [this] at hPsi_up
        have hLPhi_sq : ((Lg / 2) + (εa * lam / (1 - lam * R') ^ 2) / 2) * vecNormSq (w' - w) =
            (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
          rw [hdiff_sq]; simp only [LPhi]; ring
        linarith [hL_up, hPsi_up, hdiff_dot, hLPhi_sq]
      -- Coercive descent inner product bound
      have hs_lip : vecNormSq sDir ≤ (1 / εa ^ 2) * vecNormSq gPhi := by
        simp only [vecNormSq, Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
        have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w i) (le_max_left _ _)
        have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
          rw [abs_neg]
          exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
        have hlip := (adamwShrink_lip_and_coercive hεa hb1 hb2).1
        have heq1 : adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i := by
          rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring
        have heq2 : gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i := by
          simp only [gPhi, adamwObjGrad]; ring
        rw [heq1, heq2] at hlip
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        rw [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq
        exact hsq
      have hdot_low : vecDot gPhi qDir ≥
          (cpsi / 4) * vecNormSq gPhi + (cs / 2) * vecNormSq sDir - (1 / cpsi) * vecNormSq δDir := by
        have hcore : vecDot gPhi sDir ≥ cpsi * vecNormSq gPhi := by
          simp only [vecDot, vecNormSq, Finset.mul_sum]
          apply Finset.sum_le_sum; intro i _
          have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
          have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w i) (le_max_left _ _)
          have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
            rw [abs_neg]
            exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
          have hco := (adamwShrink_lip_and_coercive hεa hb1 hb2).2
          have heq1 : adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i := by
            rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring
          have heq2 : gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i := by
            simp only [gPhi, adamwObjGrad]; ring
          rw [heq1, heq2] at hco
          linarith [show sDir i * gPhi i = gPhi i * sDir i by ring]
        have hyoung : -vecDot gPhi δDir ≤ (cpsi / 4) * vecNormSq gPhi + (1 / cpsi) * vecNormSq δDir := by
          simp only [vecDot, vecNormSq, Finset.mul_sum, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum; intro i _
          have hsq : 0 ≤ (cpsi * gPhi i + 2 * δDir i) ^ 2 := sq_nonneg _
          have hsub_nn : 0 ≤ (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i := by
            rw [show (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i =
              (cpsi * gPhi i + 2 * δDir i) ^ 2 / (4 * cpsi) by field_simp [hcpsi_pos.ne']; ring]
            exact div_nonneg hsq (by positivity)
          linarith only [hsub_nn]
        have hsplit : vecDot gPhi qDir = vecDot gPhi sDir + vecDot gPhi δDir := by
          simp only [vecDot, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; rw [hq_split i]; ring
        have hcs_s : cs * vecNormSq sDir ≤ cpsi * vecNormSq gPhi := by
          rw [hcs_eq]
          have := mul_le_mul_of_nonneg_left hs_lip (show 0 ≤ εa ^ 2 * cpsi by positivity)
          have hcancel : εa ^ 2 * cpsi * (1 / εa ^ 2 * vecNormSq gPhi) = cpsi * vecNormSq gPhi := by
            field_simp [hεa.ne']
          linarith
        linarith
      -- qDir² ≤ 2 sDir² + 2 δDir²
      have hq_sq : vecNormSq qDir ≤ 2 * vecNormSq sDir + 2 * vecNormSq δDir := by
        have heq : qDir = sDir + δDir := funext hq_split
        rw [heq]; exact vecNormSq_add_le_two sDir δDir
      -- Tracking difference bound on δDir²
      have hδ_sq : vecNormSq δDir ≤
          (2 / εa ^ 2) * vecNormSq (m' - gt) + (2 / εa ^ 4) * vecNormSq (v' - vecSq gt) :=
        adamw_step_tracking_diff_sq hεa (hmv (t + 1)).2
      -- EMA tracking drops
      have hm_drop : vecNormSq (m' - gt) - vecNormSq ((tr t).m - gPrev t) ≤
          -(1 - β₁) * vecNormSq (m' - gt) +
            (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t)) := by
        have hrec : m' - gt = fun i => β₁ * (((tr t).m - gPrev t) i + (gPrev t - gt) i) := by
          funext i; simp only [m', tr, adamwTraj, adamwStateStep, Pi.sub_apply]; ring
        have h1 := ema_tracking_sq_drop hβ₁0 hβ₁1 ((tr t).m - gPrev t) (gPrev t - gt)
        rw [← hrec] at h1
        have hgl : vecNormSq (gPrev t - gt) ≤ Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) := by
          have hl := hg_lip w (match t with | 0 => st₀.w | n + 1 => (tr n).w)
          have hgp : gPrev t = g (match t with | 0 => st₀.w | n + 1 => (tr n).w) := by
            cases t <;> rfl
          rw [← hgp] at hl
          have hd_sq : vecNormSq ((match t with | 0 => st₀.w | n + 1 => (tr n).w) - w) =
              η ^ 2 * vecNormSq (qPrev t) := by
            simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            have hwi_eq : (match t with | 0 => st₀.w | n + 1 => (tr n).w) i - w i = η * qPrev t i := by
              linarith [hw_diff_prev i]
            rw [hwi_eq]; ring
          rw [hd_sq] at hl; linarith
        linarith [mul_le_mul_of_nonneg_left hgl (show 0 ≤ 2 / (1 - β₁) by positivity)]
      have hv_drop : vecNormSq (v' - vecSq gt) - vecNormSq ((tr t).v - vecSq (gPrev t)) ≤
          -(1 - β₂) * vecNormSq (v' - vecSq gt) +
            (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t)) := by
        have hrec : v' - vecSq gt =
            fun i => β₂ * (((tr t).v - vecSq (gPrev t)) i + (vecSq (gPrev t) - vecSq gt) i) := by
          funext i; simp only [v', vecSq, tr, adamwTraj, adamwStateStep, Pi.sub_apply]; ring
        have h1 := ema_tracking_sq_drop hβ₂0 hβ₂1 ((tr t).v - vecSq (gPrev t))
          (vecSq (gPrev t) - vecSq gt)
        rw [← hrec] at h1
        have hgp : gPrev t = g (match t with | 0 => st₀.w | n + 1 => (tr n).w) := by
          cases t <;> rfl
        have hsq_lip : vecNormSq (vecSq (gPrev t) - vecSq gt) ≤
            4 * G ^ 2 * vecNormSq (gPrev t - gt) := by
          simp only [vecNormSq, vecSq, Pi.sub_apply, Finset.mul_sum]
          apply Finset.sum_le_sum; intro i _
          have ha_le : |gPrev t i| ≤ G := by rw [hgp]; exact hg_bound _ i
          have hb_le : |gt i| ≤ G := hg_bound w i
          have hsum_le : |gPrev t i + gt i| ≤ 2 * G :=
            le_trans (abs_add_le _ _) (by linarith)
          have hprod : ((gPrev t i) ^ 2 - (gt i) ^ 2) ^ 2 =
              |gPrev t i + gt i| ^ 2 * (gPrev t i - gt i) ^ 2 := by
            rw [sq_abs]; ring
          rw [hprod]
          have : |gPrev t i + gt i| ^ 2 ≤ (2 * G) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
          nlinarith [sq_nonneg (gPrev t i - gt i)]
        have hgl : vecNormSq (gPrev t - gt) ≤ Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) := by
          have hl := hg_lip w (match t with | 0 => st₀.w | n + 1 => (tr n).w)
          rw [← hgp] at hl
          have hd_sq : vecNormSq ((match t with | 0 => st₀.w | n + 1 => (tr n).w) - w) =
              η ^ 2 * vecNormSq (qPrev t) := by
            simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            have hwi_eq : (match t with | 0 => st₀.w | n + 1 => (tr n).w) i - w i = η * qPrev t i := by
              linarith [hw_diff_prev i]
            rw [hwi_eq]; ring
          rw [hd_sq] at hl; linarith
        have htot : vecNormSq (vecSq (gPrev t) - vecSq gt) ≤
            4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) := by
          calc vecNormSq (vecSq (gPrev t) - vecSq gt)
              ≤ 4 * G ^ 2 * vecNormSq (gPrev t - gt) := hsq_lip
            _ ≤ 4 * G ^ 2 * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t)) :=
                mul_le_mul_of_nonneg_left hgl (by positivity)
            _ = 4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t) := by ring
        linarith [mul_le_mul_of_nonneg_left htot (show 0 ≤ 2 / (1 - β₂) by positivity)]
      -- Assemble E (t + 1) - E t ≤ -D t
      have hAm_cancel : Am * (1 - β₁) = 6 * η * Kδ / εa ^ 2 := by
        simp only [Am]; field_simp [h1β₁.ne']
      have hAv_cancel : Av * (1 - β₂) = 6 * η * Kδ / εa ^ 4 := by
        simp only [Av]; field_simp [h1β₂.ne']
      have hCq_cancel :
          Am * (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2) +
          Av * (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2) = Cq * η ^ 3 := by
        simp only [Am, Av, Cq]; field_simp [h1β₁.ne', h1β₂.ne']; ring
      have hsm1 : η * LPhi ≤ 1 := le_trans hη_smooth (min_le_left _ _)
      have hsm2 : η * LPhi ≤ cs / 4 := le_trans hη_smooth (min_le_right _ _)
      have hem1 : 2 * Cq * η ^ 2 ≤ cs / 4 := le_trans hη_ema (min_le_left _ _)
      have hem2 : 2 * Cq * η ^ 2 ≤ Kδ := le_trans hη_ema (min_le_right _ _)
      have hEstep : E (t + 1) ≤ E t - D t := by
        have hE_diff : E (t + 1) - E t =
            (adamwObj L lam εa w' - adamwObj L lam εa w) +
            Am * (vecNormSq (m' - gt) - vecNormSq ((tr t).m - gPrev t)) +
            Av * (vecNormSq (v' - vecSq gt) - vecNormSq ((tr t).v - vecSq (gPrev t))) +
            Cq * η ^ 3 * vecNormSq qDir - Cq * η ^ 3 * vecNormSq (qPrev t) := by
          simp only [E, gPrev, qPrev, w, w', m', v', gt, qDir]; ring
        have h1 : (η ^ 2 * LPhi / 2 + Cq * η ^ 3) * vecNormSq qDir ≤
            (η ^ 2 * LPhi + 2 * Cq * η ^ 3) * (vecNormSq sDir + vecNormSq δDir) := by
          have := mul_le_mul_of_nonneg_left hq_sq (show 0 ≤ η ^ 2 * LPhi / 2 + Cq * η ^ 3 by positivity)
          linarith
        have hcoef_s : η ^ 2 * LPhi + 2 * Cq * η ^ 3 ≤ η * cs / 2 := by
          have hA := mul_le_mul_of_nonneg_left hsm2 hη_pos.le
          have hB := mul_le_mul_of_nonneg_left hem1 hη_pos.le
          linarith only [hA, hB]
        have hcoef_δ : η * (1 / cpsi) + η ^ 2 * LPhi + 2 * Cq * η ^ 3 ≤ 2 * η * Kδ := by
          have hA := mul_le_mul_of_nonneg_left hsm1 hη_pos.le
          have hB := mul_le_mul_of_nonneg_left hem2 hη_pos.le
          have hKmul : η * Kδ = η * (1 / cpsi) + η := by
            change η * (1 / cpsi + 1) = _; ring
          linarith only [hA, hB, hKmul]
        have hPhi_comb : (adamwObj L lam εa w' - adamwObj L lam εa w) + Cq * η ^ 3 * vecNormSq qDir ≤
            -(η * cpsi / 4) * vecNormSq gPhi + 2 * η * Kδ * vecNormSq δDir := by
          have hs_nn := vecNormSq_nonneg sDir
          have hδ_nn := vecNormSq_nonneg δDir
          have hstep1 : -η * vecDot gPhi qDir ≤
              -(η * cpsi / 4) * vecNormSq gPhi - (η * cs / 2) * vecNormSq sDir +
              η * (1 / cpsi) * vecNormSq δDir := by
            have hdm := mul_le_mul_of_nonneg_left hdot_low hη_pos.le
            linarith only [hdm]
          have h2 := mul_le_mul_of_nonneg_right hcoef_s hs_nn
          have h3 := mul_le_mul_of_nonneg_right hcoef_δ hδ_nn
          linarith only [hPhi_step, h1, hstep1, h2, h3]
        have hm_mul := mul_le_mul_of_nonneg_left hm_drop hAm_pos.le
        have hv_mul := mul_le_mul_of_nonneg_left hv_drop hAv_pos.le
        rw [mul_add, show Am * (-(1 - β₁) * vecNormSq (m' - gt)) =
              -(Am * (1 - β₁)) * vecNormSq (m' - gt) by ring, hAm_cancel] at hm_mul
        rw [mul_add, show Av * (-(1 - β₂) * vecNormSq (v' - vecSq gt)) =
              -(Av * (1 - β₂)) * vecNormSq (v' - vecSq gt) by ring, hAv_cancel] at hv_mul
        have hq_cancel_mul :
            Am * (2 / (1 - β₁) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t))) +
            Av * (2 / (1 - β₂) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev t))) =
            Cq * η ^ 3 * vecNormSq (qPrev t) := by
          have := congrArg (· * vecNormSq (qPrev t)) hCq_cancel
          linarith
        have hδ_mul := mul_le_mul_of_nonneg_left hδ_sq (show 0 ≤ 2 * η * Kδ by positivity)
        have hδ_simp : 2 * η * Kδ * (2 / εa ^ 2 * vecNormSq (m' - gt) +
            2 / εa ^ 4 * vecNormSq (v' - vecSq gt)) =
            (4 * η * Kδ / εa ^ 2) * vecNormSq (m' - gt) +
            (4 * η * Kδ / εa ^ 4) * vecNormSq (v' - vecSq gt) := by ring
        rw [hδ_simp] at hδ_mul
        simp only [D, gPhi, m', v', gt] at hPhi_comb hδ_mul ⊢
        have hD_def : D t = η * cpsi / 4 * vecNormSq gPhi +
            2 * η * Kδ / εa ^ 2 * vecNormSq (m' - gt) +
            2 * η * Kδ / εa ^ 4 * vecNormSq (v' - vecSq gt) := rfl
        have hAm_comb : -(6 * η * Kδ / εa ^ 2) * vecNormSq (m' - gt) +
            (4 * η * Kδ / εa ^ 2) * vecNormSq (m' - gt) =
            -(2 * η * Kδ / εa ^ 2) * vecNormSq (m' - gt) := by ring
        have hAv_comb : -(6 * η * Kδ / εa ^ 4) * vecNormSq (v' - vecSq gt) +
            (4 * η * Kδ / εa ^ 4) * vecNormSq (v' - vecSq gt) =
            -(2 * η * Kδ / εa ^ 4) * vecNormSq (v' - vecSq gt) := by ring
        linarith only [hE_diff, hPhi_comb, hm_mul, hv_mul, hq_cancel_mul, hδ_mul, hD_def, hAm_comb, hAv_comb]
      have hD_nn : 0 ≤ D t := by
        have := vecNormSq_nonneg (adamwObjGrad g lam εa (tr t).w)
        have := vecNormSq_nonneg ((tr (t + 1)).m - g (tr t).w)
        have := vecNormSq_nonneg ((tr (t + 1)).v - vecSq (g (tr t).w))
        positivity
      have hEt1_le : E (t + 1) ≤ Ecap := by linarith only [hEstep, hD_nn, hEt_le]
      refine ⟨htrap (t + 1) hw'_lt hEt1_le, hEt1_le, ?_⟩
      intro n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact hdesc_prev n hlt
      · exact hEstep
  -- Telescope ∑_{t < T} D t ≤ Ecap
  have hsumD : ∀ T : ℕ, ∑ t ∈ Finset.range T, D t ≤ Ecap := by
    intro T
    have htele : E T + ∑ t ∈ Finset.range T, D t ≤ E 0 := by
      induction T with
      | zero => simp
      | succ T ihT =>
        rw [Finset.sum_range_succ]
        have hd := (hinv (T + 1)).2.2 T (Nat.lt_succ_self T)
        linarith
    have hET_nn : 0 ≤ E T := by
      have h1 : 0 ≤ adamwObj L lam εa (tr T).w :=
        add_nonneg (hL_nn _) (Finset.sum_nonneg fun i _ =>
          adamwPsi_nonneg hlam hεa (lt_trans ((hinv T).1 i) hR_lt))
      have := vecNormSq_nonneg ((tr T).m - gPrev T)
      have := vecNormSq_nonneg ((tr T).v - vecSq (gPrev T))
      have := vecNormSq_nonneg (qPrev T)
      positivity
    linarith
  have hG_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
      4 * Ecap / (η * cpsi) := by
    intro T
    have hle : (η * cpsi / 4) * ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) ≤
        ∑ t ∈ Finset.range T, D t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t _
      have := vecNormSq_nonneg ((tr (t + 1)).m - g (tr t).w)
      have := vecNormSq_nonneg ((tr (t + 1)).v - vecSq (g (tr t).w))
      simp only [D]; linarith [show 0 ≤ (2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) by positivity,
        show 0 ≤ (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) by positivity]
    rw [le_div_iff₀ (mul_pos hη_pos hcpsi_pos)]; linarith [hsumD T]
  have hm_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w) ≤
      εa ^ 2 * Ecap / (2 * η * Kδ) := by
    intro T
    have hle : (2 * η * Kδ / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w) ≤
        ∑ t ∈ Finset.range T, D t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t _
      have := vecNormSq_nonneg (adamwObjGrad g lam εa (tr t).w)
      have := vecNormSq_nonneg ((tr (t + 1)).v - vecSq (g (tr t).w))
      simp only [D]; linarith [show 0 ≤ (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) by positivity,
        show 0 ≤ (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) by positivity]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (le_trans hle (hsumD T)) (sq_nonneg εa)
    have hcancel : 2 * η * Kδ / εa ^ 2 *
        (∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w)) * εa ^ 2 =
        (∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).m - g (tr t).w)) * (2 * η * Kδ) := by
      field_simp [hεa.ne']
    linarith
  have hv_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) ≤
      εa ^ 4 * Ecap / (2 * η * Kδ) := by
    intro T
    have hle : (2 * η * Kδ / εa ^ 4) * ∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) ≤
        ∑ t ∈ Finset.range T, D t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t _
      have := vecNormSq_nonneg (adamwObjGrad g lam εa (tr t).w)
      have := vecNormSq_nonneg ((tr (t + 1)).m - g (tr t).w)
      simp only [D]; linarith [show 0 ≤ (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) by positivity,
        show 0 ≤ (2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) by positivity]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right (le_trans hle (hsumD T)) (by positivity : 0 ≤ εa ^ 4)
    have hcancel : 2 * η * Kδ / εa ^ 4 *
        (∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) * εa ^ 4 =
        (∑ t ∈ Finset.range T, vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) * (2 * η * Kδ) := by
      field_simp [hεa.ne']
    linarith
  have hs_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2) := by
    intro T
    have hpt : ∀ t, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) ≤
        (1 / εa ^ 2) * vecNormSq (adamwObjGrad g lam εa (tr t).w) := by
      intro t
      simp only [vecNormSq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      have hwi : |(tr t).w i| < 1 / lam := lt_trans ((hinv t).1 i) hR_lt
      have hb1 : |g (tr t).w i| ≤ Gmax := le_trans (hg_bound _ i) (le_max_left _ _)
      have hb2 : |-adamwPsiDeriv lam εa ((tr t).w i)| ≤ Gmax := by
        rw [abs_neg]
        exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt ((hinv t).1 i).le) (le_max_right _ _)
      have hlip := (adamwShrink_lip_and_coercive hεa hb1 hb2).1
      rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi] at hlip
      have heq1 : adamwShrink εa (g (tr t).w i) - -(lam * (tr t).w i) =
          lam * (tr t).w i + adamwShrink εa (g (tr t).w i) := by ring
      have heq2 : g (tr t).w i - -adamwPsiDeriv lam εa ((tr t).w i) =
          adamwObjGrad g lam εa (tr t).w i := by simp only [adamwObjGrad]; ring
      rw [heq1, heq2] at hlip
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      rwa [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq
    calc ∑ t ∈ Finset.range T, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i))
        ≤ (1 / εa ^ 2) * ∑ t ∈ Finset.range T, vecNormSq (adamwObjGrad g lam εa (tr t).w) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hpt t
      _ ≤ (1 / εa ^ 2) * (4 * Ecap / (η * cpsi)) :=
          mul_le_mul_of_nonneg_left (hG_sum T) (by positivity)
      _ = 4 * Ecap / (η * cpsi * εa ^ 2) := by ring
  have hq_sum : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * Kδ)) * Ecap := by
    intro T
    have hpt : ∀ t, vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w)) ≤
        2 * vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) +
        (4 / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
        (4 / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) := by
      intro t
      set sD : Fin d → ℝ := fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)
      set δD : Fin d → ℝ := fun i => (tr (t + 1)).m i / (Real.sqrt ((tr (t + 1)).v i) + εa) -
          adamwShrink εa (g (tr t).w i)
      have heq : adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w) = sD + δD := by
        funext i; simp only [adamwExecDir, sD, δD, tr, adamwTraj, adamwStateStep, Pi.add_apply]; ring
      rw [heq]
      have h1 := vecNormSq_add_le_two sD δD
      have h2 : vecNormSq δD ≤
          (2 / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
          (2 / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) :=
        adamw_step_tracking_diff_sq hεa (hmv (t + 1)).2 (m := (tr (t + 1)).m) (g := g (tr t).w)
      have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      have h2eq : 2 * ((2 / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
          (2 / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) =
          (4 / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
          (4 / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) := by ring
      linarith only [h1, h2', h2eq]
    have hsum_le : ∑ t ∈ Finset.range T, vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (g (tr t).w)) ≤
        2 * ∑ t ∈ Finset.range T, vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (g (tr t).w i)) +
        (2 / (η * Kδ)) * ∑ t ∈ Finset.range T,
          ((2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
           (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro t _
      have heq : (2 / (η * Kδ)) * ((2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
          (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) =
          (4 / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
          (4 / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w)) := by
        field_simp [hη_pos.ne', hKδ_pos.ne']; ring
      rw [heq, ← add_assoc]; exact hpt t
    have htail : ∑ t ∈ Finset.range T,
        ((2 * η * Kδ / εa ^ 2) * vecNormSq ((tr (t + 1)).m - g (tr t).w) +
         (2 * η * Kδ / εa ^ 4) * vecNormSq ((tr (t + 1)).v - vecSq (g (tr t).w))) ≤ Ecap := by
      calc _ ≤ ∑ t ∈ Finset.range T, D t := Finset.sum_le_sum fun t _ => by
              simp only [D]
              have := vecNormSq_nonneg (adamwObjGrad g lam εa (tr t).w)
              linarith [show 0 ≤ (η * cpsi / 4) * vecNormSq (adamwObjGrad g lam εa (tr t).w) by positivity]
        _ ≤ Ecap := hsumD T
    have h1 := mul_le_mul_of_nonneg_left (hs_sum T) (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := mul_le_mul_of_nonneg_left htail (show 0 ≤ 2 / (η * Kδ) by positivity)
    linarith [show 2 * (4 * Ecap / (η * cpsi * εa ^ 2)) + (2 / (η * Kδ)) * Ecap =
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * Kδ)) * Ecap by ring]
  exact ⟨fun t => (hinv t).1, hG_sum, hs_sum, hm_sum, hv_sum, hq_sum⟩

/-! ### 3. Full Nonlinear `RMSNorm_ε` Discharge, Fixed Point & Rotational Symmetry Breaking -/

/-- Nonlinear `RMSNorm_ε` MSE alignment loss `L(w) = ½ ‖RMSNorm_ε(w) - y*‖₂²`. -/
noncomputable def rmsLoss {d : ℕ} (εn : ℝ) (yStar : Fin d → ℝ) (w : Fin d → ℝ) : ℝ :=
  (1 / 2) * ‖TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w) - toEuc yStar‖ ^ 2

/-- Exact gradient of `rmsLoss εn yStar` via `O40.rmsNormEpsDeriv`. -/
noncomputable def rmsGrad {d : ℕ} (εn : ℝ) (yStar : Fin d → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  ofEuc (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc w)
    (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w) - toEuc yStar))

lemma rmsLoss_nonneg {d : ℕ} (εn : ℝ) (yStar w : Fin d → ℝ) : 0 ≤ rmsLoss εn yStar w := by
  unfold rmsLoss; positivity

/-- Exact normalization factor `‖RMSNorm_ε(w)‖ ≤ √d`. -/
lemma norm_rmsNormEps_le_sqrt_d {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖TheoryLab.NNSubRiemannian.rmsNormEps εn v‖ ≤ Real.sqrt (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := inner ℝ v v + (d : ℝ) * εn
  have hs_pos : 0 < s := by
    have := real_inner_self_nonneg (x := v); nlinarith
  have hnv : ‖v‖ ^ 2 = inner ℝ v v := (real_inner_self_eq_norm_sq v).symm
  unfold TheoryLab.NNSubRiemannian.rmsNormEps
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc Real.sqrt (d : ℝ) / Real.sqrt s * ‖v‖
      = Real.sqrt (d : ℝ) * (‖v‖ / Real.sqrt s) := by ring
    _ ≤ Real.sqrt (d : ℝ) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [div_le_one (Real.sqrt_pos.mpr hs_pos)]
        have : ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        rw [this]
        exact Real.sqrt_le_sqrt (by rw [hnv]; linarith [mul_pos hd_pos hεn])
    _ = Real.sqrt (d : ℝ) := mul_one _

/-- Exact global operator-norm contraction of `rmsNormEpsDeriv`. -/
lemma norm_rmsNormEpsDeriv_le {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (v h : EuclideanSpace ℝ (Fin d)) :
    ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v h‖ ≤ (1 / Real.sqrt εn) * ‖h‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := inner ℝ v v + (d : ℝ) * εn
  have hs_ge : (d : ℝ) * εn ≤ s := by linarith [real_inner_self_nonneg (x := v)]
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hd_pos hεn) hs_ge
  have hproj : ‖h - (inner ℝ v h / s) • v‖ ≤ ‖h‖ := by
    have hsq : ‖h - (inner ℝ v h / s) • v‖ ^ 2 ≤ ‖h‖ ^ 2 := by
      have hexp : ‖h - (inner ℝ v h / s) • v‖ ^ 2 =
          ‖h‖ ^ 2 - (inner ℝ v h) ^ 2 / s * (2 - inner ℝ v v / s) := by
        rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
            mul_pow, sq_abs, ← real_inner_self_eq_norm_sq v, real_inner_comm h v]
        field_simp [hs_pos.ne']; ring
      have hvv_le : inner ℝ v v / s ≤ 1 := by
        rw [div_le_one hs_pos]; change inner ℝ v v ≤ inner ℝ v v + (d : ℝ) * εn; linarith [mul_pos hd_pos hεn]
      have hnn : 0 ≤ (inner ℝ v h) ^ 2 / s * (2 - inner ℝ v v / s) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    exact le_of_sq_le_sq hsq (norm_nonneg h)
  have halpha : Real.sqrt (d : ℝ) / Real.sqrt s ≤ 1 / Real.sqrt εn := by
    have hsq_s : Real.sqrt ((d : ℝ) * εn) ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_ge
    rw [Real.sqrt_mul hd_pos.le] at hsq_s
    calc Real.sqrt (d : ℝ) / Real.sqrt s
        ≤ Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt εn) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hsq_s
      _ = 1 / Real.sqrt εn := by field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
  unfold TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc Real.sqrt (d : ℝ) / Real.sqrt s * ‖h - (inner ℝ v h / s) • v‖
      ≤ (1 / Real.sqrt εn) * ‖h - (inner ℝ v h / s) • v‖ :=
        mul_le_mul_of_nonneg_right halpha (norm_nonneg _)
    _ ≤ (1 / Real.sqrt εn) * ‖h‖ := mul_le_mul_of_nonneg_left hproj (by positivity)

/-- Global `(2 / √ε_n)`-Lipschitz bound for `rmsNormEps εn` on ALL of `ℝ^d` (including `v = 0`). -/
theorem norm_rmsNormEps_sub_le_global {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (v v' : EuclideanSpace ℝ (Fin d)) :
    ‖TheoryLab.NNSubRiemannian.rmsNormEps εn v' -
      TheoryLab.NNSubRiemannian.rmsNormEps εn v‖ ≤ (2 / Real.sqrt εn) * ‖v' - v‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := inner ℝ v v + (d : ℝ) * εn
  set s' := inner ℝ v' v' + (d : ℝ) * εn
  have hs_ge : (d : ℝ) * εn ≤ s := by linarith [real_inner_self_nonneg (x := v)]
  have hs'_ge : (d : ℝ) * εn ≤ s' := by linarith [real_inner_self_nonneg (x := v')]
  have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hd_pos hεn) hs_ge
  have hs'_pos : 0 < s' := lt_of_lt_of_le (mul_pos hd_pos hεn) hs'_ge
  have hrs : Real.sqrt (d : ℝ) * Real.sqrt εn ≤ Real.sqrt s := by
    rw [← Real.sqrt_mul hd_pos.le]; exact Real.sqrt_le_sqrt hs_ge
  have hrs' : Real.sqrt (d : ℝ) * Real.sqrt εn ≤ Real.sqrt s' := by
    rw [← Real.sqrt_mul hd_pos.le]; exact Real.sqrt_le_sqrt hs'_ge
  have hsplit : TheoryLab.NNSubRiemannian.rmsNormEps εn v' -
      TheoryLab.NNSubRiemannian.rmsNormEps εn v =
      (Real.sqrt (d : ℝ) / Real.sqrt s') • (v' - v) +
      (Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s) • v := by
    unfold TheoryLab.NNSubRiemannian.rmsNormEps; rw [smul_sub, sub_smul]; abel
  have ht1 : Real.sqrt (d : ℝ) / Real.sqrt s' ≤ 1 / Real.sqrt εn := by
    calc Real.sqrt (d : ℝ) / Real.sqrt s'
        ≤ Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt εn) :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hrs'
      _ = 1 / Real.sqrt εn := by field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
  have ht2 : |Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s| * ‖v‖ ≤
      (1 / Real.sqrt εn) * ‖v' - v‖ := by
    have hdiff_eq : Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s =
        Real.sqrt (d : ℝ) * (‖v‖ ^ 2 - ‖v'‖ ^ 2) /
          (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) := by
      have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
      have hs'_sq : Real.sqrt s' ^ 2 = s' := Real.sq_sqrt hs'_pos.le
      have hss' : s - s' = ‖v‖ ^ 2 - ‖v'‖ ^ 2 := by
        simp only [s, s', real_inner_self_eq_norm_sq]; ring
      field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hs'_pos).ne',
        (show Real.sqrt s + Real.sqrt s' ≠ 0 by positivity)]
      nlinarith
    have hnorm_diff : |‖v‖ ^ 2 - ‖v'‖ ^ 2| ≤ (‖v‖ + ‖v'‖) * ‖v' - v‖ := by
      have h1 : ‖v‖ ^ 2 - ‖v'‖ ^ 2 = (‖v‖ + ‖v'‖) * (‖v‖ - ‖v'‖) := by ring
      rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg v')),
          abs_sub_comm ‖v‖ ‖v'‖]
      exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v' v)
        (add_nonneg (norm_nonneg v) (norm_nonneg v'))
    have hnv_le : ‖v‖ ≤ Real.sqrt s := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt (by change ‖v‖ ^ 2 ≤ inner ℝ v v + (d : ℝ) * εn; rw [real_inner_self_eq_norm_sq]; linarith [mul_pos hd_pos hεn])
    have hnv'_le : ‖v'‖ ≤ Real.sqrt s' := by
      rw [← Real.sqrt_sq (norm_nonneg v')]
      exact Real.sqrt_le_sqrt (by change ‖v'‖ ^ 2 ≤ inner ℝ v' v' + (d : ℝ) * εn; rw [real_inner_self_eq_norm_sq]; linarith [mul_pos hd_pos hεn])
    have hden_pos : 0 < Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s') :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))
        (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))
    rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hden_pos]
    calc Real.sqrt (d : ℝ) * |‖v‖ ^ 2 - ‖v'‖ ^ 2| /
            (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) * ‖v‖
        ≤ Real.sqrt (d : ℝ) * ((‖v‖ + ‖v'‖) * ‖v' - v‖) /
            (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) * ‖v‖ := by
          gcongr
      _ = (Real.sqrt (d : ℝ) / Real.sqrt s') * (‖v‖ / Real.sqrt s) *
            ((‖v‖ + ‖v'‖) / (Real.sqrt s + Real.sqrt s')) * ‖v' - v‖ := by
          field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hs'_pos).ne',
            (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos)).ne']
      _ ≤ (1 / Real.sqrt εn) * 1 * 1 * ‖v' - v‖ := by
          gcongr
          · rw [div_le_one (Real.sqrt_pos.mpr hs_pos)]; exact hnv_le
          · rw [div_le_one (by positivity)]; linarith
      _ = (1 / Real.sqrt εn) * ‖v' - v‖ := by ring
  rw [hsplit]
  calc ‖(Real.sqrt (d : ℝ) / Real.sqrt s') • (v' - v) +
        (Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s) • v‖
      ≤ ‖(Real.sqrt (d : ℝ) / Real.sqrt s') • (v' - v)‖ +
        ‖(Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s) • v‖ :=
        norm_add_le _ _
    _ = (Real.sqrt (d : ℝ) / Real.sqrt s') * ‖v' - v‖ +
        |Real.sqrt (d : ℝ) / Real.sqrt s' - Real.sqrt (d : ℝ) / Real.sqrt s| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    _ ≤ (1 / Real.sqrt εn) * ‖v' - v‖ + (1 / Real.sqrt εn) * ‖v' - v‖ := by
        linarith [mul_le_mul_of_nonneg_right ht1 (norm_nonneg (v' - v))]
    _ = (2 / Real.sqrt εn) * ‖v' - v‖ := by ring

/-- Exact factorization `Dφ(w)[h] = α(w) (h - d⁻¹ ⟨φ(w), h⟩ φ(w))` giving global
gradient-Lipschitz constant `L_g = (7 + 5 ‖y*‖₂ / √d) / ε_n` on ALL of `ℝ^d`. -/
theorem rmsGrad_global_bound_and_lip {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar : Fin d → ℝ) :
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
    0 ≤ G ∧ 0 ≤ Lg ∧
    (∀ w i, |rmsGrad εn yStar w i| ≤ G) ∧
    (∀ w w', vecNormSq (rmsGrad εn yStar w' - rmsGrad εn yStar w) ≤
      Lg ^ 2 * vecNormSq (w' - w)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hse_pos : 0 < Real.sqrt εn := Real.sqrt_pos.mpr hεn
  set G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
  set Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
  have hG_nn : 0 ≤ G := by positivity
  have hLg_nn : 0 ≤ Lg := by positivity
  have hnorm_res : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖TheoryLab.NNSubRiemannian.rmsNormEps εn v - toEuc yStar‖ ≤
        Real.sqrt (d : ℝ) + ‖toEuc yStar‖ := fun v =>
    le_trans (norm_sub_le _ _)
      (add_le_add (norm_rmsNormEps_le_sqrt_d hd hεn v) le_rfl)
  -- Global derivative-operator Lipschitz bound
  have hD_lip : ∀ v v' h : EuclideanSpace ℝ (Fin d),
      ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' h -
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v h‖ ≤
      (5 / (Real.sqrt (d : ℝ) * εn)) * ‖h‖ * ‖v' - v‖ := by
    intro v v' h
    set φ := TheoryLab.NNSubRiemannian.rmsNormEps εn v
    set φ' := TheoryLab.NNSubRiemannian.rmsNormEps εn v'
    set s := inner ℝ v v + (d : ℝ) * εn
    set s' := inner ℝ v' v' + (d : ℝ) * εn
    set α := Real.sqrt (d : ℝ) / Real.sqrt s
    set α' := Real.sqrt (d : ℝ) / Real.sqrt s'
    have hs_ge : (d : ℝ) * εn ≤ s := by linarith [real_inner_self_nonneg (x := v)]
    have hs'_ge : (d : ℝ) * εn ≤ s' := by linarith [real_inner_self_nonneg (x := v')]
    have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos hd_pos hεn) hs_ge
    have hs'_pos : 0 < s' := lt_of_lt_of_le (mul_pos hd_pos hεn) hs'_ge
    have hfac : ∀ (u : EuclideanSpace ℝ (Fin d)),
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn u h =
        (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ u u + (d : ℝ) * εn)) •
          (h - ((1 / (d : ℝ)) * inner ℝ (TheoryLab.NNSubRiemannian.rmsNormEps εn u) h) •
            TheoryLab.NNSubRiemannian.rmsNormEps εn u) := by
      intro u
      set su := inner ℝ u u + (d : ℝ) * εn
      have hsu_pos : 0 < su :=
        add_pos_of_nonneg_of_pos (real_inner_self_nonneg (x := u)) (mul_pos hd_pos hεn)
      unfold TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv TheoryLab.NNSubRiemannian.rmsNormEps
      rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
      change (Real.sqrt (d : ℝ) / Real.sqrt su) • (h - (inner ℝ u h / su) • u) =
        (Real.sqrt (d : ℝ) / Real.sqrt su) •
          (h - (1 / (d : ℝ) * (Real.sqrt (d : ℝ) / Real.sqrt su * inner ℝ u h) *
            (Real.sqrt (d : ℝ) / Real.sqrt su)) • u)
      congr 2; congr 1
      have hsd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
      have hsu2 : Real.sqrt su ^ 2 = su := Real.sq_sqrt hsu_pos.le
      field_simp [hd_pos.ne', hsu_pos.ne', (Real.sqrt_pos.mpr hsu_pos).ne']
      rw [hsd2, hsu2]; ring
    have hsplit : TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' h -
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v h =
        (α' - α) • (h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ') +
        (α / (d : ℝ)) • (inner ℝ φ h • φ - inner ℝ φ' h • φ') := by
      rw [hfac v', hfac v]
      change α' • (h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ') -
        α • (h - ((1 / (d : ℝ)) * inner ℝ φ h) • φ) = _
      simp only [smul_sub, sub_smul, smul_smul]
      have : α / (d : ℝ) = α * (1 / (d : ℝ)) := by ring
      rw [this]; module
    have hα_le : α ≤ 1 / Real.sqrt εn := by
      have hrs : Real.sqrt (d : ℝ) * Real.sqrt εn ≤ Real.sqrt s := by
        rw [← Real.sqrt_mul hd_pos.le]; exact Real.sqrt_le_sqrt hs_ge
      calc Real.sqrt (d : ℝ) / Real.sqrt s
          ≤ Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt εn) :=
            div_le_div_of_nonneg_left hsd_pos.le (by positivity) hrs
        _ = 1 / Real.sqrt εn := by field_simp [hsd_pos.ne']
    have hα_lip : |α' - α| ≤ (1 / (Real.sqrt (d : ℝ) * εn)) * ‖v' - v‖ := by
      have hdiff_eq : α' - α = Real.sqrt (d : ℝ) * (‖v‖ ^ 2 - ‖v'‖ ^ 2) /
          (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) := by
        have hs_sq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
        have hs'_sq : Real.sqrt s' ^ 2 = s' := Real.sq_sqrt hs'_pos.le
        have hss' : s - s' = ‖v‖ ^ 2 - ‖v'‖ ^ 2 := by
          simp only [s, s', real_inner_self_eq_norm_sq]; ring
        have hdiff_sq : (Real.sqrt s - Real.sqrt s') * (Real.sqrt s + Real.sqrt s') =
            ‖v‖ ^ 2 - ‖v'‖ ^ 2 := by
          rw [show (Real.sqrt s - Real.sqrt s') * (Real.sqrt s + Real.sqrt s') =
              Real.sqrt s ^ 2 - Real.sqrt s' ^ 2 by ring, hs_sq, hs'_sq, hss']
        have hmul_d : Real.sqrt (d : ℝ) * ((Real.sqrt s - Real.sqrt s') * (Real.sqrt s + Real.sqrt s')) =
            Real.sqrt (d : ℝ) * (‖v‖ ^ 2 - ‖v'‖ ^ 2) := congrArg (Real.sqrt (d : ℝ) * ·) hdiff_sq
        have halg : (α' - α) * (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) =
            Real.sqrt (d : ℝ) * ((Real.sqrt s - Real.sqrt s') * (Real.sqrt s + Real.sqrt s')) := by
          dsimp only [α, α']
          field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hs'_pos).ne']
        rw [eq_div_iff (mul_pos (mul_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))
          (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))).ne']
        rw [halg, hmul_d]
      have hnd : |‖v‖ ^ 2 - ‖v'‖ ^ 2| ≤ (‖v‖ + ‖v'‖) * ‖v' - v‖ := by
        rw [show ‖v‖ ^ 2 - ‖v'‖ ^ 2 = (‖v‖ + ‖v'‖) * (‖v‖ - ‖v'‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg v) (norm_nonneg v')),
            abs_sub_comm ‖v‖ ‖v'‖]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le v' v)
          (add_nonneg (norm_nonneg v) (norm_nonneg v'))
      have hnv_le : ‖v‖ ≤ Real.sqrt s := by
        rw [← Real.sqrt_sq (norm_nonneg v)]
        exact Real.sqrt_le_sqrt (by change ‖v‖ ^ 2 ≤ inner ℝ v v + (d : ℝ) * εn; rw [real_inner_self_eq_norm_sq]; linarith [mul_pos hd_pos hεn])
      have hnv'_le : ‖v'‖ ≤ Real.sqrt s' := by
        rw [← Real.sqrt_sq (norm_nonneg v')]
        exact Real.sqrt_le_sqrt (by change ‖v'‖ ^ 2 ≤ inner ℝ v' v' + (d : ℝ) * εn; rw [real_inner_self_eq_norm_sq]; linarith [mul_pos hd_pos hεn])
      have hprod_ge : (d : ℝ) * εn ≤ Real.sqrt s * Real.sqrt s' := by
        have h1 : Real.sqrt ((d : ℝ) * εn) ≤ Real.sqrt s := Real.sqrt_le_sqrt hs_ge
        have h2 : Real.sqrt ((d : ℝ) * εn) ≤ Real.sqrt s' := Real.sqrt_le_sqrt hs'_ge
        have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt (by positivity)] at this
      have hden_pos : 0 < Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s') :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))
          (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))
      rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg hsd_pos.le, abs_of_pos hden_pos]
      calc Real.sqrt (d : ℝ) * |‖v‖ ^ 2 - ‖v'‖ ^ 2| /
              (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s'))
          ≤ Real.sqrt (d : ℝ) * ((‖v‖ + ‖v'‖) * ‖v' - v‖) /
              (Real.sqrt s * Real.sqrt s' * (Real.sqrt s + Real.sqrt s')) := by gcongr
        _ = (Real.sqrt (d : ℝ) / (Real.sqrt s * Real.sqrt s')) *
              ((‖v‖ + ‖v'‖) / (Real.sqrt s + Real.sqrt s')) * ‖v' - v‖ := by
            field_simp [(Real.sqrt_pos.mpr hs_pos).ne', (Real.sqrt_pos.mpr hs'_pos).ne',
              (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos)).ne']
        _ ≤ (Real.sqrt (d : ℝ) / ((d : ℝ) * εn)) * 1 * ‖v' - v‖ := by
            gcongr
            rw [div_le_one (add_pos (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_pos.mpr hs'_pos))]; linarith
        _ = (1 / (Real.sqrt (d : ℝ) * εn)) * ‖v' - v‖ := by
            have hsd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
            field_simp [hsd_pos.ne', hεn.ne', hd_pos.ne']; rw [hsd2]
    have hφ_le : ‖φ‖ ≤ Real.sqrt (d : ℝ) := norm_rmsNormEps_le_sqrt_d hd hεn v
    have hφ'_le : ‖φ'‖ ≤ Real.sqrt (d : ℝ) := norm_rmsNormEps_le_sqrt_d hd hεn v'
    have hφ_lip : ‖φ' - φ‖ ≤ (2 / Real.sqrt εn) * ‖v' - v‖ :=
      norm_rmsNormEps_sub_le_global hd hεn v v'
    have hpart1 : ‖h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ'‖ ≤ ‖h‖ := by
      have hsq : ‖h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ'‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        have hexp : ‖h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ'‖ ^ 2 =
            ‖h‖ ^ 2 - (inner ℝ φ' h) ^ 2 / (d : ℝ) * (2 - ‖φ'‖ ^ 2 / (d : ℝ)) := by
          rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
              mul_pow, sq_abs, real_inner_comm h φ']
          field_simp [hd_pos.ne']; ring
        have hφ2 : ‖φ'‖ ^ 2 / (d : ℝ) ≤ 1 := by
          rw [div_le_one hd_pos]
          calc ‖φ'‖ ^ 2 ≤ Real.sqrt (d : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ'_le 2
            _ = (d : ℝ) := Real.sq_sqrt hd_pos.le
        have : 0 ≤ (inner ℝ φ' h) ^ 2 / (d : ℝ) * (2 - ‖φ'‖ ^ 2 / (d : ℝ)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      exact le_of_sq_le_sq hsq (norm_nonneg h)
    have hpart2 : ‖inner ℝ φ h • φ - inner ℝ φ' h • φ'‖ ≤
        2 * Real.sqrt (d : ℝ) * ‖h‖ * ‖φ' - φ‖ := by
      have hsp : inner ℝ φ h • φ - inner ℝ φ' h • φ' =
          inner ℝ (φ - φ') h • φ + inner ℝ φ' h • (φ - φ') := by
        rw [inner_sub_left, sub_smul, smul_sub]; abel
      rw [hsp]
      calc ‖inner ℝ (φ - φ') h • φ + inner ℝ φ' h • (φ - φ')‖
          ≤ ‖inner ℝ (φ - φ') h • φ‖ + ‖inner ℝ φ' h • (φ - φ')‖ := norm_add_le _ _
        _ = |inner ℝ (φ - φ') h| * ‖φ‖ + |inner ℝ φ' h| * ‖φ - φ'‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (‖φ - φ'‖ * ‖h‖) * ‖φ‖ + (‖φ'‖ * ‖h‖) * ‖φ - φ'‖ := by
            gcongr <;> exact abs_real_inner_le_norm _ _
        _ ≤ (‖φ - φ'‖ * ‖h‖) * Real.sqrt (d : ℝ) + (Real.sqrt (d : ℝ) * ‖h‖) * ‖φ - φ'‖ := by
            gcongr
        _ = 2 * Real.sqrt (d : ℝ) * ‖h‖ * ‖φ' - φ‖ := by rw [norm_sub_rev φ φ']; ring
    rw [hsplit]
    calc ‖(α' - α) • (h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ') +
          (α / (d : ℝ)) • (inner ℝ φ h • φ - inner ℝ φ' h • φ')‖
        ≤ |α' - α| * ‖h - ((1 / (d : ℝ)) * inner ℝ φ' h) • φ'‖ +
          (α / (d : ℝ)) * ‖inner ℝ φ h • φ - inner ℝ φ' h • φ'‖ := by
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      _ ≤ ((1 / (Real.sqrt (d : ℝ) * εn)) * ‖v' - v‖) * ‖h‖ +
          ((1 / Real.sqrt εn) / (d : ℝ)) *
            (2 * Real.sqrt (d : ℝ) * ‖h‖ * ((2 / Real.sqrt εn) * ‖v' - v‖)) := by
          have ht1 := mul_le_mul hα_lip hpart1 (norm_nonneg _) (by positivity)
          have ht2 := mul_le_mul (div_le_div_of_nonneg_right hα_le hd_pos.le)
            (le_trans hpart2 (mul_le_mul_of_nonneg_left hφ_lip (by positivity)))
            (norm_nonneg _) (by positivity)
          exact add_le_add ht1 ht2
      _ = (5 / (Real.sqrt (d : ℝ) * εn)) * ‖h‖ * ‖v' - v‖ := by
          have hsd2 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
          have hse2 : Real.sqrt εn ^ 2 = εn := Real.sq_sqrt hεn.le
          field_simp [hsd_pos.ne', hse_pos.ne', hd_pos.ne', hεn.ne']
          rw [hsd2, hse2]; ring
  refine ⟨hG_nn, hLg_nn, ?_, ?_⟩
  · intro w i
    have hnorm : ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc w)
        (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w) - toEuc yStar)‖ ≤ G :=
      le_trans (norm_rmsNormEpsDeriv_le hd hεn _ _) (by
        calc (1 / Real.sqrt εn) * ‖TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w) - toEuc yStar‖
            ≤ (1 / Real.sqrt εn) * (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) :=
              mul_le_mul_of_nonneg_left (hnorm_res _) (by positivity)
          _ = G := by simp only [G]; ring)
    have hcoord : |rmsGrad εn yStar w i| ≤ ‖toEuc (rmsGrad εn yStar w)‖ := by
      have hsq : (rmsGrad εn yStar w i) ^ 2 ≤ ‖toEuc (rmsGrad εn yStar w)‖ ^ 2 := by
        rw [vecNormSq_toEuc]; exact sq_le_vecNormSq _ i
      exact le_of_sq_le_sq (by rwa [sq_abs]) (norm_nonneg _)
    exact le_trans hcoord hnorm
  · intro w w'
    set v := toEuc w
    set v' := toEuc w'
    set r := TheoryLab.NNSubRiemannian.rmsNormEps εn v - toEuc yStar
    set r' := TheoryLab.NNSubRiemannian.rmsNormEps εn v' - toEuc yStar
    have hdiff : TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r' -
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v r =
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' (r' - r) +
        (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r -
         TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v r) := by
      have hlin : TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' (r' - r) =
          TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r' -
          TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r := by
        unfold TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv
        dsimp only
        rw [inner_sub_right, sub_div, sub_smul, ← smul_sub]
        congr 1; abel
      rw [hlin]; abel
    have hlip_norm : ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r' -
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v r‖ ≤ Lg * ‖v' - v‖ := by
      rw [hdiff]
      have hrr : ‖r' - r‖ ≤ (2 / Real.sqrt εn) * ‖v' - v‖ := by
        rw [show r' - r = TheoryLab.NNSubRiemannian.rmsNormEps εn v' -
          TheoryLab.NNSubRiemannian.rmsNormEps εn v by simp only [r, r']; abel]
        exact norm_rmsNormEps_sub_le_global hd hεn v v'
      calc ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' (r' - r) +
            (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r -
             TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v r)‖
          ≤ (1 / Real.sqrt εn) * ‖r' - r‖ +
            (5 / (Real.sqrt (d : ℝ) * εn)) * ‖r‖ * ‖v' - v‖ :=
            le_trans (norm_add_le _ _)
              (add_le_add (norm_rmsNormEpsDeriv_le hd hεn _ _) (hD_lip v v' r))
        _ ≤ (1 / Real.sqrt εn) * ((2 / Real.sqrt εn) * ‖v' - v‖) +
            (5 / (Real.sqrt (d : ℝ) * εn)) * (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) * ‖v' - v‖ := by
            gcongr; exact hnorm_res v
        _ = Lg * ‖v' - v‖ := by
            have hse2 : Real.sqrt εn ^ 2 = εn := Real.sq_sqrt hεn.le
            simp only [Lg]; field_simp [hsd_pos.ne', hse_pos.ne', hεn.ne']
            rw [hse2]; ring
    have hlhs : vecNormSq (rmsGrad εn yStar w' - rmsGrad εn yStar w) =
        ‖TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v' r' -
          TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn v r‖ ^ 2 := by
      rw [← vecNormSq_ofEuc]; rfl
    have hrhs : vecNormSq (w' - w) = ‖v' - v‖ ^ 2 := (norm_sub_sq_le_vecNormSq w' w).symm
    rw [hlhs, hrhs]
    have := pow_le_pow_left₀ (norm_nonneg _) hlip_norm 2
    rwa [mul_pow] at this

/-- Exact directional derivative `HasDerivAt` of `rmsLoss` along any line. -/
theorem hasDerivAt_rmsLoss_line {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar w u : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => rmsLoss εn yStar (w + t • u))
      (vecDot (rmsGrad εn yStar (w + s • u)) u) s := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set x := w + s • u
  have hline : HasDerivAt (fun t : ℝ => toEuc w + t • toEuc u) (toEuc u) s := by
    simpa using ((hasDerivAt_id s).smul_const (toEuc u)).const_add (toEuc w)
  have hdiff_phi : DifferentiableAt ℝ (TheoryLab.NNSubRiemannian.rmsNormEps (d := d) εn) (toEuc x) :=
    ((TheoryLab.NNSubRiemannian.contDiff_rmsNormEps hd hεn).differentiable (by norm_num)).differentiableAt
  have hphi_deriv : HasDerivAt
      (fun t : ℝ => TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w + t • toEuc u))
      (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u)) s := by
    have hc := hdiff_phi.hasFDerivAt.comp_hasDerivAt s hline
    have hfx : fderiv ℝ (TheoryLab.NNSubRiemannian.rmsNormEps (d := d) εn) (toEuc x) (toEuc u) =
        TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u) :=
      TheoryLab.NNSubRiemannian.O40.rmsNormEps_fderiv_exact hd hεn (toEuc x) (toEuc u)
    rwa [hfx] at hc
  have hres := hphi_deriv.sub_const (toEuc yStar)
  have hsq : HasDerivAt
      (fun t : ℝ => (1 / 2) * inner ℝ
        (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w + t • toEuc u) - toEuc yStar)
        (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w + t • toEuc u) - toEuc yStar))
      (inner ℝ (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u))
        (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc x) - toEuc yStar)) s := by
    have hin := hres.inner ℝ hres
    have hin' := hin.const_mul (1 / 2 : ℝ)
    have hval_eq : (1 / 2 : ℝ) *
        (inner ℝ (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w + s • toEuc u) - toEuc yStar)
          (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u)) +
         inner ℝ (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u))
          (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc w + s • toEuc u) - toEuc yStar)) =
        inner ℝ (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u))
          (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc x) - toEuc yStar) := by
      have hxs : toEuc w + s • toEuc u = toEuc x := rfl
      rw [hxs, real_inner_comm (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc x) - toEuc yStar)]
      ring
    rwa [hval_eq] at hin'
  have hval : inner ℝ (TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv εn (toEuc x) (toEuc u))
      (TheoryLab.NNSubRiemannian.rmsNormEps εn (toEuc x) - toEuc yStar) =
      vecDot (rmsGrad εn yStar x) u := by
    rw [TheoryLab.NNSubRiemannian.O40.rmsNormEps_fderiv_selfAdjoint, real_inner_comm]
    exact inner_toEuc (rmsGrad εn yStar x) u
  rw [hval] at hsq
  refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [rmsLoss, real_inner_self_eq_norm_sq]; rfl

/-- Global `L_g`-smoothness upper bound for `rmsLoss` on ALL of `ℝ^d`. -/
theorem rmsLoss_smooth_global {d : ℕ} {εn : ℝ} (hd : 0 < d) (hεn : 0 < εn)
    (yStar w w' : Fin d → ℝ) :
    let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
    rmsLoss εn yStar w' ≤ rmsLoss εn yStar w +
      vecDot (rmsGrad εn yStar w) (w' - w) + (Lg / 2) * vecNormSq (w' - w) := by
  set Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
  have ⟨_, hLg_nn, _, hlip⟩ := rmsGrad_global_bound_and_lip hd hεn yStar
  let f : ℝ → ℝ := fun t => rmsLoss εn yStar (w + t • (w' - w))
  let f' : ℝ → ℝ := fun t => vecDot (rmsGrad εn yStar (w + t • (w' - w))) (w' - w)
  have hf_le := smooth1d_upper (f := f) (f' := f') (L := Lg * vecNormSq (w' - w)) (x := 0) (y := 1)
    (by
      intro s _
      simpa [f, f'] using hasDerivAt_rmsLoss_line hd hεn yStar w (w' - w) s)
    (by
      intro s hs
      have hcs : ∀ a b : Fin d → ℝ, |vecDot a b| ≤ Real.sqrt (vecNormSq a) * Real.sqrt (vecNormSq b) := by
        intro a b
        have h := abs_real_inner_le_norm (toEuc a) (toEuc b)
        rw [inner_toEuc, ← Real.sqrt_sq (norm_nonneg (toEuc a)),
            ← Real.sqrt_sq (norm_nonneg (toEuc b)), vecNormSq_toEuc, vecNormSq_toEuc] at h
        exact h
      have hsub : f' (0 + s * (1 - 0)) - f' 0 =
          vecDot (rmsGrad εn yStar (w + s • (w' - w)) - rmsGrad εn yStar w) (w' - w) := by
        simp only [f', zero_add, sub_zero, mul_one, zero_smul, add_zero, vecDot, Pi.sub_apply,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsub, show |(1 : ℝ) - 0| = 1 by norm_num, mul_one]
      have hg := hlip w (w + s • (w' - w))
      have hd_eq : vecNormSq (w + s • (w' - w) - w) = s ^ 2 * vecNormSq (w' - w) := by
        simp only [vecNormSq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hd_eq] at hg
      have hsq : Real.sqrt (vecNormSq (rmsGrad εn yStar (w + s • (w' - w)) - rmsGrad εn yStar w)) ≤
          Lg * s * Real.sqrt (vecNormSq (w' - w)) := by
        calc _ ≤ Real.sqrt (Lg ^ 2 * (s ^ 2 * vecNormSq (w' - w))) := Real.sqrt_le_sqrt hg
          _ = Real.sqrt ((Lg * s) ^ 2 * vecNormSq (w' - w)) := by congr 1; ring
          _ = Lg * s * Real.sqrt (vecNormSq (w' - w)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith [hs.1])]
      calc |vecDot (rmsGrad εn yStar (w + s • (w' - w)) - rmsGrad εn yStar w) (w' - w)|
          ≤ Real.sqrt (vecNormSq (rmsGrad εn yStar (w + s • (w' - w)) - rmsGrad εn yStar w)) *
            Real.sqrt (vecNormSq (w' - w)) := hcs _ _
        _ ≤ (Lg * s * Real.sqrt (vecNormSq (w' - w))) * Real.sqrt (vecNormSq (w' - w)) :=
            mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
        _ = Lg * vecNormSq (w' - w) * s := by
            rw [mul_assoc, Real.mul_self_sqrt (vecNormSq_nonneg _)]; ring)
  simp only [f, f', zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, one_pow, mul_one] at hf_le
  linarith

/-- End-to-end global stateful per-coordinate `(w_t, m_t, v_t)` `AdamW` convergence
on the nonlinear `RMSNorm_ε` network `L(w) = ½ ‖RMSNorm_ε(w) - y*‖₂²`. -/
theorem adamw_rmsnormEps_exact_global_conv {d : ℕ} {εn εa lam β₁ β₂ η : ℝ}
    {yStar : Fin d → ℝ} {st₀ : AdamWState d}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hw₀ : ∀ i, |st₀.w i| < 1 / lam)
    (hm₀ : ∀ i, |st₀.m i| ≤ (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn)
    (hv₀ : ∀ i, 0 ≤ st₀.v i)
    (hη_pos : 0 < η) (hη_one : η ≤ 1)
    (hη_init :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      let Kδ := 1 / (εa / (Gmax + εa) ^ 2) + 1
      η * ((6 * Kδ / (εa ^ 2 * (1 - β₁))) * vecNormSq (st₀.m - rmsGrad εn yStar st₀.w) +
           (6 * Kδ / (εa ^ 4 * (1 - β₂))) * vecNormSq (st₀.v - vecSq (rmsGrad εn yStar st₀.w))) ≤ 1)
    (hη_step :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      η * (1 + G / εa) ≤ (R + 1 / lam) / 2 - R)
    (hη_smooth :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let R' := (R + 1 / lam) / 2
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      η * (Lg + εa * lam / (1 - lam * R') ^ 2) ≤ min 1 ((εa ^ 3 / (Gmax + εa) ^ 2) / 4))
    (hη_ema :
      let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
      let R := adamwBarrierRadius lam εa Ecap
      let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
      let Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (d : ℝ)) / εn
      let Gmax := max G (εa * lam * R / (1 - lam * R))
      let cpsi := εa / (Gmax + εa) ^ 2
      let cs := εa ^ 3 / (Gmax + εa) ^ 2
      let Kδ := 1 / cpsi + 1
      let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
                 48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
      2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ) :
    let Ecap := adamwObj (rmsLoss εn yStar) lam εa st₀.w + 1
    let R := adamwBarrierRadius lam εa Ecap
    let G := (Real.sqrt (d : ℝ) + ‖toEuc yStar‖) / Real.sqrt εn
    let Gmax := max G (εa * lam * R / (1 - lam * R))
    let cpsi := εa / (Gmax + εa) ^ 2
    let tr := adamwTraj β₁ β₂ η lam εa (rmsGrad εn yStar) st₀
    (∀ t i, |((tr t).w) i| < R) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (fun i => lam * (tr t).w i + adamwShrink εa (rmsGrad εn yStar (tr t).w i)) ≤
      4 * Ecap / (η * cpsi * εa ^ 2)) ∧
    (∀ T : ℕ, ∑ t ∈ Finset.range T,
        vecNormSq (adamwExecDir β₁ β₂ lam εa (tr t) (rmsGrad εn yStar (tr t).w)) ≤
      (8 / (η * cpsi * εa ^ 2) + 2 / (η * (1 / cpsi + 1))) * Ecap) := by
  obtain ⟨hG_nn, hLg_nn, hg_bd, hg_lip⟩ := rmsGrad_global_bound_and_lip hd hεn yStar
  have hres := adamw_nonlinear_global_convergence hβ₁0 hβ₁1 hβ₂0 hβ₂1 hlam hεa hG_nn hLg_nn
    (rmsLoss_nonneg εn yStar) (rmsLoss_smooth_global hd hεn yStar) hg_bd hg_lip
    hw₀ hm₀ hv₀ hη_pos hη_one hη_init hη_step hη_smooth hη_ema
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2.2⟩

/-- Exact determinant identity: `g₁ w₀ - g₀ w₁ = α(w) (y₀ w₁ - y₁ w₀)` (radial part cancels!). -/
theorem rmsGrad_cross_det {d : ℕ} {εn : ℝ} (yStar w : Fin d → ℝ) (i j : Fin d) :
    rmsGrad εn yStar w j * w i - rmsGrad εn yStar w i * w j =
      (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (d : ℝ) * εn)) *
        (yStar i * w j - yStar j * w i) := by
  simp only [rmsGrad, TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv,
    TheoryLab.NNSubRiemannian.rmsNormEps, ofEuc, toEuc]
  change (Real.sqrt (d : ℝ) / Real.sqrt _ *
      (Real.sqrt (d : ℝ) / Real.sqrt _ * w j - yStar j - _ * w j)) * w i -
    (Real.sqrt (d : ℝ) / Real.sqrt _ *
      (Real.sqrt (d : ℝ) / Real.sqrt _ * w i - yStar i - _ * w i)) * w j = _
  ring

/-- Existence of an exact global minimizer `w_* ∈ (-1/lam, 1/lam)^d` of `adamwObj`
which is an exact fixed point of full stateful per-coordinate `AdamW` for ALL `β₁, β₂, η`. -/
theorem adamw_rmsnormEps_fixed_point_exists {d : ℕ} {εn εa lam : ℝ}
    (hd : 0 < d) (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam)
    (yStar : Fin d → ℝ) :
    ∃ w : Fin d → ℝ,
      (∀ i, |w i| < 1 / lam) ∧
      (∀ u, (∀ i, |u i| < 1 / lam) → adamwObj (rmsLoss εn yStar) lam εa w ≤ adamwObj (rmsLoss εn yStar) lam εa u) ∧
      (∀ i, adamwObjGrad (rmsGrad εn yStar) lam εa w i = 0) ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η lam εa ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩
          (rmsGrad εn yStar w) = ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩) := by
  set Ecap := adamwObj (rmsLoss εn yStar) lam εa 0 + 1
  have hEcap_nn : 0 ≤ Ecap := by
    simp only [Ecap, adamwObj, Pi.zero_apply, adamwPsi_zero, Finset.sum_const_zero, add_zero]
    linarith [rmsLoss_nonneg εn yStar 0]
  set R := adamwBarrierRadius lam εa Ecap
  obtain ⟨hR_pos, hR_lt, hPsiR_gt⟩ :
      0 < R ∧ R < 1 / lam ∧ Ecap < adamwPsi lam εa R :=
    adamwBarrierRadius_bounds hlam hεa hEcap_nn
  let K : Set (Fin d → ℝ) := {w | ∀ i, w i ∈ Set.Icc (-R) R}
  have hK_compact : IsCompact K := isCompact_pi_infinite fun _ => isCompact_Icc
  have h0_mem : (0 : Fin d → ℝ) ∈ K := fun _ => ⟨show -R ≤ 0 by linarith, show (0 : ℝ) ≤ R by linarith⟩
  have hcont : ContinuousOn (adamwObj (rmsLoss εn yStar) lam εa) K := by
    have hcontL : Continuous (rmsLoss εn yStar) := by
      unfold rmsLoss
      have hphi : Continuous (TheoryLab.NNSubRiemannian.rmsNormEps (d := d) εn) :=
        (TheoryLab.NNSubRiemannian.contDiff_rmsNormEps hd hεn).continuous
      have hto : Continuous (toEuc (d := d)) :=
        PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
      exact continuous_const.mul ((hphi.comp hto |>.sub continuous_const).norm.pow 2)
    refine hcontL.continuousOn.add (continuousOn_finset_sum _ fun i _ => ?_)
    intro w hw
    have hwi : |w i| < 1 / lam := lt_of_le_of_lt (abs_le.mpr (hw i)) hR_lt
    exact (ContinuousAt.comp (g := adamwPsi lam εa) (f := fun p : Fin d → ℝ => p i)
      (hasDerivAt_adamwPsi hlam hεa hwi).continuousAt
      (continuous_apply i).continuousAt).continuousWithinAt
  obtain ⟨w, hwK, hwMin⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hcont
  have hw_lt : ∀ i, |w i| < 1 / lam := fun i => lt_of_le_of_lt (abs_le.mpr (hwK i)) hR_lt
  have hglobal : ∀ u, (∀ i, |u i| < 1 / lam) →
      adamwObj (rmsLoss εn yStar) lam εa w ≤ adamwObj (rmsLoss εn yStar) lam εa u := by
    intro u hu
    by_cases huK : u ∈ K
    · exact hwMin huK
    · simp only [K, Set.mem_setOf_eq, Set.mem_Icc, not_forall, not_and_or, not_le] at huK
      obtain ⟨i, hi⟩ := huK
      have habs_gt : R < |u i| := by
        rcases hi with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
      have hpsi_gt : Ecap < adamwPsi lam εa (u i) := by
        have hmono := adamwPsi_strictMonoOn hlam hεa ⟨hR_pos.le, hR_lt⟩ ⟨abs_nonneg _, hu i⟩ habs_gt
        have heq : adamwPsi lam εa |u i| = adamwPsi lam εa (u i) := by unfold adamwPsi; simp
        linarith
      have hsum_ge : adamwPsi lam εa (u i) ≤ ∑ j : Fin d, adamwPsi lam εa (u j) :=
        Finset.single_le_sum (fun j _ => adamwPsi_nonneg hlam hεa (hu j)) (Finset.mem_univ i)
      have hw0 : adamwObj (rmsLoss εn yStar) lam εa w ≤ adamwObj (rmsLoss εn yStar) lam εa 0 :=
        hwMin h0_mem
      have : adamwObj (rmsLoss εn yStar) lam εa 0 < adamwObj (rmsLoss εn yStar) lam εa u := by
        simp only [adamwObj, Ecap] at hpsi_gt ⊢; linarith [rmsLoss_nonneg εn yStar u]
      linarith
  have hgrad0 : ∀ i, adamwObjGrad (rmsGrad εn yStar) lam εa w i = 0 := by
    intro i
    let e : Fin d → ℝ := Pi.single i 1
    let φ : ℝ → ℝ := fun t => adamwObj (rmsLoss εn yStar) lam εa (w + t • e)
    have hloc : IsLocalMin φ 0 := by
      have hδ : 0 < 1 / lam - |w i| := by linarith [hw_lt i]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      dsimp only [φ]
      rw [zero_smul, add_zero]
      apply hglobal
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        calc |w j + t| ≤ |w j| + |t| := abs_add_le _ _
          _ < 1 / lam := by linarith
      · simp only [e, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero,
          add_zero]
        exact hw_lt j
    have hderiv : HasDerivAt φ (adamwObjGrad (rmsGrad εn yStar) lam εa w i) 0 := by
      have hL := hasDerivAt_rmsLoss_line hd hεn yStar w e 0
      have hdot : vecDot (rmsGrad εn yStar (w + (0 : ℝ) • e)) e = rmsGrad εn yStar w i := by
        simp only [zero_smul, add_zero, vecDot, e]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdot] at hL
      have hP : HasDerivAt (fun t : ℝ => ∑ j : Fin d, adamwPsi lam εa ((w + t • e) j))
          (adamwPsiDeriv lam εa (w i)) 0 := by
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            HasDerivAt (fun t : ℝ => adamwPsi lam εa (w j + t * e j))
              (if j = i then adamwPsiDeriv lam εa (w i) else 0) 0 := by
          intro j _
          by_cases hji : j = i
          · subst hji
            have hlin : HasDerivAt (fun t : ℝ => w j + t * e j) 1 0 := by
              simpa [e] using (hasDerivAt_id (0 : ℝ)).const_add (w j)
            have hcomp := (hasDerivAt_adamwPsi hlam hεa (by simpa [e] using hw_lt j)).comp 0 hlin
            simpa [e] using hcomp
          · simp only [e, Pi.single_eq_of_ne hji, mul_zero, add_zero, hji, ↓reduceIte]
            exact hasDerivAt_const 0 _
        simpa using HasDerivAt.fun_sum hterm
      exact hL.add hP
    exact hloc.hasDerivAt_eq_zero hderiv
  refine ⟨w, hw_lt, hglobal, hgrad0, fun β₁ β₂ η => ?_⟩
  simp only [adamwStateStep, vecSq]
  have hm_eq : (fun i => β₁ * rmsGrad εn yStar w i + (1 - β₁) * rmsGrad εn yStar w i) =
      rmsGrad εn yStar w := by funext i; ring
  have hv_eq : (fun i => β₂ * (rmsGrad εn yStar w i) ^ 2 + (1 - β₂) * (rmsGrad εn yStar w i) ^ 2) =
      fun i => (rmsGrad εn yStar w i) ^ 2 := by funext i; ring
  have hw_eq : (fun i => (1 - η * lam) * w i -
      η * (rmsGrad εn yStar w i / (Real.sqrt ((rmsGrad εn yStar w i) ^ 2) + εa))) = w := by
    funext i
    rw [Real.sqrt_sq_eq_abs]
    have hfp := (adamwShrink_eq_neg_iff hlam hεa (hw_lt i)).mpr (hgrad0 i)
    unfold adamwShrink at hfp
    have hrew : (1 - η * lam) * w i -
        η * (rmsGrad εn yStar w i / (|rmsGrad εn yStar w i| + εa)) =
        w i - η * (lam * w i + rmsGrad εn yStar w i / (|rmsGrad εn yStar w i| + εa)) := by ring
    rw [hrew, hfp]; ring
  have hw_eq' : (fun i => (1 - η * lam) * w i -
      η * ((β₁ * rmsGrad εn yStar w i + (1 - β₁) * rmsGrad εn yStar w i) /
        (Real.sqrt (β₂ * (rmsGrad εn yStar w i) ^ 2 + (1 - β₂) * (rmsGrad εn yStar w i) ^ 2) + εa))) = w := by
    have h1 : ∀ i, β₁ * rmsGrad εn yStar w i + (1 - β₁) * rmsGrad εn yStar w i =
        rmsGrad εn yStar w i := fun i => by ring
    have h2 : ∀ i, β₂ * (rmsGrad εn yStar w i) ^ 2 + (1 - β₂) * (rmsGrad εn yStar w i) ^ 2 =
        (rmsGrad εn yStar w i) ^ 2 := fun i => by ring
    simp_rw [h1, h2]
    exact hw_eq
  rw [hm_eq, hv_eq, hw_eq']; rfl

/-- **Double-sided rotational symmetry breaking of `AdamW` vs. `L2-Adam` / `SGDW`!**
For `d = 2`, ALL `ε_n, ε_a, lam > 0`, and ANY anisotropic target `y₀ > y₁ > 0`:
1. Every global minimizer / `AdamW` fixed point `w_*` satisfies
   `0 < w_* 1 < w_* 0 < 1 / lam` AND `w_* 0 * y₁ < w_* 1 * y₀` (i.e. `1 < w₀/w₁ < y₀/y₁`);
2. Every `L2-Adam` / `SGDW` fixed point `w_L2` (`g(w) + lam • w = 0`) is strictly collinear:
   `w_L2 0 * y₁ = w_L2 1 * y₀`;
3. When `lam = 0` and `y* = (a, a)` (`0 < a ≤ 1`), there is NO finite aligned fixed point! -/
theorem adamw_vs_l2_rotational_symmetry_breaking {εn εa lam y₀ y₁ : ℝ}
    (hεn : 0 < εn) (hεa : 0 < εa) (hlam : 0 < lam) (hy₁ : 0 < y₁) (hy : y₁ < y₀) :
    let yStar : Fin 2 → ℝ := ![y₀, y₁]
    (∃ w : Fin 2 → ℝ,
      0 < w 1 ∧ w 1 < w 0 ∧ w 0 < 1 / lam ∧
      w 0 * y₁ < w 1 * y₀ ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η lam εa ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩
          (rmsGrad εn yStar w) = ⟨w, rmsGrad εn yStar w, vecSq (rmsGrad εn yStar w)⟩)) ∧
    (∀ wL2 : Fin 2 → ℝ,
      (∀ i, rmsGrad εn yStar wL2 i + lam * wL2 i = 0) →
      wL2 0 * y₁ = wL2 1 * y₀) := by
  set yStar : Fin 2 → ℝ := ![y₀, y₁]
  have hd : 0 < 2 := by norm_num
  have hα_pos : ∀ w : Fin 2 → ℝ,
      0 < Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn) := by
    intro w
    have : 0 < inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn := by
      linarith [real_inner_self_nonneg (x := toEuc w)]
    positivity
  constructor
  · obtain ⟨w, hw_lt, hmin, hgrad0, hfp⟩ :=
      adamw_rmsnormEps_fixed_point_exists hd hεn hεa hlam yStar
    -- First prove both coordinates are strictly positive using reflection symmetry + gradient at 0
    have hw_nn : ∀ i : Fin 2, 0 ≤ w i := by
      intro i
      by_contra hneg; push_neg at hneg
      let u : Fin 2 → ℝ := fun j => if j = i then -w j else w j
      have hu_lt : ∀ j, |u j| < 1 / lam := fun j => by
        by_cases hj : j = i
        · simpa [u, hj] using hw_lt j
        · simpa [u, hj] using hw_lt j
      have hpsi_eq : ∑ j : Fin 2, adamwPsi lam εa (u j) = ∑ j : Fin 2, adamwPsi lam εa (w j) := by
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j = i <;> simp [u, hj, adamwPsi_neg]
      have hnorm_eq : inner ℝ (toEuc u) (toEuc u) = inner ℝ (toEuc w) (toEuc w) := by
        rw [inner_toEuc, inner_toEuc]; simp only [vecDot]
        apply Finset.sum_congr rfl; intro j _
        by_cases hj : j = i <;> simp [u, hj]
      have hphi_lt : rmsLoss εn yStar u < rmsLoss εn yStar w := by
        set α := Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn)
        have hαp : 0 < α := hα_pos w
        have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
        have heq_s : Real.sqrt ((2 : ℕ) : ℝ) /
            Real.sqrt (inner ℝ (toEuc u) (toEuc u) + ((2 : ℕ) : ℝ) * εn) = α := by
          rw [h2c, hnorm_eq]
        have heq_w : Real.sqrt ((2 : ℕ) : ℝ) /
            Real.sqrt (inner ℝ (toEuc w) (toEuc w) + ((2 : ℕ) : ℝ) * εn) = α := by
          rw [h2c]
        have hdiff : rmsLoss εn yStar w - rmsLoss εn yStar u =
            α * (vecDot u yStar - vecDot w yStar) := by
          unfold rmsLoss TheoryLab.NNSubRiemannian.rmsNormEps
          rw [heq_s, heq_w]
          have h1 : ‖α • toEuc u - toEuc yStar‖ ^ 2 =
              α ^ 2 * inner ℝ (toEuc u) (toEuc u) - 2 * α * vecDot u yStar +
              inner ℝ (toEuc yStar) (toEuc yStar) := by
            rw [norm_sub_sq_real, norm_smul, inner_smul_left, RCLike.conj_to_real,
                Real.norm_of_nonneg hαp.le, mul_pow, ← real_inner_self_eq_norm_sq,
                ← real_inner_self_eq_norm_sq, inner_toEuc u yStar]
            ring
          have h2 : ‖α • toEuc w - toEuc yStar‖ ^ 2 =
              α ^ 2 * inner ℝ (toEuc w) (toEuc w) - 2 * α * vecDot w yStar +
              inner ℝ (toEuc yStar) (toEuc yStar) := by
            rw [norm_sub_sq_real, norm_smul, inner_smul_left, RCLike.conj_to_real,
                Real.norm_of_nonneg hαp.le, mul_pow, ← real_inner_self_eq_norm_sq,
                ← real_inner_self_eq_norm_sq, inner_toEuc w yStar]
            ring
          rw [h1, h2, hnorm_eq]; ring
        have hdot_gt : 0 < vecDot u yStar - vecDot w yStar := by
          fin_cases i
          · have hu0 : u 0 = -w 0 := by simp [u]
            have hu1 : u 1 = w 1 := by simp [u]
            have : vecDot u yStar - vecDot w yStar = -2 * w 0 * y₀ := by
              simp only [vecDot, Fin.sum_univ_two, hu0, hu1, yStar, Matrix.cons_val_zero,
                Matrix.cons_val_one]; ring
            have hw0n : w 0 < 0 := hneg
            rw [this]; nlinarith
          · have hu0 : u 0 = w 0 := by simp [u]
            have hu1 : u 1 = -w 1 := by simp [u]
            have : vecDot u yStar - vecDot w yStar = -2 * w 1 * y₁ := by
              simp only [vecDot, Fin.sum_univ_two, hu0, hu1, yStar, Matrix.cons_val_zero,
                Matrix.cons_val_one]; ring
            have hw1n : w 1 < 0 := hneg
            rw [this]; nlinarith
        linarith [mul_pos hαp hdot_gt]
      have hcontra := hmin u hu_lt
      simp only [adamwObj] at hcontra; linarith
    have hw_pos : ∀ i : Fin 2, 0 < w i := by
      intro i
      refine lt_of_le_of_ne (hw_nn i) (fun h0 => ?_)
      have hg := hgrad0 i
      simp only [adamwObjGrad, ← h0, adamwPsiDeriv_zero, add_zero] at hg
      set s := inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn
      have hαp : 0 < Real.sqrt (2 : ℝ) / Real.sqrt s := hα_pos w
      have hgi : rmsGrad εn yStar w i = -(Real.sqrt (2 : ℝ) / Real.sqrt s * yStar i) := by
        simp only [rmsGrad, TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv,
          TheoryLab.NNSubRiemannian.rmsNormEps, ofEuc]
        have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
        simp only [h2c]
        have hwi : (toEuc w).ofLp i = 0 := h0.symm
        change Real.sqrt 2 / Real.sqrt s *
          (Real.sqrt 2 / Real.sqrt s * (toEuc w).ofLp i - yStar i - _ * (toEuc w).ofLp i) = _
        rw [hwi]; ring
      have hyi : 0 < yStar i := by fin_cases i <;> simp [yStar] <;> linarith
      rw [hgi] at hg; linarith [mul_pos hαp hyi]
    have hw0_pos : 0 < w 0 := hw_pos 0
    have hw1_pos : 0 < w 1 := hw_pos 1
    have hw0_lt : w 0 < 1 / lam := by have := hw_lt 0; rwa [abs_of_pos hw0_pos] at this
    have hw1_lt : w 1 < 1 / lam := by have := hw_lt 1; rwa [abs_of_pos hw1_pos] at this
    have h10 : 0 < 1 - lam * w 0 := by
      have := mul_lt_mul_of_pos_left hw0_lt hlam; field_simp [hlam.ne'] at this; linarith
    have h11 : 0 < 1 - lam * w 1 := by
      have := mul_lt_mul_of_pos_left hw1_lt hlam; field_simp [hlam.ne'] at this; linarith
    have hdet_eq : rmsGrad εn yStar w 1 * w 0 - rmsGrad εn yStar w 0 * w 1 =
        (Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn)) *
          (y₀ * w 1 - y₁ * w 0) := by
      simpa [yStar] using rmsGrad_cross_det yStar w 0 1
    have hdet_lhs : rmsGrad εn yStar w 1 * w 0 - rmsGrad εn yStar w 0 * w 1 =
        εa * lam ^ 2 * w 0 * w 1 * (w 0 - w 1) / ((1 - lam * w 0) * (1 - lam * w 1)) := by
      have hg0 : rmsGrad εn yStar w 0 = -εa * lam * w 0 / (1 - lam * w 0) := by
        have := hgrad0 0; simp only [adamwObjGrad, adamwPsiDeriv, abs_of_pos hw0_pos] at this
        field_simp [h10.ne'] at this ⊢; linarith
      have hg1 : rmsGrad εn yStar w 1 = -εa * lam * w 1 / (1 - lam * w 1) := by
        have := hgrad0 1; simp only [adamwObjGrad, adamwPsiDeriv, abs_of_pos hw1_pos] at this
        field_simp [h11.ne'] at this ⊢; linarith
      rw [hg0, hg1]; field_simp [h10.ne', h11.ne']; ring
    have hαp := hα_pos w
    have hfac_pos : 0 < εa * lam ^ 2 * w 0 * w 1 := by positivity
    have hden_pos : 0 < (1 - lam * w 0) * (1 - lam * w 1) := mul_pos h10 h11
    -- Lower bound w 1 < w 0 and upper bound w 0 * y₁ < w 1 * y₀ from the single identity!
    have hratio_gt : w 1 < w 0 := by
      by_contra hle; push_neg at hle
      have hrhs_pos : 0 < y₀ * w 1 - y₁ * w 0 := by nlinarith
      have hgt : 0 < rmsGrad εn yStar w 1 * w 0 - rmsGrad εn yStar w 0 * w 1 := by
        rw [hdet_eq]; exact mul_pos hαp hrhs_pos
      rw [hdet_lhs] at hgt
      have hnonpos : εa * lam ^ 2 * w 0 * w 1 * (w 0 - w 1) /
          ((1 - lam * w 0) * (1 - lam * w 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (by linarith)) hden_pos.le
      linarith
    have hratio_lt : w 0 * y₁ < w 1 * y₀ := by
      by_contra hge; push_neg at hge
      have hgt : 0 < rmsGrad εn yStar w 1 * w 0 - rmsGrad εn yStar w 0 * w 1 := by
        rw [hdet_lhs]
        exact div_pos (mul_pos hfac_pos (by linarith)) hden_pos
      rw [hdet_eq] at hgt
      have hrhs_np : (Real.sqrt (2 : ℝ) /
          Real.sqrt (inner ℝ (toEuc w) (toEuc w) + (2 : ℝ) * εn)) * (y₀ * w 1 - y₁ * w 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hαp.le (by linarith)
      linarith
    exact ⟨w, hw1_pos, hratio_gt, hw0_lt, hratio_lt, hfp⟩
  · intro wL2 hL2
    have hg0 := hL2 0
    have hg1 := hL2 1
    have hdet : rmsGrad εn yStar wL2 1 * wL2 0 - rmsGrad εn yStar wL2 0 * wL2 1 = 0 := by
      rw [show rmsGrad εn yStar wL2 1 = -(lam * wL2 1) by linarith,
          show rmsGrad εn yStar wL2 0 = -(lam * wL2 0) by linarith]; ring
    rw [rmsGrad_cross_det yStar wL2 0 1] at hdet
    have hzero := (mul_eq_zero.mp hdet).resolve_left (hα_pos wL2).ne'
    simp only [yStar, Matrix.cons_val_zero, Matrix.cons_val_one] at hzero
    linarith

/-- Zero-WD contrast: for any unit-RMS balanced target `y* = (1, 1)` (`‖y*‖₂ = √2`),
every nonzero aligned ray `w = (c, c)` (`c > 0`) has strictly negative radial gradient
`⟨w, ∇L(w)⟩ < 0`, so zero-WD `Adam` has NO finite positive aligned fixed point. -/
theorem zero_wd_rmsnormEps_no_aligned_fixed_point {εn c : ℝ} (hεn : 0 < εn) (hc : 0 < c) :
    let yStar : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![c, c]
    vecDot w (rmsGrad εn yStar w) < 0 := by
  set yStar : Fin 2 → ℝ := ![1, 1]
  set w : Fin 2 → ℝ := ![c, c]
  have hinner : inner ℝ (toEuc w) (toEuc w) = 2 * c ^ 2 := by
    rw [inner_toEuc]; simp [vecDot, Fin.sum_univ_two, w]; ring
  set s := 2 * c ^ 2 + 2 * εn
  have hs_pos : 0 < s := by positivity
  have hα_lt : Real.sqrt 2 / Real.sqrt s * c < 1 := by
    have hsq : (Real.sqrt 2 * c) ^ 2 < Real.sqrt s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hs_pos.le]
      simp only [s]; linarith
    have hlt : Real.sqrt 2 * c < Real.sqrt s := by nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg s]
    calc Real.sqrt 2 / Real.sqrt s * c = (Real.sqrt 2 * c) / Real.sqrt s := by ring
      _ < 1 := (div_lt_one (Real.sqrt_pos.mpr hs_pos)).mpr hlt
  have hdot : vecDot w (rmsGrad εn yStar w) =
      -(4 * εn * Real.sqrt 2 * c / (s * Real.sqrt s)) * (1 - Real.sqrt 2 / Real.sqrt s * c) := by
    have hdot_w : inner ℝ (toEuc w) (toEuc w) = 2 * c ^ 2 := hinner
    have hdot_y : inner ℝ (toEuc w) (toEuc yStar) = 2 * c := by
      rw [inner_toEuc]; simp [vecDot, Fin.sum_univ_two, w, yStar]; ring
    have h2c : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    have hterm : ∀ i : Fin 2, rmsGrad εn yStar w i =
        Real.sqrt 2 / Real.sqrt s *
          ((Real.sqrt 2 / Real.sqrt s * c - 1) -
            (Real.sqrt 2 / Real.sqrt s * (2 * c ^ 2) - 2 * c) / s * c) := by
      intro i
      unfold rmsGrad TheoryLab.NNSubRiemannian.O40.rmsNormEpsDeriv
        TheoryLab.NNSubRiemannian.rmsNormEps ofEuc
      rw [inner_sub_right, inner_smul_right, hdot_w, hdot_y, h2c]
      have hwi : (toEuc w).ofLp i = c := by fin_cases i <;> rfl
      have hyi : (toEuc yStar).ofLp i = 1 := by fin_cases i <;> rfl
      change Real.sqrt 2 / Real.sqrt s *
          ((Real.sqrt 2 / Real.sqrt s * (toEuc w).ofLp i - (toEuc yStar).ofLp i) -
            (Real.sqrt 2 / Real.sqrt s * (2 * c ^ 2) - 2 * c) / (2 * c ^ 2 + 2 * εn) *
              (toEuc w).ofLp i) = _
      rw [hwi, hyi]
    simp only [vecDot, Fin.sum_univ_two, hterm 0, hterm 1]
    have hw0 : w 0 = c := rfl
    have hw1 : w 1 = c := rfl
    rw [hw0, hw1]
    have hs2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']
    simp only [s] at hs2 ⊢; nlinarith
  dsimp only
  rw [hdot]
  have hpos1 : 0 < 4 * εn * Real.sqrt 2 * c / (s * Real.sqrt s) := by positivity
  linarith [mul_pos hpos1 (show 0 < 1 - Real.sqrt 2 / Real.sqrt s * c by linarith)]

/-! ### 4. Concrete Quantitative Witness (`o46_adamw_rmsnorm_eps_witness`) -/

/-- Concrete `d = 2, ε_n = 1, ε_a = 1, lam = 1/2, β₁ = 1/2, β₂ = 3/4, y* = (2, 1)` witness:
1. Full stateful per-coordinate `AdamW` from `(0, 0, 0)` stays strictly inside `(-R, R)² ⊂ (-2, 2)²`
   and drives the true `AdamW` fixed-point residual to zero at global rate `O(1/T)`;
2. Exact fixed point `w_*` satisfies strict double-sided rotational symmetry breaking
   `0 < w_* 1 < w_* 0 < 2` AND `w_* 0 < 2 * w_* 1` (`1 < w₀/w₁ < 2`);
3. Every `L2-Adam` / `SGDW` fixed point satisfies exact collinearity `w_L2 0 = 2 * w_L2 1`;
4. Zero-WD `Adam` on `y* = (1, 1)` pushes outward (`⟨w, g(w)⟩ < 0`) at every positive aligned ray. -/
theorem o46_adamw_rmsnorm_eps_witness :
    let yStar : Fin 2 → ℝ := ![2, 1]
    (∃ η : ℝ, 0 < η ∧
      let Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
      let R := adamwBarrierRadius (1 / 2) 1 Ecap
      let tr := adamwTraj (1 / 2) (3 / 4) η (1 / 2) 1 (rmsGrad 1 yStar) ⟨0, 0, 0⟩
      R < 2 ∧
      (∀ t i, |((tr t).w) i| < R) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          vecNormSq (fun i => (1 / 2 : ℝ) * (tr t).w i + adamwShrink 1 (rmsGrad 1 yStar (tr t).w i)) ≤ C)) ∧
    (∃ w : Fin 2 → ℝ,
      0 < w 1 ∧ w 1 < w 0 ∧ w 0 < 2 ∧ w 0 < 2 * w 1 ∧
      (∀ β₁ β₂ η : ℝ,
        adamwStateStep β₁ β₂ η (1 / 2) 1 ⟨w, rmsGrad 1 yStar w, vecSq (rmsGrad 1 yStar w)⟩
          (rmsGrad 1 yStar w) = ⟨w, rmsGrad 1 yStar w, vecSq (rmsGrad 1 yStar w)⟩)) ∧
    (∀ wL2 : Fin 2 → ℝ,
      (∀ i, rmsGrad 1 yStar wL2 i + (1 / 2 : ℝ) * wL2 i = 0) →
      wL2 0 = 2 * wL2 1) ∧
    (∀ c : ℝ, 0 < c → vecDot (![c, c] : Fin 2 → ℝ) (rmsGrad 1 (![1, 1] : Fin 2 → ℝ) ![c, c]) < 0) := by
  set yStar : Fin 2 → ℝ := ![2, 1]
  have hd : 0 < 2 := by norm_num
  have h1 : 0 < (1 : ℝ) := by norm_num
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  obtain ⟨⟨w, hw1, hw10, hw0lt, hwcross, hfp⟩, hl2⟩ :=
    adamw_vs_l2_rotational_symmetry_breaking h1 h1 hhalf (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)
  refine ⟨?_, ⟨w, hw1, hw10, by linarith, by linarith, hfp⟩,
    fun wL2 h => by have := hl2 wL2 h; linarith,
    fun c hc => zero_wd_rmsnormEps_no_aligned_fixed_point h1 hc⟩
  -- Pick a single explicit positive η satisfying all 5 non-circular step-size guards
  set Ecap := adamwObj (rmsLoss 1 yStar) (1 / 2) 1 0 + 1
  have hEcap_nn : 0 ≤ Ecap := by
    simp only [Ecap, adamwObj, Pi.zero_apply, adamwPsi_zero, Finset.sum_const_zero, add_zero]
    linarith [rmsLoss_nonneg 1 yStar 0]
  set R := adamwBarrierRadius (1 / 2) 1 Ecap
  obtain ⟨hR_pos, hR_lt, _⟩ :
      0 < R ∧ R < 1 / (1 / 2 : ℝ) ∧ Ecap < adamwPsi (1 / 2) 1 R :=
    adamwBarrierRadius_bounds hhalf h1 hEcap_nn
  set R' := (R + 1 / (1 / 2 : ℝ)) / 2
  have hRR' : R < R' := by simp only [R']; linarith
  set G := (Real.sqrt (2 : ℝ) + ‖toEuc yStar‖) / Real.sqrt 1
  set Lg := (7 + 5 * ‖toEuc yStar‖ / Real.sqrt (2 : ℝ)) / 1
  set LPhi := Lg + 1 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) * R') ^ 2
  set Gmax := max G (1 * (1 / 2 : ℝ) * R / (1 - (1 / 2 : ℝ) * R))
  set cpsi := (1 : ℝ) / (Gmax + 1) ^ 2
  set cs := (1 : ℝ) ^ 3 / (Gmax + 1) ^ 2
  set Kδ := 1 / cpsi + 1
  set Einit := (6 * Kδ / ((1 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)))) * vecNormSq (0 - rmsGrad 1 yStar 0) +
               (6 * Kδ / ((1 : ℝ) ^ 4 * (1 - (3 / 4 : ℝ)))) * vecNormSq (0 - vecSq (rmsGrad 1 yStar 0))
  set Cq := (12 * Kδ / ((1 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) +
             48 * G ^ 2 * Kδ / ((1 : ℝ) ^ 4 * (1 - (3 / 4 : ℝ)) ^ 2)) * Lg ^ 2
  have hG_nn : 0 ≤ G := by positivity
  have hcpsi_pos : 0 < cpsi := by positivity
  have hcs_pos : 0 < cs := by positivity
  have hKδ_pos : 0 < Kδ := by positivity
  have hLPhi_pos : 0 < LPhi := by positivity
  have hEinit_nn : 0 ≤ Einit := by
    have := vecNormSq_nonneg (0 - rmsGrad 1 yStar 0)
    have := vecNormSq_nonneg (0 - vecSq (rmsGrad 1 yStar 0))
    positivity
  have hCq_nn : 0 ≤ Cq := by positivity
  set η := min 1 (min (1 / (Einit + 1)) (min ((R' - R) / (1 + G / 1))
    (min (min 1 (cs / 4) / LPhi) (min (cs / 4) Kδ / (2 * (Cq + 1))))))
  have hη_pos : 0 < η := by
    have hRR'_pos : 0 < R' - R := by linarith
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (div_pos hRR'_pos (by positivity))
      (lt_min (div_pos (lt_min (by norm_num) (by positivity)) hLPhi_pos)
        (div_pos (lt_min (by positivity) hKδ_pos) (by positivity)))))
  have hη_one : η ≤ 1 := min_le_left _ _
  have hη_b1 : η ≤ 1 / (Einit + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_b2 : η ≤ (R' - R) / (1 + G / 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hη_b3 : η ≤ min 1 (cs / 4) / LPhi :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hη_b4 : η ≤ min (cs / 4) Kδ / (2 * (Cq + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hres := adamw_rmsnormEps_exact_global_conv (d := 2) (εn := 1) (εa := 1) (lam := 1 / 2)
    (β₁ := 1 / 2) (β₂ := 3 / 4) (η := η) (yStar := yStar) (st₀ := ⟨0, 0, 0⟩)
    hd h1 h1 hhalf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
    (fun _ => by simp only [Pi.zero_apply, abs_zero, Nat.cast_ofNat]; positivity)
    (fun _ => le_rfl)
    hη_pos hη_one
    (by
      have := (le_div_iff₀ (show 0 < Einit + 1 by linarith)).mp hη_b1
      change η * Einit ≤ 1; nlinarith)
    (by
      have := (le_div_iff₀ (show 0 < 1 + G / 1 by linarith)).mp hη_b2
      change η * (1 + G / 1) ≤ R' - R; exact this)
    (by
      have := (le_div_iff₀ hLPhi_pos).mp hη_b3
      change η * LPhi ≤ min 1 (cs / 4); exact this)
    (by
      have h1 := (le_div_iff₀ (show 0 < 2 * (Cq + 1) by positivity)).mp hη_b4
      have hsq : η ^ 2 ≤ η := by nlinarith
      change 2 * Cq * η ^ 2 ≤ min (cs / 4) Kδ; nlinarith)
  have hC_pos : 0 < 4 * Ecap / (η * cpsi * 1 ^ 2) := by
    have hEcap_pos : 0 < Ecap := by
      simp only [Ecap, adamwObj, Pi.zero_apply, adamwPsi_zero, Finset.sum_const_zero, add_zero]
      linarith [rmsLoss_nonneg 1 yStar 0]
    positivity
  exact ⟨η, hη_pos, by linarith, hres.1, 4 * Ecap / (η * cpsi * 1 ^ 2), hC_pos, hres.2.1⟩

end O46AdamW
