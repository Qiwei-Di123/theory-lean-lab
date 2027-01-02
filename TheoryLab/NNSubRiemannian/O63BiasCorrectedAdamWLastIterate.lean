import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O62BiasCorrectedAdamW

/-!
# O63 (`O-5` × `O-3` | `O46 × O62`):
# Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `AdamW`:
# `(ε_a λ)`-Strong Convexity of `Ψ_{λ,ε_a}`, Box-Local `μ`-PL & Smooth-Convex Discharge,
# Non-Commuting Quadratic & Non-Convex `L` Witnesses, and Non-PL Saddle Counterexample

Closes the last-iterate linear convergence and bounded-gradient-on-box gaps left open by
`O46AdamWRmsNormEpsNonlinear` (`O-5`) and `O62BiasCorrectedAdamW` (`O-5 × O-3`):

1. **Exact `(ε_a λ)`-Strong Convexity of `adamwPsi` on `(-1/λ, 1/λ)`
   (`adamwPsiDeriv_sub_linear_mono`, `adamwPsi_strongly_convex_lower`,
    `adamwObj_strongly_convex_of_convex`, `adamwObj_pl_and_qg_of_strongly_convex`)**:
   - Proves `h(s) = adamwPsiDeriv lam εa s - εa * lam * s` is globally monotone on `(-1/λ, 1/λ)`
     and integrates via `monotoneOn_of_deriv_nonneg` to the exact lower quadratic bound
     `adamwPsi lam εa y ≥ adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) + (εa * lam / 2) * (y - x)^2`.
   - Hence ANY convex loss `L` (even with singular Hessian!) yields an `(ε_a λ)`-strongly convex
     composite objective `Φ = L + ∑ Ψ_{λ,ε_a}` satisfying exact `(ε_a λ)`-PL and quadratic growth
     around its unique global minimizer `w* ∈ (-1/λ, 1/λ)^d`!
2. **Box-Local `μ`-PL Last-Iterate Linear Convergence of Full Stateful Bias-Corrected `AdamW`
   (`bcAdamW_last_iterate_linear_conv`)**:
   - Removes `O62`'s global `ℝ^d` gradient bound requirement (`hg_bound`, `hg_lip`, `hL_smooth`,
     and `hPL` are only needed on the compact invariant box `[-R', R']^d`, unlocking ALL `C²`
     quadratics and unbounded-gradient convex/non-convex losses!).
   - Using the shifted Lyapunov potential `F_t = (Φ(w_t) - Φ_*) + (1 + α) X_t` with
     `α = min ((1 - β₁)/3) (min ((1 - β₂)/3) 1)` and `ρ = max (1 - η μ cpsi / 2) (1 / (1 + α)) < 1`,
     proves exact geometric decay `F_t ≤ ρ^t * (Φ(w₀) - Φ_*)` for ALL `β₁, β₂ ∈ [0, 1)`, `lam > 0`,
     `ε_a > 0`, ZERO `hη_init`, and ZERO `β₁² < β₂`:
     - barrier trapping `∀ t i, |w_t i| < R < 1 / lam`,
     - `Φ(w_t) - Φ_* ≤ ρ^t * (Φ(w₀) - Φ_*)`,
     - `‖m̂_{t+1} - g_t‖₂² ≤ C_m ρ^{t+1}`, `‖v̂_{t+1} - g_t²‖₂² ≤ C_v ρ^{t+1}`,
     - `‖w_t - w*‖₂² ≤ (2 / μ_q) * ρ^t * (Φ(w₀) - Φ_*) → 0` under quadratic growth!
3. **Convex-Loss Strong-Convexity & `μ`-PL Pipeline
   (`adamwObj_strongly_convex_of_convex` + `adamwObj_pl_and_qg_of_strongly_convex` + `bcAdamW_last_iterate_linear_conv`)**:
   - For ANY nonnegative smooth convex `L` on `[-R', R']^d`, `Φ` is automatically `(ε_a λ)`-strongly
     convex, yielding `(ε_a λ)`-PL and quadratic growth around any stationary point `w* ∈ (-1/λ, 1/λ)^d`.
4. **Sharp Non-PL Saddle Counterexample & Concrete Witnesses
   (`bcAdamW_non_pl_saddle_counterexample`, `o63_last_iterate_linear_witness`)**:
   - `L(w) = 1 + cos(w₀)`, `λ = 1/10, ε_a = 1`: from `w₀ = 0`, `bcAdamWTraj` stays stuck at `0`
     forever (`Φ(0) = 2`) for ALL `β₁, β₂ ∈ [0, 1), η > 0`, strictly above `Φ(2) < 3/2 < 2`!
   - Non-commuting `2×2` SPD quadratic `L(w) = ½ ‖A w - b‖₂²` (`A = [[2, 1], [1, 1]], b = (3, 1)`):
     unbounded globally, yet `bcAdamWTraj` converges last-iterate linearly to the unique `w*`.
   - Truly **non-convex** `1D` loss `L(w) = 1 + ½ w₀² + ½ sin(2 w₀)` (`L''(π/4) = -1 < 0`!) with
     `λ = 1, ε_a = 2`: `Ψ'' ≥ 2` overwhelms `L'' ≥ -1`, making `Φ` globally `1`-strongly convex
     so `bcAdamWTraj` converges last-iterate linearly to the unique global minimum `w* ∈ (-1, 1)`!
-/

open scoped BigOperators
open Real Filter Topology Set
open O46AdamW
open TheoryLab.NNSubRiemannian.O62BCAdamW

namespace TheoryLab.NNSubRiemannian.O63BCAdamWLastIterate

/-! ### 1. Exact `(ε_a λ)`-Strong Convexity of `adamwPsi` & Composite `μ`-PL -/

private lemma adamwPsiDeriv_eq_pos {lam εa x : ℝ} (hx : 0 ≤ x) :
    adamwPsiDeriv lam εa x = εa * lam * x / (1 - lam * x) := by
  unfold adamwPsiDeriv; rw [abs_of_nonneg hx]

private lemma adamwPsiDeriv_sub_linear_monoOn_Ico {lam εa : ℝ} (hlam : 0 < lam) (hεa : 0 < εa) :
    MonotoneOn (fun x => adamwPsiDeriv lam εa x - εa * lam * x) (Ico 0 (1 / lam)) := by
  intro x hx y hy hxy
  have h1x : 0 < 1 - lam * x := by
    have := mul_lt_mul_of_pos_left hx.2 hlam; field_simp [hlam.ne'] at this; linarith
  have h1y : 0 < 1 - lam * y := by
    have := mul_lt_mul_of_pos_left hy.2 hlam; field_simp [hlam.ne'] at this; linarith
  dsimp only []
  rw [adamwPsiDeriv_eq_pos hx.1, adamwPsiDeriv_eq_pos hy.1]
  have heq : ∀ z : ℝ, 1 - lam * z ≠ 0 →
      εa * lam * z / (1 - lam * z) - εa * lam * z = εa * lam ^ 2 * z ^ 2 / (1 - lam * z) :=
    fun z hz => by field_simp [hz]; ring
  rw [heq x h1x.ne', heq y h1y.ne']
  calc εa * lam ^ 2 * x ^ 2 / (1 - lam * x)
      ≤ εa * lam ^ 2 * y ^ 2 / (1 - lam * x) := by
        refine div_le_div_of_nonneg_right ?_ h1x.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy 2) (by positivity)
    _ ≤ εa * lam ^ 2 * y ^ 2 / (1 - lam * y) := by
        refine div_le_div_of_nonneg_left (by positivity) h1y (by nlinarith)

/-- `s ↦ adamwPsiDeriv lam εa s - εa * lam * s` is globally monotone on `(-1/λ, 1/λ)`. -/
theorem adamwPsiDeriv_sub_linear_mono {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) (hxy : x ≤ y) :
    εa * lam * (y - x) ≤ adamwPsiDeriv lam εa y - adamwPsiDeriv lam εa x := by
  have hmono := adamwPsiDeriv_sub_linear_monoOn_Ico hlam hεa
  have hf_odd : ∀ z, adamwPsiDeriv lam εa (-z) - εa * lam * (-z) =
      -(adamwPsiDeriv lam εa z - εa * lam * z) := fun z => by
    rw [adamwPsiDeriv_neg]; ring
  have hle : adamwPsiDeriv lam εa x - εa * lam * x ≤ adamwPsiDeriv lam εa y - εa * lam * y := by
    rcases le_or_gt 0 x with hx0 | hx0
    · exact hmono ⟨hx0, (abs_lt.mp hx).2⟩ ⟨le_trans hx0 hxy, (abs_lt.mp hy).2⟩ hxy
    · rcases le_or_gt 0 y with hy0 | hy0
      · have h1 := hmono ⟨le_rfl, div_pos one_pos hlam⟩ ⟨by linarith, by linarith [(abs_lt.mp hx).1]⟩ (by linarith : (0 : ℝ) ≤ -x)
        have h2 := hmono ⟨le_rfl, div_pos one_pos hlam⟩ ⟨hy0, (abs_lt.mp hy).2⟩ hy0
        have hz : adamwPsiDeriv lam εa 0 - εa * lam * 0 = 0 := by simp [adamwPsiDeriv_zero]
        dsimp only [] at h1 h2
        rw [hz] at h1 h2; rw [hf_odd] at h1; linarith
      · have h1 := hmono ⟨by linarith, by linarith [(abs_lt.mp hy).1]⟩ ⟨by linarith, by linarith [(abs_lt.mp hx).1]⟩ (by linarith : -y ≤ -x)
        dsimp only [] at h1
        rw [hf_odd, hf_odd] at h1; linarith
  linarith

/-- **Exact `(ε_a λ)`-Strong Convexity of `adamwPsi` on `(-1/λ, 1/λ)`**. -/
theorem adamwPsi_strongly_convex_lower {lam εa x y : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hx : |x| < 1 / lam) (hy : |y| < 1 / lam) :
    adamwPsi lam εa x + adamwPsiDeriv lam εa x * (y - x) + (εa * lam / 2) * (y - x) ^ 2 ≤
      adamwPsi lam εa y := by
  set φ : ℝ → ℝ := fun z =>
    adamwPsi lam εa z - adamwPsi lam εa x - adamwPsiDeriv lam εa x * (z - x) -
      (εa * lam / 2) * (z - x) ^ 2
  have hφd : ∀ z : ℝ, |z| < 1 / lam →
      HasDerivAt φ (adamwPsiDeriv lam εa z - adamwPsiDeriv lam εa x - εa * lam * (z - x)) z :=
    fun z hz => by
      have h1 := hasDerivAt_adamwPsi hlam hεa hz
      have h2 : HasDerivAt (fun t : ℝ => adamwPsiDeriv lam εa x * (t - x))
          (adamwPsiDeriv lam εa x) z := by
        simpa using ((hasDerivAt_id z).sub_const x).const_mul (adamwPsiDeriv lam εa x)
      have h3 : HasDerivAt (fun t : ℝ => (εa * lam / 2) * (t - x) ^ 2)
          (εa * lam * (z - x)) z := by
        convert (((hasDerivAt_id z).sub_const x).pow 2).const_mul (εa * lam / 2) using 1
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
      exact (((h1.sub_const _).sub h2).sub h3)
  have hmem : ∀ z : ℝ, z ∈ uIcc x y → |z| < 1 / lam := fun z hz => by
    rw [abs_lt] at hx hy ⊢
    rcases le_total x y with hxy | hyx
    · rw [uIcc_of_le hxy] at hz; exact ⟨by linarith [hx.1, hz.1], by linarith [hy.2, hz.2]⟩
    · rw [uIcc_of_ge hyx] at hz; exact ⟨by linarith [hy.1, hz.1], by linarith [hx.2, hz.2]⟩
  have hφ0 : φ x = 0 := by simp [φ]
  rcases le_total x y with hxy | hyx
  · have hmono : MonotoneOn φ (Icc x y) :=
      monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (fun z hz => (hφd z (hmem z (by rwa [uIcc_of_le hxy]))).continuousAt.continuousWithinAt)
        (fun z hz => (hφd z (hmem z (by rw [uIcc_of_le hxy]; exact interior_subset hz))).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          have hzI : z ∈ Icc x y := interior_subset hz
          have hz_abs := hmem z (by rwa [uIcc_of_le hxy])
          rw [(hφd z hz_abs).deriv]
          linarith [adamwPsiDeriv_sub_linear_mono hlam hεa hx hz_abs hzI.1])
    have h0 := hmono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    rw [hφ0] at h0; dsimp only [φ] at h0; linarith
  · have hanti : AntitoneOn φ (Icc y x) :=
      antitoneOn_of_deriv_nonpos (convex_Icc y x)
        (fun z hz => (hφd z (hmem z (by rwa [uIcc_of_ge hyx]))).continuousAt.continuousWithinAt)
        (fun z hz => (hφd z (hmem z (by rw [uIcc_of_ge hyx]; exact interior_subset hz))).differentiableAt.differentiableWithinAt)
        (fun z hz => by
          have hzI : z ∈ Icc y x := interior_subset hz
          have hz_abs := hmem z (by rwa [uIcc_of_ge hyx])
          rw [(hφd z hz_abs).deriv]
          linarith [adamwPsiDeriv_sub_linear_mono hlam hεa hz_abs hx hzI.2])
    have h0 := hanti ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    rw [hφ0] at h0; dsimp only [φ] at h0; linarith

/-- **Exact `μ`-PL & Quadratic Growth from `μ`-Strong Convexity of `Φ` on `(-1/λ, 1/λ)^d`**:
If `Φ(w') ≥ Φ(w) + ⟨∇Φ(w), w' - w⟩ + (μ / 2) ‖w' - w‖₂²` and `w*` minimizes `Φ` on `(-1/λ, 1/λ)^d`
with `∇Φ(w*) = 0`, then `2 μ (Φ(w) - Φ(w*)) ≤ ‖∇Φ(w)‖₂²` AND `(μ / 2) ‖w - w*‖₂² ≤ Φ(w) - Φ(w*)`. -/
theorem adamwObj_pl_and_qg_of_strongly_convex {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {lam εa μ : ℝ} {wStar : Fin d → ℝ}
    (hμ : 0 < μ)
    (hsc : ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      adamwObj L lam εa w + vecDot (adamwObjGrad g lam εa w) (w' - w) +
        (μ / 2) * vecNormSq (w' - w) ≤ adamwObj L lam εa w')
    (hwStar : ∀ i, |wStar i| < 1 / lam)
    (hstat : adamwObjGrad g lam εa wStar = 0) :
    (∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar) ∧
    (∀ w, (∀ i, |w i| < 1 / lam) →
      2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
        vecNormSq (adamwObjGrad g lam εa w)) := by
  have hqg : ∀ w, (∀ i, |w i| < 1 / lam) →
      (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar :=
    fun w hw => by
      have h := hsc wStar w hwStar hw
      rw [hstat] at h
      have hdot : vecDot (0 : Fin d → ℝ) (w - wStar) = 0 := by simp [vecDot]
      rw [hdot] at h; linarith
  have hmin : ∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w :=
    fun w hw => by linarith [hqg w hw, mul_nonneg (div_nonneg hμ.le (by norm_num : (0 : ℝ) ≤ 2)) (vecNormSq_nonneg (w - wStar))]
  have hpl : ∀ w, (∀ i, |w i| < 1 / lam) →
      2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
        vecNormSq (adamwObjGrad g lam εa w) := fun w hw => by
    have h := hsc w wStar hw hwStar
    have hcs : ∀ i : Fin d, 0 ≤ (adamwObjGrad g lam εa w i + μ * (wStar i - w i)) ^ 2 / (2 * μ) :=
      fun _ => div_nonneg (sq_nonneg _) (by positivity)
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d))) fun i _ => hcs i
    have hyoung : 0 ≤ (1 / (2 * μ)) * vecNormSq (adamwObjGrad g lam εa w) +
        vecDot (adamwObjGrad g lam εa w) (wStar - w) + (μ / 2) * vecNormSq (wStar - w) := by
      have heq : (1 / (2 * μ)) * vecNormSq (adamwObjGrad g lam εa w) +
          vecDot (adamwObjGrad g lam εa w) (wStar - w) + (μ / 2) * vecNormSq (wStar - w) =
          ∑ i : Fin d, (adamwObjGrad g lam εa w i + μ * (wStar i - w i)) ^ 2 / (2 * μ) := by
        simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hμ.ne']; ring
      rw [heq]; exact hsum
    have hmul : adamwObj L lam εa w - adamwObj L lam εa wStar ≤
        (1 / (2 * μ)) * vecNormSq (adamwObjGrad g lam εa w) := by linarith
    have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * μ by positivity)
    field_simp [hμ.ne'] at this; linarith
  exact ⟨hmin, hqg, hpl⟩

/-- **Convex `L` ⇒ `(ε_a λ)`-Strongly Convex `adamwObj`**:
`L(w') ≥ L(w) + ⟨g(w), w' - w⟩` on `(-1/λ, 1/λ)^d` automatically yields `(ε_a λ)`-strong convexity! -/
lemma adamwObj_strongly_convex_of_convex {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {lam εa : ℝ} (hlam : 0 < lam) (hεa : 0 < εa)
    (hconv : ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      L w + vecDot (g w) (w' - w) ≤ L w') :
    ∀ w w', (∀ i, |w i| < 1 / lam) → (∀ i, |w' i| < 1 / lam) →
      adamwObj L lam εa w + vecDot (adamwObjGrad g lam εa w) (w' - w) +
        (εa * lam / 2) * vecNormSq (w' - w) ≤ adamwObj L lam εa w' := fun w w' hw hw' => by
  have h1 := hconv w w' hw hw'
  have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
    adamwPsi_strongly_convex_lower hlam hεa (hw i) (hw' i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  unfold vecDot at h1
  unfold adamwObj adamwObjGrad vecDot vecNormSq
  have hdot : ∑ i : Fin d, (g w i + adamwPsiDeriv lam εa (w i)) * (w' - w) i =
      ∑ i : Fin d, g w i * (w' - w) i + ∑ i : Fin d, adamwPsiDeriv lam εa (w i) * (w' i - w i) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply]; ring
  simp only [Pi.sub_apply] at h1 hdot ⊢
  rw [hdot]; linarith

/-! ### 2. Box-Local `μ`-PL Last-Iterate Linear Convergence of Bias-Corrected `AdamW` -/

set_option maxHeartbeats 800000 in
/-- **Last-Iterate Linear Convergence of Kingma–Ba Bias-Corrected Stateful `AdamW`**:
On the compact invariant box `[-R', R']^d` (`R = adamwBarrierRadius lam εa (Φ(w₀) + 1)`,
`R' = (R + 1/lam) / 2`), requiring smoothness, gradient bound `G`, Lipschitz gradient `Lg`,
and `μ`-PL ONLY on `[-R', R']^d` (NO global `ℝ^d` bounded-gradient assumption, NO `hη_init`,
NO `β₁² < β₂`!), proves exact geometric contraction `F_t ≤ ρ^t * (Φ(w₀) - Φ_*)` (`0 < ρ < 1`)
for `Φ(w_t) - Φ_*`, both bias-corrected EMA tracking errors, and (under quadratic growth)
`‖w_t - w*‖₂² → 0`! -/
theorem bcAdamW_last_iterate_linear_conv {d : ℕ}
    {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    {β₁ β₂ lam εa G Lg μ ΦStar η : ℝ} {w₀ : Fin d → ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hLg : 0 ≤ Lg) (hμ : 0 < μ)
    (hL_nn : ∀ w, (∀ i, |w i| < 1 / lam) → 0 ≤ L w)
    (hΦ_ge : ∀ w, (∀ i, |w i| < 1 / lam) → ΦStar ≤ adamwObj L lam εa w)
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (hη_pos : 0 < η) :
    let Ecap := adamwObj L lam εa w₀ + 1
    let R := adamwBarrierRadius lam εa Ecap
    let R' := (R + 1 / lam) / 2
    let LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
    let Bpsi := εa * lam * R / (1 - lam * R)
    let Gmax := max G Bpsi
    let cpsi := εa / (Gmax + εa) ^ 2
    let cs := εa ^ 3 / (Gmax + εa) ^ 2
    let Kδ := 1 / cpsi + 1
    let Cq := (12 * Kδ / (εa ^ 2 * (1 - β₁) ^ 2) +
               48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - β₂) ^ 2)) * Lg ^ 2
    let α := min ((1 - β₁) / 3) (min ((1 - β₂) / 3) 1)
    let ρ := max (1 - η * μ * cpsi / 2) (1 / (1 + α))
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ G) →
    (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
      vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w)) →
    (∀ w, (∀ i, |w i| < R) →
      2 * μ * (adamwObj L lam εa w - ΦStar) ≤ vecNormSq (adamwObjGrad g lam εa w)) →
    η * (1 + G / εa) ≤ R' - R →
    η * LPhi ≤ min 1 (cs / 4) →
    4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ →
    η * μ * cpsi ≤ 2 →
    let tr := bcAdamWTraj β₁ β₂ η lam εa g w₀
    let Am := 6 * η * Kδ / (εa ^ 2 * (1 - β₁))
    let Av := 6 * η * Kδ / (εa ^ 4 * (1 - β₂))
    0 < ρ ∧ ρ < 1 ∧
    (∀ t i, |(tr t).w i| < R) ∧
    (∀ t, adamwObj L lam εa (tr t).w - ΦStar ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      (1 / ((1 + α) * Am)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    (∀ t, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      (1 / ((1 + α) * Av)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) ∧
    Tendsto (fun t => adamwObj L lam εa (tr t).w) atTop (𝓝 ΦStar) := by
  intro Ecap R R' LPhi Bpsi Gmax cpsi cs Kδ Cq α ρ
    hL_smooth hg_bound hg_lip hPL hη_step hη_smooth hη_ema hη_pl tr Am Av
  have hPhi0_nn : 0 ≤ adamwObj L lam εa w₀ :=
    add_nonneg (hL_nn w₀ hw₀) (Finset.sum_nonneg fun i _ => adamwPsi_nonneg hlam hεa (hw₀ i))
  have hEcap_nn : 0 ≤ Ecap := by linarith
  obtain ⟨hR_pos, hR_lt, hPsiR_gt⟩ : 0 < R ∧ R < 1 / lam ∧ Ecap < adamwPsi lam εa R :=
    adamwBarrierRadius_bounds hlam hεa hEcap_nn
  have hRR' : R < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < 1 / lam := by dsimp only [R']; linarith
  have hR'_nn : 0 ≤ R' := by linarith
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have h1β₂ : 0 < 1 - β₂ := by linarith
  have hGmax_nn : 0 ≤ Gmax := le_trans hG (le_max_left _ _)
  have hcpsi_pos : 0 < cpsi := by positivity
  have hcs_pos : 0 < cs := by positivity
  have hKδ_pos : 0 < Kδ := by positivity
  have hAm_pos : 0 < Am := by positivity
  have hAv_pos : 0 < Av := by positivity
  have hCq_nn : 0 ≤ Cq := by positivity
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) one_pos)
  have hcs_eq : cs = εa ^ 2 * cpsi := by simp only [cs, cpsi]; ring
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (div_pos one_pos (by linarith)) (le_max_right _ _)
  have hρ_lt1 : ρ < 1 := max_lt (by linarith [mul_pos (mul_pos hη_pos hμ) hcpsi_pos])
    ((div_lt_one (by linarith)).mpr (by linarith))
  let wPrev : ℕ → Fin d → ℝ := fun t => match t with | 0 => w₀ | n + 1 => (tr n).w
  let gPrev : ℕ → Fin d → ℝ := fun t => g (wPrev t)
  let qPrev : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcAdamWExecDirAt β₁ β₂ lam εa n (tr n) (g (tr n).w)
  let errM : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcMHat β₁ tr (n + 1) - g (tr n).w
  let errV : ℕ → Fin d → ℝ := fun t => match t with
    | 0 => 0
    | n + 1 => bcVHat β₂ tr (n + 1) - vecSq (g (tr n).w)
  let X : ℕ → ℝ := fun t =>
    Am * vecNormSq (errM t) + Av * vecNormSq (errV t) + Cq * η ^ 3 * vecNormSq (qPrev t)
  let F : ℕ → ℝ := fun t => (adamwObj L lam εa (tr t).w - ΦStar) + (1 + α) * X t
  have hX_nn : ∀ t, 0 ≤ X t := fun t => by
    have := vecNormSq_nonneg (errM t); have := vecNormSq_nonneg (errV t)
    have := vecNormSq_nonneg (qPrev t); positivity
  have htrap : ∀ t, (∀ i, |(tr t).w i| < 1 / lam) → adamwObj L lam εa (tr t).w ≤ Ecap →
      ∀ i, |(tr t).w i| < R := fun t hlt hEt i => by
    have hsum_ge : adamwPsi lam εa ((tr t).w i) ≤ ∑ j : Fin d, adamwPsi lam εa ((tr t).w j) :=
      Finset.single_le_sum (fun j _ => adamwPsi_nonneg hlam hεa (hlt j)) (Finset.mem_univ i)
    have hpsi_lt : adamwPsi lam εa ((tr t).w i) < adamwPsi lam εa R := by
      have := hL_nn (tr t).w hlt
      linarith [show adamwObj L lam εa (tr t).w = L (tr t).w + ∑ j, adamwPsi lam εa ((tr t).w j) from rfl]
    by_contra hge; push_neg at hge
    have heq_abs : adamwPsi lam εa ((tr t).w i) = adamwPsi lam εa |(tr t).w i| := by
      unfold adamwPsi; simp
    have hmono := (adamwPsi_strictMonoOn hlam hεa).monotoneOn
      ⟨hR_pos.le, hR_lt⟩ ⟨abs_nonneg _, hlt i⟩ hge
    linarith
  have hF0 : F 0 = adamwObj L lam εa w₀ - ΦStar := by
    simp [F, X, tr, bcAdamWTraj, errM, errV, qPrev, vecNormSq_zero]
  have hw0_R : ∀ i, |(tr 0).w i| < R := htrap 0 hw₀ (by simp [tr, bcAdamWTraj, Ecap])
  -- Box-local `mHat, vHat` bound propagated cleanly along the induction!
  have hmv_ind : ∀ t, (∀ k ≤ t, ∀ i, |(tr k).w i| ≤ R') →
      ∀ i, |bcMHat β₁ tr (t + 1) i| ≤ G ∧ 0 ≤ bcVHat β₂ tr (t + 1) i := by
    intro t hk i
    have hmv_all : ∀ k ≤ t, ∀ j,
        |(tr (k + 1)).m j| ≤ (1 - β₁ ^ (k + 1)) * G ∧
        0 ≤ (tr (k + 1)).v j ∧ (tr (k + 1)).v j ≤ (1 - β₂ ^ (k + 1)) * G ^ 2 := by
      intro k; induction k with
      | zero =>
        intro h0 j
        have hg0 := hg_bound w₀ (hk 0 h0) j
        simp only [tr, bcAdamWTraj, bcAdamWStepAt, Pi.zero_apply, mul_zero, zero_add, pow_one]
        exact ⟨by rw [abs_mul, abs_of_nonneg h1β₁.le]; exact mul_le_mul_of_nonneg_left hg0 h1β₁.le,
          mul_nonneg h1β₂.le (sq_nonneg _),
          by rw [show (g w₀ j) ^ 2 = |g w₀ j| ^ 2 from (sq_abs _).symm]
             exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hg0 2) h1β₂.le⟩
      | succ s ih =>
        intro hs j
        obtain ⟨hm_s, hv0_s, _⟩ := ih (by omega) j
        have hgs := hg_bound (tr (s + 1)).w (hk (s + 1) hs) j
        simp only [tr, bcAdamWTraj, bcAdamWStepAt]
        constructor
        · calc |β₁ * (tr (s + 1)).m j + (1 - β₁) * g (tr (s + 1)).w j|
              ≤ |β₁ * (tr (s + 1)).m j| + |(1 - β₁) * g (tr (s + 1)).w j| := abs_add_le _ _
            _ = β₁ * |(tr (s + 1)).m j| + (1 - β₁) * |g (tr (s + 1)).w j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg h1β₁.le]
            _ ≤ β₁ * ((1 - β₁ ^ (s + 1)) * G) + (1 - β₁) * G :=
                add_le_add (mul_le_mul_of_nonneg_left hm_s hβ₁0) (mul_le_mul_of_nonneg_left hgs h1β₁.le)
            _ = (1 - β₁ ^ (s + 2)) * G := by rw [pow_succ]; ring
        · exact ⟨add_nonneg (mul_nonneg hβ₂0 hv0_s) (mul_nonneg h1β₂.le (sq_nonneg _)), by
            have := (ih (by omega) j).2.2
            have hsq : (g (tr (s + 1)).w j) ^ 2 ≤ G ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgs 2
            calc β₂ * (tr (s + 1)).v j + (1 - β₂) * (g (tr (s + 1)).w j) ^ 2
                ≤ β₂ * ((1 - β₂ ^ (s + 1)) * G ^ 2) + (1 - β₂) * G ^ 2 :=
                  add_le_add (mul_le_mul_of_nonneg_left this hβ₂0) (mul_le_mul_of_nonneg_left hsq h1β₂.le)
              _ = (1 - β₂ ^ (s + 2)) * G ^ 2 := by rw [pow_succ]; ring⟩
    obtain ⟨hm_t, hv0_t, _⟩ := hmv_all t le_rfl i
    have hd1 := one_sub_pow_succ_pos hβ₁0 hβ₁1 t
    have hd2 := one_sub_pow_succ_pos hβ₂0 hβ₂1 t
    exact ⟨by simp only [bcMHat, abs_div, abs_of_pos hd1]; exact (div_le_iff₀ hd1).mpr (by linarith),
      div_nonneg hv0_t hd2.le⟩
  have hstrong : ∀ s, (∀ k ≤ s, ∀ i, |(tr k).w i| < R) ∧
      F s ≤ ρ ^ s * (adamwObj L lam εa w₀ - ΦStar) := by
    intro s; induction s with
    | zero => exact ⟨fun k hk => by cases Nat.le_zero.mp hk; exact hw0_R, by simp [hF0]⟩
    | succ s ihs =>
          obtain ⟨hwR_all, hFs_le⟩ := ihs
          have hwR : ∀ i, |(tr s).w i| < R := hwR_all s le_rfl
          have hwR'_all : ∀ k ≤ s, ∀ i, |(tr k).w i| ≤ R' :=
            fun k hk i => (hwR_all k hk i).le.trans hRR'.le
          have hmv := hmv_ind s hwR'_all
          set w := (tr s).w
          set w' := (tr (s + 1)).w
          set mHat := bcMHat β₁ tr (s + 1)
          set vHat := bcVHat β₂ tr (s + 1)
          set gt := g w
          set sDir : Fin d → ℝ := fun i => lam * w i + adamwShrink εa (gt i)
          set qDir : Fin d → ℝ := bcAdamWExecDirAt β₁ β₂ lam εa s (tr s) gt
          set δDir : Fin d → ℝ := fun i => mHat i / (Real.sqrt (vHat i) + εa) - adamwShrink εa (gt i)
          set gPhi : Fin d → ℝ := adamwObjGrad g lam εa w
          have hw_R' : ∀ i, |w i| ≤ R' := hwR'_all s le_rfl
          have hq_split : ∀ i, qDir i = sDir i + δDir i := fun i => by
            simp only [qDir, sDir, δDir, mHat, vHat, bcMHat, bcVHat, bcAdamWExecDirAt, tr,
              bcAdamWTraj, bcAdamWStepAt]; ring
          have hw'_eq : ∀ i, w' i = w i - η * qDir i := fun i => by
            simp only [w', qDir, tr, bcAdamWTraj, bcAdamWStepAt, bcAdamWExecDirAt]; ring
          have hw_diff : ∀ i, w' i - w i = -η * qDir i := fun i => by linarith [hw'_eq i]
          have hw_diff_prev : ∀ i : Fin d, w i - wPrev s i = -η * qPrev s i := by
            cases s with
            | zero => intro i; simp [w, wPrev, tr, bcAdamWTraj, qPrev]
            | succ n => intro i; simp only [w, wPrev, qPrev, tr, bcAdamWTraj, bcAdamWStepAt, bcAdamWExecDirAt]; ring
          have hq_abs : ∀ i, |qDir i| ≤ 1 + G / εa := fun i => by
            have hw1 : lam * |w i| ≤ 1 := by
              have := mul_lt_mul_of_pos_left (lt_trans (hwR i) hR_lt) hlam
              field_simp [hlam.ne'] at this; linarith
            have hm1 : |mHat i| ≤ G := (hmv i).1
            have hv1 : 0 ≤ vHat i := (hmv i).2
            have hden_v : 0 < Real.sqrt (vHat i) + εa := by linarith [Real.sqrt_nonneg (vHat i)]
            have hdiv : |mHat i / (Real.sqrt (vHat i) + εa)| ≤ G / εa := by
              rw [abs_div, abs_of_pos hden_v]
              exact (div_le_div_of_nonneg_right hm1 hden_v.le).trans
                (div_le_div_of_nonneg_left hG hεa (by linarith [Real.sqrt_nonneg (vHat i)]))
            calc |lam * w i + mHat i / (Real.sqrt (vHat i) + εa)|
                ≤ |lam * w i| + |mHat i / (Real.sqrt (vHat i) + εa)| := abs_add_le _ _
              _ = lam * |w i| + |mHat i / (Real.sqrt (vHat i) + εa)| := by rw [abs_mul, abs_of_pos hlam]
              _ ≤ 1 + G / εa := by linarith
          have hw'_R' : ∀ i, |w' i| ≤ R' := fun i => by
            rw [hw'_eq i]
            calc |w i - η * qDir i| ≤ |w i| + |η * qDir i| := abs_sub _ _
              _ = |w i| + η * |qDir i| := by rw [abs_mul, abs_of_pos hη_pos]
              _ ≤ R + η * (1 + G / εa) := add_le_add (hwR i).le (mul_le_mul_of_nonneg_left (hq_abs i) hη_pos.le)
              _ ≤ R' := by linarith [hη_step]
          have hw'_lt : ∀ i, |w' i| < 1 / lam := fun i => lt_of_le_of_lt (hw'_R' i) hR'_lt
          have hPhi_step : adamwObj L lam εa w' - adamwObj L lam εa w ≤
              -η * vecDot gPhi qDir + (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
            have hL_up := hL_smooth w w' hw_R' hw'_R'
            have hPsi_up : ∑ i : Fin d, adamwPsi lam εa (w' i) ≤
                ∑ i : Fin d, (adamwPsi lam εa (w i) + adamwPsiDeriv lam εa (w i) * (w' i - w i) +
                  ((εa * lam / (1 - lam * R') ^ 2) / 2) * (w' i - w i) ^ 2) :=
              Finset.sum_le_sum fun i _ =>
                adamwPsi_smooth_upper hlam hεa hR'_nn hR'_lt (hw_R' i) (hw'_R' i)
            have hdiff_dot : vecDot gt (w' - w) +
                ∑ i : Fin d, adamwPsiDeriv lam εa (w i) * (w' i - w i) = -η * vecDot gPhi qDir := by
              simp only [vecDot, gPhi, adamwObjGrad, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [hw_diff i]; ring
            have hdiff_sq : vecNormSq (w' - w) = η ^ 2 * vecNormSq qDir := by
              simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [hw_diff i]; ring
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hPsi_up
            change (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) ≤ _
            rw [show (L w' + ∑ i, adamwPsi lam εa (w' i)) - (L w + ∑ i, adamwPsi lam εa (w i)) =
              (L w' - L w) + (∑ i, adamwPsi lam εa (w' i) - ∑ i, adamwPsi lam εa (w i)) by ring]
            have hsq_eq : ∑ i : Fin d, (w' i - w i) ^ 2 = vecNormSq (w' - w) := rfl
            rw [hsq_eq] at hPsi_up
            have hLPhi_sq : ((Lg / 2) + (εa * lam / (1 - lam * R') ^ 2) / 2) * vecNormSq (w' - w) =
                (η ^ 2 * LPhi / 2) * vecNormSq qDir := by
              rw [hdiff_sq]; simp only [LPhi]; ring
            linarith [hL_up, hPsi_up, hdiff_dot, hLPhi_sq]
          have hs_lip : vecNormSq sDir ≤ (1 / εa ^ 2) * vecNormSq gPhi := by
            simp only [vecNormSq, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
            have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w hw_R' i) (le_max_left _ _)
            have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
              rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
            have hlip := (adamwShrink_lip_and_coercive hεa hb1 hb2).1
            rw [show adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i by
                  rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring,
                show gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i by simp only [gPhi, adamwObjGrad]; ring] at hlip
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
            rw [sq_abs, mul_pow, div_pow, one_pow, sq_abs] at hsq; exact hsq
          have hdot_low : vecDot gPhi qDir ≥
              (cpsi / 4) * vecNormSq gPhi + (cs / 2) * vecNormSq sDir - (1 / cpsi) * vecNormSq δDir := by
            have hcore : vecDot gPhi sDir ≥ cpsi * vecNormSq gPhi := by
              simp only [vecDot, vecNormSq, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              have hwi : |w i| < 1 / lam := lt_trans (hwR i) hR_lt
              have hb1 : |gt i| ≤ Gmax := le_trans (hg_bound w hw_R' i) (le_max_left _ _)
              have hb2 : |-adamwPsiDeriv lam εa (w i)| ≤ Gmax := by
                rw [abs_neg]; exact le_trans (abs_adamwPsiDeriv_le hlam hεa hR_lt (hwR i).le) (le_max_right _ _)
              have hco := (adamwShrink_lip_and_coercive hεa hb1 hb2).2
              rw [show adamwShrink εa (gt i) - adamwShrink εa (-adamwPsiDeriv lam εa (w i)) = sDir i by
                    rw [adamwShrink_neg, adamwShrink_adamwPsiDeriv hlam hεa hwi]; simp only [sDir]; ring,
                  show gt i - (-adamwPsiDeriv lam εa (w i)) = gPhi i by simp only [gPhi, adamwObjGrad]; ring] at hco
              linarith [show sDir i * gPhi i = gPhi i * sDir i by ring]
            have hyoung : -vecDot gPhi δDir ≤ (cpsi / 4) * vecNormSq gPhi + (1 / cpsi) * vecNormSq δDir := by
              simp only [vecDot, vecNormSq, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun i _ => ?_
              have hnn : 0 ≤ (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i := by
                rw [show (cpsi / 4) * (gPhi i) ^ 2 + (1 / cpsi) * (δDir i) ^ 2 + gPhi i * δDir i =
                  (cpsi * gPhi i + 2 * δDir i) ^ 2 / (4 * cpsi) by field_simp [hcpsi_pos.ne']; ring]
                exact div_nonneg (sq_nonneg _) (by positivity)
              linarith only [hnn]
            have hsplit : vecDot gPhi qDir = vecDot gPhi sDir + vecDot gPhi δDir := by
              simp only [vecDot, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [hq_split i]; ring
            have hcs_s : cs * vecNormSq sDir ≤ cpsi * vecNormSq gPhi := by
              rw [hcs_eq]
              have := mul_le_mul_of_nonneg_left hs_lip (show 0 ≤ εa ^ 2 * cpsi by positivity)
              have hcancel : εa ^ 2 * cpsi * (1 / εa ^ 2 * vecNormSq gPhi) = cpsi * vecNormSq gPhi := by
                field_simp [hεa.ne']
              linarith
            linarith
          have hq_sq : vecNormSq qDir ≤ 2 * vecNormSq sDir + 2 * vecNormSq δDir := by
            rw [show qDir = sDir + δDir from funext hq_split]; exact vecNormSq_add_le_two sDir δDir
          have hδ_sq : vecNormSq δDir ≤
              (2 / εa ^ 2) * vecNormSq (errM (s + 1)) + (2 / εa ^ 4) * vecNormSq (errV (s + 1)) :=
            adamw_step_tracking_diff_sq hεa (m := mHat) (v := vHat) (g := gt) (fun i => (hmv i).2)
          have hprev_R' : ∀ i : Fin d, |wPrev s i| ≤ R' := by
            cases s with
            | zero => exact hwR'_all 0 le_rfl
            | succ n => exact hwR'_all n (by omega)
          have hgl : vecNormSq (gPrev s - gt) ≤ Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s) := by
            have hl := hg_lip w (wPrev s) hw_R' hprev_R'
            have hd_sq : vecNormSq (wPrev s - w) = η ^ 2 * vecNormSq (qPrev s) := by
              simp only [vecNormSq, Pi.sub_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by
                have : wPrev s i - w i = η * qPrev s i := by linarith [hw_diff_prev i]
                rw [this]; ring
            rw [hd_sq] at hl; exact hl.trans_eq (by ring)
          have hm_drop : vecNormSq (errM (s + 1)) - vecNormSq (errM s) ≤
              -(1 - β₁) * vecNormSq (errM (s + 1)) +
                (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s)) := by
            obtain ⟨hγ₁0, hγ₁β⟩ := bcGamma_bounds hβ₁0 hβ₁1 s
            have hrec : errM (s + 1) = fun i => bcGamma β₁ s * (errM s i + (gPrev s - gt) i) := by
              funext i
              obtain ⟨hm_r, _⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
                hβ₁0 hβ₁1 hβ₂0 hβ₂1 g w₀ s i
              cases s with
              | zero =>
                simp only [errM, bcGamma_zero, zero_mul, Pi.sub_apply, sub_eq_zero]
                exact congrFun (bcAdamW_zero_initial_bias (η := η) (lam := lam) (εa := εa) hβ₁1 hβ₂1 g w₀).1 i
              | succ n => simp only [errM, gPrev, wPrev, Pi.sub_apply]; rw [hm_r]; ring
            have h1 := ema_tracking_sq_drop_le hγ₁0 hγ₁β hβ₁1 (errM s) (gPrev s - gt)
            rw [← hrec] at h1
            linarith [mul_le_mul_of_nonneg_left hgl (show 0 ≤ 2 / (1 - β₁) by positivity)]
          have hv_drop : vecNormSq (errV (s + 1)) - vecNormSq (errV s) ≤
              -(1 - β₂) * vecNormSq (errV (s + 1)) +
                (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s)) := by
            obtain ⟨hγ₂0, hγ₂β⟩ := bcGamma_bounds hβ₂0 hβ₂1 s
            have hrec : errV (s + 1) =
                fun i => bcGamma β₂ s * (errV s i + (vecSq (gPrev s) - vecSq gt) i) := by
              funext i
              obtain ⟨_, hv_r⟩ := bcAdamW_mHat_vHat_recurrence (η := η) (lam := lam) (εa := εa)
                hβ₁0 hβ₁1 hβ₂0 hβ₂1 g w₀ s i
              cases s with
              | zero =>
                simp only [errV, bcGamma_zero, zero_mul, Pi.sub_apply, sub_eq_zero]
                exact congrFun (bcAdamW_zero_initial_bias (η := η) (lam := lam) (εa := εa) hβ₁1 hβ₂1 g w₀).2 i
              | succ n => simp only [errV, vecSq, gPrev, wPrev, Pi.sub_apply]; rw [hv_r]; ring
            have h1 := ema_tracking_sq_drop_le hγ₂0 hγ₂β hβ₂1 (errV s) (vecSq (gPrev s) - vecSq gt)
            rw [← hrec] at h1
            have hsq_lip : vecNormSq (vecSq (gPrev s) - vecSq gt) ≤ 4 * G ^ 2 * vecNormSq (gPrev s - gt) := by
              simp only [vecNormSq, vecSq, Pi.sub_apply, Finset.mul_sum]
              refine Finset.sum_le_sum fun i _ => ?_
              have hsum_le : |gPrev s i + gt i| ≤ 2 * G :=
                le_trans (abs_add_le _ _) (by
                  have ha : |gPrev s i| ≤ G := hg_bound (wPrev s) hprev_R' i
                  linarith [hg_bound w hw_R' i])
              rw [show ((gPrev s i) ^ 2 - (gt i) ^ 2) ^ 2 = |gPrev s i + gt i| ^ 2 * (gPrev s i - gt i) ^ 2
                by rw [sq_abs]; ring]
              have hpow := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
              calc |gPrev s i + gt i| ^ 2 * (gPrev s i - gt i) ^ 2
                  ≤ (2 * G) ^ 2 * (gPrev s i - gt i) ^ 2 :=
                    mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
                _ = 4 * G ^ 2 * (gPrev s i - gt i) ^ 2 := by ring
            have htot : vecNormSq (vecSq (gPrev s) - vecSq gt) ≤
                4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s) :=
              hsq_lip.trans ((mul_le_mul_of_nonneg_left hgl (by positivity : 0 ≤ 4 * G ^ 2)).trans_eq (by ring))
            have hmul := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 2 / (1 - β₂))
            linarith only [h1, hmul]
          have hAm_cancel : Am * (1 - β₁) = 6 * η * Kδ / εa ^ 2 := by simp only [Am]; field_simp [h1β₁.ne']
          have hAv_cancel : Av * (1 - β₂) = 6 * η * Kδ / εa ^ 4 := by simp only [Av]; field_simp [h1β₂.ne']
          have hCq_cancel : Am * (2 / (1 - β₁)) * (Lg ^ 2 * η ^ 2) +
              Av * (2 / (1 - β₂)) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2) = Cq * η ^ 3 := by
            simp only [Am, Av, Cq]; field_simp [h1β₁.ne', h1β₂.ne']; ring
          have hsm1 : η * LPhi ≤ 1 := le_trans hη_smooth (min_le_left _ _)
          have hsm2 : η * LPhi ≤ cs / 4 := le_trans hη_smooth (min_le_right _ _)
          have hem1 : 4 * Cq * η ^ 2 ≤ cs / 4 := le_trans hη_ema (min_le_left _ _)
          have hem2 : 4 * Cq * η ^ 2 ≤ Kδ := le_trans hη_ema (min_le_right _ _)
          have h1 : (η ^ 2 * LPhi / 2 + 2 * Cq * η ^ 3) * vecNormSq qDir ≤
              (η ^ 2 * LPhi + 4 * Cq * η ^ 3) * (vecNormSq sDir + vecNormSq δDir) :=
            (mul_le_mul_of_nonneg_left hq_sq (by positivity)).trans_eq (by ring)
          have hcoef_s : η ^ 2 * LPhi + 4 * Cq * η ^ 3 ≤ η * cs / 2 := by
            linarith only [mul_le_mul_of_nonneg_left hsm2 hη_pos.le,
                           mul_le_mul_of_nonneg_left hem1 hη_pos.le]
          have hcoef_δ : η * (1 / cpsi) + η ^ 2 * LPhi + 4 * Cq * η ^ 3 ≤ 2 * η * Kδ := by
            linarith only [mul_le_mul_of_nonneg_left hsm1 hη_pos.le,
                           mul_le_mul_of_nonneg_left hem2 hη_pos.le,
                           show η * Kδ = η * (1 / cpsi) + η by change η * (1 / cpsi + 1) = _; ring]
          have hPhi_comb : (adamwObj L lam εa w' - adamwObj L lam εa w) + 2 * Cq * η ^ 3 * vecNormSq qDir ≤
              -(η * cpsi / 4) * vecNormSq gPhi + 2 * η * Kδ * vecNormSq δDir := by
            have hstep1 : -η * vecDot gPhi qDir ≤
                -(η * cpsi / 4) * vecNormSq gPhi - (η * cs / 2) * vecNormSq sDir +
                η * (1 / cpsi) * vecNormSq δDir := by
              linarith only [mul_le_mul_of_nonneg_left hdot_low hη_pos.le]
            linarith only [hPhi_step, h1, hstep1,
              mul_le_mul_of_nonneg_right hcoef_s (vecNormSq_nonneg sDir),
              mul_le_mul_of_nonneg_right hcoef_δ (vecNormSq_nonneg δDir)]
          have hm_mul := mul_le_mul_of_nonneg_left hm_drop hAm_pos.le
          have hv_mul := mul_le_mul_of_nonneg_left hv_drop hAv_pos.le
          rw [mul_add, show Am * (-(1 - β₁) * vecNormSq (errM (s + 1))) =
                -(Am * (1 - β₁)) * vecNormSq (errM (s + 1)) by ring, hAm_cancel] at hm_mul
          rw [mul_add, show Av * (-(1 - β₂) * vecNormSq (errV (s + 1))) =
                -(Av * (1 - β₂)) * vecNormSq (errV (s + 1)) by ring, hAv_cancel] at hv_mul
          have hq_cancel_mul :
              Am * (2 / (1 - β₁) * (Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s))) +
              Av * (2 / (1 - β₂) * (4 * G ^ 2 * Lg ^ 2 * η ^ 2 * vecNormSq (qPrev s))) =
              Cq * η ^ 3 * vecNormSq (qPrev s) := by
            linarith [congrArg (· * vecNormSq (qPrev s)) hCq_cancel]
          have hδ_mul := mul_le_mul_of_nonneg_left hδ_sq (show 0 ≤ 2 * η * Kδ by positivity)
          rw [show 2 * η * Kδ * (2 / εa ^ 2 * vecNormSq (errM (s + 1)) +
                2 / εa ^ 4 * vecNormSq (errV (s + 1))) =
              (4 * η * Kδ / εa ^ 2) * vecNormSq (errM (s + 1)) +
              (4 * η * Kδ / εa ^ 4) * vecNormSq (errV (s + 1)) by ring] at hδ_mul
          have hα_m : α * Am ≤ 2 * η * Kδ / εa ^ 2 := by
            have h := mul_le_mul_of_nonneg_right (min_le_left _ _ : α ≤ (1 - β₁) / 3) hAm_pos.le
            have heq : ((1 - β₁) / 3) * Am = 2 * η * Kδ / εa ^ 2 := by simp only [Am]; field_simp [h1β₁.ne']; ring
            linarith
          have hα_v : α * Av ≤ 2 * η * Kδ / εa ^ 4 := by
            have h := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _) : α ≤ (1 - β₂) / 3) hAv_pos.le
            have heq : ((1 - β₂) / 3) * Av = 2 * η * Kδ / εa ^ 4 := by simp only [Av]; field_simp [h1β₂.ne']; ring
            linarith
          have hα_q : α * (Cq * η ^ 3) ≤ Cq * η ^ 3 := by
            have h : α ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
            exact (mul_le_mul_of_nonneg_right h (mul_nonneg hCq_nn (pow_nonneg hη_pos.le 3))).trans_eq (one_mul _)
          have hE_raw : (adamwObj L lam εa w' - ΦStar) + (1 + α) * X (s + 1) ≤
              (adamwObj L lam εa w - ΦStar) - (η * cpsi / 4) * vecNormSq gPhi + X s := by
            have hq_next : qPrev (s + 1) = qDir := rfl
            have hX_next : (1 + α) * X (s + 1) =
                (1 + α) * (Am * vecNormSq (errM (s + 1)) + Av * vecNormSq (errV (s + 1)) +
                  Cq * η ^ 3 * vecNormSq qDir) := by simp only [X, hq_next]
            have hαX_le : α * (Am * vecNormSq (errM (s + 1)) + Av * vecNormSq (errV (s + 1)) +
                Cq * η ^ 3 * vecNormSq qDir) ≤
                (2 * η * Kδ / εa ^ 2) * vecNormSq (errM (s + 1)) +
                (2 * η * Kδ / εa ^ 4) * vecNormSq (errV (s + 1)) +
                Cq * η ^ 3 * vecNormSq qDir := by
              have := mul_le_mul_of_nonneg_right hα_m (vecNormSq_nonneg (errM (s + 1)))
              have := mul_le_mul_of_nonneg_right hα_v (vecNormSq_nonneg (errV (s + 1)))
              have := mul_le_mul_of_nonneg_right hα_q (vecNormSq_nonneg qDir)
              linarith
            have hX_s : X s = Am * vecNormSq (errM s) + Av * vecNormSq (errV s) + Cq * η ^ 3 * vecNormSq (qPrev s) := rfl
            have hAm_comb : -(6 * η * Kδ / εa ^ 2) * vecNormSq (errM (s + 1)) +
                (4 * η * Kδ / εa ^ 2) * vecNormSq (errM (s + 1)) =
                -(2 * η * Kδ / εa ^ 2) * vecNormSq (errM (s + 1)) := by ring
            have hAv_comb : -(6 * η * Kδ / εa ^ 4) * vecNormSq (errV (s + 1)) +
                (4 * η * Kδ / εa ^ 4) * vecNormSq (errV (s + 1)) =
                -(2 * η * Kδ / εa ^ 4) * vecNormSq (errV (s + 1)) := by ring
            linarith only [hPhi_comb, hm_mul, hv_mul, hq_cancel_mul, hδ_mul, hX_next, hαX_le, hX_s, hAm_comb, hAv_comb]
          -- Apply `μ`-PL on `w` (which satisfies `|w i| < R`!)
          have hpl_w := hPL w hwR
          have hpl_mul : (η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) ≤
              (η * cpsi / 4) * vecNormSq gPhi := by
            have h1 := mul_le_mul_of_nonneg_left hpl_w (show 0 ≤ η * cpsi / 4 by positivity)
            have heq : (η * cpsi / 4) * (2 * μ * (adamwObj L lam εa w - ΦStar)) =
                (η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) := by ring
            linarith only [h1, heq]
          have hF_step : F (s + 1) ≤ ρ * F s := by
            have h1 : (1 - η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) ≤
                ρ * (adamwObj L lam εa w - ΦStar) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (hΦ_ge w (fun i => lt_trans (hwR i) hR_lt)))
            have h2 : X s ≤ ρ * ((1 + α) * X s) := by
              have hinv_le : (1 / (1 + α)) * ((1 + α) * X s) ≤ ρ * ((1 + α) * X s) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by linarith) (hX_nn s))
              have hcancel : (1 / (1 + α)) * ((1 + α) * X s) = X s := by
                field_simp [(show 1 + α ≠ 0 by linarith)]
              linarith only [hinv_le, hcancel]
            have hdist : ρ * ((adamwObj L lam εa w - ΦStar) + (1 + α) * X s) =
                ρ * (adamwObj L lam εa w - ΦStar) + ρ * ((1 + α) * X s) := by ring
            have hdist1 : (1 - η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) =
                (adamwObj L lam εa w - ΦStar) - (η * μ * cpsi / 2) * (adamwObj L lam εa w - ΦStar) := by ring
            dsimp only [F] at hE_raw ⊢
            linarith only [hE_raw, hpl_mul, h1, h2, hdist, hdist1]
          have hFs1_le : F (s + 1) ≤ ρ ^ (s + 1) * (adamwObj L lam εa w₀ - ΦStar) := by
            calc F (s + 1) ≤ ρ * F s := hF_step
              _ ≤ ρ * (ρ ^ s * (adamwObj L lam εa w₀ - ΦStar)) := mul_le_mul_of_nonneg_left hFs_le hρ_pos.le
              _ = ρ ^ (s + 1) * (adamwObj L lam εa w₀ - ΦStar) := by ring
          have hPhi_next_le : adamwObj L lam εa w' ≤ Ecap := by
            have hpow_le : ρ ^ (s + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
            have hF0_nn : 0 ≤ adamwObj L lam εa w₀ - ΦStar := sub_nonneg.mpr (hΦ_ge w₀ hw₀)
            have hF_le0 : F (s + 1) ≤ adamwObj L lam εa w₀ - ΦStar :=
              hFs1_le.trans ((mul_le_mul_of_nonneg_right hpow_le hF0_nn).trans_eq (one_mul _))
            dsimp only [F] at hF_le0
            have hXn := mul_nonneg (show 0 ≤ 1 + α by linarith) (hX_nn (s + 1))
            dsimp only [Ecap]; linarith only [hF_le0, hXn]
          exact ⟨fun k hk => by
            rcases Nat.eq_or_lt_of_le hk with rfl | hlt
            · exact htrap (s + 1) hw'_lt hPhi_next_le
            · exact hwR_all k (Nat.lt_succ_iff.mp hlt), hFs1_le⟩
  have hinv : ∀ t, (∀ i, |(tr t).w i| < R) ∧ F t ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar) :=
    fun t => ⟨(hstrong t).1 t le_rfl, (hstrong t).2⟩
  have hPhi_bd : ∀ t, adamwObj L lam εa (tr t).w - ΦStar ≤ ρ ^ t * (adamwObj L lam εa w₀ - ΦStar) :=
    fun t => by
      have h := (hinv t).2; dsimp only [F] at h
      have hXn := mul_nonneg (show 0 ≤ 1 + α by linarith) (hX_nn t)
      linarith only [h, hXn]
  have hm_bd : ∀ t, vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
      (1 / ((1 + α) * Am)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar) := fun t => by
    have h := (hinv (t + 1)).2; dsimp only [F, X, errM] at h
    have h1 : (1 + α) * Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
        ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar) := by
      have hφ := sub_nonneg.mpr (hΦ_ge (tr (t + 1)).w (fun i => lt_trans ((hinv (t + 1)).1 i) hR_lt))
      have hv := mul_nonneg hAv_pos.le (vecNormSq_nonneg (errV (t + 1)))
      have hq := mul_nonneg (mul_nonneg hCq_nn (pow_nonneg hη_pos.le 3)) (vecNormSq_nonneg (qPrev (t + 1)))
      have hsum_le : Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) ≤
          Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) + Av * vecNormSq (errV (t + 1)) +
            Cq * η ^ 3 * vecNormSq (qPrev (t + 1)) := by linarith only [hv, hq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 + α by linarith)
      have hassoc : (1 + α) * (Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w)) =
          (1 + α) * Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w) := by ring
      linarith only [h, hφ, hmul, hassoc]
    have hden : 0 < (1 + α) * Am := by positivity
    calc vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w)
        = (1 / ((1 + α) * Am)) * ((1 + α) * Am * vecNormSq (bcMHat β₁ tr (t + 1) - g (tr t).w)) := by
            field_simp [hden.ne']
      _ ≤ (1 / ((1 + α) * Am)) * (ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hv_bd : ∀ t, vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
      (1 / ((1 + α) * Av)) * ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar) := fun t => by
    have h := (hinv (t + 1)).2; dsimp only [F, X, errV] at h
    have h1 : (1 + α) * Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
        ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar) := by
      have hφ := sub_nonneg.mpr (hΦ_ge (tr (t + 1)).w (fun i => lt_trans ((hinv (t + 1)).1 i) hR_lt))
      have hm := mul_nonneg hAm_pos.le (vecNormSq_nonneg (errM (t + 1)))
      have hq := mul_nonneg (mul_nonneg hCq_nn (pow_nonneg hη_pos.le 3)) (vecNormSq_nonneg (qPrev (t + 1)))
      have hsum_le : Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) ≤
          Am * vecNormSq (errM (t + 1)) + Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) +
            Cq * η ^ 3 * vecNormSq (qPrev (t + 1)) := by linarith only [hm, hq]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 + α by linarith)
      have hassoc : (1 + α) * (Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w))) =
          (1 + α) * Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w)) := by ring
      linarith only [h, hφ, hmul, hassoc]
    have hden : 0 < (1 + α) * Av := by positivity
    calc vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w))
        = (1 / ((1 + α) * Av)) * ((1 + α) * Av * vecNormSq (bcVHat β₂ tr (t + 1) - vecSq (g (tr t).w))) := by
            field_simp [hden.ne']
      _ ≤ (1 / ((1 + α) * Av)) * (ρ ^ (t + 1) * (adamwObj L lam εa w₀ - ΦStar)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hPhi_tend : Tendsto (fun t => adamwObj L lam εa (tr t).w) atTop (𝓝 ΦStar) := by
    have h0 : Tendsto (fun t : ℕ => ρ ^ t * (adamwObj L lam εa w₀ - ΦStar)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).mul_const
        (adamwObj L lam εa w₀ - ΦStar)
    have hsub : Tendsto (fun t => adamwObj L lam εa (tr t).w - ΦStar) atTop (𝓝 0) :=
      squeeze_zero (fun t => sub_nonneg.mpr (hΦ_ge (tr t).w (fun i => lt_trans ((hinv t).1 i) hR_lt)))
        hPhi_bd h0
    simpa using hsub.add_const ΦStar
  exact ⟨hρ_pos, hρ_lt1, fun t => (hinv t).1, hPhi_bd, hm_bd, hv_bd, hPhi_tend⟩

/-! ### 3. Sharp Non-PL Saddle Counterexample & Concrete Witnesses -/

/-- **Sharp Non-PL Saddle Counterexample**:
On `d = 1, L(w) = 1 + cos(w₀) ≥ 0, λ = 1/10, ε_a = 1`, from exact zero `(w₀, m₀, v₀) = (0, 0, 0)`:
For ALL `β₁, β₂ ∈ [0, 1)` and ALL `η : ℝ`, `bcAdamWTraj` stays fixed at `0` forever (`Φ(0) = 2`),
even though `Φ(2) < 3 / 2 < 2 = Φ(0)` (so `0` is NOT a global minimizer)! -/
theorem bcAdamW_non_pl_saddle_counterexample {β₁ β₂ η : ℝ} :
    let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + Real.cos (w 0)
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => -Real.sin (w 0)
    let tr := bcAdamWTraj β₁ β₂ η (1 / 10) 1 g 0
    (∀ w, 0 ≤ L w) ∧
    (∀ t, (tr t).w = 0 ∧ adamwObj L (1 / 10) 1 (tr t).w = 2) ∧
    adamwObj L (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2 := by
  intro L g tr
  have hL_nn : ∀ w : Fin 1 → ℝ, 0 ≤ L w := fun w => by dsimp only [L]; linarith [Real.neg_one_le_cos (w 0)]
  have hfix : ∀ t, tr t = ⟨0, 0, 0⟩ := fun t => by
    induction t with
    | zero => rfl
    | succ k ih =>
      simp only [tr, bcAdamWTraj, ih, bcAdamWStepAt, g, Pi.zero_apply, Real.sin_zero, neg_zero]
      congr 1 <;> (ext i; simp)
  have hPhi0 : adamwObj L (1 / 10) 1 0 = 2 := by
    simp [adamwObj, L, adamwPsi_zero]; norm_num
  have hPhi2 : adamwObj L (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2 := by
    have hcos2 : Real.cos 2 < 0 := by
      have h1 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_d2]
      have h2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
    have hlog : Real.log (5 / 4 : ℝ) < 1 / 4 := by
      have h := Real.log_lt_sub_one_of_pos (x := (5 / 4 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have hpsi : adamwPsi (1 / 10) 1 2 < 1 / 2 := by
      unfold adamwPsi
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hrew : -Real.log (1 - (1 / 10 : ℝ) * 2) = Real.log (5 / 4 : ℝ) := by
        rw [show (1 : ℝ) - 1 / 10 * 2 = (5 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      linarith
    simp only [adamwObj, L, Fin.sum_univ_one]
    linarith
  exact ⟨hL_nn, fun t => ⟨congrArg AdamWState.w (hfix t), by rw [congrArg AdamWState.w (hfix t), hPhi0]⟩, hPhi2⟩

set_option maxHeartbeats 800000 in
/-- **Concrete `O63` Witnesses**:
1. **Unbounded Non-Commuting `2×2` SPD Quadratic** (`A = [[2, 1], [1, 1]], b = (3, 1)`,
   `L(w) = ½ ‖A w - b‖₂²`, `λ = 1/2, ε_a = 1, β₁ = 1/2, β₂ = 3/4, w₀ = 0`):
   admits a unique global minimizer `w* ∈ (-2, 2)²` with `μ = 1/2` strong convexity, and full
   stateful Kingma–Ba bias-corrected `AdamW` converges **last-iterate linearly** `‖w_t - w*‖₂² ≤ C ρ^t → 0`
   for an explicit `η > 0`!
2. **Truly Non-Convex `1D` Loss** (`L(w) = 1 + ½ w₀² + ½ sin(2 w₀)`, with **`L''(π/4) = -1 < 0`!**)
   at `λ = 1, ε_a = 2, β₁ = 1/2, β₂ = 3/4, w₀ = 0`: `Ψ'' ≥ 2` dominates `L'' ≥ -1`, giving
   global `1`-strong convexity on `(-1, 1)` and last-iterate linear convergence `‖w_t - w*‖₂² ≤ C ρ^t → 0`!
3. **Non-PL Saddle Counterexample** (`L(w) = 1 + cos w₀, λ = 1/10, ε_a = 1`): stuck at `w = 0` (`Φ = 2`)
   while `Φ(2) < 3/2`. -/
theorem o63_last_iterate_linear_witness :
    (let L : (Fin 2 → ℝ) → ℝ := fun w =>
        (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2)
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w =>
        ![5 * w 0 + 3 * w 1 - 7, 3 * w 0 + 2 * w 1 - 4]
      ∃ (wStar : Fin 2 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 2) ∧ adamwObjGrad g (1 / 2) 1 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 g 0
        (∀ t i, |(tr t).w i| < 2) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          4 * ρ ^ t * (adamwObj L (1 / 2) 1 0 - adamwObj L (1 / 2) 1 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0)
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => w 0 + Real.cos (2 * w 0)
      (deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1) ∧
      ∃ (wStar : Fin 1 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 1) ∧ adamwObjGrad g 1 2 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η 1 2 g 0
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          2 * ρ ^ t * (adamwObj L 1 2 0 - adamwObj L 1 2 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar)) ∧
    (∀ t, (bcAdamWTraj (1 / 2) (3 / 4) (1 / 10) (1 / 10) 1
        (fun w (_ : Fin 1) => -Real.sin (w 0)) 0 t).w = 0 ∧
      adamwObj (fun w : Fin 1 → ℝ => 1 + Real.cos (w 0)) (1 / 10) 1 (fun _ => (2 : ℝ)) < 3 / 2) := by
  -- Helper: pick small valid `η` for `bcAdamW_last_iterate_linear_conv`
  have pick_η : ∀ {d : ℕ} {L : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
      {lam εa G Lg μ : ℝ} {wStar : Fin d → ℝ},
      0 < lam → 0 < εa → 0 ≤ G → 0 ≤ Lg → 0 < μ →
      (∀ w, (∀ i, |w i| < 1 / lam) → 0 ≤ L w) →
      (∀ w, (∀ i, |w i| < 1 / lam) → adamwObj L lam εa wStar ≤ adamwObj L lam εa w) →
      (∀ w, (∀ i, |w i| < 1 / lam) →
        (μ / 2) * vecNormSq (w - wStar) ≤ adamwObj L lam εa w - adamwObj L lam εa wStar) →
      (∀ w, (∀ i, |w i| < 1 / lam) →
        2 * μ * (adamwObj L lam εa w - adamwObj L lam εa wStar) ≤
          vecNormSq (adamwObjGrad g lam εa w)) →
      (let R := adamwBarrierRadius lam εa (adamwObj L lam εa 0 + 1)
       let R' := (R + 1 / lam) / 2
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         L w' ≤ L w + vecDot (g w) (w' - w) + (Lg / 2) * vecNormSq (w' - w)) ∧
       (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ G) ∧
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         vecNormSq (g w' - g w) ≤ Lg ^ 2 * vecNormSq (w' - w))) →
      ∃ (η ρ : ℝ), 0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η lam εa g 0
        (∀ t i, |(tr t).w i| < 1 / lam) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          (2 / μ) * ρ ^ t * (adamwObj L lam εa 0 - adamwObj L lam εa wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar) := by
    intro d L g lam εa G Lg μ wStar hlam hεa hG hLg hμ hL_nn hmin hqg hpl hbox
    dsimp only [] at hbox
    set Ecap := adamwObj L lam εa 0 + 1
    have h0_lt : ∀ i : Fin d, |(0 : Fin d → ℝ) i| < 1 / lam := fun _ => by simpa using div_pos one_pos hlam
    have hEcap_nn : 0 ≤ Ecap := by
      have h1 : 0 ≤ ∑ i : Fin d, adamwPsi lam εa ((0 : Fin d → ℝ) i) :=
        Finset.sum_nonneg (s := Finset.univ) fun i _ => adamwPsi_nonneg hlam hεa (h0_lt i)
      have h2 := add_nonneg (hL_nn 0 h0_lt) h1
      dsimp only [Ecap, adamwObj]; linarith only [h2]
    obtain ⟨hR_pos, hR_lt, _⟩ := adamwBarrierRadius_bounds hlam hεa hEcap_nn
    set R := adamwBarrierRadius lam εa Ecap
    set R' := (R + 1 / lam) / 2
    set LPhi := Lg + εa * lam / (1 - lam * R') ^ 2
    set Bpsi := εa * lam * R / (1 - lam * R)
    set Gmax := max G Bpsi
    set cpsi := εa / (Gmax + εa) ^ 2
    set cs := εa ^ 3 / (Gmax + εa) ^ 2
    set Kδ := 1 / cpsi + 1
    set Cq := (12 * Kδ / (εa ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2) +
               48 * G ^ 2 * Kδ / (εa ^ 4 * (1 - (3 / 4 : ℝ)) ^ 2)) * Lg ^ 2
    have hGmax_nn : 0 ≤ Gmax := le_trans hG (le_max_left _ _)
    have hcpsi_pos : 0 < cpsi := by positivity
    have hcs_pos : 0 < cs := by positivity
    have hKδ_pos : 0 < Kδ := by positivity
    have hCq_nn : 0 ≤ Cq := by positivity
    have hLPhi_pos : 0 < LPhi := by
      have h1 : 0 < 1 - lam * R' := by
        have := mul_lt_mul_of_pos_left (show R' < 1 / lam by dsimp only [R']; linarith) hlam
        field_simp [hlam.ne'] at this; linarith
      dsimp only [LPhi]; positivity
    set η : ℝ := min (min ((R' - R) / (1 + G / εa)) (min 1 (cs / 4) / LPhi))
      (min (Real.sqrt (min (cs / 4) Kδ / (4 * Cq + 1))) (2 / (μ * cpsi)))
    have hη_pos : 0 < η := by
      have h1 : 0 < R' - R := by dsimp only [R']; linarith
      exact lt_min (lt_min (div_pos h1 (by positivity)) (div_pos (lt_min one_pos (by positivity)) hLPhi_pos))
        (lt_min (Real.sqrt_pos.mpr (div_pos (lt_min (by positivity) hKδ_pos) (by positivity))) (by positivity))
    have hη_step : η * (1 + G / εa) ≤ R' - R :=
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hη_smooth : η * LPhi ≤ min 1 (cs / 4) :=
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hLPhi_pos.le).trans_eq
        (div_mul_cancel₀ _ hLPhi_pos.ne')
    have hη_ema : 4 * Cq * η ^ 2 ≤ min (cs / 4) Kδ := by
      have hle : η ≤ Real.sqrt (min (cs / 4) Kδ / (4 * Cq + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hsq : η ^ 2 ≤ min (cs / 4) Kδ / (4 * Cq + 1) := by
        calc η ^ 2 ≤ Real.sqrt (min (cs / 4) Kδ / (4 * Cq + 1)) ^ 2 := pow_le_pow_left₀ hη_pos.le hle 2
          _ = min (cs / 4) Kδ / (4 * Cq + 1) := Real.sq_sqrt (div_nonneg (lt_min (by positivity) hKδ_pos).le (by positivity))
      calc 4 * Cq * η ^ 2 ≤ (4 * Cq + 1) * η ^ 2 := by nlinarith [sq_nonneg η]
        _ ≤ (4 * Cq + 1) * (min (cs / 4) Kδ / (4 * Cq + 1)) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = min (cs / 4) Kδ := by field_simp [(show 4 * Cq + 1 ≠ 0 by positivity)]
    have hη_pl : η * μ * cpsi ≤ 2 := by
      have hle : η ≤ 2 / (μ * cpsi) := (min_le_right _ _).trans (min_le_right _ _)
      calc η * μ * cpsi = η * (μ * cpsi) := by ring
        _ ≤ (2 / (μ * cpsi)) * (μ * cpsi) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 2 := by field_simp [(show μ * cpsi ≠ 0 by positivity)]
    obtain ⟨hρ0, hρ1, hwR, hPhi_bd, _, _, _⟩ :=
      bcAdamW_last_iterate_linear_conv (β₁ := 1 / 2) (β₂ := 3 / 4) (ΦStar := adamwObj L lam εa wStar)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hlam hεa hG hLg hμ hL_nn hmin h0_lt hη_pos
        hbox.1 hbox.2.1 hbox.2.2 (fun w hw => hpl w (fun i => lt_trans (hw i) hR_lt))
        hη_step hη_smooth hη_ema hη_pl
    set α := min ((1 - (1 / 2 : ℝ)) / 3) (min ((1 - (3 / 4 : ℝ)) / 3) 1)
    set ρ := max (1 - η * μ * cpsi / 2) (1 / (1 + α))
    set tr := bcAdamWTraj (1 / 2) (3 / 4) η lam εa g 0
    have hw_lt : ∀ t i, |(tr t).w i| < 1 / lam := fun t i => lt_trans (hwR t i) hR_lt
    have hw_sq : ∀ t, vecNormSq ((tr t).w - wStar) ≤
        (2 / μ) * ρ ^ t * (adamwObj L lam εa 0 - adamwObj L lam εa wStar) := fun t => by
      have h1 := hqg (tr t).w (hw_lt t)
      have h2 := hPhi_bd t
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 2 / μ by positivity)
      calc vecNormSq ((tr t).w - wStar)
          = (2 / μ) * ((μ / 2) * vecNormSq ((tr t).w - wStar)) := by field_simp [hμ.ne']
        _ ≤ (2 / μ) * (ρ ^ t * (adamwObj L lam εa 0 - adamwObj L lam εa wStar)) := h3
        _ = _ := by ring
    have hw_tend : Tendsto (fun t => (tr t).w) atTop (𝓝 wStar) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have h0 : Tendsto (fun t : ℕ => Real.sqrt ((2 / μ) * ρ ^ t * (adamwObj L lam εa 0 - adamwObj L lam εa wStar))) atTop (𝓝 0) := by
        have ht : Tendsto (fun t : ℕ => (2 / μ) * ρ ^ t * (adamwObj L lam εa 0 - adamwObj L lam εa wStar)) atTop (𝓝 0) := by
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (2 / μ)).mul_const
            (adamwObj L lam εa 0 - adamwObj L lam εa wStar)
        simpa using (Real.continuous_sqrt.tendsto 0).comp ht
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun t => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt ((sq_le_vecNormSq ((tr t).w - wStar) i).trans (hw_sq t))) h0)
    exact ⟨η, ρ, hη_pos, hρ0, hρ1, hw_lt, hw_sq, hw_tend⟩
  -- Witness 1: Non-commuting 2×2 SPD quadratic `L(w) = ½‖A w - b‖²`
  have hwit1 :
      let L : (Fin 2 → ℝ) → ℝ := fun w =>
        (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2)
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun w =>
        ![5 * w 0 + 3 * w 1 - 7, 3 * w 0 + 2 * w 1 - 4]
      ∃ (wStar : Fin 2 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 2) ∧ adamwObjGrad g (1 / 2) 1 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η (1 / 2) 1 g 0
        (∀ t i, |(tr t).w i| < 2) ∧
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          4 * ρ ^ t * (adamwObj L (1 / 2) 1 0 - adamwObj L (1 / 2) 1 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar) := by
    intro L g
    have hL0 : ∀ w, 0 ≤ L w := fun w => by dsimp only [L]; positivity
    have h0_lt : ∀ i : Fin 2, |(0 : Fin 2 → ℝ) i| < 1 / (1 / 2) := fun _ => by norm_num
    set R0 := adamwBarrierRadius (1 / 2) 1 (adamwObj L (1 / 2) 1 0 + 1)
    have hE0_nn : 0 ≤ adamwObj L (1 / 2) 1 0 + 1 := by
      have h1 : 0 ≤ ∑ i : Fin 2, adamwPsi (1 / 2) 1 ((0 : Fin 2 → ℝ) i) :=
        Finset.sum_nonneg (s := Finset.univ) fun i _ =>
          adamwPsi_nonneg (by norm_num : (0 : ℝ) < 1 / 2) one_pos (h0_lt i)
      dsimp only [adamwObj]; linarith only [hL0 0, h1]
    obtain ⟨hR0_pos, hR0_lt, hPsiR0⟩ := adamwBarrierRadius_bounds (by norm_num : (0 : ℝ) < 1 / 2) one_pos hE0_nn
    have hR0_lt2 : R0 < 2 := by norm_num at hR0_lt; exact hR0_lt
    -- Unique global minimizer `wStar ∈ [-R0, R0]²` by compactness
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Icc (-R0) R0) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcont : ContinuousOn (adamwObj L (1 / 2) 1) (Set.pi Set.univ fun _ : Fin 2 => Icc (-R0) R0) := by
      refine ContinuousOn.add (Continuous.continuousOn ?_) (continuousOn_finset_sum _ fun i _ => ?_)
      · change Continuous (fun w : Fin 2 → ℝ =>
          (1 / 2 : ℝ) * ((2 * w 0 + w 1 - 3) ^ 2 + (w 0 + w 1 - 1) ^ 2))
        fun_prop
      · intro w hw
        have hwi : |w i| < 1 / (1 / 2 : ℝ) := by
          have h := lt_of_le_of_lt (abs_le.mpr (hw i (Set.mem_univ i))) hR0_lt2
          norm_num; exact h
        have hpos : 1 - (1 / 2 : ℝ) * |w i| ≠ 0 := by norm_num at hwi; linarith
        have hpi : ContinuousAt (fun p : Fin 2 → ℝ => p i) w := continuousAt_apply i w
        have habs : ContinuousAt (fun p : Fin 2 → ℝ => |p i|) w := hpi.abs
        have harg : ContinuousAt (fun p : Fin 2 → ℝ => 1 - (1 / 2 : ℝ) * |p i|) w :=
          continuousAt_const.sub (habs.const_mul (1 / 2 : ℝ))
        have hlog : ContinuousAt (fun p : Fin 2 → ℝ => Real.log (1 - (1 / 2 : ℝ) * |p i|)) w :=
          harg.log hpos
        exact ContinuousAt.continuousWithinAt (((hlog.const_mul (-(1 / (1 / 2 : ℝ)))).sub habs).const_mul (1 : ℝ))
    have hne : (Set.pi Set.univ fun _ : Fin 2 => Icc (-R0) R0).Nonempty :=
      ⟨0, fun _ _ => ⟨by simp; linarith, by simp; linarith⟩⟩
    obtain ⟨wStar, hwS_mem, hwS_min⟩ := hcomp.exists_isMinOn hne hcont
    have hwS_R0 : ∀ i, |wStar i| < R0 := fun i => by
      have hmin0 : adamwObj L (1 / 2) 1 wStar ≤ adamwObj L (1 / 2) 1 0 :=
        hwS_min (fun _ _ => ⟨by simp; linarith, by simp; linarith⟩)
      have hpsi_le : adamwPsi (1 / 2) 1 (wStar i) ≤ adamwObj L (1 / 2) 1 wStar := by
        have := Finset.single_le_sum (fun j _ => adamwPsi_nonneg (by norm_num : (0 : ℝ) < 1 / 2) one_pos
          (by norm_num; exact lt_of_le_of_lt (abs_le.mpr (hwS_mem j (Set.mem_univ j))) hR0_lt2)) (Finset.mem_univ i)
        dsimp only [adamwObj]; linarith [hL0 wStar]
      have hpsi_lt : adamwPsi (1 / 2) 1 (wStar i) < adamwPsi (1 / 2) 1 R0 := by linarith
      by_contra hge; push_neg at hge
      have heq_abs : adamwPsi (1 / 2) 1 (wStar i) = adamwPsi (1 / 2) 1 |wStar i| := by unfold adamwPsi; simp
      have hmono := (adamwPsi_strictMonoOn (by norm_num : (0 : ℝ) < 1 / 2) one_pos).monotoneOn
        ⟨hR0_pos.le, hR0_lt⟩ ⟨abs_nonneg _, by norm_num; exact lt_of_le_of_lt (abs_le.mpr (hwS_mem i (Set.mem_univ i))) hR0_lt2⟩ hge
      linarith
    have hwS_lt2 : ∀ i, |wStar i| < 2 := fun i => lt_trans (hwS_R0 i) hR0_lt2
    have hstat : adamwObjGrad g (1 / 2) 1 wStar = 0 := by
      ext i
      have hloc : IsLocalMin (fun s => adamwObj L (1 / 2) 1 (Function.update wStar i s)) (wStar i) := by
        have hopen : ∀ᶠ s in 𝓝 (wStar i), |s| < R0 :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds (hwS_R0 i)
        filter_upwards [hopen] with s hs
        have hmem : Function.update wStar i s ∈ Set.pi Set.univ fun _ : Fin 2 => Icc (-R0) R0 := by
          intro j _; by_cases hj : j = i
          · subst hj; simp [abs_le.mp hs.le]
          · simp [hj, abs_le.mp (hwS_R0 j).le]
        simpa [Function.update_eq_self] using hwS_min hmem
      have hderiv : HasDerivAt (fun s => adamwObj L (1 / 2) 1 (Function.update wStar i s))
          (adamwObjGrad g (1 / 2) 1 wStar i) (wStar i) := by
        have hL_d : HasDerivAt (fun s => L (Function.update wStar i s)) (g wStar i) (wStar i) := by
          fin_cases i
          · change HasDerivAt (fun s => L (Function.update wStar 0 s)) (g wStar 0) (wStar 0)
            have heq : (fun s => L (Function.update wStar 0 s)) =
                fun s => (1 / 2 : ℝ) * ((2 * s + wStar 1 - 3) ^ 2 + (s + wStar 1 - 1) ^ 2) := by
              ext s; simp [L]
            rw [heq]
            have h1 := ((((hasDerivAt_id (wStar 0)).const_mul 2).add_const (wStar 1)).sub_const 3).pow 2
            have h2 := (((hasDerivAt_id (wStar 0)).add_const (wStar 1)).sub_const 1).pow 2
            refine (((h1.add h2).const_mul (1 / 2)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.pow_apply, id_eq])).congr_deriv ?_
            change _ = 5 * wStar 0 + 3 * wStar 1 - 7
            simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
          · change HasDerivAt (fun s => L (Function.update wStar 1 s)) (g wStar 1) (wStar 1)
            have heq : (fun s => L (Function.update wStar 1 s)) =
                fun s => (1 / 2 : ℝ) * ((2 * wStar 0 + s - 3) ^ 2 + (wStar 0 + s - 1) ^ 2) := by
              ext s; simp [L]
            rw [heq]
            have h1 := (((hasDerivAt_id (wStar 1)).const_add (2 * wStar 0)).sub_const 3).pow 2
            have h2 := (((hasDerivAt_id (wStar 1)).const_add (wStar 0)).sub_const 1).pow 2
            refine (((h1.add h2).const_mul (1 / 2)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun s => by simp only [Pi.add_apply, Pi.pow_apply, id_eq])).congr_deriv ?_
            change _ = 3 * wStar 0 + 2 * wStar 1 - 4
            simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
        have hP_d : HasDerivAt (fun s => ∑ j : Fin 2, adamwPsi (1 / 2) 1 (Function.update wStar i s j))
            (adamwPsiDeriv (1 / 2) 1 (wStar i)) (wStar i) := by
          have heq : (fun s => ∑ j : Fin 2, adamwPsi (1 / 2) 1 (Function.update wStar i s j)) =
              fun s => adamwPsi (1 / 2) 1 s + ∑ j ∈ Finset.univ.erase i, adamwPsi (1 / 2) 1 (wStar j) := by
            ext s; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [Function.update_self]; congr 1
            exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [heq]
          exact (hasDerivAt_adamwPsi (by norm_num : (0 : ℝ) < 1 / 2) one_pos
            (by norm_num; exact hwS_lt2 i)).add_const _
        exact hL_d.add hP_d
      exact hloc.hasDerivAt_eq_zero hderiv
    have hconv : ∀ w w', (∀ i, |w i| < 1 / (1 / 2)) → (∀ i, |w' i| < 1 / (1 / 2)) →
        L w + vecDot (g w) (w' - w) ≤ L w' := fun w w' _ _ => by
      dsimp only [L, g, vecDot]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
      nlinarith [sq_nonneg (2 * (w' 0 - w 0) + (w' 1 - w 1)), sq_nonneg ((w' 0 - w 0) + (w' 1 - w 1))]
    have hsc := adamwObj_strongly_convex_of_convex (by norm_num : (0 : ℝ) < 1 / 2) one_pos hconv
    obtain ⟨hmin, hqg, hpl⟩ := adamwObj_pl_and_qg_of_strongly_convex (μ := 1 / 2) (by norm_num)
      (by simpa [show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num] using hsc)
      (fun i => by norm_num; exact hwS_lt2 i) hstat
    have hbox : (let R := adamwBarrierRadius (1 / 2) 1 (adamwObj L (1 / 2) 1 0 + 1)
       let R' := (R + 1 / (1 / 2 : ℝ)) / 2
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         L w' ≤ L w + vecDot (g w) (w' - w) + (8 / 2) * vecNormSq (w' - w)) ∧
       (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ 23) ∧
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         vecNormSq (g w' - g w) ≤ 8 ^ 2 * vecNormSq (w' - w))) := by
      dsimp only []
      refine ⟨fun w w' _ _ => ?_, fun w hw i => ?_, fun w w' _ _ => ?_⟩
      · dsimp only [L, g, vecDot, vecNormSq]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
        nlinarith [sq_nonneg (w' 0 - w 0), sq_nonneg (w' 1 - w 1), sq_nonneg ((w' 0 - w 0) - (w' 1 - w 1))]
      · have h0 : |w 0| ≤ 2 := (hw 0).trans (by dsimp only [R0] at hR0_lt2 ⊢; linarith)
        have h1 : |w 1| ≤ 2 := (hw 1).trans (by dsimp only [R0] at hR0_lt2 ⊢; linarith)
        fin_cases i
        · change |5 * w 0 + 3 * w 1 - 7| ≤ 23
          rw [abs_le] at h0 h1 ⊢; constructor <;> linarith
        · change |3 * w 0 + 2 * w 1 - 4| ≤ 23
          rw [abs_le] at h0 h1 ⊢; constructor <;> linarith
      · dsimp only [g, vecNormSq]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
        nlinarith [sq_nonneg (w' 0 - w 0), sq_nonneg (w' 1 - w 1), sq_nonneg ((w' 0 - w 0) - (w' 1 - w 1))]
    obtain ⟨η, ρ, hη0, hρ0, hρ1, hw_lt, hw_sq, hw_tend⟩ :=
      pick_η (lam := 1 / 2) (εa := 1) (G := 23) (Lg := 8) (μ := 1 / 2)
        (by norm_num) one_pos (by norm_num) (by norm_num) (by norm_num)
        (fun w _ => hL0 w) hmin hqg hpl hbox
    exact ⟨wStar, η, ρ, hwS_lt2, hstat, hη0, hρ0, hρ1,
      fun t i => by have := hw_lt t i; norm_num at this; exact this,
      fun t => (hw_sq t).trans_eq (by norm_num), hw_tend⟩
  -- Witness 2: Truly non-convex 1D loss `L(w) = 1 + ½ w₀² + ½ sin(2 w₀)` (`L''(π/4) = -1 < 0`)
  have hwit2 :
      let L : (Fin 1 → ℝ) → ℝ := fun w => 1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0)
      let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun w _ => w 0 + Real.cos (2 * w 0)
      (deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1) ∧
      ∃ (wStar : Fin 1 → ℝ) (η ρ : ℝ),
        (∀ i, |wStar i| < 1) ∧ adamwObjGrad g 1 2 wStar = 0 ∧
        0 < η ∧ 0 < ρ ∧ ρ < 1 ∧
        let tr := bcAdamWTraj (1 / 2) (3 / 4) η 1 2 g 0
        (∀ t, vecNormSq ((tr t).w - wStar) ≤
          2 * ρ ^ t * (adamwObj L 1 2 0 - adamwObj L 1 2 wStar)) ∧
        Tendsto (fun t => (tr t).w) atTop (𝓝 wStar) := by
    intro L g
    have hnc : deriv (fun z => z + Real.cos (2 * z)) (Real.pi / 4) = -1 := by
      have hd : HasDerivAt (fun z : ℝ => z + Real.cos (2 * z)) (1 - 2 * Real.sin (2 * (Real.pi / 4))) (Real.pi / 4) := by
        have h1 := (Real.hasDerivAt_cos (2 * (Real.pi / 4))).comp (Real.pi / 4)
          ((hasDerivAt_id (Real.pi / 4)).const_mul 2)
        exact ((hasDerivAt_id (Real.pi / 4)).add h1).congr_deriv (by ring)
      rw [hd.deriv, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
    have hL0 : ∀ w : Fin 1 → ℝ, 0 ≤ L w := fun w => by
      dsimp only [L]; nlinarith [sq_nonneg (w 0), Real.neg_one_le_sin (2 * w 0)]
    -- `L(y) ≥ L(x) + g(x)(y - x) - ½ (y - x)²` globally (since `L'' = 1 - 2 sin(2z) ≥ -1`)!
    have hL_weak : ∀ x y : ℝ,
        (1 + (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * x)) +
        (x + Real.cos (2 * x)) * (y - x) - (1 / 2 : ℝ) * (y - x) ^ 2 ≤
        1 + (1 / 2 : ℝ) * y ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * y) := fun x y => by
      have hg_lip1 : ∀ a b : ℝ, a ≤ b →
          -(b - a) ≤ (b + Real.cos (2 * b)) - (a + Real.cos (2 * a)) := fun a b hab => by
        have hmono : Monotone (fun z : ℝ => 2 * z + Real.cos (2 * z)) :=
          monotone_of_deriv_nonneg (by fun_prop) fun z => by
            have hd : HasDerivAt (fun t : ℝ => 2 * t + Real.cos (2 * t)) (2 - 2 * Real.sin (2 * z)) z := by
              have h1 := (Real.hasDerivAt_cos (2 * z)).comp z ((hasDerivAt_id z).const_mul 2)
              exact (((hasDerivAt_id z).const_mul 2).add h1).congr_deriv (by ring)
            rw [hd.deriv]; linarith [Real.sin_le_one (2 * z)]
        linarith [hmono hab]
      set φ : ℝ → ℝ := fun z =>
        (1 + (1 / 2 : ℝ) * z ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * z)) -
        (1 + (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * x)) -
        (x + Real.cos (2 * x)) * (z - x) + (1 / 2 : ℝ) * (z - x) ^ 2
      have hφd : ∀ z : ℝ, HasDerivAt φ ((z + Real.cos (2 * z)) - (x + Real.cos (2 * x)) + (z - x)) z :=
        fun z => by
          have hs := (Real.hasDerivAt_sin (2 * z)).comp z ((hasDerivAt_id z).const_mul 2)
          have h1 := ((((hasDerivAt_pow 2 z).const_mul (1 / 2)).const_add 1).add (hs.const_mul (1 / 2)))
          have h2 := ((hasDerivAt_id z).sub_const x).const_mul (x + Real.cos (2 * x))
          have h3 := (((hasDerivAt_id z).sub_const x).pow 2).const_mul (1 / 2)
          exact (((h1.sub_const _).sub h2).add h3).congr_deriv (by simp only [id_eq]; norm_num; ring)
      rcases le_total x y with hxy | hyx
      · have hm : MonotoneOn φ (Icc x y) :=
          monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun z _ => (hφd z).continuousAt.continuousWithinAt)
            (fun z _ => (hφd z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hφd z).deriv]; linarith [hg_lip1 x z (interior_subset hz).1])
        have := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy; simp only [φ, sub_self, mul_zero] at this; linarith
      · have ha : AntitoneOn φ (Icc y x) :=
          antitoneOn_of_deriv_nonpos (convex_Icc y x) (fun z _ => (hφd z).continuousAt.continuousWithinAt)
            (fun z _ => (hφd z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hφd z).deriv]; linarith [hg_lip1 z x (interior_subset hz).2])
        have := ha ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx; simp only [φ, sub_self, mul_zero] at this; linarith
    have hsc : ∀ w w' : Fin 1 → ℝ, (∀ i, |w i| < 1 / 1) → (∀ i, |w' i| < 1 / 1) →
        adamwObj L 1 2 w + vecDot (adamwObjGrad g 1 2 w) (w' - w) +
          (1 / 2 : ℝ) * vecNormSq (w' - w) ≤ adamwObj L 1 2 w' := fun w w' hw hw' => by
      have h1 := hL_weak (w 0) (w' 0)
      have h2 := adamwPsi_strongly_convex_lower one_pos (by norm_num : (0 : ℝ) < 2) (hw 0) (hw' 0)
      simp only [adamwObj, adamwObjGrad, vecDot, vecNormSq, Fin.sum_univ_one, Pi.sub_apply]
      dsimp only [L, g]; linarith
    set R0 := adamwBarrierRadius 1 2 (adamwObj L 1 2 0 + 1)
    have hE0_nn : 0 ≤ adamwObj L 1 2 0 + 1 := by
      have h0 : ∀ i : Fin 1, |(0 : Fin 1 → ℝ) i| < 1 / 1 := fun _ => by norm_num
      have h1 : 0 ≤ ∑ i : Fin 1, adamwPsi 1 2 ((0 : Fin 1 → ℝ) i) :=
        Finset.sum_nonneg (s := Finset.univ) fun i _ => adamwPsi_nonneg one_pos (by norm_num : (0 : ℝ) < 2) (h0 i)
      dsimp only [adamwObj]; linarith only [hL0 0, h1]
    obtain ⟨hR0_pos, hR0_lt, hPsiR0⟩ := adamwBarrierRadius_bounds one_pos (by norm_num : (0 : ℝ) < 2) hE0_nn
    have hR0_lt1 : R0 < 1 := by norm_num at hR0_lt; exact hR0_lt
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin 1 => Icc (-R0) R0) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hcont : ContinuousOn (adamwObj L 1 2) (Set.pi Set.univ fun _ : Fin 1 => Icc (-R0) R0) := by
      refine ContinuousOn.add (Continuous.continuousOn ?_) (continuousOn_finset_sum _ fun i _ => ?_)
      · change Continuous (fun w : Fin 1 → ℝ =>
          1 + (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * w 0))
        fun_prop
      · intro w hw
        have hwi : |w i| < 1 / 1 := lt_of_le_of_lt (abs_le.mpr (hw i (Set.mem_univ i))) (by norm_num; exact hR0_lt1)
        have hpos : 1 - (1 : ℝ) * |w i| ≠ 0 := by norm_num at hwi; linarith
        have hpi : ContinuousAt (fun p : Fin 1 → ℝ => p i) w := continuousAt_apply i w
        have habs : ContinuousAt (fun p : Fin 1 → ℝ => |p i|) w := hpi.abs
        have harg : ContinuousAt (fun p : Fin 1 → ℝ => 1 - (1 : ℝ) * |p i|) w :=
          continuousAt_const.sub (habs.const_mul (1 : ℝ))
        have hlog : ContinuousAt (fun p : Fin 1 → ℝ => Real.log (1 - (1 : ℝ) * |p i|)) w :=
          harg.log hpos
        exact ContinuousAt.continuousWithinAt (((hlog.const_mul (-(1 / (1 : ℝ)))).sub habs).const_mul (2 : ℝ))
    have hne : (Set.pi Set.univ fun _ : Fin 1 => Icc (-R0) R0).Nonempty :=
      ⟨0, fun _ _ => ⟨by simp; linarith, by simp; linarith⟩⟩
    obtain ⟨wStar, hwS_mem, hwS_min⟩ := hcomp.exists_isMinOn hne hcont
    have hwS_R0 : ∀ i : Fin 1, |wStar i| < R0 := fun i => by
      have hmin0 : adamwObj L 1 2 wStar ≤ adamwObj L 1 2 0 :=
        hwS_min (fun _ _ => ⟨by change -R0 ≤ (0 : ℝ); linarith, by change (0 : ℝ) ≤ R0; linarith⟩)
      have hpsi_le : adamwPsi 1 2 (wStar i) ≤ adamwObj L 1 2 wStar := by
        simp only [adamwObj, Fin.sum_univ_one] at ⊢; fin_cases i
        change adamwPsi 1 2 (wStar 0) ≤ L wStar + adamwPsi 1 2 (wStar 0)
        linarith [hL0 wStar]
      by_contra hge; push_neg at hge
      have heq_abs : adamwPsi 1 2 (wStar i) = adamwPsi 1 2 |wStar i| := by unfold adamwPsi; simp
      have hmono := (adamwPsi_strictMonoOn one_pos (by norm_num : (0 : ℝ) < 2)).monotoneOn
        ⟨hR0_pos.le, hR0_lt⟩ ⟨abs_nonneg _, by norm_num; exact lt_of_le_of_lt (abs_le.mpr (hwS_mem i (Set.mem_univ i))) hR0_lt1⟩ hge
      linarith
    have hwS_lt1 : ∀ i : Fin 1, |wStar i| < 1 := fun i => lt_trans (hwS_R0 i) hR0_lt1
    have hstat : adamwObjGrad g 1 2 wStar = 0 := by
      ext i; fin_cases i
      have hloc : IsLocalMin (fun s => adamwObj L 1 2 (fun _ => s)) (wStar 0) := by
        have hopen : ∀ᶠ s in 𝓝 (wStar 0), |s| < R0 :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds (hwS_R0 0)
        filter_upwards [hopen] with s hs
        have hmem : (fun _ : Fin 1 => s) ∈ Set.pi Set.univ fun _ : Fin 1 => Icc (-R0) R0 :=
          fun _ _ => abs_le.mp hs.le
        have heq : (fun _ : Fin 1 => wStar 0) = wStar := by ext j; fin_cases j; rfl
        simpa [heq] using hwS_min hmem
      have hd : HasDerivAt (fun s => adamwObj L 1 2 (fun _ => s)) (adamwObjGrad g 1 2 wStar 0) (wStar 0) := by
        have hs := (Real.hasDerivAt_sin (2 * wStar 0)).comp (wStar 0) ((hasDerivAt_id (wStar 0)).const_mul 2)
        have hL_d := (((hasDerivAt_pow 2 (wStar 0)).const_mul (1 / 2)).const_add 1).add (hs.const_mul (1 / 2))
        have hP_d := hasDerivAt_adamwPsi one_pos (by norm_num : (0 : ℝ) < 2) (by norm_num; exact hwS_lt1 0)
        have heq : (fun s => adamwObj L 1 2 (fun _ => s)) =
            fun s => (1 + (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * s)) + adamwPsi 1 2 s := by
          ext s; simp [adamwObj, L]
        rw [heq]; exact (hL_d.add hP_d).congr_deriv (by simp [adamwObjGrad, g]; norm_num; ring)
      exact hloc.hasDerivAt_eq_zero hd
    obtain ⟨hmin, hqg, hpl⟩ := adamwObj_pl_and_qg_of_strongly_convex (μ := 1) one_pos hsc
      (fun i => by norm_num; exact hwS_lt1 i) hstat
    have hg_lip3 : ∀ a b : ℝ, |(b + Real.cos (2 * b)) - (a + Real.cos (2 * a))| ≤ 3 * |b - a| :=
      fun a b => by
        have hd : ∀ z : ℝ, HasDerivAt (fun t : ℝ => t + Real.cos (2 * t)) (1 - 2 * Real.sin (2 * z)) z :=
          fun z => ((hasDerivAt_id z).add ((Real.hasDerivAt_cos (2 * z)).comp z ((hasDerivAt_id z).const_mul 2))).congr_deriv (by ring)
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := 3)
          (fun z _ => (hd z).differentiableAt)
          (fun z _ => by
            rw [Real.norm_eq_abs, (hd z).deriv, abs_le]
            exact ⟨by linarith [Real.sin_le_one (2 * z)], by linarith [Real.neg_one_le_sin (2 * z)]⟩)
          convex_univ (mem_univ a) (mem_univ b)
        simpa [Real.norm_eq_abs] using hmvt
    have hbox : (let R := adamwBarrierRadius 1 2 (adamwObj L 1 2 0 + 1)
       let R' := (R + 1 / (1 : ℝ)) / 2
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         L w' ≤ L w + vecDot (g w) (w' - w) + (3 / 2) * vecNormSq (w' - w)) ∧
       (∀ w, (∀ i, |w i| ≤ R') → ∀ i, |g w i| ≤ 2) ∧
       (∀ w w', (∀ i, |w i| ≤ R') → (∀ i, |w' i| ≤ R') →
         vecNormSq (g w' - g w) ≤ 3 ^ 2 * vecNormSq (w' - w))) := by
      dsimp only []
      refine ⟨fun w w' _ _ => ?_, fun w hw i => ?_, fun w w' _ _ => ?_⟩
      · set x := w 0; set y := w' 0
        set φ : ℝ → ℝ := fun z =>
          (1 + (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * x)) +
          (x + Real.cos (2 * x)) * (z - x) + (3 / 2 : ℝ) * (z - x) ^ 2 -
          (1 + (1 / 2 : ℝ) * z ^ 2 + (1 / 2 : ℝ) * Real.sin (2 * z))
        have hφd : ∀ z : ℝ, HasDerivAt φ ((x + Real.cos (2 * x)) - (z + Real.cos (2 * z)) + 3 * (z - x)) z :=
          fun z => by
            have hs := (Real.hasDerivAt_sin (2 * z)).comp z ((hasDerivAt_id z).const_mul 2)
            have h1 := ((hasDerivAt_id z).sub_const x).const_mul (x + Real.cos (2 * x))
            have h2 := (((hasDerivAt_id z).sub_const x).pow 2).const_mul (3 / 2)
            have h3 := (((hasDerivAt_pow 2 z).const_mul (1 / 2)).const_add 1).add (hs.const_mul (1 / 2))
            exact (((h1.const_add _).add h2).sub h3).congr_deriv (by simp only [id_eq]; norm_num; ring)
        simp only [L, g, vecDot, vecNormSq, Fin.sum_univ_one, Pi.sub_apply]
        rcases le_total x y with hxy | hyx
        · have hm : MonotoneOn φ (Icc x y) :=
            monotoneOn_of_deriv_nonneg (convex_Icc x y) (fun z _ => (hφd z).continuousAt.continuousWithinAt)
              (fun z _ => (hφd z).differentiableAt.differentiableWithinAt)
              (fun z hz => by
                rw [(hφd z).deriv]
                have := (abs_le.mp (hg_lip3 x z)).2
                rw [abs_of_nonneg (by linarith [(interior_subset hz).1])] at this; linarith)
          have := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy; simp only [φ, sub_self, mul_zero] at this; linarith
        · have ha : AntitoneOn φ (Icc y x) :=
            antitoneOn_of_deriv_nonpos (convex_Icc y x) (fun z _ => (hφd z).continuousAt.continuousWithinAt)
              (fun z _ => (hφd z).differentiableAt.differentiableWithinAt)
              (fun z hz => by
                rw [(hφd z).deriv]
                have := (abs_le.mp (hg_lip3 z x)).2
                rw [abs_of_nonneg (by linarith [(interior_subset hz).2])] at this; linarith)
          have := ha ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx; simp only [φ, sub_self, mul_zero] at this; linarith
      · fin_cases i; dsimp only [g]
        have h0 : |w 0| ≤ 1 := (hw 0).trans (by dsimp only [R0] at hR0_lt1 ⊢; linarith)
        calc |w 0 + Real.cos (2 * w 0)| ≤ |w 0| + |Real.cos (2 * w 0)| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add h0 (Real.abs_cos_le_one _)
          _ = 2 := by norm_num
      · simp only [vecNormSq, Fin.sum_univ_one, Pi.sub_apply, g]
        have h := pow_le_pow_left₀ (abs_nonneg _) (hg_lip3 (w 0) (w' 0)) 2
        rw [sq_abs, mul_pow, sq_abs] at h; exact h
    obtain ⟨η, ρ, hη0, hρ0, hρ1, _, hw_sq, hw_tend⟩ :=
      pick_η (lam := 1) (εa := 2) (G := 2) (Lg := 3) (μ := 1)
        one_pos (by norm_num) (by norm_num) (by norm_num) one_pos
        (fun w _ => hL0 w) hmin hqg hpl hbox
    exact ⟨hnc, wStar, η, ρ, hwS_lt1, hstat, hη0, hρ0, hρ1,
      fun t => (hw_sq t).trans_eq (by norm_num), hw_tend⟩
  -- Witness 3: Non-PL saddle counterexample
  have hwit3 := bcAdamW_non_pl_saddle_counterexample (β₁ := 1 / 2) (β₂ := 3 / 4) (η := 1 / 10)
  exact ⟨hwit1, hwit2, fun t => ⟨(hwit3.2.1 t).1, hwit3.2.2⟩⟩

end TheoryLab.NNSubRiemannian.O63BCAdamWLastIterate
