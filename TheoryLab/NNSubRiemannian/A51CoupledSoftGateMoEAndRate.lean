import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A50SelSSMPhase0AndBiasBalMoE

/-!
# A51 (`A-5` | `A42 × A50`):
# Jointly Evolving 4-Parameter Coupled Soft-Gate MoE `(r₀, β, w₀, w₁)`,
# Global Discrete-GD Convergence (Incl. `β₀ = 0` & `w₀ = w₁ = 0` Escape),
# Exact Two-Sided `Θ(1/k)` Softmax-Router Saturation Rate, and `r₀ = 100` Self-Correction

Closes the *"jointly evolving `(R, W)` soft-gate trajectories"* gap in `FRAMEWORK.md` **`A-5`**
left open by `A50.softMoe_coupled_specialization_derivs`:

1. **Exact 4-Parameter `(r₀, β, s, d)` Factorization & All 4 `HasDerivAt` Gradients**:
   With `gateT x := 2 σ(x) - 1 = tanh(x/2)`, `s = (w₀ + w₁)/2`, `d = (w₀ - w₁)/2`,
   `t_+ = gateT (r₀ + β)`, `t_- = gateT (r₀ - β)`:
   - `softMoeSwitchLoss_sd_eq`: exact decomposition
     `L = ¼ (s + d t_+ - 1)² + ¼ (s + d t_- + 1)² + ¼ d² ((1 - t_+²) + (1 - t_-²))`.
   - `hasDerivAt_softMoe_all4`: exact `HasDerivAt` for ALL 4 parameters `(r₀, β, w₀, w₁)`.
   - `softMoe_beta_grad_strict_neg_all_bias`: whenever **`d > 0` and `|s| < 1`**,
     **`∂L/∂β < 0` strictly for ALL `(r₀, β) ∈ ℝ²`** (even from `r₀ = 100` collapsed init!).
   - `softMoe_saddle_curvature`: at exact `(0, 0, 0, 0)` (`L = 1/2, ∇L = 0`), for ALL `ε > 0`,
     `(d, β) = (gateT ε, ε)` strictly drops loss by `½ (gateT ε)²` while `(gateT ε, -ε)` raises it by `3/2 (gateT ε)²`!

2. **Exact 4-Parameter Coupled Discrete GD & Global Convergence (`0 < η < 2`)**:
   - `softMoeGDStep`: true full 4-parameter GD update on `(r₀, β, w₀, w₁)`.
   - `softMoeGDStep_symm_invariance`: `r₀ = 0, w₀ + w₁ = 0` is invariant for ALL `k, η`.
   - `softMoe_gd_global_conv`: for ALL `0 < η < 2`, ALL `d₀ ≥ 0, β₀ ≥ 0` with `(d₀, β₀) ≠ (0, 0)`
     (covering exact **`β₀ = 0, d₀ > 0`** spontaneous router split, exact **`d₀ = 0, β₀ > 0`**
     zero-expert emergence, and arbitrary **`d₀ > 1`**!):
     proves `β_k → +∞`, `gateT β_k → 1`, `w₀(k) → +1`, `w₁(k) → -1`, and **`L_k → 0`**!

3. **Exact Two-Sided `Θ(1/k)` Softmax-Router Saturation Rate (`0 < η ≤ 1/2`)**:
   - `softMoe_gd_two_sided_inv_k_rate`: for ALL `0 < η ≤ 1/2`, `0 ≤ d₀ ≤ 1`, `β₀ ≥ 0`,
     `(d₀, β₀) ≠ (0, 0)`: proves **both**
     - global lower bound `∀ k, 1 / (2 (a₀ + 2 η k)) ≤ L_k` (and `1 / (a₀ + 2 η k) ≤ 1 - gateT β_k`), AND
     - matching upper bound `∃ C > 0, ∀ k, 1 - gateT β_k ≤ C / (k + 1) ∧ L_k ≤ C / (k + 1)`!

4. **Self-Correcting Router Bias (`r₀ > 0, s = 0, β ≥ 0, d > 0`) & Concrete Witness**:
   - `softMoe_bias_self_corrects`: at `s = 0, d > 0, r₀ > 0, β ≥ 0`, `∂L/∂r₀ > 0` (when `β > 0`)
     AND `∂L/∂β < 0`, so GD simultaneously shrinks collapse bias `r₀` toward `0` while opening `β`!
   - `a51_coupled_soft_moe_witness`: spontaneous split from `(0, 0, 1/2, -1/2)` with `η = 1/2`
     (`L_k = Θ(1/k)`), zero-expert emergence from `(0, 1, 0, 0)`, strict saddle at `(0, 0, 0, 0)`,
     and `r₀ = 100` collapse-bias escape (`∂L/∂β < 0 ∧ ∂L/∂r₀ > 0`).
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.A50SelSSMAndMoE

namespace TheoryLab.NNSubRiemannian.A51CoupledSoftMoE

/-! ### 1. Exact `gateT` API, 4-Parameter Factorization & All 4 Gradients -/

/-- Centered gate probability `gateT x = 2 σ(x) - 1 = tanh(x / 2) ∈ (-1, 1)`. -/
noncomputable def gateT (x : ℝ) : ℝ := 2 * selSigmoid x - 1

lemma gateT_bounds (x : ℝ) : -1 < gateT x ∧ gateT x < 1 := by
  obtain ⟨h0, h1⟩ := selSigmoid_bounds x
  unfold gateT; constructor <;> linarith

lemma gateT_neg (x : ℝ) : gateT (-x) = -gateT x := by
  unfold gateT; rw [← one_sub_selSigmoid x]; ring

lemma gateT_zero : gateT 0 = 0 := by
  unfold gateT selSigmoid; norm_num

lemma gateT_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < gateT x := by
  unfold gateT selSigmoid
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  have hgt : (1 / 2 : ℝ) < (1 + Real.exp (-x))⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ hpos (by linarith)
  linarith

lemma gateT_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gateT x := by
  rcases hx.eq_or_lt with rfl | h
  · exact gateT_zero.ge
  · exact (gateT_pos_of_pos h).le

lemma one_sub_gateT (x : ℝ) : 1 - gateT x = 2 / (1 + Real.exp x) := by
  unfold gateT
  have h1 : 1 - selSigmoid x = selSigmoid (-x) := one_sub_selSigmoid x
  have h2 : 1 - (2 * selSigmoid x - 1) = 2 * selSigmoid (-x) := by linarith
  rw [h2]; unfold selSigmoid; simp [div_eq_mul_inv]

lemma one_sub_gateT_sq (x : ℝ) : 1 - gateT x ^ 2 = 4 * selSigmoid x * (1 - selSigmoid x) := by
  unfold gateT; ring

lemma one_sub_gateT_sq_pos (x : ℝ) : 0 < 1 - gateT x ^ 2 := by
  rw [one_sub_gateT_sq]
  obtain ⟨h0, h1⟩ := selSigmoid_bounds x
  exact mul_pos (mul_pos (by norm_num) h0) (by linarith)

lemma gateT_strictMono : StrictMono gateT := fun x y hxy => by
  have h1 : 1 - gateT y < 1 - gateT x := by
    rw [one_sub_gateT, one_sub_gateT]
    have hex : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
    have hpx : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hpy : 0 < 1 + Real.exp y := by linarith [Real.exp_pos y]
    exact div_lt_div_of_pos_left (by norm_num) hpx (by linarith)
  linarith

lemma hasDerivAt_gateT (x : ℝ) : HasDerivAt gateT ((1 - gateT x ^ 2) / 2) x := by
  unfold gateT
  refine (((hasDerivAt_selSigmoid x).const_mul 2).sub_const 1).congr_deriv ?_
  ring

lemma gateT_sub_le {x y : ℝ} (hxy : x ≤ y) : gateT y - gateT x ≤ (1 / 2 : ℝ) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope gateT (fun z => (1 - gateT z ^ 2) / 2) hlt
      (fun z _ => (hasDerivAt_gateT z).continuousAt.continuousWithinAt)
      (fun z _ => hasDerivAt_gateT z)
    have hbd : (1 - gateT c ^ 2) / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (gateT c)]
    rw [hc] at hbd
    have hpos : 0 < y - x := sub_pos.mpr hlt
    exact (div_le_iff₀ hpos).mp hbd

lemma tendsto_gateT_atTop : Tendsto gateT atTop (nhds 1) := by
  have hfun : gateT = fun x => 1 - 2 / (1 + Real.exp x) := by
    ext x; linarith [one_sub_gateT x]
  rw [hfun]
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp x) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop
  have hzero : Tendsto (fun x : ℝ => 2 / (1 + Real.exp x)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.sub hzero

/-- Exact simplified form of `A50.softMoeSwitchLoss` in terms of `selSigmoid`. -/
lemma softMoeSwitchLoss_eq_sig (r0 β w0 w1 : ℝ) :
    softMoeSwitchLoss r0 β w0 w1 =
      (1 / 4 : ℝ) * (selSigmoid (r0 + β) * (w0 - 1) ^ 2 +
        (1 - selSigmoid (r0 + β)) * (w1 - 1) ^ 2 +
        selSigmoid (r0 - β) * (w0 + 1) ^ 2 +
        (1 - selSigmoid (r0 - β)) * (w1 + 1) ^ 2) := by
  unfold softMoeSwitchLoss
  simp [Fin.sum_univ_four, switchX, switchY]
  ring

/-- **Exact 4-Parameter `(r₀, β, s, d)` Orthogonal Decomposition**:
with `s = (w₀ + w₁)/2`, `d = (w₀ - w₁)/2`, `t_± = gateT (r₀ ± β)`. -/
theorem softMoeSwitchLoss_sd_eq (r0 β s d : ℝ) :
    let tp := gateT (r0 + β)
    let tm := gateT (r0 - β)
    softMoeSwitchLoss r0 β (s + d) (s - d) =
      (1 / 4 : ℝ) * (s + d * tp - 1) ^ 2 +
      (1 / 4 : ℝ) * (s + d * tm + 1) ^ 2 +
      (1 / 4 : ℝ) * d ^ 2 * ((1 - tp ^ 2) + (1 - tm ^ 2)) := by
  intro tp tm; rw [softMoeSwitchLoss_eq_sig]; dsimp only [tp, tm, gateT]; ring

/-- Specialization to the invariant manifold `r₀ = 0, w₀ = -w₁ = d`. -/
lemma softMoeSwitchLoss_symm (β d : ℝ) :
    softMoeSwitchLoss 0 β d (-d) =
      (1 / 2 : ℝ) * (d - gateT β) ^ 2 + (1 / 2 : ℝ) * (1 - gateT β ^ 2) := by
  have h := softMoeSwitchLoss_sd_eq 0 β 0 d
  dsimp only at h
  rw [show (0 : ℝ) + β = β by ring, show (0 : ℝ) - β = -β by ring,
      show (0 : ℝ) + d = d by ring, show (0 : ℝ) - d = -d by ring, gateT_neg] at h
  rw [h]; ring

/-- Exact partial derivative functions for all 4 parameters `(r₀, β, w₀, w₁)`. -/
noncomputable def softMoeGradR (r0 β w0 w1 : ℝ) : ℝ :=
  let s := (w0 + w1) / 2
  let d := (w0 - w1) / 2
  let tp := gateT (r0 + β)
  let tm := gateT (r0 - β)
  (1 / 4 : ℝ) * d * ((s - 1) * (1 - tp ^ 2) + (s + 1) * (1 - tm ^ 2))

noncomputable def softMoeGradB (r0 β w0 w1 : ℝ) : ℝ :=
  let s := (w0 + w1) / 2
  let d := (w0 - w1) / 2
  let tp := gateT (r0 + β)
  let tm := gateT (r0 - β)
  (1 / 4 : ℝ) * d * ((s - 1) * (1 - tp ^ 2) - (s + 1) * (1 - tm ^ 2))

noncomputable def softMoeGradW0 (r0 β w0 _w1 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (selSigmoid (r0 + β) * (w0 - 1) + selSigmoid (r0 - β) * (w0 + 1))

noncomputable def softMoeGradW1 (r0 β _w0 w1 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((1 - selSigmoid (r0 + β)) * (w1 - 1) + (1 - selSigmoid (r0 - β)) * (w1 + 1))

/-- **Exact `HasDerivAt` for ALL 4 Parameters of `softMoeSwitchLoss`**. -/
theorem hasDerivAt_softMoe_all4 (r0 β w0 w1 : ℝ) :
    HasDerivAt (fun r => softMoeSwitchLoss r β w0 w1) (softMoeGradR r0 β w0 w1) r0 ∧
    HasDerivAt (fun b => softMoeSwitchLoss r0 b w0 w1) (softMoeGradB r0 β w0 w1) β ∧
    HasDerivAt (fun u => softMoeSwitchLoss r0 β u w1) (softMoeGradW0 r0 β w0 w1) w0 ∧
    HasDerivAt (fun v => softMoeSwitchLoss r0 β w0 v) (softMoeGradW1 r0 β w0 w1) w1 := by
  have hsd : ∀ r b : ℝ,
      let s := (w0 + w1) / 2
      let d := (w0 - w1) / 2
      softMoeSwitchLoss r b w0 w1 =
        (1 / 2 : ℝ) * (s ^ 2 + d ^ 2 + 1) +
        (1 / 2 : ℝ) * d * ((s - 1) * gateT (r + b) + (s + 1) * gateT (r - b)) := fun r b => by
    have h := softMoeSwitchLoss_sd_eq r b ((w0 + w1) / 2) ((w0 - w1) / 2)
    rw [show (w0 + w1) / 2 + (w0 - w1) / 2 = w0 by ring,
        show (w0 + w1) / 2 - (w0 - w1) / 2 = w1 by ring] at h
    dsimp only at h ⊢; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun r => softMoeSwitchLoss r β w0 w1) = fun r =>
        (1 / 2 : ℝ) * (((w0 + w1) / 2) ^ 2 + ((w0 - w1) / 2) ^ 2 + 1) +
        (1 / 2 : ℝ) * ((w0 - w1) / 2) * (((w0 + w1) / 2 - 1) * gateT (r + β) + ((w0 + w1) / 2 + 1) * gateT (r - β)) :=
      funext fun r => hsd r β
    rw [hfn]
    have htp := (hasDerivAt_gateT (r0 + β)).comp r0 ((hasDerivAt_id r0).add_const β)
    have htm := (hasDerivAt_gateT (r0 - β)).comp r0 ((hasDerivAt_id r0).sub_const β)
    refine (((htp.const_mul ((w0 + w1) / 2 - 1)).add (htm.const_mul ((w0 + w1) / 2 + 1))).const_mul
      ((1 / 2 : ℝ) * ((w0 - w1) / 2)) |>.const_add _).congr_deriv ?_
    unfold softMoeGradR; dsimp only; ring
  · have hfn : (fun b => softMoeSwitchLoss r0 b w0 w1) = fun b =>
        (1 / 2 : ℝ) * (((w0 + w1) / 2) ^ 2 + ((w0 - w1) / 2) ^ 2 + 1) +
        (1 / 2 : ℝ) * ((w0 - w1) / 2) * (((w0 + w1) / 2 - 1) * gateT (r0 + b) + ((w0 + w1) / 2 + 1) * gateT (r0 - b)) :=
      funext fun b => hsd r0 b
    rw [hfn]
    have htp := (hasDerivAt_gateT (r0 + β)).comp β ((hasDerivAt_id β).const_add r0)
    have htm := (hasDerivAt_gateT (r0 - β)).comp β (((hasDerivAt_id β).const_sub r0))
    refine (((htp.const_mul ((w0 + w1) / 2 - 1)).add (htm.const_mul ((w0 + w1) / 2 + 1))).const_mul
      ((1 / 2 : ℝ) * ((w0 - w1) / 2)) |>.const_add _).congr_deriv ?_
    unfold softMoeGradB; dsimp only; ring
  · have hfn : (fun u => softMoeSwitchLoss r0 β u w1) = fun u =>
        (1 / 4 : ℝ) * (selSigmoid (r0 + β) * (u - 1) ^ 2 +
          (1 - selSigmoid (r0 + β)) * (w1 - 1) ^ 2 +
          selSigmoid (r0 - β) * (u + 1) ^ 2 +
          (1 - selSigmoid (r0 - β)) * (w1 + 1) ^ 2) := funext fun u => softMoeSwitchLoss_eq_sig _ _ _ _
    rw [hfn]
    have h1 := (((hasDerivAt_id w0).sub_const 1).pow 2).const_mul (selSigmoid (r0 + β))
    have h2 := (((hasDerivAt_id w0).add_const 1).pow 2).const_mul (selSigmoid (r0 - β))
    refine (((h1.add_const _).add h2).add_const _ |>.const_mul (1 / 4 : ℝ)).congr_deriv ?_
    unfold softMoeGradW0; dsimp only [id]; ring
  · have hfn : (fun v => softMoeSwitchLoss r0 β w0 v) = fun v =>
        (1 / 4 : ℝ) * (selSigmoid (r0 + β) * (w0 - 1) ^ 2 +
          (1 - selSigmoid (r0 + β)) * (v - 1) ^ 2 +
          selSigmoid (r0 - β) * (w0 + 1) ^ 2 +
          (1 - selSigmoid (r0 - β)) * (v + 1) ^ 2) := funext fun v => softMoeSwitchLoss_eq_sig _ _ _ _
    rw [hfn]
    have h1 := (((hasDerivAt_id w1).sub_const 1).pow 2).const_mul (1 - selSigmoid (r0 + β))
    have h2 := (((hasDerivAt_id w1).add_const 1).pow 2).const_mul (1 - selSigmoid (r0 - β))
    refine ((((h1.const_add _).add_const _).add h2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
    unfold softMoeGradW1; dsimp only [id]; ring

/-- **Universal Router-Specialization Sign Theorem**:
Whenever `w₀ > w₁` (`d > 0`) and `|(w₀ + w₁)/2| < 1`, **`∂L/∂β < 0` strictly for ALL `(r₀, β) ∈ ℝ²`** —
even when `r₀ = 100` (99.9999% collapsed) or `β = 0`! -/
theorem softMoe_beta_grad_strict_neg_all_bias (r0 β w0 w1 : ℝ)
    (hd : w1 < w0) (hs : |w0 + w1| < 2) :
    softMoeGradB r0 β w0 w1 < 0 := by
  unfold softMoeGradB; dsimp only
  have h1 : (w0 + w1) / 2 - 1 < 0 := by linarith [(abs_lt.mp hs).2]
  have h2 : 0 < (w0 + w1) / 2 + 1 := by linarith [(abs_lt.mp hs).1]
  have hp : 0 < 1 - gateT (r0 + β) ^ 2 := one_sub_gateT_sq_pos _
  have hm : 0 < 1 - gateT (r0 - β) ^ 2 := one_sub_gateT_sq_pos _
  have hneg : ((w0 + w1) / 2 - 1) * (1 - gateT (r0 + β) ^ 2) -
      ((w0 + w1) / 2 + 1) * (1 - gateT (r0 - β) ^ 2) < 0 := by
    linarith [mul_neg_of_neg_of_pos h1 hp, mul_pos h2 hm]
  exact mul_neg_of_pos_of_neg (by linarith) hneg

/-- **Self-Correcting Router Bias (`s = 0, d > 0, r₀ > 0, β > 0`)**:
At `w₀ = -w₁ > 0`, `∂L/∂r₀ > 0` AND `∂L/∂β < 0` strictly — GD simultaneously pulls
collapse bias `r₀` back toward `0` while driving router slope `β` upward! -/
theorem softMoe_bias_self_corrects {r0 β w : ℝ} (hr : 0 < r0) (hβ : 0 < β) (hw : 0 < w) :
    0 < softMoeGradR r0 β w (-w) ∧ softMoeGradB r0 β w (-w) < 0 := by
  constructor
  · unfold softMoeGradR; dsimp only
    have hgt_sq : gateT (r0 - β) ^ 2 < gateT (r0 + β) ^ 2 := by
      have h1 : |r0 - β| < r0 + β := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hpos : gateT (r0 - β) < gateT (r0 + β) := gateT_strictMono (by linarith)
      have hneg : -gateT (r0 + β) < gateT (r0 - β) := by
        rw [← gateT_neg]; exact gateT_strictMono (by linarith)
      rw [← sq_abs (gateT (r0 - β)), ← sq_abs (gateT (r0 + β))]
      have habs : |gateT (r0 - β)| < |gateT (r0 + β)| := by
        rw [abs_of_pos (gateT_pos_of_pos (by linarith : 0 < r0 + β))]
        exact abs_lt.mpr ⟨hneg, hpos⟩
      exact pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)
    have hval : (1 / 4 : ℝ) * ((w - -w) / 2) *
        (((w + -w) / 2 - 1) * (1 - gateT (r0 + β) ^ 2) +
         ((w + -w) / 2 + 1) * (1 - gateT (r0 - β) ^ 2)) =
        (w / 4) * (gateT (r0 + β) ^ 2 - gateT (r0 - β) ^ 2) := by ring
    rw [hval]; exact mul_pos (by linarith) (sub_pos.mpr hgt_sq)
  · exact softMoe_beta_grad_strict_neg_all_bias r0 β w (-w) (by linarith) (by simp)

/-- **Exact Strict-Saddle Geometry at `(0, 0, 0, 0)`**:
`L = 1/2`, ALL 4 gradients vanish, yet for ALL `ε > 0`, `(d, β) = (gateT ε, ε)` strictly drops loss below `1/2` while `(gateT ε, -ε)` strictly raises loss above `1/2`! -/
theorem softMoe_saddle_curvature :
    softMoeSwitchLoss 0 0 0 0 = 1 / 2 ∧
    softMoeGradR 0 0 0 0 = 0 ∧ softMoeGradB 0 0 0 0 = 0 ∧
    softMoeGradW0 0 0 0 0 = 0 ∧ softMoeGradW1 0 0 0 0 = 0 ∧
    ∀ ε : ℝ, 0 < ε →
      softMoeSwitchLoss 0 ε (gateT ε) (-gateT ε) < 1 / 2 ∧
      1 / 2 < softMoeSwitchLoss 0 (-ε) (gateT ε) (-gateT ε) := by
  refine ⟨by have h0 := softMoeSwitchLoss_symm 0 0; rw [neg_zero, gateT_zero] at h0; rw [h0]; norm_num,
    by simp [softMoeGradR, gateT_zero], by simp [softMoeGradB, gateT_zero],
    by norm_num [softMoeGradW0, selSigmoid], by norm_num [softMoeGradW1, selSigmoid], ?_⟩
  intro ε hε0
  have ht_pos : 0 < gateT ε := gateT_pos_of_pos hε0
  constructor
  · rw [softMoeSwitchLoss_symm]; nlinarith [sq_pos_of_pos ht_pos]
  · rw [softMoeSwitchLoss_symm, gateT_neg]; nlinarith [sq_pos_of_pos ht_pos]

/-! ### 2. Full 4-Parameter Discrete GD & Global Convergence (`0 < η < 2`) -/

/-- Exact full 4-parameter discrete gradient-descent step on `A50.softMoeSwitchLoss`. -/
noncomputable def softMoeGDStep (η : ℝ) (st : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (r, β, w0, w1) := st
  (r - η * softMoeGradR r β w0 w1,
   β - η * softMoeGradB r β w0 w1,
   w0 - η * softMoeGradW0 r β w0 w1,
   w1 - η * softMoeGradW1 r β w0 w1)

/-- `k`-step discrete GD trajectory on `(r₀, β, w₀, w₁)`. -/
noncomputable def softMoeGDIter (η : ℝ) (st₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  (softMoeGDStep η)^[k] st₀

/-- Exact closed form of `softMoeGDStep` on the symmetric manifold `(0, β, d, -d)`. -/
lemma softMoeGDStep_symm (η β d : ℝ) :
    softMoeGDStep η (0, β, d, -d) =
      (0,
       β + (η / 2) * d * (1 - gateT β ^ 2),
       (1 - η / 2) * d + (η / 2) * gateT β,
       -((1 - η / 2) * d + (η / 2) * gateT β)) := by
  have h1 : softMoeGradR 0 β d (-d) = 0 := by
    unfold softMoeGradR; dsimp only; rw [zero_add, zero_sub, gateT_neg]; ring
  have h2 : softMoeGradB 0 β d (-d) = -(1 / 2 : ℝ) * d * (1 - gateT β ^ 2) := by
    unfold softMoeGradB; dsimp only; rw [zero_add, zero_sub, gateT_neg]; ring
  have h3 : softMoeGradW0 0 β d (-d) = (1 / 2 : ℝ) * (d - gateT β) := by
    unfold softMoeGradW0; rw [zero_add, zero_sub, ← one_sub_selSigmoid β]; unfold gateT; ring
  have h4 : softMoeGradW1 0 β d (-d) = -(1 / 2 : ℝ) * (d - gateT β) := by
    unfold softMoeGradW1; rw [zero_add, zero_sub, ← one_sub_selSigmoid β]; unfold gateT; ring
  unfold softMoeGDStep; dsimp only; rw [h1, h2, h3, h4]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- **Exact Invariant Manifold**: `r₀ = 0, w₀ + w₁ = 0` is preserved for ALL `k : ℕ, η : ℝ`. -/
theorem softMoeGDStep_symm_invariance (η β₀ d₀ : ℝ) (k : ℕ) :
    let st := softMoeGDIter η (0, β₀, d₀, -d₀) k
    st.1 = 0 ∧ st.2.2.2 = -st.2.2.1 := by
  induction k with
  | zero => simp [softMoeGDIter]
  | succ k ih =>
    intro st
    have hstep : softMoeGDIter η (0, β₀, d₀, -d₀) (k + 1) =
        softMoeGDStep η (softMoeGDIter η (0, β₀, d₀, -d₀) k) :=
      Function.iterate_succ_apply' _ _ _
    set p := softMoeGDIter η (0, β₀, d₀, -d₀) k
    have hp : p = (0, p.2.1, p.2.2.1, -p.2.2.1) :=
      Prod.ext ih.1 (Prod.ext rfl (Prod.ext rfl ih.2))
    dsimp only [st]; rw [hstep, hp, softMoeGDStep_symm]
    exact ⟨rfl, rfl⟩

/-- Linear contracting recurrence forced to `0` by a vanishing perturbation. -/
private lemma linear_filter_tendsto_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {e δ : ℕ → ℝ} (hstep : ∀ k, e (k + 1) = α * e k + δ k)
    (hδ : Tendsto δ atTop (nhds 0)) :
    Tendsto e atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hδ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hδ ((1 - α) * ε / 2) (div_pos (mul_pos (by linarith) hε) (by norm_num))
  have hdec : ∀ m : ℕ, |e (N + m)| ≤ α ^ m * |e N| + ε / 2 := by
    intro m; induction m with
    | zero => simp; linarith
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, hstep]
      have hdm : |δ (N + m)| < (1 - α) * ε / 2 := by
        simpa [Real.dist_eq, sub_zero] using hN (N + m) (by omega)
      calc |α * e (N + m) + δ (N + m)|
          ≤ |α * e (N + m)| + |δ (N + m)| := abs_add_le _ _
        _ = α * |e (N + m)| + |δ (N + m)| := by rw [abs_mul, abs_of_nonneg hα0]
        _ ≤ α * (α ^ m * |e N| + ε / 2) + (1 - α) * ε / 2 := by nlinarith
        _ = α ^ (m + 1) * |e N| + ε / 2 := by rw [pow_succ']; ring
  have hpow : Tendsto (fun m : ℕ => α ^ m * |e N|) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const |e N|
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by linarith)
  refine ⟨N + M, fun k hk => ?_⟩
  have hm := hM (k - N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hα0 _) (abs_nonneg _))] at hm
  rw [Real.dist_eq, sub_zero, show k = N + (k - N) by omega]
  linarith [hdec (k - N)]

/-- **A51 Main Theorem 1 (`FULL_TARGET` — Global Discrete-GD Convergence for ALL `0 < η < 2`)**:
For ANY `0 < η < 2`, ANY `β₀ ≥ 0, d₀ ≥ 0` with `(β₀, d₀) ≠ (0, 0)` (including exact
**`β₀ = 0, d₀ > 0`**, exact **`d₀ = 0, β₀ > 0`**, and arbitrary **`d₀ > 1`**!):
full 4-parameter discrete GD converges globally to `(0, +∞, 1, -1)` with **`L_k → 0`**! -/
theorem softMoe_gd_global_conv {η β₀ d₀ : ℝ}
    (hη0 : 0 < η) (hη2 : η < 2) (hβ0 : 0 ≤ β₀) (hd0 : 0 ≤ d₀) (hne : β₀ ≠ 0 ∨ d₀ ≠ 0) :
    let traj := softMoeGDIter η (0, β₀, d₀, -d₀)
    (∀ k, (traj k).1 = 0 ∧ (traj k).2.2.2 = -(traj k).2.2.1) ∧
    (∀ k, 0 ≤ (traj k).2.1 ∧ 0 ≤ (traj k).2.2.1) ∧
    Monotone (fun k => (traj k).2.1) ∧
    Tendsto (fun k => (traj k).2.1) atTop atTop ∧
    Tendsto (fun k => gateT (traj k).2.1) atTop (nhds 1) ∧
    Tendsto (fun k => (traj k).2.2.1) atTop (nhds 1) ∧
    Tendsto (fun k => (traj k).2.2.2) atTop (nhds (-1)) ∧
    Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0) := by
  intro traj
  let β : ℕ → ℝ := fun k => (traj k).2.1
  let d : ℕ → ℝ := fun k => (traj k).2.2.1
  have hinv : ∀ k, (traj k).1 = 0 ∧ (traj k).2.2.2 = -(traj k).2.2.1 :=
    fun k => softMoeGDStep_symm_invariance η β₀ d₀ k
  have hstep : ∀ k, β (k + 1) = β k + (η / 2) * d k * (1 - gateT (β k) ^ 2) ∧
      d (k + 1) = (1 - η / 2) * d k + (η / 2) * gateT (β k) := fun k => by
    have h1 : traj (k + 1) = softMoeGDStep η (traj k) := Function.iterate_succ_apply' _ _ _
    have hp : traj k = (0, β k, d k, -d k) :=
      Prod.ext (hinv k).1 (Prod.ext rfl (Prod.ext rfl (hinv k).2))
    constructor
    · dsimp only [β]; rw [h1, hp, softMoeGDStep_symm]
    · dsimp only [d]; rw [h1, hp, softMoeGDStep_symm]
  have hnn : ∀ k, 0 ≤ β k ∧ 0 ≤ d k := by
    intro k; induction k with
    | zero => exact ⟨hβ0, hd0⟩
    | succ k ih =>
      obtain ⟨hβs, hds⟩ := hstep k
      have h1 : 0 ≤ (η / 2) * d k * (1 - gateT (β k) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) ih.2) (one_sub_gateT_sq_pos _).le
      have h2 : 0 ≤ gateT (β k) := gateT_nonneg_of_nonneg ih.1
      exact ⟨by linarith, by rw [hds]; exact add_nonneg (mul_nonneg (by linarith) ih.2) (mul_nonneg (by linarith) h2)⟩
  have hmono : Monotone β := monotone_nat_of_le_succ fun k => by
    rw [(hstep k).1]
    have h1 : 0 ≤ (η / 2) * d k * (1 - gateT (β k) ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (hnn k).2) (one_sub_gateT_sq_pos _).le
    linarith
  have hβ1_pos : 0 < β 1 := by
    rw [(hstep 0).1]
    rcases hne with hb | hd'
    · have hbp : 0 < β 0 := lt_of_le_of_ne hβ0 (Ne.symm hb)
      have h1 : 0 ≤ (η / 2) * d 0 * (1 - gateT (β 0) ^ 2) :=
        mul_nonneg (mul_nonneg (by linarith) (hnn 0).2) (one_sub_gateT_sq_pos _).le
      linarith
    · have hdp : 0 < d 0 := lt_of_le_of_ne hd0 (Ne.symm hd')
      have h1 : 0 < (η / 2) * d 0 * (1 - gateT (β 0) ^ 2) :=
        mul_pos (mul_pos (by linarith) hdp) (one_sub_gateT_sq_pos _)
      linarith [(hnn 0).1]
  have ht1_pos : 0 < gateT (β 1) := gateT_pos_of_pos hβ1_pos
  have ht_ge : ∀ k ≥ 1, gateT (β 1) ≤ gateT (β k) := fun k hk =>
    gateT_strictMono.monotone (hmono hk)
  have hβ_atTop : Tendsto β atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    by_contra hnot; push_neg at hnot
    have hβ_le : ∀ k, β k ≤ B := fun k => by
      obtain ⟨j, hj1, hj2⟩ := hnot k
      exact (hmono hj1).trans hj2.le
    have hT_lt : gateT B < 1 := (gateT_bounds B).2
    have hT_pos : 0 < gateT B := lt_of_lt_of_le ht1_pos (gateT_strictMono.monotone (hβ_le 1))
    have hgap_pos : 0 < 1 - gateT B ^ 2 := one_sub_gateT_sq_pos B
    have h1m_ge : ∀ k, 1 - gateT B ^ 2 ≤ 1 - gateT (β k) ^ 2 := fun k => by
      have h0 : 0 ≤ gateT (β k) := gateT_nonneg_of_nonneg (hnn k).1
      have hle : gateT (β k) ≤ gateT B := gateT_strictMono.monotone (hβ_le k)
      nlinarith
    -- Once `d k ≥ t1 / 2`, it stays `≥ t1 / 2`; before that it rises by `≥ (η/4) * t1` per step!
    set t1 := gateT (β 1)
    have hd_stay : ∀ k ≥ 1, t1 / 2 ≤ d k → t1 / 2 ≤ d (k + 1) := fun k hk hdk => by
      rw [(hstep k).2]
      have ht := ht_ge k hk
      nlinarith
    have hd_enter : ∃ K ≥ 1, t1 / 2 ≤ d K := by
      by_contra hnever; push_neg at hnever
      have hrise : ∀ m : ℕ, d (1 + m) ≥ d 1 + (m : ℝ) * ((η / 4) * t1) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [show 1 + (m + 1) = (1 + m) + 1 by omega, (hstep (1 + m)).2]
          have hdm := hnever (1 + m) (by omega)
          have htm := ht_ge (1 + m) (by omega)
          have hinc : (η / 4) * t1 ≤ (η / 2) * (gateT (β (1 + m)) - d (1 + m)) := by nlinarith
          push_cast; linarith
      obtain ⟨m, hm⟩ := exists_nat_gt ((t1 / 2) / ((η / 4) * t1))
      have hstep_pos : 0 < (η / 4) * t1 := by positivity
      have hbig : t1 / 2 < (m : ℝ) * ((η / 4) * t1) := (div_lt_iff₀ hstep_pos).mp hm
      linarith [hrise m, (hnn 1).2, hnever (1 + m) (by omega)]
    obtain ⟨K, hK1, hK⟩ := hd_enter
    have hd_ge : ∀ m : ℕ, t1 / 2 ≤ d (K + m) := by
      intro m; induction m with
      | zero => simpa using hK
      | succ m ih =>
        rw [show K + (m + 1) = (K + m) + 1 by omega]
        exact hd_stay (K + m) (by omega) ih
    have hβ_rise : ∀ m : ℕ, β (K + m) ≥ β K + (m : ℝ) * ((η / 4) * t1 * (1 - gateT B ^ 2)) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [show K + (m + 1) = (K + m) + 1 by omega, (hstep (K + m)).1]
        have hdm := hd_ge m
        have hgm := h1m_ge (K + m)
        have hinc : (η / 4) * t1 * (1 - gateT B ^ 2) ≤ (η / 2) * d (K + m) * (1 - gateT (β (K + m)) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hdm (show 0 ≤ η / 2 by linarith),
            mul_le_mul_of_nonneg_left hgm (mul_nonneg (show 0 ≤ η / 2 by linarith) (hnn (K + m)).2)]
        push_cast; linarith
    have hc_pos : 0 < (η / 4) * t1 * (1 - gateT B ^ 2) := by positivity
    obtain ⟨m, hm⟩ := exists_nat_gt ((B - β K) / ((η / 4) * t1 * (1 - gateT B ^ 2)))
    have hbig : B - β K < (m : ℝ) * ((η / 4) * t1 * (1 - gateT B ^ 2)) := (div_lt_iff₀ hc_pos).mp hm
    linarith [hβ_rise m, hβ_le (K + m)]
  have ht_conv : Tendsto (fun k => gateT (β k)) atTop (nhds 1) :=
    tendsto_gateT_atTop.comp hβ_atTop
  have hd_sub : Tendsto (fun k => d k - 1) atTop (nhds 0) :=
    linear_filter_tendsto_zero (α := 1 - η / 2) (by linarith) (by linarith)
      (e := fun k => d k - 1) (δ := fun k => (η / 2) * (gateT (β k) - 1))
      (fun k => by dsimp only; rw [(hstep k).2]; ring)
      (by simpa using (ht_conv.sub_const 1).const_mul (η / 2))
  have hd_conv : Tendsto d atTop (nhds 1) := by simpa using hd_sub.add_const 1
  have hw1_conv : Tendsto (fun k => (traj k).2.2.2) atTop (nhds (-1)) := by
    have : (fun k => (traj k).2.2.2) = fun k => -d k := funext fun k => (hinv k).2
    rw [this]; exact hd_conv.neg
  have hL_conv : Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0) := by
    have hfn : (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) =
        fun k => (1 / 2 : ℝ) * (d k - gateT (β k)) ^ 2 + (1 / 2 : ℝ) * (1 - gateT (β k) ^ 2) := by
      ext k; rw [(hinv k).1, (hinv k).2]; exact softMoeSwitchLoss_symm (β k) (d k)
    rw [hfn]
    have h1 : Tendsto (fun k => (1 / 2 : ℝ) * (d k - gateT (β k)) ^ 2) atTop (nhds 0) := by
      simpa using ((hd_conv.sub ht_conv).pow 2).const_mul (1 / 2 : ℝ)
    have h2 : Tendsto (fun k => (1 / 2 : ℝ) * (1 - gateT (β k) ^ 2)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht_conv.pow 2)).const_mul (1 / 2 : ℝ)
    simpa using h1.add h2
  exact ⟨hinv, hnn, hmono, hβ_atTop, ht_conv, hd_conv, hw1_conv, hL_conv⟩

/-! ### 3. Exact Two-Sided `Θ(1/k)` Softmax-Router Saturation Rate (`0 < η ≤ 1/2`) -/

/-- Elementary `exp x - 1 ≤ 2 x` for `0 ≤ x ≤ 1/2` (one line from `Real.add_one_le_exp (-x)`). -/
private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  nlinarith

/-- **A51 Main Theorem 2 (`FULL_TARGET` — Exact Two-Sided `Θ(1/k)` Softmax-MoE Rate)**:
For ALL `0 < η ≤ 1/2`, ALL `0 ≤ d₀ ≤ 1`, `β₀ ≥ 0`, `(β₀, d₀) ≠ (0, 0)`:
with `a₀ = (1 + e^{β₀})/2 = (1 - gateT β₀)⁻¹`:
- **Global lower bound (`∀ k : ℕ`)**: `1 / (a₀ + 2 η k) ≤ 1 - gateT β_k` and `1 / (2 (a₀ + 2 η k)) ≤ L_k`;
- **Matching upper bound**: `∃ C > 0, ∀ k : ℕ, 1 - gateT β_k ≤ C / (k + 1) ∧ L_k ≤ C / (k + 1)`. -/
theorem softMoe_gd_two_sided_inv_k_rate {η β₀ d₀ : ℝ}
    (hη0 : 0 < η) (hηh : η ≤ 1 / 2) (hβ0 : 0 ≤ β₀) (hd0 : 0 ≤ d₀) (hd1 : d₀ ≤ 1)
    (hne : β₀ ≠ 0 ∨ d₀ ≠ 0) :
    let traj := softMoeGDIter η (0, β₀, d₀, -d₀)
    let a₀ := (1 + Real.exp β₀) / 2
    (∀ k : ℕ, 1 / (a₀ + 2 * η * (k : ℝ)) ≤ 1 - gateT (traj k).2.1 ∧
      1 / (2 * (a₀ + 2 * η * (k : ℝ))) ≤
        softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) ∧
    (∃ C > 0, ∀ k : ℕ,
      1 - gateT (traj k).2.1 ≤ C / ((k : ℝ) + 1) ∧
      softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2 ≤ C / ((k : ℝ) + 1)) := by
  intro traj a₀
  obtain ⟨hinv, hnn, hmono, _, ht_conv, hd_conv, _, _⟩ :=
    softMoe_gd_global_conv hη0 (by linarith) hβ0 hd0 hne
  let β : ℕ → ℝ := fun k => (traj k).2.1
  let d : ℕ → ℝ := fun k => (traj k).2.2.1
  let u : ℕ → ℝ := fun k => 1 - gateT (β k)
  let a : ℕ → ℝ := fun k => (1 + Real.exp (β k)) / 2
  have hstep : ∀ k, β (k + 1) = β k + (η / 2) * d k * (1 - gateT (β k) ^ 2) ∧
      d (k + 1) = (1 - η / 2) * d k + (η / 2) * gateT (β k) := fun k => by
    have h1 : traj (k + 1) = softMoeGDStep η (traj k) := Function.iterate_succ_apply' _ _ _
    have hp : traj k = (0, β k, d k, -d k) :=
      Prod.ext (hinv k).1 (Prod.ext rfl (Prod.ext rfl (hinv k).2))
    constructor
    · dsimp only [β]; rw [h1, hp, softMoeGDStep_symm]
    · dsimp only [d]; rw [h1, hp, softMoeGDStep_symm]
  have hu_eq : ∀ k, u k = (a k)⁻¹ := fun k => by
    dsimp only [u, a]; rw [one_sub_gateT]; field_simp [(by positivity : 0 < 1 + Real.exp (β k)).ne']
  have ha_ge1 : ∀ k, 1 ≤ a k := fun k => by
    dsimp only [a]; linarith [Real.one_le_exp (hnn k).1]
  have hu_bounds : ∀ k, 0 < u k ∧ u k ≤ 1 := fun k => by
    rw [hu_eq k]
    exact ⟨inv_pos.mpr (by linarith [ha_ge1 k]), inv_le_one_of_one_le₀ (ha_ge1 k)⟩
  have hd_le1 : ∀ k, d k ≤ 1 := by
    intro k; induction k with
    | zero => exact hd1
    | succ k ih =>
      rw [(hstep k).2]
      have ht := (gateT_bounds (β k)).2.le
      nlinarith
  have ha_diff_eq : ∀ k, a (k + 1) - a k = (Real.exp (β k) / 2) * (Real.exp (β (k + 1) - β k) - 1) := fun k => by
    dsimp only [a]
    have hexp : Real.exp (β (k + 1)) = Real.exp (β k) * Real.exp (β (k + 1) - β k) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hΔβ_bounds : ∀ k,
      (η / 2) * d k * u k ≤ β (k + 1) - β k ∧
      β (k + 1) - β k ≤ η * u k := fun k => by
    have heq : β (k + 1) - β k = (η / 2) * d k * u k * (2 - u k) := by
      rw [(hstep k).1]; dsimp only [u]; ring
    rw [heq]
    have hlo : 1 ≤ 2 - u k := by linarith [(hu_bounds k).2]
    have hhi : 2 - u k ≤ 2 := by linarith [(hu_bounds k).1]
    have hnn1 : 0 ≤ (η / 2) * d k * u k := mul_nonneg (mul_nonneg (by linarith) (hnn k).2) (hu_bounds k).1.le
    constructor
    · nlinarith
    · calc (η / 2) * d k * u k * (2 - u k)
          ≤ (η / 2) * 1 * u k * 2 := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_le1 k) (by linarith : 0 ≤ η / 2)) (hu_bounds k).1.le
            exact mul_le_mul h1 hhi (by linarith) (mul_nonneg (mul_nonneg (by linarith) zero_le_one) (hu_bounds k).1.le)
        _ = η * u k := by ring
  -- Part 1: Global lower bound `a k ≤ a₀ + 2 η k`!
  have ha_hi : ∀ k, a k ≤ a₀ + 2 * η * (k : ℝ) := by
    intro k; induction k with
    | zero => simp [a, β, traj, softMoeGDIter, a₀]
    | succ k ih =>
      have hΔ_nn : 0 ≤ β (k + 1) - β k := sub_nonneg.mpr (hmono (Nat.le_succ k))
      have hΔ_le : β (k + 1) - β k ≤ 1 / 2 := by
        nlinarith [(hΔβ_bounds k).2, (hu_bounds k).2, (hu_bounds k).1, hη0, hηh]
      have hexp : Real.exp (β (k + 1) - β k) - 1 ≤ 2 * (β (k + 1) - β k) :=
        exp_sub_one_le_two_mul hΔ_nn hΔ_le
      have hstep_le : a (k + 1) - a k ≤ 2 * η := by
        rw [ha_diff_eq k]
        have hpos_e : 0 ≤ Real.exp (β k) / 2 := by positivity
        have hle_a : Real.exp (β k) / 2 ≤ a k := by dsimp only [a]; linarith
        calc (Real.exp (β k) / 2) * (Real.exp (β (k + 1) - β k) - 1)
            ≤ a k * (2 * (η * u k)) := mul_le_mul hle_a (hexp.trans (by linarith [(hΔβ_bounds k).2]))
              (by linarith [Real.one_le_exp hΔ_nn]) (by linarith [ha_ge1 k])
          _ = 2 * η * (a k * u k) := by ring
          _ = 2 * η := by rw [hu_eq k, mul_inv_cancel₀ (by linarith [ha_ge1 k])]; ring
      push_cast; linarith
  have hlower : ∀ k : ℕ, 1 / (a₀ + 2 * η * (k : ℝ)) ≤ u k ∧
      1 / (2 * (a₀ + 2 * η * (k : ℝ))) ≤
        softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2 := fun k => by
    have ha_pos : 0 < a k := by linarith [ha_ge1 k]
    have hu_lo : 1 / (a₀ + 2 * η * (k : ℝ)) ≤ u k := by
      rw [hu_eq k, one_div]; exact inv_anti₀ ha_pos (ha_hi k)
    refine ⟨hu_lo, ?_⟩
    rw [(hinv k).1, (hinv k).2, softMoeSwitchLoss_symm]
    have hL_ge : (1 / 2 : ℝ) * u k ≤ (1 / 2 : ℝ) * (d k - gateT (β k)) ^ 2 + (1 / 2 : ℝ) * (1 - gateT (β k) ^ 2) := by
      have h1 : u k ≤ 1 - gateT (β k) ^ 2 := by
        dsimp only [u]
        have : 0 ≤ gateT (β k) := gateT_nonneg_of_nonneg (hnn k).1
        have : gateT (β k) ≤ 1 := (gateT_bounds (β k)).2.le
        nlinarith
      nlinarith [sq_nonneg (d k - gateT (β k))]
    calc 1 / (2 * (a₀ + 2 * η * (k : ℝ)))
        = (1 / 2 : ℝ) * (1 / (a₀ + 2 * η * (k : ℝ))) := (one_div_mul_one_div 2 _).symm
      _ ≤ (1 / 2 : ℝ) * u k := mul_le_mul_of_nonneg_left hu_lo (by norm_num)
      _ ≤ _ := hL_ge
  -- Part 2: Matching upper bound `u k ≤ C₁ / (k + 1)` and `L k ≤ C / (k + 1)`!
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hd_conv) (1 / 2) (by norm_num)
  have hd_half : ∀ k ≥ K₀, (1 / 2 : ℝ) ≤ d k := fun k hk => by
    have h := hK₀ k hk; rw [Real.dist_eq, abs_lt] at h; linarith
  have ha_lo_step : ∀ k ≥ K₀, η / 8 ≤ a (k + 1) - a k := fun k hk => by
    rw [ha_diff_eq k]
    have hge_half : a k / 2 ≤ Real.exp (β k) / 2 := by
      dsimp only [a]; linarith [Real.one_le_exp (hnn k).1]
    have hexp : β (k + 1) - β k ≤ Real.exp (β (k + 1) - β k) - 1 := by
      linarith [Real.add_one_le_exp (β (k + 1) - β k)]
    have hΔ_lo : (η / 4) * u k ≤ β (k + 1) - β k := by
      calc (η / 4) * u k = (η / 2) * (1 / 2) * u k := by ring
        _ ≤ (η / 2) * d k * u k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hd_half k hk) (by linarith)) (hu_bounds k).1.le
        _ ≤ β (k + 1) - β k := (hΔβ_bounds k).1
    calc η / 8 = (a k / 2) * ((η / 4) * (a k)⁻¹) := by field_simp [(by linarith [ha_ge1 k] : a k ≠ 0)]; ring
      _ = (a k / 2) * ((η / 4) * u k) := by rw [hu_eq k]
      _ ≤ (Real.exp (β k) / 2) * (Real.exp (β (k + 1) - β k) - 1) :=
          mul_le_mul hge_half (hΔ_lo.trans hexp) (mul_nonneg (by linarith) (hu_bounds k).1.le) (by linarith [Real.exp_pos (β k)])
  have ha_lo_lin : ∀ m : ℕ, 1 + (η / 8) * (m : ℝ) ≤ a (K₀ + m) := by
    intro m; induction m with
    | zero => simpa using ha_ge1 K₀
    | succ m ih =>
      rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega]
      push_cast; linarith [ha_lo_step (K₀ + m) (by omega)]
  set C1 : ℝ := max ((K₀ : ℝ) + 1) (max (16 / η) ((16 / η) * ((K₀ : ℝ) + 1)))
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hu_inv_k : ∀ k : ℕ, u k ≤ C1 / ((k : ℝ) + 1) := fun k => by
    by_cases hk : k ≤ K₀
    · have h1 : (k : ℝ) + 1 ≤ C1 := le_trans (by exact_mod_cast Nat.succ_le_succ hk) (le_max_left _ _)
      exact (hu_bounds k).2.trans ((one_le_div (by positivity)).mpr h1)
    · push_neg at hk
      have hge := ha_lo_lin (k - K₀)
      rw [show K₀ + (k - K₀) = k by omega] at hge
      have hsub_eq : ((k - K₀ : ℕ) : ℝ) = (k : ℝ) - (K₀ : ℝ) := Nat.cast_sub hk.le
      rw [hsub_eq] at hge
      have h16η : 16 / η ≤ C1 := le_trans (le_max_left _ _) (le_max_right _ _)
      have ha_lb : ((k : ℝ) + 1) / C1 ≤ a k := by
        by_cases hk2 : k ≤ 2 * K₀ + 1
        · have hle : (k : ℝ) + 1 ≤ 2 * ((K₀ : ℝ) + 1) := by
            have : (k : ℝ) ≤ 2 * (K₀ : ℝ) + 1 := by exact_mod_cast hk2
            linarith
          have hC1_big : 2 * ((K₀ : ℝ) + 1) ≤ C1 := by
            have h1 : (16 / η) * ((K₀ : ℝ) + 1) ≤ C1 := le_trans (le_max_right _ _) (le_max_right _ _)
            have h2 : (2 : ℝ) ≤ 16 / η := by rw [le_div_iff₀ hη0]; linarith
            nlinarith
          exact ((div_le_one hC1_pos).mpr (hle.trans hC1_big)).trans (ha_ge1 k)
        · have h2 : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) - (K₀ : ℝ)) := by
            have : 2 * (K₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (le_of_not_ge hk2)
            linarith
          have hmul : (η / 16) * ((k : ℝ) + 1) ≤ (η / 8) * ((k : ℝ) - (K₀ : ℝ)) := by nlinarith
          have hinv : C1⁻¹ ≤ η / 16 := by
            rw [show η / 16 = (16 / η)⁻¹ by field_simp [hη0.ne']]
            exact inv_anti₀ (by positivity) h16η
          have hdiv : ((k : ℝ) + 1) / C1 ≤ (η / 16) * ((k : ℝ) + 1) := by
            rw [div_eq_mul_inv, mul_comm ((k : ℝ) + 1) C1⁻¹]
            exact mul_le_mul_of_nonneg_right hinv (by positivity)
          linarith
      rw [hu_eq k, show C1 / ((k : ℝ) + 1) = (((k : ℝ) + 1) / C1)⁻¹ by field_simp [hC1_pos.ne']]
      exact inv_anti₀ (div_pos (by positivity) hC1_pos) ha_lb
  -- Bound `e k = |d k - gateT (β k)| ≤ M / (k + 1)` for all `k`!
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 / η)
  set M : ℝ := max (2 * C1) ((K₁ : ℝ) + 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have he_le : ∀ k : ℕ, |d k - gateT (β k)| ≤ M / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      have h1 : 0 ≤ d 0 := (hnn 0).2
      have h2 : d 0 ≤ 1 := hd_le1 0
      have h3 : 0 ≤ gateT (β 0) := gateT_nonneg_of_nonneg (hnn 0).1
      have h4 : gateT (β 0) ≤ 1 := (gateT_bounds (β 0)).2.le
      have hM1 : (1 : ℝ) ≤ M := le_trans (by linarith : (1 : ℝ) ≤ (K₁ : ℝ) + 2) (le_max_right _ _)
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hM1
    | succ k ih =>
      by_cases hk : k < K₁
      · have h1 : 0 ≤ d (k + 1) := (hnn (k + 1)).2
        have h2 : d (k + 1) ≤ 1 := hd_le1 (k + 1)
        have h3 : 0 ≤ gateT (β (k + 1)) := gateT_nonneg_of_nonneg (hnn (k + 1)).1
        have h4 : gateT (β (k + 1)) ≤ 1 := (gateT_bounds (β (k + 1))).2.le
        have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ M :=
          le_trans (by exact_mod_cast (by omega : k + 1 + 1 ≤ K₁ + 2)) (le_max_right _ _)
        exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans ((one_le_div (by positivity)).mpr hle)
      · push_neg at hk
        have hdt : d (k + 1) - gateT (β (k + 1)) =
            (1 - η / 2) * (d k - gateT (β k)) - (gateT (β (k + 1)) - gateT (β k)) := by
          rw [(hstep k).2]; ring
        have ht_diff_nn : 0 ≤ gateT (β (k + 1)) - gateT (β k) :=
          sub_nonneg.mpr (gateT_strictMono.monotone (hmono (Nat.le_succ k)))
        have ht_diff_le : gateT (β (k + 1)) - gateT (β k) ≤ (η / 2) * u k := by
          calc gateT (β (k + 1)) - gateT (β k)
              ≤ (1 / 2 : ℝ) * (β (k + 1) - β k) := gateT_sub_le (hmono (Nat.le_succ k))
            _ ≤ (1 / 2 : ℝ) * (η * u k) := mul_le_mul_of_nonneg_left (hΔβ_bounds k).2 (by norm_num)
            _ = (η / 2) * u k := by ring
        have hM_ge : 2 * C1 ≤ M := le_max_left _ _
        have hrec : |d (k + 1) - gateT (β (k + 1))| ≤ (1 - η / 4) * (M / ((k : ℝ) + 1)) := by
          rw [hdt]
          calc |(1 - η / 2) * (d k - gateT (β k)) - (gateT (β (k + 1)) - gateT (β k))|
              ≤ |(1 - η / 2) * (d k - gateT (β k))| + |gateT (β (k + 1)) - gateT (β k)| := abs_sub _ _
            _ = (1 - η / 2) * |d k - gateT (β k)| + (gateT (β (k + 1)) - gateT (β k)) := by
                rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht_diff_nn]
            _ ≤ (1 - η / 2) * (M / ((k : ℝ) + 1)) + (η / 2) * (C1 / ((k : ℝ) + 1)) :=
                add_le_add (mul_le_mul_of_nonneg_left ih (by linarith))
                  (ht_diff_le.trans (mul_le_mul_of_nonneg_left (hu_inv_k k) (by linarith)))
            _ ≤ (1 - η / 4) * (M / ((k : ℝ) + 1)) := by
                have hpos_k : 0 < (k : ℝ) + 1 := by positivity
                have h1 : C1 / ((k : ℝ) + 1) ≤ (1 / 2 : ℝ) * (M / ((k : ℝ) + 1)) := by
                  rw [show (1 / 2 : ℝ) * (M / ((k : ℝ) + 1)) = (M / 2) / ((k : ℝ) + 1) by ring]
                  exact div_le_div_of_nonneg_right (by linarith) hpos_k.le
                nlinarith
        have hk_big : 4 / η ≤ (k : ℝ) := le_trans hK₁.le (by exact_mod_cast hk)
        have hstep_frac : (1 - η / 4) / ((k : ℝ) + 1) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 4 ≤ η * (k : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hη0).mp hk_big
          nlinarith
        calc |d (k + 1) - gateT (β (k + 1))|
            ≤ M * ((1 - η / 4) / ((k : ℝ) + 1)) := by rw [show M * ((1 - η / 4) / ((k : ℝ) + 1)) = (1 - η / 4) * (M / ((k : ℝ) + 1)) by ring]; exact hrec
          _ ≤ M * (1 / (((k + 1 : ℕ) : ℝ) + 1)) := mul_le_mul_of_nonneg_left hstep_frac hM_pos.le
          _ = M / (((k + 1 : ℕ) : ℝ) + 1) := by ring
  refine ⟨hlower, max C1 (M ^ 2 / 2 + C1), lt_of_lt_of_le hC1_pos (le_max_left _ _), fun k => ?_⟩
  constructor
  · exact (hu_inv_k k).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [(hinv k).1, (hinv k).2, softMoeSwitchLoss_symm]
    have he := he_le k
    have he_sq : (d k - gateT (β k)) ^ 2 ≤ M ^ 2 / ((k : ℝ) + 1) := by
      have h1 : (d k - gateT (β k)) ^ 2 ≤ (M / ((k : ℝ) + 1)) ^ 2 := by
        rw [← sq_abs (d k - gateT (β k))]
        exact pow_le_pow_left₀ (abs_nonneg _) he 2
      have h2 : (M / ((k : ℝ) + 1)) ^ 2 ≤ M ^ 2 / ((k : ℝ) + 1) := by
        rw [div_pow]; apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
        have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      exact h1.trans h2
    have h1t : 1 - gateT (β k) ^ 2 ≤ 2 * u k := by
      dsimp only [u]
      have : gateT (β k) ≤ 1 := (gateT_bounds (β k)).2.le
      have : 0 ≤ gateT (β k) := gateT_nonneg_of_nonneg (hnn k).1
      nlinarith
    have hL_le : (1 / 2 : ℝ) * (d k - gateT (β k)) ^ 2 + (1 / 2 : ℝ) * (1 - gateT (β k) ^ 2) ≤
        (M ^ 2 / 2 + C1) / ((k : ℝ) + 1) := by
      have h := hu_inv_k k
      have hsum : (M ^ 2 / 2 + C1) / ((k : ℝ) + 1) = (1 / 2 : ℝ) * (M ^ 2 / ((k : ℝ) + 1)) + C1 / ((k : ℝ) + 1) := by ring
      linarith
    exact hL_le.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 4. Concrete Quantitative Witness -/

/-- **A51 Comprehensive Witness**:
1. Spontaneous router splitting from `(0, 0, 1/2, -1/2)` at `η = 1/2` gives `β_k → +∞, L_k → 0`
   with exact two-sided `Θ(1/k)` bounds (`1 / (2 + 2 k) ≤ L_k ≤ C / (k + 1)`);
2. Zero-expert emergence from `(0, 1, 0, 0)` at `η = 1` converges to `(0, +∞, 1, -1), L_k → 0`;
3. Collapse-bias self-correction at `r₀ = 100, β = 1, w₀ = 1/2, w₁ = -1/2`:
   `∂L/∂r₀ > 0 ∧ ∂L/∂β < 0`. -/
theorem a51_coupled_soft_moe_witness :
    (let traj := softMoeGDIter (1 / 2) (0, 0, 1 / 2, -(1 / 2))
     Tendsto (fun k => (traj k).2.1) atTop atTop ∧
     Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0) ∧
     (∀ k : ℕ, 1 / (2 + 2 * (k : ℝ)) ≤
       softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) ∧
     (∃ C > 0, ∀ k : ℕ,
       softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2 ≤ C / ((k : ℝ) + 1))) ∧
    (let traj := softMoeGDIter 1 (0, 1, 0, 0)
     Tendsto (fun k => (traj k).2.2.1) atTop (nhds 1) ∧
     Tendsto (fun k => softMoeSwitchLoss (traj k).1 (traj k).2.1 (traj k).2.2.1 (traj k).2.2.2) atTop (nhds 0)) ∧
    (0 < softMoeGradR 100 1 (1 / 2) (-(1 / 2)) ∧ softMoeGradB 100 1 (1 / 2) (-(1 / 2)) < 0) := by
  refine ⟨?_, ?_, softMoe_bias_self_corrects (by norm_num) one_pos (by norm_num)⟩
  · intro traj
    have hconv := softMoe_gd_global_conv (η := 1 / 2) (β₀ := 0) (d₀ := 1 / 2)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (Or.inr (by norm_num))
    have hrate := softMoe_gd_two_sided_inv_k_rate (η := 1 / 2) (β₀ := 0) (d₀ := 1 / 2)
      (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (Or.inr (by norm_num))
    refine ⟨hconv.2.2.2.1, hconv.2.2.2.2.2.2.2, fun k => ?_, ?_⟩
    · have h := (hrate.1 k).2
      rw [show (2 : ℝ) * ((1 + Real.exp 0) / 2 + 2 * (1 / 2) * (k : ℝ)) = 2 + 2 * (k : ℝ) by
        rw [Real.exp_zero]; ring] at h
      exact h
    · obtain ⟨C, hC, hbd⟩ := hrate.2
      exact ⟨C, hC, fun k => (hbd k).2⟩
  · intro traj
    have hconv := softMoe_gd_global_conv (η := 1) (β₀ := 1) (d₀ := 0)
      one_pos (by norm_num) (by norm_num) le_rfl (Or.inl one_ne_zero)
    rw [neg_zero] at hconv
    exact ⟨hconv.2.2.2.2.2.1, hconv.2.2.2.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.A51CoupledSoftMoE
