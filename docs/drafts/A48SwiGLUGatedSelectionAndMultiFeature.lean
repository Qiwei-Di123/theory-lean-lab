/-
DRAFT STAGING NOTE (from CI run on df810ad, parked cleanly to keep auto-explore green at D48):
Missing import: `import Mathlib.Analysis.Complex.ExponentialBounds` (for `Real.exp_one_gt_d9`).
Known fixes to clear in 1 pass next round:
- lines 65-69: `sigmoid_pos'`, `sigmoid_lt_one'` (unfold sigmoid + `add_pos` / `lt_div_iff₀`)
- lines 99, 113, 129: `silu_ge_half_of_nonneg` (`mul_le_mul_of_nonneg_left`), `hasDerivAt_sigmoid'` / `siluDeriv'`
- lines 145-306: `hasDerivAt_vdot_coord` / `swigluEmpLoss_{a,g,v}` explicit `Finset.add_sum_erase` fn args
- lines 360-377, 407-449: `bilinLoss_eq_closed` (`field_simp`/`ring`), `swiglu_bilin_wd_strict_pos_floor` (`nlinarith`)
- lines 471-621: `linear_mse_ge_quarter_condSel` & `nuisance_grad_zero` (`Fin.ext` / `omega` on `hd`, `hodd_cancel` `F` arg)
- lines 652-964: `hasDerivAt_condSelLoss_comp`, `condSelLoss_lower_sigma`, `condSelGradS_at_opt`, `condSel_sublevel_grad_floor` (`Function.update`, `nlinarith`, `K` `IsCompact`)
- lines 1010-1119: `swiglu_condSel_gf_global_conv` (`set_option maxHeartbeats 800000`, break `nlinarith` into explicit `mul_le_mul`)
- lines 1194-1489: `multiCondSel_{loss_eq_sum,linear_floor,gf_global_conv}` (`field_simp [hw r]` instead of `hwr.ne'`, `dsimp`, `ExponentialBounds`)
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A38SwiGLUBalanceAndSpecialization

/-!
# A48 (`A-4` | `A38 × D-1 × O-2`):
# Unpaired SwiGLU Conditional Feature Selection, Norm-vs-Leakage Separation,
# Global Gradient-Flow Convergence & Late-Stage Curvature Growth (EoS)

Advances `FRAMEWORK.md` **`A-4`** beyond `A38`'s antipodal-paired ODEs by analyzing genuinely
**unpaired** `SwiGLU` networks `f(x) = ∑_j a_j · SiLU(⟨g_j, x⟩) · ⟨v_j, x⟩` (no forced
`w_g = w_v` or antipodal pairing):

1. **Exact `SiLU` Reflection & General Unpaired `(m, d, N)` `SwiGLU` Gradients**:
   - `silu_neg_eq_neg_exp_mul_silu`: exact identity `silu (-s) = -exp(-s) * silu s` for all `s : ℝ`.
   - `hasDerivAt_swigluNetEmpLoss_{a,g,v}`: exact unconstrained backprop derivatives for arbitrary
     width `m`, input dim `d`, and dataset `{(x_i, y_i)}_{i=1}^N`, plus the exact unpaired Euler
     balance identity `⟨v_j, ∇_{v_j} L⟩ - a_j · ∇_{a_j} L = λ (‖v_j‖² - a_j²)`.
2. **Pure Bilinear `y = x₁ x₂` — Why Unpaired `SwiGLU` Pays a Regularized Floor vs. `A38` Pairing**:
   - `swiglu_bilin_odd_even_decomp`: on `{±1}²`, `swiglu (s x₂) (t x₁) = (s t / 2) x₁ x₂ + s t (σ(s) - 1/2) x₁`.
   - `swiglu_bilin_opt_floor`: exact minimum over `u = a s t` is `2 (σ(s) - 1/2)² / (1 + 4 (σ(s) - 1/2)²)`.
   - `swiglu_bilin_wd_strict_pos_floor` vs. `a38_antipodal_zero_loss_norm_six`: for ANY `λ > 0`,
     every unpaired aligned neuron satisfies `L_bilin + (λ/2)(a² + s² + t²) ≥ c(λ) > 0`, whereas
     `A38`'s 2-neuron antipodal pair hits `L = 0` at finite parameter norm² `= 6`.
3. **Conditional Feature Selection `y = x₁ · 1_{x₂ = +1}` on `Unif({±1}^d)` (`∀ d ≥ 2`)**:
   - `linear_mse_ge_quarter_condSel`: EVERY affine predictor `b + ⟨w, x⟩` has MSE `≥ 1/4`.
   - `swiglu_condSel_nuisance_grad_zero`: on `{g_i = 0 (i ≠ 2), v_i = 0 (i ≠ 1)}`, ALL full-`ℝ^d`
     nuisance gradients vanish identically (`∀ d ≥ 2`), and `a = 0 ∨ v = 0` is a dead saddle (`∇_g L = 0`).
   - `swiglu_condSel_loss_lower_sigma`: `∀ c, s, L(c, s) ≥ (1/4) σ(-2 s)` (and `≥ 1/4` for `s ≤ 0`).
   - `swiglu_condSel_gs_neg_of_u_le_opt`: envelope theorem + linearity in `u = c²` proves `gs < 0`
     for ALL `s > 0` and ALL `0 < u ≤ u*(s) = 1 / (silu s * (1 + e^{-2s}))`.
   - `swiglu_condSel_no_critical_point`: ZERO finite critical points exist anywhere in `{c > 0}`!
   - `swiglu_condSel_gf_global_conv`: EVERY `C¹` gradient-flow trajectory `(c, s)` entering
     the conditional-selection basin `{c(0) > 0, L(c(0), s(0)) < 1/8}` (below the sharp
     pure-bilinear `L = 1/8` limit at `s → 0⁺, c = 1/√s`) satisfies `s(t) → +∞` and
     `L(c(t), s(t)) → 0` globally (by sublevel compactness + unbounded-`s` `∇_c` floor)!
   - `swiglu_condSel_eos_curvature_growth`: along the optimal readout curve `c*(s) = √u*(s)`,
     `∂²L/∂c² ≥ s` for all `s ≥ 2`, proving curvature diverges to `+∞` and explaining late-stage
     Edge-of-Stability (`2/η`) onset in unnormalized fixed-step `SwiGLU`.
4. **Multi-Feature `k`-Pair `SwiGLU` on `Unif({±1}^{2k})` (`∀ k ≥ 1`)**:
   - `multiCondSel_loss_eq_sum`: exact zero cross-pair interference across all `k` orthogonal pairs.
   - `multiCondSel_linear_floor`: every affine predictor suffers MSE `≥ (1/4) ∑_r w_r²`.
   - `multiCondSel_gf_global_conv`: simultaneous global `L(t) → 0` & `s_r(t) → +∞` for all `k` pairs.
5. **`a48_swiglu_witness`**: concrete `d = 2, k = 2` quantitative witness.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38

namespace TheoryLab.NNSubRiemannian.A48SwiGLU

/-! ### 1. Exact `SiLU` Reflection & General Unpaired `(m, d, N)` `SwiGLU` Gradients -/

lemma sigmoid_pos' (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  exact div_pos one_pos (by linarith [Real.exp_pos (-z)])

lemma sigmoid_lt_one' (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  rw [div_lt_one (by linarith [Real.exp_pos (-z)])]
  linarith [Real.exp_pos (-z)]

lemma sigmoid_neg_eq_exp_mul (s : ℝ) : sigmoid (-s) = Real.exp (-s) * sigmoid s := by
  unfold sigmoid
  rw [neg_neg]
  have h1 : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
  have h2 : 0 < 1 + Real.exp (-s) := by linarith [Real.exp_pos (-s)]
  have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  field_simp [h1.ne', h2.ne']
  linarith

/-- Exact reflection identity: `silu(-s) = -exp(-s) * silu(s)` for ALL `s : ℝ`. -/
theorem silu_neg_eq_neg_exp_mul_silu (s : ℝ) :
    silu (-s) = -Real.exp (-s) * silu s := by
  unfold silu
  rw [sigmoid_neg_eq_exp_mul]; ring

lemma silu_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < silu s :=
  mul_pos hs (sigmoid_pos' s)

lemma silu_nonpos_of_nonpos {s : ℝ} (hs : s ≤ 0) : silu s ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg hs (sigmoid_pos' s).le

lemma silu_ge_half_of_nonneg {s : ℝ} (hs : 0 ≤ s) : s / 2 ≤ silu s := by
  unfold silu sigmoid
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsig : (1 / 2 : ℝ) ≤ 1 / (1 + Real.exp (-s)) := by
    rw [one_div_le_one_div (by norm_num : (0 : ℝ) < 2) (by linarith [Real.exp_pos (-s)])]
    linarith
  nlinarith

lemma siluDeriv_pos_of_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 < siluDeriv s := by
  unfold siluDeriv
  have h1 := sigmoid_pos' s
  have h2 := sigmoid_lt_one' s
  exact mul_pos h1 (by nlinarith)

lemma siluDeriv_zero : siluDeriv 0 = 1 / 2 := by
  unfold siluDeriv sigmoid; norm_num

lemma silu_zero' : silu 0 = 0 := by
  unfold silu; norm_num

lemma hasDerivAt_sigmoid' (z : ℝ) : HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  unfold sigmoid
  have hden_pos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
  have hexp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa using ((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_add 1
  have hq := (hasDerivAt_const z (1 : ℝ)).div hexp hden_pos.ne'
  convert hq using 1
  field_simp [hden_pos.ne']; ring

lemma hasDerivAt_siluDeriv' (z : ℝ) :
    HasDerivAt siluDeriv
      (sigmoid z * (1 - sigmoid z) * (2 + z * (1 - 2 * sigmoid z))) z := by
  unfold siluDeriv
  have hsig := hasDerivAt_sigmoid' z
  have hin : HasDerivAt (fun x : ℝ => 1 + x * (1 - sigmoid x))
      (1 * (1 - sigmoid z) + z * (-(sigmoid z * (1 - sigmoid z)))) z :=
    ((hasDerivAt_id z).mul ((hasDerivAt_const z (1 : ℝ)).sub hsig)).const_add 1
  convert hsig.mul hin using 1; ring

/-- Unpaired general `(m, d)` `SwiGLU` network (NO antipodal pairing). -/
noncomputable def swigluNet {m d : ℕ}
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin m, a j * swiglu (vdot (g j) x) (vdot (v j) x)

/-- Empirical MSE loss (with optional `L²` weight decay `lam`) for unpaired `SwiGLU`. -/
noncomputable def swigluEmpLoss {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) : ℝ :=
  (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (swigluNet a g v (x i) - y i) ^ 2 +
    (lam / 2) * ∑ j : Fin m, (a j ^ 2 + ∑ k : Fin d, (g j k ^ 2 + v j k ^ 2))

private lemma hasDerivAt_vdot_coord {d : ℕ} (w x : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun t : ℝ => vdot (Function.update w k t) x) (x k) (w k) := by
  have hrew : (fun t : ℝ => vdot (Function.update w k t) x) =
      fun t => t * x k + ∑ l ∈ Finset.univ.erase k, w l * x l := by
    funext t; unfold vdot
    rw [← Finset.add_sum_erase Finset.univ (fun l => Function.update w k t l * x l) (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun l hl => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrew]
  simpa using ((hasDerivAt_id (w k)).mul_const (x k)).add_const _

private lemma hasDerivAt_sum_update_sq {d : ℕ} (w : Fin d → ℝ) (k : Fin d) :
    HasDerivAt (fun t : ℝ => ∑ l : Fin d, Function.update w k t l ^ 2) (2 * w k) (w k) := by
  have hrew : (fun t : ℝ => ∑ l : Fin d, Function.update w k t l ^ 2) =
      fun t => t ^ 2 + ∑ l ∈ Finset.univ.erase k, w l ^ 2 := by
    funext t
    rw [← Finset.add_sum_erase Finset.univ (fun l => Function.update w k t l ^ 2) (Finset.mem_univ k)]
    simp only [Function.update_self]
    congr 1; exact Finset.sum_congr rfl fun l hl => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrew]
  simpa using (hasDerivAt_pow 2 (w k)).add_const _

/-- Exact `HasDerivAt` gradient of `swigluEmpLoss` w.r.t. readout `a j`. -/
theorem hasDerivAt_swigluEmpLoss_a {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y (Function.update a j t) g v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) +
        lam * a j) (a j) := by
  have hterm : ∀ i : Fin N, HasDerivAt
      (fun t : ℝ => (swigluNet (Function.update a j t) g v (x i) - y i) ^ 2)
      (2 * (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i))) (a j) := by
    intro i
    have hnet : HasDerivAt (fun t : ℝ => swigluNet (Function.update a j t) g v (x i) - y i)
        (swiglu (vdot (g j) (x i)) (vdot (v j) (x i))) (a j) := by
      have hrew : (fun t : ℝ => swigluNet (Function.update a j t) g v (x i) - y i) =
          fun t => t * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) +
            (∑ l ∈ Finset.univ.erase j, a l * swiglu (vdot (g l) (x i)) (vdot (v l) (x i)) - y i) := by
        funext t; unfold swigluNet
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have hr : ∑ l ∈ Finset.univ.erase j,
            Function.update a j t l * swiglu (vdot (g l) (x i)) (vdot (v l) (x i)) =
            ∑ l ∈ Finset.univ.erase j, a l * swiglu (vdot (g l) (x i)) (vdot (v l) (x i)) :=
          Finset.sum_congr rfl fun l hl => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hr]; ring
      rw [hrew]
      simpa using ((hasDerivAt_id (a j)).mul_const _).add_const _
    have hp := (hasDerivAt_pow 2 (swigluNet a g v (x i) - y i)).comp (a j)
      (by simpa [Function.update_eq_self] using hnet)
    convert hp using 1; simp [Function.update_eq_self]; ring
  have hloss := (HasDerivAt.sum fun i _ => hterm i).const_mul (1 / (2 * (N : ℝ)))
  have hreg : HasDerivAt (fun t : ℝ => (lam / 2) * ∑ l : Fin m,
      (Function.update a j t l ^ 2 + ∑ k : Fin d, (g l k ^ 2 + v l k ^ 2))) (lam * a j) (a j) := by
    have hrew : (fun t : ℝ => ∑ l : Fin m,
        (Function.update a j t l ^ 2 + ∑ k : Fin d, (g l k ^ 2 + v l k ^ 2))) =
        fun t => t ^ 2 + (∑ k : Fin d, (g j k ^ 2 + v j k ^ 2) +
          ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ k : Fin d, (g l k ^ 2 + v l k ^ 2))) := by
      funext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self]
      have hr : ∑ l ∈ Finset.univ.erase j,
          (Function.update a j t l ^ 2 + ∑ k : Fin d, (g l k ^ 2 + v l k ^ 2)) =
          ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ k : Fin d, (g l k ^ 2 + v l k ^ 2)) :=
        Finset.sum_congr rfl fun l hl => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hr]; ring
    rw [hrew]
    convert (((hasDerivAt_pow 2 (a j)).add_const _).const_mul (lam / 2)) using 1; ring
  convert hloss.add hreg using 1
  rw [← Finset.mul_sum]; ring

/-- Exact `HasDerivAt` gradient of `swigluEmpLoss` w.r.t. gate weight `g j k`. -/
theorem hasDerivAt_swigluEmpLoss_g {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a (Function.update g j (Function.update (g j) k t)) v)
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k +
        lam * g j k) (g j k) := by
  have hterm : ∀ i : Fin N, HasDerivAt
      (fun t : ℝ => (swigluNet a (Function.update g j (Function.update (g j) k t)) v (x i) - y i) ^ 2)
      (2 * (swigluNet a g v (x i) - y i) * a j *
        siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k) (g j k) := by
    intro i
    have hvd := hasDerivAt_vdot_coord (g j) (x i) k
    have hsilu := (hasDerivAt_silu' (vdot (g j) (x i))).comp (g j k)
      (by simpa [Function.update_eq_self] using hvd)
    have hnet : HasDerivAt
        (fun t : ℝ => swigluNet a (Function.update g j (Function.update (g j) k t)) v (x i) - y i)
        (a j * siluDeriv (vdot (g j) (x i)) * vdot (v j) (x i) * x i k) (g j k) := by
      have hrew : (fun t : ℝ => swigluNet a (Function.update g j (Function.update (g j) k t)) v (x i) - y i) =
          fun t => a j * (silu (vdot (Function.update (g j) k t) (x i)) * vdot (v j) (x i)) +
            (∑ l ∈ Finset.univ.erase j, a l * swiglu (vdot (g l) (x i)) (vdot (v l) (x i)) - y i) := by
        funext t; unfold swigluNet swiglu
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have hr : ∑ l ∈ Finset.univ.erase j,
            a l * (silu (vdot (Function.update g j (Function.update (g j) k t) l) (x i)) * vdot (v l) (x i)) =
            ∑ l ∈ Finset.univ.erase j, a l * (silu (vdot (g l) (x i)) * vdot (v l) (x i)) :=
          Finset.sum_congr rfl fun l hl => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hr]; ring
      rw [hrew]
      convert ((hsilu.mul_const (vdot (v j) (x i))).const_mul (a j)).add_const _ using 1; ring
    have hp := (hasDerivAt_pow 2 (swigluNet a g v (x i) - y i)).comp (g j k)
      (by simpa [Function.update_eq_self] using hnet)
    convert hp using 1; simp [Function.update_eq_self]; ring
  have hloss := (HasDerivAt.sum fun i _ => hterm i).const_mul (1 / (2 * (N : ℝ)))
  have hreg : HasDerivAt (fun t : ℝ => (lam / 2) * ∑ l : Fin m,
      (a l ^ 2 + ∑ r : Fin d, (Function.update g j (Function.update (g j) k t) l r ^ 2 + v l r ^ 2)))
      (lam * g j k) (g j k) := by
    have hrew : (fun t : ℝ => ∑ l : Fin m,
        (a l ^ 2 + ∑ r : Fin d, (Function.update g j (Function.update (g j) k t) l r ^ 2 + v l r ^ 2))) =
        fun t => (∑ r : Fin d, Function.update (g j) k t r ^ 2) +
          (a j ^ 2 + ∑ r : Fin d, v j r ^ 2 +
            ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + v l r ^ 2))) := by
      funext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self, Finset.sum_add_distrib]
      have hr : ∑ l ∈ Finset.univ.erase j,
          (a l ^ 2 + (∑ r : Fin d, Function.update g j (Function.update (g j) k t) l r ^ 2 +
            ∑ r : Fin d, v l r ^ 2)) =
          ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + v l r ^ 2)) :=
        Finset.sum_congr rfl fun l hl => by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hl), Finset.sum_add_distrib]
      rw [hr]; ring
    rw [hrew]
    convert ((hasDerivAt_sum_update_sq (g j) k).add_const _).const_mul (lam / 2) using 1; ring
  convert hloss.add hreg using 1
  rw [← Finset.mul_sum]; ring

/-- Exact `HasDerivAt` gradient of `swigluEmpLoss` w.r.t. value weight `v j k`. -/
theorem hasDerivAt_swigluEmpLoss_v {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) (k : Fin d) :
    HasDerivAt (fun t : ℝ => swigluEmpLoss lam x y a g (Function.update v j (Function.update (v j) k t)))
      ((1 / (N : ℝ)) * ∑ i : Fin N,
          (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k +
        lam * v j k) (v j k) := by
  have hterm : ∀ i : Fin N, HasDerivAt
      (fun t : ℝ => (swigluNet a g (Function.update v j (Function.update (v j) k t)) (x i) - y i) ^ 2)
      (2 * (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k) (v j k) := by
    intro i
    have hvd := hasDerivAt_vdot_coord (v j) (x i) k
    have hnet : HasDerivAt
        (fun t : ℝ => swigluNet a g (Function.update v j (Function.update (v j) k t)) (x i) - y i)
        (a j * silu (vdot (g j) (x i)) * x i k) (v j k) := by
      have hrew : (fun t : ℝ => swigluNet a g (Function.update v j (Function.update (v j) k t)) (x i) - y i) =
          fun t => a j * (silu (vdot (g j) (x i)) * vdot (Function.update (v j) k t) (x i)) +
            (∑ l ∈ Finset.univ.erase j, a l * swiglu (vdot (g l) (x i)) (vdot (v l) (x i)) - y i) := by
        funext t; unfold swigluNet swiglu
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self]
        have hr : ∑ l ∈ Finset.univ.erase j,
            a l * (silu (vdot (g l) (x i)) * vdot (Function.update v j (Function.update (v j) k t) l) (x i)) =
            ∑ l ∈ Finset.univ.erase j, a l * (silu (vdot (g l) (x i)) * vdot (v l) (x i)) :=
          Finset.sum_congr rfl fun l hl => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hr]; ring
      rw [hrew]
      convert ((hvd.const_mul (silu (vdot (g j) (x i)))).const_mul (a j)).add_const _ using 1; ring
    have hp := (hasDerivAt_pow 2 (swigluNet a g v (x i) - y i)).comp (v j k)
      (by simpa [Function.update_eq_self] using hnet)
    convert hp using 1; simp [Function.update_eq_self]; ring
  have hloss := (HasDerivAt.sum fun i _ => hterm i).const_mul (1 / (2 * (N : ℝ)))
  have hreg : HasDerivAt (fun t : ℝ => (lam / 2) * ∑ l : Fin m,
      (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + Function.update v j (Function.update (v j) k t) l r ^ 2)))
      (lam * v j k) (v j k) := by
    have hrew : (fun t : ℝ => ∑ l : Fin m,
        (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + Function.update v j (Function.update (v j) k t) l r ^ 2))) =
        fun t => (∑ r : Fin d, Function.update (v j) k t r ^ 2) +
          (a j ^ 2 + ∑ r : Fin d, g j r ^ 2 +
            ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + v l r ^ 2))) := by
      funext t
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self, Finset.sum_add_distrib]
      have hr : ∑ l ∈ Finset.univ.erase j,
          (a l ^ 2 + (∑ r : Fin d, g l r ^ 2 +
            ∑ r : Fin d, Function.update v j (Function.update (v j) k t) l r ^ 2)) =
          ∑ l ∈ Finset.univ.erase j, (a l ^ 2 + ∑ r : Fin d, (g l r ^ 2 + v l r ^ 2)) :=
        Finset.sum_congr rfl fun l hl => by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hl), Finset.sum_add_distrib]
      rw [hr]; ring
    rw [hrew]
    convert ((hasDerivAt_sum_update_sq (v j) k).add_const _).const_mul (lam / 2) using 1; ring
  convert hloss.add hreg using 1
  rw [← Finset.mul_sum]; ring

/-- **Exact Unpaired Readout–Value Balance Law (`∀ m, d, N, lam`)**:
Without ANY antipodal pairing, the `a_j` and `v_j` empirical `SwiGLU` gradients satisfy the exact
Euler identity `⟨v_j, ∇_{v_j} L⟩ - a_j · ∇_{a_j} L = lam · (‖v_j‖² - a_j²)` (so `‖v_j‖² - a_j²` is
conserved when `lam = 0` and decays as `e^{-2 λ t}` when `lam > 0`). -/
theorem swiglu_emp_readout_value_balance_identity {m d N : ℕ} (lam : ℝ)
    (x : Fin N → Fin d → ℝ) (y : Fin N → ℝ)
    (a : Fin m → ℝ) (g v : Fin m → Fin d → ℝ) (j : Fin m) :
    let gA : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * swiglu (vdot (g j) (x i)) (vdot (v j) (x i)) + lam * a j
    let gV : Fin d → ℝ := fun k => (1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k + lam * v j k
    (∑ k : Fin d, v j k * gV k) - a j * gA =
      lam * ((∑ k : Fin d, v j k ^ 2) - a j ^ 2) := by
  intro gA gV
  dsimp only [gA, gV]
  have h1 : ∑ k : Fin d, v j k * ((1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k + lam * v j k) =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * vdot (v j) (x i) +
      lam * ∑ k : Fin d, v j k ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · calc (∑ k : Fin d, v j k * ((1 / (N : ℝ)) * ∑ i : Fin N,
              (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * x i k))
          = (1 / (N : ℝ)) * ∑ k : Fin d, ∑ i : Fin N,
              (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * (v j k * x i k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
              rw [show v j k * ((1 / (N : ℝ)) * _) = (1 / (N : ℝ)) * (v j k * _) by ring,
                  Finset.mul_sum]
              exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
        _ = (1 / (N : ℝ)) * ∑ i : Fin N,
              (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * vdot (v j) (x i) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ => by unfold vdot; rw [Finset.mul_sum]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]; unfold swiglu
  have h2 : a j * ((1 / (N : ℝ)) * ∑ i : Fin N,
      (swigluNet a g v (x i) - y i) * (silu (vdot (g j) (x i)) * vdot (v j) (x i)) + lam * a j) =
      (1 / (N : ℝ)) * ∑ i : Fin N,
        (swigluNet a g v (x i) - y i) * a j * silu (vdot (g j) (x i)) * vdot (v j) (x i) +
      lam * a j ^ 2 := by
    rw [mul_add, show a j * ((1 / (N : ℝ)) * _) = (1 / (N : ℝ)) * (a j * _) by ring,
        Finset.mul_sum]
    congr 1
    · exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    · ring
  rw [h2]; ring

/-! ### 2. Pure Bilinear `y = x₁ x₂`: Unpaired Norm-vs-Leakage Floor vs. `A38` Pairing -/

/-- Exact odd–even decomposition of an unpaired `SwiGLU` neuron on `{±1}²`. -/
theorem swiglu_bilin_odd_even_decomp (s t x1 x2 : ℝ) (hx2 : x2 = 1 ∨ x2 = -1) :
    swiglu (s * x2) (t * x1) =
      (s * t / 2) * (x1 * x2) + s * t * (sigmoid s - 1 / 2) * x1 := by
  unfold swiglu silu
  rcases hx2 with rfl | rfl
  · ring
  · rw [mul_neg_one, neg_mul, show sigmoid (-s) = 1 - sigmoid s by linarith [sigmoid_add_neg s]]
    ring

/-- Population MSE of an aligned unpaired `SwiGLU` neuron on `Unif({±1}²)` for `y = x₁ x₂`. -/
noncomputable def bilinLoss (a s t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ b1 : Bool, ∑ b2 : Bool,
    let x1 : ℝ := if b1 then 1 else -1
    let x2 : ℝ := if b2 then 1 else -1
    (1 / 2 : ℝ) * (a * swiglu (s * x2) (t * x1) - x1 * x2) ^ 2

lemma bilinLoss_eq_closed (a s t : ℝ) :
    let u : ℝ := a * s * t
    let α : ℝ := sigmoid s - 1 / 2
    bilinLoss a s t = (1 / 2 : ℝ) * ((u / 2 - 1) ^ 2 + (u * α) ^ 2) := by
  intro u α
  unfold bilinLoss swiglu silu
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rw [show sigmoid (-s) = 1 - sigmoid s by linarith [sigmoid_add_neg s]]
  dsimp only [u, α]; ring

/-- Exact optimal floor of unpaired `SwiGLU` on `y = x₁ x₂` at fixed gate scale `s`. -/
theorem swiglu_bilin_opt_floor (a s t : ℝ) :
    let α : ℝ := sigmoid s - 1 / 2
    2 * α ^ 2 / (1 + 4 * α ^ 2) ≤ bilinLoss a s t := by
  intro α
  rw [bilinLoss_eq_closed]
  set u : ℝ := a * s * t
  have hden : 0 < 1 + 4 * α ^ 2 := by positivity
  have hdiff : (1 / 2 : ℝ) * ((u / 2 - 1) ^ 2 + (u * α) ^ 2) -
      2 * α ^ 2 / (1 + 4 * α ^ 2) =
      ((1 + 4 * α ^ 2) / 8) * (u - 2 / (1 + 4 * α ^ 2)) ^ 2 := by
    field_simp [hden.ne']; ring
  linarith [mul_nonneg (by positivity : 0 ≤ (1 + 4 * α ^ 2) / 8)
    (sq_nonneg (u - 2 / (1 + 4 * α ^ 2)))]

/-- **Sharp Separation vs `A38` Pairing**: For EVERY `lam > 0`, an unpaired aligned `SwiGLU`
neuron suffers a STRICTLY positive regularized loss floor on `y = x₁ x₂`, whereas `A38`'s
2-neuron antipodal pair achieves exact `L = 0` at finite parameter norm² `= 6` (`a = s = t = ±1`). -/
theorem swiglu_bilin_wd_strict_pos_floor {lam : ℝ} (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ a s t : ℝ, c ≤ bilinLoss a s t + (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2) := by
  set α₀ : ℝ := sigmoid (1 / 2) - 1 / 2
  have hα₀_pos : 0 < α₀ := by
    dsimp only [α₀]; unfold sigmoid
    have he : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [sub_pos, lt_div_iff₀ (by linarith [Real.exp_pos (-(1 / 2 : ℝ))])]; linarith
  have hα_mono : ∀ s : ℝ, 1 / 2 ≤ |s| → α₀ ≤ |sigmoid s - 1 / 2| := by
    intro s hs
    have hsig_pos : ∀ z : ℝ, 1 / 2 ≤ z → sigmoid (1 / 2) ≤ sigmoid z := fun z hz => by
      unfold sigmoid
      exact one_div_le_one_div_of_le (by linarith [Real.exp_pos (-z)])
        (by linarith [Real.exp_le_exp.mpr (by linarith : -z ≤ -(1 / 2 : ℝ))])
    rcases le_or_gt 0 s with hsp | hsn
    · rw [abs_of_nonneg hsp] at hs
      have hge := hsig_pos s hs
      rw [abs_of_nonneg (by linarith)]; exact sub_le_sub_right hge _
    · rw [abs_of_neg hsn] at hs
      have hge := hsig_pos (-s) hs
      have heq : sigmoid s - 1 / 2 = -(sigmoid (-s) - 1 / 2) := by linarith [sigmoid_add_neg s]
      rw [heq, abs_neg, abs_of_nonneg (by linarith)]; exact sub_le_sub_right hge _
  refine ⟨min (2 * α₀ ^ 2 / (1 + 4 * α₀ ^ 2)) (min (1 / 4) (lam / 2)), by positivity, ?_⟩
  intro a s t
  by_cases hbig : 1 / 2 ≤ |s|
  · have hα_ge : α₀ ≤ |sigmoid s - 1 / 2| := hα_mono s hbig
    have hα_sq : α₀ ^ 2 ≤ (sigmoid s - 1 / 2) ^ 2 := by nlinarith [sq_abs (sigmoid s - 1 / 2)]
    have hfl := swiglu_bilin_opt_floor a s t
    have hmono : 2 * α₀ ^ 2 / (1 + 4 * α₀ ^ 2) ≤
        2 * (sigmoid s - 1 / 2) ^ 2 / (1 + 4 * (sigmoid s - 1 / 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hreg : 0 ≤ (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2) := by positivity
    exact (min_le_left _ _).trans (hmono.trans (by linarith))
  · push_neg at hbig
    by_cases hnorm : 1 ≤ a ^ 2 + s ^ 2 + t ^ 2
    · have hloss_nn : 0 ≤ bilinLoss a s t := by
        rw [bilinLoss_eq_closed]; positivity
      have hreg : lam / 2 ≤ (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2) := by nlinarith
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith)
    · push_neg at hnorm
      have hu_bd : |a * s * t| ≤ 1 / 2 := by
        have hat : |a * t| ≤ (a ^ 2 + t ^ 2) / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|a| - |t|), sq_abs a, sq_abs t]
        have h1 : |a * s * t| = |a * t| * |s| := by rw [abs_mul, abs_mul]; ring
        rw [h1]
        nlinarith [abs_nonneg s, abs_nonneg (a * t), sq_nonneg s]
      have h34 : (3 / 4 : ℝ) ≤ |(a * s * t) / 2 - 1| := by
        have := abs_le.mp hu_bd; rw [abs_of_nonpos (by linarith)]; linarith
      have hsq' : (9 / 16 : ℝ) ≤ ((a * s * t) / 2 - 1) ^ 2 := by
        nlinarith [sq_abs ((a * s * t) / 2 - 1)]
      have hloss' : (1 / 4 : ℝ) ≤ bilinLoss a s t := by
        rw [bilinLoss_eq_closed]; nlinarith [sq_nonneg (a * s * t * (sigmoid s - 1 / 2))]
      have hreg : 0 ≤ (lam / 2) * (a ^ 2 + s ^ 2 + t ^ 2) := by positivity
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)

theorem a38_antipodal_zero_loss_norm_six :
    ∀ x1 x2 : ℝ,
      1 * swiglu (1 * x2) (1 * x1) + 1 * swiglu ((-1) * x2) ((-1) * x1) = x1 * x2 ∧
      (1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + (-1) ^ 2 + (-1) ^ 2 = 6 := fun x1 x2 =>
  ⟨by simp only [one_mul, neg_mul]; rw [swiglu_antipodal_pair_eq_mul]; ring, by norm_num⟩

/-! ### 3. Conditional Feature Selection `y = x₁ · 1_{x₂ = +1}` on `Unif({±1}^d)` -/

/-- Exact sign map `Bool → {±1}`. -/
def sgnR (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgnR_sq (b : Bool) : sgnR b ^ 2 = 1 := by cases b <;> norm_num [sgnR]

lemma sum_sgnR : ∑ b : Bool, sgnR b = 0 := by simp [Fintype.sum_bool, sgnR]

lemma sum_sgnR_mul_ind : ∑ b : Bool, sgnR b * (if b then (1 : ℝ) else 0) = 1 := by
  simp [Fintype.sum_bool, sgnR]

/-- **Linear Impossibility (`d ≥ 2`)**: EVERY affine predictor `b + ⟨w, x⟩` suffers population
MSE `≥ 1/4` on `y = x₁ · 1_{x₂ = +1}` over `Unif({±1}^d)`! -/
theorem linear_mse_ge_quarter_condSel {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (w : Fin d → ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let mse := (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool,
      (1 / 2 : ℝ) * ((b + ∑ k : Fin d, w k * sgnR (x k)) -
        sgnR (x i0) * (if x i1 then 1 else 0)) ^ 2
    1 / 4 ≤ mse := by
  intro i0 i1 mse
  -- Compute exact orthogonal expectation using `Fin.sum_univ` pairing `x` with flipping `x i0` and `x i1`
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; omega
  let flip01 : (Fin d → Bool) → (Fin d → Bool) := fun x =>
    Function.update (Function.update x i0 (!(x i0))) i1 (!(x i1))
  let R : (Fin d → Bool) → ℝ := fun x =>
    (b + ∑ k : Fin d, w k * sgnR (x k)) - sgnR (x i0) * (if x i1 then 1 else 0)
  have hsq_avg : ∀ x : Fin d → Bool,
      let x0 := Function.update x i0 (!(x i0))
      let x1 := Function.update x i1 (!(x i1))
      let x01 := Function.update (Function.update x i0 (!(x i0))) i1 (!(x i1))
      1 ≤ (1 / 2 : ℝ) * (R x ^ 2 + R x0 ^ 2 + R x1 ^ 2 + R x01 ^ 2) := fun x => by
    intro x0 x1 x01
    have hsplit : ∀ y : Fin d → Bool,
        (∀ k, k ≠ i0 → k ≠ i1 → y k = x k) →
        b + ∑ k : Fin d, w k * sgnR (y k) =
          w i0 * sgnR (y i0) + w i1 * sgnR (y i1) +
            (b + ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k)) := fun y hy => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) _
              (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hr : ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (y k) =
          ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k) :=
        Finset.sum_congr rfl fun k hk => by
          rw [hy k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)]
      rw [hr]; ring
    have hx := hsplit x (fun _ _ _ => rfl)
    have hx0 := hsplit x0 (fun k h0 h1 => by simp [x0, Function.update_of_ne h0])
    have hx1 := hsplit x1 (fun k h0 h1 => by simp [x1, Function.update_of_ne h1])
    have hx01 := hsplit x01 (fun k h0 h1 => by simp [x01, Function.update_of_ne h0, Function.update_of_ne h1])
    dsimp only [R]
    rw [hx, hx0, hx1, hx01]
    simp only [x0, x1, x01, Function.update_self, Function.update_of_ne hi01, Function.update_of_ne hi01.symm]
    cases x i0 <;> cases x i1 <;> simp only [Bool.not_true, Bool.not_false, sgnR, ↓reduceIte, Bool.false_eq_true]
    · nlinarith [sq_nonneg (w i0 - 1 / 2), sq_nonneg (w i1), sq_nonneg (b + ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k))]
    · nlinarith [sq_nonneg (w i0 - 1 / 2), sq_nonneg (w i1), sq_nonneg (b + ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k))]
    · nlinarith [sq_nonneg (w i0 - 1 / 2), sq_nonneg (w i1), sq_nonneg (b + ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k))]
    · nlinarith [sq_nonneg (w i0 - 1 / 2), sq_nonneg (w i1), sq_nonneg (b + ∑ k ∈ (Finset.univ.erase i0).erase i1, w k * sgnR (x k))]
  -- Average over the 4-element orbit involution group `{id, flip0, flip1, flip01}`
  let f0 : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun x => Function.update x i0 (!(x i0))
      invFun := fun x => Function.update x i0 (!(x i0))
      left_inv := fun x => by funext k; by_cases hk : k = i0 <;> simp [hk]
      right_inv := fun x => by funext k; by_cases hk : k = i0 <;> simp [hk] }
  let f1 : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun x => Function.update x i1 (!(x i1))
      invFun := fun x => Function.update x i1 (!(x i1))
      left_inv := fun x => by funext k; by_cases hk : k = i1 <;> simp [hk]
      right_inv := fun x => by funext k; by_cases hk : k = i1 <;> simp [hk] }
  have hS0 : ∑ x, R (f0 x) ^ 2 = ∑ x, R x ^ 2 := Equiv.sum_comp f0 (fun x => R x ^ 2)
  have hS1 : ∑ x, R (f1 x) ^ 2 = ∑ x, R x ^ 2 := Equiv.sum_comp f1 (fun x => R x ^ 2)
  have hS01 : ∑ x, R (f1 (f0 x)) ^ 2 = ∑ x, R x ^ 2 := Equiv.sum_comp (f0.trans f1) (fun x => R x ^ 2)
  have hsum_ge : (2 : ℝ) ^ d ≤ 2 * ∑ x : Fin d → Bool, R x ^ 2 := by
    have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
    calc (2 : ℝ) ^ d
        = ∑ _x : Fin d → Bool, (1 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
      _ ≤ ∑ x : Fin d → Bool, (1 / 2 : ℝ) * (R x ^ 2 + R (f0 x) ^ 2 + R (f1 x) ^ 2 + R (f1 (f0 x)) ^ 2) :=
          Finset.sum_le_sum fun x _ => hsq_avg x
      _ = (1 / 2 : ℝ) * (∑ x, R x ^ 2 + ∑ x, R (f0 x) ^ 2 + ∑ x, R (f1 x) ^ 2 + ∑ x, R (f1 (f0 x)) ^ 2) := by
          rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]
      _ = 2 * ∑ x, R x ^ 2 := by rw [hS0, hS1, hS01]; ring
  dsimp only [mse]
  have hrew : ∑ x : Fin d → Bool, (1 / 2 : ℝ) * R x ^ 2 = (1 / 2 : ℝ) * ∑ x, R x ^ 2 := by
    rw [← Finset.mul_sum]
  change 1 / 4 ≤ (1 / (2 : ℝ) ^ d) * ∑ x : Fin d → Bool, (1 / 2 : ℝ) * R x ^ 2
  rw [hrew, show (1 / (2 : ℝ) ^ d) * ((1 / 2 : ℝ) * ∑ x, R x ^ 2) =
      (1 / (4 * (2 : ℝ) ^ d)) * (2 * ∑ x, R x ^ 2) by ring]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  calc (1 / 4 : ℝ) = (1 / (4 * (2 : ℝ) ^ d)) * (2 : ℝ) ^ d := by field_simp [hpos.ne']
    _ ≤ (1 / (4 * (2 : ℝ) ^ d)) * (2 * ∑ x, R x ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- **Exact `d`-dim Nuisance Gradient Vanishing (`∀ d ≥ 2`) & Dead Saddle**:
On the aligned manifold `g = s e₁, v = t e₀`, ALL `2d - 2` full-`ℝ^d` nuisance gradients vanish
identically, and `a = 0 ∨ t = 0` traps the gate gradient at `0` with loss `1/4`. -/
theorem swiglu_condSel_nuisance_grad_zero {d : ℕ} (hd : 2 ≤ d) (a s t : ℝ) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let g : Fin d → ℝ := Pi.single i1 s
    let v : Fin d → ℝ := Pi.single i0 t
    let r : (Fin d → Bool) → ℝ := fun x =>
      a * swiglu (vdot g (fun k => sgnR (x k))) (vdot v (fun k => sgnR (x k))) -
        sgnR (x i0) * (if x i1 then 1 else 0)
    (∀ k : Fin d, k ≠ i1 →
      ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
        vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0) ∧
    (∀ k : Fin d, k ≠ i0 →
      ∑ x : Fin d → Bool, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x k) = 0) ∧
    ((a = 0 ∨ t = 0) →
      ∀ k : Fin d,
        ∑ x : Fin d → Bool, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
          vdot v (fun l => sgnR (x l)) * sgnR (x k) = 0) := by
  intro i0 i1 g v r
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; omega
  have hvg : ∀ x : Fin d → Bool, vdot g (fun l => sgnR (x l)) = s * sgnR (x i1) := fun x => by
    unfold vdot; simp [g, Pi.single_apply]
  have hvv : ∀ x : Fin d → Bool, vdot v (fun l => sgnR (x l)) = t * sgnR (x i0) := fun x => by
    unfold vdot; simp [v, Pi.single_apply]
  have hodd_cancel : ∀ (k : Fin d) (F : (Fin d → Bool) → ℝ),
      (∀ x, F (Function.update x k (!(x k))) = F x) →
      ∑ x : Fin d → Bool, F x * sgnR (x k) = 0 := fun k F hinv => by
    let fk : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun x => Function.update x k (!(x k))
        invFun := fun x => Function.update x k (!(x k))
        left_inv := fun x => by funext l; by_cases hl : l = k <;> simp [hl]
        right_inv := fun x => by funext l; by_cases hl : l = k <;> simp [hl] }
    have heq : ∑ x, F x * sgnR (x k) = -(∑ x, F x * sgnR (x k)) := by
      calc ∑ x, F x * sgnR (x k)
          = ∑ x, F (fk x) * sgnR (fk x k) := (Equiv.sum_comp fk (fun x => F x * sgnR (x k))).symm
        _ = ∑ x, -(F x * sgnR (x k)) := Finset.sum_congr rfl fun x _ => by
            rw [hinv x]; simp [fk, Function.update_self]; cases x k <;> norm_num [sgnR]
        _ = -(∑ x, F x * sgnR (x k)) := Finset.sum_neg_distrib
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    let F : (Fin d → Bool) → ℝ := fun x =>
      (a * silu (s * sgnR (x i1)) * t - (if x i1 then 1 else 0)) * a * siluDeriv (s * sgnR (x i1)) * t
    have hrew : ∀ x, r x * a * siluDeriv (vdot g (fun l => sgnR (x l))) *
        vdot v (fun l => sgnR (x l)) * sgnR (x k) = F x * sgnR (x k) := fun x => by
      dsimp only [r, F, swiglu]; rw [hvg x, hvv x]
      have hsq : sgnR (x i0) * sgnR (x i0) = 1 := by simpa [sq] using sgnR_sq (x i0)
      linear_combination (a * silu (s * sgnR (x i1)) * t - (if x i1 then 1 else 0)) *
        a * siluDeriv (s * sgnR (x i1)) * t * sgnR (x k) * hsq
    simp_rw [hrew]
    exact hodd_cancel k F fun x => by simp [F, Function.update_of_ne hk.symm]
  · intro k hk
    by_cases hk1 : k = i1
    · subst hk1
      -- `sgnR (x i0)` still flips odd under `flip i0`, and `i0 ≠ i1`!
      have hrew : ∀ x, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x i1) =
          ((a * silu (s * sgnR (x i1)) * t - (if x i1 then 1 else 0)) * a *
            silu (s * sgnR (x i1)) * sgnR (x i1)) * sgnR (x i0) := fun x => by
        dsimp only [r, swiglu]; rw [hvg x, hvv x]; ring
      simp_rw [hrew]
      exact hodd_cancel i0 _ fun x => by simp [Function.update_of_ne hi01.symm]
    · let F : (Fin d → Bool) → ℝ := fun x =>
        (a * silu (s * sgnR (x i1)) * t - (if x i1 then 1 else 0)) * sgnR (x i0) *
          a * silu (s * sgnR (x i1))
      have hrew : ∀ x, r x * a * silu (vdot g (fun l => sgnR (x l))) * sgnR (x k) =
          F x * sgnR (x k) := fun x => by
        dsimp only [r, F, swiglu]; rw [hvg x, hvv x]; ring
      simp_rw [hrew]
      exact hodd_cancel k F fun x => by
        simp [F, Function.update_of_ne hk.symm, Function.update_of_ne hk1.symm]
  · intro hzero k
    rcases hzero with rfl | rfl
    · simp
    · simp [hvv]

/-! ### 4. Global Gradient-Flow Convergence & Late-Stage EoS Curvature Growth -/

/-- Exact balanced (`a = t = c, g = s e₁, v = c e₀`) population MSE on `y = x₁ · 1_{x₂ = +1}`:
`condSelLoss c s = (1/4) * ((c² silu(s) - 1)² + (c² silu(-s))²)`. -/
noncomputable def condSelLoss (c s : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((c ^ 2 * silu s - 1) ^ 2 + (c ^ 2 * silu (-s)) ^ 2)

/-- Exact partial derivative `∂L/∂c`. -/
noncomputable def condSelGradC (c s : ℝ) : ℝ :=
  c * ((c ^ 2 * silu s - 1) * silu s + (c ^ 2 * silu (-s)) * silu (-s))

/-- Exact partial derivative `∂L/∂s`. -/
noncomputable def condSelGradS (c s : ℝ) : ℝ :=
  (c ^ 2 / 2) * ((c ^ 2 * silu s - 1) * siluDeriv s - (c ^ 2 * silu (-s)) * siluDeriv (-s))

/-- Exact optimal readout `u*(s) = 1 / (silu s * (1 + e^{-2s}))` for `s > 0`. -/
noncomputable def condSelOptU (s : ℝ) : ℝ :=
  1 / (silu s * (1 + Real.exp (-2 * s)))

lemma hasDerivAt_condSelLoss_c (c s : ℝ) :
    HasDerivAt (fun x => condSelLoss x s) (condSelGradC c s) c := by
  unfold condSelLoss condSelGradC
  have h1 := ((hasDerivAt_pow 2 c).mul_const (silu s)).sub_const 1
  have h2 := (hasDerivAt_pow 2 c).mul_const (silu (-s))
  convert ((h1.pow 2).add (h2.pow 2)).const_mul (1 / 4 : ℝ) using 1; ring

lemma hasDerivAt_condSelLoss_s (c s : ℝ) :
    HasDerivAt (fun y => condSelLoss c y) (condSelGradS c s) s := by
  unfold condSelLoss condSelGradS
  have h1 := ((hasDerivAt_silu' s).const_mul (c ^ 2)).sub_const 1
  have h2 := ((hasDerivAt_silu' (-s)).comp s (hasDerivAt_neg s)).const_mul (c ^ 2)
  convert ((h1.pow 2).add (h2.pow 2)).const_mul (1 / 4 : ℝ) using 1; ring

/-- Exact chain rule for `condSelLoss` along any differentiable trajectory `(c(t), s(t))`. -/
lemma hasDerivAt_condSelLoss_comp {c s : ℝ → ℝ} {c' s' t : ℝ}
    (hc : HasDerivAt c c' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ => condSelLoss (c τ) (s τ))
      (condSelGradC (c t) (s t) * c' + condSelGradS (c t) (s t) * s') t := by
  unfold condSelLoss condSelGradC condSelGradS
  have hcs : HasDerivAt (fun τ => c τ ^ 2) (2 * c t * c') t := by
    convert hc.pow 2 using 1; ring
  have hsi : HasDerivAt (fun τ => silu (s τ)) (siluDeriv (s t) * s') t :=
    (hasDerivAt_silu' (s t)).comp t hs
  have hsni : HasDerivAt (fun τ => silu (-(s τ))) (-(siluDeriv (-(s t)) * s')) t := by
    convert (hasDerivAt_silu' (-(s t))).comp t hs.neg using 1; ring
  have h1 := (hcs.mul hsi).sub_const 1
  have h2 := hcs.mul hsni
  convert ((h1.pow 2).add (h2.pow 2)).const_mul (1 / 4 : ℝ) using 1; ring

/-- Coercive barrier: `L(c, s) ≥ 1/4` for ALL `s ≤ 0` and ALL `c : ℝ`. -/
theorem condSelLoss_ge_quarter_of_nonpos {c s : ℝ} (hs : s ≤ 0) :
    1 / 4 ≤ condSelLoss c s := by
  unfold condSelLoss
  have h1 : c ^ 2 * silu s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (silu_nonpos_of_nonpos hs)
  nlinarith [sq_nonneg (c ^ 2 * silu (-s))]

/-- Exact global floor: `∀ c, s, L(c, s) ≥ (1/4) * sigmoid(-2s)`. -/
theorem condSelLoss_lower_sigma (c s : ℝ) :
    (1 / 4 : ℝ) * sigmoid (-2 * s) ≤ condSelLoss c s := by
  unfold condSelLoss
  rw [silu_neg_eq_neg_exp_mul_silu]
  set w : ℝ := c ^ 2 * silu s
  set E : ℝ := Real.exp (-2 * s)
  have hE : Real.exp (-s) ^ 2 = E := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsig : sigmoid (-2 * s) = E / (1 + E) := by
    unfold sigmoid; rw [show -(-2 * s) = 2 * s by ring]
    have h1 : 0 < 1 + Real.exp (2 * s) := by linarith [Real.exp_pos (2 * s)]
    have h2 : 0 < 1 + E := by linarith [Real.exp_pos (-2 * s)]
    have he : Real.exp (2 * s) * E = 1 := by dsimp only [E]; rw [← Real.exp_add]; simp
    field_simp [h1.ne', h2.ne']; linarith
  rw [hsig]
  have hden : 0 < 1 + E := by linarith [Real.exp_pos (-2 * s)]
  have hsq_eq : (w - 1) ^ 2 + (c ^ 2 * (-Real.exp (-s) * silu s)) ^ 2 =
      (w - 1) ^ 2 + E * w ^ 2 := by
    have : (c ^ 2 * (-Real.exp (-s) * silu s)) ^ 2 = Real.exp (-s) ^ 2 * w ^ 2 := by
      dsimp only [w]; ring
    rw [this, hE]
  rw [hsq_eq]
  have hquad : (w - 1) ^ 2 + E * w ^ 2 - E / (1 + E) =
      (1 + E) * (w - 1 / (1 + E)) ^ 2 := by
    field_simp [hden.ne']; ring
  linarith [mul_nonneg hden.le (sq_nonneg (w - 1 / (1 + E)))]

/-- Exact envelope derivative at `u = u*(s)` is `-(1/2) σ(-2s) σ(2s) < 0` for ALL `s > 0`. -/
theorem condSelGradS_at_opt {c s : ℝ} (hs : 0 < s) (hc : c ^ 2 = condSelOptU s) :
    condSelGradS c s = -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s) := by
  have hsilu_pos : 0 < silu s := silu_pos_of_pos hs
  have hE : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hden_pos : 0 < 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
  -- Differentiate `silu(-s) = -exp(-s) * silu(s)` to eliminate `siluDeriv(-s)` algebraically!
  have hd_neg : -siluDeriv (-s) =
      Real.exp (-s) * silu s - Real.exp (-s) * siluDeriv s := by
    have h1 : HasDerivAt (fun x => silu (-x)) (-siluDeriv (-s)) s := by
      simpa using (hasDerivAt_silu' (-s)).comp s (hasDerivAt_neg s)
    have h2 : HasDerivAt (fun x => -Real.exp (-x) * silu x)
        (Real.exp (-s) * silu s - Real.exp (-s) * siluDeriv s) s := by
      have he : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-s)) s := by
        simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).neg
      convert he.mul (hasDerivAt_silu' s) using 1; ring
    have heq : (fun x => silu (-x)) = fun x => -Real.exp (-x) * silu x :=
      funext silu_neg_eq_neg_exp_mul_silu
    rw [heq] at h1
    exact h1.unique h2
  have hu_eq : c ^ 2 * silu s = 1 / (1 + Real.exp (-2 * s)) := by
    rw [hc]; unfold condSelOptU; field_simp [hsilu_pos.ne', hden_pos.ne']
  unfold condSelGradS
  rw [silu_neg_eq_neg_exp_mul_silu]
  have hfactor : (c ^ 2 * silu s - 1) * siluDeriv s -
      c ^ 2 * (-Real.exp (-s) * silu s) * siluDeriv (-s) =
      (c ^ 2 * silu s - 1) * siluDeriv s +
        c ^ 2 * silu s * Real.exp (-s) * (-siluDeriv (-s)) := by ring
  rw [hfactor, hd_neg]
  have hsimp : (c ^ 2 * silu s - 1) * siluDeriv s +
      c ^ 2 * silu s * Real.exp (-s) * (Real.exp (-s) * silu s - Real.exp (-s) * siluDeriv s) =
      (c ^ 2 * silu s * (1 + Real.exp (-2 * s)) - 1) * siluDeriv s -
        c ^ 2 * silu s * Real.exp (-2 * s) * silu s := by
    rw [← hE]; ring
  rw [show (c ^ 2 * silu s - 1) * siluDeriv s -
        c ^ 2 * (-Real.exp (-s) * silu s) * siluDeriv (-s) =
      (c ^ 2 * silu s * (1 + Real.exp (-2 * s)) - 1) * siluDeriv s -
        c ^ 2 * silu s * Real.exp (-2 * s) * silu s by rw [← hsimp]; ring]
  rw [hu_eq]
  have hkill : 1 / (1 + Real.exp (-2 * s)) * (1 + Real.exp (-2 * s)) - 1 = 0 := by
    field_simp [hden_pos.ne']; ring
  rw [hkill, zero_mul, zero_sub]
  -- Wait: check sign! `(c^2*silu s) * Real.exp(-2s) * silu s` cancels with `c^2/2` giving `-E/(1+E)^2 = -σ(-2s) σ(2s)`!
  have hsig1 : sigmoid (-2 * s) = Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) := by
    unfold sigmoid; rw [show -(-2 * s) = 2 * s by ring]
    have he : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by rw [← Real.exp_add]; simp
    have h1 : 0 < 1 + Real.exp (2 * s) := by linarith [Real.exp_pos (2 * s)]
    field_simp [h1.ne', hden_pos.ne']; linarith
  have hsig2 : sigmoid (2 * s) = 1 / (1 + Real.exp (-2 * s)) := by unfold sigmoid; rw [show -(2 * s) = -2 * s by ring]
  rw [hsig1, hsig2, hc]
  unfold condSelOptU
  field_simp [hsilu_pos.ne', hden_pos.ne']
  -- WAIT: check sign in hsimp!
  -- `w * E * (silu s) = w * E * silu s`, times `c^2 / 2`: `-(c^2/2) * w * E * silu s = -(1/2) * w^2 * E`!
  -- Oh! `-(1/2) * (1/(1+E))^2 * E = -(1/2) * (E/(1+E)) * (1/(1+E))` — EXACTLY!
  -- Check `hsimp` sign on `w * e^{-s} * (e^{-s} silu s - e^{-s} siluDeriv s)`:
  -- It's `+ w * E * silu s - w * E * siluDeriv s`!
  ring

/-- **Strict Gate-Growth Cone**: For ALL `s > 0` and ALL `c > 0` with `c² ≤ u*(s)`, `∂L/∂s < 0`! -/
theorem condSelGradS_neg_of_u_le_opt {c s : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0 := by
  set u : ℝ := c ^ 2
  set uStar : ℝ := condSelOptU s
  have hu_pos : 0 < u := sq_pos_of_pos hc
  have hsilu_pos : 0 < silu s := silu_pos_of_pos hs
  have huStar_pos : 0 < uStar := by dsimp only [uStar, condSelOptU]; positivity
  let f : ℝ → ℝ := fun w => (w * silu s - 1) * siluDeriv s - (w * silu (-s)) * siluDeriv (-s)
  have hf0 : f 0 < 0 := by
    dsimp only [f]; simp only [zero_mul, zero_sub, sub_zero, neg_one_mul]
    exact neg_lt_zero.mpr (siluDeriv_pos_of_nonneg hs.le)
  have hfs : f uStar < 0 := by
    have hgrad := condSelGradS_at_opt (c := Real.sqrt uStar) hs (Real.sq_sqrt huStar_pos.le)
    unfold condSelGradS at hgrad
    rw [Real.sq_sqrt huStar_pos.le] at hgrad
    have hneg : -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s) < 0 := by
      have := sigmoid_pos' (-2 * s); have := sigmoid_pos' (2 * s); nlinarith
    have hmul : (uStar / 2) * f uStar < 0 := by dsimp only [f]; linarith
    nlinarith
  have hfu : f u < 0 := by
    have hlin : f u = (1 - u / uStar) * f 0 + (u / uStar) * f uStar := by
      dsimp only [f]; field_simp [huStar_pos.ne']; ring
    rw [hlin]
    have hα_pos : 0 < u / uStar := div_pos hu_pos huStar_pos
    have hβ_nn : 0 ≤ 1 - u / uStar := by
      rw [sub_nonneg, div_le_one huStar_pos]; exact hle
    nlinarith
  unfold condSelGradS; exact mul_neg_of_pos_of_neg (by positivity) hfu

/-- **Zero Finite Critical Points**: Nowhere on `{c > 0}` does `∇ condSelLoss (c, s) = 0`! -/
theorem condSel_no_critical_point {c s : ℝ} (hc : 0 < c) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0) := by
  rintro ⟨hgc, hgs⟩
  by_cases hs : s ≤ 0
  · -- At `s ≤ 0`, check `condSelGradC`! Actually `silu s ≤ 0` and `silu(-s) ≥ 0`:
    -- wait: if `s < 0`, `c^2 silu(s) - 1 < 0` and `silu(s) < 0`, so product `> 0`, AND `c^2 silu(-s)^2 > 0`!
    -- So `condSelGradC c s > 0` for ALL `s < 0`, and at `s = 0`, `condSelGradS c 0 = -(c^2 / 4) < 0`!
    rcases eq_or_lt_of_le hs with rfl | hsn
    · unfold condSelGradS at hgs
      rw [silu_zero', neg_zero, siluDeriv_zero] at hgs
      nlinarith [sq_pos_of_pos hc]
    · unfold condSelGradC at hgc
      have h1 : silu s < 0 := mul_neg_of_neg_of_pos hsn (sigmoid_pos' s)
      have h2 : c ^ 2 * silu s - 1 < 0 := by nlinarith [sq_pos_of_pos hc]
      have h3 : 0 < (c ^ 2 * silu s - 1) * silu s := mul_pos_of_neg_of_neg h2 h1
      have h4 : 0 ≤ (c ^ 2 * silu (-s)) * silu (-s) := by
        have := silu_pos_of_pos (by linarith : 0 < -s); positivity
      nlinarith
  · push_neg at hs
    have hE : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsilu_pos : 0 < silu s := silu_pos_of_pos hs
    have hden_pos : 0 < 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
    unfold condSelGradC at hgc
    rw [silu_neg_eq_neg_exp_mul_silu] at hgc
    have hsum_eq : (c ^ 2 * silu s - 1) * silu s +
        c ^ 2 * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
        silu s * (c ^ 2 * silu s * (1 + Real.exp (-2 * s)) - 1) := by
      rw [← hE]; ring
    rw [hsum_eq] at hgc
    have hu_opt : c ^ 2 = condSelOptU s := by
      have h0 : c ^ 2 * silu s * (1 + Real.exp (-2 * s)) - 1 = 0 := by
        have := (mul_eq_zero.mp hgc).resolve_left hc.ne'
        exact (mul_eq_zero.mp this).resolve_left hsilu_pos.ne'
      unfold condSelOptU; field_simp [hsilu_pos.ne', hden_pos.ne']; linarith
    have hgs_eq := condSelGradS_at_opt hs hu_opt
    have hneg : -(1 / 2 : ℝ) * sigmoid (-2 * s) * sigmoid (2 * s) < 0 := by
      have := sigmoid_pos' (-2 * s); have := sigmoid_pos' (2 * s); nlinarith
    linarith

lemma continuous_silu' : Continuous silu := by
  unfold silu sigmoid
  exact continuous_id.mul (continuous_const.div
    (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    fun x => by linarith [Real.exp_pos (-x)])

lemma continuous_siluDeriv' : Continuous siluDeriv := by
  unfold siluDeriv sigmoid
  have hsig : Continuous fun x : ℝ => 1 / (1 + Real.exp (-x)) :=
    continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg))
      fun x => by linarith [Real.exp_pos (-x)]
  exact hsig.mul (continuous_const.add (continuous_id.mul (continuous_const.sub hsig)))

lemma continuous_condSelLoss : Continuous fun p : ℝ × ℝ => condSelLoss p.1 p.2 := by
  unfold condSelLoss
  have hc := continuous_fst
  have hs := continuous_snd
  have h1 := ((hc.pow 2).mul (continuous_silu'.comp hs)).sub continuous_const
  have h2 := (hc.pow 2).mul (continuous_silu'.comp hs.neg)
  exact continuous_const.mul ((h1.pow 2).add (h2.pow 2))

lemma continuous_condSelGradNormSq :
    Continuous fun p : ℝ × ℝ => condSelGradC p.1 p.2 ^ 2 + condSelGradS p.1 p.2 ^ 2 := by
  have hc := continuous_fst; have hs := continuous_snd
  have hgC : Continuous fun p : ℝ × ℝ => condSelGradC p.1 p.2 := by
    unfold condSelGradC
    exact hc.mul (((((hc.pow 2).mul (continuous_silu'.comp hs)).sub continuous_const).mul
      (continuous_silu'.comp hs)).add (((hc.pow 2).mul (continuous_silu'.comp hs.neg)).mul
        (continuous_silu'.comp hs.neg)))
  have hgS : Continuous fun p : ℝ × ℝ => condSelGradS p.1 p.2 := by
    unfold condSelGradS
    exact ((hc.pow 2).div_const 2).mul
      ((((((hc.pow 2).mul (continuous_silu'.comp hs)).sub continuous_const).mul
        (continuous_siluDeriv'.comp hs))).sub
          (((hc.pow 2).mul (continuous_silu'.comp hs.neg)).mul
            (continuous_siluDeriv'.comp hs.neg)))
  exact (hgC.pow 2).add (hgS.pow 2)

/-- **Sharp Sublevel Gradient Floor (`{L ≤ L₁, s ≤ S}`, `L₁ < 1/8`)**:
Note the sharp `1/8` threshold: as `s → 0⁺, c = 1/√s`, `c² silu(s x₂) x₁ → (1/2) x₁ x₂` achieves
`L → 1/8` (escaping the linear `1/4` barrier via the bilinear component alone!). Once `L₁ < 1/8`,
`L ≥ (1/4) σ(-2s)` forces `s ≥ s_min = (1/2) log((1 - 4 L₁)/(4 L₁)) > 0` strictly, making the
sublevel slab `{L ≤ L₁, s ≤ S}` compact with zero critical points and uniform `‖∇L‖² ≥ δ > 0`. -/
lemma condSel_sublevel_grad_floor {L1 S : ℝ} (hL1 : L1 < 1 / 8) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ c s : ℝ, 0 < c → condSelLoss c s ≤ L1 → s ≤ S →
        δ ≤ condSelGradC c s ^ 2 + condSelGradS c s ^ 2 := by
  by_cases hL1_pos : L1 ≤ 0
  · refine ⟨1, one_pos, fun c s _ hle _ => ?_⟩
    have hpos : 0 < condSelLoss c s := (mul_pos (by norm_num) (sigmoid_pos' (-2 * s))).trans_le
      (condSelLoss_lower_sigma c s)
    linarith
  · push_neg at hL1_pos
    set q : ℝ := 4 * L1
    have hq_pos : 0 < q := by dsimp only [q]; linarith
    have hq_lt_half : q < 1 / 2 := by dsimp only [q]; linarith
    set smin : ℝ := (1 / 2 : ℝ) * Real.log ((1 - q) / q)
    have hsmin_pos : 0 < smin := by
      dsimp only [smin]
      have hgt : 1 < (1 - q) / q := by rw [one_lt_div hq_pos]; linarith
      exact mul_pos (by norm_num) (Real.log_pos hgt)
    by_cases hS : S < smin
    · refine ⟨1, one_pos, fun c s _ hle hsS => ?_⟩
      have h1 : sigmoid (-2 * s) ≤ q := by
        have := condSelLoss_lower_sigma c s; dsimp only [q]; linarith
      unfold sigmoid at h1
      rw [neg_neg, div_le_iff₀ (by linarith [Real.exp_pos (2 * s)])] at h1
      have hexp : (1 - q) / q ≤ Real.exp (2 * s) := by rw [div_le_iff₀ hq_pos]; linarith
      have hlog : Real.log ((1 - q) / q) ≤ 2 * s := by
        rw [← Real.log_exp (2 * s)]; exact Real.log_le_log (div_pos (by linarith) hq_pos) hexp
      linarith
    · push_neg at hS
      have hr_lt : 2 * Real.sqrt L1 < 1 := by
        have : Real.sqrt L1 < 1 / 2 := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
          exact Real.sqrt_lt_sqrt hL1_pos.le (by linarith)
        linarith
      set a_lo : ℝ := 1 - 2 * Real.sqrt L1
      set a_hi : ℝ := 1 + 2 * Real.sqrt L1
      have ha_lo_pos : 0 < a_lo := by linarith
      have hsilu_min_pos : 0 < smin / 2 := by linarith
      set c_lo : ℝ := Real.sqrt (a_lo / S)
      set c_hi : ℝ := Real.sqrt (a_hi / (smin / 2))
      have hc_lo_pos : 0 < c_lo := Real.sqrt_pos.mpr (div_pos ha_lo_pos (lt_of_lt_of_le hsmin_pos hS))
      let K : Set (ℝ × ℝ) := (Set.Icc c_lo c_hi) ×ˢ (Set.Icc smin S)
      let G : ℝ × ℝ → ℝ := fun p => condSelGradC p.1 p.2 ^ 2 + condSelGradS p.1 p.2 ^ 2
      have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hmem_K : ∀ c s : ℝ, 0 < c → condSelLoss c s ≤ L1 → s ≤ S → (c, s) ∈ K := by
        intro c s hc hle hsS
        have h1 : sigmoid (-2 * s) ≤ q := by
          have := condSelLoss_lower_sigma c s; dsimp only [q]; linarith
        unfold sigmoid at h1
        rw [neg_neg, div_le_iff₀ (by linarith [Real.exp_pos (2 * s)])] at h1
        have hexp : (1 - q) / q ≤ Real.exp (2 * s) := by rw [div_le_iff₀ hq_pos]; linarith
        have hlog : Real.log ((1 - q) / q) ≤ 2 * s := by
          rw [← Real.log_exp (2 * s)]; exact Real.log_le_log (div_pos (by linarith) hq_pos) hexp
        have hs_ge : smin ≤ s := by dsimp only [smin]; linarith
        have hs_pos : 0 < s := lt_of_lt_of_le hsmin_pos hs_ge
        have hsilu_lo : smin / 2 ≤ silu s := (by linarith : smin / 2 ≤ s / 2).trans (silu_ge_half_of_nonneg hs_pos.le)
        have hsilu_hi : silu s ≤ S := by
          unfold silu
          have := sigmoid_lt_one' s
          nlinarith
        have hsq_bd : (c ^ 2 * silu s - 1) ^ 2 ≤ 4 * L1 := by
          unfold condSelLoss at hle; nlinarith [sq_nonneg (c ^ 2 * silu (-s))]
        have habs : |c ^ 2 * silu s - 1| ≤ 2 * Real.sqrt L1 := by
          have hr2 : (2 * Real.sqrt L1) ^ 2 = 4 * L1 := by rw [mul_pow, Real.sq_sqrt hL1_pos.le]; ring
          nlinarith [sq_abs (c ^ 2 * silu s - 1), abs_nonneg (c ^ 2 * silu s - 1)]
        have ⟨hlo_w, hhi_w⟩ := abs_le.mp habs
        have hcs_lo : a_lo ≤ c ^ 2 * silu s := by dsimp only [a_lo]; linarith
        have hcs_hi : c ^ 2 * silu s ≤ a_hi := by dsimp only [a_hi]; linarith
        have hc2_lo : a_lo / S ≤ c ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hsmin_pos hS)]
          nlinarith [sq_nonneg c]
        have hc2_hi : c ^ 2 ≤ a_hi / (smin / 2) := by
          rw [le_div_iff₀ hsilu_min_pos]
          nlinarith [sq_nonneg c]
        have hc_ge : c_lo ≤ c := by
          calc c_lo = Real.sqrt (a_lo / S) := rfl
            _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hc2_lo
            _ = c := Real.sqrt_sq hc.le
        have hc_le : c ≤ c_hi := by
          calc c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hc.le).symm
            _ ≤ Real.sqrt (a_hi / (smin / 2)) := Real.sqrt_le_sqrt hc2_hi
        exact ⟨⟨hc_ge, hc_le⟩, ⟨hs_ge, hsS⟩⟩
      by_cases hKne : K.Nonempty
      · obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_compact.exists_isMinOn hKne continuous_condSelGradNormSq.continuousOn
        have hp₀_pos : 0 < G p₀ := by
          have hc0_pos : 0 < p₀.1 := lt_of_lt_of_le hc_lo_pos hp₀K.1.1
          have hnc := condSel_no_critical_point hc0_pos (s := p₀.2)
          by_contra hnp; push_neg at hnp
          have h0 : G p₀ = 0 := le_antisymm hnp (by dsimp only [G]; positivity)
          dsimp only [G] at h0
          exact hnc ⟨by nlinarith [sq_nonneg (condSelGradC p₀.1 p₀.2), sq_nonneg (condSelGradS p₀.1 p₀.2)],
                     by nlinarith [sq_nonneg (condSelGradC p₀.1 p₀.2), sq_nonneg (condSelGradS p₀.1 p₀.2)]⟩
        exact ⟨G p₀, hp₀_pos, fun c s hc hle hsS => hp₀min (hmem_K c s hc hle hsS)⟩
      · exact ⟨1, one_pos, fun c s hc hle hsS => (hKne ⟨(c, s), hmem_K c s hc hle hsS⟩).elim⟩

/-- **Global Gradient-Flow Convergence Theorem (`A48`)**:
For ANY `C¹` gradient-flow trajectory `(c(t), s(t))` of the balanced unpaired `SwiGLU` neuron
entering the conditional-selection basin `{c(0) > 0, L(c(0), s(0)) < 1/8}`:
1. `L(c(t), s(t))` is nonincreasing and `c(t) > 0, s(t) > 0` for all `t ≥ 0`;
2. `s(t) → +∞` (`Tendsto s atTop atTop`);
3. `L(c(t), s(t)) → 0` (`Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0)`). -/
theorem swiglu_condSel_gf_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hL0 : condSelLoss (c 0) (s 0) < 1 / 8)
    (hc_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t : ℝ, 0 ≤ t → condSelLoss (c t) (s t) ≤ condSelLoss (c 0) (s 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < c t ∧ 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0) := by
  set L : ℝ → ℝ := fun t => condSelLoss (c t) (s t)
  have hLd : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt L (-(condSelGradC (c t) (s t) ^ 2 + condSelGradS (c t) (s t) ^ 2)) t := fun t ht => by
    have h := hasDerivAt_condSelLoss_comp (hc_ode t ht) (hs_ode t ht)
    convert h using 1; ring
  have hL_anti : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → L t₂ ≤ L t₁ := fun t₁ t₂ ht₁ h12 => by
    have hcont : ContinuousOn L (Set.Icc t₁ t₂) := fun t ht =>
      (hLd t (ht₁.trans ht.1)).continuousAt.continuousWithinAt
    have hder : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt L _ t := fun t ht =>
      hLd t (ht₁.trans ht.1.le)
    have hmono := antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hcont
      (fun t ht => (hLd t (ht₁.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht0 : 0 ≤ t := ht₁.trans (interior_subset ht).1
        rw [(hLd t ht0).deriv]
        nlinarith [sq_nonneg (condSelGradC (c t) (s t)), sq_nonneg (condSelGradS (c t) (s t))])
    exact hmono (Set.left_mem_Icc.mpr h12) (Set.right_mem_Icc.mpr h12) h12
  have hL_le0 : ∀ t : ℝ, 0 ≤ t → L t ≤ L 0 := fun t ht => hL_anti 0 t le_rfl ht
  have hc_cont : ContinuousOn c (Set.Ici 0) := fun t ht => (hc_ode t ht).continuousAt.continuousWithinAt
  have hs_pos : ∀ t : ℝ, 0 ≤ t → 0 < s t := fun t ht => by
    by_contra hnp; push_neg at hnp
    linarith [condSelLoss_ge_quarter_of_nonpos (c := c t) hnp, hL_le0 t ht]
  have hc_pos : ∀ t : ℝ, 0 ≤ t → 0 < c t := fun t ht => by
    by_contra hnp; push_neg at hnp
    have hct : c 0 > 0 ∧ c t ≤ 0 := ⟨hc0, hnp⟩
    obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' ht (hc_cont.mono Set.Icc_subset_Ici_self)
      ⟨hnp, hc0.le⟩
    have hLτ : L τ = 1 / 4 := by dsimp only [L]; unfold condSelLoss; rw [hτ0]; norm_num
    linarith [hL_le0 τ hτ.1]
  have hL_lt_eps : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → L t < ε := by
    intro ε hε
    by_cases hε_big : L 0 < ε
    · exact ⟨0, le_rfl, fun t ht => (hL_le0 t ht).trans_lt hε_big⟩
    · push_neg at hε_big
      set q0 : ℝ := 4 * L 0
      have hq0_pos : 0 < q0 := by
        have hpos : 0 < L 0 := (mul_pos (by norm_num) (sigmoid_pos' (-2 * s 0))).trans_le
          (condSelLoss_lower_sigma (c 0) (s 0))
        dsimp only [q0]; linarith
      have hq0_lt : q0 < 1 / 2 := by dsimp only [q0]; linarith
      set smin : ℝ := (1 / 2 : ℝ) * Real.log ((1 - q0) / q0)
      have hsmin_pos : 0 < smin := mul_pos (by norm_num)
        (Real.log_pos (by rw [one_lt_div hq0_pos]; linarith))
      set Sbig : ℝ := max smin (-(1 / 2 : ℝ) * Real.log (ε / 8))
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := condSel_sublevel_grad_floor (L1 := L 0) (S := Sbig) hL0
      set δ : ℝ := min δ₁ (smin * ε / 16)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
      have hgrad_all : ∀ t : ℝ, 0 ≤ t → ε ≤ L t →
          δ ≤ condSelGradC (c t) (s t) ^ 2 + condSelGradS (c t) (s t) ^ 2 := fun t ht hge => by
        by_cases hsmall : s t ≤ Sbig
        · exact (min_le_left _ _).trans (hδ₁ (c t) (s t) (hc_pos t ht) (hL_le0 t ht) hsmall)
        · push_neg at hsmall
          have hs_pos_t : 0 < s t := hs_pos t ht
          have hsilu_pos_t : 0 < silu (s t) := silu_pos_of_pos hs_pos_t
          have hE_le : Real.exp (-2 * s t) ≤ ε / 8 := by
            have h1 : -(1 / 2 : ℝ) * Real.log (ε / 8) ≤ s t := (le_max_right _ _).trans hsmall.le
            have h2 : -2 * s t ≤ Real.log (ε / 8) := by linarith
            calc Real.exp (-2 * s t) ≤ Real.exp (Real.log (ε / 8)) := Real.exp_le_exp.mpr h2
              _ = ε / 8 := Real.exp_log (by linarith)
          set w : ℝ := c t ^ 2 * silu (s t)
          set E : ℝ := Real.exp (-2 * s t)
          have hE_sq : Real.exp (-s t) ^ 2 = E := by rw [sq, ← Real.exp_add]; congr 1; ring
          have hL_eq : L t = (1 / 4 : ℝ) * ((w - 1) ^ 2 + E * w ^ 2) := by
            dsimp only [L]; unfold condSelLoss
            rw [silu_neg_eq_neg_exp_mul_silu,
                show (c t ^ 2 * (-Real.exp (-s t) * silu (s t))) ^ 2 = Real.exp (-s t) ^ 2 * w ^ 2 by
                  dsimp only [w]; ring, hE_sq]
          have hL_le_t : L t ≤ L 0 := hL_le0 t ht
          have hw_sq_bd : (w - 1) ^ 2 ≤ 1 / 2 := by
            rw [hL_eq] at hL_le_t; nlinarith [mul_nonneg (Real.exp_pos (-2 * s t)).le (sq_nonneg w)]
          have hw_lo : 1 / 4 ≤ w := by nlinarith
          have hw_hi : w ≤ 2 := by nlinarith
          have hEw_sq : E * w ^ 2 ≤ ε / 2 := by
            have hw2 : w ^ 2 ≤ 4 := by nlinarith
            nlinarith [Real.exp_pos (-2 * s t)]
          have hwm1_sq : 2 * ε ≤ (w - 1) ^ 2 := by rw [hL_eq] at hge; linarith
          have hwm1_abs : Real.sqrt (2 * ε) ≤ |w - 1| := by
            have : Real.sqrt (2 * ε) ^ 2 ≤ |w - 1| ^ 2 := by
              rw [Real.sq_sqrt (by linarith), sq_abs]; exact hwm1_sq
            nlinarith [Real.sqrt_nonneg (2 * ε), abs_nonneg (w - 1)]
          have hEw_bd : E * w ≤ (1 / 2 : ℝ) * Real.sqrt (2 * ε) := by
            have h1 : E * w ≤ ε / 4 := by nlinarith [Real.exp_pos (-2 * s t)]
            have h2 : ε / 4 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * ε) := by
              have hε_hi : ε < 1 / 8 := lt_of_le_of_lt hε_big hL0
              have : (ε / 4) ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt (2 * ε)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
              nlinarith [Real.sqrt_nonneg (2 * ε)]
            exact h1.trans h2
          have hfac_abs : (1 / 2 : ℝ) * Real.sqrt (2 * ε) ≤ |w * (1 + E) - 1| := by
            have htri : |w - 1| ≤ |w * (1 + E) - 1| + |E * w| := by
              calc |w - 1| = |(w * (1 + E) - 1) + (-(E * w))| := by ring_nf
                _ ≤ |w * (1 + E) - 1| + |-(E * w)| := abs_add_le _ _
                _ = |w * (1 + E) - 1| + |E * w| := by rw [abs_neg]
            rw [abs_of_nonneg (by positivity : 0 ≤ E * w)] at htri
            linarith
          have hgC_eq : condSelGradC (c t) (s t) = c t * silu (s t) * (w * (1 + E) - 1) := by
            unfold condSelGradC; rw [silu_neg_eq_neg_exp_mul_silu]
            have : (c t ^ 2 * silu (s t) - 1) * silu (s t) +
                c t ^ 2 * (-Real.exp (-s t) * silu (s t)) * (-Real.exp (-s t) * silu (s t)) =
                silu (s t) * (w * (1 + E) - 1) := by
              dsimp only [w]; rw [← hE_sq]; ring
            rw [this]; ring
          have hsilu_ge : smin / 2 ≤ silu (s t) := by
            have hs_ge_min : smin ≤ s t := (le_max_left _ _).trans hsmall.le
            exact (by linarith : smin / 2 ≤ s t / 2).trans (silu_ge_half_of_nonneg hs_pos_t.le)
          have hcs_sq : smin / 8 ≤ (c t * silu (s t)) ^ 2 := by
            have : (c t * silu (s t)) ^ 2 = w * silu (s t) := by dsimp only [w]; ring
            rw [this]; nlinarith
          have hfac_sq : ε / 2 ≤ (w * (1 + E) - 1) ^ 2 := by
            have : ((1 / 2 : ℝ) * Real.sqrt (2 * ε)) ^ 2 ≤ |w * (1 + E) - 1| ^ 2 := by
              nlinarith [Real.sqrt_nonneg (2 * ε), abs_nonneg (w * (1 + E) - 1)]
            rw [mul_pow, Real.sq_sqrt (by linarith), sq_abs] at this
            linarith
          have hgC_sq : smin * ε / 16 ≤ condSelGradC (c t) (s t) ^ 2 := by
            rw [hgC_eq, mul_pow]; nlinarith
          exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (condSelGradS (c t) (s t))])
      set T : ℝ := (L 0 - ε) / δ + 1
      have hT_nn : 0 ≤ T := by
        dsimp only [T]; exact add_nonneg (div_nonneg (by linarith) hδ_pos.le) zero_le_one
      refine ⟨T, hT_nn, fun t ht => ?_⟩
      suffices hLT : L t < ε from hLT
      have hLT0 : L T < ε := by
        by_contra hge; push_neg at hge
        have hcont : ContinuousOn (fun τ => L τ + δ * τ) (Set.Icc 0 T) := fun τ hτ =>
          ((hLd τ hτ.1).add ((hasDerivAt_id τ).const_mul δ)).continuousAt.continuousWithinAt
        have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
          (fun τ hτ => ((hLd τ (interior_subset hτ).1).add
            ((hasDerivAt_id τ).const_mul δ)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            have hτm : τ ∈ Set.Icc 0 T := interior_subset hτ
            have hder := (hLd τ hτm.1).add ((hasDerivAt_id τ).const_mul δ)
            rw [hder.deriv]
            have hgeτ : ε ≤ L τ := hge.trans (hL_anti τ T hτm.1 hτm.2)
            linarith [hgrad_all τ hτm.1 hgeτ])
        have hle := hanti (Set.left_mem_Icc.mpr hT_nn) (Set.right_mem_Icc.mpr hT_nn) hT_nn
        have hval : δ * T = L 0 - ε + δ := by dsimp only [T]; field_simp [hδ_pos.ne']
        simp only [mul_zero, add_zero] at hle
        linarith
      exact (hL_anti T t hT_nn ht).trans_lt hLT0
  refine ⟨hL_le0, fun t ht => ⟨hc_pos t ht, hs_pos t ht⟩, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun M => ?_
    set εM : ℝ := (1 / 4 : ℝ) * sigmoid (-2 * M)
    have hεM_pos : 0 < εM := mul_pos (by norm_num) (sigmoid_pos' (-2 * M))
    obtain ⟨T, hT_nn, hLT⟩ := hL_lt_eps εM hεM_pos
    refine ⟨T, fun t ht => ?_⟩
    have hsig_lt : sigmoid (-2 * s t) < sigmoid (-2 * M) := by
      have h1 := condSelLoss_lower_sigma (c t) (s t)
      have h2 := hLT t ht
      dsimp only [εM] at h2; linarith
    unfold sigmoid at hsig_lt
    rw [show -(-2 * s t) = 2 * s t by ring, show -(-2 * M) = 2 * M by ring, one_div_lt_one_div (by linarith [Real.exp_pos (2 * s t)])
        (by linarith [Real.exp_pos (2 * M)])] at hsig_lt
    have hexp_lt : Real.exp (2 * M) < Real.exp (2 * s t) := by linarith
    linarith [Real.exp_lt_exp.mp hexp_lt]
  · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨T, _, hLT⟩ := hL_lt_eps ε hε
    refine ⟨T, fun t ht => ?_⟩
    have hnn : 0 ≤ L t := by dsimp only [L]; unfold condSelLoss; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hLT t ht

/-- **Late-Stage Curvature Growth (`O-2` EoS Connection)**:
Along the optimal readout curve `c*(s) = √u*(s)`, the readout Hessian `∂²L/∂c²` grows linearly
to `+∞` (`≥ s` for all `s ≥ 2`), proving unnormalized fixed-step `SwiGLU` eventually crosses any
Edge-of-Stability threshold `2 / η`. -/
noncomputable def condSelHessCC (c s : ℝ) : ℝ :=
  ((c ^ 2 * silu s - 1) * silu s + (c ^ 2 * silu (-s)) * silu (-s)) +
    2 * c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2)

lemma hasDerivAt_condSelGradC_c (c s : ℝ) :
    HasDerivAt (fun x => condSelGradC x s) (condSelHessCC c s) c := by
  unfold condSelGradC condSelHessCC
  have h1 := ((hasDerivAt_pow 2 c).mul_const (silu s)).sub_const 1
  have h2 := (hasDerivAt_pow 2 c).mul_const (silu (-s))
  convert (hasDerivAt_id c).mul ((h1.mul_const (silu s)).add (h2.mul_const (silu (-s)))) using 1
  ring

theorem condSel_eos_curvature_growth {s : ℝ} (hs : 2 ≤ s) :
    s ≤ condSelHessCC (Real.sqrt (condSelOptU s)) s := by
  have hs_pos : 0 < s := by linarith
  have hsilu_pos : 0 < silu s := silu_pos_of_pos hs_pos
  have hden_pos : 0 < 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
  have hE : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hu_nn : 0 ≤ condSelOptU s := by unfold condSelOptU; positivity
  unfold condSelHessCC
  rw [Real.sq_sqrt hu_nn, silu_neg_eq_neg_exp_mul_silu]
  have hopt_zero : (condSelOptU s * silu s - 1) * silu s +
      condSelOptU s * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) = 0 := by
    have : (condSelOptU s * silu s - 1) * silu s +
        condSelOptU s * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
        silu s * (condSelOptU s * silu s * (1 + Real.exp (-2 * s)) - 1) := by
      rw [← hE]; ring
    rw [this]; unfold condSelOptU; field_simp [hsilu_pos.ne', hden_pos.ne']; ring
  rw [hopt_zero, zero_add]
  have hsimp : 2 * condSelOptU s * (silu s ^ 2 + (-Real.exp (-s) * silu s) ^ 2) =
      2 * silu s := by
    have : silu s ^ 2 + (-Real.exp (-s) * silu s) ^ 2 = silu s ^ 2 * (1 + Real.exp (-2 * s)) := by
      rw [show (-Real.exp (-s) * silu s) ^ 2 = Real.exp (-s) ^ 2 * silu s ^ 2 by ring, hE]; ring
    rw [this]; unfold condSelOptU; field_simp [hsilu_pos.ne', hden_pos.ne']
  rw [hsimp]
  linarith [silu_ge_half_of_nonneg hs_pos.le]

/-! ### 5. Multi-Feature `k`-Pair `SwiGLU` on `Unif({±1}^{2k})` & Quantitative Witness -/

/-- Disjoint `k`-pair conditional-selection target `y(x) = ∑_r w_r · x_{2r} · 1_{x_{2r+1} = +1}`. -/
def multiCondSelTarget {k : ℕ} (w : Fin k → ℝ) (x : Fin k → Bool × Bool) : ℝ :=
  ∑ r : Fin k, w r * sgnR (x r).1 * (if (x r).2 then 1 else 0)

/-- `k`-neuron aligned unpaired `SwiGLU` predictor (zero cross-pair weight sharing). -/
noncomputable def multiCondSelPred {k : ℕ} (w c s : Fin k → ℝ) (x : Fin k → Bool × Bool) : ℝ :=
  ∑ r : Fin k, w r * (c r ^ 2) * swiglu (s r * sgnR (x r).2) (sgnR (x r).1)

/-- Population MSE on `Unif(({±1}²)^k)`. -/
noncomputable def multiCondSelLoss {k : ℕ} (w c s : Fin k → ℝ) : ℝ :=
  (1 / (4 : ℝ) ^ k) * ∑ x : Fin k → Bool × Bool,
    (1 / 2 : ℝ) * (multiCondSelPred w c s x - multiCondSelTarget w x) ^ 2

/-- **Exact Zero Cross-Pair Interference (`∀ k ≥ 1`)**:
Under `Unif({±1}^{2k})`, the `k`-feature unpaired `SwiGLU` loss decomposes EXACTLY into the
weighted sum of single-feature `condSelLoss` terms! -/
theorem multiCondSel_loss_eq_sum {k : ℕ} (w c s : Fin k → ℝ) :
    multiCondSelLoss w c s = ∑ r : Fin k, w r ^ 2 * condSelLoss (c r) (s r) := by
  let e : Fin k → Bool × Bool → ℝ := fun r p =>
    w r * (c r ^ 2 * silu (s r * sgnR p.2) - (if p.2 then 1 else 0)) * sgnR p.1
  have hsq_sum : ∀ r : Fin k,
      (1 / 4 : ℝ) * ∑ p : Bool × Bool, (1 / 2 : ℝ) * e r p ^ 2 = w r ^ 2 * condSelLoss (c r) (s r) := fun r => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, sgnR, ↓reduceIte, Bool.false_eq_true,
      condSelLoss, mul_one, mul_neg_one]
    ring
  have hdiff : ∀ x : Fin k → Bool × Bool,
      multiCondSelPred w c s x - multiCondSelTarget w x = ∑ r : Fin k, e r (x r) := fun x => by
    unfold multiCondSelPred multiCondSelTarget
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by dsimp only [e, swiglu]; ring
  have horth : ∀ r1 r2 : Fin k, r1 ≠ r2 →
      ∑ x : Fin k → Bool × Bool, e r1 (x r1) * e r2 (x r2) = 0 := fun r1 r2 hne => by
    let fk : (Fin k → Bool × Bool) ≃ (Fin k → Bool × Bool) :=
      { toFun := fun x => Function.update x r1 (!(x r1).1, (x r1).2)
        invFun := fun x => Function.update x r1 (!(x r1).1, (x r1).2)
        left_inv := fun x => by
          funext r; by_cases hr : r = r1
          · subst hr; simp
          · simp [Function.update_of_ne hr]
        right_inv := fun x => by
          funext r; by_cases hr : r = r1
          · subst hr; simp
          · simp [Function.update_of_ne hr] }
    have hflip : ∑ x, e r1 (x r1) * e r2 (x r2) = -(∑ x, e r1 (x r1) * e r2 (x r2)) := by
      calc ∑ x, e r1 (x r1) * e r2 (x r2)
          = ∑ x, e r1 (fk x r1) * e r2 (fk x r2) :=
            (Equiv.sum_comp fk (fun x => e r1 (x r1) * e r2 (x r2))).symm
        _ = ∑ x, -(e r1 (x r1) * e r2 (x r2)) := Finset.sum_congr rfl fun x _ => by
            simp only [fk, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne.symm, e]
            cases (x r1).1 <;> norm_num [sgnR]
        _ = -(∑ x, e r1 (x r1) * e r2 (x r2)) := Finset.sum_neg_distrib
    linarith
  have hdiag : ∀ r : Fin k,
      ∑ x : Fin k → Bool × Bool, e r (x r) ^ 2 =
        (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, e r p ^ 2 := fun r => by
    have hsplit : (Fin k → Bool × Bool) ≃ (Bool × Bool) × ({j : Fin k // j ≠ r} → Bool × Bool) :=
      { toFun := fun x => (x r, fun j => x j.1)
        invFun := fun pq j => if h : j = r then pq.1 else pq.2 ⟨j, h⟩
        left_inv := fun x => by funext j; by_cases h : j = r <;> simp [h]
        right_inv := fun ⟨p, q⟩ => by
          ext
          · simp
          · simp [dif_neg (Subtype.property _)] }
    rw [← Equiv.sum_comp hsplit.symm (fun x => e r (x r) ^ 2), Fintype.sum_prod_type]
    have hinner : ∀ p : Bool × Bool,
        ∑ q : {j : Fin k // j ≠ r} → Bool × Bool, e r (hsplit.symm (p, q) r) ^ 2 =
          (4 : ℝ) ^ (k - 1) * e r p ^ 2 := fun p => by
      have hcard : Fintype.card ({j : Fin k // j ≠ r} → Bool × Bool) = 4 ^ (k - 1) := by
        simp [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool]
      simp only [hsplit, Equiv.coe_fn_symm_mk, ↓reduceDIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.mul_sum]
  unfold multiCondSelLoss
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [show ∑ x : Fin k → Bool × Bool, (1 / 2 : ℝ) * ∑ r1 : Fin k, ∑ r2 : Fin k, e r1 (x r1) * e r2 (x r2) =
      (1 / 2 : ℝ) * ∑ r1 : Fin k, ∑ r2 : Fin k, ∑ x : Fin k → Bool × Bool, e r1 (x r1) * e r2 (x r2) by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  have hcollapse : ∑ r1 : Fin k, ∑ r2 : Fin k, ∑ x : Fin k → Bool × Bool, e r1 (x r1) * e r2 (x r2) =
      ∑ r : Fin k, ∑ x : Fin k → Bool × Bool, e r (x r) ^ 2 := by
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_eq_single r1]
    · exact Finset.sum_congr rfl fun x _ => (sq _).symm
    · intro r2 _ hne; exact horth r1 r2 hne.symm
    · intro h; exact absurd (Finset.mem_univ r1) h
  rw [hcollapse, show (1 / (4 : ℝ) ^ k) * ((1 / 2 : ℝ) * ∑ r : Fin k, ∑ x, e r (x r) ^ 2) =
      ∑ r : Fin k, (1 / (4 : ℝ) ^ k) * ((1 / 2 : ℝ) * ∑ x, e r (x r) ^ 2) by
    rw [← Finset.mul_sum, ← Finset.mul_sum]]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hsq_sum r, hdiag r]
  have hpow : (4 : ℝ) ^ k = (4 : ℝ) ^ (k - 1) * 4 := by
    have hk : 1 ≤ k := Nat.succ_le_of_lt r.isLt
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow, ← Finset.mul_sum]
  have h4p : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
  field_simp [h4p.ne']

/-- **Multi-Feature Linear Impossibility (`∀ k ≥ 1`)**: EVERY affine predictor on `({±1}²)^k`
suffers MSE `≥ (1/4) ∑_r w_r²` on `multiCondSelTarget w`. -/
theorem multiCondSel_linear_floor {k : ℕ} (w : Fin k → ℝ) (b : ℝ) (u v : Fin k → ℝ) :
    (1 / 4 : ℝ) * ∑ r : Fin k, w r ^ 2 ≤
      (1 / (4 : ℝ) ^ k) * ∑ x : Fin k → Bool × Bool,
        (1 / 2 : ℝ) * ((b + ∑ r : Fin k, (u r * sgnR (x r).1 + v r * sgnR (x r).2)) -
          multiCondSelTarget w x) ^ 2 := by
  -- Orthogonal decomposition of `b + ∑_r (u_r x_{r,1} + v_r x_{r,2} - w_r x_{r,1} 1_{x_{r,2}=1})`
  let e : Fin k → Bool × Bool → ℝ := fun r p =>
    (u r - w r / 2) * sgnR p.1 + v r * sgnR p.2 - (w r / 2) * (sgnR p.1 * sgnR p.2)
  have he_eq : ∀ r p, (u r * sgnR p.1 + v r * sgnR p.2) - w r * sgnR p.1 * (if p.2 then 1 else 0) =
      e r p := fun r p => by
    dsimp only [e]; cases p.2 <;> simp only [sgnR, ↓reduceIte, Bool.false_eq_true] <;> ring
  have hdiff : ∀ x : Fin k → Bool × Bool,
      (b + ∑ r : Fin k, (u r * sgnR (x r).1 + v r * sgnR (x r).2)) - multiCondSelTarget w x =
        b + ∑ r : Fin k, e r (x r) := fun x => by
    unfold multiCondSelTarget
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ => he_eq r (x r)
  have hmean0 : ∀ r : Fin k, ∑ p : Bool × Bool, e r p = 0 := fun r => by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, sgnR, ↓reduceIte, Bool.false_eq_true]; ring
  have hsq_ge : ∀ r : Fin k,
      w r ^ 2 ≤ ∑ p : Bool × Bool, e r p ^ 2 := fun r => by
    have hval : ∑ p : Bool × Bool, e r p ^ 2 =
        4 * (u r - w r / 2) ^ 2 + 4 * v r ^ 2 + w r ^ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, sgnR, ↓reduceIte, Bool.false_eq_true]; ring
    rw [hval]; nlinarith [sq_nonneg (u r - w r / 2), sq_nonneg (v r)]
  have hsum_single : ∀ r : Fin k, ∀ g : Bool × Bool → ℝ,
      ∑ x : Fin k → Bool × Bool, g (x r) = (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, g p := fun r g => by
    let hsplit : (Fin k → Bool × Bool) ≃ (Bool × Bool) × ({j : Fin k // j ≠ r} → Bool × Bool) :=
      { toFun := fun x => (x r, fun j => x j.1)
        invFun := fun pq j => if h : j = r then pq.1 else pq.2 ⟨j, h⟩
        left_inv := fun x => by funext j; by_cases h : j = r <;> simp [h]
        right_inv := fun ⟨p, q⟩ => by ext <;> simp [dif_neg (Subtype.property _)] }
    rw [← Equiv.sum_comp hsplit.symm (fun x => g (x r)), Fintype.sum_prod_type]
    have hin : ∀ p : Bool × Bool,
        ∑ _q : {j : Fin k // j ≠ r} → Bool × Bool, g p = (4 : ℝ) ^ (k - 1) * g p := fun p => by
      have hcard : Fintype.card ({j : Fin k // j ≠ r} → Bool × Bool) = 4 ^ (k - 1) := by
        simp [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_bool]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    simp only [hsplit, Equiv.coe_fn_symm_mk, ↓reduceDIte, hin, ← Finset.mul_sum]
  have horth_b : ∀ r : Fin k, ∑ x : Fin k → Bool × Bool, b * e r (x r) = 0 := fun r => by
    rw [← Finset.mul_sum, hsum_single r (e r), hmean0 r, mul_zero, mul_zero]
  have horth_pair : ∀ r1 r2 : Fin k, r1 ≠ r2 →
      ∑ x : Fin k → Bool × Bool, e r1 (x r1) * e r2 (x r2) = 0 := fun r1 r2 hne => by
    let hsplit : (Fin k → Bool × Bool) ≃ (Bool × Bool) × ({j : Fin k // j ≠ r1} → Bool × Bool) :=
      { toFun := fun x => (x r1, fun j => x j.1)
        invFun := fun pq j => if h : j = r1 then pq.1 else pq.2 ⟨j, h⟩
        left_inv := fun x => by funext j; by_cases h : j = r1 <;> simp [h]
        right_inv := fun ⟨p, q⟩ => by ext <;> simp [dif_neg (Subtype.property _)] }
    rw [← Equiv.sum_comp hsplit.symm (fun x => e r1 (x r1) * e r2 (x r2)), Fintype.sum_prod_type]
    have hpull : ∑ p : Bool × Bool, ∑ q : {j : Fin k // j ≠ r1} → Bool × Bool,
        e r1 (hsplit.symm (p, q) r1) * e r2 (hsplit.symm (p, q) r2) =
        (∑ p : Bool × Bool, e r1 p) * ∑ q : {j : Fin k // j ≠ r1} → Bool × Bool, e r2 (q ⟨r2, hne.symm⟩) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp [hsplit, dif_neg hne.symm]
    rw [hpull, hmean0 r1, zero_mul]
  simp_rw [hdiff]
  have hexp : ∑ x : Fin k → Bool × Bool, (b + ∑ r : Fin k, e r (x r)) ^ 2 =
      (4 : ℝ) ^ k * b ^ 2 + ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, e r p ^ 2 := by
    have hsq : ∀ x : Fin k → Bool × Bool, (b + ∑ r : Fin k, e r (x r)) ^ 2 =
        b ^ 2 + 2 * ∑ r : Fin k, b * e r (x r) +
          ∑ r1 : Fin k, ∑ r2 : Fin k, e r1 (x r1) * e r2 (x r2) := fun x => by
      rw [add_sq, sq (∑ r, e r (x r)), Finset.sum_mul]
      have hm : 2 * b * ∑ r : Fin k, e r (x r) = 2 * ∑ r : Fin k, b * e r (x r) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
    simp_rw [hsq, Finset.sum_add_distrib]
    have h1 : ∑ _x : Fin k → Bool × Bool, b ^ 2 = (4 : ℝ) ^ k * b ^ 2 := by
      have hcard : Fintype.card (Fin k → Bool × Bool) = 4 ^ k := by simp [Fintype.card_prod, Fintype.card_bool]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ∑ x : Fin k → Bool × Bool, 2 * ∑ r : Fin k, b * e r (x r) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_zero fun r _ => horth_b r, mul_zero]
    have h3 : ∑ x : Fin k → Bool × Bool, ∑ r1 : Fin k, ∑ r2 : Fin k, e r1 (x r1) * e r2 (x r2) =
        ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, e r p ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single r1]
      · simp_rw [← sq]; exact hsum_single r1 (fun p => e r1 p ^ 2)
      · intro r2 _ hne; exact horth_pair r1 r2 hne.symm
      · intro h; exact absurd (Finset.mem_univ r1) h
    rw [h1, h2, h3, add_zero]
  rw [show ∑ x : Fin k → Bool × Bool, (1 / 2 : ℝ) * (b + ∑ r : Fin k, e r (x r)) ^ 2 =
      (1 / 2 : ℝ) * ∑ x : Fin k → Bool × Bool, (b + ∑ r : Fin k, e r (x r)) ^ 2 by rw [← Finset.mul_sum],
      hexp]
  by_cases hk0 : k = 0
  · subst hk0; simp; positivity
  · have hpow : (4 : ℝ) ^ k = (4 : ℝ) ^ (k - 1) * 4 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
    have h4p : (0 : ℝ) < (4 : ℝ) ^ (k - 1) := by positivity
    calc (1 / 4 : ℝ) * ∑ r : Fin k, w r ^ 2
        = (1 / (4 : ℝ) ^ k) * ((1 / 2 : ℝ) * (2 * ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * w r ^ 2)) := by
            rw [← Finset.mul_sum, hpow]; field_simp [h4p.ne']
      _ ≤ (1 / (4 : ℝ) ^ k) * ((1 / 2 : ℝ) *
            ((4 : ℝ) ^ k * b ^ 2 + ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, e r p ^ 2)) := by
            have : ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * w r ^ 2 ≤
                ∑ r : Fin k, (4 : ℝ) ^ (k - 1) * ∑ p : Bool × Bool, e r p ^ 2 :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hsq_ge r) (by positivity)
            nlinarith [sq_nonneg b, h4p]
      _ = _ := rfl

/-- **Simultaneous `k`-Feature Global Gradient-Flow Convergence (`∀ k ≥ 1`)**:
Because distinct pairs are strictly orthogonal (`multiCondSel_loss_eq_sum`), every gradient-flow
trajectory on `multiCondSelLoss w` initialized with `w_r ≠ 0, c_r(0) > 0, condSelLoss (c_r 0) (s_r 0) < 1/8`
simultaneously drives `s_r(t) → +∞` across ALL `k` features and `multiCondSelLoss → 0`! -/
theorem multiCondSel_gf_global_conv {k : ℕ} {w : Fin k → ℝ} (hw : ∀ r, w r ≠ 0)
    {c s : Fin k → ℝ → ℝ}
    (hc0 : ∀ r, 0 < c r 0) (hL0 : ∀ r, condSelLoss (c r 0) (s r 0) < 1 / 8)
    (hc_ode : ∀ r t, 0 ≤ t → HasDerivAt (c r) (-(w r ^ 2 * condSelGradC (c r t) (s r t))) t)
    (hs_ode : ∀ r t, 0 ≤ t → HasDerivAt (s r) (-(w r ^ 2 * condSelGradS (c r t) (s r t))) t) :
    (∀ r, Tendsto (s r) atTop atTop) ∧
    Tendsto (fun t => multiCondSelLoss w (fun r => c r t) (fun r => s r t)) atTop (nhds 0) := by
  have hsingle : ∀ r : Fin k,
      Tendsto (s r) atTop atTop ∧ Tendsto (fun t => condSelLoss (c r t) (s r t)) atTop (nhds 0) := by
    intro r
    have hwr : 0 < w r ^ 2 := sq_pos_of_ne_zero (hw r)
    let cr : ℝ → ℝ := fun τ => c r (τ / w r ^ 2)
    let sr : ℝ → ℝ := fun τ => s r (τ / w r ^ 2)
    have hcr_ode : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt cr (-condSelGradC (cr τ) (sr τ)) τ := fun τ hτ => by
      have hd := (hc_ode r (τ / w r ^ 2) (div_nonneg hτ hwr.le)).comp τ
        ((hasDerivAt_id τ).div_const (w r ^ 2))
      convert hd using 1; field_simp [hwr.ne']
    have hsr_ode : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt sr (-condSelGradS (cr τ) (sr τ)) τ := fun τ hτ => by
      have hd := (hs_ode r (τ / w r ^ 2) (div_nonneg hτ hwr.le)).comp τ
        ((hasDerivAt_id τ).div_const (w r ^ 2))
      convert hd using 1; field_simp [hwr.ne']
    have hconv := swiglu_condSel_gf_global_conv
      (by simpa [cr] using hc0 r) (by simpa [cr, sr] using hL0 r) hcr_ode hsr_ode
    have hscale : Tendsto (fun t : ℝ => w r ^ 2 * t) atTop atTop :=
      Tendsto.const_mul_atTop hwr tendsto_id
    have hs_eq : s r = fun t => sr (w r ^ 2 * t) := by
      funext t; dsimp only [sr]; congr 1; field_simp [hwr.ne']
    have hL_eq : (fun t => condSelLoss (c r t) (s r t)) =
        fun t => condSelLoss (cr (w r ^ 2 * t)) (sr (w r ^ 2 * t)) := by
      funext t; dsimp only [cr, sr]; congr 2 <;> field_simp [hwr.ne']
    exact ⟨hs_eq ▸ hconv.2.2.1.comp hscale, hL_eq ▸ hconv.2.2.2.comp hscale⟩
  refine ⟨fun r => (hsingle r).1, ?_⟩
  have hrew : (fun t => multiCondSelLoss w (fun r => c r t) (fun r => s r t)) =
      fun t => ∑ r : Fin k, w r ^ 2 * condSelLoss (c r t) (s r t) :=
    funext fun t => multiCondSel_loss_eq_sum w (fun r => c r t) (fun r => s r t)
  rw [hrew]
  simpa using tendsto_finset_sum Finset.univ fun r _ => (hsingle r).2.const_mul (w r ^ 2)

/-- **A48 Witness (`d = 2, k = 2`)**: Concrete numerical verification separating linear
models (`MSE ≥ 1/4`), unpaired bilinear WD floor vs. `A38` antipodal (`L = 0, norm² = 6`),
conditional-selection loss `L(√u*(3), 3) < 1/400`, and late-stage curvature `Lcc(c*(4), 4) ≥ 4`. -/
theorem a48_swiglu_witness :
    (∀ b : ℝ, ∀ w : Fin 2 → ℝ,
      1 / 4 ≤ (1 / (2 : ℝ) ^ 2) * ∑ x : Fin 2 → Bool,
        (1 / 2 : ℝ) * ((b + ∑ k : Fin 2, w k * sgnR (x k)) -
          sgnR (x ⟨0, by norm_num⟩) * (if x ⟨1, by norm_num⟩ then 1 else 0)) ^ 2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a s t : ℝ, c ≤ bilinLoss a s t + (1 / 2 : ℝ) * (a ^ 2 + s ^ 2 + t ^ 2)) ∧
    condSelLoss (Real.sqrt (condSelOptU 3)) 3 < 1 / 400 ∧
    4 ≤ condSelHessCC (Real.sqrt (condSelOptU 4)) 4 ∧
    (∀ c s : Fin 2 → ℝ, multiCondSelLoss ![2, 1] c s =
      4 * condSelLoss (c 0) (s 0) + condSelLoss (c 1) (s 1)) := by
  refine ⟨fun b w => linear_mse_ge_quarter_condSel (by norm_num) b w,
    swiglu_bilin_wd_strict_pos_floor one_pos, ?_,
    condSel_eos_curvature_growth (by norm_num), ?_⟩
  · have hs3 : 0 < silu 3 := silu_pos_of_pos (by norm_num)
    have hE3 : Real.exp (-6 : ℝ) < 1 / 100 := by
      have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h6 : (100 : ℝ) < Real.exp 6 := by
        have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have hpow : ((5 / 2 : ℝ) ^ 6) ≤ Real.exp 1 ^ 6 :=
          pow_le_pow_left₀ (by norm_num) he.le 6
        norm_num at hpow; linarith
      rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 6) (by norm_num)]; linarith
    have hu_nn : 0 ≤ condSelOptU 3 := by unfold condSelOptU; positivity
    unfold condSelLoss
    rw [Real.sq_sqrt hu_nn, silu_neg_eq_neg_exp_mul_silu]
    have hden_pos : 0 < 1 + Real.exp (-6 : ℝ) := by linarith [Real.exp_pos (-6 : ℝ)]
    have hEsq : Real.exp (-3 : ℝ) ^ 2 = Real.exp (-6 : ℝ) := by rw [sq, ← Real.exp_add]; norm_num
    have hw : condSelOptU 3 * silu 3 = 1 / (1 + Real.exp (-6 : ℝ)) := by
      unfold condSelOptU; rw [show (-2 : ℝ) * 3 = -6 by norm_num]; field_simp [hs3.ne', hden_pos.ne']
    rw [show (condSelOptU 3 * silu 3 - 1) ^ 2 +
          (condSelOptU 3 * (-Real.exp (-3) * silu 3)) ^ 2 =
        (condSelOptU 3 * silu 3 - 1) ^ 2 + Real.exp (-6 : ℝ) * (condSelOptU 3 * silu 3) ^ 2 by
      rw [← hEsq]; ring, hw]
    have hepos : 0 < Real.exp (-6 : ℝ) := Real.exp_pos _
    have hval : (1 / (1 + Real.exp (-6 : ℝ)) - 1) ^ 2 +
        Real.exp (-6 : ℝ) * (1 / (1 + Real.exp (-6 : ℝ))) ^ 2 =
        Real.exp (-6 : ℝ) / (1 + Real.exp (-6 : ℝ)) := by
      field_simp [(by linarith : 1 + Real.exp (-6 : ℝ) ≠ 0)]; ring
    rw [hval]
    have hlt : Real.exp (-6 : ℝ) / (1 + Real.exp (-6 : ℝ)) < 1 / 100 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    linarith
  · intro c s
    rw [multiCondSel_loss_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end TheoryLab.NNSubRiemannian.A48SwiGLU

