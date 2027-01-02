import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D60MultiLayerMatrixAttnMLPGD

/-!
# D61 (`D-2` | Multi-Layer Upgrade of `D60`):
# Arbitrary-Depth `L ≥ 1` Full-Matrix `(W_Q, W_K, W_V, W_M)` Residual Attention + MLP:
# Exact `4 L d²` Backprop, `2 L` `C01` Conservation Laws, Depth-Independent `1/√L` `μ`-PL &
# Smoothness, Zero-Init Global Linear Discrete-GD Convergence & Multi-Zero Dead-Value Trap

Directly closes the #1 open gap left by `D60MultiLayerMatrixAttnMLPGD` in `FRAMEWORK.md` **`D-2`**
(*"open: multi-layer `L ≥ 2` coupled full-matrix discrete GD trajectories"*):

1. **Full-Matrix `L`-Layer Residual Attention + MLP (`resMatBlock`, `resMatNet`, `resMatNetLoss`)**:
   - Uses `D60.qkAttnWeight` and `D60.matBlock` directly with arbitrary branch scale `γ : ℝ`:
     `resMatBlock γ WQ WK WV WM x i = x i + γ • D60.matBlock WQ WK WV WM x i`.
   - `resMatNet_balanced_exact` & `resMatNetLoss_balanced_eq`: exact `tanh` reduction on ALL even
     `T = 2 K ≥ 2`, ALL `d`, ALL `L : ℕ`, ALL balanced `±1` sign vectors `s`.

2. **Exact `4 L d²` Backprop Gradients & `2 L` Matrix Conservation Laws**:
   - `hasDerivAt_resMatNetLoss_dir`: exact directional derivative `HasDerivAt` of `resMatNetLoss`
     along ANY `4 L d²`-parameter perturbation `dst : ResMatState L d`, yielding all `4 L d²`
     entrywise partial derivatives (`hasDerivAt_resMatNetLoss_all_grads`).
   - `resMatLayer_both_imbalances_const_Icc`: for EVERY layer `ℓ : Fin L`, BOTH `d × d` imbalances
     `WQ_ℓ WQ_ℓᵀ - WK_ℓ WK_ℓᵀ` and `(I + WM_ℓ)ᵀ(I + WM_ℓ) - WV_ℓ WV_ℓᵀ` are conserved along GF.

3. **Sharp Multi-Zero Dead-Value Saddle (`D60` Contrast) & Dead-Attention Trap**:
   - `d60_matNet_multi_zero_WV_trap`: on `D60`'s **no-skip** `matNet L` (`L ≥ 2`), ANY two layers
     with `WV_{ℓ₁} = WV_{ℓ₂} = 0` freeze ALL `4 L d²` parameters forever (`L_t = ½ ‖y*‖₂²`,
     `tokenVar = 0`, ALL `η : ℝ`).
   - `resMatGD_dead_attention_trap`: on residual `resMatNet`, if `∀ ℓ, WV_ℓ = 0 ∧ β_ℓ = 0`,
     ALL `4 L d²` parameters freeze forever (`L_t = ½ ‖v - y*‖₂²`).

4. **Depth-`L`-Independent `1/√L` `μ`-PL, `L_sm`-Smoothness & Unconditional Zero-Init `L`-Layer
   Full-Matrix Discrete-GD Global Linear Convergence (`resMatGD_zero_init_global_linear_conv`)**:
   - With `γ = 1 / √L` and `st0.WV = 0, st0.WM = 0, β_ℓ(0) ≥ β_min > 0`, constructs explicit
     constants `r, μ, L_sm, δ₀ > 0` **completely independent of `(L, d, K)`** such that on
     `InResBall st0 r` (`‖WV_ℓ‖_F, ‖WM_ℓ‖_F, ‖WQ_ℓ - WQ₀_ℓ‖_F, ‖WK_ℓ - WK₀_ℓ‖_F ≤ r / √L`):
     * `resMatNetLoss_pl_on_ball`: `‖∇L(st)‖_F² ≥ 2 μ L(st)` (depth-`L`-independent `μ`!),
     * `resMatGrad_lipschitz_on_ball`: `‖∇L(st₁) - ∇L(st₂)‖_F ≤ L_sm ‖st₁ - st₂‖_F`,
     * For ALL `‖y* - v‖₂ ≤ δ₀` (incl. cross-axis `y* - v ⊥ v`!) and ALL `0 < η ≤ min (1/L_sm) (1/μ)`,
       full `4 L d²`-parameter discrete GD stays in `InResBall st0 r` forever, contracts at
       `L_t ≤ (1 - η μ)^t L_0 → 0`, and drives `tokenVar(h_t) → ‖y*‖₂²`!

5. **Concrete `L = 2` (`32`-param) & `L = 3` (`48`-param) Witness (`d61_multilayer_res_attn_mlp_witness`)**:
   - `d = 2, K = 2` (`T = 4`), `v = ![1, 0]`, `WQ₀ ℓ = WK₀ ℓ = I₂`, `WV₀ ℓ = WM₀ ℓ = 0`,
     cross-axis `y* = ![1, δ₀ / 2]`: both `L = 2` and `L = 3` converge linearly to `L = 0` with
     `tokenVar → 1 + (δ₀ / 2)² > 1`, contrasted with both dead saddles (`L = 1/2` forever).
-/

open scoped BigOperators Matrix
open Filter Topology Set
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D60MultiLayerMatrixAttnMLP

namespace TheoryLab.NNSubRiemannian.D61MultiLayerResidualAttnMLP

/-! ### 1. Basic Vector / Matrix Frobenius Norms & Hyperbolic Helpers -/

def vecNormSq {d : ℕ} (u : Fin d → ℝ) : ℝ := dotProduct u u

noncomputable def vecNorm {d : ℕ} (u : Fin d → ℝ) : ℝ := Real.sqrt (vecNormSq u)

def matFrobSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2

noncomputable def matFrob {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (matFrobSq M)

def outerMat {d : ℕ} (a b : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => a i * b j

lemma vecNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNormSq u := by
  unfold vecNormSq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma vecNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

lemma vecNorm_sq {d : ℕ} (u : Fin d → ℝ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

lemma vecNorm_zero {d : ℕ} : vecNorm (0 : Fin d → ℝ) = 0 := by
  simp [vecNorm, vecNormSq, dotProduct]

lemma vecNorm_pos_of_ne_zero {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < vecNorm u := by
  apply Real.sqrt_pos.mpr
  have ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  have hle : u i * u i ≤ vecNormSq u :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  linarith [mul_self_pos.mpr hi]

lemma vecNorm_eq_zero_of_sq_zero {d : ℕ} {u : Fin d → ℝ} (h : vecNormSq u = 0) : u = 0 := by
  funext i
  have hle : u i * u i ≤ vecNormSq u :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  have h0 : u i * u i = 0 := le_antisymm (hle.trans_eq h) (mul_self_nonneg (u i))
  exact mul_self_eq_zero.mp h0

lemma abs_dotProduct_le {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ vecNorm u * vecNorm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    simpa [dotProduct, vecNormSq, sq] using h
  have hsq : |dotProduct u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]; exact hcs
  nlinarith [abs_nonneg (dotProduct u v), mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)]

lemma vecNorm_add_le {d : ℕ} (u v : Fin d → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hexp : vecNormSq (u + v) = vecNormSq u + 2 * dotProduct u v + vecNormSq v := by
    simp only [vecNormSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdp : dotProduct u v ≤ vecNorm u * vecNorm v := (le_abs_self _).trans (abs_dotProduct_le u v)
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, hexp, add_sq, vecNorm_sq, vecNorm_sq]; linarith
  nlinarith [vecNorm_nonneg (u + v), vecNorm_nonneg u, vecNorm_nonneg v]

lemma vecNorm_neg {d : ℕ} (u : Fin d → ℝ) : vecNorm (-u) = vecNorm u := by
  unfold vecNorm vecNormSq dotProduct; congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp

lemma vecNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) : vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  rw [sub_eq_add_neg]; exact (vecNorm_add_le u (-v)).trans_eq (by rw [vecNorm_neg])

lemma vecNorm_sub_comm {d : ℕ} (u v : Fin d → ℝ) : vecNorm (u - v) = vecNorm (v - u) := by
  rw [show u - v = -(v - u) by abel, vecNorm_neg]

lemma vecNorm_ge_sub {d : ℕ} (u v : Fin d → ℝ) : vecNorm u - vecNorm (u - v) ≤ vecNorm v := by
  have := vecNorm_add_le (u - v) v
  rw [sub_add_cancel] at this; linarith

lemma vecNorm_smul {d : ℕ} (c : ℝ) (u : Fin d → ℝ) : vecNorm (c • u) = |c| * vecNorm u := by
  have hsq : vecNormSq (c • u) = c ^ 2 * vecNormSq u := by
    simp only [vecNormSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold vecNorm; rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma matFrobSq_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matFrobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma matFrob_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matFrob M := Real.sqrt_nonneg _

lemma matFrob_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : matFrob M ^ 2 = matFrobSq M :=
  Real.sq_sqrt (matFrobSq_nonneg M)

lemma matFrob_zero {d : ℕ} : matFrob (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [matFrob, matFrobSq]

lemma matFrob_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : matFrob Mᵀ = matFrob M := by
  unfold matFrob matFrobSq; congr 1
  rw [Finset.sum_comm]; rfl

lemma matFrob_smul {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    matFrob (c • M) = |c| * matFrob M := by
  have hsq : matFrobSq (c • M) = c ^ 2 * matFrobSq M := by
    simp only [matFrobSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold matFrob; rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma matFrob_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matFrob (A + B) ≤ matFrob A + matFrob B := by
  have hinner : ∀ i : Fin d,
      ∑ j : Fin d, A i j * B i j ≤
        Real.sqrt (∑ j : Fin d, (A i j) ^ 2) * Real.sqrt (∑ j : Fin d, (B i j) ^ 2) := fun i =>
    (le_abs_self _).trans (by simpa [dotProduct, vecNorm, vecNormSq, sq] using abs_dotProduct_le (A i) (B i))
  have hcs : ∑ i : Fin d, ∑ j : Fin d, A i j * B i j ≤ matFrob A * matFrob B := by
    calc ∑ i : Fin d, ∑ j : Fin d, A i j * B i j
        ≤ ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
            Real.sqrt (∑ j : Fin d, (B i j) ^ 2) := Finset.sum_le_sum fun i _ => hinner i
      _ ≤ matFrob A * matFrob B := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun i => Real.sqrt (∑ j : Fin d, (A i j) ^ 2))
            (fun i => Real.sqrt (∑ j : Fin d, (B i j) ^ 2))
          have hA : ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) ^ 2 = matFrobSq A :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hB : ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (B i j) ^ 2) ^ 2 = matFrobSq B :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [hA, hB] at h
          have hnn : 0 ≤ ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
              Real.sqrt (∑ j : Fin d, (B i j) ^ 2) :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hsq : (∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
              Real.sqrt (∑ j : Fin d, (B i j) ^ 2)) ^ 2 ≤ (matFrob A * matFrob B) ^ 2 := by
            rw [mul_pow, matFrob_sq, matFrob_sq]; exact h
          nlinarith [mul_nonneg (matFrob_nonneg A) (matFrob_nonneg B)]
  have hexp : matFrobSq (A + B) =
      matFrobSq A + 2 * (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) + matFrobSq B := by
    simp only [matFrobSq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq : matFrob (A + B) ^ 2 ≤ (matFrob A + matFrob B) ^ 2 := by
    rw [matFrob_sq, hexp, add_sq, matFrob_sq, matFrob_sq]; linarith
  nlinarith [matFrob_nonneg (A + B), matFrob_nonneg A, matFrob_nonneg B]

lemma matFrob_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : matFrob (-M) = matFrob M := by
  unfold matFrob matFrobSq; congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp

lemma matFrob_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matFrob (A - B) ≤ matFrob A + matFrob B := by
  rw [sub_eq_add_neg]; exact (matFrob_add_le A (-B)).trans_eq (by rw [matFrob_neg])

lemma matFrobSq_outer {d : ℕ} (a b : Fin d → ℝ) :
    matFrobSq (outerMat a b) = vecNormSq a * vecNormSq b := by
  unfold matFrobSq outerMat vecNormSq dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.of_apply]; ring

lemma matFrob_outer {d : ℕ} (a b : Fin d → ℝ) :
    matFrob (outerMat a b) = vecNorm a * vecNorm b := by
  unfold matFrob vecNorm
  rw [matFrobSq_outer, Real.sqrt_mul (vecNormSq_nonneg a)]

lemma vecNorm_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    vecNorm (M.mulVec u) ≤ matFrob M * vecNorm u := by
  have hrow : ∀ i : Fin d, (M.mulVec u i) * (M.mulVec u i) ≤
      (∑ j : Fin d, (M i j) ^ 2) * vecNormSq u := fun i => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) u
    simpa [Matrix.mulVec, dotProduct, vecNormSq, sq] using h
  have hsq : vecNormSq (M.mulVec u) ≤ matFrobSq M * vecNormSq u := by
    calc vecNormSq (M.mulVec u)
        = ∑ i : Fin d, (M.mulVec u i) * (M.mulVec u i) := rfl
      _ ≤ ∑ i : Fin d, (∑ j : Fin d, (M i j) ^ 2) * vecNormSq u := Finset.sum_le_sum fun i _ => hrow i
      _ = matFrobSq M * vecNormSq u := by rw [← Finset.sum_mul]; rfl
  have hsq' : vecNorm (M.mulVec u) ^ 2 ≤ (matFrob M * vecNorm u) ^ 2 := by
    rw [vecNorm_sq, mul_pow, matFrob_sq, vecNorm_sq]; exact hsq
  nlinarith [vecNorm_nonneg (M.mulVec u), mul_nonneg (matFrob_nonneg M) (vecNorm_nonneg u)]

lemma vecNorm_one_add_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    vecNorm ((1 + M).mulVec u) ≤ (1 + matFrob M) * vecNorm u := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  linarith [vecNorm_add_le u (M.mulVec u), vecNorm_mulVec_le M u]

lemma vecNorm_one_add_mulVec_ge {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    (1 - matFrob M) * vecNorm u ≤ vecNorm ((1 + M).mulVec u) := by
  have h1 : vecNorm u ≤ vecNorm ((1 + M).mulVec u) + vecNorm (M.mulVec u) := by
    have : u = (1 + M).mulVec u - M.mulVec u := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]; abel
    conv_lhs => rw [this]
    exact vecNorm_sub_le _ _
  linarith [vecNorm_mulVec_le M u]

private lemma hasDerivAt_tanh_d61 (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x) ^ 2)⁻¹ x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have heq : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  convert h using 1
  field_simp [hc]; linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma one_sub_tanh_sq_eq (x : ℝ) :
    1 - Real.tanh x ^ 2 = ((Real.cosh x) ^ 2)⁻¹ := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq x]

private lemma one_le_cosh_d61 (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

private lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_abs (Real.sinh x)]

private lemma one_sub_tanh_sq_nonneg (x : ℝ) : 0 ≤ 1 - Real.tanh x ^ 2 := by
  rw [one_sub_tanh_sq_eq]; positivity

private lemma one_sub_tanh_sq_le_one (x : ℝ) : 1 - Real.tanh x ^ 2 ≤ 1 := by
  linarith [sq_nonneg (Real.tanh x)]

private lemma tanh_mono_d61 : Monotone Real.tanh :=
  monotone_of_deriv_nonneg (fun x => (hasDerivAt_tanh_d61 x).differentiableAt) fun x => by
    rw [(hasDerivAt_tanh_d61 x).deriv]; positivity

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma abs_tanh_sub_le (a b : ℝ) : |Real.tanh a - Real.tanh b| ≤ |a - b| := by
  have hle : ∀ x y : ℝ, x ≤ y → Real.tanh y - Real.tanh x ≤ y - x := fun x y hxy => by
    have hdiff : ∀ z : ℝ, HasDerivAt (fun t => t - Real.tanh t) (1 - (Real.cosh z ^ 2)⁻¹) z :=
      fun z => (hasDerivAt_id z).sub (hasDerivAt_tanh_d61 z)
    have hmono : Monotone (fun t => t - Real.tanh t) :=
      monotone_of_deriv_nonneg (fun z => (hdiff z).differentiableAt) fun z => by
        rw [(hdiff z).deriv, ← one_sub_tanh_sq_eq]; linarith [sq_nonneg (Real.tanh z)]
    have := hmono hxy; linarith
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (tanh_mono_d61 h)), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hle a b h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (tanh_mono_d61 h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hle b a h

private lemma abs_sechSq_sub_le (a b : ℝ) :
    |(1 - Real.tanh a ^ 2) - (1 - Real.tanh b ^ 2)| ≤ 2 * |a - b| := by
  have hrew : (1 - Real.tanh a ^ 2) - (1 - Real.tanh b ^ 2) =
      -(Real.tanh a + Real.tanh b) * (Real.tanh a - Real.tanh b) := by ring
  rw [hrew, abs_mul, abs_neg]
  have hsum : |Real.tanh a + Real.tanh b| ≤ 2 := by
    calc |Real.tanh a + Real.tanh b|
        ≤ |Real.tanh a| + |Real.tanh b| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (abs_tanh_le_one a) (abs_tanh_le_one b)
      _ = 2 := by norm_num
  exact mul_le_mul hsum (abs_tanh_sub_le a b) (abs_nonneg _) (by norm_num)

private lemma exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  rw [Real.exp_neg] at h1
  have hp : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have h2 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
    calc (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)
        ≤ (Real.exp (1 / 4 : ℝ))⁻¹ * Real.exp (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
  linarith

private lemma one_add_inv_four_L_pow_le {L k : ℕ} (hL : 0 < L) (hk : k ≤ L) :
    (1 + 1 / (4 * (L : ℝ))) ^ k ≤ 2 := by
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : 1 + 1 / (4 * (L : ℝ)) ≤ Real.exp (1 / (4 * (L : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (4 * (L : ℝ)))]
  calc (1 + 1 / (4 * (L : ℝ))) ^ k
      ≤ Real.exp (1 / (4 * (L : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp ((k : ℝ) / (4 * (L : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (1 / 4 : ℝ) := by
        apply Real.exp_le_exp.mpr
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
        linarith
    _ ≤ 2 := exp_quarter_le_two

/-! ### 2. Full-Matrix `L`-Layer Residual Attention + MLP & Exact Balanced Reduction -/

/-- All `4 L d²` parameters of an `L`-layer full-matrix Transformer. -/
@[ext]
structure ResMatState (L d : ℕ) where
  WQ : Fin L → Matrix (Fin d) (Fin d) ℝ
  WK : Fin L → Matrix (Fin d) (Fin d) ℝ
  WV : Fin L → Matrix (Fin d) (Fin d) ℝ
  WM : Fin L → Matrix (Fin d) (Fin d) ℝ

instance {L d : ℕ} : Add (ResMatState L d) where
  add a b := ⟨fun ℓ => a.WQ ℓ + b.WQ ℓ, fun ℓ => a.WK ℓ + b.WK ℓ,
              fun ℓ => a.WV ℓ + b.WV ℓ, fun ℓ => a.WM ℓ + b.WM ℓ⟩

instance {L d : ℕ} : Sub (ResMatState L d) where
  sub a b := ⟨fun ℓ => a.WQ ℓ - b.WQ ℓ, fun ℓ => a.WK ℓ - b.WK ℓ,
              fun ℓ => a.WV ℓ - b.WV ℓ, fun ℓ => a.WM ℓ - b.WM ℓ⟩

instance {L d : ℕ} : SMul ℝ (ResMatState L d) where
  smul c a := ⟨fun ℓ => c • a.WQ ℓ, fun ℓ => c • a.WK ℓ,
               fun ℓ => c • a.WV ℓ, fun ℓ => c • a.WM ℓ⟩

@[simp] lemma ResMatState.add_WQ {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a + b).WQ ℓ = a.WQ ℓ + b.WQ ℓ := rfl
@[simp] lemma ResMatState.add_WK {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a + b).WK ℓ = a.WK ℓ + b.WK ℓ := rfl
@[simp] lemma ResMatState.add_WV {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a + b).WV ℓ = a.WV ℓ + b.WV ℓ := rfl
@[simp] lemma ResMatState.add_WM {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a + b).WM ℓ = a.WM ℓ + b.WM ℓ := rfl
@[simp] lemma ResMatState.sub_WQ {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a - b).WQ ℓ = a.WQ ℓ - b.WQ ℓ := rfl
@[simp] lemma ResMatState.sub_WK {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a - b).WK ℓ = a.WK ℓ - b.WK ℓ := rfl
@[simp] lemma ResMatState.sub_WV {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a - b).WV ℓ = a.WV ℓ - b.WV ℓ := rfl
@[simp] lemma ResMatState.sub_WM {L d : ℕ} (a b : ResMatState L d) (ℓ : Fin L) :
    (a - b).WM ℓ = a.WM ℓ - b.WM ℓ := rfl
@[simp] lemma ResMatState.smul_WQ {L d : ℕ} (c : ℝ) (a : ResMatState L d) (ℓ : Fin L) :
    (c • a).WQ ℓ = c • a.WQ ℓ := rfl
@[simp] lemma ResMatState.smul_WK {L d : ℕ} (c : ℝ) (a : ResMatState L d) (ℓ : Fin L) :
    (c • a).WK ℓ = c • a.WK ℓ := rfl
@[simp] lemma ResMatState.smul_WV {L d : ℕ} (c : ℝ) (a : ResMatState L d) (ℓ : Fin L) :
    (c • a).WV ℓ = c • a.WV ℓ := rfl
@[simp] lemma ResMatState.smul_WM {L d : ℕ} (c : ℝ) (a : ResMatState L d) (ℓ : Fin L) :
    (c • a).WM ℓ = c • a.WM ℓ := rfl

@[simp] lemma ResMatState.zero_smul_add {L d : ℕ} (a b : ResMatState L d) :
    a + (0 : ℝ) • b = a := by
  ext ℓ i j <;> simp

private lemma transpose_one_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (1 + M)ᵀ = 1 + Mᵀ := by
  rw [Matrix.transpose_add, Matrix.transpose_one]

/-- Drop the top layer of an `(L + 1)`-layer state. -/
def ResMatState.init {L d : ℕ} (st : ResMatState (L + 1) d) : ResMatState L d :=
  ⟨fun ℓ => st.WQ ℓ.castSucc, fun ℓ => st.WK ℓ.castSucc,
   fun ℓ => st.WV ℓ.castSucc, fun ℓ => st.WM ℓ.castSucc⟩

/-- Euclidean Frobenius inner product on `ResMatState L d`. -/
def matInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

def resLayerNormSq {L d : ℕ} (st : ResMatState L d) (ℓ : Fin L) : ℝ :=
  matFrobSq (st.WQ ℓ) + matFrobSq (st.WK ℓ) + matFrobSq (st.WV ℓ) + matFrobSq (st.WM ℓ)

noncomputable def resLayerNorm {L d : ℕ} (st : ResMatState L d) (ℓ : Fin L) : ℝ :=
  Real.sqrt (resLayerNormSq st ℓ)

def resStateNormSq {L d : ℕ} (st : ResMatState L d) : ℝ :=
  ∑ ℓ : Fin L, resLayerNormSq st ℓ

noncomputable def resStateNorm {L d : ℕ} (st : ResMatState L d) : ℝ :=
  Real.sqrt (resStateNormSq st)

def resStateInner {L d : ℕ} (a b : ResMatState L d) : ℝ :=
  ∑ ℓ : Fin L, (matInner (a.WQ ℓ) (b.WQ ℓ) + matInner (a.WK ℓ) (b.WK ℓ) +
    matInner (a.WV ℓ) (b.WV ℓ) + matInner (a.WM ℓ) (b.WM ℓ))

lemma resStateInner_self {L d : ℕ} (a : ResMatState L d) :
    resStateInner a a = resStateNormSq a := by
  unfold resStateInner resStateNormSq resLayerNormSq matInner matFrobSq
  exact Finset.sum_congr rfl fun _ _ => by simp only [sq]

lemma resStateNormSq_nonneg {L d : ℕ} (a : ResMatState L d) : 0 ≤ resStateNormSq a :=
  Finset.sum_nonneg fun ℓ _ => by
    unfold resLayerNormSq
    linarith [matFrobSq_nonneg (a.WQ ℓ), matFrobSq_nonneg (a.WK ℓ),
              matFrobSq_nonneg (a.WV ℓ), matFrobSq_nonneg (a.WM ℓ)]

lemma resStateNorm_nonneg {L d : ℕ} (a : ResMatState L d) : 0 ≤ resStateNorm a :=
  Real.sqrt_nonneg _

lemma resStateNorm_sq {L d : ℕ} (a : ResMatState L d) :
    resStateNorm a ^ 2 = resStateNormSq a :=
  Real.sq_sqrt (resStateNormSq_nonneg a)

lemma resLayerNorm_nonneg {L d : ℕ} (a : ResMatState L d) (ℓ : Fin L) :
    0 ≤ resLayerNorm a ℓ := Real.sqrt_nonneg _

lemma resLayerNorm_sq {L d : ℕ} (a : ResMatState L d) (ℓ : Fin L) :
    resLayerNorm a ℓ ^ 2 = resLayerNormSq a ℓ :=
  Real.sq_sqrt (by
    unfold resLayerNormSq
    linarith [matFrobSq_nonneg (a.WQ ℓ), matFrobSq_nonneg (a.WK ℓ),
              matFrobSq_nonneg (a.WV ℓ), matFrobSq_nonneg (a.WM ℓ)])

lemma resLayerNorm_le_stateNorm {L d : ℕ} (a : ResMatState L d) (ℓ : Fin L) :
    resLayerNorm a ℓ ≤ resStateNorm a := by
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => by
    unfold resLayerNormSq
    linarith [matFrobSq_nonneg (a.WQ j), matFrobSq_nonneg (a.WK j),
              matFrobSq_nonneg (a.WV j), matFrobSq_nonneg (a.WM j)]) (Finset.mem_univ ℓ)

lemma matFrob_le_layerNorm {L d : ℕ} (a : ResMatState L d) (ℓ : Fin L) :
    matFrob (a.WQ ℓ) ≤ resLayerNorm a ℓ ∧
    matFrob (a.WK ℓ) ≤ resLayerNorm a ℓ ∧
    matFrob (a.WV ℓ) ≤ resLayerNorm a ℓ ∧
    matFrob (a.WM ℓ) ≤ resLayerNorm a ℓ := by
  have h1 := matFrobSq_nonneg (a.WQ ℓ)
  have h2 := matFrobSq_nonneg (a.WK ℓ)
  have h3 := matFrobSq_nonneg (a.WV ℓ)
  have h4 := matFrobSq_nonneg (a.WM ℓ)
  exact ⟨Real.sqrt_le_sqrt (by unfold resLayerNormSq; linarith),
         Real.sqrt_le_sqrt (by unfold resLayerNormSq; linarith),
         Real.sqrt_le_sqrt (by unfold resLayerNormSq; linarith),
         Real.sqrt_le_sqrt (by unfold resLayerNormSq; linarith)⟩

lemma sum_layerNorm_div_sqrt_le {L d : ℕ} (hL : 0 < L) (a : ResMatState L d) :
    (1 / Real.sqrt (L : ℝ)) * ∑ ℓ : Fin L, resLayerNorm a ℓ ≤ resStateNorm a := by
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun _ => (1 : ℝ)) (fun ℓ => resLayerNorm a ℓ)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, resLayerNorm_sq] at hcs
  have hsq : ((1 / Real.sqrt (L : ℝ)) * ∑ ℓ : Fin L, resLayerNorm a ℓ) ^ 2 ≤
      resStateNorm a ^ 2 := by
    rw [mul_pow, one_div_pow, Real.sq_sqrt hLp.le, resStateNorm_sq]
    unfold resStateNormSq
    calc 1 / (L : ℝ) * (∑ ℓ : Fin L, resLayerNorm a ℓ) ^ 2
        = (L : ℝ)⁻¹ * (∑ ℓ : Fin L, resLayerNorm a ℓ) ^ 2 := by ring
      _ ≤ (L : ℝ)⁻¹ * ((L : ℝ) * ∑ ℓ : Fin L, resLayerNormSq a ℓ) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ∑ ℓ : Fin L, resLayerNormSq a ℓ := by field_simp [hLp.ne']
  have hnn : 0 ≤ (1 / Real.sqrt (L : ℝ)) * ∑ ℓ : Fin L, resLayerNorm a ℓ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => resLayerNorm_nonneg a ℓ)
  nlinarith [resStateNorm_nonneg a]

lemma abs_matInner_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |matInner A B| ≤ matFrob A * matFrob B := by
  have hrow : ∀ i : Fin d, |∑ j : Fin d, A i j * B i j| ≤
      Real.sqrt (∑ j : Fin d, (A i j) ^ 2) * Real.sqrt (∑ j : Fin d, (B i j) ^ 2) :=
    fun i => by simpa [dotProduct, vecNorm, vecNormSq, sq] using abs_dotProduct_le (A i) (B i)
  have h1 : |matInner A B| ≤
      ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
        Real.sqrt (∑ j : Fin d, (B i j) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hrow i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (∑ j : Fin d, (A i j) ^ 2))
    (fun i => Real.sqrt (∑ j : Fin d, (B i j) ^ 2))
  have hA : ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) ^ 2 = matFrobSq A :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (B i j) ^ 2) ^ 2 = matFrobSq B :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hA, hB] at hcs
  have hnn : 0 ≤ ∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
      Real.sqrt (∑ j : Fin d, (B i j) ^ 2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∑ i : Fin d, Real.sqrt (∑ j : Fin d, (A i j) ^ 2) *
      Real.sqrt (∑ j : Fin d, (B i j) ^ 2)) ^ 2 ≤ (matFrob A * matFrob B) ^ 2 := by
    rw [mul_pow, matFrob_sq, matFrob_sq]; exact hcs
  exact h1.trans (by nlinarith [mul_nonneg (matFrob_nonneg A) (matFrob_nonneg B)])

lemma abs_resStateInner_le {L d : ℕ} (a b : ResMatState L d) :
    |resStateInner a b| ≤ resStateNorm a * resStateNorm b := by
  have hterm : ∀ ℓ : Fin L,
      |matInner (a.WQ ℓ) (b.WQ ℓ) + matInner (a.WK ℓ) (b.WK ℓ) +
        matInner (a.WV ℓ) (b.WV ℓ) + matInner (a.WM ℓ) (b.WM ℓ)| ≤
      resLayerNorm a ℓ * resLayerNorm b ℓ := fun ℓ => by
    have ht : |matInner (a.WQ ℓ) (b.WQ ℓ) + matInner (a.WK ℓ) (b.WK ℓ) +
        matInner (a.WV ℓ) (b.WV ℓ) + matInner (a.WM ℓ) (b.WM ℓ)| ≤
        matFrob (a.WQ ℓ) * matFrob (b.WQ ℓ) + matFrob (a.WK ℓ) * matFrob (b.WK ℓ) +
        matFrob (a.WV ℓ) * matFrob (b.WV ℓ) + matFrob (a.WM ℓ) * matFrob (b.WM ℓ) := by
      calc _ ≤ |matInner (a.WQ ℓ) (b.WQ ℓ) + matInner (a.WK ℓ) (b.WK ℓ) +
              matInner (a.WV ℓ) (b.WV ℓ)| + |matInner (a.WM ℓ) (b.WM ℓ)| := abs_add_le _ _
        _ ≤ (|matInner (a.WQ ℓ) (b.WQ ℓ) + matInner (a.WK ℓ) (b.WK ℓ)| +
              |matInner (a.WV ℓ) (b.WV ℓ)|) + |matInner (a.WM ℓ) (b.WM ℓ)| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ ((|matInner (a.WQ ℓ) (b.WQ ℓ)| + |matInner (a.WK ℓ) (b.WK ℓ)|) +
              |matInner (a.WV ℓ) (b.WV ℓ)|) + |matInner (a.WM ℓ) (b.WM ℓ)| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ _ := by
            linarith [abs_matInner_le (a.WQ ℓ) (b.WQ ℓ), abs_matInner_le (a.WK ℓ) (b.WK ℓ),
                      abs_matInner_le (a.WV ℓ) (b.WV ℓ), abs_matInner_le (a.WM ℓ) (b.WM ℓ)]
    let fa : Fin 4 → ℝ := ![matFrob (a.WQ ℓ), matFrob (a.WK ℓ), matFrob (a.WV ℓ), matFrob (a.WM ℓ)]
    let fb : Fin 4 → ℝ := ![matFrob (b.WQ ℓ), matFrob (b.WK ℓ), matFrob (b.WV ℓ), matFrob (b.WM ℓ)]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) fa fb
    have hfa : ∑ i : Fin 4, fa i ^ 2 = resLayerNormSq a ℓ := by
      simp [Fin.sum_univ_four, fa, matFrob_sq, resLayerNormSq]
    have hfb : ∑ i : Fin 4, fb i ^ 2 = resLayerNormSq b ℓ := by
      simp [Fin.sum_univ_four, fb, matFrob_sq, resLayerNormSq]
    have hfab : ∑ i : Fin 4, fa i * fb i =
        matFrob (a.WQ ℓ) * matFrob (b.WQ ℓ) + matFrob (a.WK ℓ) * matFrob (b.WK ℓ) +
        matFrob (a.WV ℓ) * matFrob (b.WV ℓ) + matFrob (a.WM ℓ) * matFrob (b.WM ℓ) := by
      simp [Fin.sum_univ_four, fa, fb]
    rw [hfa, hfb, hfab] at h4
    have hnn : 0 ≤ matFrob (a.WQ ℓ) * matFrob (b.WQ ℓ) + matFrob (a.WK ℓ) * matFrob (b.WK ℓ) +
        matFrob (a.WV ℓ) * matFrob (b.WV ℓ) + matFrob (a.WM ℓ) * matFrob (b.WM ℓ) := by
      linarith [mul_nonneg (matFrob_nonneg (a.WQ ℓ)) (matFrob_nonneg (b.WQ ℓ)),
                mul_nonneg (matFrob_nonneg (a.WK ℓ)) (matFrob_nonneg (b.WK ℓ)),
                mul_nonneg (matFrob_nonneg (a.WV ℓ)) (matFrob_nonneg (b.WV ℓ)),
                mul_nonneg (matFrob_nonneg (a.WM ℓ)) (matFrob_nonneg (b.WM ℓ))]
    have hsq : (matFrob (a.WQ ℓ) * matFrob (b.WQ ℓ) + matFrob (a.WK ℓ) * matFrob (b.WK ℓ) +
        matFrob (a.WV ℓ) * matFrob (b.WV ℓ) + matFrob (a.WM ℓ) * matFrob (b.WM ℓ)) ^ 2 ≤
        (resLayerNorm a ℓ * resLayerNorm b ℓ) ^ 2 := by
      rw [mul_pow, resLayerNorm_sq, resLayerNorm_sq]; exact h4
    exact ht.trans (by nlinarith [mul_nonneg (resLayerNorm_nonneg a ℓ) (resLayerNorm_nonneg b ℓ)])
  have h1 : |resStateInner a b| ≤ ∑ ℓ : Fin L, resLayerNorm a ℓ * resLayerNorm b ℓ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => hterm ℓ)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ℓ => resLayerNorm a ℓ) (fun ℓ => resLayerNorm b ℓ)
  simp only [resLayerNorm_sq] at hcs
  have hnn : 0 ≤ ∑ ℓ : Fin L, resLayerNorm a ℓ * resLayerNorm b ℓ :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (resLayerNorm_nonneg a ℓ) (resLayerNorm_nonneg b ℓ)
  have hsq : (∑ ℓ : Fin L, resLayerNorm a ℓ * resLayerNorm b ℓ) ^ 2 ≤
      (resStateNorm a * resStateNorm b) ^ 2 := by
    rw [mul_pow, resStateNorm_sq, resStateNorm_sq]; exact hcs
  exact h1.trans (by nlinarith [mul_nonneg (resStateNorm_nonneg a) (resStateNorm_nonneg b)])

/-- Residual full-matrix Attention + MLP block with branch scaling `γ`:
`h_i = x_i + γ • (I + WM) ∑_j qkAttnWeight(WQ, WK, x)_{i j} • (WV x_j)`. -/
noncomputable def resMatBlock {T d : ℕ} (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (x : Fin T → Fin d → ℝ) (i : Fin T) : Fin d → ℝ :=
  x i + γ • matBlock WQ WK WV WM x i

/-- Arbitrary-depth `L`-layer residual full-matrix Transformer. -/
noncomputable def resMatNet {T d : ℕ} (γ : ℝ) : (L : ℕ) →
    ResMatState L d → (Fin T → Fin d → ℝ) → (Fin T → Fin d → ℝ)
  | 0, _, x => x
  | L + 1, st, x =>
    resMatBlock γ (st.WQ ⟨L, Nat.lt_succ_self L⟩) (st.WK ⟨L, Nat.lt_succ_self L⟩)
      (st.WV ⟨L, Nat.lt_succ_self L⟩) (st.WM ⟨L, Nat.lt_succ_self L⟩)
      (resMatNet γ L st.init x)

/-- Exact single-layer representative update on balanced `±1` tokens. -/
noncomputable def resStepVec {d : ℕ} (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  u + γ • (Real.tanh (dotProduct (WQ.mulVec u) (WK.mulVec u)) •
    (1 + WM).mulVec (WV.mulVec u))

/-- Exact `L`-layer representative vector `u_L ∈ ℝ^d` on balanced `±1` tokens. -/
noncomputable def resMatRepVec {d : ℕ} (γ : ℝ) : (L : ℕ) →
    ResMatState L d → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, v => v
  | L + 1, st, v =>
    resStepVec γ (st.WQ ⟨L, Nat.lt_succ_self L⟩) (st.WK ⟨L, Nat.lt_succ_self L⟩)
      (st.WV ⟨L, Nat.lt_succ_self L⟩) (st.WM ⟨L, Nat.lt_succ_self L⟩)
      (resMatRepVec γ L st.init v)

/-- Forward state at layer `k ≤ L`. -/
noncomputable def resSeq {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v : Fin d → ℝ) :
    (k : ℕ) → Fin d → ℝ
  | 0 => v
  | k + 1 =>
    if hk : k < L then
      resStepVec γ (st.WQ ⟨k, hk⟩) (st.WK ⟨k, hk⟩) (st.WV ⟨k, hk⟩) (st.WM ⟨k, hk⟩)
        (resSeq γ st v k)
    else resSeq γ st v k

lemma resSeq_eq_repVec {d : ℕ} (γ : ℝ) :
    ∀ (L : ℕ) (st : ResMatState L d) (v : Fin d → ℝ) (k : ℕ),
      (hk : k ≤ L) →
      resSeq γ st v k =
        match k, hk with
        | 0, _ => v
        | k + 1, hk =>
          resStepVec γ (st.WQ ⟨k, by omega⟩) (st.WK ⟨k, by omega⟩)
            (st.WV ⟨k, by omega⟩) (st.WM ⟨k, by omega⟩)
            (resSeq γ st v k) := fun L _ _ k hk => by
  cases k with
  | zero => rfl
  | succ k => simp [resSeq, show k < L by omega]

lemma resSeq_init_eq {L d : ℕ} (γ : ℝ) (st : ResMatState (L + 1) d) (v : Fin d → ℝ) :
    ∀ k : ℕ, k ≤ L → resSeq γ st.init v k = resSeq γ st v k := fun k hk => by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : k < L := by omega
    have h2 : k < L + 1 := by omega
    simp only [resSeq, h1, h2, ↓reduceDIte]
    rw [ih (by omega)]; rfl

lemma resSeq_top_eq_repVec {d : ℕ} (γ : ℝ) :
    ∀ (L : ℕ) (st : ResMatState L d) (v : Fin d → ℝ),
      resSeq γ st v L = resMatRepVec γ L st v := by
  intro L; induction L with
  | zero => intro _ _; rfl
  | succ L ih =>
    intro st v
    simp only [resSeq, Nat.lt_succ_self, ↓reduceDIte, resMatRepVec]
    rw [← resSeq_init_eq γ st v L le_rfl, ih st.init v]

/-- Exact balanced-`±1` block reduction. -/
theorem resMatBlock_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (i : Fin (2 * K)) :
    resMatBlock γ WQ WK WV WM (fun l => s l • v) i =
      s i • resStepVec γ WQ WK WV WM v := by
  unfold resMatBlock resStepVec
  rw [matBlock_balanced_exact hK hs WQ WK WV WM v i, smul_add, smul_comm]

/-- Exact arbitrary-depth `L`-layer symmetry preservation. -/
theorem resMatNet_balanced_exact {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) :
    ∀ (L : ℕ) (st : ResMatState L d) (v : Fin d → ℝ) (i : Fin (2 * K)),
      resMatNet γ L st (fun l => s l • v) i = s i • resMatRepVec γ L st v := by
  intro L; induction L with
  | zero => intro _ _ _; rfl
  | succ L ih =>
    intro st v i
    simp only [resMatNet, resMatRepVec]
    have hprev : resMatNet γ L st.init (fun l => s l • v) =
        fun l => s l • resMatRepVec γ L st.init v :=
      funext fun l => ih st.init v l
    rw [hprev]
    exact resMatBlock_balanced_exact hK hs γ _ _ _ _ _ i

/-- True multi-token MSE loss `(1 / (2 T)) ∑_i ‖h_i - s_i y*‖₂²` of the `L`-layer residual Transformer. -/
noncomputable def resMatNetLoss {K d : ℕ} (γ : ℝ) (L : ℕ)
    (s : Fin (2 * K) → ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ) : ℝ :=
  (1 / (2 * (2 * (K : ℝ)))) * ∑ i : Fin (2 * K),
    vecNormSq (resMatNet γ L st (fun l => s l • v) i - s i • ystar)

/-- Exact reduction of `resMatNetLoss` to `(1 / 2) ‖u_L - y*‖₂²` for ALL `L, d, K ≥ 1, γ`. -/
theorem resMatNetLoss_balanced_eq {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ) (L : ℕ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    resMatNetLoss γ L s st v ystar =
      (1 / 2 : ℝ) * vecNormSq (resMatRepVec γ L st v - ystar) := by
  unfold resMatNetLoss vecNormSq
  have hterm : ∀ i : Fin (2 * K),
      dotProduct (resMatNet γ L st (fun l => s l • v) i - s i • ystar)
        (resMatNet γ L st (fun l => s l • v) i - s i • ystar) =
      dotProduct (resMatRepVec γ L st v - ystar) (resMatRepVec γ L st v - ystar) := fun i => by
    rw [resMatNet_balanced_exact hK hs γ L st v i, ← smul_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs.mul_self i,
      one_mul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast; field_simp [hKne]

/-! ### 3. Exact `4 L d²` Backprop Gradients & `2 L` `C01` Conservation Laws -/

/-- Backward adjoint step of `resStepVec`. -/
noncomputable def resAdjStep {d : ℕ} (γ : ℝ)
    (WQ WK WV WM : Matrix (Fin d) (Fin d) ℝ) (u g_next : Fin d → ℝ) : Fin d → ℝ :=
  let q := WQ.mulVec u
  let k := WK.mulVec u
  let β := dotProduct q k
  let τ := Real.tanh β
  let w := (1 + WM).mulVec (WV.mulVec u)
  let c := (1 - τ ^ 2) * dotProduct g_next w
  g_next + (γ * τ) • WVᵀ.mulVec ((1 + WM)ᵀ.mulVec g_next) +
    (γ * c) • (WKᵀ.mulVec q + WQᵀ.mulVec k)

/-- Backward adjoint at distance `k` from top layer (`resAdjBack ... 0 = u_L - y*`). -/
noncomputable def resAdjBack {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    ℕ → Fin d → ℝ
  | 0 => resSeq γ st v L - ystar
  | k + 1 =>
    if hk : k < L then
      let ℓ : Fin L := ⟨L - 1 - k, by omega⟩
      resAdjStep γ (st.WQ ℓ) (st.WK ℓ) (st.WV ℓ) (st.WM ℓ)
        (resSeq γ st v ℓ.val) (resAdjBack γ st v ystar k)
    else resAdjBack γ st v ystar k

/-- Exact adjoint vector `g_m` at layer boundary `m ≤ L` (`g_L = u_L - y*`). -/
noncomputable def resAdj {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ) (m : ℕ) :
    Fin d → ℝ :=
  resAdjBack γ st v ystar (L - m)

lemma resAdj_top {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    resAdj γ st v ystar L = resSeq γ st v L - ystar := by
  simp [resAdj, resAdjBack]

lemma resAdj_step {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ)
    (ℓ : Fin L) :
    resAdj γ st v ystar ℓ.val =
      resAdjStep γ (st.WQ ℓ) (st.WK ℓ) (st.WV ℓ) (st.WM ℓ)
        (resSeq γ st v ℓ.val) (resAdj γ st v ystar (ℓ.val + 1)) := by
  unfold resAdj
  have h1 : L - ℓ.val = (L - (ℓ.val + 1)) + 1 := by omega
  have h2 : L - (ℓ.val + 1) < L := by omega
  rw [h1]; simp only [resAdjBack, h2, ↓reduceDIte]
  have hℓlt := ℓ.isLt
  have hval : L - 1 - (L - (ℓ.val + 1)) = ℓ.val := by omega
  have hidx : (⟨L - 1 - (L - (ℓ.val + 1)), by omega⟩ : Fin L) = ℓ := Fin.ext hval
  rw [hidx, hval]

/-- Exact full `4 L d²`-parameter backpropagated gradient of `resMatNetLoss`. -/
noncomputable def resMatGrad {L d : ℕ} (γ : ℝ) (st : ResMatState L d) (v ystar : Fin d → ℝ) :
    ResMatState L d :=
  let u := fun ℓ : Fin L => resSeq γ st v ℓ.val
  let g := fun ℓ : Fin L => resAdj γ st v ystar (ℓ.val + 1)
  let q := fun ℓ : Fin L => (st.WQ ℓ).mulVec (u ℓ)
  let k := fun ℓ : Fin L => (st.WK ℓ).mulVec (u ℓ)
  let τ := fun ℓ : Fin L => Real.tanh (dotProduct (q ℓ) (k ℓ))
  let w := fun ℓ : Fin L => (1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (u ℓ))
  let c := fun ℓ : Fin L => (1 - (τ ℓ) ^ 2) * dotProduct (g ℓ) (w ℓ)
  ⟨fun ℓ => (γ * c ℓ) • outerMat (k ℓ) (u ℓ),
   fun ℓ => (γ * c ℓ) • outerMat (q ℓ) (u ℓ),
   fun ℓ => (γ * τ ℓ) • outerMat ((1 + st.WM ℓ)ᵀ.mulVec (g ℓ)) (u ℓ),
   fun ℓ => (γ * τ ℓ) • outerMat (g ℓ) ((st.WV ℓ).mulVec (u ℓ))⟩

/-- Forward tangent step along perturbation `(dWQ, dWK, dWV, dWM, du)`. -/
noncomputable def resTangentStep {d : ℕ} (γ : ℝ)
    (WQ WK WV WM dWQ dWK dWV dWM : Matrix (Fin d) (Fin d) ℝ)
    (u du : Fin d → ℝ) : Fin d → ℝ :=
  let q := WQ.mulVec u
  let k := WK.mulVec u
  let τ := Real.tanh (dotProduct q k)
  let w := (1 + WM).mulVec (WV.mulVec u)
  let dq := dWQ.mulVec u + WQ.mulVec du
  let dk := dWK.mulVec u + WK.mulVec du
  let dβ := dotProduct dq k + dotProduct q dk
  let dw := dWM.mulVec (WV.mulVec u) + (1 + WM).mulVec (dWV.mulVec u + WV.mulVec du)
  du + γ • (((1 - τ ^ 2) * dβ) • w + τ • dw)

private lemma hasDerivAt_mulVec_lin {d : ℕ}
    (M dM : Matrix (Fin d) (Fin d) ℝ) (u du : Fin d → ℝ)
    {fu : ℝ → Fin d → ℝ} (hu0 : fu 0 = u)
    (hdu : ∀ i : Fin d, HasDerivAt (fun t => fu t i) (du i) 0) (i : Fin d) :
    HasDerivAt (fun t => (M + t • dM).mulVec (fu t) i) ((dM.mulVec u + M.mulVec du) i) 0 := by
  have hfun : (fun t => (M + t • dM).mulVec (fu t) i) =
      fun t => ∑ j : Fin d, (M i j + t * dM i j) * fu t j := by
    funext t; simp [Matrix.mulVec, dotProduct]
  rw [hfun]
  have hd : HasDerivAt (fun t => ∑ j : Fin d, (M i j + t * dM i j) * fu t j)
      (∑ j : Fin d, (dM i j * u j + M i j * du j)) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hM : HasDerivAt (fun t => M i j + t * dM i j) (dM i j) 0 := by
      convert (hasDerivAt_const 0 (M i j)).add ((hasDerivAt_id 0).mul_const (dM i j)) using 1; ring
    have hp := hM.mul (hdu j)
    rw [hu0] at hp
    convert hp using 1; ring
  convert hd using 1
  simp [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

private lemma matInner_outer {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    matInner (outerMat a b) M = dotProduct a (M.mulVec b) := by
  unfold matInner outerMat dotProduct
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dot_transpose_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    dotProduct a (M.mulVec b) = dotProduct (Mᵀ.mulVec a) b := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma dot_resTangentStep_eq {d : ℕ} (γ : ℝ)
    (WQ WK WV WM dWQ dWK dWV dWM : Matrix (Fin d) (Fin d) ℝ)
    (u du g_next : Fin d → ℝ) :
    let q := WQ.mulVec u
    let k := WK.mulVec u
    let τ := Real.tanh (dotProduct q k)
    let w := (1 + WM).mulVec (WV.mulVec u)
    let c := (1 - τ ^ 2) * dotProduct g_next w
    dotProduct g_next (resTangentStep γ WQ WK WV WM dWQ dWK dWV dWM u du) =
      dotProduct (resAdjStep γ WQ WK WV WM u g_next) du +
      (matInner ((γ * c) • outerMat k u) dWQ +
       matInner ((γ * c) • outerMat q u) dWK +
       matInner ((γ * τ) • outerMat ((1 + WM)ᵀ.mulVec g_next) u) dWV +
       matInner ((γ * τ) • outerMat g_next (WV.mulVec u)) dWM) := by
  intro q k τ w c
  have hsm : ∀ (α : ℝ) (A B : Matrix (Fin d) (Fin d) ℝ),
      matInner (α • A) B = α * matInner A B := fun α A B => by
    unfold matInner; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hsm, matInner_outer]
  have hq : dotProduct (dWQ.mulVec u) k = dotProduct k (dWQ.mulVec u) := dotProduct_comm _ _
  have hq2 : dotProduct (WQ.mulVec du) k = dotProduct (WQᵀ.mulVec k) du := by
    rw [dotProduct_comm, dot_transpose_mulVec]
  have hk2 : dotProduct q (WK.mulVec du) = dotProduct (WKᵀ.mulVec q) du :=
    dot_transpose_mulVec WK q du
  have hv2 : dotProduct g_next ((1 + WM).mulVec (dWV.mulVec u)) =
      dotProduct ((1 + WM)ᵀ.mulVec g_next) (dWV.mulVec u) :=
    dot_transpose_mulVec (1 + WM) g_next _
  have hv3 : dotProduct g_next ((1 + WM).mulVec (WV.mulVec du)) =
      dotProduct (WVᵀ.mulVec ((1 + WM)ᵀ.mulVec g_next)) du := by
    rw [dot_transpose_mulVec (1 + WM), dot_transpose_mulVec WV]
  unfold resTangentStep resAdjStep
  dsimp only [q, k, τ, w, c]
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Matrix.mulVec_add]
  rw [hq, hq2, hk2, hv2, hv3]
  ring

private lemma hasDerivAt_resStepVec_dir {d : ℕ} (γ : ℝ)
    (WQ WK WV WM dWQ dWK dWV dWM : Matrix (Fin d) (Fin d) ℝ)
    (u du : Fin d → ℝ) {fu : ℝ → Fin d → ℝ}
    (hu0 : fu 0 = u) (hdu : ∀ i, HasDerivAt (fun t => fu t i) (du i) 0) (i : Fin d) :
    HasDerivAt
      (fun t => resStepVec γ (WQ + t • dWQ) (WK + t • dWK) (WV + t • dWV) (WM + t • dWM) (fu t) i)
      (resTangentStep γ WQ WK WV WM dWQ dWK dWV dWM u du i) 0 := by
  have hq := hasDerivAt_mulVec_lin WQ dWQ u du hu0 hdu
  have hk := hasDerivAt_mulVec_lin WK dWK u du hu0 hdu
  have hvu := hasDerivAt_mulVec_lin WV dWV u du hu0 hdu
  have hv0 : (WV + (0 : ℝ) • dWV).mulVec (fu 0) = WV.mulVec u := by simp [hu0]
  have hw := hasDerivAt_mulVec_lin (1 + WM) dWM (WV.mulVec u)
    (dWV.mulVec u + WV.mulVec du) hv0 hvu
  have hβ : HasDerivAt
      (fun t => dotProduct ((WQ + t • dWQ).mulVec (fu t)) ((WK + t • dWK).mulVec (fu t)))
      (dotProduct (dWQ.mulVec u + WQ.mulVec du) (WK.mulVec u) +
       dotProduct (WQ.mulVec u) (dWK.mulVec u + WK.mulVec du)) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hq j).mul (hk j)
    simpa [dotProduct, hu0, Finset.sum_add_distrib] using h
  have hτ : HasDerivAt
      (fun t => Real.tanh (dotProduct ((WQ + t • dWQ).mulVec (fu t))
        ((WK + t • dWK).mulVec (fu t))))
      ((1 - Real.tanh (dotProduct (WQ.mulVec u) (WK.mulVec u)) ^ 2) *
        (dotProduct (dWQ.mulVec u + WQ.mulVec du) (WK.mulVec u) +
         dotProduct (WQ.mulVec u) (dWK.mulVec u + WK.mulVec du))) 0 := by
    have ht := (hasDerivAt_tanh_d61 _).comp 0 hβ
    simp only [zero_smul, add_zero, hu0] at ht
    rw [← one_sub_tanh_sq_eq] at ht; exact ht
  have hw_eq : (fun t => (1 + (WM + t • dWM)).mulVec ((WV + t • dWV).mulVec (fu t)) i) =
      fun t => ((1 + WM) + t • dWM).mulVec ((WV + t • dWV).mulVec (fu t)) i := by
    funext t; congr 1; ext a b; simp [add_assoc]
  have hwi : HasDerivAt
      (fun t => (1 + (WM + t • dWM)).mulVec ((WV + t • dWV).mulVec (fu t)) i)
      ((dWM.mulVec (WV.mulVec u) + (1 + WM).mulVec (dWV.mulVec u + WV.mulVec du)) i) 0 := by
    rw [hw_eq]; exact hw i
  have hprod := hτ.mul hwi
  simp only [zero_smul, add_zero, hu0] at hprod
  have hres := (hdu i).add (hprod.const_mul γ)
  convert hres using 1

/-- Exact general directional derivative (`HasDerivAt`) of `resMatNetLoss` along ANY
`4 L d²`-parameter perturbation `dst : ResMatState L d`. -/
theorem hasDerivAt_resMatNetLoss_dir {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st dst : ResMatState L d) (v ystar : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • dst) v ystar)
      (resStateInner (resMatGrad γ st v ystar) dst) 0 := by
  -- Forward tangent sequence `du k`.
  let du : ℕ → Fin d → ℝ := Nat.rec 0 fun k duk =>
    if hk : k < L then
      resTangentStep γ (st.WQ ⟨k, hk⟩) (st.WK ⟨k, hk⟩) (st.WV ⟨k, hk⟩) (st.WM ⟨k, hk⟩)
        (dst.WQ ⟨k, hk⟩) (dst.WK ⟨k, hk⟩) (dst.WV ⟨k, hk⟩) (dst.WM ⟨k, hk⟩)
        (resSeq γ st v k) duk
    else duk
  have hfwd : ∀ k : ℕ, ∀ i : Fin d,
      HasDerivAt (fun t : ℝ => resSeq γ (st + t • dst) v k i) (du k i) 0 := by
    intro k; induction k with
    | zero => intro i; simpa [resSeq, du] using hasDerivAt_const (0 : ℝ) (v i)
    | succ k ih =>
      intro i
      by_cases hk : k < L
      · simp only [resSeq, du, hk, ↓reduceDIte]
        exact hasDerivAt_resStepVec_dir γ _ _ _ _ _ _ _ _ (resSeq γ st v k) (du k)
          (by rw [ResMatState.zero_smul_add]) ih i
      · simp only [resSeq, du, hk, ↓reduceDIte]; exact ih i
  have hloss_eq : (fun t : ℝ => resMatNetLoss γ L s (st + t • dst) v ystar) =
      fun t => (1 / 2 : ℝ) * vecNormSq (resSeq γ (st + t • dst) v L - ystar) := by
    funext t; rw [resMatNetLoss_balanced_eq hK hs γ L, ← resSeq_top_eq_repVec]
  rw [hloss_eq]
  have hloss_d : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * vecNormSq (resSeq γ (st + t • dst) v L - ystar))
      (dotProduct (resSeq γ st v L - ystar) (du L)) 0 := by
    have hsq : HasDerivAt
        (fun t : ℝ => ∑ i : Fin d, (resSeq γ (st + t • dst) v L i - ystar i) *
          (resSeq γ (st + t • dst) v L i - ystar i))
        (∑ i : Fin d, (du L i * (resSeq γ st v L i - ystar i) +
          (resSeq γ st v L i - ystar i) * du L i)) 0 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((hfwd L i).sub_const (ystar i)).mul ((hfwd L i).sub_const (ystar i))
      simpa only [Pi.mul_apply, ResMatState.zero_smul_add] using h
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    have heq_f : (fun t : ℝ => (1 / 2 : ℝ) * vecNormSq (resSeq γ (st + t • dst) v L - ystar)) =
        fun t => (1 / 2 : ℝ) * ∑ i : Fin d, (resSeq γ (st + t • dst) v L i - ystar i) *
          (resSeq γ (st + t • dst) v L i - ystar i) := rfl
    rw [heq_f]
    convert hmul using 1
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Telescoping adjoint identity: `⟨g_k, du_k⟩ = ∑_{ℓ < k} ⟨grad_ℓ, dst_ℓ⟩`.
  have htel : ∀ k : ℕ, k ≤ L →
      dotProduct (resAdj γ st v ystar k) (du k) =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k),
          (matInner ((resMatGrad γ st v ystar).WQ ℓ) (dst.WQ ℓ) +
           matInner ((resMatGrad γ st v ystar).WK ℓ) (dst.WK ℓ) +
           matInner ((resMatGrad γ st v ystar).WV ℓ) (dst.WV ℓ) +
           matInner ((resMatGrad γ st v ystar).WM ℓ) (dst.WM ℓ)) := by
    intro k hk; induction k with
    | zero =>
      simp [du, dotProduct]
    | succ k ih =>
      have hkL : k < L := by omega
      let ℓ0 : Fin L := ⟨k, hkL⟩
      have hdu_s : du (k + 1) =
          resTangentStep γ (st.WQ ℓ0) (st.WK ℓ0) (st.WV ℓ0) (st.WM ℓ0)
            (dst.WQ ℓ0) (dst.WK ℓ0) (dst.WV ℓ0) (dst.WM ℓ0) (resSeq γ st v k) (du k) := by
        simp [du, hkL, ℓ0]
      rw [hdu_s, dot_resTangentStep_eq, ← resAdj_step γ st v ystar ℓ0, ih (by omega)]
      have hfilt : Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k + 1) =
          insert ℓ0 (Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k)) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ℓ0,
          Fin.ext_iff]; omega
      have hnm : ℓ0 ∉ Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k) := by simp [ℓ0]
      rw [hfilt, Finset.sum_insert hnm, add_comm]
      rfl
  convert hloss_d using 1
  rw [← resAdj_top γ st v ystar, htel L le_rfl]
  unfold resStateInner
  rw [show Finset.univ.filter (fun ℓ : Fin L => ℓ.val < L) = Finset.univ by
    ext ℓ; simp [ℓ.isLt]]

/-- Single-layer single-entry perturbation state for checking all `4 L d²` partial derivatives. -/
def singleStateEntry {L d : ℕ} (ℓ0 : Fin L) (slot : Fin 4) (a b : Fin d) : ResMatState L d :=
  let E := Matrix.single a b (1 : ℝ)
  ⟨fun ℓ => if ℓ = ℓ0 ∧ slot = 0 then E else 0,
   fun ℓ => if ℓ = ℓ0 ∧ slot = 1 then E else 0,
   fun ℓ => if ℓ = ℓ0 ∧ slot = 2 then E else 0,
   fun ℓ => if ℓ = ℓ0 ∧ slot = 3 then E else 0⟩

/-- **Exact Entrywise Backprop Verification for ALL `4 L d²` Parameters**:
Every entry `(a, b)` of `(WQ_ℓ, WK_ℓ, WV_ℓ, WM_ℓ)` across all layers `ℓ : Fin L` has exact
`HasDerivAt` equal to the corresponding entry of `resMatGrad`. -/
theorem hasDerivAt_resMatNetLoss_all_grads {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ : ℝ)
    (st : ResMatState L d) (v ystar : Fin d → ℝ) (ℓ0 : Fin L) (a b : Fin d) :
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 0 a b) v ystar)
      ((resMatGrad γ st v ystar).WQ ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 1 a b) v ystar)
      ((resMatGrad γ st v ystar).WK ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 2 a b) v ystar)
      ((resMatGrad γ st v ystar).WV ℓ0 a b) 0 ∧
    HasDerivAt (fun t : ℝ => resMatNetLoss γ L s (st + t • singleStateEntry ℓ0 3 a b) v ystar)
      ((resMatGrad γ st v ystar).WM ℓ0 a b) 0 := by
  have hsingle : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      matInner M (Matrix.single a b (1 : ℝ)) = M a b := fun M => by
    unfold matInner; rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro j _ hjb; simp [Matrix.single, hjb.symm]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hia.symm]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have h0 : matInner (0 : Matrix (Fin d) (Fin d) ℝ) 0 = 0 := by simp [matInner]
  have hz : ∀ M : Matrix (Fin d) (Fin d) ℝ, matInner M 0 = 0 := fun _ => by simp [matInner]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_resMatNetLoss_dir hK hs γ st (singleStateEntry ℓ0 0 a b) v ystar using 1
    unfold resStateInner singleStateEntry
    rw [Finset.sum_eq_single ℓ0]
    · simp [hsingle, hz]
    · intro ℓ _ hne; simp [hne, hz]
    · intro h; exact (h (Finset.mem_univ ℓ0)).elim
  · convert hasDerivAt_resMatNetLoss_dir hK hs γ st (singleStateEntry ℓ0 1 a b) v ystar using 1
    unfold resStateInner singleStateEntry
    rw [Finset.sum_eq_single ℓ0]
    · simp [hsingle, hz]
    · intro ℓ _ hne; simp [hne, hz]
    · intro h; exact (h (Finset.mem_univ ℓ0)).elim
  · convert hasDerivAt_resMatNetLoss_dir hK hs γ st (singleStateEntry ℓ0 2 a b) v ystar using 1
    unfold resStateInner singleStateEntry
    rw [Finset.sum_eq_single ℓ0]
    · simp [hsingle, hz]
    · intro ℓ _ hne; simp [hne, hz]
    · intro h; exact (h (Finset.mem_univ ℓ0)).elim
  · convert hasDerivAt_resMatNetLoss_dir hK hs γ st (singleStateEntry ℓ0 3 a b) v ystar using 1
    unfold resStateInner singleStateEntry
    rw [Finset.sum_eq_single ℓ0]
    · simp [hsingle, hz]
    · intro ℓ _ hne; simp [hne, hz]
    · intro h; exact (h (Finset.mem_univ ℓ0)).elim

/-- **All-Depth `2 L` Matrix `C01` Conservation Law**:
For EVERY layer `ℓ : Fin L` along continuous gradient flow of `resMatNetLoss` with ANY branch
scale `γ`, BOTH `WQ_ℓ WQ_ℓᵀ - WK_ℓ WK_ℓᵀ` and `(I + WM_ℓ)ᵀ(I + WM_ℓ) - WV_ℓ WV_ℓᵀ` are
identically conserved (reusing `D60.matLayer_both_imbalances_const_Icc`!). -/
theorem resMatLayer_both_imbalances_const_Icc {d : ℕ} (γ : ℝ)
    {WQ WK WV WM : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {c τ : ℝ → ℝ} {u g : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hWQ : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WQ s a b)
      (-(γ * c t * ((WK t).mulVec (u t)) a * u t b)) t)
    (hWK : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WK s a b)
      (-(γ * c t * ((WQ t).mulVec (u t)) a * u t b)) t)
    (hWM : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WM s a b)
      (-(γ * τ t * g t a * ((WV t).mulVec (u t)) b)) t)
    (hWV : ∀ t ∈ Set.Icc 0 T, ∀ a b, HasDerivAt (fun s => WV s a b)
      (-(γ * τ t * ((1 + WM t)ᵀ.mulVec (g t)) a * u t b)) t) :
    ∀ t ∈ Set.Icc 0 T,
      WQ t * (WQ t)ᵀ - WK t * (WK t)ᵀ = WQ 0 * (WQ 0)ᵀ - WK 0 * (WK 0)ᵀ ∧
      (1 + WM t)ᵀ * (1 + WM t) - WV t * (WV t)ᵀ =
        (1 + WM 0)ᵀ * (1 + WM 0) - WV 0 * (WV 0)ᵀ :=
  matLayer_both_imbalances_const_Icc (c := fun t => γ * c t) (τ := fun t => γ * τ t)
    hT hWQ hWK hWM hWV

/-! ### 4. Sharp Dead-Saddle Obstructions (`D60` No-Skip Multi-Zero vs Residual Dead-Attention) -/

/-- Exact full-matrix discrete GD step on all `4 L d²` parameters of `resMatNet`. -/
noncomputable def resMatGDStep {L d : ℕ} (γ η : ℝ) (v ystar : Fin d → ℝ)
    (st : ResMatState L d) : ResMatState L d :=
  st - η • resMatGrad γ st v ystar

/-- **`D60` No-Skip Multi-Zero-Value Dead Saddle (`L ≥ 2`)**:
On `D60`'s **non-residual** `matNet L`, if ANY two distinct layers `ℓ₁ < ℓ₂ < L` have
`WV ℓ₁ = 0` and `WV ℓ₂ = 0`, then:
1. `matRepVec L ... v = 0`, `matNetLoss L = ½ ‖y*‖₂²`, and `tokenVar = 0`,
2. Perturbing ANY single entry `(a, b)` of ANY of the `4 L` matrices leaves `matNetLoss L`
   identically constant (`= ½ ‖y*‖₂²`) for ALL `t : ℝ`, so ALL `4 L d²` partial derivatives
   vanish identically (`HasDerivAt ... 0 0`)! -/
theorem d60_matNet_multi_zero_WV_trap {K d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) :
    ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ)
      (v ystar : Fin d → ℝ) {ℓ₁ ℓ₂ : Fin L}
      (hne : ℓ₁ ≠ ℓ₂) (h1 : WV ℓ₁ = 0) (h2 : WV ℓ₂ = 0),
      matRepVec L WQ WK WV WM v = 0 ∧
      matNetLoss L s WQ WK WV WM v ystar = (1 / 2 : ℝ) * vecNormSq ystar ∧
      (∀ (ℓ0 : Fin L) (slot : Fin 4) (a b : Fin d),
        let p := singleStateEntry ℓ0 slot a b
        ∀ t : ℝ,
          matNetLoss L s (fun ℓ => WQ ℓ + t • p.WQ ℓ) (fun ℓ => WK ℓ + t • p.WK ℓ)
            (fun ℓ => WV ℓ + t • p.WV ℓ) (fun ℓ => WM ℓ + t • p.WM ℓ) v ystar =
          (1 / 2 : ℝ) * vecNormSq ystar) := by
  have hzero_of_one : ∀ (L : ℕ) (WQ WK WV WM : Fin L → Matrix (Fin d) (Fin d) ℝ)
      (v : Fin d → ℝ) (ℓ0 : Fin L), WV ℓ0 = 0 → matRepVec L WQ WK WV WM v = 0 := by
    intro L; induction L with
    | zero => intro _ _ _ _ _ ℓ0; exact Fin.elim0 ℓ0
    | succ L ih =>
      intro WQ WK WV WM v ℓ0 h0
      simp only [matRepVec]
      by_cases htop : ℓ0 = ⟨L, Nat.lt_succ_self L⟩
      · subst htop; simp [h0, Matrix.zero_mulVec]
      · have hlt : ℓ0.val < L := by
          have := ℓ0.isLt; have : ℓ0.val ≠ L := fun he => htop (Fin.ext he); omega
        have hp : matRepVec L (fun ℓ => WQ ℓ.castSucc) (fun ℓ => WK ℓ.castSucc)
            (fun ℓ => WV ℓ.castSucc) (fun ℓ => WM ℓ.castSucc) v = 0 :=
          ih _ _ _ _ v ⟨ℓ0.val, hlt⟩ (by simpa using h0)
        rw [hp]; simp [Matrix.mulVec_zero]
  intro L WQ WK WV WM v ystar ℓ₁ ℓ₂ hne h1 h2
  have hr0 := hzero_of_one L WQ WK WV WM v ℓ₁ h1
  refine ⟨hr0, ?_, fun ℓ0 slot a b t => ?_⟩
  · rw [matNetLoss_balanced_eq hK hs L, hr0]; simp [vecNormSq]
  · let p := singleStateEntry ℓ0 slot a b
    rw [matNetLoss_balanced_eq hK hs L]
    have hex : ∃ ℓ : Fin L, WV ℓ + t • p.WV ℓ = 0 := by
      by_cases h : ℓ0 = ℓ₁
      · refine ⟨ℓ₂, ?_⟩
        have hne2 : ℓ₂ ≠ ℓ0 := h ▸ hne.symm
        simp [p, singleStateEntry, hne2, h2]
      · refine ⟨ℓ₁, ?_⟩
        simp [p, singleStateEntry, Ne.symm h, h1]
    obtain ⟨ℓ, hℓ⟩ := hex
    rw [hzero_of_one L _ _ _ _ v ℓ hℓ]; simp [vecNormSq, dotProduct]

/-- **Residual Dead-Attention Saddle Trap (ALL `L ≥ 0, d, K ≥ 1, γ, η`)**:
If every layer starts with `WV_ℓ = 0` and zero attention logit `⟨WQ_ℓ v, WK_ℓ v⟩ = 0`, then ALL
`4 L d²` gradients vanish identically and discrete GD stays frozen forever at `L_t = ½ ‖v - y*‖₂²`. -/
theorem resMatGD_dead_attention_trap {K L d : ℕ} (hK : 0 < K)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s) (γ η : ℝ)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0)
    (hβ0 : ∀ ℓ : Fin L, dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v) = 0) :
    ∀ t : ℕ,
      (resMatGDStep γ η v ystar)^[t] st₀ = st₀ ∧
      resMatNetLoss γ L s st₀ v ystar = (1 / 2 : ℝ) * vecNormSq (v - ystar) := by
  have hseq : ∀ k : ℕ, resSeq γ st₀ v k = v := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases hk : k < L
      · simp only [resSeq, hk, ↓reduceDIte, ih, resStepVec, hV0 ⟨k, hk⟩, Matrix.zero_mulVec,
          Matrix.mulVec_zero, smul_zero, add_zero]
      · simp only [resSeq, hk, ↓reduceDIte, ih]
  have hgrad0 :
      ∀ ℓ : Fin L,
        (resMatGrad γ st₀ v ystar).WQ ℓ = 0 ∧
        (resMatGrad γ st₀ v ystar).WK ℓ = 0 ∧
        (resMatGrad γ st₀ v ystar).WV ℓ = 0 ∧
        (resMatGrad γ st₀ v ystar).WM ℓ = 0 := fun ℓ => by
    have ht0 : Real.tanh (dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v)) = 0 := by
      rw [hβ0 ℓ, Real.tanh_eq_sinh_div_cosh, Real.sinh_zero, zero_div]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a b; simp [resMatGrad, hseq ℓ.val, hV0 ℓ, Matrix.zero_mulVec]
    · ext a b; simp [resMatGrad, hseq ℓ.val, hV0 ℓ, Matrix.zero_mulVec]
    · ext a b; simp [resMatGrad, hseq ℓ.val, ht0]
    · ext a b; simp [resMatGrad, hseq ℓ.val, ht0]
  have hfix : resMatGDStep γ η v ystar st₀ = st₀ := by
    ext ℓ a b
    · simp [resMatGDStep, (hgrad0 ℓ).1]
    · simp [resMatGDStep, (hgrad0 ℓ).2.1]
    · simp [resMatGDStep, (hgrad0 ℓ).2.2.1]
    · simp [resMatGDStep, (hgrad0 ℓ).2.2.2]
  intro t
  have hiter : (resMatGDStep γ η v ystar)^[t] st₀ = st₀ := by
    induction t with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]
  refine ⟨hiter, ?_⟩
  rw [resMatNetLoss_balanced_eq hK hs γ L, ← resSeq_top_eq_repVec, hseq L]

/-! ### 5. Depth-`L`-Independent `1/√L` `μ`-PL, Smoothness & Zero-Init Global Linear Convergence -/

lemma resStateNorm_smul {L d : ℕ} (c : ℝ) (a : ResMatState L d) :
    resStateNorm (c • a) = |c| * resStateNorm a := by
  have hsq : resStateNormSq (c • a) = c ^ 2 * resStateNormSq a := by
    unfold resStateNormSq resLayerNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hm : ∀ M : Matrix (Fin d) (Fin d) ℝ, matFrobSq (c • M) = c ^ 2 * matFrobSq M := fun M => by
      simp only [matFrobSq, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [ResMatState.smul_WQ, ResMatState.smul_WK, ResMatState.smul_WV, ResMatState.smul_WM,
      hm]; ring
  unfold resStateNorm; rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma resStateNorm_neg {L d : ℕ} (a : ResMatState L d) :
    resStateNorm ((-1 : ℝ) • a) = resStateNorm a := by
  rw [resStateNorm_smul]; norm_num

lemma resStateNorm_add_le {L d : ℕ} (a b : ResMatState L d) :
    resStateNorm (a + b) ≤ resStateNorm a + resStateNorm b := by
  have hexp : resStateNormSq (a + b) =
      resStateNormSq a + 2 * resStateInner a b + resStateNormSq b := by
    unfold resStateNormSq resLayerNormSq resStateInner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hm : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
        matFrobSq (A + B) = matFrobSq A + 2 * matInner A B + matFrobSq B := fun A B => by
      simp only [matFrobSq, matInner, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [ResMatState.add_WQ, ResMatState.add_WK, ResMatState.add_WV, ResMatState.add_WM, hm]
    ring
  have hdp := (le_abs_self _).trans (abs_resStateInner_le a b)
  have hsq : resStateNorm (a + b) ^ 2 ≤ (resStateNorm a + resStateNorm b) ^ 2 := by
    rw [resStateNorm_sq, hexp, add_sq, resStateNorm_sq, resStateNorm_sq]; linarith
  nlinarith [resStateNorm_nonneg (a + b), resStateNorm_nonneg a, resStateNorm_nonneg b]

lemma resStateInner_sub_left {L d : ℕ} (a b c : ResMatState L d) :
    resStateInner (a - b) c = resStateInner a c - resStateInner b c := by
  unfold resStateInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hm : ∀ A B C : Matrix (Fin d) (Fin d) ℝ,
      matInner (A - B) C = matInner A C - matInner B C := fun A B C => by
    unfold matInner; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.sub_apply]; ring
  simp only [ResMatState.sub_WQ, ResMatState.sub_WK, ResMatState.sub_WV, ResMatState.sub_WM, hm]
  ring

lemma resStateInner_neg_right {L d : ℕ} (a b : ResMatState L d) :
    resStateInner a ((-1 : ℝ) • b) = -resStateInner a b := by
  unfold resStateInner; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hm : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      matInner A ((-1 : ℝ) • B) = -matInner A B := fun A B => by
    unfold matInner; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
  simp only [ResMatState.smul_WQ, ResMatState.smul_WK, ResMatState.smul_WV, ResMatState.smul_WM, hm]
  ring

/-- `1/√L`-scaled Frobenius ball around zero-init `(WQ₀, WK₀, 0, 0)`. -/
def InResBall {L d : ℕ} (st₀ : ResMatState L d) (r : ℝ) (st : ResMatState L d) : Prop :=
  ∀ ℓ : Fin L,
    matFrob (st.WQ ℓ - st₀.WQ ℓ) ≤ r / Real.sqrt (L : ℝ) ∧
    matFrob (st.WK ℓ - st₀.WK ℓ) ≤ r / Real.sqrt (L : ℝ) ∧
    matFrob (st.WV ℓ) ≤ r / Real.sqrt (L : ℝ) ∧
    matFrob (st.WM ℓ) ≤ r / Real.sqrt (L : ℝ)

lemma inResBall_self {L d : ℕ} (st₀ : ResMatState L d) {r : ℝ} (hr : 0 ≤ r)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0) (hM0 : ∀ ℓ : Fin L, st₀.WM ℓ = 0) :
    InResBall st₀ r st₀ := fun ℓ => by
  have hnn : 0 ≤ r / Real.sqrt (L : ℝ) := div_nonneg hr (Real.sqrt_nonneg _)
  simp [matFrob_zero, hV0 ℓ, hM0 ℓ, hnn]

lemma inResBall_convex {L d : ℕ} {st₀ st₁ st₂ : ResMatState L d} {r t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : InResBall st₀ r st₁) (h2 : InResBall st₀ r st₂) :
    InResBall st₀ r (st₁ + t • (st₂ - st₁)) := fun ℓ => by
  have hcomb : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      matFrob A ≤ r / Real.sqrt (L : ℝ) → matFrob B ≤ r / Real.sqrt (L : ℝ) →
      matFrob ((1 - t) • A + t • B) ≤ r / Real.sqrt (L : ℝ) := fun A B hA hB => by
    calc matFrob ((1 - t) • A + t • B)
        ≤ matFrob ((1 - t) • A) + matFrob (t • B) := matFrob_add_le _ _
      _ = (1 - t) * matFrob A + t * matFrob B := by
          rw [matFrob_smul, matFrob_smul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t) * (r / Real.sqrt (L : ℝ)) + t * (r / Real.sqrt (L : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by linarith))
            (mul_le_mul_of_nonneg_left hB ht0)
      _ = r / Real.sqrt (L : ℝ) := by ring
  have heq : ∀ X Y Z : Matrix (Fin d) (Fin d) ℝ,
      (X + t • (Y - X)) - Z = (1 - t) • (X - Z) + t • (Y - Z) := fun X Y Z => by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have heq0 : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      X + t • (Y - X) = (1 - t) • X + t • Y := fun X Y => by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ResMatState.add_WQ, ResMatState.smul_WQ, ResMatState.sub_WQ, heq]
    exact hcomb _ _ (h1 ℓ).1 (h2 ℓ).1
  · simp only [ResMatState.add_WK, ResMatState.smul_WK, ResMatState.sub_WK, heq]
    exact hcomb _ _ (h1 ℓ).2.1 (h2 ℓ).2.1
  · simp only [ResMatState.add_WV, ResMatState.smul_WV, ResMatState.sub_WV, heq0]
    exact hcomb _ _ (h1 ℓ).2.2.1 (h2 ℓ).2.2.1
  · simp only [ResMatState.add_WM, ResMatState.smul_WM, ResMatState.sub_WM, heq0]
    exact hcomb _ _ (h1 ℓ).2.2.2 (h2 ℓ).2.2.2

/-- Explicit `(L, d, K)`-independent constants for `1/√L`-scaled residual full-matrix GD. -/
noncomputable def d61U (nv : ℝ) : ℝ := 2 * nv
noncomputable def d61Q (M₀ : ℝ) : ℝ := M₀ + 1
noncomputable def d61Kappa (M₀ nv : ℝ) : ℝ := 5 / 4 + (5 / 2) * d61Q M₀ ^ 2 * d61U nv ^ 2
noncomputable def d61R (β_min M₀ nv : ℝ) : ℝ :=
  min (1 / 8) (min (β_min / (12 * d61Q M₀ ^ 2 * d61U nv ^ 2)) (1 / (4 * d61Kappa M₀ nv)))
noncomputable def d61Mu (β_min nv : ℝ) : ℝ :=
  (1 / 64) * Real.tanh (β_min / 2) ^ 2 * nv ^ 2
noncomputable def d61Call (M₀ nv : ℝ) : ℝ :=
  3 * d61U nv + 3 * d61Q M₀ ^ 2 * d61U nv ^ 3
noncomputable def d61Cu (M₀ nv : ℝ) : ℝ :=
  3 * d61Q M₀ * d61U nv ^ 3 + 3 * d61U nv
noncomputable def d61Lsm (M₀ nv : ℝ) : ℝ :=
  let U := d61U nv
  let Q := d61Q M₀
  let G := 2 * U
  let Bu := 2 * d61Cu M₀ nv
  let Cg1 := (20 * Q ^ 3 * U ^ 4 + 25 * Q ^ 2 * U ^ 2 + 5) * G
  let Cg2 := (20 * Q ^ 4 * U ^ 3 + 17 * Q ^ 2 * U) * Bu * G
  let Bg := 2 * (Bu + Cg1 + Cg2)
  let Cc := 2 * U * Bg + (10 * Q * U ^ 3 + 4 * U + 10 * Q ^ 2 * U ^ 2 * Bu + 3 * Bu) * G
  2 * ((5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G +
       2 * Bg * U + Cc * Q * U ^ 2 +
       3 * U * G * (U + Q * Bu) * U + 3 * U * G * Q * U * Bu)
noncomputable def d61Delta0 (β_min M₀ nv : ℝ) : ℝ :=
  min nv (d61R β_min M₀ nv * d61Mu β_min nv / (2 * d61Call M₀ nv))

lemma d61_consts_pos {β_min M₀ nv : ℝ} (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hnv : 0 < nv) :
    0 < d61U nv ∧ 1 ≤ d61Q M₀ ∧ 1 < d61Kappa M₀ nv ∧
    0 < d61R β_min M₀ nv ∧ d61R β_min M₀ nv ≤ 1 / 8 ∧
    d61R β_min M₀ nv * d61Kappa M₀ nv ≤ 1 / 4 ∧
    5 * d61R β_min M₀ nv * d61Q M₀ ^ 2 * d61U nv ^ 2 ≤ β_min / 2 ∧
    0 < d61Mu β_min nv ∧ 0 < d61Call M₀ nv ∧ 0 < d61Cu M₀ nv ∧
    0 < d61Lsm M₀ nv ∧ 0 < d61Delta0 β_min M₀ nv := by
  have hU : 0 < d61U nv := by unfold d61U; positivity
  have hQ : 1 ≤ d61Q M₀ := by unfold d61Q; linarith
  have hQpos : 0 < d61Q M₀ := by linarith
  have hK : 1 < d61Kappa M₀ nv := by unfold d61Kappa; nlinarith [sq_nonneg (d61Q M₀ * d61U nv)]
  have hKpos : 0 < d61Kappa M₀ nv := by linarith
  have hr : 0 < d61R β_min M₀ nv := by
    unfold d61R; refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
  have hr8 : d61R β_min M₀ nv ≤ 1 / 8 := min_le_left _ _
  have hrK : d61R β_min M₀ nv * d61Kappa M₀ nv ≤ 1 / 4 := by
    have h1 : d61R β_min M₀ nv ≤ 1 / (4 * d61Kappa M₀ nv) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc d61R β_min M₀ nv * d61Kappa M₀ nv
        ≤ (1 / (4 * d61Kappa M₀ nv)) * d61Kappa M₀ nv := mul_le_mul_of_nonneg_right h1 hKpos.le
      _ = 1 / 4 := by field_simp [hKpos.ne']
  have hrβ : 5 * d61R β_min M₀ nv * d61Q M₀ ^ 2 * d61U nv ^ 2 ≤ β_min / 2 := by
    have h1 : d61R β_min M₀ nv ≤ β_min / (12 * d61Q M₀ ^ 2 * d61U nv ^ 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < d61Q M₀ ^ 2 * d61U nv ^ 2 := by positivity
    calc 5 * d61R β_min M₀ nv * d61Q M₀ ^ 2 * d61U nv ^ 2
        = 5 * (d61R β_min M₀ nv * (d61Q M₀ ^ 2 * d61U nv ^ 2)) := by ring
      _ ≤ 5 * ((β_min / (12 * d61Q M₀ ^ 2 * d61U nv ^ 2)) * (d61Q M₀ ^ 2 * d61U nv ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hden.le) (by norm_num)
      _ = (5 / 12 : ℝ) * β_min := by field_simp [hQpos.ne', hU.ne']
      _ ≤ β_min / 2 := by linarith
  have htpos : 0 < Real.tanh (β_min / 2) := tanh_pos_of_pos (by linarith)
  have hμ : 0 < d61Mu β_min nv := by unfold d61Mu; positivity
  have hCall : 0 < d61Call M₀ nv := by unfold d61Call; positivity
  have hCu : 0 < d61Cu M₀ nv := by unfold d61Cu; positivity
  have hLsm : 0 < d61Lsm M₀ nv := by unfold d61Lsm; positivity
  have hδ : 0 < d61Delta0 β_min M₀ nv := lt_min hnv (by positivity)
  exact ⟨hU, hQ, hK, hr, hr8, hrK, hrβ, hμ, hCall, hCu, hLsm, hδ⟩

private lemma resBall_matrix_bounds {L d : ℕ} (hL : 0 < L)
    {st₀ st : ResMatState L d} {M₀ r : ℝ} (_hM : 0 ≤ M₀) (hr0 : 0 ≤ r) (hr8 : r ≤ 1 / 8)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hball : InResBall st₀ r st) (ℓ : Fin L) :
    matFrob (st.WQ ℓ) ≤ d61Q M₀ ∧
    matFrob (st.WK ℓ) ≤ d61Q M₀ ∧
    matFrob (st.WV ℓ) ≤ r / Real.sqrt (L : ℝ) ∧
    matFrob (st.WM ℓ) ≤ r ∧
    1 + matFrob (st.WM ℓ) ≤ 5 / 4 ∧
    7 / 8 ≤ 1 - matFrob (st.WM ℓ) := by
  have hsqL1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa using Real.sqrt_le_sqrt this
  have hdiv_le : r / Real.sqrt (L : ℝ) ≤ r := div_le_self hr0 hsqL1
  have hMle : matFrob (st.WM ℓ) ≤ r := (hball ℓ).2.2.2.trans hdiv_le
  have hQle : matFrob (st.WQ ℓ) ≤ d61Q M₀ := by
    have htri : matFrob (st.WQ ℓ) ≤ matFrob (st.WQ ℓ - st₀.WQ ℓ) + matFrob (st₀.WQ ℓ) := by
      have : st.WQ ℓ = (st.WQ ℓ - st₀.WQ ℓ) + st₀.WQ ℓ := by abel
      conv_lhs => rw [this]
      exact matFrob_add_le _ _
    unfold d61Q; linarith [(hball ℓ).1.trans hdiv_le, hQ0 ℓ]
  have hKle : matFrob (st.WK ℓ) ≤ d61Q M₀ := by
    have htri : matFrob (st.WK ℓ) ≤ matFrob (st.WK ℓ - st₀.WK ℓ) + matFrob (st₀.WK ℓ) := by
      have : st.WK ℓ = (st.WK ℓ - st₀.WK ℓ) + st₀.WK ℓ := by abel
      conv_lhs => rw [this]
      exact matFrob_add_le _ _
    unfold d61Q; linarith [(hball ℓ).2.1.trans hdiv_le, hK0 ℓ]
  exact ⟨hQle, hKle, (hball ℓ).2.2.1, hMle, by linarith, by linarith⟩

private lemma resBall_fwd_bounds {L d : ℕ} (hL : 0 < L)
    {st₀ st : ResMatState L d} {v : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let nv := vecNorm v
    let U := d61U nv
    let Q := d61Q M₀
    let r := d61R β_min M₀ nv
    (∀ k : ℕ, k ≤ L → vecNorm (resSeq γ st v k) ≤ U ∧ nv / 2 ≤ vecNorm (resSeq γ st v k)) ∧
    (∀ ℓ : Fin L,
      let u := resSeq γ st v ℓ.val
      let β := dotProduct ((st.WQ ℓ).mulVec u) ((st.WK ℓ).mulVec u)
      β_min / 2 ≤ β ∧ Real.tanh (β_min / 2) ≤ Real.tanh β ∧
      vecNorm ((st.WQ ℓ).mulVec u) ≤ Q * U ∧
      vecNorm ((st.WK ℓ).mulVec u) ≤ Q * U ∧
      vecNorm ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec u)) ≤ (5 / 4) * (r / Real.sqrt (L : ℝ)) * U) := by
  intro γ nv U Q r
  have hnv : 0 < nv := vecNorm_pos_of_ne_zero hv
  have hc := d61_consts_pos hβ hM hnv
  obtain ⟨hU, hQ1, _, hr, hr8, _, hrβ, _, _, _, _, _⟩ := hc
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLp
  have hsqL1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa using Real.sqrt_le_sqrt this
  have hγ_nn : 0 ≤ γ := by positivity
  have hstep_norm : ∀ (k : ℕ) (hk : k < L),
      vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) ≤
        (1 / (4 * (L : ℝ))) * vecNorm (resSeq γ st v k) := fun k hk => by
    let ℓ : Fin L := ⟨k, hk⟩
    have hm := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ
    simp only [resSeq, hk, ↓reduceDIte, resStepVec, add_sub_cancel_left]
    calc vecNorm (γ • (Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v k))
            ((st.WK ℓ).mulVec (resSeq γ st v k))) •
            (1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v k))))
        = γ * (|Real.tanh _| * vecNorm ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v k)))) := by
          rw [vecNorm_smul, abs_of_nonneg hγ_nn, vecNorm_smul]
      _ ≤ γ * (1 * ((1 + matFrob (st.WM ℓ)) * (matFrob (st.WV ℓ) * vecNorm (resSeq γ st v k)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (abs_tanh_le_one _) ?_
            (vecNorm_nonneg _) (by norm_num)) hγ_nn
          exact (vecNorm_one_add_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le _ _) (by linarith [matFrob_nonneg (st.WM ℓ)]))
      _ ≤ γ * (1 * ((5 / 4) * ((r / Real.sqrt (L : ℝ)) * vecNorm (resSeq γ st v k)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ_nn; rw [one_mul, one_mul]
          exact mul_le_mul hm.2.2.2.2.1
            (mul_le_mul_of_nonneg_right hm.2.2.1 (vecNorm_nonneg _))
            (mul_nonneg (matFrob_nonneg _) (vecNorm_nonneg _)) (by norm_num)
      _ = (5 * r / (4 * (L : ℝ))) * vecNorm (resSeq γ st v k) := by
          have : γ * (r / Real.sqrt (L : ℝ)) = r / (L : ℝ) := by
            dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
          calc γ * (1 * (5 / 4 * (r / Real.sqrt (L : ℝ) * vecNorm (resSeq γ st v k))))
              = (5 / 4) * (γ * (r / Real.sqrt (L : ℝ))) * vecNorm (resSeq γ st v k) := by ring
            _ = (5 * r / (4 * (L : ℝ))) * vecNorm (resSeq γ st v k) := by rw [this]; ring
      _ ≤ (1 / (4 * (L : ℝ))) * vecNorm (resSeq γ st v k) := by
          refine mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hnorm_up : ∀ k : ℕ, k ≤ L →
      vecNorm (resSeq γ st v k) ≤ (1 + 1 / (4 * (L : ℝ))) ^ k * nv := fun k hk => by
    induction k with
    | zero => simp [resSeq, nv]
    | succ k ih =>
      have hkL : k < L := by omega
      have htri : vecNorm (resSeq γ st v (k + 1)) ≤
          vecNorm (resSeq γ st v k) + vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) := by
        have : resSeq γ st v (k + 1) =
            resSeq γ st v k + (resSeq γ st v (k + 1) - resSeq γ st v k) := by abel
        conv_lhs => rw [this]
        exact vecNorm_add_le _ _
      calc vecNorm (resSeq γ st v (k + 1))
          ≤ (1 + 1 / (4 * (L : ℝ))) * vecNorm (resSeq γ st v k) := by
            linarith [hstep_norm k hkL]
        _ ≤ (1 + 1 / (4 * (L : ℝ))) * ((1 + 1 / (4 * (L : ℝ))) ^ k * nv) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) * nv := by rw [pow_succ']; ring
  have hU_bd : ∀ k : ℕ, k ≤ L → vecNorm (resSeq γ st v k) ≤ U := fun k hk =>
    (hnorm_up k hk).trans ((mul_le_mul_of_nonneg_right (one_add_inv_four_L_pow_le hL hk) hnv.le))
  have hdiff_bd : ∀ k : ℕ, k ≤ L →
      vecNorm (resSeq γ st v k - v) ≤ ((k : ℝ) / (4 * (L : ℝ))) * U := fun k hk => by
    induction k with
    | zero => simp [resSeq, vecNorm_zero]
    | succ k ih =>
      have hkL : k < L := by omega
      have htri : vecNorm (resSeq γ st v (k + 1) - v) ≤
          vecNorm (resSeq γ st v k - v) + vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) := by
        have : resSeq γ st v (k + 1) - v =
            (resSeq γ st v k - v) + (resSeq γ st v (k + 1) - resSeq γ st v k) := by abel
        conv_lhs => rw [this]
        exact vecNorm_add_le _ _
      have hinc : vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) ≤ (1 / (4 * (L : ℝ))) * U :=
        (hstep_norm k hkL).trans (mul_le_mul_of_nonneg_left (hU_bd k (by omega)) (by positivity))
      calc vecNorm (resSeq γ st v (k + 1) - v)
          ≤ ((k : ℝ) / (4 * (L : ℝ))) * U + (1 / (4 * (L : ℝ))) * U :=
            htri.trans (add_le_add (ih (by omega)) hinc)
        _ = (((k + 1 : ℕ) : ℝ) / (4 * (L : ℝ))) * U := by push_cast; ring
  have hseq_bd : ∀ k : ℕ, k ≤ L →
      vecNorm (resSeq γ st v k) ≤ U ∧ nv / 2 ≤ vecNorm (resSeq γ st v k) := fun k hk => by
    refine ⟨hU_bd k hk, ?_⟩
    have hd : vecNorm (resSeq γ st v k - v) ≤ nv / 2 := by
      have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
      calc vecNorm (resSeq γ st v k - v)
          ≤ ((k : ℝ) / (4 * (L : ℝ))) * U := hdiff_bd k hk
        _ ≤ ((L : ℝ) / (4 * (L : ℝ))) * U :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hkL (by positivity)) hU.le
        _ = nv / 2 := by dsimp only [U, d61U]; field_simp [hLp.ne']; ring
    have hlow : nv - vecNorm (resSeq γ st v k - v) ≤ vecNorm (resSeq γ st v k) := by
      rw [vecNorm_sub_comm]; exact vecNorm_ge_sub v (resSeq γ st v k)
    linarith
  refine ⟨hseq_bd, fun ℓ => ?_⟩
  intro u β
  have hm := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ
  have huU : vecNorm u ≤ U := (hseq_bd ℓ.val ℓ.isLt.le).1
  have hdu : vecNorm (u - v) ≤ 2 * r * U := by
    have hstep_r : ∀ (k : ℕ) (hk : k < L),
        vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) ≤ (2 * r / (L : ℝ)) * U := fun k hk => by
      let ℓ' : Fin L := ⟨k, hk⟩
      have hm' := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ'
      simp only [resSeq, hk, ↓reduceDIte, resStepVec, add_sub_cancel_left]
      calc vecNorm (γ • (Real.tanh (dotProduct ((st.WQ ℓ').mulVec (resSeq γ st v k))
              ((st.WK ℓ').mulVec (resSeq γ st v k))) •
              (1 + st.WM ℓ').mulVec ((st.WV ℓ').mulVec (resSeq γ st v k))))
          = γ * (|Real.tanh _| * vecNorm ((1 + st.WM ℓ').mulVec ((st.WV ℓ').mulVec (resSeq γ st v k)))) := by
            rw [vecNorm_smul, abs_of_nonneg hγ_nn, vecNorm_smul]
        _ ≤ γ * (1 * ((5 / 4) * ((r / Real.sqrt (L : ℝ)) * U))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (abs_tanh_le_one _) ?_
              (vecNorm_nonneg _) (by norm_num)) hγ_nn
            calc vecNorm ((1 + st.WM ℓ').mulVec ((st.WV ℓ').mulVec (resSeq γ st v k)))
                ≤ (1 + matFrob (st.WM ℓ')) * (matFrob (st.WV ℓ') * vecNorm (resSeq γ st v k)) :=
                  (vecNorm_one_add_mulVec_le _ _).trans
                    (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le _ _)
                      (by linarith [matFrob_nonneg (st.WM ℓ')]))
              _ ≤ (5 / 4) * ((r / Real.sqrt (L : ℝ)) * U) :=
                  mul_le_mul hm'.2.2.2.2.1
                    (mul_le_mul hm'.2.2.1 (hseq_bd k (by omega)).1 (vecNorm_nonneg _) (by positivity))
                    (mul_nonneg (matFrob_nonneg _) (vecNorm_nonneg _)) (by norm_num)
        _ = (5 * r / (4 * (L : ℝ))) * U := by
            have : γ * (r / Real.sqrt (L : ℝ)) = r / (L : ℝ) := by
              dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
            calc γ * (1 * (5 / 4 * (r / Real.sqrt (L : ℝ) * U)))
                = (5 / 4) * (γ * (r / Real.sqrt (L : ℝ))) * U := by ring
              _ = (5 * r / (4 * (L : ℝ))) * U := by rw [this]; ring
        _ ≤ (2 * r / (L : ℝ)) * U := by
            refine mul_le_mul_of_nonneg_right ?_ hU.le
            rw [div_le_div_iff₀ (by positivity) hLp]; nlinarith
    have htele : ∀ k : ℕ, k ≤ L →
        vecNorm (resSeq γ st v k - v) ≤ ((k : ℝ) * (2 * r / (L : ℝ))) * U := fun k hk => by
      induction k with
      | zero => simp [resSeq, vecNorm_zero]
      | succ k ih =>
        have htri : vecNorm (resSeq γ st v (k + 1) - v) ≤
            vecNorm (resSeq γ st v k - v) + vecNorm (resSeq γ st v (k + 1) - resSeq γ st v k) := by
          have : resSeq γ st v (k + 1) - v =
              (resSeq γ st v k - v) + (resSeq γ st v (k + 1) - resSeq γ st v k) := by abel
          conv_lhs => rw [this]
          exact vecNorm_add_le _ _
        calc vecNorm (resSeq γ st v (k + 1) - v)
            ≤ ((k : ℝ) * (2 * r / (L : ℝ))) * U + (2 * r / (L : ℝ)) * U :=
              htri.trans (add_le_add (ih (by omega)) (hstep_r k (by omega)))
          _ = (((k + 1 : ℕ) : ℝ) * (2 * r / (L : ℝ))) * U := by push_cast; ring
    have hℓL : (ℓ.val : ℝ) ≤ (L : ℝ) := by exact_mod_cast ℓ.isLt.le
    calc vecNorm (u - v)
        ≤ ((ℓ.val : ℝ) * (2 * r / (L : ℝ))) * U := htele ℓ.val ℓ.isLt.le
      _ ≤ ((L : ℝ) * (2 * r / (L : ℝ))) * U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓL (by positivity)) hU.le
      _ = 2 * r * U := by field_simp [hLp.ne']
  have hqU : vecNorm ((st.WQ ℓ).mulVec u) ≤ Q * U :=
    (vecNorm_mulVec_le _ _).trans (mul_le_mul hm.1 huU (vecNorm_nonneg _) (by linarith))
  have hkU : vecNorm ((st.WK ℓ).mulVec u) ≤ Q * U :=
    (vecNorm_mulVec_le _ _).trans (mul_le_mul hm.2.1 huU (vecNorm_nonneg _) (by linarith))
  have hwU : vecNorm ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec u)) ≤
      (5 / 4) * (r / Real.sqrt (L : ℝ)) * U := by
    calc vecNorm ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec u))
        ≤ (1 + matFrob (st.WM ℓ)) * (matFrob (st.WV ℓ) * vecNorm u) :=
          (vecNorm_one_add_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le _ _) (by linarith [matFrob_nonneg (st.WM ℓ)]))
      _ ≤ (5 / 4) * ((r / Real.sqrt (L : ℝ)) * U) :=
          mul_le_mul hm.2.2.2.2.1 (mul_le_mul hm.2.2.1 huU (vecNorm_nonneg _) (by positivity))
            (mul_nonneg (matFrob_nonneg _) (vecNorm_nonneg _)) (by norm_num)
      _ = (5 / 4) * (r / Real.sqrt (L : ℝ)) * U := by ring
  have hdiff_qk : ∀ (A A0 : Matrix (Fin d) (Fin d) ℝ),
      matFrob (A - A0) ≤ r / Real.sqrt (L : ℝ) → matFrob A0 ≤ M₀ →
      vecNorm (A.mulVec u - A0.mulVec v) ≤ 3 * r * Q * U := fun A A0 hsub h0 => by
    have hrew : A.mulVec u - A0.mulVec v = (A - A0).mulVec u + A0.mulVec (u - v) := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    rw [hrew]
    calc vecNorm ((A - A0).mulVec u + A0.mulVec (u - v))
        ≤ matFrob (A - A0) * vecNorm u + matFrob A0 * vecNorm (u - v) :=
          (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))
      _ ≤ r * U + Q * (2 * r * U) :=
          add_le_add
            (mul_le_mul (hsub.trans (div_le_self hr.le hsqL1)) huU (vecNorm_nonneg _) hr.le)
            (mul_le_mul (h0.trans (by dsimp only [Q, d61Q]; linarith)) hdu (vecNorm_nonneg _) (by linarith))
      _ ≤ 3 * r * Q * U := by nlinarith [mul_nonneg hr.le hU.le]
  have hq_diff := hdiff_qk (st.WQ ℓ) (st₀.WQ ℓ) (hball ℓ).1 (hQ0 ℓ)
  have hk_diff := hdiff_qk (st.WK ℓ) (st₀.WK ℓ) (hball ℓ).2.1 (hK0 ℓ)
  have hq0_bd : vecNorm ((st₀.WQ ℓ).mulVec v) ≤ Q * (U / 2) := by
    calc vecNorm ((st₀.WQ ℓ).mulVec v) ≤ matFrob (st₀.WQ ℓ) * nv := vecNorm_mulVec_le _ _
      _ ≤ Q * (U / 2) := by
          have : U / 2 = nv := by dsimp only [U, d61U]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right ((hQ0 ℓ).trans (by dsimp only [Q, d61Q]; linarith)) hnv.le
  have hβ_diff : |β - dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v)| ≤
      5 * r * Q ^ 2 * U ^ 2 := by
    have hrew : β - dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v) =
        dotProduct ((st.WQ ℓ).mulVec u - (st₀.WQ ℓ).mulVec v) ((st.WK ℓ).mulVec u) +
        dotProduct ((st₀.WQ ℓ).mulVec v) ((st.WK ℓ).mulVec u - (st₀.WK ℓ).mulVec v) := by
      dsimp only [β]; simp only [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    calc _ ≤ |dotProduct ((st.WQ ℓ).mulVec u - (st₀.WQ ℓ).mulVec v) ((st.WK ℓ).mulVec u)| +
             |dotProduct ((st₀.WQ ℓ).mulVec v) ((st.WK ℓ).mulVec u - (st₀.WK ℓ).mulVec v)| :=
          abs_add_le _ _
      _ ≤ (3 * r * Q * U) * (Q * U) + (Q * (U / 2)) * (3 * r * Q * U) :=
          add_le_add
            ((abs_dotProduct_le _ _).trans (mul_le_mul hq_diff hkU (vecNorm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr.le) (by linarith only [hQ1])) hU.le)))
            ((abs_dotProduct_le _ _).trans (mul_le_mul hq0_bd hk_diff (vecNorm_nonneg _)
              (mul_nonneg (by linarith only [hQ1]) (div_nonneg hU.le (by norm_num)))))
      _ = (9 / 2 : ℝ) * r * Q ^ 2 * U ^ 2 := by ring
      _ ≤ 5 * r * Q ^ 2 * U ^ 2 := by
          have hnn : 0 ≤ r * Q ^ 2 * U ^ 2 := mul_nonneg (mul_nonneg hr.le (sq_nonneg Q)) (sq_nonneg U)
          linarith only [hnn]
  have hβ_lo : β_min / 2 ≤ β := by
    have h1 := neg_le_of_abs_le hβ_diff
    have h2 := hβ0 ℓ
    have h3 : 5 * r * Q ^ 2 * U ^ 2 ≤ β_min / 2 := hrβ
    linarith only [h1, h2, h3]
  exact ⟨hβ_lo, tanh_mono_d61 hβ_lo, hqU, hkU, hwU⟩

private lemma resBall_adj_bounds {L d : ℕ} (hL : 0 < L)
    {st₀ st : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let gL := vecNorm (resAdj γ st v ystar L)
    ∀ m : ℕ, m ≤ L →
      vecNorm (resAdj γ st v ystar m) ≤ 2 * gL ∧
      gL / 2 ≤ vecNorm (resAdj γ st v ystar m) := by
  intro γ gL
  have hnv : 0 < vecNorm v := vecNorm_pos_of_ne_zero hv
  obtain ⟨hU, hQ1, _, hr, hr8, hrK, _, _, _, _, _, _⟩ := d61_consts_pos hβ hM hnv
  have hfwd := (resBall_fwd_bounds hL hβ hM hv hQ0 hK0 hβ0 hball).2
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hγ_nn : 0 ≤ γ := by positivity
  have hstep_adj : ∀ (k : ℕ) (hk : k < L),
      vecNorm (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar k) ≤
        (1 / (4 * (L : ℝ))) * vecNorm (resAdjBack γ st v ystar k) := fun k hk => by
    let ℓ : Fin L := ⟨L - 1 - k, by omega⟩
    have hm := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ
    have hf := hfwd ℓ
    let g := resAdjBack γ st v ystar k
    let u := resSeq γ st v ℓ.val
    let q := (st.WQ ℓ).mulVec u
    let kk := (st.WK ℓ).mulVec u
    let τ := Real.tanh (dotProduct q kk)
    let w := (1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec u)
    let c := (1 - τ ^ 2) * dotProduct g w
    have hdiff_eq : resAdjBack γ st v ystar (k + 1) - g =
        (γ * τ) • (st.WV ℓ)ᵀ.mulVec ((1 + st.WM ℓ)ᵀ.mulVec g) +
        (γ * c) • ((st.WK ℓ)ᵀ.mulVec q + (st.WQ ℓ)ᵀ.mulVec kk) := by
      simp only [resAdjBack, hk, ↓reduceDIte, resAdjStep, ℓ, g, u, q, kk, τ, w, c]; abel
    rw [hdiff_eq]
    have h1 : vecNorm ((γ * τ) • (st.WV ℓ)ᵀ.mulVec ((1 + st.WM ℓ)ᵀ.mulVec g)) ≤
        (5 * d61R β_min M₀ (vecNorm v) / (4 * (L : ℝ))) * vecNorm g := by
      rw [vecNorm_smul, abs_mul, abs_of_nonneg hγ_nn]
      have hmt : matFrob (st.WM ℓ)ᵀ = matFrob (st.WM ℓ) := matFrob_transpose _
      have hvt : matFrob (st.WV ℓ)ᵀ = matFrob (st.WV ℓ) := matFrob_transpose _
      have h1m : vecNorm ((1 + st.WM ℓ)ᵀ.mulVec g) ≤ (5 / 4) * vecNorm g := by
        have ht : (1 + st.WM ℓ)ᵀ = 1 + (st.WM ℓ)ᵀ := transpose_one_add (st.WM ℓ)
        rw [ht]
        exact (vecNorm_one_add_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_right (by rw [hmt]; exact hm.2.2.2.2.1) (vecNorm_nonneg _))
      have hgv : vecNorm ((st.WV ℓ)ᵀ.mulVec ((1 + st.WM ℓ)ᵀ.mulVec g)) ≤
          (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * ((5 / 4) * vecNorm g) :=
        (vecNorm_mulVec_le _ _).trans
          (mul_le_mul (by rw [hvt]; exact hm.2.2.1) h1m (vecNorm_nonneg _) (by positivity))
      have hγr : γ * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) =
          d61R β_min M₀ (vecNorm v) / (L : ℝ) := by
        dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
      calc γ * |τ| * vecNorm _
          ≤ γ * 1 * ((d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * ((5 / 4) * vecNorm g)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hγ_nn) hgv
              (vecNorm_nonneg _) (by positivity)
        _ = (5 / 4) * (γ * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ))) * vecNorm g := by ring
        _ = (5 * d61R β_min M₀ (vecNorm v) / (4 * (L : ℝ))) * vecNorm g := by rw [hγr]; ring
    have hc_bd : |c| ≤ (5 / 4) * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * d61U (vecNorm v) *
        vecNorm g := by
      dsimp only [c]; rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_nonneg _)]
      calc (1 - τ ^ 2) * |dotProduct g w|
          ≤ 1 * (vecNorm g * vecNorm w) :=
            mul_le_mul (one_sub_tanh_sq_le_one _) (abs_dotProduct_le _ _)
              (abs_nonneg _) (by norm_num)
        _ ≤ vecNorm g * ((5 / 4) * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
              d61U (vecNorm v)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hf.2.2.2.2 (vecNorm_nonneg _)
        _ = _ := by ring
    have hp_bd : vecNorm ((st.WK ℓ)ᵀ.mulVec q + (st.WQ ℓ)ᵀ.mulVec kk) ≤
        2 * d61Q M₀ ^ 2 * d61U (vecNorm v) := by
      have ha : vecNorm ((st.WK ℓ)ᵀ.mulVec q) ≤ d61Q M₀ * (d61Q M₀ * d61U (vecNorm v)) :=
        (vecNorm_mulVec_le _ _).trans
          (mul_le_mul (by rw [matFrob_transpose]; exact hm.2.1) hf.2.2.1
            (vecNorm_nonneg _) (by linarith))
      have hb : vecNorm ((st.WQ ℓ)ᵀ.mulVec kk) ≤ d61Q M₀ * (d61Q M₀ * d61U (vecNorm v)) :=
        (vecNorm_mulVec_le _ _).trans
          (mul_le_mul (by rw [matFrob_transpose]; exact hm.1) hf.2.2.2.1
            (vecNorm_nonneg _) (by linarith))
      linarith [vecNorm_add_le ((st.WK ℓ)ᵀ.mulVec q) ((st.WQ ℓ)ᵀ.mulVec kk)]
    have h2 : vecNorm ((γ * c) • ((st.WK ℓ)ᵀ.mulVec q + (st.WQ ℓ)ᵀ.mulVec kk)) ≤
        ((5 / 2) * d61Q M₀ ^ 2 * d61U (vecNorm v) ^ 2 *
          d61R β_min M₀ (vecNorm v) / (L : ℝ)) * vecNorm g := by
      rw [vecNorm_smul, abs_mul, abs_of_nonneg hγ_nn]
      have hγr : γ * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) =
          d61R β_min M₀ (vecNorm v) / (L : ℝ) := by
        dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
      calc γ * |c| * vecNorm _
          ≤ γ * ((5 / 4) * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
              d61U (vecNorm v) * vecNorm g) * (2 * d61Q M₀ ^ 2 * d61U (vecNorm v)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc_bd hγ_nn) hp_bd
              (vecNorm_nonneg _) (mul_nonneg hγ_nn (mul_nonneg (by positivity) (vecNorm_nonneg g)))
        _ = (5 / 2) * d61Q M₀ ^ 2 * d61U (vecNorm v) ^ 2 *
              (γ * (d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ))) * vecNorm g := by ring
        _ = _ := by rw [hγr]; ring
    have hsum := (vecNorm_add_le _ _).trans (add_le_add h1 h2)
    calc _ ≤ (d61R β_min M₀ (vecNorm v) * d61Kappa M₀ (vecNorm v) / (L : ℝ)) * vecNorm g :=
          hsum.trans_eq (by unfold d61Kappa; ring)
      _ ≤ (1 / (4 * (L : ℝ))) * vecNorm g := by
          refine mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _)
          rw [div_le_div_iff₀ hLp (by positivity)]; nlinarith
  have hup : ∀ k : ℕ, k ≤ L →
      vecNorm (resAdjBack γ st v ystar k) ≤ (1 + 1 / (4 * (L : ℝ))) ^ k * gL := fun k hk => by
    induction k with
    | zero => simp [gL, resAdj]
    | succ k ih =>
      have hkL : k < L := by omega
      have htri : vecNorm (resAdjBack γ st v ystar (k + 1)) ≤
          vecNorm (resAdjBack γ st v ystar k) +
          vecNorm (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar k) := by
        have : resAdjBack γ st v ystar (k + 1) =
            resAdjBack γ st v ystar k +
            (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar k) := by abel
        conv_lhs => rw [this]
        exact vecNorm_add_le _ _
      calc _ ≤ (1 + 1 / (4 * (L : ℝ))) * vecNorm (resAdjBack γ st v ystar k) := by
            linarith [hstep_adj k hkL]
        _ ≤ (1 + 1 / (4 * (L : ℝ))) * ((1 + 1 / (4 * (L : ℝ))) ^ k * gL) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ = (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) * gL := by rw [pow_succ']; ring
  have hup2 : ∀ k : ℕ, k ≤ L → vecNorm (resAdjBack γ st v ystar k) ≤ 2 * gL := fun k hk =>
    (hup k hk).trans (mul_le_mul_of_nonneg_right (one_add_inv_four_L_pow_le hL hk) (vecNorm_nonneg _))
  have hdiff : ∀ k : ℕ, k ≤ L →
      vecNorm (resAdjBack γ st v ystar k - resAdjBack γ st v ystar 0) ≤
        ((k : ℝ) / (4 * (L : ℝ))) * (2 * gL) := fun k hk => by
    induction k with
    | zero => simp [vecNorm_zero]
    | succ k ih =>
      have htri : vecNorm (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar 0) ≤
          vecNorm (resAdjBack γ st v ystar k - resAdjBack γ st v ystar 0) +
          vecNorm (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar k) := by
        have : resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar 0 =
            (resAdjBack γ st v ystar k - resAdjBack γ st v ystar 0) +
            (resAdjBack γ st v ystar (k + 1) - resAdjBack γ st v ystar k) := by abel
        conv_lhs => rw [this]
        exact vecNorm_add_le _ _
      have hinc := (hstep_adj k (by omega)).trans
        (mul_le_mul_of_nonneg_left (hup2 k (by omega)) (by positivity))
      calc _ ≤ ((k : ℝ) / (4 * (L : ℝ))) * (2 * gL) + (1 / (4 * (L : ℝ))) * (2 * gL) :=
            htri.trans (add_le_add (ih (by omega)) hinc)
        _ = (((k + 1 : ℕ) : ℝ) / (4 * (L : ℝ))) * (2 * gL) := by push_cast; ring
  intro m hm
  have hkL : L - m ≤ L := Nat.sub_le L m
  refine ⟨hup2 (L - m) hkL, ?_⟩
  have hd : vecNorm (resAdjBack γ st v ystar (L - m) - resAdjBack γ st v ystar 0) ≤ gL / 2 := by
    have hle : ((L - m : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
    calc _ ≤ (((L - m : ℕ) : ℝ) / (4 * (L : ℝ))) * (2 * gL) := hdiff (L - m) hkL
      _ ≤ ((L : ℝ) / (4 * (L : ℝ))) * (2 * gL) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity))
            (by linarith [vecNorm_nonneg (resAdj γ st v ystar L)])
      _ = gL / 2 := by field_simp [hLp.ne']; ring
  have h0_eq : gL = vecNorm (resAdjBack γ st v ystar 0) := by simp [gL, resAdj]
  have hlow : gL - vecNorm (resAdjBack γ st v ystar (L - m) - resAdjBack γ st v ystar 0) ≤
      vecNorm (resAdjBack γ st v ystar (L - m)) := by
    rw [h0_eq, vecNorm_sub_comm]; exact vecNorm_ge_sub _ _
  exact (by linarith : gL / 2 ≤ vecNorm (resAdjBack γ st v ystar (L - m)))

/-- **Depth-`L`-Independent `μ`-PL Inequality (`γ = 1 / √L`)**:
`2 * d61Mu β_min ‖v‖ * resMatNetLoss ≤ resStateNormSq (resMatGrad st)` with `μ > 0`
**completely independent of `L, d, K`**! -/
theorem resMatNetLoss_pl_on_ball {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    {st₀ st : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) :
    let γ := 1 / Real.sqrt (L : ℝ)
    2 * d61Mu β_min (vecNorm v) * resMatNetLoss γ L s st v ystar ≤
      resStateNormSq (resMatGrad γ st v ystar) := by
  intro γ
  have hnv : 0 < vecNorm v := vecNorm_pos_of_ne_zero hv
  obtain ⟨_, _, _, hr, hr8, _, _, hμpos, _, _, _, _⟩ := d61_consts_pos hβ hM hnv
  have hfwd := resBall_fwd_bounds hL hβ hM hv hQ0 hK0 hβ0 hball
  have hadj := resBall_adj_bounds hL hβ hM hv hQ0 hK0 hβ0 hball (ystar := ystar)
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hlayer : ∀ ℓ : Fin L,
      (1 / (L : ℝ)) * d61Mu β_min (vecNorm v) * vecNormSq (resAdj γ st v ystar L) ≤
        matFrobSq ((resMatGrad γ st v ystar).WV ℓ) := fun ℓ => by
    have hm := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ
    have hf := hfwd.2 ℓ
    have hu_lo := (hfwd.1 ℓ.val ℓ.isLt.le).2
    have hg_lo := (hadj (ℓ.val + 1) (by omega)).2
    have ht_lo : Real.tanh (β_min / 2) ≤
        Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val))) := hf.2.1
    have ht_pos : 0 < Real.tanh (β_min / 2) := tanh_pos_of_pos (by linarith)
    have hmg_lo : vecNorm (resAdj γ st v ystar L) / 4 ≤
        vecNorm ((1 + st.WM ℓ)ᵀ.mulVec (resAdj γ st v ystar (ℓ.val + 1))) := by
      have hmt : matFrob (st.WM ℓ)ᵀ = matFrob (st.WM ℓ) := matFrob_transpose _
      have ht : (1 + st.WM ℓ)ᵀ = 1 + (st.WM ℓ)ᵀ := transpose_one_add (st.WM ℓ)
      have h1 := vecNorm_one_add_mulVec_ge (st.WM ℓ)ᵀ (resAdj γ st v ystar (ℓ.val + 1))
      rw [hmt] at h1
      rw [ht]
      calc vecNorm (resAdj γ st v ystar L) / 4
          ≤ (7 / 8) * (vecNorm (resAdj γ st v ystar L) / 2) := by
            linarith [vecNorm_nonneg (resAdj γ st v ystar L)]
        _ ≤ (1 - matFrob (st.WM ℓ)) * vecNorm (resAdj γ st v ystar (ℓ.val + 1)) :=
            mul_le_mul hm.2.2.2.2.2 hg_lo
              (by linarith [vecNorm_nonneg (resAdj γ st v ystar L)])
              (by linarith [hm.2.2.2.2.2])
        _ ≤ _ := h1
    have hfrob_eq : matFrob ((resMatGrad γ st v ystar).WV ℓ) =
        γ * Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val))) *
          vecNorm ((1 + st.WM ℓ)ᵀ.mulVec (resAdj γ st v ystar (ℓ.val + 1))) *
          vecNorm (resSeq γ st v ℓ.val) := by
      simp only [resMatGrad, matFrob_smul, matFrob_outer, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ γ),
        abs_of_nonneg (ht_pos.le.trans ht_lo), mul_assoc]
    have hlow : (1 / Real.sqrt (L : ℝ)) * Real.tanh (β_min / 2) *
        (vecNorm (resAdj γ st v ystar L) / 4) * (vecNorm v / 2) ≤
        matFrob ((resMatGrad γ st v ystar).WV ℓ) := by
      rw [hfrob_eq]
      have hsq_nn : (0 : ℝ) ≤ 1 / Real.sqrt (L : ℝ) := by positivity
      have hv2_nn : (0 : ℝ) ≤ vecNorm v / 2 := div_nonneg (vecNorm_nonneg v) (by norm_num)
      have hg4_nn : (0 : ℝ) ≤ vecNorm (resAdj γ st v ystar L) / 4 :=
        div_nonneg (vecNorm_nonneg _) (by norm_num)
      have hm_nn : 0 ≤ (1 / Real.sqrt (L : ℝ)) * Real.tanh (β_min / 2) *
          (vecNorm (resAdj γ st v ystar L) / 4) :=
        mul_nonneg (mul_nonneg hsq_nn ht_pos.le) hg4_nn
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left ht_lo hsq_nn) hmg_lo hg4_nn
          (mul_nonneg hsq_nn (ht_pos.le.trans ht_lo)))
        hu_lo hv2_nn
        (mul_nonneg (mul_nonneg hsq_nn (ht_pos.le.trans ht_lo)) (vecNorm_nonneg _))
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (L : ℝ)) ht_pos.le)
        (div_nonneg (vecNorm_nonneg _) (by norm_num)))
        (div_nonneg (vecNorm_nonneg v) (by norm_num)))
      hlow 2
    rw [matFrob_sq] at hsq
    calc (1 / (L : ℝ)) * d61Mu β_min (vecNorm v) * vecNormSq (resAdj γ st v ystar L)
        = ((1 / Real.sqrt (L : ℝ)) * Real.tanh (β_min / 2) *
            (vecNorm (resAdj γ st v ystar L) / 4) * (vecNorm v / 2)) ^ 2 := by
          unfold d61Mu
          rw [mul_pow, mul_pow, mul_pow, one_div_pow, Real.sq_sqrt hLp.le,
            div_pow, div_pow, vecNorm_sq, vecNorm_sq]; ring
      _ ≤ matFrobSq ((resMatGrad γ st v ystar).WV ℓ) := hsq
  have hloss_eq : 2 * resMatNetLoss γ L s st v ystar = vecNormSq (resAdj γ st v ystar L) := by
    rw [resMatNetLoss_balanced_eq hK hs γ L, ← resSeq_top_eq_repVec, resAdj_top]; ring
  calc 2 * d61Mu β_min (vecNorm v) * resMatNetLoss γ L s st v ystar
      = d61Mu β_min (vecNorm v) * vecNormSq (resAdj γ st v ystar L) := by
        rw [← hloss_eq]; ring
    _ = ∑ _ℓ : Fin L, (1 / (L : ℝ)) * d61Mu β_min (vecNorm v) * vecNormSq (resAdj γ st v ystar L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hLp.ne']
    _ ≤ ∑ ℓ : Fin L, matFrobSq ((resMatGrad γ st v ystar).WV ℓ) :=
        Finset.sum_le_sum fun ℓ _ => hlayer ℓ
    _ ≤ resStateNormSq (resMatGrad γ st v ystar) := by
        unfold resStateNormSq resLayerNormSq
        refine Finset.sum_le_sum fun ℓ _ => ?_
        linarith [matFrobSq_nonneg ((resMatGrad γ st v ystar).WQ ℓ),
                  matFrobSq_nonneg ((resMatGrad γ st v ystar).WK ℓ),
                  matFrobSq_nonneg ((resMatGrad γ st v ystar).WM ℓ)]

/-- Depth-`L`-independent `O(1/√L)` per-layer gradient norm bound for all 4 parameter matrices. -/
private lemma resMatGrad_layer_norm_le {L d : ℕ} (hL : 0 < L)
    {st₀ st : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hball : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st) (ℓ : Fin L) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let b := (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * vecNorm (resAdj γ st v ystar L)
    matFrob ((resMatGrad γ st v ystar).WQ ℓ) ≤ b ∧
    matFrob ((resMatGrad γ st v ystar).WK ℓ) ≤ b ∧
    matFrob ((resMatGrad γ st v ystar).WV ℓ) ≤ b ∧
    matFrob ((resMatGrad γ st v ystar).WM ℓ) ≤ b := by
  intro γ b
  have hnv : 0 < vecNorm v := vecNorm_pos_of_ne_zero hv
  obtain ⟨hU, hQ1, _, hr, hr8, _, _, _, _, _, _, _⟩ := d61_consts_pos hβ hM hnv
  have hfwd := resBall_fwd_bounds hL hβ hM hv hQ0 hK0 hβ0 hball
  have hadj := resBall_adj_bounds hL hβ hM hv hQ0 hK0 hβ0 hball (ystar := ystar)
  have hm := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 hball ℓ
  have hf := hfwd.2 ℓ
  have huU := (hfwd.1 ℓ.val ℓ.isLt.le).1
  have hg2 := (hadj (ℓ.val + 1) (by omega)).1
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqL1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa using Real.sqrt_le_sqrt this
  have hγ_nn : 0 ≤ γ := by positivity
  have hdiv_le : d61R β_min M₀ (vecNorm v) / Real.sqrt (L : ℝ) ≤ 1 :=
    (div_le_self hr.le hsqL1).trans (by linarith)
  have hc_bd : |(1 - Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
      ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val))) ^ 2) *
      dotProduct (resAdj γ st v ystar (ℓ.val + 1))
        ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val)))| ≤
      (5 / 2) * d61U (vecNorm v) * vecNorm (resAdj γ st v ystar L) := by
    rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_nonneg _)]
    calc _ ≤ 1 * (vecNorm (resAdj γ st v ystar (ℓ.val + 1)) *
            vecNorm ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val)))) :=
          mul_le_mul (one_sub_tanh_sq_le_one _) (abs_dotProduct_le _ _) (abs_nonneg _) (by norm_num)
      _ ≤ (2 * vecNorm (resAdj γ st v ystar L)) * ((5 / 4) * 1 * d61U (vecNorm v)) := by
          rw [one_mul]; refine mul_le_mul hg2 ?_ (vecNorm_nonneg _) (mul_nonneg (by norm_num) (vecNorm_nonneg _))
          exact hf.2.2.2.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hU.le)
      _ = _ := by ring
  have hQsq : d61Q M₀ ≤ d61Q M₀ ^ 2 := by nlinarith [hQ1]
  have hU3_nn : 0 ≤ d61U (vecNorm v) ^ 3 := pow_nonneg hU.le 3
  have hgL_nn : 0 ≤ vecNorm (resAdj γ st v ystar L) := vecNorm_nonneg _
  have hQU3_le : (5 / 2) * d61Q M₀ * d61U (vecNorm v) ^ 3 ≤ d61Call M₀ (vecNorm v) := by
    unfold d61Call
    have h1 := mul_le_mul_of_nonneg_right hQsq hU3_nn
    have h2 := mul_nonneg (sq_nonneg (d61Q M₀)) hU3_nn
    linarith only [hU.le, h1, h2]
  have hU_le : (5 / 2) * d61U (vecNorm v) ≤ d61Call M₀ (vecNorm v) := by
    unfold d61Call
    have h2 := mul_nonneg (sq_nonneg (d61Q M₀)) hU3_nn
    linarith only [hU.le, h2]
  have hQ_bd : matFrob ((resMatGrad γ st v ystar).WQ ℓ) ≤ b := by
    have heq : matFrob ((resMatGrad γ st v ystar).WQ ℓ) =
        γ * |(1 - Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val))) ^ 2) *
          dotProduct (resAdj γ st v ystar (ℓ.val + 1))
            ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val)))| *
          (vecNorm ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val)) * vecNorm (resSeq γ st v ℓ.val)) := by
      dsimp only [resMatGrad]; rw [matFrob_smul, matFrob_outer, abs_mul, abs_of_nonneg hγ_nn]
    rw [heq]
    calc _ ≤ γ * ((5 / 2) * d61U (vecNorm v) * vecNorm (resAdj γ st v ystar L)) *
            ((d61Q M₀ * d61U (vecNorm v)) * d61U (vecNorm v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_bd hγ_nn)
            (mul_le_mul hf.2.2.2.1 huU (vecNorm_nonneg _) (mul_nonneg (by linarith) hU.le))
            (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
            (mul_nonneg hγ_nn (mul_nonneg (mul_nonneg (by norm_num) hU.le) hgL_nn))
      _ = γ * ((5 / 2) * d61Q M₀ * d61U (vecNorm v) ^ 3) * vecNorm (resAdj γ st v ystar L) := by ring
      _ ≤ b := by
          dsimp only [b, γ]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQU3_le hγ_nn) hgL_nn).trans_eq (by ring)
  have hK_bd : matFrob ((resMatGrad γ st v ystar).WK ℓ) ≤ b := by
    have heq : matFrob ((resMatGrad γ st v ystar).WK ℓ) =
        γ * |(1 - Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val))) ^ 2) *
          dotProduct (resAdj γ st v ystar (ℓ.val + 1))
            ((1 + st.WM ℓ).mulVec ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val)))| *
          (vecNorm ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val)) * vecNorm (resSeq γ st v ℓ.val)) := by
      dsimp only [resMatGrad]; rw [matFrob_smul, matFrob_outer, abs_mul, abs_of_nonneg hγ_nn]
    rw [heq]
    calc _ ≤ γ * ((5 / 2) * d61U (vecNorm v) * vecNorm (resAdj γ st v ystar L)) *
            ((d61Q M₀ * d61U (vecNorm v)) * d61U (vecNorm v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_bd hγ_nn)
            (mul_le_mul hf.2.2.1 huU (vecNorm_nonneg _) (mul_nonneg (by linarith) hU.le))
            (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
            (mul_nonneg hγ_nn (mul_nonneg (mul_nonneg (by norm_num) hU.le) hgL_nn))
      _ = γ * ((5 / 2) * d61Q M₀ * d61U (vecNorm v) ^ 3) * vecNorm (resAdj γ st v ystar L) := by ring
      _ ≤ b := by
          dsimp only [b, γ]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQU3_le hγ_nn) hgL_nn).trans_eq (by ring)
  have hV_bd : matFrob ((resMatGrad γ st v ystar).WV ℓ) ≤ b := by
    have heq : matFrob ((resMatGrad γ st v ystar).WV ℓ) =
        γ * |Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val)))| *
          (vecNorm ((1 + st.WM ℓ)ᵀ.mulVec (resAdj γ st v ystar (ℓ.val + 1))) *
            vecNorm (resSeq γ st v ℓ.val)) := by
      dsimp only [resMatGrad]; rw [matFrob_smul, matFrob_outer, abs_mul, abs_of_nonneg hγ_nn]
    rw [heq]
    have hmg : vecNorm ((1 + st.WM ℓ)ᵀ.mulVec (resAdj γ st v ystar (ℓ.val + 1))) ≤
        (5 / 4) * (2 * vecNorm (resAdj γ st v ystar L)) := by
      rw [transpose_one_add]
      exact (vecNorm_one_add_mulVec_le _ _).trans
        (mul_le_mul (by rw [matFrob_transpose]; exact hm.2.2.2.2.1) hg2
          (vecNorm_nonneg _) (by norm_num))
    calc _ ≤ γ * 1 * (((5 / 4) * (2 * vecNorm (resAdj γ st v ystar L))) * d61U (vecNorm v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hγ_nn)
            (mul_le_mul hmg huU (vecNorm_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hgL_nn)))
            (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (mul_nonneg hγ_nn (by norm_num))
      _ = γ * ((5 / 2) * d61U (vecNorm v)) * vecNorm (resAdj γ st v ystar L) := by ring
      _ ≤ b := by
          dsimp only [b, γ]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU_le hγ_nn) hgL_nn).trans_eq (by ring)
  have hM_bd : matFrob ((resMatGrad γ st v ystar).WM ℓ) ≤ b := by
    have heq : matFrob ((resMatGrad γ st v ystar).WM ℓ) =
        γ * |Real.tanh (dotProduct ((st.WQ ℓ).mulVec (resSeq γ st v ℓ.val))
          ((st.WK ℓ).mulVec (resSeq γ st v ℓ.val)))| *
          (vecNorm (resAdj γ st v ystar (ℓ.val + 1)) *
            vecNorm ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val))) := by
      dsimp only [resMatGrad]; rw [matFrob_smul, matFrob_outer, abs_mul, abs_of_nonneg hγ_nn]
    rw [heq]
    have hvu : vecNorm ((st.WV ℓ).mulVec (resSeq γ st v ℓ.val)) ≤ d61U (vecNorm v) :=
      (vecNorm_mulVec_le _ _).trans (by
        calc matFrob (st.WV ℓ) * vecNorm (resSeq γ st v ℓ.val)
            ≤ 1 * d61U (vecNorm v) :=
              mul_le_mul (hm.2.2.1.trans hdiv_le) huU (vecNorm_nonneg _) (by norm_num)
          _ = d61U (vecNorm v) := one_mul _)
    calc _ ≤ γ * 1 * ((2 * vecNorm (resAdj γ st v ystar L)) * d61U (vecNorm v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hγ_nn)
            (mul_le_mul hg2 hvu (vecNorm_nonneg _) (mul_nonneg (by norm_num) hgL_nn))
            (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (mul_nonneg hγ_nn (by norm_num))
      _ = γ * (2 * d61U (vecNorm v)) * vecNorm (resAdj γ st v ystar L) := by ring
      _ ≤ b := by
          dsimp only [b, γ]
          have h2U : 2 * d61U (vecNorm v) ≤ d61Call M₀ (vecNorm v) := by linarith only [hU.le, hU_le]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2U hγ_nn) hgL_nn).trans_eq (by ring)
  exact ⟨hQ_bd, hK_bd, hV_bd, hM_bd⟩

set_option maxHeartbeats 1600000 in
/-- **Depth-`L`-Independent Gradient Lipschitz Smoothness (`γ = 1 / √L`)**:
For ANY `st₁, st₂ ∈ InResBall st₀ r` and `‖y*‖₂ ≤ 2 ‖v‖₂`,
`resStateNorm (resMatGrad st₁ - resMatGrad st₂) ≤ d61Lsm M₀ ‖v‖ * resStateNorm (st₁ - st₂)`! -/
theorem resMatGrad_lipschitz_on_ball {L d : ℕ} (hL : 0 < L)
    {st₀ st₁ st₂ : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hy : vecNorm ystar ≤ 2 * vecNorm v)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (h1 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₁)
    (h2 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₂) :
    let γ := 1 / Real.sqrt (L : ℝ)
    resStateNorm (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar) ≤
      d61Lsm M₀ (vecNorm v) * resStateNorm (st₁ - st₂) := by
  intro γ
  set nv := vecNorm v
  set U := d61U nv
  set Q := d61Q M₀
  set r := d61R β_min M₀ nv
  set G := 2 * U
  set Cu := d61Cu M₀ nv
  set Bu := 2 * Cu
  set Cg1 := (20 * Q ^ 3 * U ^ 4 + 25 * Q ^ 2 * U ^ 2 + 5) * G
  set Cg2 := (20 * Q ^ 4 * U ^ 3 + 17 * Q ^ 2 * U) * Bu * G
  set Bg := 2 * (Bu + Cg1 + Cg2)
  set Cc := 2 * U * Bg + (10 * Q * U ^ 3 + 4 * U + 10 * Q ^ 2 * U ^ 2 * Bu + 3 * Bu) * G
  set Cp := (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G +
            2 * Bg * U + Cc * Q * U ^ 2 +
            3 * U * G * (U + Q * Bu) * U + 3 * U * G * Q * U * Bu
  set δ := st₁ - st₂
  set nδ := resStateNorm δ
  have hnv : 0 < nv := vecNorm_pos_of_ne_zero hv
  obtain ⟨hU, hQ1, _, hr, hr8, hrK, _, _, _, hCu, _, _⟩ := d61_consts_pos hβ hM hnv
  have hQpos : 0 < Q := by linarith
  have hGpos : 0 < G := by positivity
  have hBu_pos : 0 < Bu := by positivity
  have hnδ_nn : 0 ≤ nδ := resStateNorm_nonneg δ
  have hLp : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hLp
  have hsqL1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    simpa using Real.sqrt_le_sqrt this
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_le1 : γ ≤ 1 := div_le_self (by norm_num) hsqL1
  have hγr : γ * (r / Real.sqrt (L : ℝ)) = r / (L : ℝ) := by
    dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
  have hf1 := resBall_fwd_bounds hL hβ hM hv hQ0 hK0 hβ0 h1
  have hf2 := resBall_fwd_bounds hL hβ hM hv hQ0 hK0 hβ0 h2
  have ha1 := resBall_adj_bounds hL hβ hM hv hQ0 hK0 hβ0 h1 (ystar := ystar)
  have ha2 := resBall_adj_bounds hL hβ hM hv hQ0 hK0 hβ0 h2 (ystar := ystar)
  have hgL1_bd : vecNorm (resAdj γ st₁ v ystar L) ≤ G := by
    rw [resAdj_top]
    calc vecNorm (resSeq γ st₁ v L - ystar)
        ≤ vecNorm (resSeq γ st₁ v L) + vecNorm ystar := vecNorm_sub_le _ _
      _ ≤ U + U := add_le_add (hf1.1 L le_rfl).1 (by dsimp only [U, d61U]; exact hy)
      _ = G := by dsimp only [G]; ring
  have hgL2_bd : vecNorm (resAdj γ st₂ v ystar L) ≤ G := by
    rw [resAdj_top]
    calc vecNorm (resSeq γ st₂ v L - ystar)
        ≤ vecNorm (resSeq γ st₂ v L) + vecNorm ystar := vecNorm_sub_le _ _
      _ ≤ U + U := add_le_add (hf2.1 L le_rfl).1 (by dsimp only [U, d61U]; exact hy)
      _ = G := by dsimp only [G]; ring
  -- Layerwise algebraic difference helpers.
  have hmat_diff : ∀ (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (u₁ u₂ : Fin d → ℝ),
      vecNorm u₂ ≤ U → matFrob A₁ ≤ Q →
      vecNorm (A₁.mulVec u₁ - A₂.mulVec u₂) ≤ matFrob (A₁ - A₂) * U + Q * vecNorm (u₁ - u₂) :=
    fun A₁ A₂ u₁ u₂ hu2 hA1 => by
      have : A₁.mulVec u₁ - A₂.mulVec u₂ = A₁.mulVec (u₁ - u₂) + (A₁ - A₂).mulVec u₂ := by
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
      rw [this]
      calc vecNorm (A₁.mulVec (u₁ - u₂) + (A₁ - A₂).mulVec u₂)
          ≤ matFrob A₁ * vecNorm (u₁ - u₂) + matFrob (A₁ - A₂) * vecNorm u₂ :=
            (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))
        _ ≤ Q * vecNorm (u₁ - u₂) + matFrob (A₁ - A₂) * U :=
            add_le_add (mul_le_mul_of_nonneg_right hA1 (vecNorm_nonneg _))
              (mul_le_mul_of_nonneg_left hu2 (matFrob_nonneg _))
        _ = _ := by ring
  have hτ_diff : ∀ (ℓ : Fin L),
      let u₁ := resSeq γ st₁ v ℓ.val
      let u₂ := resSeq γ st₂ v ℓ.val
      let β₁ := dotProduct ((st₁.WQ ℓ).mulVec u₁) ((st₁.WK ℓ).mulVec u₁)
      let β₂ := dotProduct ((st₂.WQ ℓ).mulVec u₂) ((st₂.WK ℓ).mulVec u₂)
      |β₁ - β₂| ≤ 2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * vecNorm (u₁ - u₂) := by
    intro ℓ u₁ u₂ β₁ β₂
    have hm1 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h1 ℓ
    have hm2 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h2 ℓ
    have hdℓ := matFrob_le_layerNorm δ ℓ
    have hq_d := (hmat_diff (st₁.WQ ℓ) (st₂.WQ ℓ) u₁ u₂ (hf2.1 ℓ.val ℓ.isLt.le).1 hm1.1).trans
      (add_le_add (mul_le_mul_of_nonneg_right hdℓ.1 hU.le) le_rfl)
    have hk_d := (hmat_diff (st₁.WK ℓ) (st₂.WK ℓ) u₁ u₂ (hf2.1 ℓ.val ℓ.isLt.le).1 hm1.2.1).trans
      (add_le_add (mul_le_mul_of_nonneg_right hdℓ.2.1 hU.le) le_rfl)
    have hrew : β₁ - β₂ =
        dotProduct ((st₁.WQ ℓ).mulVec u₁ - (st₂.WQ ℓ).mulVec u₂) ((st₁.WK ℓ).mulVec u₁) +
        dotProduct ((st₂.WQ ℓ).mulVec u₂) ((st₁.WK ℓ).mulVec u₁ - (st₂.WK ℓ).mulVec u₂) := by
      dsimp only [β₁, β₂]; simp only [sub_dotProduct, dotProduct_sub]; ring
    rw [hrew]
    calc _ ≤ (resLayerNorm δ ℓ * U + Q * vecNorm (u₁ - u₂)) * (Q * U) +
             (Q * U) * (resLayerNorm δ ℓ * U + Q * vecNorm (u₁ - u₂)) :=
          (abs_add_le _ _).trans (add_le_add
            ((abs_dotProduct_le _ _).trans
              (mul_le_mul hq_d (hf1.2 ℓ).2.2.2.1 (vecNorm_nonneg _) (add_nonneg (mul_nonneg (resLayerNorm_nonneg _ _) hU.le) (mul_nonneg hQpos.le (vecNorm_nonneg _)))))
            ((abs_dotProduct_le _ _).trans
              (mul_le_mul (hf2.2 ℓ).2.2.1 hk_d (vecNorm_nonneg _) (by positivity))))
      _ = _ := by ring
  have hw_diff : ∀ (ℓ : Fin L),
      let u₁ := resSeq γ st₁ v ℓ.val
      let u₂ := resSeq γ st₂ v ℓ.val
      vecNorm ((1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁) -
               (1 + st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂)) ≤
        2 * U * resLayerNorm δ ℓ + (5 / 4) * (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂) := by
    intro ℓ u₁ u₂
    have hm1 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h1 ℓ
    have hm2 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h2 ℓ
    have hdℓ := matFrob_le_layerNorm δ ℓ
    have hvu2 : vecNorm ((st₂.WV ℓ).mulVec u₂) ≤ (r / Real.sqrt (L : ℝ)) * U :=
      (vecNorm_mulVec_le _ _).trans
        (mul_le_mul hm2.2.2.1 (hf2.1 ℓ.val ℓ.isLt.le).1 (vecNorm_nonneg _) (by positivity))
    have hvu_d : vecNorm ((st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂) ≤
        resLayerNorm δ ℓ * U + (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂) := by
      have : (st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂ =
          (st₁.WV ℓ).mulVec (u₁ - u₂) + (st₁.WV ℓ - st₂.WV ℓ).mulVec u₂ := by
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
      rw [this]
      calc _ ≤ matFrob (st₁.WV ℓ) * vecNorm (u₁ - u₂) +
               matFrob (st₁.WV ℓ - st₂.WV ℓ) * vecNorm u₂ :=
            (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))
        _ ≤ (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂) + resLayerNorm δ ℓ * U :=
            add_le_add (mul_le_mul_of_nonneg_right hm1.2.2.1 (vecNorm_nonneg _))
              (mul_le_mul hdℓ.2.2.1 (hf2.1 ℓ.val ℓ.isLt.le).1 (vecNorm_nonneg _)
                (resLayerNorm_nonneg _ _))
        _ = _ := by ring
    have hrew : (1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁) -
        (1 + st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂) =
        (st₁.WM ℓ - st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂) +
        (1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂) := by
      have hsub : (1 + st₁.WM ℓ) - (1 + st₂.WM ℓ) = st₁.WM ℓ - st₂.WM ℓ := by abel
      rw [← hsub, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
    rw [hrew]
    have hdiv_le1 : r / Real.sqrt (L : ℝ) ≤ r := div_le_self hr.le hsqL1
    calc _ ≤ matFrob (st₁.WM ℓ - st₂.WM ℓ) * vecNorm ((st₂.WV ℓ).mulVec u₂) +
             (1 + matFrob (st₁.WM ℓ)) * vecNorm ((st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂) :=
          (vecNorm_add_le _ _).trans
            (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_one_add_mulVec_le _ _))
      _ ≤ resLayerNorm δ ℓ * (r * U) +
          (5 / 4) * (resLayerNorm δ ℓ * U + (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂)) :=
          add_le_add
            (mul_le_mul hdℓ.2.2.2 (hvu2.trans (mul_le_mul_of_nonneg_right hdiv_le1 hU.le))
              (vecNorm_nonneg _) (resLayerNorm_nonneg _ _))
            (mul_le_mul hm1.2.2.2.2.1 hvu_d (vecNorm_nonneg _) (by norm_num))
      _ = (r + 5 / 4) * U * resLayerNorm δ ℓ +
          (5 / 4) * (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂) := by ring
      _ ≤ _ := by nlinarith [mul_nonneg hU.le (resLayerNorm_nonneg δ ℓ)]
  -- Step 1: Forward difference `‖u₁_k - u₂_k‖ ≤ Bu * nδ`.
  have hfwd_ind : ∀ k : ℕ, k ≤ L →
      vecNorm (resSeq γ st₁ v k - resSeq γ st₂ v k) ≤
        (1 + 1 / (4 * (L : ℝ))) ^ k *
          (Cu * γ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k), resLayerNorm δ ℓ) := by
    intro k hk; induction k with
    | zero => simp [resSeq, vecNorm_zero]
    | succ k ih =>
      have hkL : k < L := by omega
      let ℓ : Fin L := ⟨k, hkL⟩
      let u₁ := resSeq γ st₁ v k
      let u₂ := resSeq γ st₂ v k
      let τ₁ := Real.tanh (dotProduct ((st₁.WQ ℓ).mulVec u₁) ((st₁.WK ℓ).mulVec u₁))
      let τ₂ := Real.tanh (dotProduct ((st₂.WQ ℓ).mulVec u₂) ((st₂.WK ℓ).mulVec u₂))
      let w₁ := (1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁)
      let w₂ := (1 + st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂)
      have hrew : resSeq γ st₁ v (k + 1) - resSeq γ st₂ v (k + 1) =
          (u₁ - u₂) + (γ * (τ₁ - τ₂)) • w₁ + (γ * τ₂) • (w₁ - w₂) := by
        simp only [resSeq, hkL, ↓reduceDIte, resStepVec, ℓ, u₁, u₂, τ₁, τ₂, w₁, w₂]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have ht_d : |τ₁ - τ₂| ≤ 2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * vecNorm (u₁ - u₂) :=
        (abs_tanh_sub_le _ _).trans (hτ_diff ℓ)
      have hterm1 : vecNorm ((γ * (τ₁ - τ₂)) • w₁) ≤
          ((5 / 2) * Q * U ^ 3 * γ) * resLayerNorm δ ℓ +
          ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) * vecNorm (u₁ - u₂) := by
        rw [vecNorm_smul, abs_mul, abs_of_nonneg hγ_nn]
        have hr_le1 : r / Real.sqrt (L : ℝ) ≤ 1 := (div_le_self hr.le hsqL1).trans (by linarith)
        calc γ * |τ₁ - τ₂| * vecNorm w₁
            ≤ γ * (2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * vecNorm (u₁ - u₂)) *
                ((5 / 4) * (r / Real.sqrt (L : ℝ)) * U) :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_d hγ_nn) (hf1.2 ℓ).2.2.2.2
                (vecNorm_nonneg _) (mul_nonneg hγ_nn (add_nonneg (mul_nonneg (by positivity) (resLayerNorm_nonneg _ _)) (mul_nonneg (by positivity) (vecNorm_nonneg _))))
          _ = ((5 / 2) * Q * U ^ 3 * (r / Real.sqrt (L : ℝ)) * γ) * resLayerNorm δ ℓ +
              ((5 / 2) * Q ^ 2 * U ^ 2 * (γ * (r / Real.sqrt (L : ℝ)))) * vecNorm (u₁ - u₂) := by ring
          _ ≤ _ := by
              rw [hγr]
              have hle1 := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ (5 / 2) * Q * U ^ 3))
                  hγ_nn) (resLayerNorm_nonneg δ ℓ)
              have heq_t : (5 / 2) * Q ^ 2 * U ^ 2 * (r / (L : ℝ)) =
                  (5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ) := by ring
              rw [heq_t]; linarith only [hle1]
      have hterm2 : vecNorm ((γ * τ₂) • (w₁ - w₂)) ≤
          (2 * U * γ) * resLayerNorm δ ℓ + ((5 / 4) * r / (L : ℝ)) * vecNorm (u₁ - u₂) := by
        rw [vecNorm_smul, abs_mul, abs_of_nonneg hγ_nn]
        calc γ * |τ₂| * vecNorm (w₁ - w₂)
            ≤ γ * 1 * (2 * U * resLayerNorm δ ℓ + (5 / 4) * (r / Real.sqrt (L : ℝ)) * vecNorm (u₁ - u₂)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_tanh_le_one _) hγ_nn) (hw_diff ℓ)
                (vecNorm_nonneg _) (by positivity)
          _ = (2 * U * γ) * resLayerNorm δ ℓ +
              ((5 / 4) * (γ * (r / Real.sqrt (L : ℝ)))) * vecNorm (u₁ - u₂) := by ring
          _ = _ := by rw [hγr]; ring
      have hstep : vecNorm (resSeq γ st₁ v (k + 1) - resSeq γ st₂ v (k + 1)) ≤
          (1 + 1 / (4 * (L : ℝ))) * vecNorm (u₁ - u₂) + Cu * γ * resLayerNorm δ ℓ := by
        have htri : vecNorm ((u₁ - u₂) + (γ * (τ₁ - τ₂)) • w₁ + (γ * τ₂) • (w₁ - w₂)) ≤
            vecNorm (u₁ - u₂) + vecNorm ((γ * (τ₁ - τ₂)) • w₁) + vecNorm ((γ * τ₂) • (w₁ - w₂)) :=
          (vecNorm_add_le _ _).trans (add_le_add (vecNorm_add_le _ _) le_rfl)
        rw [hrew]
        have hrk : r * d61Kappa M₀ nv / (L : ℝ) ≤ 1 / (4 * (L : ℝ)) := by
          rw [div_le_div_iff₀ hLp (by positivity)]; nlinarith only [hrK, hLp]
        have hcoef_u : ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) + ((5 / 4) * r / (L : ℝ)) =
            r * d61Kappa M₀ nv / (L : ℝ) := by unfold d61Kappa; ring
        have hcoef_d : (5 / 2) * Q * U ^ 3 + 2 * U ≤ Cu := by
          dsimp only [Cu, d61Cu]; linarith only [hU.le, mul_nonneg hQpos.le (pow_nonneg hU.le 3)]
        have hu_nn := vecNorm_nonneg (u₁ - u₂)
        have hd_nn := mul_nonneg hγ_nn (resLayerNorm_nonneg δ ℓ)
        have h1u := mul_le_mul_of_nonneg_right hrk hu_nn
        have h1d := mul_le_mul_of_nonneg_right hcoef_d hd_nn
        calc vecNorm ((u₁ - u₂) + (γ * (τ₁ - τ₂)) • w₁ + (γ * τ₂) • (w₁ - w₂))
            ≤ vecNorm (u₁ - u₂) +
              (((5 / 2) * Q * U ^ 3 * γ) * resLayerNorm δ ℓ +
                ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) * vecNorm (u₁ - u₂)) +
              ((2 * U * γ) * resLayerNorm δ ℓ + ((5 / 4) * r / (L : ℝ)) * vecNorm (u₁ - u₂)) :=
              htri.trans (add_le_add (add_le_add le_rfl hterm1) hterm2)
          _ = vecNorm (u₁ - u₂) +
              (((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) + ((5 / 4) * r / (L : ℝ))) * vecNorm (u₁ - u₂) +
              ((5 / 2) * Q * U ^ 3 + 2 * U) * (γ * resLayerNorm δ ℓ) := by ring
          _ ≤ (1 + 1 / (4 * (L : ℝ))) * vecNorm (u₁ - u₂) + Cu * γ * resLayerNorm δ ℓ := by
              rw [hcoef_u]; linarith only [h1u, h1d]
      have hfilt : Finset.univ.filter (fun j : Fin L => j.val < k + 1) =
          insert ℓ (Finset.univ.filter (fun j : Fin L => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ℓ,
          Fin.ext_iff]; omega
      have hnm : ℓ ∉ Finset.univ.filter (fun j : Fin L => j.val < k) := by simp [ℓ]
      have hpow1 : (1 : ℝ) ≤ (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) :=
        one_le_pow₀ (by linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hLp.le)])
      rw [hfilt, Finset.sum_insert hnm, mul_add]
      calc vecNorm (resSeq γ st₁ v (k + 1) - resSeq γ st₂ v (k + 1))
          ≤ (1 + 1 / (4 * (L : ℝ))) *
              ((1 + 1 / (4 * (L : ℝ))) ^ k *
                (Cu * γ * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k), resLayerNorm δ j)) +
            1 * (Cu * γ * resLayerNorm δ ℓ) := by
            rw [one_mul]; exact hstep.trans (add_le_add
              (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) le_rfl)
        _ ≤ (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) *
              (Cu * γ * ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < k), resLayerNorm δ j) +
            (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) * (Cu * γ * resLayerNorm δ ℓ) := by
            rw [← mul_assoc, ← pow_succ']
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow1
              (mul_nonneg (mul_nonneg hCu.le hγ_nn) (resLayerNorm_nonneg δ ℓ)))
        _ = _ := by ring
  have hfwd_bd : ∀ k : ℕ, k ≤ L → vecNorm (resSeq γ st₁ v k - resSeq γ st₂ v k) ≤ Bu * nδ := by
    intro k hk
    have hsum_le : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => ℓ.val < k), resLayerNorm δ ℓ ≤
        ∑ ℓ : Fin L, resLayerNorm δ ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        resLayerNorm_nonneg _ _
    have hcs := sum_layerNorm_div_sqrt_le hL δ
    calc vecNorm (resSeq γ st₁ v k - resSeq γ st₂ v k)
        ≤ 2 * (Cu * (γ * ∑ ℓ : Fin L, resLayerNorm δ ℓ)) := by
          refine (hfwd_ind k hk).trans ?_
          rw [mul_assoc]
          exact mul_le_mul (one_add_inv_four_L_pow_le hL hk)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hγ_nn) hCu.le)
            (mul_nonneg hCu.le (mul_nonneg hγ_nn
              (Finset.sum_nonneg fun _ _ => resLayerNorm_nonneg _ _))) (by norm_num)
      _ ≤ 2 * (Cu * nδ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hCu.le) (by norm_num)
      _ = Bu * nδ := by dsimp only [Bu]; ring
  -- Step 2: Backward adjoint difference `‖g₁_m - g₂_m‖ ≤ Bg * nδ`.
  have hadj_ind : ∀ k : ℕ, k ≤ L →
      vecNorm (resAdjBack γ st₁ v ystar k - resAdjBack γ st₂ v ystar k) ≤
        (1 + 1 / (4 * (L : ℝ))) ^ k *
          (Bu * nδ +
            Cg1 * γ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => L - k ≤ ℓ.val), resLayerNorm δ ℓ +
            ((k : ℝ) / (L : ℝ)) * Cg2 * nδ) := by
    intro k hk; induction k with
    | zero =>
      simp only [resAdjBack, pow_zero, one_mul, Nat.cast_zero, zero_div, zero_mul, add_zero,
        sub_sub_sub_cancel_right]
      have hfilt0 : Finset.univ.filter (fun ℓ : Fin L => L - 0 ≤ ℓ.val) = ∅ := by
        ext ℓ; simp [not_le.mpr ℓ.isLt]
      rw [hfilt0, Finset.sum_empty, mul_zero, add_zero]
      exact hfwd_bd L le_rfl
    | succ k ih =>
      have hkL : k < L := by omega
      let ℓ : Fin L := ⟨L - 1 - k, by omega⟩
      have hm1 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h1 ℓ
      have hm2 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h2 ℓ
      have hdℓ := matFrob_le_layerNorm δ ℓ
      have hdℓ_le : resLayerNorm δ ℓ ≤ nδ := resLayerNorm_le_stateNorm δ ℓ
      let u₁ := resSeq γ st₁ v ℓ.val
      let u₂ := resSeq γ st₂ v ℓ.val
      let g₁ := resAdjBack γ st₁ v ystar k
      let g₂ := resAdjBack γ st₂ v ystar k
      let q₁ := (st₁.WQ ℓ).mulVec u₁; let q₂ := (st₂.WQ ℓ).mulVec u₂
      let kk₁ := (st₁.WK ℓ).mulVec u₁; let kk₂ := (st₂.WK ℓ).mulVec u₂
      let τ₁ := Real.tanh (dotProduct q₁ kk₁); let τ₂ := Real.tanh (dotProduct q₂ kk₂)
      let w₁ := (1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁)
      let w₂ := (1 + st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂)
      let c₁ := (1 - τ₁ ^ 2) * dotProduct g₁ w₁
      let c₂ := (1 - τ₂ ^ 2) * dotProduct g₂ w₂
      let p₁ := (st₁.WK ℓ)ᵀ.mulVec q₁ + (st₁.WQ ℓ)ᵀ.mulVec kk₁
      let p₂ := (st₂.WK ℓ)ᵀ.mulVec q₂ + (st₂.WQ ℓ)ᵀ.mulVec kk₂
      have hgm_eq : ∀ s : ResMatState L d,
          resAdjBack γ s v ystar k = resAdj γ s v ystar (L - k) := fun s => by
        unfold resAdj; rw [show L - (L - k) = k by omega]
      have hg1_bd : vecNorm g₁ ≤ 2 * G := by
        dsimp only [g₁]; rw [hgm_eq]
        exact (ha1 (L - k) (by omega)).1.trans (mul_le_mul_of_nonneg_left hgL1_bd (by norm_num))
      have hg2_bd : vecNorm g₂ ≤ 2 * G := by
        dsimp only [g₂]; rw [hgm_eq]
        exact (ha2 (L - k) (by omega)).1.trans (mul_le_mul_of_nonneg_left hgL2_bd (by norm_num))
      have hu_d : vecNorm (u₁ - u₂) ≤ Bu * nδ := hfwd_bd ℓ.val ℓ.isLt.le
      have hτ_d : |τ₁ - τ₂| ≤ 2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * Bu * nδ := by
        have hbase := (abs_tanh_sub_le _ _).trans (hτ_diff ℓ)
        have hmul := mul_le_mul_of_nonneg_left hu_d
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Q)) hU.le)
        have heq_m : 2 * Q ^ 2 * U * (Bu * nδ) = 2 * Q ^ 2 * U * Bu * nδ := by ring
        rw [heq_m] at hmul
        linarith only [hbase, hmul]
      have hw_d : vecNorm (w₁ - w₂) ≤ 2 * U * resLayerNorm δ ℓ + (5 / 4) * (r / Real.sqrt (L : ℝ)) * Bu * nδ := by
        have hbase := hw_diff ℓ
        have hmul := mul_le_mul_of_nonneg_left hu_d
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 4) (div_nonneg hr.le hsqL_pos.le))
        have heq_m : (5 / 4) * (r / Real.sqrt (L : ℝ)) * (Bu * nδ) =
            (5 / 4) * (r / Real.sqrt (L : ℝ)) * Bu * nδ := by ring
        rw [heq_m] at hmul
        linarith only [hbase, hmul]
      have hq_d : vecNorm (q₁ - q₂) ≤ U * resLayerNorm δ ℓ + Q * Bu * nδ := by
        have hbase := (hmat_diff (st₁.WQ ℓ) (st₂.WQ ℓ) u₁ u₂ (hf2.1 ℓ.val ℓ.isLt.le).1 hm1.1).trans
          (add_le_add (mul_le_mul_of_nonneg_right hdℓ.1 hU.le) (mul_le_mul_of_nonneg_left hu_d hQpos.le))
        linarith only [hbase, show resLayerNorm δ ℓ * U + Q * (Bu * nδ) =
          U * resLayerNorm δ ℓ + Q * Bu * nδ by ring]
      have hk_d : vecNorm (kk₁ - kk₂) ≤ U * resLayerNorm δ ℓ + Q * Bu * nδ := by
        have hbase := (hmat_diff (st₁.WK ℓ) (st₂.WK ℓ) u₁ u₂ (hf2.1 ℓ.val ℓ.isLt.le).1 hm1.2.1).trans
          (add_le_add (mul_le_mul_of_nonneg_right hdℓ.2.1 hU.le) (mul_le_mul_of_nonneg_left hu_d hQpos.le))
        linarith only [hbase, show resLayerNorm δ ℓ * U + Q * (Bu * nδ) =
          U * resLayerNorm δ ℓ + Q * Bu * nδ by ring]
      have hp1_bd : vecNorm p₁ ≤ 2 * Q ^ 2 * U := by
        have ha : vecNorm ((st₁.WK ℓ)ᵀ.mulVec q₁) ≤ Q * (Q * U) :=
          (vecNorm_mulVec_le _ _).trans (mul_le_mul (by rw [matFrob_transpose]; exact hm1.2.1)
            (hf1.2 ℓ).2.2.1 (vecNorm_nonneg _) hQpos.le)
        have hb : vecNorm ((st₁.WQ ℓ)ᵀ.mulVec kk₁) ≤ Q * (Q * U) :=
          (vecNorm_mulVec_le _ _).trans (mul_le_mul (by rw [matFrob_transpose]; exact hm1.1)
            (hf1.2 ℓ).2.2.2.1 (vecNorm_nonneg _) hQpos.le)
        have ht := vecNorm_add_le ((st₁.WK ℓ)ᵀ.mulVec q₁) ((st₁.WQ ℓ)ᵀ.mulVec kk₁)
        linarith only [ht, ha, hb, show Q * (Q * U) + Q * (Q * U) = 2 * Q ^ 2 * U by ring]
      have hp_d : vecNorm (p₁ - p₂) ≤ 4 * Q * U * resLayerNorm δ ℓ + 2 * Q ^ 2 * Bu * nδ := by
        have hpart : ∀ (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (a₁ a₂ : Fin d → ℝ),
            matFrob A₁ ≤ Q → matFrob (A₁ - A₂) ≤ resLayerNorm δ ℓ → vecNorm a₂ ≤ Q * U →
            vecNorm (a₁ - a₂) ≤ U * resLayerNorm δ ℓ + Q * Bu * nδ →
            vecNorm (A₁ᵀ.mulVec a₁ - A₂ᵀ.mulVec a₂) ≤
              2 * Q * U * resLayerNorm δ ℓ + Q ^ 2 * Bu * nδ :=
          fun A₁ A₂ a₁ a₂ hA1 hdA ha2 ha_d => by
            have : A₁ᵀ.mulVec a₁ - A₂ᵀ.mulVec a₂ =
                A₁ᵀ.mulVec (a₁ - a₂) + (A₁ - A₂)ᵀ.mulVec a₂ := by
              rw [Matrix.mulVec_sub, Matrix.transpose_sub, Matrix.sub_mulVec]; abel
            rw [this]
            calc _ ≤ matFrob A₁ᵀ * vecNorm (a₁ - a₂) + matFrob (A₁ - A₂)ᵀ * vecNorm a₂ :=
                  (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))
              _ ≤ Q * (U * resLayerNorm δ ℓ + Q * Bu * nδ) + resLayerNorm δ ℓ * (Q * U) := by
                  rw [matFrob_transpose, matFrob_transpose]
                  exact add_le_add (mul_le_mul hA1 ha_d (vecNorm_nonneg _) hQpos.le)
                    (mul_le_mul hdA ha2 (vecNorm_nonneg _) (resLayerNorm_nonneg _ _))
              _ = _ := by ring
        have hsub : p₁ - p₂ =
            ((st₁.WK ℓ)ᵀ.mulVec q₁ - (st₂.WK ℓ)ᵀ.mulVec q₂) +
            ((st₁.WQ ℓ)ᵀ.mulVec kk₁ - (st₂.WQ ℓ)ᵀ.mulVec kk₂) := by dsimp only [p₁, p₂]; abel
        rw [hsub]
        have ht := vecNorm_add_le ((st₁.WK ℓ)ᵀ.mulVec q₁ - (st₂.WK ℓ)ᵀ.mulVec q₂)
            ((st₁.WQ ℓ)ᵀ.mulVec kk₁ - (st₂.WQ ℓ)ᵀ.mulVec kk₂)
        have hp_a := hpart (st₁.WK ℓ) (st₂.WK ℓ) q₁ q₂ hm1.2.1 hdℓ.2.1 (hf2.2 ℓ).2.2.1 hq_d
        have hp_b := hpart (st₁.WQ ℓ) (st₂.WQ ℓ) kk₁ kk₂ hm1.1 hdℓ.1 (hf2.2 ℓ).2.2.2.1 hk_d
        linarith only [ht, hp_a, hp_b]
      -- Bound Term A: `γ * (τ₁ WV₁ᵀ (1+WM₁)ᵀ g₁ - τ₂ WV₂ᵀ (1+WM₂)ᵀ g₂)`.
      have htermA : vecNorm (γ • (τ₁ • (st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) -
          τ₂ • (st₂.WV ℓ)ᵀ.mulVec ((1 + st₂.WM ℓ)ᵀ.mulVec g₂))) ≤
          (5 * r / (4 * (L : ℝ))) * vecNorm (g₁ - g₂) +
          ((5 * Q * U ^ 2 + 5) * G * γ) * resLayerNorm δ ℓ +
          (5 * Q ^ 2 * U * Bu * G / (L : ℝ)) * nδ := by
        let v₁ := (st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₁)
        let v₂ := (st₂.WV ℓ)ᵀ.mulVec ((1 + st₂.WM ℓ)ᵀ.mulVec g₂)
        have h1m : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ), matFrob M ≤ r →
            vecNorm ((1 + M)ᵀ.mulVec g) ≤ (5 / 4) * vecNorm g := fun M g hMm => by
          have ht : (1 + M)ᵀ = 1 + Mᵀ := transpose_one_add M
          rw [ht]
          exact (vecNorm_one_add_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_right (by rw [matFrob_transpose]; linarith) (vecNorm_nonneg _))
        have hv1_bd : vecNorm v₁ ≤ (5 / 4) * (r / Real.sqrt (L : ℝ)) * (2 * G) :=
          (vecNorm_mulVec_le _ _).trans (by
            rw [matFrob_transpose]
            calc matFrob (st₁.WV ℓ) * vecNorm ((1 + st₁.WM ℓ)ᵀ.mulVec g₁)
                ≤ (r / Real.sqrt (L : ℝ)) * ((5 / 4) * (2 * G)) :=
                  mul_le_mul hm1.2.2.1 ((h1m _ _ hm1.2.2.2.1).trans
                    (mul_le_mul_of_nonneg_left hg1_bd (by norm_num)))
                    (vecNorm_nonneg _) (by positivity)
              _ = _ := by ring)
        have hv_d : vecNorm (v₁ - v₂) ≤
            (5 / 4) * (r / Real.sqrt (L : ℝ)) * vecNorm (g₁ - g₂) +
            ((5 / 2) * G + 2 * G * (r / Real.sqrt (L : ℝ))) * resLayerNorm δ ℓ := by
          have hrew : v₁ - v₂ =
              (st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂)) +
              (st₁.WV ℓ - st₂.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₂) +
              (st₂.WV ℓ)ᵀ.mulVec ((st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂) := by
            have hMsub : (1 + st₁.WM ℓ)ᵀ - (1 + st₂.WM ℓ)ᵀ = (st₁.WM ℓ - st₂.WM ℓ)ᵀ := by
              ext i j; simp
            dsimp only [v₁, v₂]
            rw [← hMsub, Matrix.transpose_sub]
            simp only [Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
          have htri : vecNorm (v₁ - v₂) ≤
              vecNorm ((st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂))) +
              vecNorm ((st₁.WV ℓ - st₂.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₂)) +
              vecNorm ((st₂.WV ℓ)ᵀ.mulVec ((st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂)) := by
            rw [hrew]; exact (vecNorm_add_le _ _).trans (add_le_add (vecNorm_add_le _ _) le_rfl)
          have hp1 : vecNorm ((st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂))) ≤
              (r / Real.sqrt (L : ℝ)) * ((5 / 4) * vecNorm (g₁ - g₂)) :=
            (vecNorm_mulVec_le _ _).trans (by
              rw [matFrob_transpose]
              exact mul_le_mul hm1.2.2.1 (h1m _ _ hm1.2.2.2.1) (vecNorm_nonneg _) (by positivity))
          have hp2 : vecNorm ((st₁.WV ℓ - st₂.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₂)) ≤
              resLayerNorm δ ℓ * ((5 / 4) * (2 * G)) :=
            (vecNorm_mulVec_le _ _).trans (by
              rw [matFrob_transpose]
              exact mul_le_mul hdℓ.2.2.1 ((h1m _ _ hm1.2.2.2.1).trans
                (mul_le_mul_of_nonneg_left hg2_bd (by norm_num)))
                (vecNorm_nonneg _) (resLayerNorm_nonneg _ _))
          have hp3 : vecNorm ((st₂.WV ℓ)ᵀ.mulVec ((st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂)) ≤
              (r / Real.sqrt (L : ℝ)) * (resLayerNorm δ ℓ * (2 * G)) :=
            (vecNorm_mulVec_le _ _).trans (by
              rw [matFrob_transpose]
              exact mul_le_mul hm2.2.2.1
                ((vecNorm_mulVec_le _ _).trans (by
                  rw [matFrob_transpose]
                  exact mul_le_mul hdℓ.2.2.2 hg2_bd (vecNorm_nonneg _) (resLayerNorm_nonneg _ _)))
                (vecNorm_nonneg _) (by positivity))
          exact htri.trans ((add_le_add (add_le_add hp1 hp2) hp3).trans_eq (by ring))
        have hsplit : τ₁ • v₁ - τ₂ • v₂ = (τ₁ - τ₂) • v₁ + τ₂ • (v₁ - v₂) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [vecNorm_smul, abs_of_nonneg hγ_nn, hsplit]
        have hr_le1 : r / Real.sqrt (L : ℝ) ≤ 1 := (div_le_self hr.le hsqL1).trans (by linarith)
        have hpart1 : γ * (|τ₁ - τ₂| * vecNorm v₁) ≤
            (5 * Q * U ^ 2 * G * γ) * resLayerNorm δ ℓ +
            (5 * Q ^ 2 * U * Bu * G / (L : ℝ)) * nδ := by
          calc γ * (|τ₁ - τ₂| * vecNorm v₁)
              ≤ γ * ((2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * Bu * nδ) *
                  ((5 / 4) * (r / Real.sqrt (L : ℝ)) * (2 * G))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hτ_d hv1_bd (vecNorm_nonneg _)
                    (add_nonneg (mul_nonneg (by positivity) (resLayerNorm_nonneg δ ℓ))
                      (mul_nonneg (by positivity) hnδ_nn))) hγ_nn
            _ = (5 * Q * U ^ 2 * G * (r / Real.sqrt (L : ℝ)) * γ) * resLayerNorm δ ℓ +
                (5 * Q ^ 2 * U * Bu * G * (γ * (r / Real.sqrt (L : ℝ)))) * nδ := by ring
            _ ≤ _ := by
                rw [hγr]
                have hr_n : r ≤ 1 := by linarith only [hr8]
                have hA := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ 5 * Q * U ^ 2 * G))
                    hγ_nn) (resLayerNorm_nonneg δ ℓ)
                have hB := mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hr_n (by positivity : 0 ≤ 5 * Q ^ 2 * U * Bu * G))
                    hLp.le) hnδ_nn
                have heqB : 5 * Q ^ 2 * U * Bu * G * (r / (L : ℝ)) * nδ =
                    5 * Q ^ 2 * U * Bu * G * r / (L : ℝ) * nδ := by ring
                have heqA2 : 5 * Q * U ^ 2 * G * 1 * γ * resLayerNorm δ ℓ =
                    5 * Q * U ^ 2 * G * γ * resLayerNorm δ ℓ := by ring
                have heqB2 : 5 * Q ^ 2 * U * Bu * G * 1 / (L : ℝ) * nδ =
                    5 * Q ^ 2 * U * Bu * G / (L : ℝ) * nδ := by ring
                rw [heqA2] at hA; rw [heqB2] at hB; rw [heqB]
                exact add_le_add hA hB
        have hpart2 : γ * (|τ₂| * vecNorm (v₁ - v₂)) ≤
            (5 * r / (4 * (L : ℝ))) * vecNorm (g₁ - g₂) + (5 * G * γ) * resLayerNorm δ ℓ := by
          calc γ * (|τ₂| * vecNorm (v₁ - v₂))
              ≤ γ * (1 * ((5 / 4) * (r / Real.sqrt (L : ℝ)) * vecNorm (g₁ - g₂) +
                  ((5 / 2) * G + 2 * G * (r / Real.sqrt (L : ℝ))) * resLayerNorm δ ℓ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (abs_tanh_le_one _) hv_d (vecNorm_nonneg _) (by norm_num)) hγ_nn
            _ = ((5 / 4) * (γ * (r / Real.sqrt (L : ℝ)))) * vecNorm (g₁ - g₂) +
                (((5 / 2) * G + 2 * G * (r / Real.sqrt (L : ℝ))) * γ) * resLayerNorm δ ℓ := by ring
            _ ≤ _ := by
                rw [hγr]
                have h2G : 2 * G * (r / Real.sqrt (L : ℝ)) ≤ 2 * G := by
                  have := mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ 2 * G)
                  linarith only [this]
                have hle : ((5 / 2) * G + 2 * G * (r / Real.sqrt (L : ℝ))) * γ * resLayerNorm δ ℓ ≤
                    5 * G * γ * resLayerNorm δ ℓ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by linarith only [h2G, hGpos]) hγ_nn)
                    (resLayerNorm_nonneg δ ℓ)
                have heqG : (5 / 4) * (r / (L : ℝ)) = 5 * r / (4 * (L : ℝ)) := by ring
                rw [heqG]; exact add_le_add le_rfl hle
        have htr := mul_le_mul_of_nonneg_left (vecNorm_add_le ((τ₁ - τ₂) • v₁) (τ₂ • (v₁ - v₂))) hγ_nn
        rw [vecNorm_smul, vecNorm_smul] at htr
        linarith only [htr, hpart1, hpart2]
      -- Bound Term B: `γ * (c₁ p₁ - c₂ p₂)`.
      have hc_d : |c₁ - c₂| ≤
          (5 * r / (4 * Real.sqrt (L : ℝ))) * U * vecNorm (g₁ - g₂) +
          (10 * Q * U ^ 3 + 4 * U) * G * resLayerNorm δ ℓ +
          (10 * Q ^ 2 * U ^ 2 + 3) * Bu * G * γ * nδ := by
        have hrew : c₁ - c₂ =
            ((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁ +
            (1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁ +
            (1 - τ₂ ^ 2) * dotProduct g₂ (w₁ - w₂) := by
          dsimp only [c₁, c₂]; simp only [sub_dotProduct, dotProduct_sub]; ring
        have htri : |c₁ - c₂| ≤
            |(1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)| * |dotProduct g₁ w₁| +
            (1 - τ₂ ^ 2) * |dotProduct (g₁ - g₂) w₁| +
            (1 - τ₂ ^ 2) * |dotProduct g₂ (w₁ - w₂)| := by
          rw [hrew]
          have ha1 := abs_add_le
            (((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁ + (1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁)
            ((1 - τ₂ ^ 2) * dotProduct g₂ (w₁ - w₂))
          have ha2 := abs_add_le
            (((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁)
            ((1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁)
          have hτ2_nn : 0 ≤ 1 - τ₂ ^ 2 := one_sub_tanh_sq_nonneg _
          simp only [abs_mul, abs_of_nonneg hτ2_nn] at ha1 ha2
          linarith only [ha1, ha2]
        have h1_c : |(1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)| * |dotProduct g₁ w₁| ≤
            (10 * Q * U ^ 3 * G) * resLayerNorm δ ℓ +
            (10 * Q ^ 2 * U ^ 2 * Bu * G * γ) * nδ := by
          have hr_le1 : r / Real.sqrt (L : ℝ) ≤ 1 := (div_le_self hr.le hsqL1).trans (by linarith)
          have hr_n : r ≤ 1 := by linarith only [hr8]
          calc _ ≤ (2 * |dotProduct q₁ kk₁ - dotProduct q₂ kk₂|) *
                  ((2 * G) * ((5 / 4) * (r / Real.sqrt (L : ℝ)) * U)) :=
                mul_le_mul (abs_sechSq_sub_le _ _)
                  ((abs_dotProduct_le _ _).trans
                    (mul_le_mul hg1_bd (hf1.2 ℓ).2.2.2.2 (vecNorm_nonneg _) (by positivity)))
                  (abs_nonneg _) (by positivity)
            _ ≤ (2 * (2 * Q * U ^ 2 * resLayerNorm δ ℓ + 2 * Q ^ 2 * U * Bu * nδ)) *
                  (5 * U * G * (r / Real.sqrt (L : ℝ)) / 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by
                  have hbase := hτ_diff ℓ
                  have hmul := mul_le_mul_of_nonneg_left hu_d
                    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Q)) hU.le)
                  have heq_m : 2 * Q ^ 2 * U * (Bu * nδ) = 2 * Q ^ 2 * U * Bu * nδ := by ring
                  rw [heq_m] at hmul; linarith only [hbase, hmul]) (by norm_num))
                  (le_of_eq (by ring)) (by positivity)
                  (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by positivity) (resLayerNorm_nonneg δ ℓ))
                    (mul_nonneg (by positivity) hnδ_nn)))
            _ = (10 * Q * U ^ 3 * G * (r / Real.sqrt (L : ℝ))) * resLayerNorm δ ℓ +
                (10 * Q ^ 2 * U ^ 2 * Bu * G * r * γ) * nδ := by dsimp only [γ]; ring
            _ ≤ _ := by
                have hA := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ 10 * Q * U ^ 3 * G))
                  (resLayerNorm_nonneg δ ℓ)
                have hB := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hr_n (by positivity : 0 ≤ 10 * Q ^ 2 * U ^ 2 * Bu * G))
                    hγ_nn) hnδ_nn
                simp only [mul_one] at hA hB
                exact add_le_add hA hB
        have h2_c : (1 - τ₂ ^ 2) * |dotProduct (g₁ - g₂) w₁| ≤
            (5 * r / (4 * Real.sqrt (L : ℝ))) * U * vecNorm (g₁ - g₂) := by
          calc _ ≤ 1 * (vecNorm (g₁ - g₂) * ((5 / 4) * (r / Real.sqrt (L : ℝ)) * U)) :=
                mul_le_mul (one_sub_tanh_sq_le_one _)
                  ((abs_dotProduct_le _ _).trans
                    (mul_le_mul_of_nonneg_left (hf1.2 ℓ).2.2.2.2 (vecNorm_nonneg _)))
                  (abs_nonneg _) (by norm_num)
            _ = _ := by ring
        have h3_c : (1 - τ₂ ^ 2) * |dotProduct g₂ (w₁ - w₂)| ≤
            (4 * U * G) * resLayerNorm δ ℓ + (3 * Bu * G * γ) * nδ := by
          have hr_n : (5 / 2) * r ≤ 3 := by linarith only [hr8]
          calc _ ≤ 1 * ((2 * G) * (2 * U * resLayerNorm δ ℓ +
                  (5 / 4) * (r / Real.sqrt (L : ℝ)) * Bu * nδ)) :=
                mul_le_mul (one_sub_tanh_sq_le_one _)
                  ((abs_dotProduct_le _ _).trans (mul_le_mul hg2_bd hw_d (vecNorm_nonneg _) (by positivity)))
                  (abs_nonneg _) (by norm_num)
            _ = (4 * U * G) * resLayerNorm δ ℓ + ((5 / 2) * r * Bu * G * γ) * nδ := by
                dsimp only [γ]; ring
            _ ≤ _ := by
                have hB := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hr_n (by positivity : 0 ≤ Bu * G))
                    hγ_nn) hnδ_nn
                linarith only [hB, show ((5 / 2) * r) * (Bu * G) * γ * nδ =
                  ((5 / 2) * r * Bu * G * γ) * nδ by ring,
                  show 3 * (Bu * G) * γ * nδ = (3 * Bu * G * γ) * nδ by ring]
        linarith only [htri, h1_c, h2_c, h3_c,
          show (10 * Q * U ^ 3 * G) * resLayerNorm δ ℓ + (4 * U * G) * resLayerNorm δ ℓ =
            (10 * Q * U ^ 3 + 4 * U) * G * resLayerNorm δ ℓ by ring,
          show (10 * Q ^ 2 * U ^ 2 * Bu * G * γ) * nδ + (3 * Bu * G * γ) * nδ =
            (10 * Q ^ 2 * U ^ 2 + 3) * Bu * G * γ * nδ by ring]
      have hc2_bd : |c₂| ≤ 3 * U * G * γ := by
        dsimp only [c₂]; rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_nonneg _)]
        calc _ ≤ 1 * ((2 * G) * ((5 / 4) * (r / Real.sqrt (L : ℝ)) * U)) :=
              mul_le_mul (one_sub_tanh_sq_le_one _)
                ((abs_dotProduct_le _ _).trans
                  (mul_le_mul hg2_bd (hf2.2 ℓ).2.2.2.2 (vecNorm_nonneg _) (by positivity)))
                (abs_nonneg _) (by norm_num)
          _ = ((5 / 2) * r) * (U * G * γ) := by dsimp only [γ]; ring
          _ ≤ 3 * (U * G * γ) :=
              mul_le_mul_of_nonneg_right (by linarith only [hr8])
                (mul_nonneg (mul_nonneg hU.le hGpos.le) hγ_nn)
          _ = 3 * U * G * γ := by ring
      have htermB : vecNorm (γ • (c₁ • p₁ - c₂ • p₂)) ≤
          ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) * vecNorm (g₁ - g₂) +
          ((20 * Q ^ 3 * U ^ 4 + 20 * Q ^ 2 * U ^ 2) * G * γ) * resLayerNorm δ ℓ +
          ((20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G / (L : ℝ)) * nδ := by
        have hsplit : c₁ • p₁ - c₂ • p₂ = (c₁ - c₂) • p₁ + c₂ • (p₁ - p₂) := by
          ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [vecNorm_smul, abs_of_nonneg hγ_nn, hsplit]
        have htri := mul_le_mul_of_nonneg_left (vecNorm_add_le ((c₁ - c₂) • p₁) (c₂ • (p₁ - p₂))) hγ_nn
        rw [vecNorm_smul, vecNorm_smul] at htri
        have hγsq : γ * γ = 1 / (L : ℝ) := by
          dsimp only [γ]; rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hLp.le]
        have hb1 : γ * (|c₁ - c₂| * vecNorm p₁) ≤
            ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) * vecNorm (g₁ - g₂) +
            ((20 * Q ^ 3 * U ^ 4 + 8 * Q ^ 2 * U ^ 2) * G * γ) * resLayerNorm δ ℓ +
            ((20 * Q ^ 4 * U ^ 3 + 6 * Q ^ 2 * U) * Bu * G / (L : ℝ)) * nδ := by
          calc _ ≤ γ * (((5 * r / (4 * Real.sqrt (L : ℝ))) * U * vecNorm (g₁ - g₂) +
                    (10 * Q * U ^ 3 + 4 * U) * G * resLayerNorm δ ℓ +
                    (10 * Q ^ 2 * U ^ 2 + 3) * Bu * G * γ * nδ) * (2 * Q ^ 2 * U)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hc_d hp1_bd (vecNorm_nonneg _)
                  (add_nonneg (add_nonneg (mul_nonneg (by positivity) (vecNorm_nonneg _))
                    (mul_nonneg (by positivity) (resLayerNorm_nonneg δ ℓ)))
                    (mul_nonneg (by positivity) hnδ_nn))) hγ_nn
            _ = ((5 / 2) * Q ^ 2 * U ^ 2 * (γ * (r / Real.sqrt (L : ℝ)))) * vecNorm (g₁ - g₂) +
                ((20 * Q ^ 3 * U ^ 4 + 8 * Q ^ 2 * U ^ 2) * G * γ) * resLayerNorm δ ℓ +
                ((20 * Q ^ 4 * U ^ 3 + 6 * Q ^ 2 * U) * Bu * G * (γ * γ)) * nδ := by ring
            _ = _ := by rw [hγr, hγsq]; ring
        have hb2 : γ * (|c₂| * vecNorm (p₁ - p₂)) ≤
            (12 * Q ^ 2 * U ^ 2 * G * γ) * resLayerNorm δ ℓ +
            (6 * Q ^ 2 * U * Bu * G / (L : ℝ)) * nδ := by
          calc _ ≤ γ * ((3 * U * G * γ) *
                  (4 * Q * U * resLayerNorm δ ℓ + 2 * Q ^ 2 * Bu * nδ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hc2_bd hp_d (vecNorm_nonneg _) (by positivity)) hγ_nn
            _ = (12 * Q * U ^ 2 * G * γ * γ) * resLayerNorm δ ℓ +
                (6 * Q ^ 2 * U * Bu * G * (γ * γ)) * nδ := by ring
            _ ≤ _ := by
                rw [hγsq]
                have hQle : Q ≤ Q ^ 2 := by
                  have := mul_le_mul_of_nonneg_left hQ1 hQpos.le; linarith only [this]
                have hγ2 : γ * γ ≤ γ := by
                  have := mul_le_mul_of_nonneg_right hγ_le1 hγ_nn; linarith only [this]
                have h12 : 12 * Q * U ^ 2 * G * (1 / (L : ℝ)) ≤ 12 * Q ^ 2 * U ^ 2 * G * γ := by
                  rw [← hγsq]
                  have hcf := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hQle (by norm_num : (0 : ℝ) ≤ 12))
                    (mul_nonneg (sq_nonneg U) hGpos.le)
                  exact mul_le_mul (by linarith only [hcf,
                      show 12 * Q * (U ^ 2 * G) = 12 * Q * U ^ 2 * G by ring,
                      show 12 * Q ^ 2 * (U ^ 2 * G) = 12 * Q ^ 2 * U ^ 2 * G by ring])
                    hγ2 (by positivity) (by positivity)
                have h12' := mul_le_mul_of_nonneg_right h12 (resLayerNorm_nonneg δ ℓ)
                have heq_1 : 12 * Q * U ^ 2 * G * γ * γ =
                    12 * Q * U ^ 2 * G * (1 / (L : ℝ)) := by rw [← hγsq]; ring
                have heq_2 : 6 * Q ^ 2 * U * Bu * G * (1 / (L : ℝ)) =
                    6 * Q ^ 2 * U * Bu * G / (L : ℝ) := by ring
                rw [heq_1, heq_2]; exact add_le_add h12' le_rfl
        linarith only [htri, hb1, hb2,
          show (20 * Q ^ 3 * U ^ 4 + 8 * Q ^ 2 * U ^ 2) * G * γ * resLayerNorm δ ℓ +
               (12 * Q ^ 2 * U ^ 2 * G * γ) * resLayerNorm δ ℓ =
               (20 * Q ^ 3 * U ^ 4 + 20 * Q ^ 2 * U ^ 2) * G * γ * resLayerNorm δ ℓ by ring,
          show (20 * Q ^ 4 * U ^ 3 + 6 * Q ^ 2 * U) * Bu * G / (L : ℝ) * nδ +
               (6 * Q ^ 2 * U * Bu * G / (L : ℝ)) * nδ =
               (20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G / (L : ℝ) * nδ by ring]
      -- Combine `termA` and `termB`.
      have hrew_g : resAdjBack γ st₁ v ystar (k + 1) - resAdjBack γ st₂ v ystar (k + 1) =
          (g₁ - g₂) +
          γ • (τ₁ • (st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) -
               τ₂ • (st₂.WV ℓ)ᵀ.mulVec ((1 + st₂.WM ℓ)ᵀ.mulVec g₂)) +
          γ • (c₁ • p₁ - c₂ • p₂) := by
        simp only [resAdjBack, hkL, ↓reduceDIte, resAdjStep, ℓ, u₁, u₂, g₁, g₂, q₁, q₂,
          kk₁, kk₂, τ₁, τ₂, w₁, w₂, c₁, c₂, p₁, p₂]
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hstep : vecNorm (resAdjBack γ st₁ v ystar (k + 1) - resAdjBack γ st₂ v ystar (k + 1)) ≤
          (1 + 1 / (4 * (L : ℝ))) * vecNorm (g₁ - g₂) +
          Cg1 * γ * resLayerNorm δ ℓ + (Cg2 / (L : ℝ)) * nδ := by
        let tA := γ • (τ₁ • (st₁.WV ℓ)ᵀ.mulVec ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) -
             τ₂ • (st₂.WV ℓ)ᵀ.mulVec ((1 + st₂.WM ℓ)ᵀ.mulVec g₂))
        let tB := γ • (c₁ • p₁ - c₂ • p₂)
        have htri : vecNorm ((g₁ - g₂) + tA + tB) ≤
            vecNorm (g₁ - g₂) + vecNorm tA + vecNorm tB :=
          (vecNorm_add_le ((g₁ - g₂) + tA) tB).trans (add_le_add (vecNorm_add_le (g₁ - g₂) tA) le_rfl)
        rw [hrew_g]
        have hrk : r * d61Kappa M₀ nv / (L : ℝ) ≤ 1 / (4 * (L : ℝ)) := by
          rw [div_le_div_iff₀ hLp (by positivity)]; nlinarith only [hrK, hLp]
        have hcoef_g : (5 * r / (4 * (L : ℝ))) + ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) =
            r * d61Kappa M₀ nv / (L : ℝ) := by unfold d61Kappa; ring
        have hQle : Q ≤ Q ^ 2 := by
          have := mul_le_mul_of_nonneg_left hQ1 hQpos.le; linarith only [this]
        have hcg1 : (5 * Q * U ^ 2 + 5) * G + (20 * Q ^ 3 * U ^ 4 + 20 * Q ^ 2 * U ^ 2) * G ≤ Cg1 := by
          dsimp only [Cg1]
          have h5 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQle (by norm_num : (0 : ℝ) ≤ 5))
            (mul_nonneg (sq_nonneg U) hGpos.le)
          linarith only [h5,
            show 5 * Q * (U ^ 2 * G) = 5 * Q * U ^ 2 * G by ring,
            show 5 * Q ^ 2 * (U ^ 2 * G) = 5 * Q ^ 2 * U ^ 2 * G by ring]
        have hcg2 : 5 * Q ^ 2 * U * Bu * G + (20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G = Cg2 := by
          dsimp only [Cg2]; ring
        have hg_le := mul_le_mul_of_nonneg_right hrk (vecNorm_nonneg (g₁ - g₂))
        have hcg1_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcg1 hγ_nn) (resLayerNorm_nonneg δ ℓ)
        have hcg2_eq : 5 * Q ^ 2 * U * Bu * G / (L : ℝ) +
            (20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G / (L : ℝ) = Cg2 / (L : ℝ) := by
          rw [← add_div, hcg2]
        calc vecNorm ((g₁ - g₂) + tA + tB)
            ≤ vecNorm (g₁ - g₂) +
              ((5 * r / (4 * (L : ℝ))) * vecNorm (g₁ - g₂) +
                ((5 * Q * U ^ 2 + 5) * G * γ) * resLayerNorm δ ℓ +
                (5 * Q ^ 2 * U * Bu * G / (L : ℝ)) * nδ) +
              (((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ)) * vecNorm (g₁ - g₂) +
                ((20 * Q ^ 3 * U ^ 4 + 20 * Q ^ 2 * U ^ 2) * G * γ) * resLayerNorm δ ℓ +
                ((20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G / (L : ℝ)) * nδ) :=
              htri.trans (add_le_add (add_le_add le_rfl htermA) htermB)
          _ = vecNorm (g₁ - g₂) +
              ((5 * r / (4 * (L : ℝ))) + ((5 / 2) * Q ^ 2 * U ^ 2 * r / (L : ℝ))) * vecNorm (g₁ - g₂) +
              ((5 * Q * U ^ 2 + 5) * G + (20 * Q ^ 3 * U ^ 4 + 20 * Q ^ 2 * U ^ 2) * G) * γ *
                resLayerNorm δ ℓ +
              (5 * Q ^ 2 * U * Bu * G / (L : ℝ) +
                (20 * Q ^ 4 * U ^ 3 + 12 * Q ^ 2 * U) * Bu * G / (L : ℝ)) * nδ := by ring
          _ ≤ (1 + 1 / (4 * (L : ℝ))) * vecNorm (g₁ - g₂) +
              Cg1 * γ * resLayerNorm δ ℓ + (Cg2 / (L : ℝ)) * nδ := by
              rw [hcoef_g, hcg2_eq]; linarith only [hg_le, hcg1_le]
      have hfilt : Finset.univ.filter (fun j : Fin L => L - (k + 1) ≤ j.val) =
          insert ℓ (Finset.univ.filter (fun j : Fin L => L - k ≤ j.val)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ℓ,
          Fin.ext_iff]; omega
      have hnm : ℓ ∉ Finset.univ.filter (fun j : Fin L => L - k ≤ j.val) := by simp [ℓ]; omega
      have hpow1 : (1 : ℝ) ≤ (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) :=
        one_le_pow₀ (by linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hLp.le)])
      have hCg1_nn : 0 ≤ Cg1 := by dsimp only [Cg1]; positivity
      have hCg2_nn : 0 ≤ Cg2 := by dsimp only [Cg2]; positivity
      rw [hfilt, Finset.sum_insert hnm]
      calc _ ≤ (1 + 1 / (4 * (L : ℝ))) *
              ((1 + 1 / (4 * (L : ℝ))) ^ k *
                (Bu * nδ + Cg1 * γ * ∑ j ∈ Finset.univ.filter (fun j : Fin L => L - k ≤ j.val),
                  resLayerNorm δ j + ((k : ℝ) / (L : ℝ)) * Cg2 * nδ)) +
            1 * (Cg1 * γ * resLayerNorm δ ℓ + (Cg2 / (L : ℝ)) * nδ) := by
            rw [one_mul, ← add_assoc]; exact hstep.trans (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) le_rfl) le_rfl)
        _ ≤ (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) *
              (Bu * nδ + Cg1 * γ * ∑ j ∈ Finset.univ.filter (fun j : Fin L => L - k ≤ j.val),
                resLayerNorm δ j + ((k : ℝ) / (L : ℝ)) * Cg2 * nδ) +
            (1 + 1 / (4 * (L : ℝ))) ^ (k + 1) *
              (Cg1 * γ * resLayerNorm δ ℓ + (Cg2 / (L : ℝ)) * nδ) := by
            rw [← mul_assoc, ← pow_succ']
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow1
              (add_nonneg (mul_nonneg (mul_nonneg hCg1_nn hγ_nn) (resLayerNorm_nonneg δ ℓ))
                (mul_nonneg (div_nonneg hCg2_nn hLp.le) (resStateNorm_nonneg δ))))
        _ = _ := by push_cast; ring
  have hadj_bd : ∀ m : ℕ, m ≤ L → vecNorm (resAdj γ st₁ v ystar m - resAdj γ st₂ v ystar m) ≤ Bg * nδ := by
    intro m hm
    unfold resAdj
    have hsum_le : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => L - (L - m) ≤ ℓ.val), resLayerNorm δ ℓ ≤
        ∑ ℓ : Fin L, resLayerNorm δ ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        resLayerNorm_nonneg _ _
    have hcs := sum_layerNorm_div_sqrt_le hL δ
    have hCg1_nn : 0 ≤ Cg1 := by dsimp only [Cg1]; positivity
    have hCg2_nn : 0 ≤ Cg2 := by dsimp only [Cg2]; positivity
    have hkl : ((L - m : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one hLp]; exact_mod_cast Nat.sub_le L m
    calc _ ≤ (1 + 1 / (4 * (L : ℝ))) ^ (L - m) *
            (Bu * nδ + Cg1 * (γ * ∑ ℓ : Fin L, resLayerNorm δ ℓ) + 1 * Cg2 * nδ) := by
          refine (hadj_ind (L - m) (Nat.sub_le L m)).trans ?_
          have hsum_bd : Cg1 * γ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L => L - (L - m) ≤ ℓ.val),
              resLayerNorm δ ℓ ≤ Cg1 * (γ * ∑ ℓ : Fin L, resLayerNorm δ ℓ) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hγ_nn) hCg1_nn
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hsum_bd)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkl hCg2_nn)
              (resStateNorm_nonneg δ))) (by positivity)
      _ ≤ 2 * (Bu * nδ + Cg1 * nδ + Cg2 * nδ) := by
          rw [one_mul]
          exact mul_le_mul (one_add_inv_four_L_pow_le hL (Nat.sub_le L m))
            (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs hCg1_nn)) le_rfl)
            (add_nonneg (add_nonneg (mul_nonneg hBu_pos.le hnδ_nn)
              (mul_nonneg hCg1_nn (mul_nonneg hγ_nn (Finset.sum_nonneg fun _ _ => resLayerNorm_nonneg _ _))))
              (mul_nonneg hCg2_nn hnδ_nn)) (by norm_num)
      _ = Bg * nδ := by dsimp only [Bg]; ring
  -- Step 3: Per-layer gradient matrix differences `≤ Cp * γ * nδ`.
  have houter_d : ∀ (a₁ a₂ b₁ b₂ : Fin d → ℝ) (A B C D : ℝ),
      vecNorm a₁ ≤ A → vecNorm b₂ ≤ B → vecNorm (a₁ - a₂) ≤ C → vecNorm (b₁ - b₂) ≤ D →
      matFrob (outerMat a₁ b₁ - outerMat a₂ b₂) ≤ A * D + C * B := by
    intro a₁ a₂ b₁ b₂ A B C D ha1 hb2 hac hbd
    have hrew : outerMat a₁ b₁ - outerMat a₂ b₂ = outerMat a₁ (b₁ - b₂) + outerMat (a₁ - a₂) b₂ := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, outerMat, Matrix.of_apply,
        Pi.sub_apply]; ring
    rw [hrew]
    calc _ ≤ matFrob (outerMat a₁ (b₁ - b₂)) + matFrob (outerMat (a₁ - a₂) b₂) :=
          matFrob_add_le _ _
      _ = vecNorm a₁ * vecNorm (b₁ - b₂) + vecNorm (a₁ - a₂) * vecNorm b₂ := by
          rw [matFrob_outer, matFrob_outer]
      _ ≤ A * D + C * B :=
          add_le_add
            (mul_le_mul ha1 hbd (vecNorm_nonneg _) ((vecNorm_nonneg _).trans ha1))
            (mul_le_mul hac hb2 (vecNorm_nonneg _) ((vecNorm_nonneg _).trans hac))
  have hlayer_grad_d : ∀ ℓ : Fin L,
      resLayerNormSq (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar) ℓ ≤
        4 * (Cp * γ * nδ) ^ 2 := fun ℓ => by
    have hm1 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h1 ℓ
    have hm2 := resBall_matrix_bounds hL hM hr.le hr8 hQ0 hK0 h2 ℓ
    have hdℓ_le : resLayerNorm δ ℓ ≤ nδ := resLayerNorm_le_stateNorm δ ℓ
    have hdℓ := matFrob_le_layerNorm δ ℓ
    let u₁ := resSeq γ st₁ v ℓ.val; let u₂ := resSeq γ st₂ v ℓ.val
    let g₁ := resAdj γ st₁ v ystar (ℓ.val + 1); let g₂ := resAdj γ st₂ v ystar (ℓ.val + 1)
    let q₁ := (st₁.WQ ℓ).mulVec u₁; let q₂ := (st₂.WQ ℓ).mulVec u₂
    let kk₁ := (st₁.WK ℓ).mulVec u₁; let kk₂ := (st₂.WK ℓ).mulVec u₂
    let τ₁ := Real.tanh (dotProduct q₁ kk₁); let τ₂ := Real.tanh (dotProduct q₂ kk₂)
    let w₁ := (1 + st₁.WM ℓ).mulVec ((st₁.WV ℓ).mulVec u₁)
    let w₂ := (1 + st₂.WM ℓ).mulVec ((st₂.WV ℓ).mulVec u₂)
    let c₁ := (1 - τ₁ ^ 2) * dotProduct g₁ w₁
    let c₂ := (1 - τ₂ ^ 2) * dotProduct g₂ w₂
    have hBg_nn : 0 ≤ Bg := by dsimp only [Bg, Cg1, Cg2]; positivity
    have hCc_nn : 0 ≤ Cc := by dsimp only [Cc]; positivity
    have hCp_nn : 0 ≤ Cp := by dsimp only [Cp]; positivity
    have hu_d : vecNorm (u₁ - u₂) ≤ Bu * nδ := hfwd_bd ℓ.val ℓ.isLt.le
    have hg_d : vecNorm (g₁ - g₂) ≤ Bg * nδ := hadj_bd (ℓ.val + 1) (by omega)
    have hg1_bd : vecNorm g₁ ≤ 2 * G :=
      (ha1 (ℓ.val + 1) (by omega)).1.trans (mul_le_mul_of_nonneg_left hgL1_bd (by norm_num))
    have hg2_bd : vecNorm g₂ ≤ 2 * G :=
      (ha2 (ℓ.val + 1) (by omega)).1.trans (mul_le_mul_of_nonneg_left hgL2_bd (by norm_num))
    have hu1_bd : vecNorm u₁ ≤ U := (hf1.1 ℓ.val ℓ.isLt.le).1
    have hu2_bd : vecNorm u₂ ≤ U := (hf2.1 ℓ.val ℓ.isLt.le).1
    have hτ_d : |τ₁ - τ₂| ≤ (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ := by
      have := (abs_tanh_sub_le _ _).trans (hτ_diff ℓ)
      have := mul_le_mul_of_nonneg_left hdℓ_le (by positivity : 0 ≤ 2 * Q * U ^ 2)
      have := mul_le_mul_of_nonneg_left hu_d (by positivity : 0 ≤ 2 * Q ^ 2 * U)
      linarith
    have hw_d : vecNorm (w₁ - w₂) ≤ (2 * U + 2 * Bu) * nδ := by
      have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 2 := by
        have := (div_le_self hr.le hsqL1).trans hr8; linarith only [this]
      have h1w := mul_le_mul_of_nonneg_left hdℓ_le (by positivity : 0 ≤ 2 * U)
      have h2w := mul_le_mul hr1 hu_d (vecNorm_nonneg _) (by norm_num)
      linarith only [hw_diff ℓ, h1w, h2w, show (2 * U) * nδ + 2 * (Bu * nδ) = (2 * U + 2 * Bu) * nδ by ring]
    have hw1_bd : vecNorm w₁ ≤ 2 * U := by
      have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 2 := by
        have := (div_le_self hr.le hsqL1).trans hr8; linarith only [this]
      exact (hf1.2 ℓ).2.2.2.2.trans (mul_le_mul_of_nonneg_right hr1 hU.le)
    have hw2_bd : vecNorm w₂ ≤ 2 * U := by
      have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 2 := by
        have := (div_le_self hr.le hsqL1).trans hr8; linarith only [this]
      exact (hf2.2 ℓ).2.2.2.2.trans (mul_le_mul_of_nonneg_right hr1 hU.le)
    have hq_d : vecNorm (q₁ - q₂) ≤ (U + Q * Bu) * nδ := by
      have hbase := (hmat_diff (st₁.WQ ℓ) (st₂.WQ ℓ) u₁ u₂ hu2_bd hm1.1).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hdℓ.1.trans hdℓ_le) hU.le)
          (mul_le_mul_of_nonneg_left hu_d hQpos.le))
      linarith only [hbase, show nδ * U + Q * (Bu * nδ) = (U + Q * Bu) * nδ by ring]
    have hk_d : vecNorm (kk₁ - kk₂) ≤ (U + Q * Bu) * nδ := by
      have hbase := (hmat_diff (st₁.WK ℓ) (st₂.WK ℓ) u₁ u₂ hu2_bd hm1.2.1).trans
        (add_le_add (mul_le_mul_of_nonneg_right (hdℓ.2.1.trans hdℓ_le) hU.le)
          (mul_le_mul_of_nonneg_left hu_d hQpos.le))
      linarith only [hbase, show nδ * U + Q * (Bu * nδ) = (U + Q * Bu) * nδ by ring]
    have hc_d : |c₁ - c₂| ≤ Cc * nδ := by
      have hrew : c₁ - c₂ =
          ((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁ +
          (1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁ +
          (1 - τ₂ ^ 2) * dotProduct g₂ (w₁ - w₂) := by
        dsimp only [c₁, c₂]; simp only [sub_dotProduct, dotProduct_sub]; ring
      have htri : |c₁ - c₂| ≤
          |(1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)| * |dotProduct g₁ w₁| +
          (1 - τ₂ ^ 2) * |dotProduct (g₁ - g₂) w₁| +
          (1 - τ₂ ^ 2) * |dotProduct g₂ (w₁ - w₂)| := by
        rw [hrew]
        have ha1 := abs_add_le
          (((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁ + (1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁)
          ((1 - τ₂ ^ 2) * dotProduct g₂ (w₁ - w₂))
        have ha2 := abs_add_le
          (((1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)) * dotProduct g₁ w₁)
          ((1 - τ₂ ^ 2) * dotProduct (g₁ - g₂) w₁)
        have hτ2_nn : 0 ≤ 1 - τ₂ ^ 2 := one_sub_tanh_sq_nonneg _
        simp only [abs_mul, abs_of_nonneg hτ2_nn] at ha1 ha2
        linarith only [ha1, ha2]
      have h1_c : |(1 - τ₁ ^ 2) - (1 - τ₂ ^ 2)| * |dotProduct g₁ w₁| ≤
          (10 * Q * U ^ 3 + 10 * Q ^ 2 * U ^ 2 * Bu) * G * nδ := by
        have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 5 / 4 := by
          have := (div_le_self hr.le hsqL1).trans hr8; linarith
        have hw1' : vecNorm w₁ ≤ (5 / 4) * U :=
          (hf1.2 ℓ).2.2.2.2.trans (mul_le_mul_of_nonneg_right hr1 hU.le)
        calc _ ≤ (2 * |dotProduct q₁ kk₁ - dotProduct q₂ kk₂|) * ((2 * G) * ((5 / 4) * U)) :=
              mul_le_mul (abs_sechSq_sub_le _ _)
                ((abs_dotProduct_le _ _).trans (mul_le_mul hg1_bd hw1' (vecNorm_nonneg _) (by positivity)))
                (abs_nonneg _) (by positivity)
          _ ≤ (2 * (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ) * ((5 / 2) * U * G) := by
              refine mul_le_mul ?_ (le_of_eq (by ring)) (by positivity)
                (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity) (by positivity))) hnδ_nn)
              have hbase := hτ_diff ℓ
              have h1t := mul_le_mul_of_nonneg_left hdℓ_le (by positivity : 0 ≤ 2 * Q * U ^ 2)
              have h2t := mul_le_mul_of_nonneg_left hu_d (by positivity : 0 ≤ 2 * Q ^ 2 * U)
              linarith only [hbase, h1t, h2t,
                show 2 * ((2 * Q * U ^ 2) * nδ + (2 * Q ^ 2 * U) * (Bu * nδ)) =
                  2 * (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ by ring]
          _ = _ := by ring
      have h2_c : (1 - τ₂ ^ 2) * |dotProduct (g₁ - g₂) w₁| ≤ 2 * U * Bg * nδ :=
        (mul_le_mul (one_sub_tanh_sq_le_one _)
          ((abs_dotProduct_le _ _).trans (mul_le_mul hg_d hw1_bd (vecNorm_nonneg _) (mul_nonneg hBg_nn hnδ_nn)))
          (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hw_d' : vecNorm (w₁ - w₂) ≤ (2 * U + Bu) * nδ := by
        have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 1 := by
          have := (div_le_self hr.le hsqL1).trans hr8; linarith only [this]
        have h1w := mul_le_mul_of_nonneg_left hdℓ_le (by positivity : 0 ≤ 2 * U)
        have h2w := mul_le_mul hr1 hu_d (vecNorm_nonneg _) (by norm_num)
        linarith only [hw_diff ℓ, h1w, h2w, show (2 * U) * nδ + 1 * (Bu * nδ) = (2 * U + Bu) * nδ by ring]
      have h3_c' : (1 - τ₂ ^ 2) * |dotProduct g₂ (w₁ - w₂)| ≤ (4 * U + 2 * Bu) * G * nδ :=
        (mul_le_mul (one_sub_tanh_sq_le_one _)
          ((abs_dotProduct_le _ _).trans (mul_le_mul hg2_bd hw_d' (vecNorm_nonneg _) (by positivity)))
          (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      have hbu_nn : 0 ≤ Bu * G * nδ := mul_nonneg (mul_nonneg hBu_pos.le hGpos.le) hnδ_nn
      linarith only [htri, h1_c, h2_c, h3_c', hbu_nn,
        show (10 * Q * U ^ 3 + 10 * Q ^ 2 * U ^ 2 * Bu) * G * nδ + 2 * U * Bg * nδ +
          (4 * U + 2 * Bu) * G * nδ + Bu * G * nδ = Cc * nδ by dsimp only [Cc]; ring]
    have hc2_bd : |c₂| ≤ 3 * U * G := by
      dsimp only [c₂]; rw [abs_mul, abs_of_nonneg (one_sub_tanh_sq_nonneg _)]
      have hr1 : (5 / 4) * (r / Real.sqrt (L : ℝ)) ≤ 3 / 2 := by
        have := (div_le_self hr.le hsqL1).trans hr8; linarith
      calc _ ≤ 1 * ((2 * G) * ((3 / 2) * U)) :=
            mul_le_mul (one_sub_tanh_sq_le_one _)
              ((abs_dotProduct_le _ _).trans (mul_le_mul hg2_bd
                ((hf2.2 ℓ).2.2.2.2.trans (mul_le_mul_of_nonneg_right hr1 hU.le))
                (vecNorm_nonneg _) (by positivity))) (abs_nonneg _) (by norm_num)
        _ = 3 * U * G := by ring
    -- General helper for `matFrob (γ • (α₁ • A₁ - α₂ • A₂))`.
    have hsc_d : ∀ (α₁ α₂ : ℝ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℝ) (da dA aM αM : ℝ),
        |α₁ - α₂| ≤ da → |α₂| ≤ αM → matFrob A₁ ≤ aM → matFrob (A₁ - A₂) ≤ dA →
        da * aM + αM * dA ≤ Cp * nδ →
        matFrob (γ • (α₁ • A₁ - α₂ • A₂)) ≤ Cp * γ * nδ := by
      intro α₁ α₂ A₁ A₂ da dA aM αM hda hαM haM hdA htot
      have hrew : α₁ • A₁ - α₂ • A₂ = (α₁ - α₂) • A₁ + α₂ • (A₁ - A₂) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [matFrob_smul, abs_of_nonneg hγ_nn, hrew]
      calc γ * matFrob ((α₁ - α₂) • A₁ + α₂ • (A₁ - A₂))
          ≤ γ * (|α₁ - α₂| * matFrob A₁ + |α₂| * matFrob (A₁ - A₂)) := by
            refine mul_le_mul_of_nonneg_left ?_ hγ_nn
            have := matFrob_add_le ((α₁ - α₂) • A₁) (α₂ • (A₁ - A₂))
            rw [matFrob_smul, matFrob_smul] at this; exact this
        _ ≤ γ * (da * aM + αM * dA) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul hda haM (matFrob_nonneg _) ((abs_nonneg _).trans hda))
              (mul_le_mul hαM hdA (matFrob_nonneg _) ((abs_nonneg _).trans hαM))) hγ_nn
        _ ≤ γ * (Cp * nδ) := mul_le_mul_of_nonneg_left htot hγ_nn
        _ = Cp * γ * nδ := by ring
    have hsmul_d : ∀ (α : ℝ) (M : Matrix (Fin d) (Fin d) ℝ),
        γ • (α • M) = (γ * α) • M := fun α M => by rw [smul_smul]
    -- `WQ`
    have hWQ_d : matFrob ((resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WQ ℓ) ≤ Cp * γ * nδ := by
      have heq_m : (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WQ ℓ =
          γ • (c₁ • outerMat kk₁ u₁ - c₂ • outerMat kk₂ u₂) := by
        ext i j
        simp only [ResMatState.sub_WQ, resMatGrad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          u₁, u₂, g₁, g₂, q₁, q₂, kk₁, kk₂, τ₁, τ₂, w₁, w₂, c₁, c₂]; ring
      have htot_c : Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U) ≤ Cp := by
        dsimp only [Cp]
        have hnn1 : 0 ≤ (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G := by
          have ha : 0 ≤ Q * U ^ 3 := mul_nonneg hQpos.le (pow_nonneg hU.le 3)
          have hb : 0 ≤ Q ^ 2 * U ^ 2 * Bu := mul_nonneg (mul_nonneg (sq_nonneg Q) (sq_nonneg U)) hBu_pos.le
          exact mul_nonneg (by linarith only [ha, hb, hU.le, hBu_pos.le]) hGpos.le
        have hnn2 : 0 ≤ 2 * Bg * U := mul_nonneg (mul_nonneg (by norm_num) hBg_nn) hU.le
        linarith only [hnn1, hnn2,
          show Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U) =
            Cc * Q * U ^ 2 + 3 * U * G * (U + Q * Bu) * U + 3 * U * G * Q * U * Bu by ring]
      rw [heq_m]
      exact hsc_d c₁ c₂ (outerMat kk₁ u₁) (outerMat kk₂ u₂) (Cc * nδ)
        ((Q * U * Bu + (U + Q * Bu) * U) * nδ) (Q * U ^ 2) (3 * U * G) hc_d hc2_bd
        (by rw [matFrob_outer]; calc _ ≤ (Q * U) * U := mul_le_mul (hf1.2 ℓ).2.2.2.1 hu1_bd (vecNorm_nonneg _) (by positivity)
          _ = Q * U ^ 2 := by ring)
        ((houter_d kk₁ kk₂ u₁ u₂ (Q * U) U ((U + Q * Bu) * nδ) (Bu * nδ)
          (hf1.2 ℓ).2.2.2.1 hu2_bd hk_d hu_d).trans_eq (by ring))
        (by
          calc (Cc * nδ) * (Q * U ^ 2) + (3 * U * G) * ((Q * U * Bu + (U + Q * Bu) * U) * nδ)
              = (Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U)) * nδ := by ring
            _ ≤ Cp * nδ := mul_le_mul_of_nonneg_right htot_c hnδ_nn)
    -- `WK`
    have hWK_d : matFrob ((resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WK ℓ) ≤ Cp * γ * nδ := by
      have heq_m : (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WK ℓ =
          γ • (c₁ • outerMat q₁ u₁ - c₂ • outerMat q₂ u₂) := by
        ext i j
        simp only [ResMatState.sub_WK, resMatGrad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          u₁, u₂, g₁, g₂, q₁, q₂, kk₁, kk₂, τ₁, τ₂, w₁, w₂, c₁, c₂]; ring
      have htot_c : Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U) ≤ Cp := by
        dsimp only [Cp]
        have hnn1 : 0 ≤ (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G := by
          have ha : 0 ≤ Q * U ^ 3 := mul_nonneg hQpos.le (pow_nonneg hU.le 3)
          have hb : 0 ≤ Q ^ 2 * U ^ 2 * Bu := mul_nonneg (mul_nonneg (sq_nonneg Q) (sq_nonneg U)) hBu_pos.le
          exact mul_nonneg (by linarith only [ha, hb, hU.le, hBu_pos.le]) hGpos.le
        have hnn2 : 0 ≤ 2 * Bg * U := mul_nonneg (mul_nonneg (by norm_num) hBg_nn) hU.le
        linarith only [hnn1, hnn2,
          show Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U) =
            Cc * Q * U ^ 2 + 3 * U * G * (U + Q * Bu) * U + 3 * U * G * Q * U * Bu by ring]
      rw [heq_m]
      exact hsc_d c₁ c₂ (outerMat q₁ u₁) (outerMat q₂ u₂) (Cc * nδ)
        ((Q * U * Bu + (U + Q * Bu) * U) * nδ) (Q * U ^ 2) (3 * U * G) hc_d hc2_bd
        (by rw [matFrob_outer]; calc _ ≤ (Q * U) * U := mul_le_mul (hf1.2 ℓ).2.2.1 hu1_bd (vecNorm_nonneg _) (by positivity)
          _ = Q * U ^ 2 := by ring)
        ((houter_d q₁ q₂ u₁ u₂ (Q * U) U ((U + Q * Bu) * nδ) (Bu * nδ)
          (hf1.2 ℓ).2.2.1 hu2_bd hq_d hu_d).trans_eq (by ring))
        (by
          calc (Cc * nδ) * (Q * U ^ 2) + (3 * U * G) * ((Q * U * Bu + (U + Q * Bu) * U) * nδ)
              = (Cc * (Q * U ^ 2) + 3 * U * G * (Q * U * Bu + (U + Q * Bu) * U)) * nδ := by ring
            _ ≤ Cp * nδ := mul_le_mul_of_nonneg_right htot_c hnδ_nn)
    -- `WV`
    have hWV_d : matFrob ((resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WV ℓ) ≤ Cp * γ * nδ := by
      have hm1g_bd : vecNorm ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) ≤ (5 / 2) * G := by
        have ht : (1 + st₁.WM ℓ)ᵀ = 1 + (st₁.WM ℓ)ᵀ := transpose_one_add (st₁.WM ℓ)
        rw [ht]
        exact (vecNorm_one_add_mulVec_le _ _).trans (by
          rw [matFrob_transpose]
          exact (mul_le_mul hm1.2.2.2.2.1 hg1_bd (vecNorm_nonneg _) (by norm_num)).trans_eq (by ring))
      have hmg_d : vecNorm ((1 + st₁.WM ℓ)ᵀ.mulVec g₁ - (1 + st₂.WM ℓ)ᵀ.mulVec g₂) ≤
          (2 * G + (5 / 4) * Bg) * nδ := by
        have hMsub : (1 + st₁.WM ℓ)ᵀ - (1 + st₂.WM ℓ)ᵀ = (st₁.WM ℓ - st₂.WM ℓ)ᵀ := by ext i j; simp
        have hrew : (1 + st₁.WM ℓ)ᵀ.mulVec g₁ - (1 + st₂.WM ℓ)ᵀ.mulVec g₂ =
            (st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂ + (1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂) := by
          rw [← hMsub, Matrix.sub_mulVec, Matrix.mulVec_sub]; abel
        rw [hrew]
        have ht : (1 + st₁.WM ℓ)ᵀ = 1 + (st₁.WM ℓ)ᵀ := transpose_one_add (st₁.WM ℓ)
        have hp1 : vecNorm ((st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂) ≤ 2 * G * nδ :=
          (vecNorm_mulVec_le _ _).trans (by
            rw [matFrob_transpose]
            exact (mul_le_mul (hdℓ.2.2.2.trans hdℓ_le) hg2_bd (vecNorm_nonneg _)
              (resStateNorm_nonneg δ)).trans_eq (by ring))
        have hp2 : vecNorm ((1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂)) ≤ (5 / 4) * Bg * nδ := by
          rw [ht]
          exact (vecNorm_one_add_mulVec_le _ _).trans (by
            rw [matFrob_transpose]
            exact (mul_le_mul hm1.2.2.2.2.1 hg_d (vecNorm_nonneg _) (by norm_num)).trans_eq
              (by ring))
        have ht' := vecNorm_add_le ((st₁.WM ℓ - st₂.WM ℓ)ᵀ.mulVec g₂) ((1 + st₁.WM ℓ)ᵀ.mulVec (g₁ - g₂))
        linarith only [ht', hp1, hp2,
          show 2 * G * nδ + (5 / 4) * Bg * nδ = (2 * G + (5 / 4) * Bg) * nδ by ring]
      have heq_m : (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WV ℓ =
          γ • (τ₁ • outerMat ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) u₁ -
               τ₂ • outerMat ((1 + st₂.WM ℓ)ᵀ.mulVec g₂) u₂) := by
        ext i j
        simp only [ResMatState.sub_WV, resMatGrad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          u₁, u₂, g₁, g₂, q₁, q₂, kk₁, kk₂, τ₁, τ₂]; ring
      have htot_c : (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * ((5 / 2) * G * U) +
          1 * ((5 / 2) * G * Bu + (2 * G + (5 / 4) * Bg) * U) ≤ Cp := by
        dsimp only [Cp]
        have hnn_rest : 0 ≤ Cc * Q * U ^ 2 + 3 * U * G * (U + Q * Bu) * U +
            3 * U * G * Q * U * Bu :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCc_nn hQpos.le) (sq_nonneg U))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.le) hGpos.le)
              (add_nonneg hU.le (mul_nonneg hQpos.le hBu_pos.le))) hU.le))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.le) hGpos.le)
              hQpos.le) hU.le) hBu_pos.le)
        have hnn1 : 0 ≤ U * G := mul_nonneg hU.le hGpos.le
        have hnn2 : 0 ≤ Bu * G := mul_nonneg hBu_pos.le hGpos.le
        have hnn3 : 0 ≤ Bg * U := mul_nonneg hBg_nn hU.le
        linarith only [hnn_rest, hnn1, hnn2, hnn3,
          show (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * ((5 / 2) * G * U) +
            1 * ((5 / 2) * G * Bu + (2 * G + (5 / 4) * Bg) * U) =
            (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu) * G + 2 * (U * G) +
              (5 / 2) * (Bu * G) + (5 / 4) * (Bg * U) by ring,
          show (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G + 2 * Bg * U =
            (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu) * G + 3 * (U * G) +
              3 * (Bu * G) + 2 * (Bg * U) by ring]
      rw [heq_m]
      exact hsc_d τ₁ τ₂
        (outerMat ((1 + st₁.WM ℓ)ᵀ.mulVec g₁) u₁) (outerMat ((1 + st₂.WM ℓ)ᵀ.mulVec g₂) u₂)
        ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ)
        (((5 / 2) * G * Bu + (2 * G + (5 / 4) * Bg) * U) * nδ)
        ((5 / 2) * G * U) 1 hτ_d (abs_tanh_le_one _)
        (by
          rw [matFrob_outer]
          exact mul_le_mul hm1g_bd hu1_bd (vecNorm_nonneg _) (mul_nonneg (by norm_num) hGpos.le))
        ((houter_d _ _ u₁ u₂ ((5 / 2) * G) U ((2 * G + (5 / 4) * Bg) * nδ) (Bu * nδ)
          hm1g_bd hu2_bd hmg_d hu_d).trans_eq (by ring))
        (by
          calc ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ) * ((5 / 2) * G * U) +
                1 * (((5 / 2) * G * Bu + (2 * G + (5 / 4) * Bg) * U) * nδ)
              = ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * ((5 / 2) * G * U) +
                1 * ((5 / 2) * G * Bu + (2 * G + (5 / 4) * Bg) * U)) * nδ := by ring
            _ ≤ Cp * nδ := mul_le_mul_of_nonneg_right htot_c hnδ_nn)
    -- `WM`
    have hWM_d : matFrob ((resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WM ℓ) ≤ Cp * γ * nδ := by
      have hvu1_bd : vecNorm ((st₁.WV ℓ).mulVec u₁) ≤ U :=
        (vecNorm_mulVec_le _ _).trans
          ((mul_le_mul ((hm1.2.2.1.trans (div_le_self hr.le hsqL1)).trans (by linarith only [hr8])) hu1_bd
            (vecNorm_nonneg _) (by norm_num)).trans_eq (one_mul U))
      have hvu2_bd : vecNorm ((st₂.WV ℓ).mulVec u₂) ≤ U :=
        (vecNorm_mulVec_le _ _).trans
          ((mul_le_mul ((hm2.2.2.1.trans (div_le_self hr.le hsqL1)).trans (by linarith only [hr8])) hu2_bd
            (vecNorm_nonneg _) (by norm_num)).trans_eq (one_mul U))
      have hvu_d : vecNorm ((st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂) ≤ (U + Bu) * nδ := by
        have hrew : (st₁.WV ℓ).mulVec u₁ - (st₂.WV ℓ).mulVec u₂ =
            (st₁.WV ℓ).mulVec (u₁ - u₂) + (st₁.WV ℓ - st₂.WV ℓ).mulVec u₂ := by
          rw [Matrix.mulVec_sub, Matrix.sub_mulVec]; abel
        rw [hrew]
        have hr1 : r / Real.sqrt (L : ℝ) ≤ 1 := (div_le_self hr.le hsqL1).trans (by linarith only [hr8])
        calc _ ≤ matFrob (st₁.WV ℓ) * vecNorm (u₁ - u₂) +
                 matFrob (st₁.WV ℓ - st₂.WV ℓ) * vecNorm u₂ :=
              (vecNorm_add_le _ _).trans (add_le_add (vecNorm_mulVec_le _ _) (vecNorm_mulVec_le _ _))
          _ ≤ 1 * (Bu * nδ) + nδ * U :=
              add_le_add (mul_le_mul (hm1.2.2.1.trans hr1) hu_d (vecNorm_nonneg _) (by norm_num))
                (mul_le_mul (hdℓ.2.2.1.trans hdℓ_le) hu2_bd (vecNorm_nonneg _) hnδ_nn)
          _ = _ := by ring
      have heq_m : (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar).WM ℓ =
          γ • (τ₁ • outerMat g₁ ((st₁.WV ℓ).mulVec u₁) -
               τ₂ • outerMat g₂ ((st₂.WV ℓ).mulVec u₂)) := by
        ext i j
        simp only [ResMatState.sub_WM, resMatGrad, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          u₁, u₂, g₁, g₂, q₁, q₂, kk₁, kk₂, τ₁, τ₂]; ring
      have htot_c : (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * (2 * G * U) +
          1 * (2 * G * (U + Bu) + Bg * U) ≤ Cp := by
        dsimp only [Cp]
        have hnn_rest : 0 ≤ Cc * Q * U ^ 2 + 3 * U * G * (U + Q * Bu) * U +
            3 * U * G * Q * U * Bu :=
          add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCc_nn hQpos.le) (sq_nonneg U))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.le) hGpos.le)
              (add_nonneg hU.le (mul_nonneg hQpos.le hBu_pos.le))) hU.le))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.le) hGpos.le)
              hQpos.le) hU.le) hBu_pos.le)
        have hnn0 : 0 ≤ Q * U ^ 3 * G := mul_nonneg (mul_nonneg hQpos.le (pow_nonneg hU.le 3)) hGpos.le
        have hnn0' : 0 ≤ Q ^ 2 * U ^ 2 * Bu * G :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Q) (sq_nonneg U)) hBu_pos.le) hGpos.le
        have hnn1 : 0 ≤ U * G := mul_nonneg hU.le hGpos.le
        have hnn2 : 0 ≤ Bu * G := mul_nonneg hBu_pos.le hGpos.le
        have hnn3 : 0 ≤ Bg * U := mul_nonneg hBg_nn hU.le
        linarith only [hnn_rest, hnn0, hnn0', hnn1, hnn2, hnn3,
          show (2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * (2 * G * U) +
            1 * (2 * G * (U + Bu) + Bg * U) =
            4 * (Q * U ^ 3 * G) + 4 * (Q ^ 2 * U ^ 2 * Bu * G) +
              2 * (U * G) + 2 * (Bu * G) + Bg * U by ring,
          show (5 * Q * U ^ 3 + 5 * Q ^ 2 * U ^ 2 * Bu + 3 * U + 3 * Bu) * G + 2 * Bg * U =
            5 * (Q * U ^ 3 * G) + 5 * (Q ^ 2 * U ^ 2 * Bu * G) +
              3 * (U * G) + 3 * (Bu * G) + 2 * (Bg * U) by ring]
      rw [heq_m]
      exact hsc_d τ₁ τ₂
        (outerMat g₁ ((st₁.WV ℓ).mulVec u₁)) (outerMat g₂ ((st₂.WV ℓ).mulVec u₂))
        ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ)
        ((2 * G * (U + Bu) + Bg * U) * nδ)
        (2 * G * U) 1 hτ_d (abs_tanh_le_one _)
        (by
          rw [matFrob_outer]
          exact mul_le_mul hg1_bd hvu1_bd (vecNorm_nonneg _) (mul_nonneg (by norm_num) hGpos.le))
        ((houter_d g₁ g₂ _ _ (2 * G) U (Bg * nδ) ((U + Bu) * nδ)
          hg1_bd hvu2_bd hg_d hvu_d).trans_eq (by ring))
        (by
          calc ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * nδ) * (2 * G * U) +
                1 * ((2 * G * (U + Bu) + Bg * U) * nδ)
              = ((2 * Q * U ^ 2 + 2 * Q ^ 2 * U * Bu) * (2 * G * U) +
                1 * (2 * G * (U + Bu) + Bg * U)) * nδ := by ring
            _ ≤ Cp * nδ := mul_le_mul_of_nonneg_right htot_c hnδ_nn)
    have hsq : ∀ M : Matrix (Fin d) (Fin d) ℝ, matFrob M ≤ Cp * γ * nδ →
        matFrobSq M ≤ (Cp * γ * nδ) ^ 2 := fun M hM' => by
      rw [← matFrob_sq]; exact pow_le_pow_left₀ (matFrob_nonneg _) hM' 2
    unfold resLayerNormSq
    linarith [hsq _ hWQ_d, hsq _ hWK_d, hsq _ hWV_d, hsq _ hWM_d]
  have hsq_all : resStateNormSq (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar) ≤
      (d61Lsm M₀ nv * nδ) ^ 2 := by
    calc resStateNormSq (resMatGrad γ st₁ v ystar - resMatGrad γ st₂ v ystar)
        ≤ ∑ _ℓ : Fin L, 4 * (Cp * γ * nδ) ^ 2 := Finset.sum_le_sum fun ℓ _ => hlayer_grad_d ℓ
      _ = (L : ℝ) * (4 * (Cp * γ * nδ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * Cp * nδ) ^ 2 := by
          have hγsq : γ ^ 2 = 1 / (L : ℝ) := by
            dsimp only [γ]; rw [one_div_pow, Real.sq_sqrt hLp.le]
          calc (L : ℝ) * (4 * (Cp * γ * nδ) ^ 2)
              = ((L : ℝ) * γ ^ 2) * (2 * Cp * nδ) ^ 2 := by ring
            _ = (2 * Cp * nδ) ^ 2 := by rw [hγsq]; field_simp [hLp.ne']
      _ = (d61Lsm M₀ nv * nδ) ^ 2 := by rfl
  have hrhs_nn : 0 ≤ d61Lsm M₀ nv * nδ := by
    have : 0 < d61Lsm M₀ nv := (d61_consts_pos hβ hM hnv).2.2.2.2.2.2.2.2.2.2.1
    exact mul_nonneg this.le (resStateNorm_nonneg δ)
  rw [← resStateNorm_sq] at hsq_all
  exact le_of_sq_le_sq hsq_all hrhs_nn

/-- Exact smoothness descent lemma along the straight segment `st₁ → st₁ - η • grad st₁` inside
`InResBall st₀ r`. -/
private lemma resMatNetLoss_descent_on_ball {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    {st₀ st₁ : ResMatState L d} {v ystar : Fin d → ℝ} {β_min M₀ η : ℝ}
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hy : vecNorm ystar ≤ 2 * vecNorm v) (hη : 0 ≤ η)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (h1 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) st₁)
    (h2 : InResBall st₀ (d61R β_min M₀ (vecNorm v)) (st₁ - η • resMatGrad (1 / Real.sqrt (L : ℝ)) st₁ v ystar)) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let g := resMatGrad γ st₁ v ystar
    resMatNetLoss γ L s (st₁ - η • g) v ystar ≤
      resMatNetLoss γ L s st₁ v ystar -
        η * (1 - η * d61Lsm M₀ (vecNorm v) / 2) * resStateNormSq g := by
  intro γ g
  let dst := (-1 : ℝ) • g
  let φ : ℝ → ℝ := fun t => resMatNetLoss γ L s (st₁ + t • dst) v ystar
  let ψ : ℝ → ℝ := fun t =>
    φ t - φ 0 + t * resStateNormSq g - (d61Lsm M₀ (vecNorm v) / 2) * t ^ 2 * resStateNormSq g
  have hshift : ∀ t h : ℝ, st₁ + (t + h) • dst = (st₁ + t • dst) + h • dst := fun t h => by
    ext ℓ i j <;> simp [add_mul, add_assoc]
  have hφd : ∀ t : ℝ, HasDerivAt φ (resStateInner (resMatGrad γ (st₁ + t • dst) v ystar) dst) t :=
    fun t => by
      have hd0 := hasDerivAt_resMatNetLoss_dir hK hs γ (st₁ + t • dst) dst v ystar
      have hsub : HasDerivAt (fun x : ℝ => x - t) 1 t := (hasDerivAt_id t).sub_const t
      have hc := hd0.comp_of_eq t hsub (sub_self t).symm
      have heq : ((fun x : ℝ => resMatNetLoss γ L s ((st₁ + t • dst) + x • dst) v ystar) ∘ (fun x : ℝ => x - t)) = φ := by
        funext x; dsimp only [Function.comp_def, φ]; rw [← hshift, add_sub_cancel]
      simpa [heq] using hc
  have hψd : ∀ t : ℝ,
      HasDerivAt ψ
        (resStateInner (resMatGrad γ (st₁ + t • dst) v ystar - g) dst -
          d61Lsm M₀ (vecNorm v) * t * resStateNormSq g) t := fun t => by
    have h1' : HasDerivAt (fun x => φ x - φ 0)
        (resStateInner (resMatGrad γ (st₁ + t • dst) v ystar) dst) t := (hφd t).sub_const _
    have h2' : HasDerivAt (fun x => x * resStateNormSq g) (resStateNormSq g) t := by
      simpa using (hasDerivAt_id t).mul_const (resStateNormSq g)
    have h3' : HasDerivAt (fun x => (d61Lsm M₀ (vecNorm v) / 2) * x ^ 2 * resStateNormSq g)
        (d61Lsm M₀ (vecNorm v) * t * resStateNormSq g) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (d61Lsm M₀ (vecNorm v) / 2)).mul_const
        (resStateNormSq g)) using 1; ring
    convert (h1'.add h2').sub h3' using 1
    rw [resStateInner_sub_left, resStateInner_neg_right, resStateInner_neg_right, resStateInner_self]; ring
  have hψ_nonpos : ∀ t ∈ Set.Icc 0 η,
      resStateInner (resMatGrad γ (st₁ + t • dst) v ystar - g) dst -
        d61Lsm M₀ (vecNorm v) * t * resStateNormSq g ≤ 0 := fun t ht => by
    have hbt : InResBall st₀ (d61R β_min M₀ (vecNorm v)) (st₁ + t • dst) := by
      by_cases hη0 : η = 0
      · have ht0 : t = 0 := le_antisymm (hη0 ▸ ht.2) ht.1
        subst ht0; simpa [ResMatState.zero_smul_add] using h1
      · have hηp : 0 < η := lt_of_le_of_ne hη (Ne.symm hη0)
        have hcv := inResBall_convex (t := t / η) (div_nonneg ht.1 hηp.le)
          ((div_le_one hηp).mpr ht.2) h1 h2
        have heq : st₁ + (t / η) • ((st₁ - η • g) - st₁) = st₁ + t • dst := by
          ext ℓ i j <;> simp [dst] <;> field_simp [hηp.ne']
        rwa [heq] at hcv
    have hlip := resMatGrad_lipschitz_on_ball hL hβ hM hv hy hQ0 hK0 hβ0 hbt h1
    have hdiff_norm : resStateNorm ((st₁ + t • dst) - st₁) = t * resStateNorm g := by
      have : (st₁ + t • dst) - st₁ = t • dst := by
        ext ℓ i j <;> simp [dst]
      rw [this, resStateNorm_smul, abs_of_nonneg ht.1, resStateNorm_neg]
    calc resStateInner (resMatGrad γ (st₁ + t • dst) v ystar - g) dst -
          d61Lsm M₀ (vecNorm v) * t * resStateNormSq g
        ≤ resStateNorm (resMatGrad γ (st₁ + t • dst) v ystar - g) * resStateNorm dst -
          d61Lsm M₀ (vecNorm v) * t * resStateNormSq g :=
          sub_le_sub ((le_abs_self _).trans (abs_resStateInner_le _ _)) le_rfl
      _ ≤ (d61Lsm M₀ (vecNorm v) * resStateNorm ((st₁ + t • dst) - st₁)) * resStateNorm g -
          d61Lsm M₀ (vecNorm v) * t * resStateNormSq g := by
          rw [resStateNorm_neg]
          exact sub_le_sub (mul_le_mul_of_nonneg_right hlip (resStateNorm_nonneg g)) le_rfl
      _ = 0 := by rw [hdiff_norm, ← resStateNorm_sq]; ring
  have hanti : AntitoneOn ψ (Set.Icc 0 η) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 η)
      (fun t _ => (hψd t).continuousAt.continuousWithinAt)
      (fun t _ => (hψd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Icc 0 η := by rw [interior_Icc] at ht; exact ⟨ht.1.le, ht.2.le⟩
        rw [(hψd t).deriv]; exact hψ_nonpos t ht')
  have hle : ψ η ≤ ψ 0 := hanti ⟨le_rfl, hη⟩ ⟨hη, le_rfl⟩ hη
  have heq_end : st₁ + η • dst = st₁ - η • g := by
    ext ℓ i j <;> simp [dst, sub_eq_add_neg]
  have heq_0 : st₁ + (0 : ℝ) • dst = st₁ := by
    ext ℓ i j <;> simp
  dsimp only [ψ, φ] at hle
  rw [heq_end, heq_0] at hle
  linarith

/-- **MAIN `D61` THEOREM — Unconditional Arbitrary-Depth `L ≥ 1` Zero-Init Full `4 L d²`-Parameter
Discrete-GD Global Linear Convergence (`γ = 1 / √L`, Depth-Independent `μ, L_sm, δ₀`!)**:
For ALL `L ≥ 1`, ALL `d ≥ 1`, ALL `K ≥ 1` (`T = 2 K`), ALL balanced `±1` signs `s`,
ALL `v ≠ 0`, ALL `(WQ₀, WK₀)` with `β_ℓ(0) ≥ β_min > 0` and `‖WQ₀_ℓ‖_F, ‖WK₀_ℓ‖_F ≤ M₀`,
EXACT ZERO value/MLP init **`∀ ℓ, WV₀ ℓ = 0, WM₀ ℓ = 0`**, ANY target `y*` with
`‖y* - v‖₂ ≤ δ₀` (including cross-axis `y* - v ⊥ v`!), and ANY `0 < η ≤ min (1 / L_sm) (1 / μ)`:
1. All `4 L d²` parameters stay inside `InResBall st₀ r` forever (`‖WV_ℓ(t)‖_F ≤ r / √L`),
2. Loss contracts linearly at the **depth-`L`-independent rate** `(1 - η μ)^t` → `0`,
3. Output token variance converges to full target energy `tokenVar(h_t) → ‖y*‖₂²`! -/
theorem resMatGD_zero_init_global_linear_conv {K L d : ℕ} (hK : 0 < K) (hL : 0 < L)
    {s : Fin (2 * K) → ℝ} (hs : IsBalancedSigns s)
    (st₀ : ResMatState L d) (v ystar : Fin d → ℝ) (β_min M₀ : ℝ)
    (hβ : 0 < β_min) (hM : 0 ≤ M₀) (hv : v ≠ 0)
    (hV0 : ∀ ℓ : Fin L, st₀.WV ℓ = 0) (hM0 : ∀ ℓ : Fin L, st₀.WM ℓ = 0)
    (hQ0 : ∀ ℓ : Fin L, matFrob (st₀.WQ ℓ) ≤ M₀)
    (hK0 : ∀ ℓ : Fin L, matFrob (st₀.WK ℓ) ≤ M₀)
    (hβ0 : ∀ ℓ : Fin L, β_min ≤ dotProduct ((st₀.WQ ℓ).mulVec v) ((st₀.WK ℓ).mulVec v))
    (hystar : vecNorm (v - ystar) ≤ d61Delta0 β_min M₀ (vecNorm v)) :
    let γ := 1 / Real.sqrt (L : ℝ)
    let μ := d61Mu β_min (vecNorm v)
    let Lsm := d61Lsm M₀ (vecNorm v)
    let r := d61R β_min M₀ (vecNorm v)
    ∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      (∀ t : ℕ,
        let st := (resMatGDStep γ η v ystar)^[t] st₀
        InResBall st₀ r st ∧
        resMatNetLoss γ L s st v ystar ≤ (1 - η * μ) ^ t * resMatNetLoss γ L s st₀ v ystar) ∧
      Tendsto (fun t : ℕ =>
        resMatNetLoss γ L s ((resMatGDStep γ η v ystar)^[t] st₀) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet γ L ((resMatGDStep γ η v ystar)^[t] st₀) (fun i => s i • v)
        (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
          dotProduct (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)
            (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j))
        atTop (𝓝 (vecNormSq ystar)) := by
  intro γ μ Lsm r η hηpos hηle
  have hnv : 0 < vecNorm v := vecNorm_pos_of_ne_zero hv
  obtain ⟨_, _, _, hr, _, _, _, hμpos, hCall_pos, _, hLsm_pos, _⟩ := d61_consts_pos hβ hM hnv
  have hy_bd : vecNorm ystar ≤ 2 * vecNorm v := by
    have h1 : vecNorm (v - ystar) ≤ vecNorm v := hystar.trans (min_le_left _ _)
    have h2 : vecNorm ystar ≤ vecNorm v + vecNorm (v - ystar) := by
      have : ystar = v - (v - ystar) := by abel
      conv_lhs => rw [this]
      exact vecNorm_sub_le _ _
    linarith
  have hηL : η * Lsm ≤ 1 := by
    have h1 : η ≤ 1 / Lsm := hηle.trans (min_le_left _ _)
    calc η * Lsm ≤ (1 / Lsm) * Lsm := mul_le_mul_of_nonneg_right h1 hLsm_pos.le
      _ = 1 := by dsimp only [Lsm]; field_simp [hLsm_pos.ne']
  have hημ : η * μ ≤ 1 := by
    have h1 : η ≤ 1 / μ := hηle.trans (min_le_right _ _)
    calc η * μ ≤ (1 / μ) * μ := mul_le_mul_of_nonneg_right h1 hμpos.le
      _ = 1 := by dsimp only [μ]; field_simp [hμpos.ne']
  have hημ_pos : 0 < η * μ := mul_pos hηpos hμpos
  have h0_seq : resSeq γ st₀ v L = v := by
    have hall : ∀ k : ℕ, resSeq γ st₀ v k = v := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        by_cases hk : k < L
        · simp [resSeq, hk, ih, resStepVec, hV0 ⟨k, hk⟩, Matrix.zero_mulVec]
        · simp [resSeq, hk, ih]
    exact hall L
  have hL0_eq : resMatNetLoss γ L s st₀ v ystar = (1 / 2 : ℝ) * vecNormSq (v - ystar) := by
    rw [resMatNetLoss_balanced_eq hK hs γ L, ← resSeq_top_eq_repVec, h0_seq]
  have hL0_nn : 0 ≤ resMatNetLoss γ L s st₀ v ystar := by
    rw [hL0_eq]; linarith [vecNormSq_nonneg (v - ystar)]
  have hsqrt_step : Real.sqrt (1 - η * μ) ≤ 1 - η * μ / 2 := by
    have hsq : Real.sqrt (1 - η * μ) ^ 2 ≤ (1 - η * μ / 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg (η * μ)]
    nlinarith [Real.sqrt_nonneg (1 - η * μ)]
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, η * (1 - η * μ / 2) ^ k ≤ 2 / μ := fun n => by
    have hq_nn : 0 ≤ 1 - η * μ / 2 := by linarith
    have hsum : ∑ k ∈ Finset.range n, (1 - η * μ / 2) ^ k =
        (1 - (1 - η * μ / 2) ^ n) / (η * μ / 2) := by
      have := geom_sum_mul (1 - η * μ / 2) n
      have hne : η * μ / 2 ≠ 0 := by positivity
      have h1 : (1 - η * μ / 2) - 1 = -(η * μ / 2) := by ring
      rw [h1] at this
      have h2 : (∑ k ∈ Finset.range n, (1 - η * μ / 2) ^ k) * (η * μ / 2) =
          1 - (1 - η * μ / 2) ^ n := by linarith
      exact (eq_div_iff hne).mpr h2
    calc ∑ k ∈ Finset.range n, η * (1 - η * μ / 2) ^ k
        = η * ∑ k ∈ Finset.range n, (1 - η * μ / 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ = η * ((1 - (1 - η * μ / 2) ^ n) / (η * μ / 2)) := by rw [hsum]
      _ ≤ η * (1 / (η * μ / 2)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn n]) (by positivity))
            hηpos.le
      _ = 2 / μ := by field_simp [hηpos.ne', hμpos.ne']
  have hrad_bd : (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * (2 / μ) * vecNorm (v - ystar) ≤
      r / Real.sqrt (L : ℝ) := by
    have hdel : vecNorm (v - ystar) ≤ r * μ / (2 * d61Call M₀ (vecNorm v)) :=
      hystar.trans (min_le_right _ _)
    have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)
    calc (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * (2 / μ) * vecNorm (v - ystar)
        ≤ (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * (2 / μ) *
            (r * μ / (2 * d61Call M₀ (vecNorm v))) :=
          mul_le_mul_of_nonneg_left hdel (by positivity)
      _ = r / Real.sqrt (L : ℝ) := by
          dsimp only [μ, r]; field_simp [hCall_pos.ne', hμpos.ne', hsqL_pos.ne']
  let traj : ℕ → ResMatState L d := fun t => (resMatGDStep γ η v ystar)^[t] st₀
  have hmain : ∀ t : ℕ,
      (∀ k ≤ t, InResBall st₀ r (traj k)) ∧
      (∀ k ≤ t, resMatNetLoss γ L s (traj k) v ystar ≤
        (1 - η * μ) ^ k * resMatNetLoss γ L s st₀ v ystar) := by
    intro t; induction t with
    | zero =>
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have : k = 0 := by omega
        subst this; exact inResBall_self st₀ hr.le hV0 hM0
      · have : k = 0 := by omega
        subst this; simp [traj]
    | succ t ih =>
      -- Step A: show `traj (t + 1) ∈ InResBall st₀ r` by summing step norms over `k ∈ range (t + 1)`.
      have hsum_step : ∀ (sel : ResMatState L d → Fin L → Matrix (Fin d) (Fin d) ℝ)
          (hlin_sub : ∀ a b ℓ, sel (a - b) ℓ = sel a ℓ - sel b ℓ)
          (hlin_sm : ∀ (c : ℝ) a ℓ, sel (c • a) ℓ = c • sel a ℓ)
          (hgrad_le : ∀ k ≤ t, ∀ ℓ,
            matFrob (sel (resMatGrad γ (traj k) v ystar) ℓ) ≤
              (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
                vecNorm (resAdj γ (traj k) v ystar L))
          (ℓ : Fin L),
          matFrob (sel (traj (t + 1)) ℓ - sel st₀ ℓ) ≤ r / Real.sqrt (L : ℝ) := by
        intro sel hlin_sub hlin_sm hgrad_le ℓ
        have htele : ∀ n : ℕ, n ≤ t + 1 →
            matFrob (sel (traj n) ℓ - sel st₀ ℓ) ≤
              ∑ k ∈ Finset.range n,
                (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
                  (η * (1 - η * μ / 2) ^ k) * vecNorm (v - ystar) := fun n hn => by
          induction n with
          | zero => simp [traj, matFrob_zero]
          | succ n ihn =>
            have hnt : n ≤ t := by omega
            have hstep_eq : sel (traj (n + 1)) ℓ - sel st₀ ℓ =
                (sel (traj n) ℓ - sel st₀ ℓ) +
                (-η) • sel (resMatGrad γ (traj n) v ystar) ℓ := by
              have htr : traj (n + 1) = traj n - η • resMatGrad γ (traj n) v ystar := by
                simp only [traj, Function.iterate_succ_apply', resMatGDStep]
              rw [htr, hlin_sub, hlin_sm]; ext i j
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
            have hgL_le : vecNorm (resAdj γ (traj n) v ystar L) ≤
                (1 - η * μ / 2) ^ n * vecNorm (v - ystar) := by
              have hsq_eq : vecNorm (resAdj γ (traj n) v ystar L) ^ 2 =
                  2 * resMatNetLoss γ L s (traj n) v ystar := by
                rw [vecNorm_sq, resAdj_top, resMatNetLoss_balanced_eq hK hs γ L,
                  ← resSeq_top_eq_repVec]; ring
              have hLbd := ih.2 n hnt
              have hsq_le : vecNorm (resAdj γ (traj n) v ystar L) ^ 2 ≤
                  ((1 - η * μ / 2) ^ n * vecNorm (v - ystar)) ^ 2 := by
                have hpow : (1 - η * μ) ^ n ≤ ((1 - η * μ / 2) ^ n) ^ 2 := by
                  rw [← pow_mul, mul_comm n 2, pow_mul]
                  exact pow_le_pow_left₀ (by linarith only [hημ])
                    (by nlinarith only [sq_nonneg (η * μ)]) n
                calc vecNorm (resAdj γ (traj n) v ystar L) ^ 2
                    = 2 * resMatNetLoss γ L s (traj n) v ystar := hsq_eq
                  _ ≤ 2 * ((1 - η * μ) ^ n * resMatNetLoss γ L s st₀ v ystar) := by
                      linarith only [hLbd]
                  _ = (1 - η * μ) ^ n * vecNormSq (v - ystar) := by rw [hL0_eq]; ring
                  _ ≤ ((1 - η * μ / 2) ^ n) ^ 2 * vecNormSq (v - ystar) :=
                      mul_le_mul_of_nonneg_right hpow (vecNormSq_nonneg (v - ystar))
                  _ = ((1 - η * μ / 2) ^ n * vecNorm (v - ystar)) ^ 2 := by
                      rw [mul_pow, vecNorm_sq]
              nlinarith [vecNorm_nonneg (resAdj γ (traj n) v ystar L),
                mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - η * μ / 2) n)
                  (vecNorm_nonneg (v - ystar))]
            rw [hstep_eq, Finset.sum_range_succ]
            calc matFrob ((sel (traj n) ℓ - sel st₀ ℓ) +
                    (-η) • sel (resMatGrad γ (traj n) v ystar) ℓ)
                ≤ matFrob (sel (traj n) ℓ - sel st₀ ℓ) +
                  η * matFrob (sel (resMatGrad γ (traj n) v ystar) ℓ) := by
                  have := matFrob_add_le (sel (traj n) ℓ - sel st₀ ℓ)
                    ((-η) • sel (resMatGrad γ (traj n) v ystar) ℓ)
                  rw [matFrob_smul, abs_neg, abs_of_pos hηpos] at this; exact this
              _ ≤ _ := add_le_add (ihn (by omega)) (by
                  calc η * matFrob (sel (resMatGrad γ (traj n) v ystar) ℓ)
                      ≤ η * ((d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
                          ((1 - η * μ / 2) ^ n * vecNorm (v - ystar))) :=
                        mul_le_mul_of_nonneg_left
                          ((hgrad_le n hnt ℓ).trans (mul_le_mul_of_nonneg_left hgL_le (by positivity)))
                          hηpos.le
                    _ = _ := by ring)
        calc matFrob (sel (traj (t + 1)) ℓ - sel st₀ ℓ)
            ≤ ∑ k ∈ Finset.range (t + 1),
                (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
                  (η * (1 - η * μ / 2) ^ k) * vecNorm (v - ystar) := htele (t + 1) le_rfl
          _ = (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) *
                (∑ k ∈ Finset.range (t + 1), η * (1 - η * μ / 2) ^ k) * vecNorm (v - ystar) := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ ≤ (d61Call M₀ (vecNorm v) / Real.sqrt (L : ℝ)) * (2 / μ) * vecNorm (v - ystar) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hgeom (t + 1)) (by positivity))
                (vecNorm_nonneg _)
          _ ≤ r / Real.sqrt (L : ℝ) := hrad_bd
      have hball_succ : InResBall st₀ r (traj (t + 1)) := fun ℓ =>
        ⟨hsum_step ResMatState.WQ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
           (fun k hk ℓ' => (resMatGrad_layer_norm_le hL hβ hM hv hQ0 hK0 hβ0 (ih.1 k hk) ℓ').1) ℓ,
         hsum_step ResMatState.WK (fun _ _ _ => rfl) (fun _ _ _ => rfl)
           (fun k hk ℓ' => (resMatGrad_layer_norm_le hL hβ hM hv hQ0 hK0 hβ0 (ih.1 k hk) ℓ').2.1) ℓ,
         by have := hsum_step ResMatState.WV (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun k hk ℓ' => (resMatGrad_layer_norm_le hL hβ hM hv hQ0 hK0 hβ0 (ih.1 k hk) ℓ').2.2.1) ℓ
            simpa [hV0 ℓ] using this,
         by have := hsum_step ResMatState.WM (fun _ _ _ => rfl) (fun _ _ _ => rfl)
              (fun k hk ℓ' => (resMatGrad_layer_norm_le hL hβ hM hv hQ0 hK0 hβ0 (ih.1 k hk) ℓ').2.2.2) ℓ
            simpa [hM0 ℓ] using this⟩
      -- Step B: smoothness descent + `μ`-PL contraction!
      have hstep_loss : resMatNetLoss γ L s (traj (t + 1)) v ystar ≤
          (1 - η * μ) * resMatNetLoss γ L s (traj t) v ystar := by
        have hbt := ih.1 t le_rfl
        have htr : traj (t + 1) = traj t - η • resMatGrad γ (traj t) v ystar := by
          simp only [traj, Function.iterate_succ_apply', resMatGDStep]
        have hdesc := resMatNetLoss_descent_on_ball hK hL hs hβ hM hv hy_bd hηpos.le
          hQ0 hK0 hβ0 hbt (htr ▸ hball_succ)
        have hpl := resMatNetLoss_pl_on_ball hK hL hs hβ hM hv hQ0 hK0 hβ0 hbt (ystar := ystar)
        rw [htr]
        have hgnn := resStateNormSq_nonneg (resMatGrad γ (traj t) v ystar)
        have hhalf : (1 / 2 : ℝ) ≤ 1 - η * Lsm / 2 := by linarith only [hηL]
        have hstep1 := mul_le_mul_of_nonneg_right hhalf hgnn
        have hstep2 := mul_le_mul_of_nonneg_left hstep1 hηpos.le
        have hstep3 := mul_le_mul_of_nonneg_left hpl hηpos.le
        linarith only [hdesc, hstep2, hstep3]
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hball_succ
        · exact ih.1 k (by omega)
      · rcases eq_or_lt_of_le hk with rfl | hlt
        · calc resMatNetLoss γ L s (traj (t + 1)) v ystar
              ≤ (1 - η * μ) * resMatNetLoss γ L s (traj t) v ystar := hstep_loss
            _ ≤ (1 - η * μ) * ((1 - η * μ) ^ t * resMatNetLoss γ L s st₀ v ystar) :=
                mul_le_mul_of_nonneg_left (ih.2 t le_rfl) (by linarith)
            _ = (1 - η * μ) ^ (t + 1) * resMatNetLoss γ L s st₀ v ystar := by
                rw [pow_succ']; ring
        · exact ih.2 k (by omega)
  have hall : ∀ t : ℕ, InResBall st₀ r (traj t) ∧
      resMatNetLoss γ L s (traj t) v ystar ≤ (1 - η * μ) ^ t * resMatNetLoss γ L s st₀ v ystar :=
    fun t => ⟨(hmain t).1 t le_rfl, (hmain t).2 t le_rfl⟩
  have hloss_tend : Tendsto (fun t : ℕ => resMatNetLoss γ L s (traj t) v ystar) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => ?_) (fun t => (hall t).2) ?_
    · rw [resMatNetLoss_balanced_eq hK hs γ L]; linarith [vecNormSq_nonneg (resMatRepVec γ L (traj t) v - ystar)]
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith : 1 - η * μ < 1)).mul_const
        (resMatNetLoss γ L s st₀ v ystar)
  have hvar_tend : Tendsto (fun t : ℕ =>
      let h := resMatNet γ L (traj t) (fun i => s i • v)
      (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
        dotProduct (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)
          (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j))
      atTop (𝓝 (vecNormSq ystar)) := by
    have heq : (fun t : ℕ =>
        let h := resMatNet γ L (traj t) (fun i => s i • v)
        (1 / (2 * (K : ℝ))) * ∑ i : Fin (2 * K),
          dotProduct (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)
            (h i - (1 / (2 * (K : ℝ))) • ∑ j : Fin (2 * K), h j)) =
        fun t => vecNormSq (resMatRepVec γ L (traj t) v) := funext fun t => by
      have hr_eq : resMatNet γ L (traj t) (fun i => s i • v) =
          fun i => s i • resMatRepVec γ L (traj t) v :=
        funext fun i => resMatNet_balanced_exact hK hs γ L (traj t) v i
      dsimp only; rw [hr_eq]
      exact balanced_token_var_eq hK hs (resMatRepVec γ L (traj t) v)
    rw [heq]
    have hdiff_tend : Tendsto (fun t : ℕ =>
        vecNorm (resMatRepVec γ L (traj t) v - ystar)) atTop (𝓝 0) := by
      have hsq_tend : Tendsto (fun t : ℕ =>
          2 * resMatNetLoss γ L s (traj t) v ystar) atTop (𝓝 0) := by
        simpa using hloss_tend.const_mul 2
      refine squeeze_zero (fun t => vecNorm_nonneg _) (fun t => le_refl _) ?_
      have heq_n : (fun t : ℕ => vecNorm (resMatRepVec γ L (traj t) v - ystar)) =
          fun t => Real.sqrt (2 * resMatNetLoss γ L s (traj t) v ystar) := funext fun t => by
        rw [resMatNetLoss_balanced_eq hK hs γ L]; unfold vecNorm; congr 1; ring
      rw [heq_n]
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    have hdist_tend : Tendsto (fun t : ℕ =>
        |vecNormSq (resMatRepVec γ L (traj t) v) - vecNormSq ystar|) atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun t : ℕ =>
          vecNorm (resMatRepVec γ L (traj t) v - ystar) *
            (vecNorm (resMatRepVec γ L (traj t) v - ystar) + 2 * vecNorm ystar))
        (fun _ => abs_nonneg _) (fun t => ?_) ?_
      · let u := resMatRepVec γ L (traj t) v
        have hrew : vecNormSq u - vecNormSq ystar = dotProduct (u - ystar) (u + ystar) := by
          simp only [vecNormSq, sub_dotProduct, dotProduct_add, dotProduct_comm u ystar]; ring
        have hadd : vecNorm (u + ystar) ≤ vecNorm (u - ystar) + 2 * vecNorm ystar := by
          have : u + ystar = (u - ystar) + (2 : ℝ) • ystar := by
            ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [this]; exact (vecNorm_add_le _ _).trans_eq (by rw [vecNorm_smul]; norm_num)
        rw [hrew]
        exact (abs_dotProduct_le _ _).trans
          (mul_le_mul_of_nonneg_left hadd (vecNorm_nonneg _))
      · simpa using hdiff_tend.mul (hdiff_tend.add_const (2 * vecNorm ystar))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hdist_tend)
  exact ⟨hall, hloss_tend, hvar_tend⟩

/-! ### 6. Concrete `L = 2` (`32`-param) & `L = 3` (`48`-param) Cross-Axis Witness -/

/-- **Master `D61` Witness (`d = 2, K = 2, T = 4`, Cross-Axis Perturbation `Δ ⊥ v`)**:
1. **`L = 2` (`32` coupled params) & `L = 3` (`48` coupled params)** with `WQ₀ = WK₀ = I₂`,
   exact zero init `WV₀ = WM₀ = 0`, `v = ![1, 0]`, `y* = ![1, δ₀ / 2]` (`⟨y* - v, v⟩ = 0`!):
   global linear convergence `L_t → 0` at the **same depth-independent `μ, L_sm`**, with
   `tokenVar → 1 + (δ₀ / 2)² > 1` (zero rank collapse!).
2. **`D60` no-skip `L = 2` multi-zero dead-value trap**: `WQ₀ = WK₀ = I₂, WV₀ = WV₁ = 0`
   freezes all `32` partial derivatives identically (`L = 1/2` forever).
3. **Residual `L = 2` dead-attention trap**: `WQ₀ = diag(1, 0), WK₀ = ![![0, 0], ![1, 0]],
   WV₀ = WV₁ = 0` freezes all `32` params forever (`L = 1/2`). -/
theorem d61_multilayer_res_attn_mlp_witness :
    let s : Fin (2 * 2) → ℝ := ![1, -1, 1, -1]
    let v : Fin 2 → ℝ := ![1, 0]
    let δ₀ : ℝ := d61Delta0 1 (Real.sqrt 2) 1
    let ystar : Fin 2 → ℝ := ![1, δ₀ / 2]
    let μ : ℝ := d61Mu 1 1
    let Lsm : ℝ := d61Lsm (Real.sqrt 2) 1
    (0 < δ₀ ∧ dotProduct (v - ystar) v = 0 ∧ 1 < vecNormSq ystar) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (2 : ℝ)) 2 s
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (2 : ℝ)) 2
          ((resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (∀ η : ℝ, 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (3 : ℝ)) 3 s
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (3 : ℝ)) 3
          ((resMatGDStep (1 / Real.sqrt (3 : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar))) ∧
    (matNetLoss 2 s (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ => 1)
        (fun _ => 0) (fun _ => 0) v ![0, 1] = 1 / 2 ∧
      (∀ (ℓ0 : Fin 2) (slot : Fin 4) (a b : Fin 2) (t : ℝ),
        let p := singleStateEntry ℓ0 slot a b
        matNetLoss 2 s
          (fun ℓ => (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • p.WQ ℓ)
          (fun ℓ => 1 + t • p.WK ℓ) (fun ℓ => 0 + t • p.WV ℓ)
          (fun ℓ => 0 + t • p.WM ℓ) v ![0, 1] = 1 / 2)) ∧
    (let WQ_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let WK_dead : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 0], ![1, 0]]
     ∀ (η : ℝ) (t : ℕ),
       (resMatGDStep (1 / Real.sqrt (2 : ℝ)) η v ![0, 1])^[t]
         (⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩ : ResMatState 2 2) =
       ⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩) := by
  intro s v δ₀ ystar μ Lsm
  have hs : IsBalancedSigns s := ⟨fun i => by fin_cases i <;> simp [s],
    by rw [Fin.sum_univ_four]; simp [s]⟩
  have hv : v ≠ 0 := fun h => by have := congr_fun h 0; simp [v] at this
  have hnv : vecNorm v = 1 := by simp [vecNorm, vecNormSq, dotProduct, v, Fin.sum_univ_two]
  have hδ_pos : 0 < δ₀ := (d61_consts_pos (by norm_num : (0 : ℝ) < 1) (Real.sqrt_nonneg 2)
    (by norm_num : (0 : ℝ) < 1)).2.2.2.2.2.2.2.2.2.2.2
  have hI_frob : matFrob (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    simp [matFrobSq, Fin.sum_univ_two]
    norm_num
  have hβ1 : (1 : ℝ) ≤ dotProduct ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v) := by
    simp [dotProduct, v, Fin.sum_univ_two]
  have hdist : vecNorm (v - ystar) ≤ δ₀ := by
    have hsq : vecNormSq (v - ystar) = (δ₀ / 2) ^ 2 := by
      simp [vecNormSq, dotProduct, v, ystar, Fin.sum_univ_two]; ring
    rw [vecNorm, hsq, Real.sqrt_sq (by positivity)]; linarith
  have hconv : ∀ (L : ℕ) (hL : 0 < L) (η : ℝ), 0 < η → η ≤ min (1 / Lsm) (1 / μ) →
      Tendsto (fun t : ℕ =>
        resMatNetLoss (1 / Real.sqrt (L : ℝ)) L s
          ((resMatGDStep (1 / Real.sqrt (L : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) v ystar) atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ =>
        let h := resMatNet (1 / Real.sqrt (L : ℝ)) L
          ((resMatGDStep (1 / Real.sqrt (L : ℝ)) η v ystar)^[t]
            ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩) (fun i => s i • v)
        (1 / (2 * (2 : ℝ))) * ∑ i : Fin (2 * 2),
          dotProduct (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j)
            (h i - (1 / (2 * (2 : ℝ))) • ∑ j : Fin (2 * 2), h j))
        atTop (𝓝 (vecNormSq ystar)) := fun L hL η h1 h2 => by
    have hc := resMatGD_zero_init_global_linear_conv (by decide : 0 < 2) hL hs
      ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 0⟩ v ystar 1 (Real.sqrt 2)
      (by norm_num) (Real.sqrt_nonneg 2) hv (fun _ => rfl) (fun _ => rfl)
      (fun _ => hI_frob) (fun _ => hI_frob) (fun _ => hβ1) (by rwa [hnv])
      η h1 (by rwa [hnv])
    exact ⟨hc.2.1, hc.2.2⟩
  refine ⟨⟨hδ_pos, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, v, ystar, Fin.sum_univ_two]
  · simp only [vecNormSq, dotProduct, ystar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  · intro η h1 h2; simpa using hconv 2 (by decide) η h1 h2
  · intro η h1 h2; simpa using hconv 3 (by decide) η h1 h2
  · have ht := d60_matNet_multi_zero_WV_trap (by decide : 0 < 2) hs 2
      (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) v ![0, 1]
      (ℓ₁ := ⟨0, by decide⟩) (ℓ₂ := ⟨1, by decide⟩) (by decide) rfl rfl
    have hny : vecNormSq (![0, 1] : Fin 2 → ℝ) = 1 := by simp [vecNormSq, dotProduct, Fin.sum_univ_two]
    exact ⟨by simpa [hny] using ht.2.1, fun ℓ0 slot a b t => by simpa [hny] using ht.2.2 ℓ0 slot a b t⟩
  · intro WQ_dead WK_dead η t
    have hβ0 : ∀ _ℓ : Fin 2, dotProduct (WQ_dead.mulVec v) (WK_dead.mulVec v) = 0 := fun _ => by
      simp [WQ_dead, WK_dead, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (resMatGD_dead_attention_trap (by decide : 0 < 2) hs (1 / Real.sqrt (2 : ℝ)) η
      ⟨fun _ => WQ_dead, fun _ => WK_dead, fun _ => 0, fun _ => 0⟩ v ![0, 1]
      (fun _ => rfl) hβ0 t).1

end TheoryLab.NNSubRiemannian.D61MultiLayerResidualAttnMLP

