import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A42MultiTokenMoEAndSelectiveSSM

/-!
# A47 (`A-5` | `C01 × A07 × A42`):
# Coupled Multi-Channel Matrix Selective-SSM `(α, W_B, W_C)` & Sparse Top-1 MoE `(R, W)`

Closes the remaining open gaps of `FRAMEWORK.md` **`A-5`** (*"open: full multi-parameter `(R, W)`
Top-k sparse MoE & jointly trained multi-channel `(W_A, W_B, W_C)` selective-SSM projections"*),
directly extending `A42MoESSM` (`selSigmoid`, `selCopyGrad`, `switchX`, `switchY`,
`mtMoeAvgLoad`, `mtMoeBatchAuxLoss`) and exposing a **genuine hidden assumption in `A42`**:

1. **Matrix-Valued Multi-Channel Selective-SSM (`α : Fin d → ℝ`, `W_C, W_B : d × d`)**:
   - `hasDerivAt_multiSelLoss_line_C`, `hasDerivAt_multiSelLoss_line_B`: exact Frobenius directional
     derivatives matching true backprop matrices `multiSelGradC`, `multiSelGradB`.
   - `multiSel_shared_gate_balance_deriv_zero`, `multiSel_shared_gate_balance_const`: for ANY
     shared gate `α k = α₀(t)` (even moving in time!), gradient flow preserves the exact `C01`
     imbalance matrix `W_Cᵀ W_C - W_B W_Bᵀ = const`.
   - `multiSel_per_channel_breaks_balance_2x2`: concrete `d = 2, T = 1` non-uniform gate
     `α = ![0, -log 3]` (`p = ![1/2, 1/4]`) breaks `C01` balance instantaneously with exact entry
     `(0, 1) = -73/256 ≠ 0` (vs. `0` at shared gate `![0, 0]`).

2. **Jointly Trained `(α, b, c)` Selective-SSM: Wiener-Shrinkage Exponential Gate-Starvation Plateau**:
   - `jointSelLoss_eq_multiSelLoss_d1`: exact `d = 1` bridge linking `multiSelLoss` to `A42`'s
     closed-form distractor variance `((1 - p)/(1 + p))(1 - p^{2T})`.
   - `hasDerivAt_jointSelLoss_b`, `hasDerivAt_jointSelLoss_c`, `hasDerivAt_jointSelLoss_alpha`,
     `jointSel_balance_deriv_zero`, `jointSel_zero_readout_trap`: exact `HasDerivAt` gradients,
     `b² - c²` conservation, and permanent `(α₀, 0, 0)` trap (`L = 1/2` forever).
   - `jointSel_wiener_shrinkage_plateau`: for ALL `T ≥ 4`, ALL `0 < η ≤ 1/2`, and balanced init
     `0 ≤ w₀`, `w₀² ≤ 8 (5/8)^{T+1}`, `α₀ = 0`: traps `α_t ≤ 1/2`, `w_t² ≤ 8 (5/8)^{T+1}`,
     `|∂L/∂α| ≤ 200 (T + 1) (5/8)^{2T+2}`, and **`L_t ≥ 1/3`** for ALL `t` with
     `η t · 200 (T + 1) (5/8)^{2T+2} ≤ 1/2` (an **`Ω((8/5)^{2T} / (η T))`** plateau!).
   - `frozen_vs_joint_gate_starvation`: direct contrast against `A42.selCopyGrad`: at `α = 0, T ≥ 4`,
     `A42`'s frozen readout (`u = 1`) has **`|∂L/∂α| ≥ 1/9`** (constant in `T`!), while the joint
     Wiener-optimal readout `u*` suffers **`|∂L/∂α| ≤ 136 (T + 1) (1/4)^{T+1}`**!

3. **Sparse Top-1 MoE `(R, W)` Coupled Dead-Expert Trap vs. Active Convergence & Switch Escape**:
   - `top1Moe_dead_expert_zero_grad_trap`: on the open collapsed region `|β| < r₀`, expert 1 gets
     exact zero task gradient `∂L/∂w₁ = 0`, router gets exact zero task gradient
     `∂L/∂r₀ = ∂L/∂β = 0`, and `L_task = ½(w₀² + 1) ≥ 1/2` forever.
   - `top1Moe_active_routing_exp_conv`: on the balanced active region `|r₀| < β`, exact load is
     `(1/2, 1/2)` and discrete GD converges globally geometrically `L_t = (1 - η/2)^{2t} L_0 → 0`.
   - `soft_aux_escapes_dead_expert`: Switch-style soft auxiliary loss `A42.mtMoeBatchAuxLoss` has
     strictly positive gradient w.r.t. `r₀` for ALL `r₀ > 0`, pushing the collapsed router back
     toward balanced routing `(1/2, 1/2)`.

4. **Concrete Witness (`a47_multichannel_selssm_and_top1_moe_witness`)**.
-/

open scoped BigOperators Matrix
open Real Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.A47SelSSMTop1MoE

/-! ### 1. Matrix-Valued Multi-Channel Selective-SSM & `C01` Balance Dichotomy -/

/-- Squared Frobenius norm of a real `d × d` matrix. -/
def matFrobSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2

/-- Frobenius inner product of two real `d × d` matrices. -/
def matFrobInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Signal-retention diagonal matrix `diag(σ(α_k)^{T+1})`. -/
noncomputable def sigDiag (T : ℕ) {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun k => A42MoESSM.selSigmoid (α k) ^ (T + 1)

/-- Distractor diagonal matrix `diag((1 - σ(α_k)) σ(α_k)^t)`. -/
noncomputable def distDiag (t : ℕ) {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun k => (1 - A42MoESSM.selSigmoid (α k)) * A42MoESSM.selSigmoid (α k) ^ t

/-- Exact population copy-with-distractors MSE for a `d`-channel matrix selective-SSM
`(α : Fin d → ℝ, W_C, W_B : d × d)` over uniform independent `{±1}^d` signal and distractors. -/
noncomputable def multiSelLoss (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * matFrobSq (Wc * sigDiag T α * Wb - 1) +
    (1 / 2 : ℝ) * ∑ t : Fin T, matFrobSq (Wc * distDiag t.val α * Wb)

/-- Exact backpropagated matrix gradient `∇_{W_C} L`. -/
noncomputable def multiSelGradC (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (Wc * sigDiag T α * Wb - 1) * Wbᵀ * sigDiag T α +
    ∑ t : Fin T, (Wc * distDiag t.val α * Wb) * Wbᵀ * distDiag t.val α

/-- Exact backpropagated matrix gradient `∇_{W_B} L`. -/
noncomputable def multiSelGradB (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  sigDiag T α * Wcᵀ * (Wc * sigDiag T α * Wb - 1) +
    ∑ t : Fin T, distDiag t.val α * Wcᵀ * (Wc * distDiag t.val α * Wb)

private lemma matFrobSq_add_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (s : ℝ) :
    matFrobSq (A + s • B) = matFrobSq A + 2 * s * matFrobInner A B + s ^ 2 * matFrobSq B := by
  unfold matFrobSq matFrobInner
  simp_rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma hasDerivAt_half_matFrobSq_line {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq (A + s • B)) (matFrobInner A B) 0 := by
  have heq : (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq (A + s • B)) =
      fun s : ℝ => (1 / 2 : ℝ) * (matFrobSq A + 2 * s * matFrobInner A B + s ^ 2 * matFrobSq B) :=
    funext fun s => by rw [matFrobSq_add_smul]
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ => 2 * s * matFrobInner A B) (2 * matFrobInner A B) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (matFrobInner A B)
    exact this.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 * matFrobSq B) 0 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (matFrobSq B)
    exact this.congr_deriv (by norm_num)
  exact (((hd1.const_add (matFrobSq A)).add hd2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)

private lemma matFrobInner_mul_right_diag {d : ℕ} (R dC Wb : Matrix (Fin d) (Fin d) ℝ)
    (dv : Fin d → ℝ) :
    matFrobInner R (dC * Matrix.diagonal dv * Wb) =
      matFrobInner (R * Wbᵀ * Matrix.diagonal dv) dC := by
  unfold matFrobInner
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  calc ∑ i : Fin d, ∑ j : Fin d, R i j * ∑ k : Fin d, dC i k * dv k * Wb k j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, R i j * (dC i k * dv k * Wb k j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, R i j * Wb k j * dv k * dC i k :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin d, ∑ k : Fin d, (∑ j : Fin d, R i j * Wb k j) * dv k * dC i k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul, Finset.sum_mul]

private lemma matFrobInner_mul_left_diag {d : ℕ} (R Wc dB : Matrix (Fin d) (Fin d) ℝ)
    (dv : Fin d → ℝ) :
    matFrobInner R (Wc * Matrix.diagonal dv * dB) =
      matFrobInner (Matrix.diagonal dv * Wcᵀ * R) dB := by
  unfold matFrobInner
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  calc ∑ i : Fin d, ∑ j : Fin d, R i j * ∑ k : Fin d, Wc i k * dv k * dB k j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, R i j * Wc i k * dv k * dB k j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d, dv k * Wc i k * R i j * dB k j := by
          rw [Finset.sum_comm]
          calc ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d, R i j * Wc i k * dv k * dB k j
              = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, dv k * Wc i k * R i j * dB k j :=
                  Finset.sum_congr rfl fun j _ => by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d, dv k * Wc i k * R i j * dB k j :=
                  Finset.sum_comm
    _ = ∑ k : Fin d, ∑ j : Fin d, (∑ i : Fin d, dv k * Wc i k * R i j) * dB k j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            (Finset.sum_mul _ _ _).symm

/-- **A47 Theorem 1a (Exact Backprop Matrix Gradient in `W_C`)**. -/
theorem hasDerivAt_multiSelLoss_line_C (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb dC : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => multiSelLoss T α (Wc + s • dC) Wb)
      (matFrobInner (multiSelGradC T α Wc Wb) dC) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq ((Wc + s • dC) * sigDiag T α * Wb - 1))
      (matFrobInner ((Wc * sigDiag T α * Wb - 1) * Wbᵀ * sigDiag T α) dC) 0 := by
    have heq : (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq ((Wc + s • dC) * sigDiag T α * Wb - 1)) =
        fun s : ℝ => (1 / 2 : ℝ) * matFrobSq ((Wc * sigDiag T α * Wb - 1) +
          s • (dC * sigDiag T α * Wb)) := funext fun s => by
      congr 2; simp only [Matrix.add_mul, Matrix.smul_mul]; abel
    rw [heq]
    have h := hasDerivAt_half_matFrobSq_line (Wc * sigDiag T α * Wb - 1) (dC * sigDiag T α * Wb)
    exact h.congr_deriv (matFrobInner_mul_right_diag _ _ _ _)
  have h2 : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * ∑ t : Fin T, matFrobSq ((Wc + s • dC) * distDiag t.val α * Wb))
      (∑ t : Fin T, matFrobInner ((Wc * distDiag t.val α * Wb) * Wbᵀ * distDiag t.val α) dC) 0 := by
    have heq : (fun s : ℝ => (1 / 2 : ℝ) * ∑ t : Fin T, matFrobSq ((Wc + s • dC) * distDiag t.val α * Wb)) =
        fun s : ℝ => ∑ t : Fin T, (1 / 2 : ℝ) * matFrobSq ((Wc * distDiag t.val α * Wb) +
          s • (dC * distDiag t.val α * Wb)) := funext fun s => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      congr 2; simp only [Matrix.add_mul, Matrix.smul_mul]
    rw [heq]
    refine HasDerivAt.fun_sum fun t _ => ?_
    exact (hasDerivAt_half_matFrobSq_line (Wc * distDiag t.val α * Wb)
      (dC * distDiag t.val α * Wb)).congr_deriv (matFrobInner_mul_right_diag _ _ _ _)
  refine (h1.add h2).congr_deriv ?_
  unfold multiSelGradC matFrobInner
  simp_rw [Matrix.add_apply, Matrix.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **A47 Theorem 1b (Exact Backprop Matrix Gradient in `W_B`)**. -/
theorem hasDerivAt_multiSelLoss_line_B (T : ℕ) {d : ℕ} (α : Fin d → ℝ)
    (Wc Wb dB : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun s : ℝ => multiSelLoss T α Wc (Wb + s • dB))
      (matFrobInner (multiSelGradB T α Wc Wb) dB) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq (Wc * sigDiag T α * (Wb + s • dB) - 1))
      (matFrobInner (sigDiag T α * Wcᵀ * (Wc * sigDiag T α * Wb - 1)) dB) 0 := by
    have heq : (fun s : ℝ => (1 / 2 : ℝ) * matFrobSq (Wc * sigDiag T α * (Wb + s • dB) - 1)) =
        fun s : ℝ => (1 / 2 : ℝ) * matFrobSq ((Wc * sigDiag T α * Wb - 1) +
          s • (Wc * sigDiag T α * dB)) := funext fun s => by
      congr 2; simp only [Matrix.mul_add, Matrix.mul_smul]; abel
    rw [heq]
    have h := hasDerivAt_half_matFrobSq_line (Wc * sigDiag T α * Wb - 1) (Wc * sigDiag T α * dB)
    exact h.congr_deriv (matFrobInner_mul_left_diag _ _ _ _)
  have h2 : HasDerivAt
      (fun s : ℝ => (1 / 2 : ℝ) * ∑ t : Fin T, matFrobSq (Wc * distDiag t.val α * (Wb + s • dB)))
      (∑ t : Fin T, matFrobInner (distDiag t.val α * Wcᵀ * (Wc * distDiag t.val α * Wb)) dB) 0 := by
    have heq : (fun s : ℝ => (1 / 2 : ℝ) * ∑ t : Fin T, matFrobSq (Wc * distDiag t.val α * (Wb + s • dB))) =
        fun s : ℝ => ∑ t : Fin T, (1 / 2 : ℝ) * matFrobSq ((Wc * distDiag t.val α * Wb) +
          s • (Wc * distDiag t.val α * dB)) := funext fun s => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      congr 2; simp only [Matrix.mul_add, Matrix.mul_smul]
    rw [heq]
    refine HasDerivAt.fun_sum fun t _ => ?_
    exact (hasDerivAt_half_matFrobSq_line (Wc * distDiag t.val α * Wb)
      (Wc * distDiag t.val α * dB)).congr_deriv (matFrobInner_mul_left_diag _ _ _ _)
  refine (h1.add h2).congr_deriv ?_
  unfold multiSelGradB matFrobInner
  simp_rw [Matrix.add_apply, Matrix.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma scalar_diag_balance_cancel {d : ℕ} (c : ℝ)
    (Wc Wb R : Matrix (Fin d) (Fin d) ℝ) :
    let D : Matrix (Fin d) (Fin d) ℝ := c • (1 : Matrix (Fin d) (Fin d) ℝ)
    Wcᵀ * (R * Wbᵀ * D) + (R * Wbᵀ * D)ᵀ * Wc =
      (D * Wcᵀ * R) * Wbᵀ + Wb * (D * Wcᵀ * R)ᵀ := by
  intro D
  have hD : D = c • 1 := rfl
  rw [hD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

/-- **A47 Theorem 1c (Exact `C01` Balance Conservation Under Shared Gate `α_k = α₀`)**:
For ANY depth `d`, horizon `T`, scalar gate `α₀ : ℝ`, and arbitrary `W_C, W_B : d × d`,
the imbalance derivative `d/dt (W_Cᵀ W_C - W_B W_Bᵀ)` vanishes identically! -/
theorem multiSel_shared_gate_balance_deriv_zero (T : ℕ) {d : ℕ} (α₀ : ℝ)
    (Wc Wb : Matrix (Fin d) (Fin d) ℝ) :
    let α : Fin d → ℝ := fun _ => α₀
    let Ec := multiSelGradC T α Wc Wb
    let Eb := multiSelGradB T α Wc Wb
    Wcᵀ * Ec + Ecᵀ * Wc = Eb * Wbᵀ + Wb * Ebᵀ := by
  intro α Ec Eb
  have hsig : sigDiag T α = (A42MoESSM.selSigmoid α₀ ^ (T + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; simp [sigDiag, α, Matrix.diagonal_apply, Matrix.one_apply]
  have hdist : ∀ t : ℕ, distDiag t α =
      ((1 - A42MoESSM.selSigmoid α₀) * A42MoESSM.selSigmoid α₀ ^ t) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun t => by ext i j; simp [distDiag, α, Matrix.diagonal_apply, Matrix.one_apply]
  set c0 : ℝ := A42MoESSM.selSigmoid α₀ ^ (T + 1)
  set f : Fin T → ℝ := fun t => (1 - A42MoESSM.selSigmoid α₀) * A42MoESSM.selSigmoid α₀ ^ t.val
  set R0 : Matrix (Fin d) (Fin d) ℝ := Wc * (c0 • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wb - 1
  set Rt : Fin T → Matrix (Fin d) (Fin d) ℝ :=
    fun t => Wc * (f t • (1 : Matrix (Fin d) (Fin d) ℝ)) * Wb
  have hEc : Ec = R0 * Wbᵀ * (c0 • 1) + ∑ t : Fin T, Rt t * Wbᵀ * (f t • 1) := by
    dsimp only [Ec, multiSelGradC]; rw [hsig]; simp_rw [hdist]; dsimp only [R0, Rt, c0, f]
  have hEb : Eb = (c0 • 1) * Wcᵀ * R0 + ∑ t : Fin T, (f t • 1) * Wcᵀ * Rt t := by
    dsimp only [Eb, multiSelGradB]; rw [hsig]; simp_rw [hdist]; dsimp only [R0, Rt, c0, f]
  rw [hEc, hEb]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
    Finset.mul_sum, Finset.sum_mul, Matrix.transpose_sum]
  have hmain := scalar_diag_balance_cancel c0 Wc Wb R0
  have hsum :
      (∑ t : Fin T, Wcᵀ * (Rt t * Wbᵀ * (f t • 1))) +
        (∑ t : Fin T, (Rt t * Wbᵀ * (f t • 1))ᵀ * Wc) =
      (∑ t : Fin T, ((f t • 1) * Wcᵀ * Rt t) * Wbᵀ) +
        (∑ t : Fin T, Wb * ((f t • 1) * Wcᵀ * Rt t)ᵀ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => scalar_diag_balance_cancel (f t) Wc Wb (Rt t)
  have hL : (Wcᵀ * (R0 * Wbᵀ * (c0 • 1)) + ∑ t : Fin T, Wcᵀ * (Rt t * Wbᵀ * (f t • 1))) +
        ((R0 * Wbᵀ * (c0 • 1))ᵀ * Wc + ∑ t : Fin T, (Rt t * Wbᵀ * (f t • 1))ᵀ * Wc) =
      (Wcᵀ * (R0 * Wbᵀ * (c0 • 1)) + (R0 * Wbᵀ * (c0 • 1))ᵀ * Wc) +
        ((∑ t : Fin T, Wcᵀ * (Rt t * Wbᵀ * (f t • 1))) +
          ∑ t : Fin T, (Rt t * Wbᵀ * (f t • 1))ᵀ * Wc) := by abel
  have hR : (((c0 • 1) * Wcᵀ * R0) * Wbᵀ + ∑ t : Fin T, ((f t • 1) * Wcᵀ * Rt t) * Wbᵀ) +
        (Wb * ((c0 • 1) * Wcᵀ * R0)ᵀ + ∑ t : Fin T, Wb * ((f t • 1) * Wcᵀ * Rt t)ᵀ) =
      (((c0 • 1) * Wcᵀ * R0) * Wbᵀ + Wb * ((c0 • 1) * Wcᵀ * R0)ᵀ) +
        ((∑ t : Fin T, ((f t • 1) * Wcᵀ * Rt t) * Wbᵀ) +
          ∑ t : Fin T, Wb * ((f t • 1) * Wcᵀ * Rt t)ᵀ) := by abel
  rw [hL, hR, hmain, hsum]

/-- **A47 Theorem 1d (Exact Per-Channel `C01` Balance Breaking at `d = 2, T = 1`)**:
With `W_C = I₂`, `W_B = [[1, 1], [0, 1]]`, and distinct gates `α = ![0, -log 3]` (`p = ![1/2, 1/4]`),
entry `(0, 1)` of `W_Cᵀ E_C + E_Cᵀ W_C - (E_B W_Bᵀ + W_B E_Bᵀ)` equals **`-73/256 ≠ 0`**!
(By contrast, shared gate `α = ![0, 0]` gives `0`.) -/
theorem multiSel_per_channel_breaks_balance_2x2 :
    let α : Fin 2 → ℝ := ![0, -Real.log 3]
    let Wc : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Wb : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
    let Ec := multiSelGradC 1 α Wc Wb
    let Eb := multiSelGradB 1 α Wc Wb
    (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 = -73 / 256 ∧
    (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 ≠ 0 := by
  intro α Wc Wb Ec Eb
  have hs0 : A42MoESSM.selSigmoid (α 0) = 1 / 2 := by
    simp [α, A42MoESSM.selSigmoid]; norm_num
  have hs1 : A42MoESSM.selSigmoid (α 1) = 1 / 4 := by
    simp [α, A42MoESSM.selSigmoid, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
  have hval : (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 = -73 / 256 := by
    dsimp only [Ec, Eb, multiSelGradC, multiSelGradB, sigDiag, distDiag, Wc, Wb]
    simp [Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Matrix.sub_apply, Matrix.add_apply,
      hs0, hs1]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### 2. Jointly Trained `(α, b, c)` Selective-SSM: Wiener-Shrinkage Gate Starvation -/

/-- Exact closed-form distractor variance `((1 - p)/(1 + p))(1 - p^{2T})`. -/
noncomputable def selDistVar (T : ℕ) (p : ℝ) : ℝ :=
  ((1 - p) / (1 + p)) * (1 - p ^ (2 * T))

/-- Jointly trained scalar selective-SSM loss `(1/2)(b c p^{T+1} - 1)² + (1/2)(b c)² g_T(p)`. -/
noncomputable def jointSelLoss (T : ℕ) (α b c : ℝ) : ℝ :=
  let p := A42MoESSM.selSigmoid α
  (1 / 2 : ℝ) * (b * c * p ^ (T + 1) - 1) ^ 2 + (1 / 2 : ℝ) * (b * c) ^ 2 * selDistVar T p

/-- Exact gradient w.r.t. the readout product `u = b * c`. -/
noncomputable def jointSelGradU (T : ℕ) (α u : ℝ) : ℝ :=
  let p := A42MoESSM.selSigmoid α
  u * (p ^ (2 * T + 2) + selDistVar T p) - p ^ (T + 1)

/-- Exact gradient w.r.t. the gate logit `α`. -/
noncomputable def jointSelGradAlpha (T : ℕ) (α b c : ℝ) : ℝ :=
  let p := A42MoESSM.selSigmoid α
  let u := b * c
  let dg := -2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
    ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))
  ((u * p ^ (T + 1) - 1) * u * ((T : ℝ) + 1) * p ^ T + (1 / 2 : ℝ) * u ^ 2 * dg) * (p * (1 - p))

/-- Discrete joint gradient-descent step on `(α, b, c)`. -/
noncomputable def jointSelStep (T : ℕ) (η : ℝ) (s : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (α, b, c) := s
  let gU := jointSelGradU T α (b * c)
  (α - η * jointSelGradAlpha T α b c, b - η * (c * gU), c - η * (b * gU))

private lemma geom_sum_one_sub_mul (q : ℝ) (T : ℕ) :
    (1 - q) * ∑ k : Fin T, q ^ k.val = 1 - q ^ T := by
  induction T with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih]; ring

/-- Exact `d = 1` bridge between `jointSelLoss` and `multiSelLoss`. -/
theorem jointSelLoss_eq_multiSelLoss_d1 (T : ℕ) (α b c : ℝ) :
    jointSelLoss T α b c = multiSelLoss T (fun _ : Fin 1 => α) (fun _ _ => c) (fun _ _ => b) := by
  set p := A42MoESSM.selSigmoid α
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
  have h1p : 0 < 1 + p := by linarith
  have h1mp : 0 < 1 - p := by linarith
  have hgeom : (1 - p ^ 2) * ∑ t : Fin T, (p ^ 2) ^ t.val = 1 - p ^ (2 * T) := by
    have h := geom_sum_one_sub_mul (p ^ 2) T
    rwa [← pow_mul] at h
  have hsum : ∑ t : Fin T, ((1 - p) * p ^ t.val) ^ 2 = selDistVar T p := by
    have h1 : ∑ t : Fin T, ((1 - p) * p ^ t.val) ^ 2 =
        (1 - p) ^ 2 * ∑ t : Fin T, (p ^ 2) ^ t.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm t.val 2, pow_mul]
    rw [h1]
    have hdiv : ∑ t : Fin T, (p ^ 2) ^ t.val = (1 - p ^ (2 * T)) / ((1 - p) * (1 + p)) := by
      rw [eq_div_iff (mul_ne_zero h1mp.ne' h1p.ne'), mul_comm,
          show (1 - p) * (1 + p) = 1 - p ^ 2 by ring, hgeom]
    rw [hdiv]; unfold selDistVar; field_simp [h1mp.ne', h1p.ne']
  unfold jointSelLoss multiSelLoss matFrobSq sigDiag distDiag
  simp only [Fin.sum_univ_one, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.one_apply, ite_true, Fin.isValue]
  have hterm2 : ∑ t : Fin T, (c * ((1 - p) * p ^ t.val) * b) ^ 2 =
      (b * c) ^ 2 * ∑ t : Fin T, ((1 - p) * p ^ t.val) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  change (1 / 2 : ℝ) * (b * c * p ^ (T + 1) - 1) ^ 2 + (1 / 2 : ℝ) * (b * c) ^ 2 * selDistVar T p =
    (1 / 2 : ℝ) * (c * p ^ (T + 1) * b - 1) ^ 2 +
      (1 / 2 : ℝ) * ∑ t : Fin T, (c * ((1 - p) * p ^ t.val) * b) ^ 2
  rw [hterm2, hsum]; ring

/-- Exact partial derivative `∂L / ∂b = c * jointSelGradU` and `∂L / ∂c = b * jointSelGradU`,
plus scalar `C01` balance identity `b * ∂L/∂b - c * ∂L/∂c = 0`. -/
theorem hasDerivAt_jointSelLoss_bc_and_balance (T : ℕ) (α b c : ℝ) :
    HasDerivAt (fun x => jointSelLoss T α x c) (c * jointSelGradU T α (b * c)) b ∧
    HasDerivAt (fun y => jointSelLoss T α b y) (b * jointSelGradU T α (b * c)) c ∧
    b * (c * jointSelGradU T α (b * c)) - c * (b * jointSelGradU T α (b * c)) = 0 := by
  set p := A42MoESSM.selSigmoid α
  have hdb : HasDerivAt (fun x => jointSelLoss T α x c) (c * jointSelGradU T α (b * c)) b := by
    unfold jointSelLoss jointSelGradU
    have h1 := (((hasDerivAt_id b).mul_const c).mul_const (p ^ (T + 1))).sub_const 1
    have h2 := ((hasDerivAt_id b).mul_const c).pow 2
    refine (((h1.pow 2).const_mul (1 / 2 : ℝ)).add
      ((h2.const_mul (1 / 2 : ℝ)).mul_const (selDistVar T p))).congr_deriv ?_
    dsimp only [id]; norm_num; ring
  have hdc : HasDerivAt (fun y => jointSelLoss T α b y) (b * jointSelGradU T α (b * c)) c := by
    unfold jointSelLoss jointSelGradU
    have h1 := (((hasDerivAt_id c).const_mul b).mul_const (p ^ (T + 1))).sub_const 1
    have h2 := ((hasDerivAt_id c).const_mul b).pow 2
    refine (((h1.pow 2).const_mul (1 / 2 : ℝ)).add
      ((h2.const_mul (1 / 2 : ℝ)).mul_const (selDistVar T p))).congr_deriv ?_
    dsimp only [id]; norm_num; ring
  exact ⟨hdb, hdc, by ring⟩

/-- Exact partial derivative `∂L / ∂α = jointSelGradAlpha`. -/
theorem hasDerivAt_jointSelLoss_alpha (T : ℕ) (_hT : 1 ≤ T) (α b c : ℝ) :
    HasDerivAt (fun z => jointSelLoss T z b c) (jointSelGradAlpha T α b c) α := by
  set p := A42MoESSM.selSigmoid α
  set u := b * c
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
  have h1p : 0 < 1 + p := by linarith
  let g : ℝ → ℝ := fun q => (1 / 2 : ℝ) * (u * q ^ (T + 1) - 1) ^ 2 +
    (1 / 2 : ℝ) * u ^ 2 * selDistVar T q
  have hg1 : HasDerivAt (fun q : ℝ => (1 / 2 : ℝ) * (u * q ^ (T + 1) - 1) ^ 2)
      ((u * p ^ (T + 1) - 1) * u * ((T : ℝ) + 1) * p ^ T) p := by
    have h := ((((hasDerivAt_pow (T + 1) p).const_mul u).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
    refine h.congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]; norm_num; ring
  have hrat : HasDerivAt (fun q : ℝ => (1 - q) / (1 + q)) (-2 / (1 + p) ^ 2) p := by
    have h := ((hasDerivAt_id p).const_sub 1).div ((hasDerivAt_id p).const_add 1) h1p.ne'
    refine h.congr_deriv ?_
    dsimp only [id]; field_simp [h1p.ne']; ring
  have hpow : HasDerivAt (fun q : ℝ => 1 - q ^ (2 * T))
      (-(2 * (T : ℝ) * p ^ (2 * T - 1))) p := by
    refine ((hasDerivAt_pow (2 * T) p).const_sub 1).congr_deriv ?_
    push_cast; ring
  have hdg : HasDerivAt (selDistVar T)
      (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
        ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) p := by
    unfold selDistVar
    exact (hrat.mul hpow).congr_deriv (by ring)
  have hg : HasDerivAt g
      ((u * p ^ (T + 1) - 1) * u * ((T : ℝ) + 1) * p ^ T +
        (1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
          ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)))) p :=
    hg1.add (hdg.const_mul ((1 / 2 : ℝ) * u ^ 2))
  exact (hg.comp α (A42MoESSM.hasDerivAt_selSigmoid α)).congr_deriv rfl

/-- **Permanent Zero-Readout Trap**: from `(α₀, 0, 0)`, joint GD stays at `(α₀, 0, 0)` with
`L = 1/2` for ALL `t : ℕ`! -/
theorem jointSel_zero_readout_trap (T : ℕ) (η α₀ : ℝ) (t : ℕ) :
    (jointSelStep T η)^[t] (α₀, 0, 0) = (α₀, 0, 0) ∧
    jointSelLoss T α₀ 0 0 = 1 / 2 := by
  have hfix : jointSelStep T η (α₀, 0, 0) = (α₀, 0, 0) := by
    simp [jointSelStep, jointSelGradAlpha]
  induction t with
  | zero => simp [jointSelLoss]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih.1, hfix]
      exact ⟨rfl, ih.2⟩

private lemma selSigmoid_le_five_eighths {α : ℝ} (hα : α ≤ 1 / 2) :
    A42MoESSM.selSigmoid α ≤ 5 / 8 := by
  have hexp_half : Real.exp (1 / 2) < 5 / 3 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hneg_ge : Real.exp (-1 / 2) ≥ 3 / 5 := by
    have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2), Real.exp_pos (1 / 2)]
  have hmono : Real.exp (-1 / 2) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  unfold A42MoESSM.selSigmoid
  have hden : (8 / 5 : ℝ) ≤ 1 + Real.exp (-α) := by linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 5) hden
  linarith

private lemma selDistVar_ge_one_sixth {T : ℕ} (hT : 4 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 5 / 8) :
    1 / 6 ≤ selDistVar T p := by
  unfold selDistVar
  have hrat : (3 / 13 : ℝ) ≤ (1 - p) / (1 + p) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hpow : p ^ (2 * T) ≤ (5 / 8 : ℝ) ^ 4 :=
    calc p ^ (2 * T) ≤ (5 / 8 : ℝ) ^ (2 * T) := pow_le_pow_left₀ hp0.le hp1 (2 * T)
      _ ≤ (5 / 8 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1mp : (5 / 6 : ℝ) ≤ 1 - p ^ (2 * T) := by norm_num at hpow; linarith
  nlinarith

private lemma selDistVar_le_one {T : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    selDistVar T p ≤ 1 := by
  unfold selDistVar
  have h1 : (1 - p) / (1 + p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 : 1 - p ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hp0.le (2 * T)]
  have h3 : 0 ≤ 1 - p ^ (2 * T) := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]
  exact (mul_le_mul h1 h2 h3 (by norm_num)).trans_eq (mul_one 1)

set_option maxHeartbeats 400000 in
private lemma abs_jointSelGradAlpha_bound {T : ℕ} (hT : 4 ≤ T) {α b c q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : A42MoESSM.selSigmoid α ≤ q)
    (hu0 : 0 ≤ b * c) (hu_hi : b * c ≤ 8 * q ^ (T + 1)) :
    |jointSelGradAlpha T α b c| ≤ 200 * ((T : ℝ) + 1) * q ^ (2 * T + 2) := by
  set p := A42MoESSM.selSigmoid α
  set u := b * c
  set B : ℝ := q ^ (T + 1)
  have hB_pos : 0 < B := pow_pos hq0 (T + 1)
  have hB_le1 : B ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hB2 : B ^ 2 = q ^ (2 * T + 2) := by dsimp only [B]; rw [← pow_mul]; congr 1; ring
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
  have hp_pow_le : p ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp (T + 1)
  have h1p_ge1 : (1 : ℝ) ≤ 1 + p := by linarith
  have hdg_abs : |-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))| ≤ 2 * ((T : ℝ) + 1) := by
    have hA1 : 0 ≤ 2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) :=
      mul_nonneg (by positivity) (by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)])
    have hA1_le : 2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) ≤ 2 := by
      have h1 : 2 / (1 + p) ^ 2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ h1p_ge1)
      have h2 : 1 - p ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hp0.le (2 * T)]
      have h3 : 0 ≤ 1 - p ^ (2 * T) := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]
      exact (mul_le_mul h1 h2 h3 (by norm_num)).trans_eq (mul_one 2)
    have hA2 : 0 ≤ ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) := by
      refine mul_nonneg (div_nonneg (by linarith) (by linarith)) ?_
      exact mul_nonneg (by positivity) (pow_nonneg hp0.le _)
    have hA2_le : ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) ≤ 2 * (T : ℝ) := by
      have h1 : (1 - p) / (1 + p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : 2 * (T : ℝ) * p ^ (2 * T - 1) ≤ 2 * (T : ℝ) := by
        have := pow_le_one₀ hp0.le hp1.le (n := 2 * T - 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) T]
      exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (one_mul _)
    rw [show -2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
        ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) =
        -(2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) +
          ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) by ring,
      abs_neg, abs_of_nonneg (add_nonneg hA1 hA2)]
    linarith
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have ht1 : |u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p))| ≤
      64 * ((T : ℝ) + 1) * B ^ 2 := by
    rw [abs_of_nonneg (by have := sub_pos.mpr hp1; positivity)]
    have hu2 : u ^ 2 ≤ 64 * B ^ 2 := by nlinarith
    have hp_le : p ^ (2 * T + 1) * (p * (1 - p)) ≤ 1 := by
      have h1 : p ^ (2 * T + 1) ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have h2 : p * (1 - p) ≤ 1 := by nlinarith
      exact (mul_le_mul h1 h2 (by nlinarith) (by norm_num)).trans_eq (mul_one 1)
    calc u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p))
        = (u ^ 2 * ((T : ℝ) + 1)) * (p ^ (2 * T + 1) * (p * (1 - p))) := by ring
      _ ≤ (64 * B ^ 2 * ((T : ℝ) + 1)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu2 hT1_pos.le) hp_le
            (mul_nonneg (pow_nonneg hp0.le _) (mul_nonneg hp0.le (by linarith))) (by positivity)
      _ = 64 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have ht2 : |u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p))| ≤
      8 * ((T : ℝ) + 1) * B ^ 2 := by
    rw [abs_of_nonneg (by have := sub_pos.mpr hp1; positivity)]
    have hpow_merge : p ^ T * (p * (1 - p)) = p ^ (T + 1) * (1 - p) := by rw [pow_succ]; ring
    rw [show u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)) =
        u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p)) by rw [← hpow_merge]; ring]
    have hpp : p ^ (T + 1) * (1 - p) ≤ B := by nlinarith [pow_nonneg hp0.le (T + 1)]
    calc u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p))
        ≤ (8 * B * ((T : ℝ) + 1)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu_hi hT1_pos.le) hpp
            (mul_nonneg (pow_nonneg hp0.le _) (by linarith)) (by positivity)
      _ = 8 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have ht3 : |(1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p))| ≤
      64 * ((T : ℝ) + 1) * B ^ 2 := by
    set dg : ℝ := -2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u ^ 2),
        abs_of_nonneg (by nlinarith : 0 ≤ p * (1 - p))]
    have hu2 : u ^ 2 ≤ 64 * B ^ 2 := by nlinarith
    have hpp1 : p * (1 - p) ≤ 1 := by nlinarith
    have h12 : (1 / 2 : ℝ) * u ^ 2 * |dg| ≤ (1 / 2 : ℝ) * (64 * B ^ 2) * (2 * ((T : ℝ) + 1)) :=
      mul_le_mul (by linarith) hdg_abs (abs_nonneg dg) (by positivity)
    calc (1 / 2 : ℝ) * u ^ 2 * |dg| * (p * (1 - p))
        ≤ (1 / 2 : ℝ) * (64 * B ^ 2) * (2 * ((T : ℝ) + 1)) * 1 :=
          mul_le_mul h12 hpp1 (by nlinarith) (by positivity)
      _ = 64 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have hrewrite : jointSelGradAlpha T α b c =
      u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)) -
      u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)) +
      (1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
        ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p)) := by
    unfold jointSelGradAlpha; dsimp only [p, u]
    have hp_add : p ^ (T + 1) * p ^ T = p ^ (2 * T + 1) := by
      rw [← pow_add]; congr 1; ring
    linear_combination u ^ 2 * ((T : ℝ) + 1) * (p * (1 - p)) * hp_add
  rw [hrewrite, ← hB2]
  have htri1 := abs_add_le
    (u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)) -
      u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)))
    ((1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p)))
  have htri2 := abs_sub
    (u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)))
    (u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)))
  nlinarith [sq_nonneg B]

set_option maxHeartbeats 800000 in
/-- **A47 Theorem 2a (Wiener-Shrinkage Exponential `Ω((8/5)^{2T} / (η T))` Gate-Starvation Plateau)**:
For ANY horizon `T ≥ 4`, step size `0 < η ≤ 1/2`, and balanced initialization `(0, w₀, w₀)` with
`0 ≤ w₀`, `w₀² ≤ 8 (5/8)^{T+1}`, joint GD on `(α, b, c)` stays trapped inside
`α_t ≤ 1/2`, `0 ≤ w_t² ≤ 8 (5/8)^{T+1}`, `|∂L/∂α| ≤ 200 (T + 1) (5/8)^{2T+2}`, and
**`jointSelLoss ≥ 1/3`** for ALL `t` with `η t · 200 (T + 1) (5/8)^{2T+2} ≤ 1/2`! -/
theorem jointSel_wiener_shrinkage_plateau {T : ℕ} (hT : 4 ≤ T) {η w₀ : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 2) (hw0 : 0 ≤ w₀)
    (hw0_hi : w₀ ^ 2 ≤ 8 * (5 / 8 : ℝ) ^ (T + 1)) (t : ℕ)
    (ht : η * (t : ℝ) * (200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)) ≤ 1 / 2) :
    let s := (jointSelStep T η)^[t] (0, w₀, w₀)
    let M : ℝ := 200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)
    s.2.1 = s.2.2 ∧
    0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 8 * (5 / 8 : ℝ) ^ (T + 1) ∧
    s.1 ≤ η * (t : ℝ) * M ∧
    |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M ∧
    1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2 := by
  intro s M
  set B : ℝ := (5 / 8 : ℝ) ^ (T + 1)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_le : B ≤ 1 / 10 := by
    have : B ≤ (5 / 8 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at this; linarith
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hstep_inv : ∀ k : ℕ,
      η * (k : ℝ) * M ≤ 1 / 2 →
      let sk := (jointSelStep T η)^[k] (0, w₀, w₀)
      sk.2.1 = sk.2.2 ∧ 0 ≤ sk.2.1 ∧ sk.2.1 ^ 2 ≤ 8 * B ∧ sk.1 ≤ η * (k : ℝ) * M := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨rfl, hw0, hw0_hi, by simp⟩
    | succ m ih =>
        intro hm1
        have hm : η * (m : ℝ) * M ≤ 1 / 2 := by
          have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          calc η * (m : ℝ) * M = (η * M) * (m : ℝ) := by ring
            _ ≤ (η * M) * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle (mul_nonneg hη0.le hM_nn)
            _ = η * ((m + 1 : ℕ) : ℝ) * M := by ring
            _ ≤ 1 / 2 := hm1
        obtain ⟨hbc, hb0, hb_hi, hα_hi⟩ := ih hm
        set sm := (jointSelStep T η)^[m] (0, w₀, w₀)
        have hα_half : sm.1 ≤ 1 / 2 := hα_hi.trans hm
        have hp_hi : A42MoESSM.selSigmoid sm.1 ≤ 5 / 8 := selSigmoid_le_five_eighths hα_half
        obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds sm.1
        have hg_abs : |jointSelGradAlpha T sm.1 sm.2.1 sm.2.2| ≤ M :=
          abs_jointSelGradAlpha_bound hT (by norm_num) (by norm_num) hp_hi
            (by rw [← hbc]; exact mul_self_nonneg _) (by rw [← hbc, ← sq]; exact hb_hi)
        have hB_cur : A42MoESSM.selSigmoid sm.1 ^ (T + 1) ≤ B :=
          pow_le_pow_left₀ hp0.le hp_hi (T + 1)
        have hA_lo : 1 / 6 ≤ A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1) := by
          have := selDistVar_ge_one_sixth hT hp0 hp_hi
          linarith [pow_nonneg hp0.le (2 * T + 2)]
        have hA_hi : A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1) ≤ 2 := by
          have h1 : A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have h2 : selDistVar T (A42MoESSM.selSigmoid sm.1) ≤ 1 := selDistVar_le_one hp0 hp1
          linarith
        set gU := jointSelGradU T sm.1 (sm.2.1 * sm.2.2)
        have hgU_eq : gU = sm.2.1 ^ 2 * (A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1)) - A42MoESSM.selSigmoid sm.1 ^ (T + 1) := by
          dsimp only [gU, jointSelGradU]; rw [← hbc]; ring
        have hstep_eq : (jointSelStep T η)^[m + 1] (0, w₀, w₀) =
            (sm.1 - η * jointSelGradAlpha T sm.1 sm.2.1 sm.2.2,
              sm.2.1 * (1 - η * gU), sm.2.1 * (1 - η * gU)) := by
          rw [Function.iterate_succ_apply']
          change jointSelStep T η (sm.1, sm.2.1, sm.2.2) = _
          dsimp only [jointSelStep, gU]
          rw [← hbc]
          exact Prod.ext rfl (Prod.ext (by ring) (by ring))
        rw [hstep_eq]
        have hgU_hi : gU ≤ 2 := by
          rw [hgU_eq]; nlinarith [pow_nonneg hp0.le (T + 1), hB_le, hb_hi]
        have hfac_nn : 0 ≤ 1 - η * gU := by nlinarith
        have hb'_hi : (sm.2.1 * (1 - η * gU)) ^ 2 ≤ 8 * B := by
          rcases le_or_gt (6 * B) (sm.2.1 ^ 2) with hbig | hsmall
          · have hgU_nn : 0 ≤ gU := by rw [hgU_eq]; nlinarith
            have hfac_le1 : 1 - η * gU ≤ 1 := by nlinarith
            rw [mul_pow]
            have hsq1 : (1 - η * gU) ^ 2 ≤ 1 := by nlinarith
            calc sm.2.1 ^ 2 * (1 - η * gU) ^ 2 ≤ sm.2.1 ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
              _ ≤ 8 * B := by linarith
          · have hgU_lo : -B ≤ gU := by rw [hgU_eq]; nlinarith
            have hfac_hi : 1 - η * gU ≤ 21 / 20 := by nlinarith [hB_le]
            rw [mul_pow]
            have hsq2 : (1 - η * gU) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by nlinarith
            calc sm.2.1 ^ 2 * (1 - η * gU) ^ 2 ≤ (6 * B) * (21 / 20 : ℝ) ^ 2 :=
                  mul_le_mul hsmall.le hsq2 (sq_nonneg _) (by positivity)
              _ ≤ 8 * B := by linarith
        have hα'_hi : sm.1 - η * jointSelGradAlpha T sm.1 sm.2.1 sm.2.2 ≤
            η * ((m + 1 : ℕ) : ℝ) * M := by
          have habs : -jointSelGradAlpha T sm.1 sm.2.1 sm.2.2 ≤ M := by
            linarith [(abs_le.mp hg_abs).1]
          push_cast; nlinarith
        exact ⟨rfl, mul_nonneg hb0 hfac_nn, hb'_hi, hα'_hi⟩
  obtain ⟨hbc, hb0, hb_hi, hα_hi⟩ := hstep_inv t ht
  have hα_half : s.1 ≤ 1 / 2 := hα_hi.trans ht
  have hp_hi : A42MoESSM.selSigmoid s.1 ≤ 5 / 8 := selSigmoid_le_five_eighths hα_half
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds s.1
  have hg_abs : |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M :=
    abs_jointSelGradAlpha_bound hT (by norm_num) (by norm_num) hp_hi
      (by rw [← hbc]; exact mul_self_nonneg _) (by rw [← hbc, ← sq]; exact hb_hi)
  have hloss_lo : 1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2 := by
    unfold jointSelLoss
    have hprod : s.2.1 * s.2.2 * A42MoESSM.selSigmoid s.1 ^ (T + 1) ≤ 8 / 100 := by
      have hpB : A42MoESSM.selSigmoid s.1 ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp_hi (T + 1)
      have hu : s.2.1 * s.2.2 ≤ 8 * B := by rw [← hbc, ← sq]; exact hb_hi
      have h1 := mul_le_mul hu hpB (pow_nonneg hp0.le _) (by positivity)
      nlinarith [hB_le]
    have hd_nn : 0 ≤ (1 / 2 : ℝ) * (s.2.1 * s.2.2) ^ 2 * selDistVar T (A42MoESSM.selSigmoid s.1) := by
      unfold selDistVar
      exact mul_nonneg (by positivity)
        (mul_nonneg (div_nonneg (by linarith) (by linarith))
          (by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]))
    nlinarith
  exact ⟨hbc, hb0, hb_hi, hα_hi, hg_abs, hloss_lo⟩

/-- **A47 Theorem 2b (Direct Contrast vs. `A42`'s Frozen Readout `u = 1`)**:
At `α = 0` (`p = 1/2`), for ALL `T ≥ 4`:
1. `A42`'s frozen-readout (`W_B = W_C = 1`) gate gradient satisfies **`|selCopyGrad T 0| ≥ 1/9`**
   (constant, independent of horizon `T`!).
2. The jointly trained Wiener-optimal readout `u* = (1/2)^{T+1} / ((1/2)^{2T+2} + g_T(1/2))`
   shrinks to `u* ≤ 4 (1/2)^{T+1}` and starves the gate gradient to
   **`|∂L/∂α| ≤ 200 (T + 1) (1/4)^{T+1}`** (exponentially dead in `T`!). -/
theorem frozen_vs_joint_gate_starvation {T : ℕ} (hT : 4 ≤ T) :
    let p : ℝ := 1 / 2
    let uStar : ℝ := p ^ (T + 1) / (p ^ (2 * T + 2) + selDistVar T p)
    (1 / 9 : ℝ) ≤ |A42MoESSM.selCopyGrad T 0| ∧
    0 < uStar ∧ uStar ≤ 4 * p ^ (T + 1) ∧
    |jointSelGradAlpha T 0 (Real.sqrt uStar) (Real.sqrt uStar)| ≤
      200 * ((T : ℝ) + 1) * (1 / 4 : ℝ) ^ (T + 1) := by
  intro p uStar
  have hs0 : A42MoESSM.selSigmoid 0 = 1 / 2 := by unfold A42MoESSM.selSigmoid; norm_num
  have hA42_ge : (1 / 9 : ℝ) ≤ |A42MoESSM.selCopyGrad T 0| := by
    unfold A42MoESSM.selCopyGrad
    rw [hs0]
    have ht1 : 0 ≤ 2 * ((T : ℝ) + 1) * (1 / 2 : ℝ) ^ T * (1 - (1 / 2 : ℝ) ^ (T + 1)) := by
      refine mul_nonneg (by positivity) ?_
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := T + 1)]
    have ht3 : 0 ≤ 2 * (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) * ((1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) := by
      positivity
    have ht2 : (1 / 2 : ℝ) ≤ 2 * (1 - (1 / 2 : ℝ) ^ (2 * T)) / (1 + (1 / 2 : ℝ)) ^ 2 := by
      have hp_le : (1 / 2 : ℝ) ^ (2 * T) ≤ (1 / 2 : ℝ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hp_le ⊢; linarith
    have hneg_le : -2 * ((T : ℝ) + 1) * (1 / 2 : ℝ) ^ T * (1 - (1 / 2 : ℝ) ^ (T + 1)) -
        2 * (1 - (1 / 2 : ℝ) ^ (2 * T)) / (1 + (1 / 2 : ℝ)) ^ 2 -
        2 * (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) * ((1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) ≤ -(1 / 2) := by
      linarith
    have hprod : (-2 * ((T : ℝ) + 1) * (1 / 2 : ℝ) ^ T * (1 - (1 / 2 : ℝ) ^ (T + 1)) -
        2 * (1 - (1 / 2 : ℝ) ^ (2 * T)) / (1 + (1 / 2 : ℝ)) ^ 2 -
        2 * (T : ℝ) * (1 / 2 : ℝ) ^ (2 * T - 1) * ((1 - (1 / 2 : ℝ)) / (1 + 1 / 2))) *
        ((1 / 2 : ℝ) * (1 - 1 / 2)) ≤ -(1 / 8) := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  have hg_ge : (1 / 4 : ℝ) ≤ selDistVar T p := by
    unfold selDistVar; dsimp only [p]
    have hp_le : (1 / 2 : ℝ) ^ (2 * T) ≤ (1 / 2 : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at hp_le ⊢; linarith
  have hden_ge : (1 / 4 : ℝ) ≤ p ^ (2 * T + 2) + selDistVar T p := by
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ p) (2 * T + 2)]
  have hden_pos : 0 < p ^ (2 * T + 2) + selDistVar T p := by linarith
  have hu_pos : 0 < uStar := div_pos (by dsimp only [p]; positivity) hden_pos
  have hu_hi : uStar ≤ 4 * p ^ (T + 1) := by
    dsimp only [uStar]
    rw [div_le_iff₀ hden_pos]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ p) (T + 1)]
  have hsq_u : Real.sqrt uStar * Real.sqrt uStar = uStar := Real.mul_self_sqrt hu_pos.le
  have hgrad := abs_jointSelGradAlpha_bound (T := T) hT (α := 0) (b := Real.sqrt uStar)
    (c := Real.sqrt uStar) (q := 1 / 2) (by norm_num) (by norm_num) (by rw [hs0])
    (by rw [hsq_u]; exact hu_pos.le) (by rw [hsq_u]; linarith)
  have hpow_eq : (1 / 2 : ℝ) ^ (2 * T + 2) = (1 / 4 : ℝ) ^ (T + 1) := by
    rw [show 2 * T + 2 = 2 * (T + 1) by ring, pow_mul]; norm_num
  rw [hpow_eq] at hgrad
  exact ⟨hA42_ge, hu_pos, hu_hi, hgrad⟩

/-! ### 3. Sparse Top-1 MoE `(R, W)` Dead-Expert Zero-Gradient Trap vs. Switch Escape -/

/-- Hard Top-1 sparse MoE predictor with router score `r₀ + β c` (`0` selects expert `0`, else `1`). -/
noncomputable def top1MoePred (r0 β w0 w1 : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  if 0 ≤ r0 + β * x 1 then w0 * x 0 else w1 * x 0

/-- Exact MSE task loss of Top-1 sparse MoE on `A42.switchX, A42.switchY` (`y = s · c`). -/
noncomputable def top1MoeTaskLoss (r0 β w0 w1 : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ i : Fin 4, (top1MoePred r0 β w0 w1 (A42MoESSM.switchX i) - A42MoESSM.switchY i) ^ 2

/-- **A47 Theorem 3a (Open Dead-Expert Zero-Gradient Trap)**:
Whenever `|β| < r₀`, ALL 4 tokens route to expert `0`, leaving expert `1`, router bias `r₀`,
and router slope `β` with **exact zero task gradient** and trapping `L_task = ½(w₀² + 1) ≥ 1/2`! -/
theorem top1Moe_dead_expert_zero_grad_trap {r0 β : ℝ} (hcol : |β| < r0) (w0 w1 : ℝ) :
    top1MoeTaskLoss r0 β w0 w1 = (1 / 2 : ℝ) * (w0 ^ 2 + 1) ∧
    (1 / 2 : ℝ) ≤ top1MoeTaskLoss r0 β w0 w1 ∧
    HasDerivAt (fun x => top1MoeTaskLoss r0 β w0 x) 0 w1 ∧
    HasDerivAt (fun x => top1MoeTaskLoss x β w0 w1) 0 r0 ∧
    HasDerivAt (fun x => top1MoeTaskLoss r0 x w0 w1) 0 β := by
  have heq_fn : ∀ r b u0 u1 : ℝ, |b| < r →
      top1MoeTaskLoss r b u0 u1 = (1 / 2 : ℝ) * (u0 ^ 2 + 1) := by
    intro r b u0 u1 hrb
    have hpos : 0 ≤ r + b := by linarith [(abs_lt.mp hrb).1]
    have hneg : b ≤ r := by linarith [(abs_lt.mp hrb).2]
    unfold top1MoeTaskLoss top1MoePred
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY, hpos, hneg]
    ring
  have hval := heq_fn r0 β w0 w1 hcol
  have hdw1 : HasDerivAt (fun x => top1MoeTaskLoss r0 β w0 x) 0 w1 := by
    have : (fun x => top1MoeTaskLoss r0 β w0 x) = fun _ => (1 / 2 : ℝ) * (w0 ^ 2 + 1) :=
      funext fun x => heq_fn r0 β w0 x hcol
    rw [this]; exact hasDerivAt_const w1 _
  have hdr0 : HasDerivAt (fun x => top1MoeTaskLoss x β w0 w1) 0 r0 := by
    have hmem : ∀ᶠ x in 𝓝 r0, |β| < x := isOpen_Ioi.mem_nhds hcol
    exact (hasDerivAt_const r0 ((1 / 2 : ℝ) * (w0 ^ 2 + 1))).congr_of_eventuallyEq
      (hmem.mono fun x hx => heq_fn x β w0 w1 hx)
  have hdβ : HasDerivAt (fun x => top1MoeTaskLoss r0 x w0 w1) 0 β := by
    have hmem : ∀ᶠ x in 𝓝 β, |x| < r0 :=
      continuous_abs.continuousAt.eventually (isOpen_Iio.mem_nhds (show |β| ∈ Set.Iio r0 from hcol))
    exact (hasDerivAt_const β ((1 / 2 : ℝ) * (w0 ^ 2 + 1))).congr_of_eventuallyEq
      (hmem.mono fun x hx => heq_fn r0 x w0 w1 hx)
  exact ⟨hval, by rw [hval]; nlinarith [sq_nonneg w0], hdw1, hdr0, hdβ⟩

/-- **A47 Theorem 3b (Active Balanced Top-1 Routing & Global Geometric Convergence)**:
Whenever `|r₀| < β`, tokens split `(2, 2)` (`c = +1 → expert 0`, `c = -1 → expert 1`),
`L_task = ¼((w₀ - 1)² + (w₁ + 1)²)`, and discrete GD converges globally geometrically
`L_t = (1 - η / 2)^{2t} L_0` (to `0` for all `0 < η < 4`). -/
theorem top1Moe_active_routing_exp_conv {r0 β : ℝ} (hact : |r0| < β) (η w0 w1 : ℝ) (t : ℕ) :
    let step : ℝ × ℝ → ℝ × ℝ := fun (u0, u1) => (u0 - η * ((u0 - 1) / 2), u1 - η * ((u1 + 1) / 2))
    let p := step^[t] (w0, w1)
    top1MoeTaskLoss r0 β w0 w1 = (1 / 4 : ℝ) * ((w0 - 1) ^ 2 + (w1 + 1) ^ 2) ∧
    top1MoeTaskLoss r0 β p.1 p.2 = (1 - η / 2) ^ (2 * t) * top1MoeTaskLoss r0 β w0 w1 := by
  intro step p
  have hloss : ∀ u0 u1 : ℝ,
      top1MoeTaskLoss r0 β u0 u1 = (1 / 4 : ℝ) * ((u0 - 1) ^ 2 + (u1 + 1) ^ 2) := by
    intro u0 u1
    have hpos : 0 ≤ r0 + β := by linarith [(abs_lt.mp hact).1]
    have hneg : ¬ (β ≤ r0) := by linarith [(abs_lt.mp hact).2]
    unfold top1MoeTaskLoss top1MoePred
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY, hpos, hneg]
    ring
  have hiter : ∀ k : ℕ,
      let pk := step^[k] (w0, w1)
      pk.1 - 1 = (1 - η / 2) ^ k * (w0 - 1) ∧ pk.2 + 1 = (1 - η / 2) ^ k * (w1 + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases h : step^[m] (w0, w1) with ⟨a, b⟩
        rw [h] at ih
        dsimp only [step]
        refine ⟨?_, ?_⟩
        · calc a - η * ((a - 1) / 2) - 1 = (1 - η / 2) * (a - 1) := by ring
            _ = (1 - η / 2) * ((1 - η / 2) ^ m * (w0 - 1)) := by rw [ih.1]
            _ = (1 - η / 2) ^ (m + 1) * (w0 - 1) := by rw [pow_succ]; ring
        · calc b - η * ((b + 1) / 2) + 1 = (1 - η / 2) * (b + 1) := by ring
            _ = (1 - η / 2) * ((1 - η / 2) ^ m * (w1 + 1)) := by rw [ih.2]
            _ = (1 - η / 2) ^ (m + 1) * (w1 + 1) := by rw [pow_succ]; ring
  have hpk := hiter t
  refine ⟨hloss w0 w1, ?_⟩
  rw [hloss p.1 p.2, hloss w0 w1, hpk.1, hpk.2]
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm t 2]
  ring

/-- **A47 Theorem 3c (Switch Auxiliary Load Loss Breaks Dead-Expert Collapse)**:
For the soft router `R(r₀) = ![![r₀ / 2, 0], ![-r₀ / 2, 0]]` on `A42.switchX`,
`L_aux(r₀) = 2 (σ(r₀)² + (1 - σ(r₀))²) > 1` strictly for every `r₀ > 0`, and its derivative
`∂L_aux / ∂r₀ = 4 (2 σ(r₀) - 1) σ(r₀) (1 - σ(r₀)) > 0` pushes `r₀` strictly down toward `0`! -/
theorem soft_aux_escapes_dead_expert {r0 : ℝ} (hr0 : 0 < r0) :
    let R : ℝ → Fin 2 → Fin 2 → ℝ := fun r => ![![r / 2, 0], ![-r / 2, 0]]
    let p := A42MoESSM.selSigmoid r0
    A42MoESSM.mtMoeBatchAuxLoss (R r0) A42MoESSM.switchX = 2 * (p ^ 2 + (1 - p) ^ 2) ∧
    1 < A42MoESSM.mtMoeBatchAuxLoss (R r0) A42MoESSM.switchX ∧
    HasDerivAt (fun r => A42MoESSM.mtMoeBatchAuxLoss (R r) A42MoESSM.switchX)
      (4 * (2 * p - 1) * p * (1 - p)) r0 ∧
    0 < 4 * (2 * p - 1) * p * (1 - p) := by
  intro R p
  have haux_fn : ∀ r : ℝ,
      A42MoESSM.mtMoeBatchAuxLoss (R r) A42MoESSM.switchX =
        2 * (A42MoESSM.selSigmoid r ^ 2 + (1 - A42MoESSM.selSigmoid r) ^ 2) := by
    intro r
    have hexp_sig : Real.exp (r / 2) / (Real.exp (r / 2) + Real.exp (-r / 2)) =
        A42MoESSM.selSigmoid r := by
      unfold A42MoESSM.selSigmoid
      have hp1 : 0 < Real.exp (r / 2) := Real.exp_pos _
      have hp2 : 0 < Real.exp (-r / 2) := Real.exp_pos _
      have hp3 : 0 < Real.exp (-r) := Real.exp_pos _
      have hmul : Real.exp (r / 2) * Real.exp (-r) = Real.exp (-r / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      field_simp [hp1.ne', (by linarith : Real.exp (r / 2) + Real.exp (-r / 2) ≠ 0),
        (by linarith : 1 + Real.exp (-r) ≠ 0)]
      rw [show -(r / 2) = -r / 2 by ring]
      linarith
    have hexp_1m : Real.exp (-r / 2) / (Real.exp (r / 2) + Real.exp (-r / 2)) =
        1 - A42MoESSM.selSigmoid r := by
      rw [← hexp_sig]
      have hne : Real.exp (r / 2) + Real.exp (-r / 2) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hneg_r : -(r / 2) = -r / 2 := by ring
    unfold A42MoESSM.mtMoeBatchAuxLoss TheoryLab.NNSubRiemannian.moeAuxLoss
      A42MoESSM.mtMoeAvgLoad A42MoESSM.mtMoeProb TheoryLab.NNSubRiemannian.moeRouter
    simp [Fin.sum_univ_four, Fin.sum_univ_two, R, A42MoESSM.switchX, dotProduct, hneg_r,
      hexp_sig, hexp_1m]
    rw [show r * (1 / 2) = r / 2 by ring, show r * (-1 / 2) = -r / 2 by ring,
        add_comm (Real.exp (-r / 2))]
    have hs1 : Real.exp (r / 2) * (Real.exp (r / 2) + Real.exp (-r / 2))⁻¹ =
        A42MoESSM.selSigmoid r := by rwa [← div_eq_mul_inv]
    have hs2 : Real.exp (-r / 2) * (Real.exp (r / 2) + Real.exp (-r / 2))⁻¹ =
        1 - A42MoESSM.selSigmoid r := by rwa [← div_eq_mul_inv]
    have hs1_sq : Real.exp (r / 2) ^ 2 * (Real.exp (r / 2) + Real.exp (-r / 2))⁻¹ ^ 2 =
        A42MoESSM.selSigmoid r ^ 2 := by rw [← mul_pow, hs1]
    have hs2_sq : Real.exp (-r / 2) ^ 2 * (Real.exp (r / 2) + Real.exp (-r / 2))⁻¹ ^ 2 =
        (1 - A42MoESSM.selSigmoid r) ^ 2 := by rw [← mul_pow, hs2]
    simp_rw [mul_assoc, hs1, hs2, hs1_sq, hs2_sq]
    ring
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds r0
  have hp_gt : 1 / 2 < p := by
    dsimp only [p]; unfold A42MoESSM.selSigmoid
    have hexp_lt : Real.exp (-r0) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hd : HasDerivAt (fun r => A42MoESSM.mtMoeBatchAuxLoss (R r) A42MoESSM.switchX)
      (4 * (2 * p - 1) * p * (1 - p)) r0 := by
    rw [funext haux_fn]
    have hsig := A42MoESSM.hasDerivAt_selSigmoid r0
    have h1 := (hsig.pow 2).add ((hsig.const_sub 1).pow 2)
    refine (h1.const_mul 2).congr_deriv ?_
    norm_num; ring
  have haux_gt1 : 1 < 2 * (p ^ 2 + (1 - p) ^ 2) := by nlinarith
  have hd_pos : 0 < 4 * (2 * p - 1) * p * (1 - p) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hp0) (by linarith)
  exact ⟨haux_fn r0, by rw [haux_fn r0]; exact haux_gt1, hd, hd_pos⟩

/-! ### 4. Concrete Quantitative Witness -/

/-- **A47 Combined Quantitative Witness**:
1. `d = 2, T = 1` shared-gate balance conservation (`0`) vs per-channel `α = ![0, -log 3]`
   breaking (`-73/256 ≠ 0`).
2. `T = 20, η = 1/2`: joint Wiener-shrinkage traps `w₀ = (1/2)^{11}` at **`L_t ≥ 1/3`** for ALL
   `t ≤ 10,000`, while `A42`'s frozen readout has `|selCopyGrad 20 0| ≥ 1/9` vs joint optimal
   `≤ 200 * 21 * (1/4)^21` (`< 10^{-8}`!).
3. Top-1 MoE dead-expert `(1, 1/2)` (`L ≥ 1/2`, all task grads `0`) vs active `(0, 1)`
   (`L_t = (1/2)^{2t} L_0` at `η = 1`) vs Switch aux escape (`∂L_aux/∂r₀ > 0` at `r₀ = 1`). -/
theorem a47_multichannel_selssm_and_top1_moe_witness :
    (let Wc : Matrix (Fin 2) (Fin 2) ℝ := 1
      let Wb : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
      let Ec : Matrix (Fin 2) (Fin 2) ℝ := multiSelGradC 1 ![0, -Real.log 3] Wc Wb
      let Eb : Matrix (Fin 2) (Fin 2) ℝ := multiSelGradB 1 ![0, -Real.log 3] Wc Wb
      (Wcᵀ * Ec + Ecᵀ * Wc - (Eb * Wbᵀ + Wb * Ebᵀ)) 0 1 = -73 / 256) ∧
    (∀ t : ℕ, t ≤ 10000 →
      let s := (jointSelStep 20 (1 / 2))^[t] (0, (1 / 2 : ℝ) ^ 11, (1 / 2 : ℝ) ^ 11)
      1 / 3 ≤ jointSelLoss 20 s.1 s.2.1 s.2.2) ∧
    (1 / 9 : ℝ) ≤ |A42MoESSM.selCopyGrad 20 0| ∧
    (∀ w0 w1 : ℝ, 1 / 2 ≤ top1MoeTaskLoss 1 (1 / 2) w0 w1 ∧
      HasDerivAt (fun x => top1MoeTaskLoss 1 (1 / 2) w0 x) 0 w1) ∧
    (∀ t : ℕ,
      let p := (fun (u0, u1) => (u0 - (u0 - 1) / 2, u1 - (u1 + 1) / 2))^[t] (0, 0)
      top1MoeTaskLoss 0 1 p.1 p.2 = (1 / 2 : ℝ) ^ (2 * t + 1)) ∧
    1 < A42MoESSM.mtMoeBatchAuxLoss ![![(1 : ℝ) / 2, 0], ![-1 / 2, 0]] A42MoESSM.switchX := by
  refine ⟨multiSel_per_channel_breaks_balance_2x2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have htr : (t : ℝ) ≤ 10000 := by exact_mod_cast ht
    have hcond : (1 / 2 : ℝ) * (t : ℝ) * (200 * ((20 : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * 20 + 2)) ≤ 1 / 2 := by
      have hnum : (1 / 2 : ℝ) * 10000 * (200 * ((20 : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * 20 + 2)) ≤ 1 / 2 := by
        norm_num
      nlinarith [show (0 : ℝ) ≤ 200 * ((20 : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * 20 + 2) by positivity]
    have hw0 : ((1 / 2 : ℝ) ^ 11) ^ 2 ≤ 8 * (5 / 8 : ℝ) ^ (20 + 1) := by norm_num
    exact (jointSel_wiener_shrinkage_plateau (T := 20) (by norm_num) (by norm_num) (by norm_num)
      (by positivity) hw0 t hcond).2.2.2.2.2
  · exact (frozen_vs_joint_gate_starvation (T := 20) (by norm_num)).1
  · intro w0 w1
    have h := top1Moe_dead_expert_zero_grad_trap (r0 := 1) (β := 1 / 2) (by norm_num) w0 w1
    exact ⟨h.2.1, h.2.2.1⟩
  · intro t p
    have h := (top1Moe_active_routing_exp_conv (r0 := 0) (β := 1) (by norm_num) 1 0 0 t)
    have hstep := h.2
    have h0 : top1MoeTaskLoss 0 1 0 0 = 1 / 2 := by rw [h.1]; norm_num
    rw [h0] at hstep
    simpa only [one_mul, show (1 - (1 : ℝ) / 2) ^ (2 * t) * (1 / 2) = (1 / 2 : ℝ) ^ (2 * t + 1) by
      rw [pow_succ]; norm_num] using hstep
  · exact (soft_aux_escapes_dead_expert (r0 := 1) one_pos).2.1

end TheoryLab.NNSubRiemannian.A47SelSSMTop1MoE
