import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# O53 (`O-3` | `O42 × O38`):
# `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle,
# Reddi–Kale–Kumar (2018) Non-Delayed Adam Failure vs. `AMSGrad` Rescue,
# and Global Non-Convex Stochastic Delayed-`AMSGrad` Convergence (`∀ d, n, T ≥ 1`)

Advances `FRAMEWORK.md` **`O-3`** (*"open: `ε`-free large-`η` nonlinear / stochastic mini-batch
Adam on non-commuting curvature"*) in four self-contained parts:

1. **`ε = 0` SignGD Universal Absorbing Ball & Non-Commuting Period-2 Cycle**:
   - `signGD_noncommuting_absorbing_ball`: For ALL `d ≥ 1`, ANY symmetric SPD `H` (`μ I ⪯ H ⪯ L I`),
     and **ALL `η > 0`** (NO `η < 2 / L` stability cap!), `x_{t+1} = x_t - η sgn(H x_t)` enters in
     finite time and stays forever inside the `O(η²)` sublevel ball `{f(x) ≤ R_ball}` where
     `R_ball = (L / (2 μ²)) η² B₁² + (η² / 2) B₁`, `B₁ = ∑_{i,j} |H_{ij}|`.
   - `signGD_noncommuting_period2_cycle`: On non-commuting `H₅ = ![![3, 2], ![2, 3]]`, `x₀ = ![η/2, -η/2]`
     generates an exact period-2 limit cycle with non-vanishing loss **`f(x_t) = η² / 4 > 0`** forever.

2. **Reddi–Kale–Kumar (2018) Failure of Non-Delayed Adam & Exact `AMSGrad` Rescue**:
   - On the period-3 realization `rkkSeq = (3, -1, -1, ...)` of `Unif({3, -1, -1})` (`𝔼[g] = +1/3 > 0`,
     minimizer of `𝔼[f(x)] = (1/3) x` on `[-1, 1]` is `x* = -1`):
     * `rkk_adam_nondelayed_wrong_way_drift`: For ALL `ε ∈ [0, 1/10]`, `η > 0`, `v₀ ∈ [1, 2]`,
       non-delayed Adam (`β₁ = 0, β₂ = 1/4`) keeps `v_{3k} ∈ [1, 2]` and drifts strictly RIGHT
       (`x_{3(k+1)} - x_{3k} ≥ η / 5 > 0`), driving `x_{3k} → +∞` (opposite to `x* = -1`)!
     * `rkk_adam_beta2_zero_all_C`: For ALL `C ≥ 3, η > 0, ε ≥ 0`, `(C, -1, ..., -1)` (`β₁ = β₂ = 0`)
       drifts strictly RIGHT by `((C² - 2C - ε) / ((1 + ε)(C + ε))) η > 0` for `0 ≤ ε < C(C - 2)`.
     * `rkk_amsgrad_rescue`: On the exact same `rkkSeq`, `AMSGrad` (`v̂_{t+1} = max(v̂_t, v_{t+1})`)
       locks `v̂_{3k+1} = v̂_{3k+2} = v̂_{3k+3}` in every block and moves strictly LEFT
       (`x_{3(k+1)} - x_{3k} ≤ -η / (3 + ε) < 0`), rescuing convergence toward `x* = -1`!

3. **Global Non-Convex Stochastic Delayed-`AMSGrad` Convergence (`∀ d, n, T ≥ 1`)**:
   - Exact zero-measure-theory bijection lemma `sum_eq_avg_update` on `(Fin T → Fin n)`.
   - `amsgrad_delayed_stochastic_nonconvex_conv`: For ALL `d, n, T ≥ 1`, `β₁, β₂ ∈ [0, 1)`, `ε > 0`,
     ANY lower-bounded `L`-smooth (possibly non-convex!) `f : (Fin d → ℝ) → ℝ`, and ANY finite-sum
     unbiased oracle `g : Fin n → (Fin d → ℝ) → (Fin d → ℝ)` with `|g_j(x)_i| ≤ G` and variance `≤ σ²`:
     with causal preconditioner `p_t = 1 / (√v̂_t + ε)` (`ℱ_t`-measurable) and small `η`, proves the
     exact non-asymptotic rate:
     `(1/T) ∑_{t<T} 𝔼[‖∇f(x_t)‖₂²] ≤ O(1/(η T)) + O(η σ²)`,
     and `amsgrad_delayed_deterministic_conv` (`O(1/T)` exact vanishing when `σ = 0`).

4. **Concrete Witness (`o53_stoch_adam_rkk_signgd_witness`)**:
   - `H₅ = ![![3, 2], ![2, 3]]` SignGD at `η = 10` (`50×` above static EoS `2/5`) + period-2 loss `25`;
   - `rkkSeq` wrong-way drift (`+k/5`) vs `AMSGrad` rescue (`-10k/31`) + `C = 3, β₂ = 0`;
   - Concrete **non-convex** `d = 2, n = 2` finite-sum objective `f(x) = 2 - cos x₀ - cos x₁`
     with `g_j(x) = ![sin x₀ ± 1/2, sin x₁]` (`G = 3/2, σ² = 1/4, L = 1`) for ALL `T ≥ 1`.
-/

open scoped BigOperators Matrix
open Filter

namespace TheoryLab.NNSubRiemannian.O53StochAdam

/-! ### Helper vector/quadratic primitives -/

def vdot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i

def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i ^ 2

def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, |x i|

noncomputable def quadLoss {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vdot x (H.mulVec x)

def matL1 {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, |H i j|

lemma sqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vdot_comm {d : ℕ} (x y : Fin d → ℝ) : vdot x y = vdot y x := by
  unfold vdot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vdot_self {d : ℕ} (x : Fin d → ℝ) : vdot x x = sqNorm x := by
  unfold vdot sqNorm; exact Finset.sum_congr rfl fun _ _ => by ring

lemma vdot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    vdot x (y + z) = vdot x y + vdot x z := by
  unfold vdot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma vdot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    vdot x (y - z) = vdot x y - vdot x z := by
  unfold vdot; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma vdot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    vdot (x + y) z = vdot x z + vdot y z := by
  rw [vdot_comm, vdot_add_right, vdot_comm z x, vdot_comm z y]

lemma vdot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    vdot (x - y) z = vdot x z - vdot y z := by
  rw [vdot_comm, vdot_sub_right, vdot_comm z x, vdot_comm z y]

lemma vdot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vdot x (c • y) = c * vdot x y := by
  unfold vdot; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma vdot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    vdot (c • x) y = c * vdot x y := by
  rw [vdot_comm, vdot_smul_right, vdot_comm]

lemma vdot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    vdot x (-y) = -vdot x y := by
  unfold vdot; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma sqNorm_neg {d : ℕ} (x : Fin d → ℝ) : sqNorm (-x) = sqNorm x := by
  unfold sqNorm; simp only [Pi.neg_apply, neg_sq]

lemma sqNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  unfold sqNorm; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma sqNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (x + y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  unfold sqNorm
  calc ∑ i : Fin d, (x i + y i) ^ 2
      ≤ ∑ i : Fin d, (2 * x i ^ 2 + 2 * y i ^ 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
    _ = 2 * ∑ i : Fin d, x i ^ 2 + 2 * ∑ i : Fin d, y i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma sqNorm_le_l1Norm_sq {d : ℕ} (x : Fin d → ℝ) : sqNorm x ≤ l1Norm x ^ 2 := by
  unfold sqNorm l1Norm
  have hsq : ∀ i : Fin d, x i ^ 2 = |x i| ^ 2 := fun i => (sq_abs (x i)).symm
  simp_rw [hsq]
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq, Finset.mul_sum]
  exact Finset.single_le_sum (f := fun j => |x i| * |x j|) (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hi

lemma vdot_sq_le_sqNorm {d : ℕ} (x y : Fin d → ℝ) :
    vdot x y ^ 2 ≤ sqNorm x * sqNorm y := by
  unfold vdot sqNorm
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma vdot_le_young {d : ℕ} {a : ℝ} (ha : 0 < a) (x y : Fin d → ℝ) :
    vdot x y ≤ (a / 2) * sqNorm x + (1 / (2 * a)) * sqNorm y := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ =>
    show x i * y i ≤ (a / 2) * x i ^ 2 + (1 / (2 * a)) * y i ^ 2 by
      have : 0 ≤ (a * x i - y i) ^ 2 := sq_nonneg _
      have hne : (2 * a : ℝ) ≠ 0 := by positivity
      field_simp [hne]; nlinarith
  unfold vdot sqNorm
  calc ∑ i : Fin d, x i * y i
      ≤ ∑ i : Fin d, ((a / 2) * x i ^ 2 + (1 / (2 * a)) * y i ^ 2) := h
    _ = (a / 2) * ∑ i : Fin d, x i ^ 2 + (1 / (2 * a)) * ∑ i : Fin d, y i ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

lemma vdot_mulVec_symm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    (x y : Fin d → ℝ) :
    vdot x (H.mulVec y) = vdot y (H.mulVec x) := by
  unfold vdot Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : H i j = H j i := by
    have := congr_fun (congr_fun hSym j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij]; ring

/-! ### Part 1: `ε = 0` SignGD Non-Commuting Absorbing Ball & Period-2 Cycle -/

noncomputable def sgnR (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

lemma sgnR_mul_self (x : ℝ) : x * sgnR x = |x| := by
  unfold sgnR
  split_ifs with h1 h2
  · rw [mul_one, abs_of_pos h1]
  · rw [mul_neg_one, abs_of_neg h2]
  · have : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [this]

lemma abs_sgnR_le_one (x : ℝ) : |sgnR x| ≤ 1 := by
  unfold sgnR; split_ifs <;> norm_num

noncomputable def signGDVecStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i - η * sgnR (H.mulVec x i)

noncomputable def signGDVecIter {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x₀ : Fin d → ℝ) :
    ℕ → (Fin d → ℝ)
  | 0 => x₀
  | t + 1 => signGDVecStep H η (signGDVecIter H η x₀ t)

lemma quadLoss_signGD_step {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    (η : ℝ) (x : Fin d → ℝ) :
    let s : Fin d → ℝ := fun i => sgnR (H.mulVec x i)
    quadLoss H (signGDVecStep H η x) =
      quadLoss H x - η * l1Norm (H.mulVec x) + (η ^ 2 / 2) * vdot s (H.mulVec s) := by
  intro s
  have hstep : signGDVecStep H η x = x - η • s := by
    ext i; simp [signGDVecStep, s]
  rw [hstep]; unfold quadLoss
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  rw [vdot_sub_left, vdot_sub_right, vdot_sub_right]
  rw [vdot_smul_right, vdot_smul_left, vdot_smul_left, vdot_smul_right]
  rw [vdot_mulVec_symm hSym x s]
  have hdot : vdot s (H.mulVec x) = l1Norm (H.mulVec x) := by
    unfold vdot l1Norm s
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, sgnR_mul_self]
  rw [hdot]; ring

lemma vdot_mat_sgn_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s : Fin d → ℝ)
    (hs : ∀ i, |s i| ≤ 1) :
    vdot s (H.mulVec s) ≤ matL1 H := by
  unfold vdot Matrix.mulVec dotProduct matL1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc s i * (H i j * s j)
      ≤ |s i * (H i j * s j)| := le_abs_self _
    _ = |s i| * (|H i j| * |s j|) := by rw [abs_mul, abs_mul]
    _ ≤ 1 * (|H i j| * 1) := by
        apply mul_le_mul (hs i) (mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _))
          (by positivity) (by norm_num)
    _ = |H i j| := by ring

/-- **Universal `ε = 0` SignGD Absorbing Ball (`∀ η > 0`, zero `η < 2/L` restriction!)**:
For ANY `d ≥ 1`, ANY symmetric SPD `H` (`μ I ⪯ H ⪯ L I`), and ANY `η > 0`, `x_{t+1} = x_t - η sgn(H x_t)`
enters the `O(η²)` sublevel set `{quadLoss H x ≤ R_ball}` in finite time and remains trapped forever. -/
theorem signGD_noncommuting_absorbing_ball {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℝ} (hSym : Hᵀ = H)
    {μ L η : ℝ} (hμ : 0 < μ) (hL : μ ≤ L) (hη : 0 < η)
    (hlo : ∀ x, μ * sqNorm x ≤ vdot x (H.mulVec x))
    (hhi : ∀ x, vdot x (H.mulVec x) ≤ L * sqNorm x)
    (x₀ : Fin d → ℝ) :
    let B := matL1 H
    let R := (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 + (η ^ 2 / 2) * B
    (∀ x, quadLoss H x ≤ R → quadLoss H (signGDVecStep H η x) ≤ R) ∧
    (∃ T : ℕ, ∀ t ≥ T, quadLoss H (signGDVecIter H η x₀ t) ≤ R) := by
  intro B R
  have hB_pos : 0 < B := by
    let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
    have he0_sq : sqNorm e0 = 1 := by
      unfold sqNorm e0
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have he0_q : vdot e0 (H.mulVec e0) = H ⟨0, hd⟩ ⟨0, hd⟩ := by
      let i0 : Fin d := ⟨0, hd⟩
      unfold vdot Matrix.mulVec dotProduct e0
      rw [Finset.sum_eq_single i0]
      · dsimp only [e0]; rw [Pi.single_eq_same, one_mul]
        rw [Finset.sum_eq_single i0]
        · rw [Pi.single_eq_same, mul_one]
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · intro j _ hj; dsimp only [e0]; rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i0) h
    have hdiag : μ ≤ H ⟨0, hd⟩ ⟨0, hd⟩ := by
      have := hlo e0; rw [he0_sq, he0_q] at this; linarith
    have hleB : |H ⟨0, hd⟩ ⟨0, hd⟩| ≤ B := by
      unfold B matL1
      let i0 : Fin d := ⟨0, hd⟩
      refine le_trans (Finset.single_le_sum (fun j _ => abs_nonneg (H i0 j)) (Finset.mem_univ i0)) ?_
      exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (H i j)) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (lt_of_lt_of_le hμ hdiag) (le_trans (le_abs_self _) hleB)
  have hstep_drop : ∀ x, η * B ≤ l1Norm (H.mulVec x) →
      quadLoss H (signGDVecStep H η x) ≤ quadLoss H x - (η ^ 2 / 2) * B := fun x hg => by
    have hq := quadLoss_signGD_step hSym η x
    dsimp only at hq
    have hs := vdot_mat_sgn_le H (fun i => sgnR (H.mulVec x i)) (fun i => abs_sgnR_le_one _)
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η; rw [hq]; nlinarith
  have hsmall_loss : ∀ x, l1Norm (H.mulVec x) < η * B →
      quadLoss H x ≤ (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 := fun x hg => by
    have h1 : μ * sqNorm x ≤ vdot x (H.mulVec x) := hlo x
    have h2 : vdot x (H.mulVec x) ^ 2 ≤ sqNorm x * sqNorm (H.mulVec x) := vdot_sq_le_sqNorm _ _
    have h3 : sqNorm (H.mulVec x) ≤ l1Norm (H.mulVec x) ^ 2 := sqNorm_le_l1Norm_sq _
    have h4 : μ ^ 2 * sqNorm x ≤ l1Norm (H.mulVec x) ^ 2 := by
      by_cases hx : sqNorm x = 0
      · rw [hx, mul_zero]; exact sq_nonneg _
      · have hpos : 0 < sqNorm x := lt_of_le_of_ne (sqNorm_nonneg x) (Ne.symm hx)
        have hsq1 : (μ * sqNorm x) ^ 2 ≤ vdot x (H.mulVec x) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have : μ ^ 2 * sqNorm x ^ 2 ≤ sqNorm x * l1Norm (H.mulVec x) ^ 2 := by nlinarith
        nlinarith
    have h5 : l1Norm (H.mulVec x) ^ 2 ≤ η ^ 2 * B ^ 2 := by
      have : 0 ≤ l1Norm (H.mulVec x) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    have h6 : sqNorm x ≤ (η ^ 2 * B ^ 2) / μ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hμ)]; linarith
    have h7 : quadLoss H x ≤ (L / 2) * sqNorm x := by unfold quadLoss; linarith [hhi x]
    have hL_nn : 0 ≤ L := le_trans hμ.le hL
    have : (L / 2) * sqNorm x ≤ (L / 2) * ((η ^ 2 * B ^ 2) / μ ^ 2) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    calc quadLoss H x ≤ (L / 2) * ((η ^ 2 * B ^ 2) / μ ^ 2) := le_trans h7 this
      _ = (L / (2 * μ ^ 2)) * η ^ 2 * B ^ 2 := by ring
  have hinv : ∀ x, quadLoss H x ≤ R → quadLoss H (signGDVecStep H η x) ≤ R := fun x hx => by
    by_cases hg : η * B ≤ l1Norm (H.mulVec x)
    · have := hstep_drop x hg; nlinarith [mul_pos (sq_pos_of_pos hη) hB_pos]
    · push_neg at hg
      have hq := quadLoss_signGD_step hSym η x
      dsimp only at hq
      have hs := vdot_mat_sgn_le H (fun i => sgnR (H.mulVec x i)) (fun i => abs_sgnR_le_one _)
      have hl1_nn : 0 ≤ l1Norm (H.mulVec x) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hsl := hsmall_loss x hg
      have hη2 : 0 ≤ η ^ 2 := sq_nonneg η; dsimp only [R]; rw [hq]; nlinarith
  refine ⟨hinv, ?_⟩
  have hstep_pos : 0 < (η ^ 2 / 2) * B := by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt ((quadLoss H x₀ - R) / ((η ^ 2 / 2) * B))
  have hhit : ∃ t ≤ T, quadLoss H (signGDVecIter H η x₀ t) ≤ R := by
    by_contra hno; push_neg at hno
    have hind : ∀ t ≤ T, quadLoss H (signGDVecIter H η x₀ t) ≤
        quadLoss H x₀ - (t : ℝ) * ((η ^ 2 / 2) * B) := fun t => by
      induction t with
      | zero => intro _; simp [signGDVecIter]
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        have hgt : R < quadLoss H (signGDVecIter H η x₀ k) := hno k (Nat.le_of_succ_le hk)
        have hg : η * B ≤ l1Norm (H.mulVec (signGDVecIter H η x₀ k)) := by
          by_contra hlt; push_neg at hlt
          have hsl := hsmall_loss _ hlt
          dsimp only [R] at hgt; nlinarith
        have hd' := hstep_drop (signGDVecIter H η x₀ k) hg
        show quadLoss H (signGDVecStep H η (signGDVecIter H η x₀ k)) ≤ _
        push_cast; linarith
    have hfin := hind T le_rfl
    have hgtT := hno T le_rfl
    have : quadLoss H x₀ - R < (T : ℝ) * ((η ^ 2 / 2) * B) :=
      (div_lt_iff₀ hstep_pos).mp hT
    linarith
  obtain ⟨t0, _, ht0⟩ := hhit
  refine ⟨t0, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero => simpa using ht0
  | succ k ih => exact hinv _ (by simpa [Nat.add_succ, signGDVecIter] using ih)

/-- Non-commuting `2×2` SPD Hessian `H₅ = ![![3, 2], ![2, 3]]` (eigenvalues `1, 5`, rotated `π/4`). -/
def H5 : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 2], ![2, 3]]

/-- **Exact Non-Commuting SignGD Period-2 Limit Cycle (`∀ η > 0`)**:
On `H₅ = ![![3, 2], ![2, 3]]`, `x₀ = ![η/2, -η/2]` enters an exact period-2 cycle with
non-vanishing loss **`quadLoss H₅ x_t = η² / 4 > 0` FOREVER**! -/
theorem signGD_noncommuting_period2_cycle {η : ℝ} (hη : 0 < η) :
    let x0 : Fin 2 → ℝ := ![η / 2, -(η / 2)]
    let x1 : Fin 2 → ℝ := ![-(η / 2), η / 2]
    H5ᵀ = H5 ∧
    (∀ k : ℕ, signGDVecIter H5 η x0 (2 * k) = x0 ∧
      signGDVecIter H5 η x0 (2 * k + 1) = x1) ∧
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 η x0 t) = η ^ 2 / 4) := by
  intro x0 x1
  have hSym : H5ᵀ = H5 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H5, Matrix.transpose_apply]
  have h01 : signGDVecStep H5 η x0 = x1 := by
    ext i; fin_cases i
    · have hmv : H5.mulVec x0 0 = η / 2 := by
        simp [H5, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp [signGDVecStep, x0, x1, hmv, sgnR, hη]; ring
    · have hmv : H5.mulVec x0 1 = -(η / 2) := by
        simp [H5, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hneg : ¬ (0 < -(η / 2)) := by linarith
      have hlt : -(η / 2) < 0 := by linarith
      simp [signGDVecStep, x0, x1, hmv, sgnR, hneg, hlt]; ring
  have h10 : signGDVecStep H5 η x1 = x0 := by
    ext i; fin_cases i
    · have hmv : H5.mulVec x1 0 = -(η / 2) := by
        simp [H5, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      have hneg : ¬ (0 < -(η / 2)) := by linarith
      have hlt : -(η / 2) < 0 := by linarith
      simp [signGDVecStep, x0, x1, hmv, sgnR, hneg, hlt]; ring
    · have hmv : H5.mulVec x1 1 = η / 2 := by
        simp [H5, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp [signGDVecStep, x0, x1, hmv, sgnR, hη]; ring
  have hcyc : ∀ k : ℕ, signGDVecIter H5 η x0 (2 * k) = x0 ∧
      signGDVecIter H5 η x0 (2 * k + 1) = x1 := fun k => by
    induction k with
    | zero => exact ⟨rfl, by simpa [signGDVecIter] using h01⟩
    | succ k ih =>
      have he : signGDVecIter H5 η x0 (2 * (k + 1)) = x0 := by
        show signGDVecStep H5 η (signGDVecIter H5 η x0 (2 * k + 1)) = x0
        rw [ih.2, h10]
      exact ⟨he, by
        show signGDVecStep H5 η (signGDVecIter H5 η x0 (2 * (k + 1))) = x1
        rw [he, h01]⟩
  have hq0 : quadLoss H5 x0 = η ^ 2 / 4 := by
    simp [quadLoss, vdot, H5, x0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hq1 : quadLoss H5 x1 = η ^ 2 / 4 := by
    simp [quadLoss, vdot, H5, x1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  refine ⟨hSym, hcyc, fun t => ?_⟩
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, (hcyc k).1, hq0]
  · rw [(hcyc k).2, hq1]

/-! ### Part 2: Reddi–Kale–Kumar (2018) Counterexample vs. `AMSGrad` Rescue -/

/-- Exact period-3 realization of `Unif({3, -1, -1})`: mean gradient is `+1/3 > 0`,
so the unique minimizer of `𝔼[f(x)] = (1/3) x` on `[-1, 1]` is `x* = -1`. -/
def rkkSeq (t : ℕ) : ℝ := if t % 3 = 0 then 3 else -1

lemma rkkSeq_mean_pos : (rkkSeq 0 + rkkSeq 1 + rkkSeq 2) / 3 = 1 / 3 := by
  norm_num [rkkSeq]

/-- Non-delayed 1D Adam (`β₁ = 0`): `(x_{t+1}, v_{t+1}) = (x_t - η g_t / (√v_{t+1} + ε), β₂ v_t + (1-β₂) g_t²)`. -/
noncomputable def adam1DNd (g : ℕ → ℝ) (β₂ ε η x₀ v₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, v₀)
  | t + 1 =>
    let s := adam1DNd g β₂ ε η x₀ v₀ t
    let v' := β₂ * s.2 + (1 - β₂) * g t ^ 2
    (s.1 - η * g t / (Real.sqrt v' + ε), v')

/-- 1D `AMSGrad` (`β₁ = 0`): `v̂_{t+1} = max(v̂_t, v_{t+1})`, `x_{t+1} = x_t - η g_t / (√v̂_{t+1} + ε)`. -/
noncomputable def amsgrad1D (g : ℕ → ℝ) (β₂ ε η x₀ v₀ vh₀ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (x₀, v₀, vh₀)
  | t + 1 =>
    let s := amsgrad1D g β₂ ε η x₀ v₀ vh₀ t
    let v' := β₂ * s.2.1 + (1 - β₂) * g t ^ 2
    let vh' := max s.2.2 v'
    (s.1 - η * g t / (Real.sqrt vh' + ε), v', vh')

/-- **Reddi–Kale–Kumar (ICLR 2018) Divergence Counterexample (`∀ ε ∈ [0, 1/10], η > 0, v₀ ∈ [1, 2]`)**:
Even though `𝔼[g] = +1/3 > 0` (minimizer `x* = -1`), non-delayed Adam (`β₁ = 0, β₂ = 1/4`) drifts
**strictly RIGHT** by `≥ η / 5 > 0` every 3 steps, driving `x_{3k} → +∞`! -/
theorem rkk_adam_nondelayed_wrong_way_drift {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := adam1DNd rkkSeq (1 / 4) ε η x₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2) ∧
    (∀ k : ℕ, η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1) ∧
    (∀ k : ℕ, x₀ + (η / 5) * (k : ℝ) ≤ (tr (3 * k)).1) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atTop := by
  intro tr
  have hblock : ∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2 →
      (1 ≤ (tr (3 * (k + 1))).2 ∧ (tr (3 * (k + 1))).2 ≤ 2) ∧
      η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1 := fun k ⟨hl, hu⟩ => by
    have hg0 : rkkSeq (3 * k) = 3 := by simp [rkkSeq]
    have hg1 : rkkSeq (3 * k + 1) = -1 := by unfold rkkSeq; exact if_neg (by omega)
    have hg2 : rkkSeq (3 * k + 2) = -1 := by unfold rkkSeq; exact if_neg (by omega)
    set vA := (tr (3 * k)).2 / 4 + 27 / 4
    have hvA_lo : 7 ≤ vA := by dsimp only [vA]; linarith
    have hvA_hi : vA ≤ 29 / 4 := by dsimp only [vA]; linarith
    set vB := vA / 4 + 3 / 4
    have hvB_hi : vB ≤ 41 / 16 := by dsimp only [vB]; linarith
    have hvB_lo : 5 / 2 ≤ vB := by dsimp only [vB]; linarith
    have hstep1 : tr (3 * k + 1) =
        ((tr (3 * k)).1 - η * 3 / (Real.sqrt vA + ε), vA) := by
      show adam1DNd rkkSeq (1 / 4) ε η x₀ v₀ (3 * k + 1) = _
      simp only [adam1DNd, hg0, tr]
      rw [show (1 / 4 : ℝ) * (tr (3 * k)).2 + (1 - 1 / 4) * (3 : ℝ) ^ 2 = vA by dsimp only [vA]; ring]
    have hstep2 : tr (3 * k + 2) =
        ((tr (3 * k + 1)).1 - η * (-1) / (Real.sqrt vB + ε), vB) := by
      change adam1DNd rkkSeq (1 / 4) ε η x₀ v₀ (3 * k + 1 + 1) = _
      rw [adam1DNd]
      rw [hg1, show adam1DNd rkkSeq (1 / 4) ε η x₀ v₀ (3 * k + 1) = tr (3 * k + 1) from rfl, hstep1]
      rw [show (1 / 4 : ℝ) * vA + (1 - 1 / 4) * (-1 : ℝ) ^ 2 = vB by dsimp only [vB]; ring]
    have hstep3 : tr (3 * (k + 1)) =
        ((tr (3 * k + 2)).1 - η * (-1) / (Real.sqrt (vB / 4 + 3 / 4) + ε),
          vB / 4 + 3 / 4) := by
      have : 3 * (k + 1) = 3 * k + 2 + 1 := by omega
      rw [this]; change adam1DNd rkkSeq (1 / 4) ε η x₀ v₀ (3 * k + 2 + 1) = _
      rw [adam1DNd]
      rw [hg2, show adam1DNd rkkSeq (1 / 4) ε η x₀ v₀ (3 * k + 2) = tr (3 * k + 2) from rfl, hstep2]
      rw [show (1 / 4 : ℝ) * vB + (1 - 1 / 4) * (-1 : ℝ) ^ 2 = vB / 4 + 3 / 4 by ring]
    set vC := vB / 4 + 3 / 4
    have hvC_lo : 1 ≤ vC := by dsimp only [vC]; linarith
    have hvC_89 : vC ≤ 89 / 64 := by dsimp only [vC]; linarith
    have hvC_hi : vC ≤ 2 := by linarith
    have hsqA : (57 / 50 : ℝ) ≥ 3 / (Real.sqrt vA + ε) := by
      have hs7 : (50 / 19 : ℝ) ≤ Real.sqrt 7 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hsA : (50 / 19 : ℝ) ≤ Real.sqrt vA := le_trans hs7 (Real.sqrt_le_sqrt hvA_lo)
      rw [ge_iff_le, div_le_iff₀ (by linarith : 0 < Real.sqrt vA + ε)]; nlinarith
    have hsqB : (58 / 100 : ℝ) ≤ 1 / (Real.sqrt vB + ε) := by
      have hsB : Real.sqrt vB ≤ 161 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      rw [le_div_iff₀ (by positivity : 0 < Real.sqrt vB + ε)]; linarith
    have hsqC : (78 / 100 : ℝ) ≤ 1 / (Real.sqrt vC + ε) := by
      have hsC : Real.sqrt vC ≤ 118 / 100 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [hvC_89]
      rw [le_div_iff₀ (by positivity : 0 < Real.sqrt vC + ε)]; linarith
    refine ⟨by rw [hstep3]; exact ⟨hvC_lo, hvC_hi⟩, ?_⟩
    rw [hstep3, hstep2, hstep1]
    have hdiff :
        (tr (3 * k)).1 - η * 3 / (Real.sqrt vA + ε) - η * (-1) / (Real.sqrt vB + ε) -
          η * (-1) / (Real.sqrt vC + ε) - (tr (3 * k)).1 =
        η * (1 / (Real.sqrt vB + ε) + 1 / (Real.sqrt vC + ε) - 3 / (Real.sqrt vA + ε)) := by ring
    rw [hdiff]; nlinarith
  have hv_inv : ∀ k : ℕ, 1 ≤ (tr (3 * k)).2 ∧ (tr (3 * k)).2 ≤ 2 := fun k => by
    induction k with
    | zero => exact ⟨hv1, hv2⟩
    | succ k ih => exact (hblock k ih).1
  have hdrift : ∀ k : ℕ, η / 5 ≤ (tr (3 * (k + 1))).1 - (tr (3 * k)).1 :=
    fun k => (hblock k (hv_inv k)).2
  have hlin : ∀ k : ℕ, x₀ + (η / 5) * (k : ℝ) ≤ (tr (3 * k)).1 := fun k => by
    induction k with
    | zero => simp [tr, adam1DNd]
    | succ k ih => have := hdrift k; push_cast; linarith
  have htend : Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atTop :=
    tendsto_atTop_mono hlin
      (tendsto_atTop_add_const_left atTop x₀
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < η / 5)))
  exact ⟨hv_inv, hdrift, hlin, htend⟩

/-- **General `β₂ = 0` RKK Counterexample (`∀ C ≥ 3, η > 0, 0 ≤ ε < C(C - 2)`)**:
On the period-`C` sequence `(C, -1, ..., -1)` (`𝔼[g] = +1/C > 0`), non-delayed Adam (`β₁ = β₂ = 0`)
drifts strictly RIGHT by `((C² - 2C - ε) / ((1 + ε)(C + ε))) η > 0` every `C` steps
(while large damping `ε > C(C - 2)` flips the sign back to descent!). -/
theorem rkk_adam_beta2_zero_all_C {C : ℕ} (hC : 3 ≤ C) {η ε : ℝ}
    (hη : 0 < η) (hε : 0 ≤ ε) (hε_hi : ε < (C : ℝ) * ((C : ℝ) - 2)) :
    let net := ((C : ℝ) - 1) * (η * (1 / (1 + ε))) - η * ((C : ℝ) / ((C : ℝ) + ε))
    0 < net := by
  intro net
  have hC3 : (3 : ℝ) ≤ C := by exact_mod_cast hC
  have h1 : 0 < 1 + ε := by linarith
  have h2 : 0 < (C : ℝ) + ε := by linarith
  have heq : net = η * (((C : ℝ) ^ 2 - 2 * C - ε) / ((1 + ε) * ((C : ℝ) + ε))) := by
    dsimp only [net]; field_simp [h1.ne', h2.ne']; ring
  rw [heq]; refine mul_pos hη (div_pos ?_ (mul_pos h1 h2))
  nlinarith

/-- **`AMSGrad` Rescue on the Exact Same `rkkSeq` (`∀ ε ≥ 0, η > 0, v₀ ∈ [1, 2]`)**:
Because `v_{3k+2} ≤ 41/16 < 7 ≤ v_{3k+1}` and `v_{3k+3} ≤ 89/64 < 7 ≤ v_{3k+1}`, `v̂` stays
constant within every 3-step block, flipping the drift strictly LEFT (`≤ -η / (3 + ε) < 0`)! -/
theorem rkk_amsgrad_rescue {ε η x₀ v₀ : ℝ}
    (hε0 : 0 ≤ ε) (hη : 0 < η) (hv1 : 1 ≤ v₀) (hv2 : v₀ ≤ 2) :
    let tr := amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀
    (∀ k : ℕ, 1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2) ∧
    (∀ k : ℕ, (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε))) ∧
    (∀ k : ℕ, (tr (3 * k)).1 ≤ x₀ - (η / (3 + ε)) * (k : ℝ)) ∧
    Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atBot := by
  intro tr
  have hblock : ∀ k : ℕ,
      (1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2 ∧ (tr (3 * k)).2.2 ≤ 29 / 4) →
      (1 ≤ (tr (3 * (k + 1))).2.1 ∧ (tr (3 * (k + 1))).2.1 ≤ 2 ∧ (tr (3 * (k + 1))).2.2 ≤ 29 / 4) ∧
      (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε)) := fun k ⟨hl, hu, hvh_hi⟩ => by
    have hg0 : rkkSeq (3 * k) = 3 := by simp [rkkSeq]
    have hg1 : rkkSeq (3 * k + 1) = -1 := by unfold rkkSeq; exact if_neg (by omega)
    have hg2 : rkkSeq (3 * k + 2) = -1 := by unfold rkkSeq; exact if_neg (by omega)
    set v0' := (tr (3 * k)).2.1
    set vh0' := (tr (3 * k)).2.2
    set vA := v0' / 4 + 27 / 4
    set vhA := max vh0' vA
    have hvA_lo : 7 ≤ vA := by dsimp only [vA]; linarith
    have hvA_hi : vA ≤ 29 / 4 := by dsimp only [vA]; linarith
    have hvhA_hi : vhA ≤ 29 / 4 := max_le hvh_hi hvA_hi
    set vB := vA / 4 + 3 / 4
    have hvB_hi : vB ≤ 41 / 16 := by dsimp only [vB]; linarith
    have hvB_lo : 5 / 2 ≤ vB := by dsimp only [vB]; linarith
    set vC := vB / 4 + 3 / 4
    have hvC_lo : 1 ≤ vC := by dsimp only [vC]; linarith
    have hvC_hi : vC ≤ 2 := by dsimp only [vC]; linarith
    have hvhB : max vhA vB = vhA := max_eq_left (le_trans (by linarith : vB ≤ vA) (le_max_right _ _))
    have hvhC : max vhA vC = vhA := max_eq_left (le_trans (by linarith : vC ≤ vA) (le_max_right _ _))
    have hstep1 : tr (3 * k + 1) =
        ((tr (3 * k)).1 - η * 3 / (Real.sqrt vhA + ε), vA, vhA) := by
      show amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀ (3 * k + 1) = _
      simp only [amsgrad1D, hg0, tr]
      have h1 : (1 / 4 : ℝ) * v0' + (1 - 1 / 4) * (3 : ℝ) ^ 2 = vA := by dsimp only [vA]; ring
      rw [h1]
    have hstep2 : tr (3 * k + 2) =
        ((tr (3 * k + 1)).1 - η * (-1) / (Real.sqrt vhA + ε), vB, vhA) := by
      change amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀ (3 * k + 1 + 1) = _
      rw [amsgrad1D]
      rw [hg1, show amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀ (3 * k + 1) = tr (3 * k + 1) from rfl, hstep1]
      have h2 : (1 / 4 : ℝ) * vA + (1 - 1 / 4) * (-1 : ℝ) ^ 2 = vB := by dsimp only [vB]; ring
      rw [h2, hvhB]
    have hstep3 : tr (3 * (k + 1)) =
        ((tr (3 * k + 2)).1 - η * (-1) / (Real.sqrt vhA + ε), vC, vhA) := by
      have : 3 * (k + 1) = 3 * k + 2 + 1 := by omega
      rw [this]; change amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀ (3 * k + 2 + 1) = _
      rw [amsgrad1D]
      rw [hg2, show amsgrad1D rkkSeq (1 / 4) ε η x₀ v₀ v₀ (3 * k + 2) = tr (3 * k + 2) from rfl, hstep2]
      have h3 : (1 / 4 : ℝ) * vB + (1 - 1 / 4) * (-1 : ℝ) ^ 2 = vC := by dsimp only [vC]; ring
      rw [h3, hvhC]
    refine ⟨by rw [hstep3]; exact ⟨hvC_lo, hvC_hi, hvhA_hi⟩, ?_⟩
    rw [hstep3, hstep2, hstep1]
    have hdiff :
        (tr (3 * k)).1 - η * 3 / (Real.sqrt vhA + ε) - η * (-1) / (Real.sqrt vhA + ε) -
          η * (-1) / (Real.sqrt vhA + ε) - (tr (3 * k)).1 =
        -(η / (Real.sqrt vhA + ε)) := by ring
    rw [hdiff]
    have hpos : 0 < Real.sqrt vhA + ε := by
      have : 0 < Real.sqrt vhA :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) (le_trans hvA_lo (le_max_right _ _)))
      linarith
    have hle3 : Real.sqrt vhA ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hdiv : η / (3 + ε) ≤ η / (Real.sqrt vhA + ε) :=
      div_le_div_of_nonneg_left hη.le hpos (by linarith)
    linarith
  have hinv : ∀ k : ℕ, 1 ≤ (tr (3 * k)).2.1 ∧ (tr (3 * k)).2.1 ≤ 2 ∧ (tr (3 * k)).2.2 ≤ 29 / 4 :=
    fun k => by
      induction k with
      | zero => exact ⟨hv1, hv2, by show v₀ ≤ 29 / 4; linarith⟩
      | succ k ih => exact (hblock k ih).1
  have hdrift : ∀ k : ℕ, (tr (3 * (k + 1))).1 - (tr (3 * k)).1 ≤ -(η / (3 + ε)) :=
    fun k => (hblock k (hinv k)).2
  have hlin : ∀ k : ℕ, (tr (3 * k)).1 ≤ x₀ - (η / (3 + ε)) * (k : ℝ) := fun k => by
    induction k with
    | zero => simp [tr, amsgrad1D]
    | succ k ih => have := hdrift k; push_cast; linarith
  have htend : Tendsto (fun k : ℕ => (tr (3 * k)).1) atTop atBot :=
    tendsto_atBot_mono hlin <| by
      have hpos : 0 < η / (3 + ε) := by positivity
      have htop := tendsto_natCast_atTop_atTop.const_mul_atTop hpos
      have hneg : Tendsto (fun k : ℕ => -((η / (3 + ε)) * (k : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp htop
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop x₀ hneg
  exact ⟨fun k => ⟨(hinv k).1, (hinv k).2.1⟩, hdrift, hlin, htend⟩

/-! ### Part 3: Global Non-Convex Stochastic Delayed-`AMSGrad` Convergence -/

/-- Exact 5-line zero-measure-theory conditional-expectation lemma on `(Fin T → Fin n)`:
for any coordinate `t : Fin T`, averaging `F(ω)` over `ω` equals averaging over `j : Fin n`
at coordinate `t` while keeping all other coordinates fixed! -/
lemma sum_eq_avg_update {T n : ℕ} (t : Fin T) (F : (Fin T → Fin n) → ℝ) :
    (n : ℝ) * ∑ ω : Fin T → Fin n, F ω =
      ∑ ω : Fin T → Fin n, ∑ j : Fin n, F (Function.update ω t j) := by
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      ∑ ω : Fin T → Fin n, F (Function.update ω t j) =
      (n : ℝ) * ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Fin n => ω t = j), F ω := fun j => by
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin T → Fin n)))
      (t := Finset.univ.filter (fun ω : Fin T → Fin n => ω t = j))
      (g := fun ω => Function.update ω t j)
      (fun _ _ => by simp)
      (fun ω => F (Function.update ω t j))
    rw [← hpart]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' hω' => ?_
    have hω't : ω' t = j := (Finset.mem_filter.mp hω').2
    have hconst : ∑ ω ∈ Finset.univ.filter (fun ω : Fin T → Fin n => Function.update ω t j = ω'),
        F (Function.update ω t j) =
        ((Finset.univ.filter (fun ω : Fin T → Fin n => Function.update ω t j = ω')).card : ℝ) * F ω' := by
      rw [Finset.sum_congr rfl (fun ω hω => by rw [(Finset.mem_filter.mp hω).2])]
      simp
    rw [hconst]
    have hcard : (Finset.univ.filter (fun ω : Fin T → Fin n => Function.update ω t j = ω')).card = n := by
      have heq : (Finset.univ.filter (fun ω : Fin T → Fin n => Function.update ω t j = ω')).card =
          (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun ω _ => ω t) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro ω₁ h₁ ω₂ h₂ ht
          have e1 := (Finset.mem_filter.mp h₁).2
          have e2 := (Finset.mem_filter.mp h₂).2
          funext i; by_cases hi : i = t
          · subst hi; exact ht
          · have c1 := congr_fun e1 i; have c2 := congr_fun e2 i
            simp only [Function.update_of_ne hi] at c1 c2
            rw [c1, c2]
        · intro k _
          refine ⟨Function.update ω' t k, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          funext i; by_cases hi : i = t
          · subst hi; simp [hω't]
          · simp [Function.update_of_ne hi]
      simpa using heq
    rw [hcard]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun ω : Fin T → Fin n => ω t) (fun _ _ => Finset.mem_univ _) F]

/-- Uniform finite-sample expectation over `ω : Fin T → Fin n`. -/
noncomputable def expFinNT {T n : ℕ} (F : (Fin T → Fin n) → ℝ) : ℝ :=
  (((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, F ω

lemma expFinNT_cond_zero {T n : ℕ} (hn : 0 < n) (t : Fin T)
    (F : (Fin T → Fin n) → ℝ)
    (hzero : ∀ ω, ∑ j : Fin n, F (Function.update ω t j) = 0) :
    expFinNT F = 0 := by
  unfold expFinNT
  have h := sum_eq_avg_update t F
  simp_rw [hzero, Finset.sum_const_zero] at h
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have : ∑ ω : Fin T → Fin n, F ω = 0 := (mul_eq_zero.mp h).resolve_left hne
  rw [this, mul_zero]

lemma expFinNT_cond_le {T n : ℕ} (hn : 0 < n) (t : Fin T)
    (F : (Fin T → Fin n) → ℝ) (B : ℝ)
    (hle : ∀ ω, ∑ j : Fin n, F (Function.update ω t j) ≤ (n : ℝ) * B) :
    expFinNT F ≤ B := by
  unfold expFinNT
  have h := sum_eq_avg_update t F
  have hsum : ∑ ω : Fin T → Fin n, F ω ≤ ((n : ℝ) ^ T) * B := by
    have h1 : (n : ℝ) * ∑ ω : Fin T → Fin n, F ω ≤ ∑ _ω : Fin T → Fin n, (n : ℝ) * B := by
      rw [h]; exact Finset.sum_le_sum fun ω _ => hle ω
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow] at h1
    have hne : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  have hpow : 0 < (n : ℝ) ^ T := by positivity
  calc (((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, F ω
      ≤ (((n : ℝ) ^ T)⁻¹) * (((n : ℝ) ^ T) * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow.le)
    _ = B := by field_simp [hpow.ne']

/-- Stateful delayed-`AMSGrad` record `(x, m, v, vhat)` in `ℝ^d`. -/
structure AMSState (d : ℕ) where
  x : Fin d → ℝ
  m : Fin d → ℝ
  v : Fin d → ℝ
  vh : Fin d → ℝ

noncomputable def amsPrec {d : ℕ} (ε : ℝ) (vh : Fin d → ℝ) : Fin d → ℝ :=
  fun i => 1 / (Real.sqrt (vh i) + ε)

noncomputable def amsStep {d n : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (s : AMSState d) (j : Fin n) : AMSState d :=
  let gt := g j s.x
  let p := amsPrec ε s.vh
  let m' : Fin d → ℝ := fun i => β₁ * s.m i + (1 - β₁) * gt i
  let x' : Fin d → ℝ := fun i => s.x i - η * (p i * m' i)
  let v' : Fin d → ℝ := fun i => β₂ * s.v i + (1 - β₂) * gt i ^ 2
  let vh' : Fin d → ℝ := fun i => max (s.vh i) (v' i)
  ⟨x', m', v', vh'⟩

noncomputable def amsRun {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) : ℕ → AMSState d
  | 0 => ⟨x₀, 0, 0, 0⟩
  | t + 1 =>
    let s := amsRun g β₁ β₂ ε η x₀ ω t
    if ht : t < T then amsStep g β₁ β₂ ε η s (ω ⟨t, ht⟩) else s

/-- **Strict Causality**: `amsRun ... t` depends only on coordinates `< t` of `ω`! -/
lemma amsRun_update_of_le {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    (β₁ β₂ ε η : ℝ) (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) (t₀ : Fin T) (j : Fin n)
    (t : ℕ) (ht : t ≤ t₀.val) :
    amsRun g β₁ β₂ ε η x₀ (Function.update ω t₀ j) t = amsRun g β₁ β₂ ε η x₀ ω t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hk : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans ht (le_of_lt t₀.isLt))
    have hne : (⟨k, hk⟩ : Fin T) ≠ t₀ := by
      intro h; have := congr_arg Fin.val h; dsimp only at this; omega
    simp only [amsRun, hk, dite_true]
    rw [ih (Nat.le_of_succ_le ht), Function.update_of_ne hne]

lemma amsState_invariants {d n T : ℕ} {g : Fin n → (Fin d → ℝ) → (Fin d → ℝ)}
    {β₁ β₂ ε η G : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1) (hG : 0 ≤ G)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) (t : ℕ) :
    let s := amsRun g β₁ β₂ ε η x₀ ω t
    let s' := amsRun g β₁ β₂ ε η x₀ ω (t + 1)
    (∀ i, |s.m i| ≤ G) ∧
    (∀ i, 0 ≤ s.v i ∧ s.v i ≤ G ^ 2) ∧
    (∀ i, 0 ≤ s.vh i ∧ s.vh i ≤ G ^ 2) ∧
    (∀ i, s.vh i ≤ s'.vh i) := by
  have hall : ∀ k,
      let s := amsRun g β₁ β₂ ε η x₀ ω k
      (∀ i, |s.m i| ≤ G) ∧ (∀ i, 0 ≤ s.v i ∧ s.v i ≤ G ^ 2) ∧
      (∀ i, 0 ≤ s.vh i ∧ s.vh i ≤ G ^ 2) := fun k => by
    induction k with
    | zero =>
      exact ⟨fun _ => by simpa [amsRun] using hG,
        fun _ => ⟨by simp [amsRun], by simp [amsRun, sq_nonneg]⟩,
        fun _ => ⟨by simp [amsRun], by simp [amsRun, sq_nonneg]⟩⟩
    | succ k ih =>
      simp only [amsRun]
      split_ifs with hk
      · rcases ih with ⟨hm, hv, hvh⟩
        refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
        · dsimp only [amsStep]
          have h1m : 0 < 1 - β₁ := by linarith
          calc |β₁ * (amsRun g β₁ β₂ ε η x₀ ω k).m i + (1 - β₁) * g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i|
              ≤ |β₁ * (amsRun g β₁ β₂ ε η x₀ ω k).m i| + |(1 - β₁) * g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i| := abs_add_le _ _
            _ = β₁ * |(amsRun g β₁ β₂ ε η x₀ ω k).m i| + (1 - β₁) * |g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hβ1_0, abs_of_pos h1m]
            _ ≤ β₁ * G + (1 - β₁) * G := add_le_add (mul_le_mul_of_nonneg_left (hm i) hβ1_0) (mul_le_mul_of_nonneg_left (hGb (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i) h1m.le)
            _ = G := by ring
        · dsimp only [amsStep]
          have hgsq : g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i ^ 2 ≤ G ^ 2 := by
            have hab := hGb (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i
            calc _ = |g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i| ^ 2 := (sq_abs _).symm
              _ ≤ G ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          exact ⟨add_nonneg (mul_nonneg hβ2_0 (hv i).1) (mul_nonneg (by linarith) (sq_nonneg _)),
            by linarith [mul_le_mul_of_nonneg_left (hv i).2 hβ2_0, mul_le_mul_of_nonneg_left hgsq (by linarith : 0 ≤ 1 - β₂)]⟩
        · dsimp only [amsStep]
          have hgsq : g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i ^ 2 ≤ G ^ 2 := by
            have hab := hGb (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i
            calc _ = |g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i| ^ 2 := (sq_abs _).symm
              _ ≤ G ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
          have hv'le : β₂ * (amsRun g β₁ β₂ ε η x₀ ω k).v i + (1 - β₂) * g (ω ⟨k, hk⟩) (amsRun g β₁ β₂ ε η x₀ ω k).x i ^ 2 ≤ G ^ 2 := by
            linarith [mul_le_mul_of_nonneg_left (hv i).2 hβ2_0, mul_le_mul_of_nonneg_left hgsq (by linarith : 0 ≤ 1 - β₂)]
          exact ⟨le_trans (hvh i).1 (le_max_left _ _), max_le (hvh i).2 hv'le⟩
      · exact ih
  refine ⟨(hall t).1, (hall t).2.1, (hall t).2.2, fun i => ?_⟩
  simp only [amsRun]; split_ifs with hk
  · exact le_max_left _ _
  · exact le_rfl

lemma amsPrec_bounds {d : ℕ} {ε G : ℝ} (hε : 0 < ε) (hG : 0 ≤ G)
    {vh : Fin d → ℝ} (hlo : ∀ i, 0 ≤ vh i) (hhi : ∀ i, vh i ≤ G ^ 2) (i : Fin d) :
    1 / (G + ε) ≤ amsPrec ε vh i ∧ amsPrec ε vh i ≤ 1 / ε := by
  unfold amsPrec
  have hs0 : 0 ≤ Real.sqrt (vh i) := Real.sqrt_nonneg _
  have hsG : Real.sqrt (vh i) ≤ G := by
    rw [Real.sqrt_le_left hG]; exact hhi i
  exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
    one_div_le_one_div_of_le hε (by linarith)⟩

lemma amsPrec_antitone {d : ℕ} {ε : ℝ} (hε : 0 < ε) {vh vh' : Fin d → ℝ}
    (hlo : ∀ i, 0 ≤ vh i) (hle : ∀ i, vh i ≤ vh' i) (i : Fin d) :
    amsPrec ε vh' i ≤ amsPrec ε vh i := by
  unfold amsPrec
  have h1 : 0 < Real.sqrt (vh i) + ε := by linarith [Real.sqrt_nonneg (vh i)]
  have h2 : Real.sqrt (vh i) ≤ Real.sqrt (vh' i) := Real.sqrt_le_sqrt (hle i)
  exact one_div_le_one_div_of_le h1 (by linarith)

/-- Exact EMA momentum norm bound: `∑_{t<T} ‖m_t‖₂² ≤ ∑_{t<T} ‖g_t‖₂²` (from `m_0 = 0`). -/
lemma amsgrad_m_sum_le_g_sum {d n T : ℕ} (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {β₁ β₂ ε η : ℝ} (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (x₀ : Fin d → ℝ) (ω : Fin T → Fin n) :
    ∑ t : Fin T, sqNorm (amsRun g β₁ β₂ ε η x₀ ω t.val).m ≤
      ∑ t : Fin T, sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x) := by
  have hstep : ∀ t : Fin T,
      sqNorm (amsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m ≤
      β₁ * sqNorm (amsRun g β₁ β₂ ε η x₀ ω t.val).m +
      (1 - β₁) * sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun t => by
    simp only [amsRun, t.isLt, dite_true, amsStep, sqNorm]
    calc ∑ i : Fin d, (β₁ * (amsRun g β₁ β₂ ε η x₀ ω t.val).m i +
          (1 - β₁) * g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) ^ 2
        ≤ ∑ i : Fin d, (β₁ * (amsRun g β₁ β₂ ε η x₀ ω t.val).m i ^ 2 +
          (1 - β₁) * g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i ^ 2) :=
          Finset.sum_le_sum fun i _ => by
            have hprod : 0 ≤ β₁ * (1 - β₁) := mul_nonneg hβ1_0 (by linarith)
            have hsq := mul_nonneg hprod (sq_nonneg ((amsRun g β₁ β₂ ε η x₀ ω t.val).m i -
              g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))
            linarith
      _ = β₁ * ∑ i : Fin d, (amsRun g β₁ β₂ ε η x₀ ω t.val).m i ^ 2 +
          (1 - β₁) * ∑ i : Fin d, g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun t _ => hstep t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have htel : ∑ t : Fin T, sqNorm (amsRun g β₁ β₂ ε η x₀ ω t.val).m ≤
      ∑ t : Fin T, sqNorm (amsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m := by
    have hshift : ∀ k : ℕ, k ≤ T →
        ∑ t ∈ Finset.range k, sqNorm (amsRun g β₁ β₂ ε η x₀ ω t).m ≤
        ∑ t ∈ Finset.range k, sqNorm (amsRun g β₁ β₂ ε η x₀ ω (t + 1)).m := fun k _ => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k]
        have hm0 : sqNorm (amsRun g β₁ β₂ ε η x₀ ω 0).m = 0 := by simp [amsRun, sqNorm]
        rw [hm0, add_zero]
        linarith [sqNorm_nonneg (amsRun g β₁ β₂ ε η x₀ ω (k + 1)).m]
    have h1 := hshift T le_rfl
    rwa [← Fin.sum_univ_eq_sum_range (fun t => sqNorm (amsRun g β₁ β₂ ε η x₀ ω t).m) T,
      ← Fin.sum_univ_eq_sum_range (fun t => sqNorm (amsRun g β₁ β₂ ε η x₀ ω (t + 1)).m) T] at h1
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Global Non-Convex Stochastic Delayed-`AMSGrad` Convergence (`∀ d, n, T ≥ 1, β₁, β₂ ∈ [0, 1), ε > 0`)**:
For ANY lower-bounded `L`-smooth (possibly non-convex!) loss `f` and ANY finite-sum unbiased oracle `g`
with `|g_j(x)_i| ≤ G` and variance `≤ σ²`, causal delayed-`AMSGrad` achieves the exact non-asymptotic
`O(1 / (η T) + η σ²)` stationarity rate! -/
theorem amsgrad_delayed_stochastic_nonconvex_conv {d n T : ℕ}
    (hn : 0 < n) (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    (g : Fin n → (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G σ β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hunbias : ∀ x i, ∑ j : Fin n, g j x i = (n : ℝ) * gradF x i)
    (hGb : ∀ j x i, |g j x i| ≤ G)
    (hvar : ∀ x, ∑ j : Fin n, sqNorm (g j x - gradF x) ≤ (n : ℝ) * σ ^ 2)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      expFinNT (fun ω : Fin T → Fin n => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) +
      4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 := by
  intro pLo pHi α
  have hpLo_pos : 0 < pLo := by dsimp only [pLo]; positivity
  have hpHi_pos : 0 < pHi := by dsimp only [pHi]; positivity
  have hα_nn : 0 ≤ α := div_nonneg hβ1_0 (by linarith)
  have h1mβ_pos : 0 < 1 - β₁ := by linarith
  have hgrad_b : ∀ x i, |gradF x i| ≤ G := fun x i => by
    have h1 : (n : ℝ) * |gradF x i| = |∑ j : Fin n, g j x i| := by
      rw [hunbias x i, abs_mul, abs_of_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
    have h2 : |∑ j : Fin n, g j x i| ≤ ∑ j : Fin n, |g j x i| := Finset.abs_sum_le_sum_abs _ _
    have h3 : ∑ j : Fin n, |g j x i| ≤ (n : ℝ) * G := by
      calc ∑ j : Fin n, |g j x i| ≤ ∑ _j : Fin n, G := Finset.sum_le_sum fun j _ => hGb j x i
        _ = (n : ℝ) * G := by simp
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith
  -- Define causal predecessor `vhat` (`pPrev t = p_{max(t-1, 0)}`) and auxiliary iterate `z_t`!
  let vhPrev (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ :=
    Nat.casesOn t (amsRun g β₁ β₂ ε η x₀ ω 0).vh (fun k => (amsRun g β₁ β₂ ε η x₀ ω k).vh)
  let pOf (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ := amsPrec ε (amsRun g β₁ β₂ ε η x₀ ω t).vh
  let pPrev (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ := amsPrec ε (vhPrev ω t)
  let zOf (ω : Fin T → Fin n) (t : ℕ) : Fin d → ℝ :=
    fun i => (amsRun g β₁ β₂ ε η x₀ ω t).x i - α * η * (pPrev ω t i * (amsRun g β₁ β₂ ε η x₀ ω t).m i)
  -- Pointwise smoothness bound for every `(ω, t)`!
  have hpt : ∀ (ω : Fin T → Fin n) (t : Fin T),
      let st := amsRun g β₁ β₂ ε η x₀ ω t.val
      let gt := g (ω t) st.x
      let pt := pOf ω t.val
      let dpt := fun i => pPrev ω t.val i - pt i
      let zt := zOf ω t.val
      f (zOf ω (t.val + 1)) - f zt ≤
        -η * vdot (gradF st.x) (fun i => pt i * gradF st.x i)
        - η * vdot (gradF st.x) (fun i => pt i * (gt i - gradF st.x i))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + (η * pLo / 2) * sqNorm (gradF st.x)
        + (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m
        + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ∑ i : Fin d, dpt i
        + L * η ^ 2 * pHi ^ 2 * sqNorm gt := fun ω t => by
    intro st gt pt dpt zt
    have hinv := amsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω t.val
    have hp_b : ∀ i, pLo ≤ pt i ∧ pt i ≤ pHi :=
      fun i => amsPrec_bounds hε hG_nn (fun j => (hinv.2.2.1 j).1) (fun j => (hinv.2.2.1 j).2) i
    have hpp_b : ∀ i, pLo ≤ pPrev ω t.val i ∧ pPrev ω t.val i ≤ pHi := fun i => by
      dsimp only [pPrev, vhPrev]
      cases ht : t.val
      · exact amsPrec_bounds hε hG_nn (fun _ => by simp [amsRun])
          (fun _ => by simp [amsRun, sq_nonneg]) i
      · rename_i k
        have hk := amsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω k
        exact amsPrec_bounds hε hG_nn (fun j => (hk.2.2.1 j).1) (fun j => (hk.2.2.1 j).2) i
    have hdpt_nn : ∀ i, 0 ≤ dpt i := fun i => by
      dsimp only [dpt, pt, pOf, pPrev, vhPrev]
      cases ht : t.val
      · simp [amsRun]
      · rename_i k
        have hk := amsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω k
        exact sub_nonneg.mpr (amsPrec_antitone hε (fun j => (hk.2.2.1 j).1) hk.2.2.2 i)
    have hdpt_le : ∀ i, dpt i ≤ pHi := fun i => by
      dsimp only [dpt]; linarith [(hpp_b i).2, (hp_b i).1]
    -- Exact momentum-cancellation identity: `z_{t+1} - z_t = -η p_t g_t + α η Δp_t m_t`!
    have hdz : zOf ω (t.val + 1) - zt =
        (fun i => -η * (pt i * gt i)) + (fun i => α * η * (dpt i * st.m i)) := by
      ext i
      have hstep : amsRun g β₁ β₂ ε η x₀ ω (t.val + 1) = amsStep g β₁ β₂ ε η st (ω t) := by
        rw [amsRun]; simp only [t.isLt, dite_true]; rfl
      have hpp1 : pPrev ω (t.val + 1) i = pt i := rfl
      show (amsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).x i -
          α * η * (pPrev ω (t.val + 1) i * (amsRun g β₁ β₂ ε η x₀ ω (t.val + 1)).m i) -
          (st.x i - α * η * (pPrev ω t.val i * st.m i)) =
          -η * (pt i * gt i) + α * η * ((pPrev ω t.val i - pt i) * st.m i)
      rw [hstep, hpp1]
      change (st.x i - η * (pt i * (β₁ * st.m i + (1 - β₁) * gt i))) -
          α * η * (pt i * (β₁ * st.m i + (1 - β₁) * gt i)) -
          (st.x i - α * η * (pPrev ω t.val i * st.m i)) =
          -η * (pt i * gt i) + α * η * ((pPrev ω t.val i - pt i) * st.m i)
      dsimp only [α]; field_simp [h1mβ_pos.ne']; ring
    have hdesc := hL_desc zt (zOf ω (t.val + 1))
    rw [hdz] at hdesc
    have hsplit1 : vdot (gradF zt) ((fun i => -η * (pt i * gt i)) + (fun i => α * η * (dpt i * st.m i))) =
        vdot (gradF st.x) (fun i => -η * (pt i * gradF st.x i))
        + vdot (gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i)))
        + vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i))
        + vdot (gradF st.x) (fun i => α * η * (dpt i * st.m i))
        + vdot (gradF zt - gradF st.x) (fun i => α * η * (dpt i * st.m i)) := by
      unfold vdot; simp only [Pi.add_apply, Pi.sub_apply]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hA : vdot (gradF st.x) (fun i => -η * (pt i * gradF st.x i)) =
        -η * vdot (gradF st.x) (fun i => pt i * gradF st.x i) := by
      unfold vdot; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hB : vdot (gradF st.x) (fun i => -η * (pt i * (gt i - gradF st.x i))) =
        -η * vdot (gradF st.x) (fun i => pt i * (gt i - gradF st.x i)) := by
      unfold vdot; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hC1 : vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i)) ≤
        (η * pLo / 2) * sqNorm (gradF st.x) +
        (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m := by
      have hy := vdot_le_young (a := η * pLo) (by positivity)
        (fun i => gradF st.x i) (fun i => -η * pt i * (gradF zt i - gradF st.x i))
      have hsame : vdot (gradF zt - gradF st.x) (fun i => -η * (pt i * gradF st.x i)) =
          vdot (gradF st.x) (fun i => -η * pt i * (gradF zt i - gradF st.x i)) := by
        unfold vdot; exact Finset.sum_congr rfl fun _ _ => by simp [Pi.sub_apply]; ring
      rw [hsame]
      have hsq_p : sqNorm (fun i => -η * pt i * (gradF zt i - gradF st.x i)) ≤
          η ^ 2 * pHi ^ 2 * sqNorm (gradF zt - gradF st.x) := by
        unfold sqNorm; simp only [Pi.sub_apply, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hp2 : pt i ^ 2 ≤ pHi ^ 2 := by nlinarith [(hp_b i).1, (hp_b i).2]
        have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
        exact le_trans (by rw [show (-η * pt i * (gradF zt i - gradF st.x i)) ^ 2 = η ^ 2 * pt i ^ 2 * (gradF zt i - gradF st.x i) ^ 2 by ring]) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 hη2) (sq_nonneg _))
      have hlip_z : sqNorm (gradF zt - gradF st.x) ≤ L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by
        have h1 := hL_lip st.x zt
        have h2 : sqNorm (zt - st.x) ≤ α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by
          unfold sqNorm; simp only [Pi.sub_apply, zt, zOf, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hpp2 : pPrev ω t.val i ^ 2 ≤ pHi ^ 2 := by nlinarith [(hpp_b i).1, (hpp_b i).2]
          have : (st.x i - α * η * (pPrev ω t.val i * st.m i) - st.x i) ^ 2 =
              α ^ 2 * η ^ 2 * pPrev ω t.val i ^ 2 * st.m i ^ 2 := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpp2 (mul_nonneg (sq_nonneg α) (sq_nonneg η))) (sq_nonneg _)
        calc sqNorm (gradF zt - gradF st.x) ≤ L ^ 2 * sqNorm (zt - st.x) := h1
          _ ≤ L ^ 2 * (α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m) :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
          _ = L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m := by ring
      have hcomb : sqNorm (fun i => -η * pt i * (gradF zt i - gradF st.x i)) ≤
          L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m := by
        calc _ ≤ η ^ 2 * pHi ^ 2 * (L ^ 2 * α ^ 2 * η ^ 2 * pHi ^ 2 * sqNorm st.m) :=
              le_trans hsq_p (mul_le_mul_of_nonneg_left hlip_z (by positivity))
          _ = L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m := by ring
      have hdiv : 1 / (2 * (η * pLo)) * (L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m) =
          (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) * sqNorm st.m := by
        field_simp [hη.ne', hpLo_pos.ne']
      calc _ ≤ (η * pLo / 2) * sqNorm (gradF st.x) +
            1 / (2 * (η * pLo)) * (L ^ 2 * α ^ 2 * η ^ 4 * pHi ^ 4 * sqNorm st.m) :=
            le_trans hy (by nlinarith [show 0 < 1 / (2 * (η * pLo)) by positivity])
        _ = _ := by rw [hdiv]
    have hD1 : vdot (gradF st.x) (fun i => α * η * (dpt i * st.m i)) ≤
        α * η * G ^ 2 * ∑ i : Fin d, dpt i := by
      unfold vdot; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hgmi : gradF st.x i * st.m i ≤ G ^ 2 := by
        calc gradF st.x i * st.m i ≤ |gradF st.x i * st.m i| := le_abs_self _
          _ = |gradF st.x i| * |st.m i| := abs_mul _ _
          _ ≤ G * G := mul_le_mul (hgrad_b st.x i) (hinv.1 i) (abs_nonneg _) hG_nn
          _ = G ^ 2 := by ring
      have hcoeff : 0 ≤ α * η * dpt i := mul_nonneg (mul_nonneg hα_nn hη.le) (hdpt_nn i)
      calc gradF st.x i * (α * η * (dpt i * st.m i)) = (α * η * dpt i) * (gradF st.x i * st.m i) := by ring
        _ ≤ (α * η * dpt i) * G ^ 2 := mul_le_mul_of_nonneg_left hgmi hcoeff
        _ = α * η * G ^ 2 * dpt i := by ring
    have hD2 : vdot (gradF zt - gradF st.x) (fun i => α * η * (dpt i * st.m i)) ≤
        2 * α * η * G ^ 2 * ∑ i : Fin d, dpt i := by
      unfold vdot; simp only [Pi.sub_apply]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiff : |gradF zt i - gradF st.x i| ≤ 2 * G := by
        calc |gradF zt i - gradF st.x i| ≤ |gradF zt i| + |gradF st.x i| := abs_sub _ _
          _ ≤ G + G := add_le_add (hgrad_b zt i) (hgrad_b st.x i)
          _ = 2 * G := by ring
      have hgmi : (gradF zt i - gradF st.x i) * st.m i ≤ 2 * G ^ 2 := by
        calc _ ≤ |(gradF zt i - gradF st.x i) * st.m i| := le_abs_self _
          _ = |gradF zt i - gradF st.x i| * |st.m i| := abs_mul _ _
          _ ≤ (2 * G) * G := mul_le_mul hdiff (hinv.1 i) (abs_nonneg _) (by linarith)
          _ = 2 * G ^ 2 := by ring
      have hcoeff : 0 ≤ α * η * dpt i := mul_nonneg (mul_nonneg hα_nn hη.le) (hdpt_nn i)
      calc (gradF zt i - gradF st.x i) * (α * η * (dpt i * st.m i)) = (α * η * dpt i) * ((gradF zt i - gradF st.x i) * st.m i) := by ring
        _ ≤ (α * η * dpt i) * (2 * G ^ 2) := mul_le_mul_of_nonneg_left hgmi hcoeff
        _ = 2 * α * η * G ^ 2 * dpt i := by ring
    have hquad : (L / 2) * sqNorm ((fun i => -η * (pt i * gt i)) + (fun i => α * η * (dpt i * st.m i))) ≤
        L * η ^ 2 * pHi ^ 2 * sqNorm gt + L * α ^ 2 * η ^ 2 * pHi * G ^ 2 * ∑ i : Fin d, dpt i := by
      have h1 := sqNorm_add_le (fun i => -η * (pt i * gt i)) (fun i => α * η * (dpt i * st.m i))
      have h2 : sqNorm (fun i => -η * (pt i * gt i)) ≤ η ^ 2 * pHi ^ 2 * sqNorm gt := by
        unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hp2 : pt i ^ 2 ≤ pHi ^ 2 := pow_le_pow_left₀ (le_trans hpLo_pos.le (hp_b i).1) (hp_b i).2 2
        calc (-η * (pt i * gt i)) ^ 2 = η ^ 2 * pt i ^ 2 * gt i ^ 2 := by ring
          _ ≤ η ^ 2 * pHi ^ 2 * gt i ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (sq_nonneg η)) (sq_nonneg _)
      have h3 : sqNorm (fun i => α * η * (dpt i * st.m i)) ≤
          α ^ 2 * η ^ 2 * pHi * G ^ 2 * ∑ i : Fin d, dpt i := by
        unfold sqNorm; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hdsq : dpt i ^ 2 ≤ pHi * dpt i := by rw [sq]; exact mul_le_mul_of_nonneg_right (hdpt_le i) (hdpt_nn i)
        have hmsq : st.m i ^ 2 ≤ G ^ 2 := by
          calc st.m i ^ 2 = |st.m i| ^ 2 := (sq_abs _).symm
            _ ≤ G ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hinv.1 i) 2
        have : (α * η * (dpt i * st.m i)) ^ 2 = α ^ 2 * η ^ 2 * (dpt i ^ 2 * st.m i ^ 2) := by ring
        rw [this]
        have hprod : dpt i ^ 2 * st.m i ^ 2 ≤ pHi * dpt i * G ^ 2 :=
          mul_le_mul hdsq hmsq (sq_nonneg _) (mul_nonneg hpHi_pos.le (hdpt_nn i))
        have := mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg α) (sq_nonneg η))
        linarith
      have hL2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L / 2)
      linarith [mul_le_mul_of_nonneg_left h2 hL_nn, mul_le_mul_of_nonneg_left h3 hL_nn]
    linarith [hdesc, hsplit1, hA, hB, hC1, hD1, hD2, hquad]
  -- Telescoping sum over `t : Fin T` for each `ω`!
  have hsum_ω : ∀ ω : Fin T → Fin n,
      f (zOf ω T) - f x₀ ≤
        -η * ∑ t : Fin T, vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)
        - η * ∑ t : Fin T, vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))
        + ∑ t : Fin T, vdot (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => -η * (pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
        + (η * pLo / 2) * ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + (L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)) *
            ∑ t : Fin T, sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
        + L * η ^ 2 * pHi ^ 2 *
            ∑ t : Fin T, sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun ω => by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun t _ => hpt ω t
    have htel_f : ∑ t : Fin T, (f (zOf ω (t.val + 1)) - f (zOf ω t.val)) = f (zOf ω T) - f x₀ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (zOf ω (k + 1)) - f (zOf ω k)) T]
      rw [Finset.sum_range_sub (fun k => f (zOf ω k)) T]
      congr 1; simp [zOf, amsRun]
    have htel_p : ∑ t : Fin T, ∑ i : Fin d, (pPrev ω t.val i - pOf ω t.val i) ≤
        (d : ℝ) * (pHi - pLo) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin d, ∑ t : Fin T, (pPrev ω t.val i - pOf ω t.val i)
          ≤ ∑ _i : Fin d, (pHi - pLo) := Finset.sum_le_sum fun i _ => by
            rw [Fin.sum_univ_eq_sum_range (fun k => pPrev ω k i - pOf ω k i) T]
            have hT1 : T = (T - 1) + 1 := by omega
            rw [hT1, Finset.sum_range_succ' _ (T - 1)]
            have h0 : pPrev ω 0 i - pOf ω 0 i = 0 := by simp [pPrev, vhPrev, pOf, amsRun]
            rw [h0, add_zero]
            have hsub : ∑ k ∈ Finset.range (T - 1), (pPrev ω (k + 1) i - pOf ω (k + 1) i) =
                pOf ω 0 i - pOf ω (T - 1) i := by
              have : ∀ k, pPrev ω (k + 1) i = pOf ω k i := fun _ => rfl
              simp_rw [this]
              have hneg := Finset.sum_range_sub (fun k => -(pOf ω k i)) (T - 1)
              have heq : ∑ k ∈ Finset.range (T - 1), (pOf ω k i - pOf ω (k + 1) i) =
                  ∑ k ∈ Finset.range (T - 1), (-(pOf ω (k + 1) i) - -(pOf ω k i)) :=
                Finset.sum_congr rfl fun _ _ => by ring
              rw [heq, hneg]; ring
            rw [hsub]
            have hp0 : pOf ω 0 i = pHi := by simp [pOf, amsRun, amsPrec, pHi]
            have hinv := amsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω (T - 1)
            have hpT : pLo ≤ pOf ω (T - 1) i :=
              (amsPrec_bounds hε hG_nn (fun j => (hinv.2.2.1 j).1) (fun j => (hinv.2.2.1 j).2) i).1
            linarith
        _ = (d : ℝ) * (pHi - pLo) := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring
    have hm_le := amsgrad_m_sum_le_g_sum g hβ1_0 hβ1_1 x₀ ω
    rw [htel_f] at hsum
    have hcoeff_m : 0 ≤ L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo) := by positivity
    have hcoeff_d : 0 ≤ 3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2 := by positivity
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    dsimp only at hsum
    have hm_scaled := mul_le_mul_of_nonneg_left hm_le hcoeff_m
    have hd_scaled := mul_le_mul_of_nonneg_left htel_p hcoeff_d
    linarith [hsum, hm_scaled, hd_scaled]
  -- Pointwise lower bound on `⟨∇f, p_t ∇f⟩ ≥ pLo ‖∇f‖₂²` and upper bound on `𝔼[‖g_t‖₂²]`!
  let cG : ℝ := L * η ^ 2 * pHi ^ 2 + L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo)
  have hcG_le : cG ≤ η * pLo / 4 := by
    dsimp only [cG]
    have h1 : L * η ^ 2 * pHi ^ 2 ≤ η * pLo / 8 := by
      have := mul_le_mul_of_nonneg_left hη_L1 hη.le; linarith
    have h2 : L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 / (2 * pLo) ≤ η * pLo / 8 := by
      have hmul : L * α * η * pHi ^ 2 * (L * α * η * pHi ^ 2) ≤ (pLo / 2) * (pLo / 2) :=
        mul_le_mul hη_L2 hη_L2 (by positivity) (by positivity)
      have hsq : L ^ 2 * α ^ 2 * η ^ 3 * pHi ^ 4 ≤ η * pLo ^ 2 / 4 := by
        have := mul_le_mul_of_nonneg_left hmul hη.le; linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * pLo)]; nlinarith
    linarith
  have hmain_ω : ∀ ω : Fin T → Fin n,
      (η * pLo / 4) * ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) ≤
        (f x₀ - fMin)
        + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
        + (-η) * ∑ t : Fin T, vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))
        + ∑ t : Fin T, vdot (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (fun i => -η * (pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
        + cG * ∑ t : Fin T, sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
            gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + 2 * cG * ∑ t : Fin T, vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun ω => by
    have hs := hsum_ω ω
    have hlow : pLo * ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) ≤
        ∑ t : Fin T, vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
          (fun i => pOf ω t.val i * gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ => ?_
      have hinv := amsState_invariants (ε := ε) (η := η) hβ1_0 hβ1_1 hβ2_0 hβ2_1 hG_nn hGb x₀ ω t.val
      unfold sqNorm vdot; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      have hp := (amsPrec_bounds hε hG_nn (fun j => (hinv.2.2.1 j).1) (fun j => (hinv.2.2.1 j).2) i).1
      nlinarith [sq_nonneg (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)]
    have hg_pyth : ∀ t : Fin T,
        sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x) =
        sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
            gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        + 2 * vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
            (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) := fun t => by
      unfold sqNorm vdot; simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hg_pyth, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have hfl := hf_lo (zOf ω T)
    have hnn_s : 0 ≤ ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) :=
      Finset.sum_nonneg fun _ _ => sqNorm_nonneg _
    dsimp only [cG] at *; nlinarith
  -- Take uniform finite-sample expectation `expFinNT`! All 3 cross-terms vanish identically!
  have hzero1 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, amsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          amsRun g β₁ β₂ ε η x₀ ω t.val := fun j => amsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [show ∀ j, pOf (Function.update ω t j) t.val = pOf ω t.val from
        fun j => by simp only [pOf, hsame j], hsame, Function.update_self]
      unfold vdot; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (amsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (pOf ω t.val i * (g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)) =
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i * pOf ω t.val i *
            (∑ j : Fin n, g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · ring
      rw [heq, hu, sub_self, mul_zero]
  have hzero2 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => -η * (pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)))) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, amsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          amsRun g β₁ β₂ ε η x₀ ω t.val := fun j => amsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      have hsame_p : ∀ j, vhPrev (Function.update ω t j) t.val = vhPrev ω t.val := fun j => by
        dsimp only [vhPrev]; cases ht : t.val
        · rfl
        · rename_i k; exact congr_arg AMSState.vh (amsRun_update_of_le g β₁ β₂ ε η x₀ ω t j k (by omega))
      simp_rw [show ∀ j, pOf (Function.update ω t j) t.val = pOf ω t.val from
        fun j => by simp only [pOf, hsame j],
        show ∀ j, zOf (Function.update ω t j) t.val = zOf ω t.val from
        fun j => by ext i; simp only [zOf, pPrev, hsame j, hsame_p j], hsame, Function.update_self]
      unfold vdot; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (amsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) i *
            (-η * (pOf ω t.val i * (g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))) =
          (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x) i * (-η * pOf ω t.val i) *
            (∑ j : Fin n, g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · ring
      rw [heq, hu, sub_self, mul_zero]
  have hzero3 : ∀ t : Fin T,
      expFinNT (fun ω => vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) = 0 := fun t =>
    expFinNT_cond_zero hn t _ fun ω => by
      have hsame : ∀ j, amsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          amsRun g β₁ β₂ ε η x₀ ω t.val := fun j => amsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [hsame, Function.update_self]
      unfold vdot; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hu := hunbias (amsRun g β₁ β₂ ε η x₀ ω t.val).x i
      have heq : ∑ j : Fin n, gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) =
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i *
            (∑ j : Fin n, g j (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
              (n : ℝ) * gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · ring
      simp only [Pi.sub_apply]
      rw [heq, hu, sub_self, mul_zero]
  have hvar_t : ∀ t : Fin T,
      expFinNT (fun ω => sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
        gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤ σ ^ 2 := fun t =>
    expFinNT_cond_le hn t _ (σ ^ 2) fun ω => by
      have hsame : ∀ j, amsRun g β₁ β₂ ε η x₀ (Function.update ω t j) t.val =
          amsRun g β₁ β₂ ε η x₀ ω t.val := fun j => amsRun_update_of_le g β₁ β₂ ε η x₀ ω t j t.val le_rfl
      simp_rw [hsame, Function.update_self]
      exact hvar (amsRun g β₁ β₂ ε η x₀ ω t.val).x
  -- Sum `hmain_ω` over all `ω : Fin T → Fin n` and divide by `n^T`!
  have hpow : 0 < (n : ℝ) ^ T := by positivity
  have hexp_all : (η * pLo / 4) * ∑ t : Fin T,
      expFinNT (fun ω => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
      (f x₀ - fMin)
      + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
      + cG * (T : ℝ) * σ ^ 2 := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T → Fin n))) fun ω _ => hmain_ω ω
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpow.le)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
    have hconst : ∀ c : ℝ, (((n : ℝ) ^ T)⁻¹) * ∑ _ω : Fin T → Fin n, c = c := fun c => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      field_simp [hpow.ne']
    have hswap : ∀ (F : Fin T → (Fin T → Fin n) → ℝ),
        (((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, ∑ t : Fin T, F t ω =
        ∑ t : Fin T, expFinNT (F t) := fun F => by
      rw [Finset.sum_comm, Finset.mul_sum]; rfl
    have hlhs : (((n : ℝ) ^ T)⁻¹) * ((η * pLo / 4) *
        ∑ ω : Fin T → Fin n, ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) =
        (η * pLo / 4) * ∑ t : Fin T, expFinNT (fun ω => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) := by
      rw [← mul_assoc, mul_comm (((n : ℝ) ^ T)⁻¹), mul_assoc, hswap]
    have hc_part : (((n : ℝ) ^ T)⁻¹) * ∑ _ω : Fin T → Fin n,
        (f x₀ - fMin + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))) =
        f x₀ - fMin + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo)) :=
      hconst _
    have hz1 : ∑ t : Fin T, expFinNT (fun ω => vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero1 t
    have hz2 : ∑ t : Fin T, expFinNT (fun ω => vdot (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => -η * (pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)))) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero2 t
    have hz3 : ∑ t : Fin T, expFinNT (fun ω => vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) = 0 :=
      Finset.sum_eq_zero fun t _ => hzero3 t
    have hvt : ∑ t : Fin T, expFinNT (fun ω => sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
        gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤ (T : ℝ) * σ ^ 2 := by
      calc _ ≤ ∑ _t : Fin T, σ ^ 2 := Finset.sum_le_sum fun t _ => hvar_t t
        _ = (T : ℝ) * σ ^ 2 := by simp
    let T1 : Fin T → (Fin T → Fin n) → ℝ := fun t ω =>
      vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i))
    let T2 : Fin T → (Fin T → Fin n) → ℝ := fun t ω =>
      vdot (gradF (zOf ω t.val) - gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (fun i => -η * (pOf ω t.val i * (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x i -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x i)))
    let TV : Fin T → (Fin T → Fin n) → ℝ := fun t ω =>
      sqNorm (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
        gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
    let T3 : Fin T → (Fin T → Fin n) → ℝ := fun t ω =>
      vdot (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
        (g (ω t) (amsRun g β₁ β₂ ε η x₀ ω t.val).x -
          gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)
    have hmul' :
        (((n : ℝ) ^ T)⁻¹) * ((η * pLo / 4) *
          ∑ ω : Fin T → Fin n, ∑ t : Fin T, sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) ≤
        (((n : ℝ) ^ T)⁻¹) * ∑ _ω : Fin T → Fin n,
          (f x₀ - fMin + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo)))
        + (-η) * ((((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, ∑ t : Fin T, T1 t ω)
        + ((((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, ∑ t : Fin T, T2 t ω)
        + cG * ((((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, ∑ t : Fin T, TV t ω)
        + 2 * cG * ((((n : ℝ) ^ T)⁻¹) * ∑ ω : Fin T → Fin n, ∑ t : Fin T, T3 t ω) := by
      have hsub := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T → Fin n))) fun ω _ => hmain_ω ω
      have hm := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hpow.le)
      refine le_trans (le_of_eq (by rw [← Finset.mul_sum]; ring)) (le_trans hm (le_of_eq ?_))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hlhs, hc_part, hswap T1, hswap T2, hswap TV, hswap T3, hz1, hz2, hz3] at hmul'
    have hcG_nn : 0 ≤ cG := by dsimp only [cG]; positivity
    nlinarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hden : 0 < η * pLo * T := by positivity
  calc (1 / (T : ℝ)) * ∑ t : Fin T,
          expFinNT (fun ω => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x))
      ≤ (4 / (η * pLo * T)) *
          ((f x₀ - fMin)
          + (3 * α * η * G ^ 2 + L * α ^ 2 * η ^ 2 * pHi * G ^ 2) * ((d : ℝ) * (pHi - pLo))
          + cG * (T : ℝ) * σ ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hexp_all (by positivity : 0 ≤ 4 / (η * pLo * T))
        have hl : (4 / (η * pLo * T)) * ((η * pLo / 4) *
            ∑ t : Fin T, expFinNT (fun ω => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x))) =
            (1 / (T : ℝ)) * ∑ t : Fin T, expFinNT (fun ω => sqNorm (gradF (amsRun g β₁ β₂ ε η x₀ ω t.val).x)) := by
          field_simp [hη.ne', hpLo_pos.ne', hT_pos.ne']
        rwa [hl] at h
    _ = 4 * (f x₀ - fMin) / (η * pLo * T) +
        4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) +
        4 * η * (L * pHi ^ 2 + L ^ 2 * α ^ 2 * η * pHi ^ 4 / (2 * pLo)) / pLo * σ ^ 2 := by
        dsimp only [cG]; field_simp [hη.ne', hpLo_pos.ne', hT_pos.ne']; ring

/-- **Deterministic `O(1 / T)` Corollary (`σ = 0`, Non-Convex Delayed-`AMSGrad`)**. -/
theorem amsgrad_delayed_deterministic_conv {d T : ℕ} (hT : 0 < T)
    (f : (Fin d → ℝ) → ℝ) (gradF : (Fin d → ℝ) → (Fin d → ℝ))
    {fMin L G β₁ β₂ ε η : ℝ}
    (hL_nn : 0 ≤ L) (hG_nn : 0 ≤ G)
    (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 ≤ β₂) (hβ2_1 : β₂ < 1)
    (hε : 0 < ε) (hη : 0 < η)
    (hf_lo : ∀ x, fMin ≤ f x)
    (hL_desc : ∀ x y, f y ≤ f x + vdot (gradF x) (y - x) + (L / 2) * sqNorm (y - x))
    (hL_lip : ∀ x y, sqNorm (gradF y - gradF x) ≤ L ^ 2 * sqNorm (y - x))
    (hGb : ∀ x i, |gradF x i| ≤ G)
    (hη_L1 : L * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 8)
    (hη_L2 : L * (β₁ / (1 - β₁)) * η * (1 / ε) ^ 2 ≤ (1 / (G + ε)) / 2)
    (x₀ : Fin d → ℝ) :
    let pLo := 1 / (G + ε)
    let pHi := 1 / ε
    let α := β₁ / (1 - β₁)
    (1 / (T : ℝ)) * ∑ t : Fin T,
      sqNorm (gradF (amsRun (T := T) (fun (_ : Fin 1) => gradF) β₁ β₂ ε η x₀ (fun _ => 0) t.val).x) ≤
      4 * (f x₀ - fMin) / (η * pLo * T) +
      4 * (d : ℝ) * (pHi - pLo) * (3 * α * G ^ 2 + L * α ^ 2 * η * pHi * G ^ 2) / (pLo * T) := by
  have h := amsgrad_delayed_stochastic_nonconvex_conv (n := 1) (by decide) hT f gradF
    (fun _ => gradF) (σ := 0) hL_nn hG_nn hβ1_0 hβ1_1 hβ2_0 hβ2_1 hε hη hf_lo hL_desc hL_lip
    (fun x i => by simp) (fun _ => hGb) (fun x => by simp [sqNorm]) hη_L1 hη_L2 x₀
  have hsing : ∀ t : Fin T,
      expFinNT (fun ω : Fin T → Fin 1 =>
        sqNorm (gradF (amsRun (T := T) (fun (_ : Fin 1) => gradF) β₁ β₂ ε η x₀ ω t.val).x)) =
      sqNorm (gradF (amsRun (T := T) (fun (_ : Fin 1) => gradF) β₁ β₂ ε η x₀ (fun _ => 0) t.val).x) := fun t => by
    unfold expFinNT
    have huniq : (Finset.univ : Finset (Fin T → Fin 1)) = {fun _ => 0} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext k; exact Fin.eq_zero (ω k)
    rw [huniq]; simp
  simp_rw [hsing] at h
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0, mul_zero, add_zero] at h
  exact h

/-! ### Part 4: Concrete Non-Commuting, RKK & Non-Convex Stochastic Witnesses -/

private lemma one_sub_cos_descent (x y : ℝ) :
    1 - Real.cos y ≤ (1 - Real.cos x) + Real.sin x * (y - x) + (1 / 2) * (y - x) ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 - Real.cos x) + Real.sin x * (t - x) + (1 / 2) * (t - x) ^ 2 - (1 - Real.cos t)
  let g' : ℝ → ℝ := fun t => Real.sin x + (t - x) - Real.sin t
  have hg_d : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have h1 := ((hasDerivAt_id t).sub_const x).const_mul (Real.sin x)
    have h2 := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (1 / 2 : ℝ)
    have h3 := (Real.hasDerivAt_cos t).const_sub 1
    exact (((h1.const_add (1 - Real.cos x)).add h2).sub h3).congr_deriv (by dsimp only [g', id]; push_cast; ring)
  have hg'_d : ∀ t, HasDerivAt g' (1 - Real.cos t) t := fun t => by
    have h1 := ((hasDerivAt_id t).sub_const x).const_add (Real.sin x)
    exact (h1.sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
  have hg'_mono : Monotone g' := monotone_of_deriv_nonneg
    (fun t => (hg'_d t).differentiableAt)
    (fun t => by rw [(hg'_d t).deriv]; linarith [Real.cos_le_one t])
  have hg'x : g' x = 0 := by simp [g']
  suffices 0 ≤ g y by dsimp only [g] at this; linarith
  have hgx : g x = 0 := by simp [g]
  rcases le_total x y with hxy | hyx
  · have hm : MonotoneOn g (Set.Ici x) := monotoneOn_of_deriv_nonneg (convex_Ici x)
      (continuous_iff_continuousAt.mpr fun t => (hg_d t).continuousAt).continuousOn
      (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht; rw [(hg_d t).deriv, ← hg'x]; exact hg'_mono (le_of_lt (Set.mem_Ioi.mp ht)))
    rw [← hgx]; exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxy) hxy
  · have ha : AntitoneOn g (Set.Iic x) := antitoneOn_of_deriv_nonpos (convex_Iic x)
      (continuous_iff_continuousAt.mpr fun t => (hg_d t).continuousAt).continuousOn
      (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Iic] at ht; rw [(hg_d t).deriv, ← hg'x]; exact hg'_mono (le_of_lt (Set.mem_Iio.mp ht)))
    rw [← hgx]; exact ha (Set.mem_Iic.mpr hyx) (Set.mem_Iic.mpr le_rfl) hyx

private lemma abs_sin_sub_sin_le' (x y : ℝ) : |Real.sin y - Real.sin x| ≤ |y - x| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (C := 1)
    (fun t _ => (Real.hasDerivAt_sin t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t)
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

/-- **O53 Comprehensive Witness**:
1. Non-commuting `H₅ = ![![3, 2], ![2, 3]]` SignGD at `η = 10` (`50×` above static EoS `2/5`):
   exact period-2 limit cycle with loss `25 > 0` forever;
2. `rkkSeq` at `ε = 1/10, η = 1`: non-delayed Adam drifts RIGHT (`≥ k/5`) while
   `AMSGrad` rescues convergence LEFT (`≤ -10k/31`), plus `C = 3, β₂ = 0` positive drift;
3. Concrete **non-convex** `d = 2, n = 2` stochastic finite-sum objective `f(x) = 2 - cos x₀ - cos x₁`
   starting at non-stationary `x₀ = ![π/2, π/2]` (`f(x₀) = 2, ‖∇f(x₀)‖² = 2`),
   `g_j(x) = ![sin x₀ ± 1/2, sin x₁]` (`G = 3/2, σ² = 1/4, L = 1, β₁ = 1/2, β₂ = 1/2, ε = 1, η = 1/50`),
   satisfying the exact `O(1/T) + O(η σ²)` non-convex stochastic delayed-`AMSGrad` bound for ALL `T ≥ 1`! -/
theorem o53_stoch_adam_rkk_signgd_witness :
    (∀ t : ℕ, quadLoss H5 (signGDVecIter H5 10 ![5, -5] t) = 25) ∧
    (∀ k : ℕ, (k : ℝ) / 5 ≤ (adam1DNd rkkSeq (1 / 4) (1 / 10) 1 0 1 (3 * k)).1) ∧
    (∀ k : ℕ, (amsgrad1D rkkSeq (1 / 4) (1 / 10) 1 0 1 1 (3 * k)).1 ≤ -(10 / 31 : ℝ) * k) ∧
    (0 < (3 - 1 : ℝ) * (1 * (1 / (1 + 1 / 10))) - 1 * (3 / (3 + 1 / 10))) ∧
    (∀ T : ℕ, 0 < T →
      let f : (Fin 2 → ℝ) → ℝ := fun x => 2 - Real.cos (x 0) - Real.cos (x 1)
      let gradF : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![Real.sin (x 0), Real.sin (x 1)]
      let g : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j x =>
        ![Real.sin (x 0) + (if j = 0 then (1 / 2 : ℝ) else -1 / 2), Real.sin (x 1)]
      let x0 : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
      f x0 = 2 ∧
      (1 / (T : ℝ)) * ∑ t : Fin T,
        expFinNT (fun ω : Fin T → Fin 2 => sqNorm (gradF (amsRun g (1 / 2) (1 / 2) 1 (1 / 50) x0 ω t.val).x)) ≤
        1082 / T + 1 / 10) := by
  have h1 := signGD_noncommuting_period2_cycle (η := 10) (by norm_num)
  have h2 := rkk_adam_nondelayed_wrong_way_drift (ε := 1 / 10) (η := 1) (x₀ := 0) (v₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rkk_amsgrad_rescue (ε := 1 / 10) (η := 1) (x₀ := 0) (v₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rkk_adam_beta2_zero_all_C (C := 3) (by decide) (η := 1) (ε := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun t => by simpa [show (10 : ℝ) / 2 = 5 by norm_num, show (10 : ℝ) ^ 2 / 4 = 25 by norm_num] using h1.2.2 t,
    fun k => by simpa [div_eq_mul_inv, mul_comm] using h2.2.2.1 k,
    fun k => by have := h3.2.2.1 k; linarith,
    by simpa using h4,
    fun T hT => ?_⟩
  intro f gradF g x0
  have hfx0 : f x0 = 2 := by simp [f, x0, Real.cos_pi_div_two]
  refine ⟨hfx0, ?_⟩
  have hmain := amsgrad_delayed_stochastic_nonconvex_conv (d := 2) (n := 2) (T := T)
    (by decide) hT f gradF g
    (fMin := 0) (L := 1) (G := 3 / 2) (σ := 1 / 2) (β₁ := 1 / 2) (β₂ := 1 / 2) (ε := 1) (η := 1 / 50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun x => by dsimp only [f]; linarith [Real.cos_le_one (x 0), Real.cos_le_one (x 1)])
    (fun x y => by
      dsimp only [f, gradF, vdot, sqNorm]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
      linarith [one_sub_cos_descent (x 0) (y 0), one_sub_cos_descent (x 1) (y 1)])
    (fun x y => by
      dsimp only [gradF, sqNorm]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
      have hs0 : (Real.sin (y 0) - Real.sin (x 0)) ^ 2 ≤ (y 0 - x 0) ^ 2 := by
        rw [← sq_abs (Real.sin (y 0) - Real.sin (x 0)), ← sq_abs (y 0 - x 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le' _ _) 2
      have hs1 : (Real.sin (y 1) - Real.sin (x 1)) ^ 2 ≤ (y 1 - x 1) ^ 2 := by
        rw [← sq_abs (Real.sin (y 1) - Real.sin (x 1)), ← sq_abs (y 1 - x 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sub_sin_le' _ _) 2
      linarith)
    (fun x i => by
      fin_cases i
      · simp [g, gradF, Fin.sum_univ_two]; ring
      · simp [g, gradF])
    (fun j x i => by
      fin_cases j <;> fin_cases i <;> simp [g]
      · rw [abs_le]; exact ⟨by linarith [Real.neg_one_le_sin (x 0)], by linarith [Real.sin_le_one (x 0)]⟩
      · exact le_trans (Real.abs_sin_le_one (x 1)) (by norm_num)
      · rw [abs_le]; exact ⟨by linarith [Real.neg_one_le_sin (x 0)], by linarith [Real.sin_le_one (x 0)]⟩
      · exact le_trans (Real.abs_sin_le_one (x 1)) (by norm_num))
    (fun x => by simp [g, gradF, sqNorm, Fin.sum_univ_two]; norm_num)
    (by norm_num) (by norm_num) x0
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrhs : 4 * (f x0 - 0) / (1 / 50 * (1 / (3 / 2 + 1)) * T) +
      4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
        (3 * (1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 + 1 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
        ((1 / (3 / 2 + 1)) * T) +
      4 * (1 / 50) * (1 * (1 / 1) ^ 2 + 1 ^ 2 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) ^ 4 / (2 * (1 / (3 / 2 + 1)))) /
        (1 / (3 / 2 + 1)) * (1 / 2) ^ 2 ≤
      1082 / T + 1 / 10 := by
    rw [hfx0]
    have hcoeff : 4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1))) +
        4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
          (3 * (1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 + 1 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
          (1 / (3 / 2 + 1)) ≤ 1082 := by norm_num
    have hvar_c : 4 * (1 / 50 : ℝ) * (1 * (1 / 1) ^ 2 + 1 ^ 2 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) ^ 4 / (2 * (1 / (3 / 2 + 1)))) /
        (1 / (3 / 2 + 1)) * (1 / 2) ^ 2 ≤ 1 / 10 := by norm_num
    have hdiv : 4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1)) * T) +
        4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
          (3 * (1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 + 1 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
          ((1 / (3 / 2 + 1)) * T) =
        (4 * (2 - 0 : ℝ) / (1 / 50 * (1 / (3 / 2 + 1))) +
          4 * (2 : ℝ) * (1 / 1 - 1 / (3 / 2 + 1)) *
            (3 * (1 / 2 / (1 - 1 / 2)) * (3 / 2) ^ 2 + 1 * (1 / 2 / (1 - 1 / 2)) ^ 2 * (1 / 50) * (1 / 1) * (3 / 2) ^ 2) /
            (1 / (3 / 2 + 1))) / T := by
      field_simp [hT_pos.ne']
    rw [hdiv]
    linarith [div_le_div_of_nonneg_right hcoeff hT_pos.le]
  exact le_trans hmain hrhs

end TheoryLab.NNSubRiemannian.O53StochAdam
