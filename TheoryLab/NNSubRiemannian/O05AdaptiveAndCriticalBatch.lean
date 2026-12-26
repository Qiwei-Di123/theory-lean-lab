import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium

/-!
# O05 (Pillar 3 | Fills `O-3` High-D Adaptive Preconditioning + `O-4` Critical Batch Size):
# Block-Heterogeneous Curvature Dichotomy & Mini-Batch Critical Batch Size Pareto Law

1. **Block-Heterogeneous Curvature Dichotomy (`block_gd_kappa_lower_bound`,
   `block_sign_and_adam_kappa_independent`)**:
   On a multi-block quadratic loss `L(x) = (1/2) ∑_b λ_b ‖x_b‖²` with cross-block condition number
   `κ = λ_max / λ_min > 2` (e.g., Embedding vs. Attention vs. MLP):
   - Any stable isotropic GD step (`0 < η < 2 / λ_max`) forces slow-block contraction `> 1 - 2 / κ`,
     requiring `t ≥ ((κ - 2) / 4) * log(1 / ε)` steps (`Ω(κ log(1 / ε))`) to reduce slow-block
     squared error by `ε ∈ (0, 1)`;
   - Elementwise SignSGD (`elemSign (λ_b x_i) = elemSign x_i`, completely invariant to `λ_b`)
     with geometric step schedule `η_t = R / 2^(t+1)` achieves `|x_t| ≤ R / 2^t` simultaneously
     on ALL blocks for arbitrary `κ`, reducing loss by `4^{-t}` in `κ`-independent time!
   - Constant-LR SignSGD enters the box `|x_t| ≤ η` in `⌈R / η⌉` steps independent of `κ` and stays
     trapped there forever.
   - Curvature-equalized ideal block-RMS Adam (`Δx_b = -η (λ_b x_b) / λ_b`) achieves exact
     `κ`-independent contraction `L(x_t) = (1 - η)^{2t} L(x_0)` (`1`-step optimum at `η = 1`).

2. **Mini-Batch Variance Scaling & Exact Critical Batch Size Law (`minibatch_variance_scaling`,
   `critical_batch_size_and_pareto_law`, `hessian_critical_batch_size`)**:
   - Exact unbiasedness, `Var(g_B) = σ² / B`, and `𝔼[‖g_B‖²] = ‖μ‖² + σ² / B` for any uncorrelated
     mean-zero mini-batch of size `B ≥ 1`;
   - Exact completing-the-square optimal step size `η*(B) = (1 / L) · B / (B + B_crit)` and maximum
     expected one-step descent `Δ*(B) = Δ_max · B / (B + B_crit)` with `B_crit = σ² / ‖g‖²`;
   - Exact hyperbolic steps-vs-compute Pareto law `(S(B)/S_min - 1)(E(B)/E_min - 1) = 1`, linear
     scaling rule (`B ≤ B_crit`), knee at `B = B_crit` (`E = 2 E_min, S = 2 S_min`), and diminishing
     returns (`B ≥ B_crit`);
   - Anisotropic Hessian-weighted McCandlish et al. (2018) generalization
     `B_crit(H, Σ_g) = tr(H Σ_g) / (gᵀ H g)`, recovering `σ² / ‖g‖²` at `H = L I`.

3. **Concrete Witnesses (`adaptiveAndCriticalBatch_o05_witnesses`)**:
   - `κ = 10⁶`: GD needs `> 999995` steps for `e⁻⁴` slow-block decay vs. `7` steps for SignSGD to
     reach `< 10⁻⁴` relative squared error on every block simultaneously;
   - `σ² = 100, ‖g‖² = 1, L = 2 → B_crit = 100`: `B = 10` (`10/11` efficiency), `B = 100` (exact
     knee `Δ* = 1/8`), `B = 1000` (`1/11` efficiency, `11×` compute overhead).
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Block-Heterogeneous Curvature Dichotomy (`O-3`: Why Adam/Sign Beats GD) -/

/-- Multi-block quadratic loss `L(x) = (1/2) ∑_b λ_b ∑_i x_{b,i}²`. -/
noncomputable def blockQuadLoss {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ b : Fin B, lam b * ∑ i : Fin (d b), (x b i) ^ 2

/-- One step of isotropic gradient descent on `blockQuadLoss lam`. -/
def blockGD {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) :
    (b : Fin B) → Fin (d b) → ℝ :=
  fun b i => x b i - η * (lam b * x b i)

/-- One step of elementwise SignSGD / ideal unit-step Adam on `blockQuadLoss lam`. -/
noncomputable def blockSignSGD {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) :
    (b : Fin B) → Fin (d b) → ℝ :=
  fun b i => x b i - η * elemSign (lam b * x b i)

/-- One step of curvature-equalized ideal block-RMS Adam (`P_b = λ_b`). -/
noncomputable def blockIdealAdam {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) :
    (b : Fin B) → Fin (d b) → ℝ :=
  fun b i => x b i - η * ((lam b * x b i) / lam b)

/-- Closed-form `t`-step trajectory of isotropic GD on a multi-block quadratic. -/
lemma blockGD_iterate {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (η : ℝ) (t : ℕ) (x : (b : Fin B) → Fin (d b) → ℝ)
    (b : Fin B) (i : Fin (d b)) :
    ((blockGD lam η)^[t] x) b i = (1 - η * lam b) ^ t * x b i := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih]
      dsimp only [blockGD]
      rw [pow_succ]; ring

/-- **O05 Theorem 1 (`O-3` Isotropic GD `Ω(κ log(1/ε))` Slowdown)**:
On any multi-block quadratic with `λ b > 0` and condition number `κ = λ(b_max) / λ(b_min) > 2`:
1. Stability iff `0 < η < 2 / λ(b_max)` (for `η > 2 / λ(b_max)`, `|1 - η λ(b_max)| > 1`);
2. Every stable step satisfies `1 - 2 / κ < 1 - η λ(b_min)` and `(1 - 2 / κ)^t ≥ exp(-2t / (κ - 2))`;
3. Reducing slow-block squared error by `ε ∈ (0, 1)` forces `t ≥ ((κ - 2) / 4) * log(1 / ε)`. -/
theorem block_gd_kappa_lower_bound {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b)
    (b_max b_min : Fin B) (hlam_max : ∀ b, lam b ≤ lam b_max)
    (hκ : 2 < lam b_max / lam b_min) :
    let κ : ℝ := lam b_max / lam b_min
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max → ∀ b : Fin B, |1 - η * lam b| < 1) ∧
    (∀ η : ℝ, 2 / lam b_max < η → 1 < |1 - η * lam b_max|) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      0 < 1 - 2 / κ ∧ 1 - 2 / κ < 1 - η * lam b_min ∧
      ∀ t : ℕ, Real.exp (-2 * (t : ℝ) / (κ - 2)) ≤ (1 - 2 / κ) ^ t) ∧
    (∀ η : ℝ, 0 < η → η < 2 / lam b_max →
      ∀ (x : (b : Fin B) → Fin (d b) → ℝ) (i : Fin (d b_min)), x b_min i ≠ 0 →
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℕ,
        (((blockGD lam η)^[t] x) b_min i) ^ 2 ≤ ε * (x b_min i) ^ 2 →
        ((κ - 2) / 4) * Real.log (1 / ε) ≤ (t : ℝ)) := by
  intro κ
  have hmax_pos : 0 < lam b_max := hlam_pos b_max
  have hmin_pos : 0 < lam b_min := hlam_pos b_min
  have hκ2 : 0 < κ - 2 := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := by linarith
  have h1m2k_pos : 0 < 1 - 2 / κ := by
    have : 2 / κ < 1 := (div_lt_one hκ_pos).mpr hκ
    linarith
  have hrate_lt : ∀ η : ℝ, 0 < η → η < 2 / lam b_max → 1 - 2 / κ < 1 - η * lam b_min := by
    intro η _ hη_hi
    have h1 : η * lam b_min < (2 / lam b_max) * lam b_min :=
      mul_lt_mul_of_pos_right hη_hi hmin_pos
    have h2 : (2 / lam b_max) * lam b_min = 2 / κ := by
      dsimp only [κ]; field_simp [hmax_pos.ne', hmin_pos.ne']
    linarith
  have hexp_le_pow : ∀ t : ℕ, Real.exp (-2 * (t : ℝ) / (κ - 2)) ≤ (1 - 2 / κ) ^ t := by
    intro t
    have hinv_eq : (1 - 2 / κ)⁻¹ = 1 + 2 / (κ - 2) := by
      field_simp [hκ_pos.ne', hκ2.ne']; ring
    have hbase_le : (1 - 2 / κ)⁻¹ ≤ Real.exp (2 / (κ - 2)) := by
      rw [hinv_eq]
      linarith [Real.add_one_le_exp (2 / (κ - 2))]
    have hexp_neg : Real.exp (-2 / (κ - 2)) ≤ 1 - 2 / κ := by
      have harg : -2 / (κ - 2) = -(2 / (κ - 2)) := by ring
      rw [harg, Real.exp_neg]
      have h1 := inv_anti₀ (inv_pos.mpr h1m2k_pos) hbase_le
      simpa [inv_inv] using h1
    calc Real.exp (-2 * (t : ℝ) / (κ - 2))
        = Real.exp ((t : ℝ) * (-2 / (κ - 2))) := by congr 1; ring
      _ = (Real.exp (-2 / (κ - 2))) ^ t := Real.exp_nat_mul (-2 / (κ - 2)) t
      _ ≤ (1 - 2 / κ) ^ t := pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη0 hη1 b
    have hb_pos : 0 < lam b := hlam_pos b
    have hb_le : lam b ≤ lam b_max := hlam_max b
    have hprod_pos : 0 < η * lam b := mul_pos hη0 hb_pos
    have hprod_lt2 : η * lam b < 2 := by
      calc η * lam b ≤ η * lam b_max := mul_le_mul_of_nonneg_left hb_le hη0.le
        _ < (2 / lam b_max) * lam b_max := mul_lt_mul_of_pos_right hη1 hmax_pos
        _ = 2 := by field_simp [hmax_pos.ne']
    rw [abs_lt]; constructor <;> linarith
  · intro η hη
    have hprod_gt2 : 2 < η * lam b_max := by
      calc 2 = (2 / lam b_max) * lam b_max := by field_simp [hmax_pos.ne']
        _ < η * lam b_max := mul_lt_mul_of_pos_right hη hmax_pos
    rw [lt_abs]; right; linarith
  · intro η hη0 hη1
    exact ⟨h1m2k_pos, hrate_lt η hη0 hη1, hexp_le_pow⟩
  · intro η hη0 hη1 x i hxi ε hε0 hε1 t hconv
    rw [blockGD_iterate, mul_pow] at hconv
    have hxi_sq : 0 < (x b_min i) ^ 2 := sq_pos_of_ne_zero hxi
    have hpow_le : (1 - η * lam b_min) ^ (2 * t) ≤ ε := by
      have h1 : ((1 - η * lam b_min) ^ t) ^ 2 ≤ ε := by nlinarith
      rwa [← pow_mul, mul_comm t 2] at h1
    have hbase := hrate_lt η hη0 hη1
    have hchain : Real.exp (-4 * (t : ℝ) / (κ - 2)) ≤ ε := by
      calc Real.exp (-4 * (t : ℝ) / (κ - 2))
          = (Real.exp (-2 * (t : ℝ) / (κ - 2))) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ ((1 - 2 / κ) ^ t) ^ 2 :=
              pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le_pow t) 2
        _ ≤ ((1 - η * lam b_min) ^ t) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg h1m2k_pos.le t)
                (pow_le_pow_left₀ h1m2k_pos.le hbase.le t) 2
        _ = (1 - η * lam b_min) ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
        _ ≤ ε := hpow_le
    have hlog := Real.log_le_log (Real.exp_pos _) hchain
    rw [Real.log_exp] at hlog
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
      rw [one_div, Real.log_inv]
    rw [hlog_inv]
    have hmul : -4 * (t : ℝ) ≤ Real.log ε * (κ - 2) := (div_le_iff₀ hκ2).mp hlog
    linarith

/-- Exact sign invariance under positive block curvature scaling. -/
lemma elemSign_mul_pos {c z : ℝ} (hc : 0 < c) : elemSign (c * z) = elemSign z := by
  unfold elemSign
  have hpos : 0 < c * z ↔ 0 < z := mul_pos_iff_of_pos_left hc
  have hneg : c * z < 0 ↔ z < 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  simp [hpos, hneg]

/-- Geometric-LR SignSGD recursion `η_t = R / 2^(t+1)`. -/
noncomputable def iterSignGeom {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (R : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) :
    ℕ → (b : Fin B) → Fin (d b) → ℝ
  | 0 => x
  | t + 1 => blockSignSGD lam (R / (2 : ℝ) ^ (t + 1)) (iterSignGeom lam R x t)

/-- **O05 Theorem 2 (`O-3` `κ`-Independent Convergence of SignSGD & Ideal Block-RMS Adam)**:
For ANY block curvatures `lam b > 0` (arbitrary `κ = 10¹²`!):
1. **Geometric-LR SignSGD**: for any `R > 0` and `|x b i| ≤ R`, `|iterSignGeom t b i| ≤ R / 2^t`
   and `L(x_t) ≤ (1/4)^t · ((1/2) ∑_b λ_b d_b R²)` — zero dependence on `κ`;
2. **Constant-LR SignSGD limit cycle**: for any `η > 0`, `|(blockSignSGD lam η)^[t] x b i| ≤
   max η (|x b i| - t · η)` (enters `[-η, η]` in `⌈|x_0|/η⌉` steps and stays trapped forever);
3. **Curvature-equalized ideal block-RMS Adam**: `L((blockIdealAdam lam η)^[t] x) =
   (1 - η)^{2t} · L(x)` (`1`-step global optimum at `η = 1`). -/
theorem block_sign_and_adam_kappa_independent {B : ℕ} {d : Fin B → ℕ}
    (lam : Fin B → ℝ) (hlam_pos : ∀ b, 0 < lam b) :
    (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      (∀ b i, |x b i| ≤ R) →
      ∀ t : ℕ,
        (∀ b i, |iterSignGeom lam R x t b i| ≤ R / (2 : ℝ) ^ t) ∧
        blockQuadLoss lam (iterSignGeom lam R x t) ≤
          (1 / 4 : ℝ) ^ t * ((1 / 2 : ℝ) * ∑ b : Fin B, lam b * (d b : ℝ) * R ^ 2)) ∧
    (∀ (η : ℝ), 0 < η → ∀ x : (b : Fin B) → Fin (d b) → ℝ,
      ∀ t : ℕ, ∀ b i,
        |((blockSignSGD lam η)^[t] x) b i| ≤ max η (|x b i| - (t : ℝ) * η)) ∧
    (∀ (η : ℝ) (x : (b : Fin B) → Fin (d b) → ℝ) (t : ℕ),
      blockQuadLoss lam ((blockIdealAdam lam η)^[t] x) =
        (1 - η) ^ (2 * t) * blockQuadLoss lam x) := by
  have hstep_halve : ∀ {η z : ℝ}, 0 < η → |z| ≤ 2 * η → |z - η * elemSign z| ≤ η := by
    intro η z hη hz
    rw [abs_le] at hz ⊢
    unfold elemSign
    split_ifs with hpos hneg
    · constructor <;> linarith
    · constructor <;> linarith
    · have hz0 : z = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz0; constructor <;> linarith
  have hstep_const : ∀ {η z : ℝ}, 0 < η →
      |z - η * elemSign z| ≤ max η (|z| - η) := by
    intro η z hη
    unfold elemSign
    split_ifs with hpos hneg
    · rw [mul_one, abs_of_pos hpos]
      by_cases h1 : z ≤ 2 * η
      · have : |z - η| ≤ η := by rw [abs_le]; constructor <;> linarith
        exact le_trans this (le_max_left _ _)
      · have : |z - η| = z - η := abs_of_pos (by linarith)
        rw [this]; exact le_max_right _ _
    · rw [mul_neg_one, sub_neg_eq_add, abs_of_neg hneg]
      by_cases h1 : -2 * η ≤ z
      · have : |z + η| ≤ η := by rw [abs_le]; constructor <;> linarith
        exact le_trans this (le_max_left _ _)
      · have : |z + η| = -z - η := by rw [abs_of_neg (by linarith)]; ring
        rw [this]; exact le_max_right _ _
    · have hz0 : z = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      subst hz0; simp [hη.le]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR x hx t
    have hcoord : ∀ s : ℕ, ∀ b i, |iterSignGeom lam R x s b i| ≤ R / (2 : ℝ) ^ s := by
      intro s
      induction s with
      | zero => intro b i; simpa [iterSignGeom] using hx b i
      | succ s ih =>
          intro b i
          dsimp only [iterSignGeom, blockSignSGD]
          rw [elemSign_mul_pos (hlam_pos b)]
          have hη : 0 < R / (2 : ℝ) ^ (s + 1) := div_pos hR (by positivity)
          have hz : |iterSignGeom lam R x s b i| ≤ 2 * (R / (2 : ℝ) ^ (s + 1)) := by
            have heq : 2 * (R / (2 : ℝ) ^ (s + 1)) = R / (2 : ℝ) ^ s := by
              rw [pow_succ]; field_simp
            rw [heq]; exact ih b i
          exact hstep_halve hη hz
    refine ⟨hcoord t, ?_⟩
    unfold blockQuadLoss
    have hsum : ∑ b : Fin B, lam b * ∑ i : Fin (d b), (iterSignGeom lam R x t b i) ^ 2 ≤
        ∑ b : Fin B, lam b * ((d b : ℝ) * (R / (2 : ℝ) ^ t) ^ 2) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hlam_pos b).le
      calc ∑ i : Fin (d b), (iterSignGeom lam R x t b i) ^ 2
          ≤ ∑ _i : Fin (d b), (R / (2 : ℝ) ^ t) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hcoord t b i
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = (d b : ℝ) * (R / (2 : ℝ) ^ t) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hfac : (R / (2 : ℝ) ^ t) ^ 2 = (1 / 4 : ℝ) ^ t * R ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm t 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
        one_div, inv_pow, div_eq_mul_inv, mul_comm]
    calc (1 / 2 : ℝ) * ∑ b : Fin B, lam b * ∑ i : Fin (d b), (iterSignGeom lam R x t b i) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ b : Fin B, lam b * ((d b : ℝ) * (R / (2 : ℝ) ^ t) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = (1 / 4 : ℝ) ^ t * ((1 / 2 : ℝ) * ∑ b : Fin B, lam b * (d b : ℝ) * R ^ 2) := by
            simp_rw [hfac]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
  · intro η hη x t
    induction t generalizing x with
    | zero => intro b i; simp
    | succ t ih =>
        intro b i
        rw [Function.iterate_succ_apply]
        have h1 := ih (blockSignSGD lam η x) b i
        have h2 : |(blockSignSGD lam η x) b i| ≤ max η (|x b i| - η) := by
          dsimp only [blockSignSGD]
          rw [elemSign_mul_pos (hlam_pos b)]
          exact hstep_const hη
        have h3 : |(blockSignSGD lam η x) b i| - (t : ℝ) * η ≤
            max η (|x b i| - ((t : ℝ) + 1) * η) := by
          rcases le_max_iff.mp h2 with hle | hle
          · have ht_nn : 0 ≤ (t : ℝ) * η := by positivity
            exact le_trans (by linarith) (le_max_left _ _)
          · exact le_trans (by linarith) (le_max_right _ _)
        push_cast
        exact le_trans h1 (max_le (le_max_left _ _) h3)
  · intro η x t
    have hiter : ∀ s : ℕ, ∀ b i,
        ((blockIdealAdam lam η)^[s] x) b i = (1 - η) ^ s * x b i := by
      intro s
      induction s generalizing x with
      | zero => intro b i; simp
      | succ s ih =>
          intro b i
          rw [Function.iterate_succ_apply, ih]
          dsimp only [blockIdealAdam]
          have hne : lam b ≠ 0 := (hlam_pos b).ne'
          rw [mul_div_cancel_left₀ _ hne, pow_succ]; ring
    unfold blockQuadLoss
    have hterm : ∀ b : Fin B,
        lam b * ∑ i : Fin (d b), (((blockIdealAdam lam η)^[t] x) b i) ^ 2 =
        (1 - η) ^ (2 * t) * (lam b * ∑ i : Fin (d b), (x b i) ^ 2) := by
      intro b
      calc lam b * ∑ i : Fin (d b), (((blockIdealAdam lam η)^[t] x) b i) ^ 2
          = lam b * ∑ i : Fin (d b), ((1 - η) ^ (2 * t) * (x b i) ^ 2) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [hiter t b i, mul_pow, ← pow_mul, mul_comm t 2]
        _ = (1 - η) ^ (2 * t) * (lam b * ∑ i : Fin (d b), (x b i) ^ 2) := by
              rw [← Finset.mul_sum]; ring
    simp_rw [hterm, ← Finset.mul_sum]; ring

/-! ### 2. Mini-Batch Variance Scaling & Exact Critical Batch Size Pareto Law (`O-4`) -/

/-- **O05 Theorem 3 (`O-4` Exact Mini-Batch Variance Scaling `σ² / B`)**:
For any `B ≥ 1` uncorrelated unbiased stochastic gradient samples `g_0, ..., g_{B-1}` with mean `μ`
and per-sample variance trace `σSq = 𝔼[‖g_i - μ‖²]`, the mini-batch average `g_B = (1/B) ∑ g_i`
satisfies:
1. Unbiasedness: `𝔼[g_B] = μ`;
2. Exact variance reduction: `𝔼[‖g_B - μ‖²] = σSq / B`;
3. Exact second moment: `𝔼[‖g_B‖²] = ‖μ‖² + σSq / B`. -/
theorem minibatch_variance_scaling {ι_E : Type*} [Fintype ι_E] {B p : ℕ} (hB : 0 < B)
    (wt : ι_E → ℝ) (g : Fin B → ι_E → Fin p → ℝ) (μ : Fin p → ℝ) (σSq : ℝ)
    (hsum : ∑ ω, wt ω = 1)
    (hmean : ∀ i : Fin B, ∀ j : Fin p, ∑ ω, wt ω * (g i ω j - μ j) = 0)
    (hvar : ∀ i : Fin B, ∑ ω, wt ω * ((g i ω - μ) ⬝ᵥ (g i ω - μ)) = σSq)
    (huncorr : ∀ i₁ i₂ : Fin B, i₁ ≠ i₂ →
      ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) = 0) :
    let gB : ι_E → Fin p → ℝ := fun ω j => (B : ℝ)⁻¹ * ∑ i : Fin B, g i ω j
    (∀ j : Fin p, ∑ ω, wt ω * gB ω j = μ j) ∧
    (∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ)) = σSq / (B : ℝ)) ∧
    (∑ ω, wt ω * (gB ω ⬝ᵥ gB ω) = μ ⬝ᵥ μ + σSq / (B : ℝ)) := by
  intro gB
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hdiff_eq : ∀ ω j, (gB ω - μ) j = (B : ℝ)⁻¹ * ∑ i : Fin B, (g i ω - μ) j := by
    intro ω j
    simp only [Pi.sub_apply, gB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hB_ne]
  have hmean_B : ∀ j : Fin p, ∑ ω, wt ω * (gB ω - μ) j = 0 := by
    intro j
    calc ∑ ω, wt ω * (gB ω - μ) j
        = (B : ℝ)⁻¹ * ∑ i : Fin B, ∑ ω, wt ω * (g i ω j - μ j) := by
            simp_rw [hdiff_eq, Pi.sub_apply]
            calc ∑ ω, wt ω * ((B : ℝ)⁻¹ * ∑ i : Fin B, (g i ω j - μ j))
                = ∑ ω, ∑ i : Fin B, (B : ℝ)⁻¹ * (wt ω * (g i ω j - μ j)) := by
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin B, ∑ ω, (B : ℝ)⁻¹ * (wt ω * (g i ω j - μ j)) := Finset.sum_comm
              _ = (B : ℝ)⁻¹ * ∑ i : Fin B, ∑ ω, wt ω * (g i ω j - μ j) := by
                    simp_rw [← Finset.mul_sum]
      _ = 0 := by simp [hmean]
  have hunbiased : ∀ j : Fin p, ∑ ω, wt ω * gB ω j = μ j := by
    intro j
    have h0 := hmean_B j
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at h0
    linarith
  have hvar_B : ∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ)) = σSq / (B : ℝ) := by
    have hdot_expand : ∀ ω, (gB ω - μ) ⬝ᵥ (gB ω - μ) =
        (B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, ∑ i₂ : Fin B, (g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ) := by
      intro ω
      simp only [dotProduct, hdiff_eq]
      calc ∑ j : Fin p, ((B : ℝ)⁻¹ * ∑ i₁ : Fin B, (g i₁ ω - μ) j) *
            ((B : ℝ)⁻¹ * ∑ i₂ : Fin B, (g i₂ ω - μ) j)
          = (B : ℝ)⁻¹ ^ 2 * ∑ j : Fin p,
              (∑ i₁ : Fin B, (g i₁ ω - μ) j) * (∑ i₂ : Fin B, (g i₂ ω - μ) j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (B : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, ∑ i₁ : Fin B, ∑ i₂ : Fin B,
              (g i₁ ω - μ) j * (g i₂ ω - μ) j := by
              congr 1; refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i₁ _ => Finset.mul_sum _ _ _
        _ = (B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, ∑ i₂ : Fin B, ∑ j : Fin p,
              (g i₁ ω - μ) j * (g i₂ ω - μ) j := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    calc ∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ))
        = (B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, ∑ i₂ : Fin B,
            ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) := by
            simp_rw [hdot_expand]
            calc ∑ ω, wt ω * ((B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, ∑ i₂ : Fin B,
                    (g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ))
                = ∑ ω, ∑ i₁ : Fin B, ∑ i₂ : Fin B,
                    (B : ℝ)⁻¹ ^ 2 * (wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ))) := by
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i₁ _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i₂ _ => by ring
              _ = ∑ i₁ : Fin B, ∑ i₂ : Fin B, ∑ ω,
                    (B : ℝ)⁻¹ ^ 2 * (wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ))) := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
              _ = (B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, ∑ i₂ : Fin B,
                    ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) := by
                    simp_rw [← Finset.mul_sum]
      _ = (B : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin B, σSq := by
            congr 1; refine Finset.sum_congr rfl fun i₁ _ => ?_
            have : ∀ i₂ : Fin B,
                ∑ ω, wt ω * ((g i₁ ω - μ) ⬝ᵥ (g i₂ ω - μ)) = if i₁ = i₂ then σSq else 0 := by
              intro i₂
              by_cases heq : i₁ = i₂
              · subst heq; rw [if_pos rfl]; exact hvar i₁
              · rw [if_neg heq]; exact huncorr i₁ i₂ heq
            simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = σSq / (B : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hB_ne]
  have hsecond : ∑ ω, wt ω * (gB ω ⬝ᵥ gB ω) = μ ⬝ᵥ μ + σSq / (B : ℝ) := by
    have hsplit : ∀ ω, gB ω ⬝ᵥ gB ω =
        μ ⬝ᵥ μ + 2 * (μ ⬝ᵥ (gB ω - μ)) + (gB ω - μ) ⬝ᵥ (gB ω - μ) := by
      intro ω
      have h1 : gB ω = μ + (gB ω - μ) := by abel
      calc gB ω ⬝ᵥ gB ω = (μ + (gB ω - μ)) ⬝ᵥ (μ + (gB ω - μ)) := by rw [← h1]
        _ = μ ⬝ᵥ μ + 2 * (μ ⬝ᵥ (gB ω - μ)) + (gB ω - μ) ⬝ᵥ (gB ω - μ) := by
            rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (gB ω - μ) μ]
            ring
    have hcross : ∑ ω, wt ω * (μ ⬝ᵥ (gB ω - μ)) = 0 := by
      calc ∑ ω, wt ω * (μ ⬝ᵥ (gB ω - μ))
          = ∑ j : Fin p, μ j * ∑ ω, wt ω * (gB ω - μ) j := by
              simp only [dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun ω _ => by ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by
              have h0 := hmean_B j
              simp only [Pi.sub_apply] at h0
              rw [h0, mul_zero]
    calc ∑ ω, wt ω * (gB ω ⬝ᵥ gB ω)
        = (∑ ω, wt ω) * (μ ⬝ᵥ μ) + 2 * (∑ ω, wt ω * (μ ⬝ᵥ (gB ω - μ))) +
            ∑ ω, wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ)) := by
            simp_rw [hsplit]
            calc ∑ ω, wt ω * (μ ⬝ᵥ μ + 2 * (μ ⬝ᵥ (gB ω - μ)) + (gB ω - μ) ⬝ᵥ (gB ω - μ))
                = ∑ ω, (wt ω * (μ ⬝ᵥ μ) + 2 * (wt ω * (μ ⬝ᵥ (gB ω - μ))) +
                    wt ω * ((gB ω - μ) ⬝ᵥ (gB ω - μ))) :=
                    Finset.sum_congr rfl fun ω _ => by ring
              _ = _ := by
                    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = μ ⬝ᵥ μ + σSq / (B : ℝ) := by rw [hsum, one_mul, hcross, hvar_B]; ring
  exact ⟨hunbiased, hvar_B, hsecond⟩

/-- One-step expected decrease lower bound for `L`-smooth SGD with batch size `B`. -/
noncomputable def batchDescent (L gSq σSq η B : ℝ) : ℝ :=
  η * gSq - (L / 2) * η ^ 2 * (gSq + σSq / B)

/-- **O05 Theorem 4 (`O-4` Exact Critical Batch Size `B_crit = σ² / ‖g‖²` & Hyperbolic Pareto Law)**:
Given smoothness `L > 0`, squared gradient norm `gSq > 0`, variance `σSq ≥ 0`, and batch size `B > 0`:
1. Unique optimal step size `η*(B) = (1/L) · B / (B + B_crit)` and max descent
   `Δ*(B) = Δ_max · B / (B + B_crit)` (`Δ_max = gSq / (2 L)`);
2. Exact hyperbolic steps-vs-compute Pareto law `(S(B)/S_min - 1)(E(B)/E_min - 1) = 1`;
3. Exact knee at `B = B_crit` (`Δ* = Δ_max/2`, `S = 2 S_min`, `E = 2 E_min`);
4. Linear-speedup regime (`B ≤ B_crit`): `E(B) ≤ 2 E_min` and per-sample efficiency `≥ 50%`;
5. Diminishing-returns regime (`B ≥ B_crit`): `S(B) ≤ 2 S_min`, `E(B) ≥ (B/B_crit) E_min`, and
   strictly `< 50%` per-sample efficiency for `B > B_crit`. -/
theorem critical_batch_size_and_pareto_law {L gSq σSq : ℝ}
    (hL : 0 < L) (hgSq : 0 < gSq) (hσSq : 0 ≤ σSq) :
    let Bcrit : ℝ := σSq / gSq
    let deltaMax : ℝ := gSq / (2 * L)
    let etaStar : ℝ → ℝ := fun B => (1 / L) * (B / (B + Bcrit))
    let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      batchDescent L gSq σSq η B =
        deltaStar B - (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 ∧
      batchDescent L gSq σSq η B ≤ deltaStar B ∧
      (batchDescent L gSq σSq η B = deltaStar B ↔ η = etaStar B)) ∧
    (0 < σSq → ∀ D₀ : ℝ, 0 < D₀ →
      let Smin : ℝ := D₀ / deltaMax
      let Emin : ℝ := Smin * Bcrit
      let S : ℝ → ℝ := fun B => D₀ / deltaStar B
      let E : ℝ → ℝ := fun B => B * S B
      (deltaStar Bcrit = deltaMax / 2 ∧ S Bcrit = 2 * Smin ∧ E Bcrit = 2 * Emin) ∧
      (∀ B : ℝ, 0 < B →
        S B = Smin * (1 + Bcrit / B) ∧
        E B = Emin * (1 + B / Bcrit) ∧
        (S B / Smin - 1) * (E B / Emin - 1) = 1) ∧
      (∀ B : ℝ, 0 < B → B ≤ Bcrit →
        E B ≤ 2 * Emin ∧ deltaMax / (2 * Bcrit) ≤ deltaStar B / B) ∧
      (∀ B : ℝ, Bcrit < B →
        S B < 2 * Smin ∧ (B / Bcrit) * Emin < E B ∧ deltaStar B / B < deltaMax / (2 * Bcrit))) := by
  intro Bcrit deltaMax etaStar deltaStar
  have hBcrit_nn : 0 ≤ Bcrit := div_nonneg hσSq hgSq.le
  have hopt : ∀ B : ℝ, 0 < B → ∀ η : ℝ,
      batchDescent L gSq σSq η B =
        deltaStar B - (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 ∧
      batchDescent L gSq σSq η B ≤ deltaStar B ∧
      (batchDescent L gSq σSq η B = deltaStar B ↔ η = etaStar B) := by
    intro B hB η
    have hBp : 0 < B + Bcrit := by linarith
    have hcoeff_pos : 0 < (L / 2) * (gSq + σSq / B) := by positivity
    have hsq_eq : batchDescent L gSq σSq η B =
        deltaStar B - (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 := by
      dsimp only [batchDescent, deltaStar, deltaMax, etaStar, Bcrit]
      field_simp [hL.ne', hgSq.ne', hB.ne', hBp.ne']
      ring
    refine ⟨hsq_eq, ?_, ?_⟩
    · linarith [mul_nonneg hcoeff_pos.le (sq_nonneg (η - etaStar B))]
    · rw [hsq_eq]
      constructor
      · intro h
        have hzero : (L / 2) * (gSq + σSq / B) * (η - etaStar B) ^ 2 = 0 := by linarith
        have hsq0 : (η - etaStar B) ^ 2 = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hcoeff_pos.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro h; subst h; ring
  refine ⟨hopt, ?_⟩
  intro hσ_pos D₀ hD₀ Smin Emin S E
  have hBc_pos : 0 < Bcrit := div_pos hσ_pos hgSq
  have hdm_pos : 0 < deltaMax := div_pos hgSq (by positivity)
  have hSmin_pos : 0 < Smin := div_pos hD₀ hdm_pos
  have hEmin_pos : 0 < Emin := mul_pos hSmin_pos hBc_pos
  have hpareto : ∀ B : ℝ, 0 < B →
      S B = Smin * (1 + Bcrit / B) ∧
      E B = Emin * (1 + B / Bcrit) ∧
      (S B / Smin - 1) * (E B / Emin - 1) = 1 := by
    intro B hB
    have hBp : 0 < B + Bcrit := by linarith
    have hS : S B = Smin * (1 + Bcrit / B) := by
      dsimp only [S, Smin, deltaStar]
      field_simp [hdm_pos.ne', hB.ne', hBp.ne']
    have hE : E B = Emin * (1 + B / Bcrit) := by
      dsimp only [E, Emin]; rw [hS]
      field_simp [hB.ne', hBc_pos.ne']; ring
    have hhyp : (S B / Smin - 1) * (E B / Emin - 1) = 1 := by
      rw [hS, hE]
      field_simp [hSmin_pos.ne', hEmin_pos.ne', hB.ne', hBc_pos.ne']; ring
    exact ⟨hS, hE, hhyp⟩
  refine ⟨?_, hpareto, ?_, ?_⟩
  · have hS := (hpareto Bcrit hBc_pos).1
    have hE := (hpareto Bcrit hBc_pos).2.1
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [deltaStar]; field_simp [hBc_pos.ne']; ring
    · rw [hS, div_self hBc_pos.ne']; ring
    · rw [hE, div_self hBc_pos.ne']; ring
  · intro B hB hBle
    have hE := (hpareto B hB).2.1
    have hBp : 0 < B + Bcrit := by linarith
    refine ⟨?_, ?_⟩
    · rw [hE]
      have : B / Bcrit ≤ 1 := (div_le_one hBc_pos).mpr hBle
      nlinarith
    · dsimp only [deltaStar]
      have h1 : B / (B + Bcrit) / B = 1 / (B + Bcrit) := by field_simp [hB.ne', hBp.ne']
      rw [mul_div_assoc, h1, mul_one_div, div_le_div_iff₀ (by positivity) hBp]
      nlinarith
  · intro B hBgt
    have hB : 0 < B := lt_trans hBc_pos hBgt
    have hS := (hpareto B hB).1
    have hE := (hpareto B hB).2.1
    have hBp : 0 < B + Bcrit := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      have : Bcrit / B < 1 := (div_lt_one hB).mpr hBgt
      nlinarith
    · rw [hE]
      have : B / Bcrit < 1 + B / Bcrit := by linarith
      nlinarith
    · dsimp only [deltaStar]
      have h1 : B / (B + Bcrit) / B = 1 / (B + Bcrit) := by field_simp [hB.ne', hBp.ne']
      rw [mul_div_assoc, h1, mul_one_div, div_lt_div_iff₀ hBp (by positivity)]
      nlinarith

/-- **O05 Theorem 5 (`O-4` Generalized Hessian-Weighted Critical Batch Size, McCandlish et al. 2018)**:
For anisotropic quadratic curvature `curv = gᵀ H g > 0` and Hessian-weighted noise trace
`noiseCurv = tr(H Σ_g) ≥ 0`, the exact one-step expected decrease
`η gSq - (η² / 2) (curv + noiseCurv / B)` is uniquely maximized at
`η*(B) = (gSq / curv) · B / (B + B_crit_H)` with **`B_crit_H = noiseCurv / curv`**,
recovering `σ² / gSq` when `H = L I` (`curv = L gSq, noiseCurv = L σ²`). -/
theorem hessian_critical_batch_size {gSq curv noiseCurv : ℝ}
    (hgSq : 0 < gSq) (hcurv : 0 < curv) (hnc : 0 ≤ noiseCurv) :
    let BcritH : ℝ := noiseCurv / curv
    (∀ B : ℝ, 0 < B → ∀ η : ℝ,
      η * gSq - (η ^ 2 / 2) * (curv + noiseCurv / B) =
        (gSq ^ 2 / (2 * curv)) * (B / (B + BcritH)) -
          ((curv + noiseCurv / B) / 2) * (η - (gSq / curv) * (B / (B + BcritH))) ^ 2) ∧
    (∀ L σSq : ℝ, 0 < L →
      (L * σSq) / (L * gSq) = σSq / gSq) := by
  intro BcritH
  refine ⟨?_, fun L σSq hL => by field_simp [hL.ne', hgSq.ne']⟩
  intro B hB η
  have hBp : 0 < B + BcritH := by
    have : 0 ≤ BcritH := div_nonneg hnc hcurv.le
    linarith
  have hden : B * curv + noiseCurv ≠ 0 := by positivity
  dsimp only [BcritH]
  field_simp [hcurv.ne', hB.ne', hBp.ne', hden]
  ring

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **O05 Concrete Witnesses**:
1. **Block-heterogeneous curvature `κ = 10⁶` (`lam = ![10⁶, 1]`)**:
   - Any stable isotropic GD step needs `t ≥ 249999.5 * log(1 / ε)` (`> 999995` steps at `ε = e⁻⁴`);
   - Geometric-LR SignSGD halves every coordinate 7 times (`|x_7| ≤ R / 128`, squared error
     `≤ R² / 16384 < 10⁻⁴ R²`) in just **`7` steps** regardless of `κ = 10⁶`;
2. **Critical Batch Size `σ² = 100, ‖g‖² = 1, L = 2 → B_crit = 100`**:
   - Small batch `B = 10`: per-sample efficiency `10 / 11 > 9 / 10` of `Δ_max / B_crit`;
   - Exact knee `B = 100`: `Δ*(100) = 1 / 8 = Δ_max / 2`;
   - Large batch `B = 1000`: per-sample efficiency drops to `1 / 11 < 1 / 10` (`11×` compute cost). -/
theorem adaptiveAndCriticalBatch_o05_witnesses :
    -- 1. κ = 10^6 separation
    (let lam : Fin 2 → ℝ := ![10 ^ 6, 1]
     ((∀ η : ℝ, 0 < η → η < 2 / lam 0 →
        ∀ (x : (b : Fin 2) → Fin 1 → ℝ), x 1 0 ≠ 0 → ∀ t : ℕ,
          (((blockGD lam η)^[t] x) 1 0) ^ 2 ≤ Real.exp (-4) * (x 1 0) ^ 2 →
          (999995 : ℝ) < (t : ℝ)) ∧
      (∀ (R : ℝ), 0 < R → ∀ x : (b : Fin 2) → Fin 1 → ℝ, (∀ b i, |x b i| ≤ R) →
        ∀ b i, (iterSignGeom lam R x 7 b i) ^ 2 ≤ (1 / 10000 : ℝ) * R ^ 2))) ∧
    -- 2. Critical batch size B_crit = 100
    (let gSq : ℝ := 1
     let σSq : ℝ := 100
     let L : ℝ := 2
     let Bcrit : ℝ := σSq / gSq
     let deltaMax : ℝ := gSq / (2 * L)
     let deltaStar : ℝ → ℝ := fun B => deltaMax * (B / (B + Bcrit))
     Bcrit = 100 ∧
     deltaStar 100 = 1 / 8 ∧
     (9 / 10 : ℝ) * (deltaMax / Bcrit) < deltaStar 10 / 10 ∧
     deltaStar 1000 / 1000 < (1 / 10 : ℝ) * (deltaMax / Bcrit)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro η hη0 hη1 x hx t hconv
    have hlam_pos : ∀ b : Fin 2, 0 < (![10 ^ 6, 1] : Fin 2 → ℝ) b := by
      intro b; fin_cases b <;> norm_num
    have hlam_max : ∀ b : Fin 2, (![10 ^ 6, 1] : Fin 2 → ℝ) b ≤ (![10 ^ 6, 1] : Fin 2 → ℝ) 0 := by
      intro b; fin_cases b <;> norm_num
    have hκ : 2 < (![10 ^ 6, 1] : Fin 2 → ℝ) 0 / (![10 ^ 6, 1] : Fin 2 → ℝ) 1 := by norm_num
    have hlb := (block_gd_kappa_lower_bound (d := fun _ => 1) ![10 ^ 6, 1] hlam_pos 0 1 hlam_max hκ).2.2.2
      η hη0 hη1 x 0 hx (Real.exp (-4)) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by norm_num)) t hconv
    have hlog : Real.log (1 / Real.exp (-4)) = 4 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog] at hlb
    norm_num at hlb
    have htlb : (999998 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hlb
    linarith
  · intro R hR x hx b i
    have hlam_pos : ∀ b' : Fin 2, 0 < (![10 ^ 6, 1] : Fin 2 → ℝ) b' := by
      intro b'; fin_cases b' <;> norm_num
    have hbd := ((block_sign_and_adam_kappa_independent (d := fun _ => 1) ![10 ^ 6, 1] hlam_pos).1
      R hR x hx 7).1 b i
    rw [← sq_abs]
    calc |iterSignGeom ![10 ^ 6, 1] R x 7 b i| ^ 2
        ≤ (R / (2 : ℝ) ^ 7) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ ≤ (1 / 10000 : ℝ) * R ^ 2 := by
          have : (R / (2 : ℝ) ^ 7) ^ 2 = (1 / 16384 : ℝ) * R ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg R]
  · norm_num

end TheoryLab.NNSubRiemannian
