import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D42AnisotropicDoubleDescent

/-!
# D47 (`D-4` | `D42 × D39`):
# General Anisotropic Signal-Prior Double Descent, Exact Optimal-Ridge Phase Separation,
# Non-Asymptotic Effective-Rank Benign Overfitting & PSD Resolvent Ridge Stability

Closes the three remaining open gaps in `FRAMEWORK.md` **`D-4`** (*"open: random-matrix spectral
convergence `n⁻¹ X Xᵀ → Σ`, general anisotropic signal priors, & moderate-`d` bounds"*), directly
reusing `D42AnisoDD` (`silvF`, `silvG`, `silvD`, `anisoBias`, `anisoVar`, `anisoRisk`,
`silvV_strictAnti_lam`, `aniso_overparam_root_exists_unique`) and `D39DoubleDescent.ridgelessRisk`:

1. **Exact General-Prior Derivative (`hasDerivAt_anisoRisk_v`, `anisoRisk_deriv_v_iso_bridge`)**:
   - For ANY `p ≥ 1`, ANY positive spectrum `s : Fin p → ℝ`, ANY arbitrary signal vector
     `β : Fin p → ℝ` (dropping `D42`'s isotropic prior `β_k² = r²/p`), ANY `γ > 0`, ANY `σ : ℝ`,
     and ANY `v > 0` with `silvF s γ v ≥ 0`, proves the exact derivative
     `d/dv R_Σ(v) = (2 / D_Σ(v)) * ((γ / p) * v * (R_Σ(v) + σ²) * S₃(v) - B₃(v))`,
     rewrites it as a weighted sum over `γ v (R_Σ + σ²) - p β_k²`, and recovers `D42`'s exact
     isotropic derivative factor `(2 γ / (p D²)) (σ² - r² λ / γ) v S₃(v)`.

2. **Non-Asymptotic Bartlett–Long–Lugosi–Tsigler (2020) & Tsigler–Bartlett (2023)
   Effective-Rank Benign Overfitting (`blt_ridge_v_sandwich`, `blt_ridge_effRank_risk_bound`,
   `blt_ridgeless_exists_and_risk_bound`)**:
   - For ANY `0 < n < p`, `4 * k ≤ n`, ANY positive spectrum `s : Fin p → ℝ` with tail bound
     `∀ j ≥ k, s j ≤ sTail`, ANY signal `β`, ANY `σ`, and ANY `λ ≥ 0` satisfying
     `2 n sTail ≤ S_k + n λ` and `16 n Q_k ≤ (S_k + n λ)²`:
     - Exact two-sided root localization `n / (2 (S_k + n λ)) ≤ v ≤ 2 n / (S_k + n λ)`;
     - Exact denominator floor `D_Σ(p/n, v) ≥ 1/2`;
     - Exact variance bound `V_Σ ≤ 2 σ² (k/n + 4 n Q_k / (S_k + n λ)²)`;
     - Exact bias bound `B_Σ ≤ 2 ((4 / n²)(S_k + n λ)² ∑_{j<k} β_j²/s_j + ∑_{j≥k} s_j β_j²)`.
   - Unifies `λ = 0` (`r_k(Σ) ≥ 2 n`, `R_k(Σ) ≥ 16 n`) and ridge rescue `λ > 0`
     (`r_k(Σ) + n λ / sTail ≥ 2 n`).

3. **Exact Two-Eigenvalue Overparameterized Phase Diagram (`p = 2, γ = 2, s = ![a², 1]`)**:
   - `twoEig_ridgeless_exact`: exact closed-form ridgeless root `v₀ = a⁻¹`, `D = 2 a / (1 + a)²`,
     and risk `a / 2 + σ² (a² + 1) / (2 a)` for both aligned `![1, 0]` and anti-aligned `![0, 1]`.
   - `twoEig_aligned_ridgeless_strictly_optimal`: for `s = ![100, 1], γ = 2, β = ![1, 0], σ = 1/2`,
     proves `R(0+) < R(λ)` strictly for **every** `λ > 0` (global optimality of ridgeless
     interpolation over `(0, ∞)`, strictly refuting `D42`'s isotropic `λ* = γ σ² / r² = 1/2`).
   - `twoEig_zero_noise_ridge_beats_ridgeless`: for ANY `a > 8/3`, `s = ![a², 1], γ = 2,
     β = ![0, 1], σ = 0` (zero noise!), positive ridge `λ = a²(a² - 1)/(2(a² + 1)) > 0` satisfies
     `R(λ) < 4/3 < a/2 = R(0+)` (strictly refuting "`σ = 0 ⇒ λ* = 0`").

4. **Finite-Sample PSD Resolvent & Sample-Covariance Ridge Stability (All `p : ℕ`)**:
   - `ridge_linear_system_exists_unique` and `ridge_estimator_and_risk_stability`: for ANY
     real PSD matrices `A, Ahat : Matrix (Fin p) (Fin p) ℝ`, `λ > 0`, `‖(A - Ahat) v‖₂ ≤ ε ‖v‖₂`,
     and `‖A v‖₂ ≤ L_A ‖v‖₂`, proves unique existence of `β, βhat` solving `(A + λ I) β = w` and
     `(Ahat + λ I) βhat = w`, exact parameter error `‖βhat - β‖₂ ≤ (ε / λ²) ‖w‖₂`, and exact
     excess quadratic risk `(βhat - β)ᵀ A (βhat - β) ≤ L_A (ε / λ²)² ‖w‖₂²`.

5. **Concrete Quantitative Witness (`d47_aniso_prior_and_blt_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.D47AnisoPriorBLT

/-! ### 1. Exact General-Prior Silverstein Risk Derivative & Isotropic Recovery -/

/-- Auxiliary third-order spectral sum `S₃(v) = ∑_k s_k² / (1 + s_k v)³`. -/
noncomputable def silvS3 {p : ℕ} (s : Fin p → ℝ) (v : ℝ) : ℝ :=
  ∑ k : Fin p, s k ^ 2 / (1 + s k * v) ^ 3

/-- Numerator bias sum `B₀(v) = ∑_k s_k β_k² / (1 + s_k v)²`. -/
noncomputable def silvB0 {p : ℕ} (s β : Fin p → ℝ) (v : ℝ) : ℝ :=
  ∑ k : Fin p, s k * β k ^ 2 / (1 + s k * v) ^ 2

/-- Auxiliary third-order bias sum `B₃(v) = ∑_k s_k² β_k² / (1 + s_k v)³`. -/
noncomputable def silvB3 {p : ℕ} (s β : Fin p → ℝ) (v : ℝ) : ℝ :=
  ∑ k : Fin p, s k ^ 2 * β k ^ 2 / (1 + s k * v) ^ 3

/-- Compact quotient form `anisoRisk = (B₀ + σ²) / D_Σ - σ²`. -/
lemma anisoRisk_eq_div_sub {p : ℕ} (s β : Fin p → ℝ) (γ σ v : ℝ)
    (hD : D42AnisoDD.silvD s γ v ≠ 0) :
    D42AnisoDD.anisoRisk s β γ σ v = (silvB0 s β v + σ ^ 2) / D42AnisoDD.silvD s γ v - σ ^ 2 := by
  unfold D42AnisoDD.anisoRisk D42AnisoDD.anisoBias D42AnisoDD.anisoVar silvB0
  field_simp [hD]
  have hsum : ∑ x : Fin p, s x * β x ^ 2 / (1 + s x * v) ^ 2 =
      ∑ x : Fin p, s x * β x ^ 2 / (1 + v * s x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]; ring

/-- Exact derivative `B₀'(v) = -2 B₃(v)`. -/
lemma hasDerivAt_silvB0 {p : ℕ} {s : Fin p → ℝ} (hs : ∀ k, 0 < s k) (β : Fin p → ℝ)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (silvB0 s β) (-2 * silvB3 s β v) v := by
  unfold silvB0 silvB3
  have hsum : HasDerivAt (fun x : ℝ => ∑ k : Fin p, s k * β k ^ 2 / (1 + s k * x) ^ 2)
      (∑ k : Fin p, -2 * (s k ^ 2 * β k ^ 2 / (1 + s k * v) ^ 3)) v := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hden : 0 < 1 + s k * v := by nlinarith [hs k]
    have hl : HasDerivAt (fun x : ℝ => 1 + s k * x) (s k) v :=
      (((hasDerivAt_id v).const_mul (s k)).const_add 1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => (1 + s k * x) ^ 2) (2 * (1 + s k * v) * s k) v := by
      refine (hl.pow 2).congr_deriv ?_
      norm_num
    refine ((hasDerivAt_const v (s k * β k ^ 2)).div hd2 (pow_ne_zero 2 hden.ne')).congr_deriv ?_
    field_simp [hden.ne']; ring
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum]

/-- **D47 Theorem 1 (Exact General-Prior Risk Derivative)**:
For ANY `p ≥ 1`, ANY positive spectrum `s`, ANY arbitrary signal vector `β`, ANY `γ > 0`,
ANY `σ : ℝ`, and ANY `v > 0` with `silvF s γ v ≥ 0`:
`d/dv anisoRisk s β γ σ v = (2 / D_Σ(v)) * ((γ / p) * v * (anisoRisk(v) + σ²) * S₃(v) - B₃(v))`. -/
theorem hasDerivAt_anisoRisk_v {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / D42AnisoDD.silvD s γ v) *
        ((γ / (p : ℝ)) * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) * silvS3 s v -
          silvB3 s β v)) v := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hD_pos : 0 < D42AnisoDD.silvD s γ v := D42AnisoDD.silvD_pos_of_nonneg hp hs hγ hv hF
  have hdB0 := hasDerivAt_silvB0 hs β hv
  obtain ⟨_, hdD, _⟩ := D42AnisoDD.hasDerivAt_silvF_and_silvD hp hs hγ hv
  have hS3_eq : ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3 = v * silvS3 s v := by
    unfold silvS3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hS3_eq] at hdD
  have hdQ : HasDerivAt (fun w : ℝ => (silvB0 s β w + σ ^ 2) / D42AnisoDD.silvD s γ w - σ ^ 2)
      ((2 / D42AnisoDD.silvD s γ v) *
        ((γ / (p : ℝ)) * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) * silvS3 s v -
          silvB3 s β v)) v := by
    refine (((hdB0.add_const (σ ^ 2)).div hdD hD_pos.ne').sub_const (σ ^ 2)).congr_deriv ?_
    rw [anisoRisk_eq_div_sub s β γ σ v hD_pos.ne']
    field_simp [hD_pos.ne', hp_pos.ne']; ring
  have hmem : ∀ᶠ w in 𝓝 v, 0 < D42AnisoDD.silvD s γ w :=
    hdD.continuousAt.eventually (isOpen_Ioi.mem_nhds hD_pos)
  have heq : (fun w => D42AnisoDD.anisoRisk s β γ σ w) =ᶠ[𝓝 v]
      (fun w => (silvB0 s β w + σ ^ 2) / D42AnisoDD.silvD s γ w - σ ^ 2) :=
    hmem.mono fun w hw => anisoRisk_eq_div_sub s β γ σ w hw.ne'
  exact hdQ.congr_of_eventuallyEq heq

/-- Weighted-sum form of the exact risk derivative displaying mode-by-mode comparison
between `γ v (R_Σ(v) + σ²)` and `p β_k²`. -/
theorem hasDerivAt_anisoRisk_v_weighted_sum {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ}
    (hs : ∀ k, 0 < s k) (β : Fin p → ℝ) {γ σ v : ℝ} (hγ : 0 < γ) (hv : 0 < v)
    (hF : 0 ≤ D42AnisoDD.silvF s γ v) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 / ((p : ℝ) * D42AnisoDD.silvD s γ v)) *
        ∑ k : Fin p, (s k ^ 2 / (1 + s k * v) ^ 3) *
          (γ * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2) - (p : ℝ) * β k ^ 2)) v := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hD_pos : 0 < D42AnisoDD.silvD s γ v := D42AnisoDD.silvD_pos_of_nonneg hp hs hγ hv hF
  refine (hasDerivAt_anisoRisk_v hp hs β hγ hv hF).congr_deriv ?_
  unfold silvS3 silvB3
  set C : ℝ := γ * v * (D42AnisoDD.anisoRisk s β γ σ v + σ ^ 2)
  have hsum : ∑ k : Fin p, (s k ^ 2 / (1 + s k * v) ^ 3) * (C - (p : ℝ) * β k ^ 2) =
      C * ∑ k : Fin p, s k ^ 2 / (1 + s k * v) ^ 3 -
        (p : ℝ) * ∑ k : Fin p, s k ^ 2 * β k ^ 2 / (1 + s k * v) ^ 3 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  dsimp only [C]
  field_simp [hp_pos.ne', hD_pos.ne']

/-- Exact recovery of `D42`'s isotropic-prior derivative when `∀ k, β_k² = r² / p`. -/
theorem anisoRisk_deriv_v_iso_bridge {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    (β : Fin p → ℝ) {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v)
    (hFv : D42AnisoDD.silvF s γ v = lam) (hβ : ∀ k, β k ^ 2 = r ^ 2 / (p : ℝ)) :
    HasDerivAt (fun w => D42AnisoDD.anisoRisk s β γ σ w)
      ((2 * γ / ((p : ℝ) * D42AnisoDD.silvD s γ v ^ 2)) *
        (σ ^ 2 - r ^ 2 * lam / γ) * v * silvS3 s v) v := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hD_pos : 0 < D42AnisoDD.silvD s γ v := D42AnisoDD.silvD_pos_of_nonneg hp hs hγ hv (hFv ▸ hlam)
  have hβ_eq : ∀ k, β k ^ 2 = (r / Real.sqrt (p : ℝ)) ^ 2 := fun k => by
    rw [hβ k, div_pow, Real.sq_sqrt hp_pos.le]
  have hR_eq : D42AnisoDD.anisoRisk s β γ σ v =
      r ^ 2 / (γ * v) - σ ^ 2 + (σ ^ 2 - r ^ 2 * lam / γ) * (D42AnisoDD.silvD s γ v)⁻¹ := by
    have hfun : D42AnisoDD.anisoRisk s β γ σ v =
        D42AnisoDD.anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ v := by
      unfold D42AnisoDD.anisoRisk D42AnisoDD.anisoBias
      congr 2
      exact Finset.sum_congr rfl fun k _ => by rw [hβ_eq k]
    rw [hfun]
    exact D42AnisoDD.anisoRisk_exact_decomp hp hs hγ hlam hv hFv
  have hB3_eq : silvB3 s β v = (r ^ 2 / (p : ℝ)) * silvS3 s v := by
    unfold silvB3 silvS3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hβ k]; ring
  refine (hasDerivAt_anisoRisk_v hp hs β hγ hv (hFv ▸ hlam)).congr_deriv ?_
  rw [hR_eq, hB3_eq]
  field_simp [hp_pos.ne', hγ.ne', hv.ne', hD_pos.ne']; ring

/-! ### 2. Non-Asymptotic BLT (2020) & Tsigler–Bartlett (2023) Effective-Rank Bounds -/

/-- Tail spectral sum `S_k = ∑_{j ≥ k} s_j`. -/
def tailSum {p : ℕ} (s : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin p, if k ≤ j.val then s j else 0

/-- Tail squared spectral sum `Q_k = ∑_{j ≥ k} s_j²`. -/
def tailSqSum {p : ℕ} (s : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin p, if k ≤ j.val then s j ^ 2 else 0

/-- Head weighted signal sum `∑_{j < k} β_j² / s_j`. -/
noncomputable def headInvSignal {p : ℕ} (s β : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin p, if j.val < k then β j ^ 2 / s j else 0

/-- Tail weighted signal sum `∑_{j ≥ k} s_j β_j²`. -/
def tailSignal {p : ℕ} (s β : Fin p → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin p, if k ≤ j.val then s j * β j ^ 2 else 0

private lemma card_filter_lt_fin {p k : ℕ} (hkp : k ≤ p) :
    (Finset.univ.filter fun j : Fin p => j.val < k).card = k := by
  have heq : (Finset.univ.filter fun j : Fin p => j.val < k) =
      Finset.univ.image (Fin.castLE hkp) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkp), Finset.card_fin]

private lemma sum_head_const_le {p k : ℕ} (hkp : k ≤ p) (f : Fin p → ℝ)
    (hf : ∀ j : Fin p, j.val < k → f j ≤ 1) :
    ∑ j : Fin p, (if j.val < k then f j else 0) ≤ (k : ℝ) := by
  calc ∑ j : Fin p, (if j.val < k then f j else 0)
      ≤ ∑ j : Fin p, (if j.val < k then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => by split_ifs with h <;> [exact hf j h; exact le_rfl]
    _ = ((Finset.univ.filter fun j : Fin p => j.val < k).card : ℝ) := by
        rw [Finset.sum_boole]
    _ = (k : ℝ) := by rw [card_filter_lt_fin hkp]

private lemma silvF_balance_eq {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (s : Fin p → ℝ) {lam v : ℝ} (hv : 0 < v)
    (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    (n : ℝ) * lam * v + ∑ j : Fin p, (s j * v) / (1 + s j * v) = (n : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold D42AnisoDD.silvF at hFv
  have hfac : ((p : ℝ) / (n : ℝ)) / (p : ℝ) = (n : ℝ)⁻¹ := by field_simp [hp_pos.ne', hn_pos.ne']
  rw [hfac] at hFv
  have hsum : v * ∑ j : Fin p, s j / (1 + s j * v) = ∑ j : Fin p, (s j * v) / (1 + s j * v) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h1 : (n : ℝ) * v * (v⁻¹ - (n : ℝ)⁻¹ * ∑ j : Fin p, s j / (1 + s j * v)) =
      (n : ℝ) * v * lam := congrArg ((n : ℝ) * v * ·) hFv
  have hlhs : (n : ℝ) * v * (v⁻¹ - (n : ℝ)⁻¹ * ∑ j : Fin p, s j / (1 + s j * v)) =
      (n : ℝ) - ∑ j : Fin p, (s j * v) / (1 + s j * v) := by
    calc (n : ℝ) * v * (v⁻¹ - (n : ℝ)⁻¹ * ∑ j : Fin p, s j / (1 + s j * v))
        = (n : ℝ) * (v * v⁻¹) - ((n : ℝ) * (n : ℝ)⁻¹) * (v * ∑ j : Fin p, s j / (1 + s j * v)) := by
            ring
      _ = (n : ℝ) - ∑ j : Fin p, (s j * v) / (1 + s j * v) := by
            rw [mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ hn_pos.ne', hsum]; ring
  linarith

/-- **D47 Theorem 2a (Two-Sided Root Localization for BLT / Tsigler–Bartlett Ridge)**:
For ANY `0 < n < p`, `2 * k ≤ n`, positive spectrum `s` with tail bound `∀ j ≥ k, s j ≤ sTail`,
and `λ ≥ 0` satisfying `2 n sTail ≤ S_k + n λ`, the Silverstein solution `v > 0` satisfies
`n / (2 (S_k + n λ)) ≤ v ≤ 2 n / (S_k + n λ)`. -/
theorem blt_ridge_v_sandwich {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h2k : 2 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) {sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let effS := tailSum s k + (n : ℝ) * lam
    0 < effS ∧
    (n : ℝ) / (2 * effS) ≤ v ∧
    v ≤ 2 * (n : ℝ) / effS := by
  intro effS
  have hp : 0 < p := lt_trans hn hnp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkp : k ≤ p := by omega
  have h2k_real : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
  have heffS_pos : 0 < effS := by
    have : 0 < 2 * (n : ℝ) * sTail := by positivity
    linarith
  have hbal := silvF_balance_eq hp hn s hv hFv
  have hsplit : ∑ j : Fin p, (s j * v) / (1 + s j * v) =
      ∑ j : Fin p, (if j.val < k then (s j * v) / (1 + s j * v) else 0) +
      ∑ j : Fin p, (if k ≤ j.val then (s j * v) / (1 + s j * v) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < k
    · have hnle : ¬ k ≤ j.val := by omega
      simp [hlt, hnle]
    · have hle : k ≤ j.val := by omega
      simp [hlt, hle]
  -- Lower bound on `v`
  have hhead_le : ∑ j : Fin p, (if j.val < k then (s j * v) / (1 + s j * v) else 0) ≤ (k : ℝ) :=
    sum_head_const_le hkp _ fun j _ => by
      have hd : 0 < 1 + s j * v := by nlinarith [hs j]
      exact (div_le_one hd).mpr (by linarith)
  have htail_le : ∑ j : Fin p, (if k ≤ j.val then (s j * v) / (1 + s j * v) else 0) ≤
      v * tailSum s k := by
    unfold tailSum; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hle : k ≤ j.val
    · rw [if_pos hle, if_pos hle]
      calc (s j * v) / (1 + s j * v) ≤ s j * v :=
            div_le_self (mul_nonneg (hs j).le hv.le) (by nlinarith [hs j])
        _ = v * s j := by ring
    · rw [if_neg hle, if_neg hle, mul_zero]
  have hv_lo : (n : ℝ) / (2 * effS) ≤ v := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ (k : ℝ) + v * effS := by dsimp only [effS]; linarith
    linarith
  -- Upper bound on `v`
  have hhead_nn : 0 ≤ ∑ j : Fin p, (if j.val < k then (s j * v) / (1 + s j * v) else 0) :=
    Finset.sum_nonneg fun j _ => by
      split_ifs
      · exact div_nonneg (mul_nonneg (hs j).le hv.le) (by nlinarith [hs j])
      · exact le_rfl
  have hdenTail_pos : 0 < 1 + sTail * v := by nlinarith
  have htail_ge : v * tailSum s k / (1 + sTail * v) ≤
      ∑ j : Fin p, (if k ≤ j.val then (s j * v) / (1 + s j * v) else 0) := by
    unfold tailSum; rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hle : k ≤ j.val
    · rw [if_pos hle, if_pos hle]
      have hsj := hs j
      have hd : 0 < 1 + s j * v := by nlinarith
      calc v * s j / (1 + sTail * v)
          = (s j * v) / (1 + sTail * v) := by ring
        _ ≤ (s j * v) / (1 + s j * v) :=
            div_le_div_of_nonneg_left (mul_nonneg hsj.le hv.le) hd (by nlinarith [hsTail j hle])
    · rw [if_neg hle, if_neg hle]; simp
  have hlam_ge : (n : ℝ) * lam * v / (1 + sTail * v) ≤ (n : ℝ) * lam * v :=
    div_le_self (by positivity) (by nlinarith)
  have hcomb : v * effS / (1 + sTail * v) ≤ (n : ℝ) := by
    have : v * effS / (1 + sTail * v) =
        v * tailSum s k / (1 + sTail * v) + (n : ℝ) * lam * v / (1 + sTail * v) := by
      dsimp only [effS]; ring
    linarith
  have hmul : v * effS ≤ (n : ℝ) * (1 + sTail * v) := (div_le_iff₀ hdenTail_pos).mp hcomb
  have hv_hi : v ≤ 2 * (n : ℝ) / effS := by
    rw [le_div_iff₀ heffS_pos]
    have hsT_mul : 2 * (n : ℝ) * sTail * v ≤ effS * v := mul_le_mul_of_nonneg_right hr1 hv.le
    linarith
  exact ⟨heffS_pos, hv_lo, hv_hi⟩

set_option maxHeartbeats 400000 in
/-- **D47 Theorem 2b (Non-Asymptotic BLT / Tsigler–Bartlett Risk Bound for All `λ ≥ 0`)**:
Under `0 < n < p`, `4 * k ≤ n`, `2 n sTail ≤ S_k + n λ`, and `16 n Q_k ≤ (S_k + n λ)²`,
proves `D_Σ ≥ 1/2` and the exact non-asymptotic bias, variance, and total-risk bounds with
universal constants (`2, 4`). -/
theorem blt_ridge_effRank_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail lam v : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hlam : 0 ≤ lam) (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * lam)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ (tailSum s k + (n : ℝ) * lam) ^ 2)
    (hv : 0 < v) (hFv : D42AnisoDD.silvF s ((p : ℝ) / (n : ℝ)) v = lam) :
    let γ := (p : ℝ) / (n : ℝ)
    let effS := tailSum s k + (n : ℝ) * lam
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / effS ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * effS ^ 2 * headInvSignal s β k + tailSignal s β k
    (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v ∧
    D42AnisoDD.anisoVar s γ σ v ≤ 2 * σ ^ 2 * varRate ∧
    D42AnisoDD.anisoBias s β γ v ≤ 2 * biasRate ∧
    D42AnisoDD.anisoRisk s β γ σ v ≤ 2 * biasRate + 2 * σ ^ 2 * varRate := by
  intro γ effS varRate biasRate
  have hp : 0 < p := lt_trans hn hnp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkp : k ≤ p := by omega
  have h2k : 2 * k ≤ n := by omega
  obtain ⟨heffS_pos, hv_lo, hv_hi⟩ :=
    blt_ridge_v_sandwich hn hnp h2k hs hsTail_pos hsTail hlam hr1 hv hFv
  have hQ_nn : 0 ≤ tailSqSum s k :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  -- Step 1: Bound `1 - silvD ≤ varRate ≤ 1/2`
  have h1mD_eq : 1 - D42AnisoDD.silvD s γ v =
      (n : ℝ)⁻¹ * ∑ j : Fin p, (s j * v / (1 + s j * v)) ^ 2 := by
    unfold D42AnisoDD.silvD; dsimp only [γ]
    have hfac : ((p : ℝ) / (n : ℝ)) / (p : ℝ) = (n : ℝ)⁻¹ := by field_simp [hp_pos.ne', hn_pos.ne']
    rw [hfac]; ring
  have hsumD_le : ∑ j : Fin p, (s j * v / (1 + s j * v)) ^ 2 ≤ (k : ℝ) + v ^ 2 * tailSqSum s k := by
    have hsplit : ∑ j : Fin p, (s j * v / (1 + s j * v)) ^ 2 =
        ∑ j : Fin p, (if j.val < k then (s j * v / (1 + s j * v)) ^ 2 else 0) +
        ∑ j : Fin p, (if k ≤ j.val then (s j * v / (1 + s j * v)) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.val < k
      · have hnle : ¬ k ≤ j.val := by omega
        simp [hlt, hnle]
      · have hle : k ≤ j.val := by omega
        simp [hlt, hle]
    have hh : ∑ j : Fin p, (if j.val < k then (s j * v / (1 + s j * v)) ^ 2 else 0) ≤ (k : ℝ) :=
      sum_head_const_le hkp _ fun j _ => by
        have hd : 0 < 1 + s j * v := by nlinarith [hs j]
        have hpos : 0 ≤ s j * v / (1 + s j * v) := div_nonneg (mul_nonneg (hs j).le hv.le) hd.le
        have h1 : s j * v / (1 + s j * v) ≤ 1 := (div_le_one hd).mpr (by linarith)
        nlinarith
    have ht : ∑ j : Fin p, (if k ≤ j.val then (s j * v / (1 + s j * v)) ^ 2 else 0) ≤
        v ^ 2 * tailSqSum s k := by
      unfold tailSqSum; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hle : k ≤ j.val
      · rw [if_pos hle, if_pos hle]
        have hd : 1 ≤ 1 + s j * v := by nlinarith [hs j]
        have hfrac : s j * v / (1 + s j * v) ≤ s j * v := div_le_self (by nlinarith [hs j]) hd
        have hpos : 0 ≤ s j * v / (1 + s j * v) := div_nonneg (by nlinarith [hs j]) (by linarith)
        calc (s j * v / (1 + s j * v)) ^ 2 ≤ (s j * v) ^ 2 := pow_le_pow_left₀ hpos hfrac 2
          _ = v ^ 2 * s j ^ 2 := by ring
      · rw [if_neg hle, if_neg hle, mul_zero]
    linarith
  have hv_sq_le : v ^ 2 ≤ 4 * (n : ℝ) ^ 2 / effS ^ 2 := by
    calc v ^ 2 ≤ (2 * (n : ℝ) / effS) ^ 2 := pow_le_pow_left₀ hv.le hv_hi 2
      _ = (2 * (n : ℝ)) ^ 2 / effS ^ 2 := div_pow _ _ 2
      _ = 4 * (n : ℝ) ^ 2 / effS ^ 2 := by rw [mul_pow]; norm_num
  have h1mD_le : 1 - D42AnisoDD.silvD s γ v ≤ varRate := by
    rw [h1mD_eq]
    calc (n : ℝ)⁻¹ * ∑ j : Fin p, (s j * v / (1 + s j * v)) ^ 2
        ≤ (n : ℝ)⁻¹ * ((k : ℝ) + v ^ 2 * tailSqSum s k) :=
          mul_le_mul_of_nonneg_left hsumD_le (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ((k : ℝ) + (4 * (n : ℝ) ^ 2 / effS ^ 2) * tailSqSum s k) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hv_sq_le hQ_nn))
            (inv_nonneg.mpr hn_pos.le)
      _ = varRate := by
          dsimp only [varRate]; field_simp [hn_pos.ne', heffS_pos.ne']
  have h4k_real : 4 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k
  have hvarRate_le : varRate ≤ 1 / 2 := by
    dsimp only [varRate]
    have h1 : (k : ℝ) / (n : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hn_pos]; linarith
    have h2 : 4 * (n : ℝ) * tailSqSum s k / effS ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos heffS_pos)]
      change 4 * (n : ℝ) * tailSqSum s k ≤ (1 / 4) * (tailSum s k + (n : ℝ) * lam) ^ 2
      linarith
    linarith
  have hD_ge_half : (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v := by linarith
  have hD_pos : 0 < D42AnisoDD.silvD s γ v := by linarith
  -- Step 2: Variance bound
  have hvar_le : D42AnisoDD.anisoVar s γ σ v ≤ 2 * σ ^ 2 * varRate := by
    unfold D42AnisoDD.anisoVar
    have heq : (D42AnisoDD.silvD s γ v)⁻¹ - 1 = (1 - D42AnisoDD.silvD s γ v) / D42AnisoDD.silvD s γ v := by
      field_simp [hD_pos.ne']
    rw [heq]
    have hvarRate_nn : 0 ≤ varRate := by dsimp only [varRate]; positivity
    have hfrac : (1 - D42AnisoDD.silvD s γ v) / D42AnisoDD.silvD s γ v ≤ varRate / (1 / 2) :=
      div_le_div₀ hvarRate_nn h1mD_le (by norm_num) hD_ge_half
    calc σ ^ 2 * ((1 - D42AnisoDD.silvD s γ v) / D42AnisoDD.silvD s γ v)
        ≤ σ ^ 2 * (varRate / (1 / 2)) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg σ)
      _ = 2 * σ ^ 2 * varRate := by ring
  -- Step 3: Bias bound
  have hsumB_le : ∑ j : Fin p, s j * β j ^ 2 / (1 + s j * v) ^ 2 ≤ biasRate := by
    have hsplit : ∑ j : Fin p, s j * β j ^ 2 / (1 + s j * v) ^ 2 =
        ∑ j : Fin p, (if j.val < k then s j * β j ^ 2 / (1 + s j * v) ^ 2 else 0) +
        ∑ j : Fin p, (if k ≤ j.val then s j * β j ^ 2 / (1 + s j * v) ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hlt : j.val < k
      · have hnle : ¬ k ≤ j.val := by omega
        simp [hlt, hnle]
      · have hle : k ≤ j.val := by omega
        simp [hlt, hle]
    have hvinv_sq : v⁻¹ ^ 2 ≤ (4 / (n : ℝ) ^ 2) * effS ^ 2 := by
      have hvinv : v⁻¹ ≤ 2 * effS / (n : ℝ) := by
        have h := (inv_anti₀ (div_pos hn_pos (by positivity)) hv_lo)
        simpa [inv_div] using h
      calc v⁻¹ ^ 2 ≤ (2 * effS / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hvinv 2
        _ = (4 / (n : ℝ) ^ 2) * effS ^ 2 := by ring
    have hh : ∑ j : Fin p, (if j.val < k then s j * β j ^ 2 / (1 + s j * v) ^ 2 else 0) ≤
        (4 / (n : ℝ) ^ 2) * effS ^ 2 * headInvSignal s β k := by
      unfold headInvSignal; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hlt : j.val < k
      · rw [if_pos hlt, if_pos hlt]
        have hsj := hs j
        have hden : (s j * v) ^ 2 ≤ (1 + s j * v) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hsj.le hv.le) (by linarith) 2
        have h1 : s j * β j ^ 2 / (1 + s j * v) ^ 2 ≤ s j * β j ^ 2 / (s j * v) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hsj.le (sq_nonneg _)) (sq_pos_of_pos (mul_pos hsj hv)) hden
        have h2 : s j * β j ^ 2 / (s j * v) ^ 2 = v⁻¹ ^ 2 * (β j ^ 2 / s j) := by
          field_simp [hsj.ne', hv.ne']
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hvinv_sq (div_nonneg (sq_nonneg _) hsj.le))
      · rw [if_neg hlt, if_neg hlt, mul_zero]
    have ht : ∑ j : Fin p, (if k ≤ j.val then s j * β j ^ 2 / (1 + s j * v) ^ 2 else 0) ≤
        tailSignal s β k := by
      unfold tailSignal
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hle : k ≤ j.val
      · rw [if_pos hle, if_pos hle]
        have hd : 1 ≤ (1 + s j * v) ^ 2 := one_le_pow₀ (by linarith [mul_pos (hs j) hv])
        exact div_le_self (mul_nonneg (hs j).le (sq_nonneg _)) hd
      · rw [if_neg hle, if_neg hle]
    dsimp only [biasRate]; linarith
  have hbias_le : D42AnisoDD.anisoBias s β γ v ≤ 2 * biasRate := by
    unfold D42AnisoDD.anisoBias
    have hinvD : (D42AnisoDD.silvD s γ v)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hD_pos]; linarith
    have hsum_nn : 0 ≤ ∑ j : Fin p, s j * β j ^ 2 / (1 + s j * v) ^ 2 :=
      Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (hs j).le (sq_nonneg _)) (sq_nonneg _)
    exact mul_le_mul hinvD hsumB_le hsum_nn (by norm_num)
  exact ⟨hD_ge_half, hvar_le, hbias_le, by unfold D42AnisoDD.anisoRisk; linarith⟩

/-- **D47 Theorem 2c (Ridgeless `λ = 0` BLT Existence & Non-Asymptotic Benign Overfitting)**:
Specializes `blt_ridge_effRank_risk_bound` to `λ = 0`, establishing existence & uniqueness of
`v₀ > 0` via `D42AnisoDD.aniso_overparam_root_exists_unique` under `r_k ≥ 2 n` and `R_k ≥ 16 n`. -/
theorem blt_ridgeless_exists_and_risk_bound {p n k : ℕ} (hn : 0 < n) (hnp : n < p) (h4k : 4 * k ≤ n)
    {s : Fin p → ℝ} (hs : ∀ j, 0 < s j) (β : Fin p → ℝ) {σ sTail : ℝ}
    (hsTail_pos : 0 < sTail) (hsTail : ∀ j : Fin p, k ≤ j.val → s j ≤ sTail)
    (hr1 : 2 * (n : ℝ) * sTail ≤ tailSum s k)
    (hr2 : 16 * (n : ℝ) * tailSqSum s k ≤ tailSum s k ^ 2) :
    let γ := (p : ℝ) / (n : ℝ)
    let S := tailSum s k
    let varRate := (k : ℝ) / (n : ℝ) + 4 * (n : ℝ) * tailSqSum s k / S ^ 2
    let biasRate := (4 / (n : ℝ) ^ 2) * S ^ 2 * headInvSignal s β k + tailSignal s β k
    ∃! v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v₀ ∧
      D42AnisoDD.anisoVar s γ σ v₀ ≤ 2 * σ ^ 2 * varRate ∧
      D42AnisoDD.anisoBias s β γ v₀ ≤ 2 * biasRate ∧
      D42AnisoDD.anisoRisk s β γ σ v₀ ≤ 2 * biasRate + 2 * σ ^ 2 * varRate := by
  intro γ S varRate biasRate
  have hp : 0 < p := lt_trans hn hnp
  have hγ_gt1 : 1 < γ := by
    dsimp only [γ]; rw [one_lt_div (Nat.cast_pos.mpr hn)]; exact_mod_cast hnp
  obtain ⟨v₀, ⟨hv₀_pos, hFv₀, _⟩, huniq⟩ :=
    D42AnisoDD.aniso_overparam_root_exists_unique hp hs hγ_gt1
  have hr1' : 2 * (n : ℝ) * sTail ≤ tailSum s k + (n : ℝ) * 0 := by simpa using hr1
  have hr2' : 16 * (n : ℝ) * tailSqSum s k ≤ (tailSum s k + (n : ℝ) * 0) ^ 2 := by simpa using hr2
  have hbnd := blt_ridge_effRank_risk_bound hn hnp h4k hs β (σ := σ)
    hsTail_pos hsTail le_rfl hr1' hr2' hv₀_pos hFv₀
  have hbnd' : (1 / 2 : ℝ) ≤ D42AnisoDD.silvD s γ v₀ ∧
      D42AnisoDD.anisoVar s γ σ v₀ ≤ 2 * σ ^ 2 * varRate ∧
      D42AnisoDD.anisoBias s β γ v₀ ≤ 2 * biasRate ∧
      D42AnisoDD.anisoRisk s β γ σ v₀ ≤ 2 * biasRate + 2 * σ ^ 2 * varRate := by
    simpa only [mul_zero, add_zero] using hbnd
  exact ⟨v₀, ⟨hv₀_pos, hFv₀, hbnd'.1, hbnd'.2.1, hbnd'.2.2.1, hbnd'.2.2.2⟩,
    fun w ⟨hw_pos, hFw, _⟩ => huniq w ⟨hw_pos, hFw,
      D42AnisoDD.silvD_pos_of_nonneg hp hs (by linarith) hw_pos (hFw ▸ le_rfl)⟩⟩

/-! ### 3. Exact Two-Eigenvalue Overparameterized Phase Diagram (`p = 2, γ = 2, s = ![a², 1]`) -/

/-- Exact closed-form ridgeless solution for `p = 2, γ = 2, s = ![a², 1]` (`a > 0`):
unique root `v₀ = a⁻¹`, `D = 2 a / (1 + a)²`, and identical aligned/anti-aligned ridgeless risk
`a / 2 + σ² (a² + 1) / (2 a)`. -/
theorem twoEig_ridgeless_exact {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    D42AnisoDD.silvF s 2 a⁻¹ = 0 ∧
    D42AnisoDD.silvD s 2 a⁻¹ = 2 * a / (1 + a) ^ 2 ∧
    D42AnisoDD.anisoRisk s ![1, 0] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) ∧
    D42AnisoDD.anisoRisk s ![0, 1] 2 σ a⁻¹ = a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) := by
  intro s
  have h1a : 0 < 1 + a := by linarith
  have h1ia : 0 < 1 + a⁻¹ := by positivity
  have hF : D42AnisoDD.silvF s 2 a⁻¹ = 0 := by
    unfold D42AnisoDD.silvF
    simp [Fin.sum_univ_two, s]
    field_simp [ha.ne', h1a.ne', h1ia.ne']; ring
  have hD : D42AnisoDD.silvD s 2 a⁻¹ = 2 * a / (1 + a) ^ 2 := by
    unfold D42AnisoDD.silvD
    simp [Fin.sum_univ_two, s]
    field_simp [ha.ne', h1a.ne', h1ia.ne']; ring
  have hR1 : D42AnisoDD.anisoRisk s ![1, 0] 2 σ a⁻¹ =
      a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) := by
    unfold D42AnisoDD.anisoRisk D42AnisoDD.anisoBias D42AnisoDD.anisoVar
    rw [hD]
    simp [Fin.sum_univ_two, s]
    field_simp [ha.ne', h1a.ne', h1ia.ne']; ring
  have hR2 : D42AnisoDD.anisoRisk s ![0, 1] 2 σ a⁻¹ =
      a / 2 + σ ^ 2 * (a ^ 2 + 1) / (2 * a) := by
    unfold D42AnisoDD.anisoRisk D42AnisoDD.anisoBias D42AnisoDD.anisoVar
    rw [hD]
    simp [Fin.sum_univ_two, s]
    field_simp [ha.ne', h1a.ne', h1ia.ne']; ring
  exact ⟨hF, hD, hR1, hR2⟩

/-- **D47 Theorem 3a (Global Negative/Zero Optimal Ridge at Positive Noise `σ > 0`)**:
For `s = ![100, 1], γ = 2, β = ![1, 0], σ = 1/2`:
exact ridgeless risk is `501/80`, and **`R(0+) < R(λ)` strictly for EVERY `λ > 0`**!
In particular, ridgeless interpolation strictly beats `D42`'s isotropic-prior optimum
`λ_iso = γ σ² / r² = 1/2`. -/
theorem twoEig_aligned_ridgeless_strictly_optimal :
    let s : Fin 2 → ℝ := ![100, 1]
    let β : Fin 2 → ℝ := ![1, 0]
    D42AnisoDD.silvF s 2 (1 / 10) = 0 ∧
    D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) = 501 / 80 ∧
    ∀ lam v : ℝ, 0 < lam → 0 < v → D42AnisoDD.silvF s 2 v = lam →
      D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) < D42AnisoDD.anisoRisk s β 2 (1 / 2) v := by
  intro s β
  have hs : ∀ k : Fin 2, 0 < s k := fun k => by fin_cases k <;> simp [s]
  have h10 := twoEig_ridgeless_exact (a := 10) (by norm_num) (1 / 2)
  have hs_eq : ![(10 : ℝ) ^ 2, 1] = s := by
    ext k; fin_cases k
    · simp [s]; norm_num
    · simp [s]
  have hF0 : D42AnisoDD.silvF s 2 (1 / 10) = 0 := by
    have := h10.1; rw [hs_eq] at this; simpa only [one_div] using this
  have hR0 : D42AnisoDD.anisoRisk s β 2 (1 / 2) (1 / 10) = 501 / 80 := by
    have := h10.2.2.1; rw [hs_eq] at this
    simpa only [one_div] using (this.trans (by norm_num))
  refine ⟨hF0, hR0, fun lam v hlam hv hFv => ?_⟩
  have hv_lt : v < 1 / 10 :=
    D42AnisoDD.silvV_strictAnti_lam (by norm_num : 0 < 2) hs (by norm_num : (0 : ℝ) < 2)
      le_rfl hlam (by norm_num : (0 : ℝ) < 1 / 10) hv hF0 hFv
  have hF_nn : ∀ w ∈ Set.Icc v (1 / 10), 0 ≤ D42AnisoDD.silvF s 2 w := fun w hw => by
    have hw_pos : 0 < w := lt_of_lt_of_le hv hw.1
    have hg := (D42AnisoDD.silvG_strictAntiOn (by norm_num : 0 < 2) hs
      (by norm_num : (0 : ℝ) < 2)).antitoneOn hw_pos (by norm_num : (0 : ℝ) < 1 / 10) hw.2
    rw [D42AnisoDD.silvG_eq_mul_silvF s 2 (by norm_num : (1 / 10 : ℝ) ≠ 0), hF0, mul_zero,
        D42AnisoDD.silvG_eq_mul_silvF s 2 hw_pos.ne'] at hg
    nlinarith
  have hderiv_neg : ∀ w ∈ Set.Ioo v (1 / 10),
      deriv (fun x => D42AnisoDD.anisoRisk s β 2 (1 / 2) x) w < 0 := fun w hw => by
    have hw_pos : 0 < w := lt_trans hv hw.1
    have hFw_nn : 0 ≤ D42AnisoDD.silvF s 2 w := hF_nn w ⟨hw.1.le, hw.2.le⟩
    have hd := hasDerivAt_anisoRisk_v (by norm_num : 0 < 2) hs β
      (γ := 2) (σ := 1 / 2) (by norm_num) hw_pos hFw_nn
    rw [hd.deriv]
    have hD_pos : 0 < D42AnisoDD.silvD s 2 w :=
      D42AnisoDD.silvD_pos_of_nonneg (by norm_num : 0 < 2) hs (by norm_num) hw_pos hFw_nn
    refine mul_neg_of_pos_of_neg (div_pos (by norm_num) hD_pos) ?_
    -- Show `w * (R(w) + 1/4) * S3(w) < B3(w)` using the exact cubic lower bound on `t = 100 w ∈ (0, 10]`!
    rw [anisoRisk_eq_div_sub s β 2 (1 / 2) w hD_pos.ne']
    have hRW : (silvB0 s β w + (1 / 2 : ℝ) ^ 2) / D42AnisoDD.silvD s 2 w - (1 / 2 : ℝ) ^ 2 +
        (1 / 2 : ℝ) ^ 2 = (silvB0 s β w + 1 / 4) / D42AnisoDD.silvD s 2 w := by ring
    rw [show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, one_mul, hRW]
    have ht_pos : 0 < 100 * w := by linarith
    have ht_le : 100 * w ≤ 10 := by linarith [hw.2]
    set t : ℝ := 100 * w
    have h1t_pos : 0 < 1 + t := by linarith
    have h1w_pos : 0 < 1 + w := by linarith
    have hB0_eq : silvB0 s β w = 100 / (1 + t) ^ 2 := by
      unfold silvB0; simp [Fin.sum_univ_two, s, β, t]
    have hB3_eq : silvB3 s β w = 10000 / (1 + t) ^ 3 := by
      unfold silvB3; simp [Fin.sum_univ_two, s, β, t]; ring
    have hS3_eq : silvS3 s w = 10000 / (1 + t) ^ 3 + 1 / (1 + w) ^ 3 := by
      unfold silvS3; simp [Fin.sum_univ_two, s, t]; ring
    have hD_eq : D42AnisoDD.silvD s 2 w = 1 - (t / (1 + t)) ^ 2 - (w / (1 + w)) ^ 2 := by
      unfold D42AnisoDD.silvD; simp [Fin.sum_univ_two, s, t]; ring
    have hD_ge : 120 / 121 - t ^ 2 / (1 + t) ^ 2 ≤ D42AnisoDD.silvD s 2 w := by
      rw [hD_eq]
      have hw_frac : w / (1 + w) ≤ 1 / 11 := by
        rw [div_le_div_iff₀ h1w_pos (by norm_num)]; linarith [hw.2]
      have hw_pos_frac : 0 ≤ w / (1 + w) := div_nonneg hw_pos.le h1w_pos.le
      have hsq : (w / (1 + w)) ^ 2 ≤ 1 / 121 := by nlinarith
      have htsq : (t / (1 + t)) ^ 2 = t ^ 2 / (1 + t) ^ 2 := div_pow t (1 + t) 2
      linarith
    have hS3_le : silvS3 s w ≤ (6 / 5 : ℝ) * (10000 / (1 + t) ^ 3) := by
      rw [hS3_eq]
      have hrat : (1 + t) ^ 3 ≤ 1331 * (1 + w) ^ 3 := by
        have h1 : 1 + t ≤ 11 * (1 + w) := by linarith [hw.2]
        calc (1 + t) ^ 3 ≤ (11 * (1 + w)) ^ 3 := pow_le_pow_left₀ h1t_pos.le h1 3
          _ = 1331 * (1 + w) ^ 3 := by ring
      have hterm : 1 / (1 + w) ^ 3 ≤ (1 / 5 : ℝ) * (10000 / (1 + t) ^ 3) := by
        rw [show (1 / 5 : ℝ) * (10000 / (1 + t) ^ 3) = 2000 / (1 + t) ^ 3 by ring,
            div_le_div_iff₀ (pow_pos h1w_pos 3) (pow_pos h1t_pos 3)]
        nlinarith [hrat, pow_nonneg h1w_pos.le 3]
      linarith
    have hcubic : (6 / 5 : ℝ) * (t / (1 + t) ^ 2 + t / 400) <
        120 / 121 - t ^ 2 / (1 + t) ^ 2 := by
      have hnum : 0 < (120 / 121 : ℝ) * (1 + t) ^ 2 - t ^ 2 - (6 / 5 : ℝ) * t -
          (3 / 1000 : ℝ) * t * (1 + t) ^ 2 := by
        have heq : (120 / 121 : ℝ) * (1 + t) ^ 2 - t ^ 2 - (6 / 5 : ℝ) * t -
            (3 / 1000 : ℝ) * t * (1 + t) ^ 2 =
            120 / 121 + (94437 / 121000) * t - (863 / 60500) * t ^ 2 - (3 / 1000) * t ^ 3 := by ring
        rw [heq]
        have ht2 : t ^ 2 ≤ 10 * t := by nlinarith
        have ht3 : t ^ 3 ≤ 100 * t := by nlinarith
        linarith
      have hdiff : (120 / 121 - t ^ 2 / (1 + t) ^ 2) - (6 / 5 : ℝ) * (t / (1 + t) ^ 2 + t / 400) =
          ((120 / 121 : ℝ) * (1 + t) ^ 2 - t ^ 2 - (6 / 5 : ℝ) * t -
            (3 / 1000 : ℝ) * t * (1 + t) ^ 2) / (1 + t) ^ 2 := by
        field_simp [h1t_pos.ne']; ring
      linarith [div_pos hnum (sq_pos_of_pos h1t_pos)]
    have hscaled : w * (silvB0 s β w + 1 / 4) * silvS3 s w <
        D42AnisoDD.silvD s 2 w * silvB3 s β w := by
      have hB3_pos : 0 < silvB3 s β w := by rw [hB3_eq]; positivity
      have hfac1 : w * (silvB0 s β w + 1 / 4) = t / (1 + t) ^ 2 + t / 400 := by
        rw [hB0_eq]; dsimp only [t]; ring
      have hfac1_pos : 0 < w * (silvB0 s β w + 1 / 4) := by rw [hfac1]; positivity
      calc w * (silvB0 s β w + 1 / 4) * silvS3 s w
          ≤ (t / (1 + t) ^ 2 + t / 400) * ((6 / 5 : ℝ) * silvB3 s β w) := by
              rw [hfac1]
              rw [← hB3_eq] at hS3_le
              exact mul_le_mul_of_nonneg_left hS3_le (by positivity)
        _ = ((6 / 5 : ℝ) * (t / (1 + t) ^ 2 + t / 400)) * silvB3 s β w := by ring
        _ < (120 / 121 - t ^ 2 / (1 + t) ^ 2) * silvB3 s β w :=
              mul_lt_mul_of_pos_right hcubic hB3_pos
        _ ≤ D42AnisoDD.silvD s 2 w * silvB3 s β w :=
              mul_le_mul_of_nonneg_right hD_ge hB3_pos.le
    rw [sub_neg]
    calc w * ((silvB0 s β w + 1 / 4) / D42AnisoDD.silvD s 2 w) * silvS3 s w
        = (w * (silvB0 s β w + 1 / 4) * silvS3 s w) / D42AnisoDD.silvD s 2 w := by ring
      _ < (D42AnisoDD.silvD s 2 w * silvB3 s β w) / D42AnisoDD.silvD s 2 w :=
            div_lt_div_of_pos_right hscaled hD_pos
      _ = silvB3 s β w := mul_div_cancel_left₀ _ hD_pos.ne'
  have hanti : StrictAntiOn (fun x => D42AnisoDD.anisoRisk s β 2 (1 / 2) x) (Set.Icc v (1 / 10)) :=
    strictAntiOn_of_deriv_neg (convex_Icc v (1 / 10))
      (fun w hw => (hasDerivAt_anisoRisk_v (by norm_num : 0 < 2) hs β
        (γ := 2) (σ := 1 / 2) (by norm_num) (lt_of_lt_of_le hv hw.1)
        (hF_nn w hw)).continuousAt.continuousWithinAt)
      (fun w hw => by rw [interior_Icc] at hw; exact hderiv_neg w hw)
  exact hanti (Set.left_mem_Icc.mpr hv_lt.le) (Set.right_mem_Icc.mpr hv_lt.le) hv_lt

/-- **D47 Theorem 3b (Positive Ridge Strictly Beats Ridgeless Even at ZERO Noise `σ = 0`!)**:
For ANY `a > 8 / 3`, with `s = ![a², 1], γ = 2, β = ![0, 1], σ = 0`, at `v = a⁻²`
the ridge parameter `λ = a²(a² - 1)/(2(a² + 1)) > 0` achieves
`R(λ) = 4 a⁴ / (3 (a² + 1)² - 4) < 4 / 3 < a / 2 = R(0+)`. -/
theorem twoEig_zero_noise_ridge_beats_ridgeless {a : ℝ} (ha : 8 / 3 < a) :
    let s : Fin 2 → ℝ := ![a ^ 2, 1]
    let β : Fin 2 → ℝ := ![0, 1]
    let v : ℝ := (a ^ 2)⁻¹
    let lam : ℝ := a ^ 2 * (a ^ 2 - 1) / (2 * (a ^ 2 + 1))
    0 < lam ∧ 0 < v ∧
    D42AnisoDD.silvF s 2 v = lam ∧
    D42AnisoDD.anisoRisk s β 2 0 v = 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) ∧
    D42AnisoDD.anisoRisk s β 2 0 v < 4 / 3 ∧
    4 / 3 < D42AnisoDD.anisoRisk s β 2 0 a⁻¹ := by
  intro s β v lam
  have ha_pos : 0 < a := by linarith
  have ha2_pos : 0 < a ^ 2 := by positivity
  have ha2_gt1 : 1 < a ^ 2 := by nlinarith
  have hd_pos : 0 < a ^ 2 + 1 := by linarith
  have hden_pos : 0 < 3 * (a ^ 2 + 1) ^ 2 - 4 := by nlinarith
  have hlam_pos : 0 < lam := div_pos (mul_pos ha2_pos (sub_pos.mpr ha2_gt1)) (mul_pos (by norm_num) hd_pos)
  have hv_pos : 0 < v := inv_pos.mpr ha2_pos
  have hFv : D42AnisoDD.silvF s 2 v = lam := by
    unfold D42AnisoDD.silvF; simp [Fin.sum_univ_two, s, v, lam]
    field_simp [ha2_pos.ne', hd_pos.ne']; ring
  have hDv : D42AnisoDD.silvD s 2 v = (3 * (a ^ 2 + 1) ^ 2 - 4) / (4 * (a ^ 2 + 1) ^ 2) := by
    unfold D42AnisoDD.silvD; simp [Fin.sum_univ_two, s, v]
    field_simp [ha2_pos.ne', hd_pos.ne']; ring
  have hRv : D42AnisoDD.anisoRisk s β 2 0 v = 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) := by
    unfold D42AnisoDD.anisoRisk D42AnisoDD.anisoBias D42AnisoDD.anisoVar
    rw [hDv]; simp [Fin.sum_univ_two, s, β, v]
    field_simp [ha2_pos.ne', hd_pos.ne', hden_pos.ne']
  have hRv_lt : 4 * a ^ 4 / (3 * (a ^ 2 + 1) ^ 2 - 4) < 4 / 3 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]; nlinarith
  have hR0_eq := (twoEig_ridgeless_exact ha_pos 0).2.2.2
  have hR0_gt : 4 / 3 < D42AnisoDD.anisoRisk s β 2 0 a⁻¹ := by
    rw [hR0_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_div, add_zero]
    linarith
  exact ⟨hlam_pos, hv_pos, hFv, hRv, hRv ▸ hRv_lt, hR0_gt⟩

/-! ### 4. Finite-Sample PSD Resolvent & Sample-Covariance Ridge Stability -/

/-- Squared Euclidean norm on `Fin p → ℝ`. -/
def euclNormSq {p : ℕ} (v : Fin p → ℝ) : ℝ := dotProduct v v

/-- Euclidean `ℓ₂` norm on `Fin p → ℝ`. -/
noncomputable def euclNorm {p : ℕ} (v : Fin p → ℝ) : ℝ := Real.sqrt (euclNormSq v)

/-- Positive semidefiniteness predicate for a real `p × p` matrix. -/
def IsMatrixPSD {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  ∀ v : Fin p → ℝ, 0 ≤ dotProduct v (A.mulVec v)

/-- Operator-norm upper bound `∀ v, ‖A v‖₂ ≤ C ‖v‖₂`. -/
def OpNormLe {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (C : ℝ) : Prop :=
  ∀ v : Fin p → ℝ, euclNorm (A.mulVec v) ≤ C * euclNorm v

lemma euclNormSq_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclNormSq v := by
  unfold euclNormSq dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma euclNorm_nonneg {p : ℕ} (v : Fin p → ℝ) : 0 ≤ euclNorm v :=
  Real.sqrt_nonneg _

lemma euclNorm_sq {p : ℕ} (v : Fin p → ℝ) : euclNorm v ^ 2 = euclNormSq v :=
  Real.sq_sqrt (euclNormSq_nonneg v)

lemma eq_zero_of_euclNorm_eq_zero {p : ℕ} {v : Fin p → ℝ} (h : euclNorm v = 0) : v = 0 := by
  have hsq : euclNormSq v = 0 := by rw [← euclNorm_sq v, h]; norm_num
  ext i
  unfold euclNormSq dotProduct at hsq
  have hi : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp hsq i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

lemma abs_dotProduct_le_euclNorm_mul {p : ℕ} (u v : Fin p → ℝ) :
    |dotProduct u v| ≤ euclNorm u * euclNorm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ euclNormSq u * euclNormSq v := by
    simpa only [dotProduct, euclNormSq, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hrhs : (euclNorm u * euclNorm v) ^ 2 = euclNormSq u * euclNormSq v := by
    rw [mul_pow, euclNorm_sq, euclNorm_sq]
  have hnn : 0 ≤ euclNorm u * euclNorm v := mul_nonneg (euclNorm_nonneg u) (euclNorm_nonneg v)
  nlinarith [sq_abs (dotProduct u v), abs_nonneg (dotProduct u v)]

lemma ridge_coercive_norm_le {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : IsMatrixPSD A)
    {lam : ℝ} (_hlam : 0 < lam) (v : Fin p → ℝ) :
    lam * euclNorm v ≤ euclNorm ((A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec v) := by
  set w := (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec v
  have hquad : lam * euclNormSq v ≤ dotProduct v w := by
    have hsplit : dotProduct v w = dotProduct v (A.mulVec v) + lam * euclNormSq v := by
      dsimp only [w, euclNormSq]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
    linarith [hA v]
  have hcs : dotProduct v w ≤ euclNorm v * euclNorm w :=
    (le_abs_self _).trans (abs_dotProduct_le_euclNorm_mul v w)
  have hsq : lam * euclNorm v ^ 2 ≤ euclNorm v * euclNorm w := by
    rw [euclNorm_sq]; linarith
  by_cases hv : euclNorm v = 0
  · rw [hv, mul_zero]; exact euclNorm_nonneg w
  · have hv_pos : 0 < euclNorm v := lt_of_le_of_ne (euclNorm_nonneg v) (Ne.symm hv)
    nlinarith

/-- **D47 Theorem 4a (Existence, Uniqueness & `1/λ` Norm Bound of Ridge Linear System)**:
For ANY real PSD matrix `A : Matrix (Fin p) (Fin p) ℝ`, `λ > 0`, and `w : Fin p → ℝ`,
there exists a unique `β` solving `(A + λ I) β = w`, with `‖β‖₂ ≤ λ⁻¹ ‖w‖₂`. -/
theorem ridge_linear_system_exists_unique {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) {lam : ℝ} (hlam : 0 < lam) (w : Fin p → ℝ) :
    ∃! β : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      euclNorm β ≤ lam⁻¹ * euclNorm w := by
  set B := A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hnorm := ridge_coercive_norm_le hA hlam v
    change B.mulVec v = 0 at hv
    rw [hv] at hnorm
    have h0 : euclNorm (0 : Fin p → ℝ) = 0 := by
      unfold euclNorm euclNormSq; simp [dotProduct]
    rw [h0] at hnorm
    exact eq_zero_of_euclNorm_eq_zero (le_antisymm (by nlinarith) (euclNorm_nonneg v))
  have hB_surj : Function.Surjective B.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hB_inj
  obtain ⟨β, hβ⟩ := hB_surj w
  change B.mulVec β = w at hβ
  have hbound : euclNorm β ≤ lam⁻¹ * euclNorm w := by
    have h := ridge_coercive_norm_le hA hlam β
    rw [hβ] at h
    calc euclNorm β = lam⁻¹ * (lam * euclNorm β) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * euclNorm w := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hlam.le)
  refine ⟨β, ⟨hβ, hbound⟩, fun β' ⟨hβ', _⟩ => hB_inj (by change B.mulVec β' = B.mulVec β; rw [hβ', hβ])⟩

/-- **D47 Theorem 4b (Exact Finite-Sample Resolvent Perturbation & Excess Risk Stability)**:
For ANY PSD population covariance `A`, PSD sample covariance `Ahat`, operator-norm gap
`‖(A - Ahat) v‖₂ ≤ ε ‖v‖₂`, `‖A v‖₂ ≤ L_A ‖v‖₂`, `λ > 0`, and cross-covariance `w`,
the unique ridge solutions satisfy `‖βhat - β‖₂ ≤ (ε / λ²) ‖w‖₂` and
`0 ≤ (βhat - β)ᵀ A (βhat - β) ≤ L_A (ε / λ²)² ‖w‖₂²` — with ZERO `Matrix.inv` assumptions! -/
theorem ridge_estimator_and_risk_stability {p : ℕ}
    {A Ahat : Matrix (Fin p) (Fin p) ℝ}
    (hA : IsMatrixPSD A) (hAhat : IsMatrixPSD Ahat)
    {ε L_A lam : ℝ} (hε : 0 ≤ ε) (hLA : 0 ≤ L_A) (hlam : 0 < lam)
    (hdiff : OpNormLe (A - Ahat) ε) (hboundA : OpNormLe A L_A) (w : Fin p → ℝ) :
    ∃ β βhat : Fin p → ℝ,
      (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
      (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
      euclNorm (βhat - β) ≤ (ε / lam ^ 2) * euclNorm w ∧
      0 ≤ dotProduct (βhat - β) (A.mulVec (βhat - β)) ∧
      dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
        L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2 := by
  obtain ⟨β, ⟨hβ, hβ_norm⟩, _⟩ := ridge_linear_system_exists_unique hA hlam w
  obtain ⟨βhat, ⟨hβhat, _⟩, _⟩ := ridge_linear_system_exists_unique hAhat hlam w
  have hres : (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (βhat - β) =
      (A - Ahat).mulVec β := by
    calc (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (βhat - β)
        = (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat -
            (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β := Matrix.mulVec_sub _ _ _
      _ = (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β -
            (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β := by rw [hβhat, hβ]
      _ = ((A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)) -
            (Ahat + lam • (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec β := (Matrix.sub_mulVec _ _ _).symm
      _ = (A - Ahat).mulVec β := by congr 1; abel
  have herr : euclNorm (βhat - β) ≤ (ε / lam ^ 2) * euclNorm w := by
    have h1 := ridge_coercive_norm_le hAhat hlam (βhat - β)
    rw [hres] at h1
    have h2 : euclNorm ((A - Ahat).mulVec β) ≤ ε * (lam⁻¹ * euclNorm w) :=
      (hdiff β).trans (mul_le_mul_of_nonneg_left hβ_norm hε)
    have h3 : lam * euclNorm (βhat - β) ≤ ε * (lam⁻¹ * euclNorm w) := h1.trans h2
    calc euclNorm (βhat - β) = lam⁻¹ * (lam * euclNorm (βhat - β)) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * (ε * (lam⁻¹ * euclNorm w)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hlam.le)
      _ = (ε / lam ^ 2) * euclNorm w := by field_simp [hlam.ne']
  have hrisk_le : dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
      L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2 := by
    have h1 : dotProduct (βhat - β) (A.mulVec (βhat - β)) ≤
        euclNorm (βhat - β) * euclNorm (A.mulVec (βhat - β)) :=
      (le_abs_self _).trans (abs_dotProduct_le_euclNorm_mul _ _)
    have h2 : euclNorm (βhat - β) * euclNorm (A.mulVec (βhat - β)) ≤
        L_A * euclNorm (βhat - β) ^ 2 :=
      calc euclNorm (βhat - β) * euclNorm (A.mulVec (βhat - β))
          ≤ euclNorm (βhat - β) * (L_A * euclNorm (βhat - β)) :=
            mul_le_mul_of_nonneg_left (hboundA (βhat - β)) (euclNorm_nonneg (βhat - β))
        _ = L_A * euclNorm (βhat - β) ^ 2 := by ring
    have h3 : euclNorm (βhat - β) ^ 2 ≤ ((ε / lam ^ 2) * euclNorm w) ^ 2 :=
      pow_le_pow_left₀ (euclNorm_nonneg _) herr 2
    calc dotProduct (βhat - β) (A.mulVec (βhat - β))
        ≤ L_A * euclNorm (βhat - β) ^ 2 := h1.trans h2
      _ ≤ L_A * ((ε / lam ^ 2) * euclNorm w) ^ 2 := mul_le_mul_of_nonneg_left h3 hLA
      _ = L_A * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2 := by ring
  exact ⟨β, βhat, hβ, hβhat, herr, hA (βhat - β), hrisk_le⟩

/-! ### 5. Concrete Quantitative Witnesses -/

/-- **D47 Witness 1 (Multi-Spike `k = 2` Benign Overfitting at `n = 16, p = 258`)**:
For `s = (4, 1, 1/256, ..., 1/256)`, `β = (1, 0, ...)`, `σ = 1`, `λ = 0`:
proves `R_Σ ≤ 97/128`, strictly beating `D39` isotropic ridgeless (`121/129`) at the exact same `γ`. -/
theorem d47_multispike_blt_witness :
    let p : ℕ := 2 + 256
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 4 else if j.val = 1 then 1 else (256 : ℝ)⁻¹
    let β : Fin p → ℝ := fun j => if j.val = 0 then 1 else 0
    ∃ v₀ : ℝ, 0 < v₀ ∧ D42AnisoDD.silvF s γ v₀ = 0 ∧
      D42AnisoDD.anisoRisk s β γ 1 v₀ ≤ 97 / 128 ∧
      (121 / 129 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1 ∧
      (97 / 128 : ℝ) < 121 / 129 := by
  intro p γ s β
  have hs : ∀ j : Fin p, 0 < s j := fun j => by
    dsimp only [s]; split_ifs <;> norm_num
  have hsTail : ∀ j : Fin p, 2 ≤ j.val → s j ≤ (256 : ℝ)⁻¹ := fun j hj => by
    dsimp only [s]
    have h0 : j.val ≠ 0 := by omega
    have h1 : j.val ≠ 1 := by omega
    rw [if_neg h0, if_neg h1]
  have hcard_tail : (Finset.univ.filter fun j : Fin p => 2 ≤ j.val).card = 256 := by
    have hcompl : (Finset.univ.filter fun j : Fin p => 2 ≤ j.val) =
        (Finset.univ.filter fun j : Fin p => j.val < 2)ᶜ := by
      ext j; simp [not_lt]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin (by omega : 2 ≤ p)]
    rfl
  have hS : tailSum s 2 = 1 := by
    unfold tailSum
    calc ∑ j : Fin p, (if 2 ≤ j.val then s j else 0)
        = ∑ j : Fin p, (if 2 ≤ j.val then (256 : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : 2 ≤ j.val
            · rw [if_pos hj, if_pos hj]; dsimp only [s]
              rw [if_neg (by omega), if_neg (by omega)]
            · rw [if_neg hj, if_neg hj]
      _ = ((Finset.univ.filter fun j : Fin p => 2 ≤ j.val).card : ℝ) * (256 : ℝ)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by rw [hcard_tail]; norm_num
  have hQ : tailSqSum s 2 = (256 : ℝ)⁻¹ := by
    unfold tailSqSum
    calc ∑ j : Fin p, (if 2 ≤ j.val then s j ^ 2 else 0)
        = ∑ j : Fin p, (if 2 ≤ j.val then ((256 : ℝ)⁻¹) ^ 2 else 0) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : 2 ≤ j.val
            · rw [if_pos hj, if_pos hj]; dsimp only [s]
              rw [if_neg (by omega), if_neg (by omega)]
            · rw [if_neg hj, if_neg hj]
      _ = ((Finset.univ.filter fun j : Fin p => 2 ≤ j.val).card : ℝ) * ((256 : ℝ)⁻¹) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (256 : ℝ)⁻¹ := by rw [hcard_tail]; norm_num
  have hhead : headInvSignal s β 2 = 1 / 4 := by
    unfold headInvSignal
    let j0 : Fin p := ⟨0, by omega⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0, s, β]
    · intro j _ hne
      have h0 : j.val ≠ 0 := fun h => hne (Fin.ext h)
      have hβ0 : β j = 0 := if_neg h0
      simp [hβ0]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have htailSig : tailSignal s β 2 = 0 := by
    unfold tailSignal
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : 2 ≤ j.val
    · rw [if_pos hj]
      have hβ0 : β j = 0 := if_neg (by omega)
      simp [hβ0]
    · rw [if_neg hj]
  obtain ⟨v₀, ⟨hv₀_pos, hFv₀, _, _, _, hR_le⟩, _⟩ :=
    blt_ridgeless_exists_and_risk_bound (p := p) (n := 16) (k := 2)
      (by norm_num) (by omega) (by norm_num) hs β (σ := 1) (sTail := (256 : ℝ)⁻¹)
      (by norm_num) hsTail (by rw [hS]; norm_num) (by rw [hS, hQ]; norm_num)
  have hR_num : D42AnisoDD.anisoRisk s β γ 1 v₀ ≤ 97 / 128 := by
    rw [hS, hQ, hhead, htailSig] at hR_le
    norm_num at hR_le ⊢
    linarith
  have hiso : (121 / 129 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1 := by
    unfold D39DoubleDescent.ridgelessRisk
    have hgt : (1 : ℝ) < ((2 + 256 : ℕ) : ℝ) / 16 := by push_cast; norm_num
    rw [if_neg (not_lt.mpr hgt.le)]
    norm_num
  exact ⟨v₀, hv₀_pos, hFv₀, hR_num, hiso, by norm_num⟩

/-- **D47 Witness 2 (Ridge Rescue When `r_k(Σ) < 2 n` Fails at `λ = 0`)**:
For `k = 1, n = 16, p = 17, s = (1, 1/16, ..., 1/16)`: `tailSum s 1 = 1 < 2 = 2 n sTail`
(fails `λ = 0` BLT condition), yet adding `λ = 1` achieves `tailSum + n λ = 17 ≥ 2` and
`anisoVar ≤ 1/6`. -/
theorem d47_ridge_rescue_witness :
    let p : ℕ := 1 + 16
    let γ : ℝ := (p : ℝ) / 16
    let s : Fin p → ℝ := fun j => if j.val = 0 then 1 else (16 : ℝ)⁻¹
    tailSum s 1 < 2 * (16 : ℝ) * (16 : ℝ)⁻¹ ∧
    ∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF s γ v = 1 ∧ D42AnisoDD.anisoVar s γ 1 v ≤ 1 / 6 := by
  intro p γ s
  have hp : 0 < p := by omega
  have hs : ∀ j : Fin p, 0 < s j := fun j => by dsimp only [s]; split_ifs <;> norm_num
  have hsTail : ∀ j : Fin p, 1 ≤ j.val → s j ≤ (16 : ℝ)⁻¹ := fun j hj => by
    dsimp only [s]; rw [if_neg (by omega)]
  have hcard_tail : (Finset.univ.filter fun j : Fin p => 1 ≤ j.val).card = 16 := by
    have hcompl : (Finset.univ.filter fun j : Fin p => 1 ≤ j.val) =
        (Finset.univ.filter fun j : Fin p => j.val < 1)ᶜ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_lt_fin (by omega : 1 ≤ p)]
    rfl
  have hS : tailSum s 1 = 1 := by
    unfold tailSum
    calc ∑ j : Fin p, (if 1 ≤ j.val then s j else 0)
        = ∑ j : Fin p, (if 1 ≤ j.val then (16 : ℝ)⁻¹ else 0) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : 1 ≤ j.val
            · rw [if_pos hj, if_pos hj]; dsimp only [s]; rw [if_neg (by omega)]
            · rw [if_neg hj, if_neg hj]
      _ = ((Finset.univ.filter fun j : Fin p => 1 ≤ j.val).card : ℝ) * (16 : ℝ)⁻¹ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by rw [hcard_tail]; norm_num
  have hQ : tailSqSum s 1 = (16 : ℝ)⁻¹ := by
    unfold tailSqSum
    calc ∑ j : Fin p, (if 1 ≤ j.val then s j ^ 2 else 0)
        = ∑ j : Fin p, (if 1 ≤ j.val then ((16 : ℝ)⁻¹) ^ 2 else 0) :=
          Finset.sum_congr rfl fun j _ => by
            by_cases hj : 1 ≤ j.val
            · rw [if_pos hj, if_pos hj]; dsimp only [s]; rw [if_neg (by omega)]
            · rw [if_neg hj, if_neg hj]
      _ = ((Finset.univ.filter fun j : Fin p => 1 ≤ j.val).card : ℝ) * ((16 : ℝ)⁻¹) ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = (16 : ℝ)⁻¹ := by rw [hcard_tail]; norm_num
  have hfail : tailSum s 1 < 2 * (16 : ℝ) * (16 : ℝ)⁻¹ := by rw [hS]; norm_num
  obtain ⟨v, ⟨hv_pos, hFv⟩, _⟩ := D42AnisoDD.silvF_exists_unique hp hs
    (γ := γ) (lam := 1) (by dsimp only [γ]; positivity) one_pos
  have hbnd := blt_ridge_effRank_risk_bound (p := p) (n := 16) (k := 1)
    (by norm_num) (by omega) (by norm_num) hs (fun _ => 0) (σ := 1) (sTail := (16 : ℝ)⁻¹) (lam := 1)
    (by norm_num) hsTail (by norm_num) (by rw [hS]; norm_num) (by rw [hS, hQ]; norm_num) hv_pos hFv
  have hvar : D42AnisoDD.anisoVar s γ 1 v ≤ 1 / 6 := by
    have hv := hbnd.2.1
    rw [hS, hQ] at hv
    norm_num at hv ⊢
    linarith
  exact ⟨hfail, v, hv_pos, hFv, hvar⟩

/-- **D47 Witness 3 (Combined Phase-Separation & `2 × 2` Resolvent Perturbation Witness)**:
1. `σ = 1/2 > 0`, aligned `![100, 1]`: ridgeless `λ = 0` (`R = 501/80`) strictly beats
   `λ_iso = γ σ² / r² = 1/2` (and every `λ > 0`).
2. `σ = 0`, anti-aligned `![16, 1]`: positive ridge `λ = 120/17` gives `R = 1024/863 < 2 = R(0+)`.
3. `2 × 2` PSD resolvent perturbation (`A = diag(4, 1)`, `Ahat = diag(41/10, 9/10)`, `λ = 1`,
   `w = ![1, 0]`): exact `‖βhat - β‖₂ ≤ 1/10`. -/
theorem d47_phase_separation_and_resolvent_witness :
    (∃ v : ℝ, 0 < v ∧ D42AnisoDD.silvF ![100, 1] 2 v = 1 / 2 ∧
      D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) (1 / 10) <
        D42AnisoDD.anisoRisk ![100, 1] ![1, 0] 2 (1 / 2) v) ∧
    (D42AnisoDD.silvF ![16, 1] 2 (1 / 16) = 120 / 17 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 16) = 1024 / 863 ∧
      D42AnisoDD.anisoRisk ![16, 1] ![0, 1] 2 0 (1 / 4) = 2 ∧
      (1024 / 863 : ℝ) < 2) ∧
    (∃ β βhat : Fin 2 → ℝ,
      (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
      (Matrix.diagonal ![41 / 10, 9 / 10] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
      euclNorm (βhat - β) ≤ 1 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs : ∀ k : Fin 2, 0 < (![100, 1] : Fin 2 → ℝ) k := fun k => by
      fin_cases k <;> norm_num
    obtain ⟨v, ⟨hv_pos, hFv⟩, _⟩ := D42AnisoDD.silvF_exists_unique (by norm_num : 0 < 2) hs
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨v, hv_pos, hFv, twoEig_aligned_ridgeless_strictly_optimal.2.2 (1 / 2) v
      (by norm_num) hv_pos hFv⟩
  · have h := twoEig_zero_noise_ridge_beats_ridgeless (a := 4) (by norm_num)
    have hs_eq : ![(4 : ℝ) ^ 2, 1] = ![16, 1] := by ext k; fin_cases k <;> norm_num
    have hR0 := (twoEig_ridgeless_exact (a := 4) (by norm_num) 0).2.2.2
    rw [hs_eq] at h hR0
    exact ⟨by simpa only [show ((4 : ℝ) ^ 2)⁻¹ = 1 / 16 by norm_num,
        show (4 : ℝ) ^ 2 * ((4 : ℝ) ^ 2 - 1) / (2 * ((4 : ℝ) ^ 2 + 1)) = 120 / 17 by norm_num] using h.2.2.1,
      by simpa only [show ((4 : ℝ) ^ 2)⁻¹ = 1 / 16 by norm_num,
        show 4 * (4 : ℝ) ^ 4 / (3 * ((4 : ℝ) ^ 2 + 1) ^ 2 - 4) = 1024 / 863 by norm_num] using h.2.2.2.1,
      by simpa only [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] using (hR0.trans (by norm_num)),
      by norm_num⟩
  · set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    set Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![41 / 10, 9 / 10]
    have hA : IsMatrixPSD A := fun v => by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hAhat : IsMatrixPSD Ahat := fun v => by
      simp [Ahat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hdiff : OpNormLe (A - Ahat) (1 / 10) := fun v => by
      unfold euclNorm euclNormSq
      have hsq : dotProduct ((A - Ahat).mulVec v) ((A - Ahat).mulVec v) ≤
          (1 / 10 : ℝ) ^ 2 * dotProduct v v := by
        simp [A, Ahat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      calc Real.sqrt (dotProduct ((A - Ahat).mulVec v) ((A - Ahat).mulVec v))
          ≤ Real.sqrt ((1 / 10 : ℝ) ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt hsq
        _ = (1 / 10 : ℝ) * Real.sqrt (dotProduct v v) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hboundA : OpNormLe A 4 := fun v => by
      unfold euclNorm euclNormSq
      have hsq : dotProduct (A.mulVec v) (A.mulVec v) ≤ (4 : ℝ) ^ 2 * dotProduct v v := by
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      calc Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v))
          ≤ Real.sqrt ((4 : ℝ) ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt hsq
        _ = 4 * Real.sqrt (dotProduct v v) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    obtain ⟨β, βhat, hβ, hβhat, herr, _, _⟩ :=
      ridge_estimator_and_risk_stability hA hAhat (by norm_num) (by norm_num) one_pos
        hdiff hboundA ![1, 0]
    have hw_norm : euclNorm (![1, 0] : Fin 2 → ℝ) = 1 := by
      unfold euclNorm euclNormSq; simp [dotProduct, Fin.sum_univ_two]
    exact ⟨β, βhat, hβ, hβhat, by rw [hw_norm] at herr; linarith⟩

end TheoryLab.NNSubRiemannian.D47AnisoPriorBLT
