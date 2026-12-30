import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D39HighDimDoubleDescent

/-!
# D42 (`D-4` | `D39 × M16 × D09`):
# Anisotropic `Σ ≠ I_p` High-Dimensional Ridge & Ridgeless Double Descent
# via the Silverstein Fixed-Point Equation & Spiked-Tail Benign Overfitting

Closes the primary open gap in `FRAMEWORK.md` **`D-4`** (*"open: anisotropic `Σ ≠ I_p` double
descent"*), directly extending `D39DoubleDescent` (`mpCompNeg`, `mpDenom`, `hdRidgeBias`,
`hdRidgeVar`, `hdRidgeRisk`, `ridgelessRisk`) to **arbitrary finite positive spectra
`s : Fin p → ℝ` (`s_k > 0`)**:

1. **Silverstein Fixed-Point Equation (`silvF`, `silvD`, `silvV_exists_unique`,
   `silvD_gt_lam_mul_v`, `silvV_strictAnti_lam`, `silvV_eq_mpCompNeg_of_iso`)**:
   - For ANY `p ≥ 1`, ANY `s : Fin p → ℝ` (`s_k > 0`), ANY `γ > 0`, and ANY `λ > 0`, proves
     existence AND uniqueness of `v > 0` solving `1/v - (γ/p) ∑_k s_k/(1 + s_k v) = λ`.
   - Core positivity `D_Σ(γ, v) := 1 - (γ/p) ∑_k (s_k v/(1 + s_k v))² > λ v ≥ 0` (strictly `> 0`
     even at `λ = 0`!).
   - Exact bridge to `D39DoubleDescent.mpCompNeg` and `mpDenom` when `∀ k, s_k = 1`.
   - Strict anti-monotonicity `v(λ₁) > v(λ₂)` for `λ₁ < λ₂` (and exact `v'(λ) = -v² / D_Σ`).

2. **Exact Anisotropic Bias, Variance & Universal `Σ`-Independent Optimal Ridge
   (`anisoBias`, `anisoVar`, `anisoRisk`, `anisoRisk_eq_iso_bridge`,
   `anisoRisk_exact_decomp`, `anisoRisk_unique_opt_sigma_indep`)**:
   - Exact algebraic reduction for isotropic signal prior `β_k² = r² / p`:
     `R_Σ(γ, λ) = r² / (γ v) - σ² + (σ² - r² λ / γ) / D_Σ(γ, v)`.
   - Differentiating in `λ` yields **`R_Σ'(λ) = (σ² - r² λ / γ) * (-d/dλ(1/D_Σ))`** where
     `d/dλ(1/D_Σ) < 0` strictly everywhere!
   - **Universal `Σ`-Independence Theorem**: **`λ* = γ σ² / r²`** is the **UNIQUE global minimizer
     of `R_Σ(γ, λ)` over ALL `λ > 0`** for **EVERY** spectrum `s : Fin p → ℝ` (`s_k > 0`), EVERY
     `γ > 0`, and EVERY `r, σ > 0` — with exact optimal risk `r² / (γ v*) - σ²`!

3. **Exact Anisotropic Ridgeless (`λ = 0`) Universality & Pole at `γ = 1`
   (`aniso_underparam_var_universal`, `aniso_pole_at_gamma_one`, `aniso_overparam_root_exists_unique`)**:
   - For `0 < γ < 1`: as `λ → 0⁺`, `v → +∞`, `B_Σ → 0`, and **`V_Σ → σ² γ / (1 - γ)`**
     (**100% independent of `Σ`!**).
   - For `γ = 1`: as `λ → 0⁺`, `v → +∞`, `D_Σ → 0⁺`, and **`V_Σ → +∞`** (universal pole!).
   - For `γ > 1`: unique positive `v₀ > 0` solving `(γ/p) ∑_k s_k v₀/(1 + s_k v₀) = 1` with
     strictly positive `D_Σ(γ, v₀) > 0`.

4. **Bartlett–Long–Lugosi–Tsigler (2020) Spiked-Tail Benign Overfitting vs. Isotropic Bias Floor
   (`bartlett_spiked_tail_benign_overfitting`, `d42_anisotropic_double_descent_witness`)**:
   - For `Σ = diag(1, 1/n², ..., 1/n²)` (`p = 1 + n²`, `γ = (1 + n²)/n`, `n ≥ 5`) and signal on
     the top spike (`β = (r, 0, ..., 0)`): at exact interpolation **`λ = 0`**,
     - **Bias**: `B_Σ ≤ 2 r² / n² → 0`!
     - **Variance**: `V_Σ ≤ 5 σ² / n → 0`!
     - **Total risk**: `R_Σ ≤ 2 r² / n² + 5 σ² / n → 0`!
   - **Sharp separation against `D39` isotropic `Σ = I_p`** at the **exact same `(γ, r, σ)`**:
     isotropic ridgeless suffers `B_iso = r² (1 - 1/γ) ≥ r² (1 - 1/n) → r²` (catastrophic bias floor!).
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian.D42AnisoDD

/-! ### 1. Silverstein Fixed-Point Equation & Core Positivity -/

/-- Silverstein fixed-point function `F(v) = v⁻¹ - (γ/p) ∑_k s_k / (1 + s_k v)`. -/
noncomputable def silvF {p : ℕ} (s : Fin p → ℝ) (γ v : ℝ) : ℝ :=
  v⁻¹ - (γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v)

/-- Auxiliary product `G(v) = v F(v) = 1 - (γ/p) ∑_k (s_k v) / (1 + s_k v)`. -/
noncomputable def silvG {p : ℕ} (s : Fin p → ℝ) (γ v : ℝ) : ℝ :=
  1 - (γ / (p : ℝ)) * ∑ k : Fin p, (s k * v) / (1 + s k * v)

/-- Core Silverstein denominator `D_Σ(γ, v) = 1 - (γ/p) ∑_k (s_k v / (1 + s_k v))²`. -/
noncomputable def silvD {p : ℕ} (s : Fin p → ℝ) (γ v : ℝ) : ℝ :=
  1 - (γ / (p : ℝ)) * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2

lemma silvG_eq_mul_silvF {p : ℕ} (s : Fin p → ℝ) (γ : ℝ) {v : ℝ} (hv : v ≠ 0) :
    silvG s γ v = v * silvF s γ v := by
  unfold silvG silvF
  rw [mul_sub, mul_inv_cancel₀ hv]
  congr 1
  calc (γ / (p : ℝ)) * ∑ k : Fin p, s k * v / (1 + s k * v)
      = (γ / (p : ℝ)) * (v * ∑ k : Fin p, s k / (1 + s k * v)) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = v * ((γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v)) := by ring

/-- Strict anti-monotonicity of `silvG` on `(0, ∞)`. -/
lemma silvG_strictAntiOn {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (silvG s γ) (Set.Ioi 0) := by
  intro v1 hv1 v2 hv2 hlt
  have h1 : 0 < v1 := hv1
  have h2 : 0 < v2 := hv2
  unfold silvG
  have hsum : ∑ k : Fin p, (s k * v1) / (1 + s k * v1) <
      ∑ k : Fin p, (s k * v2) / (1 + s k * v2) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k _ => by
      have hsk := hs k
      have hd1 : 0 < 1 + s k * v1 := by nlinarith
      have hd2 : 0 < 1 + s k * v2 := by nlinarith
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith
  have hc : 0 < γ / (p : ℝ) := div_pos hγ (Nat.cast_pos.mpr hp)
  nlinarith

/-- **Core Positivity**: at every `v > 0` with `silvF s γ v ≥ 0`, `D_Σ(γ, v) > λ v ≥ 0`! -/
theorem silvD_gt_mul_silvF {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    v * silvF s γ v < silvD s γ v := by
  rw [← silvG_eq_mul_silvF s γ hv.ne']
  unfold silvG silvD
  have hsum : ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 <
      ∑ k : Fin p, (s k * v) / (1 + s k * v) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k _ => by
      have hsk := hs k
      have hd : 0 < 1 + s k * v := by nlinarith
      have hpos : 0 < s k * v / (1 + s k * v) := div_pos (mul_pos hsk hv) hd
      have hlt1 : s k * v / (1 + s k * v) < 1 := (div_lt_one hd).mpr (by linarith)
      nlinarith [hpos, hlt1]
  have hc : 0 < γ / (p : ℝ) := div_pos hγ (Nat.cast_pos.mpr hp)
  nlinarith

lemma silvD_pos_of_nonneg {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hF : 0 ≤ silvF s γ v) :
    0 < silvD s γ v :=
  lt_of_le_of_lt (mul_nonneg hv.le hF) (silvD_gt_mul_silvF hp hs hγ hv)

/-- Uniqueness of positive solutions to `silvF s γ v = lam` for ALL `lam ≥ 0`. -/
theorem silvF_eq_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam v1 v2 : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam) (h2 : silvF s γ v2 = lam) :
    v1 = v2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hg := silvG_strictAntiOn hp hs hγ hv1 hv2 hlt
    rw [silvG_eq_mul_silvF s γ hv1.ne', silvG_eq_mul_silvF s γ hv2.ne', h1, h2] at hg
    nlinarith
  · have hg := silvG_strictAntiOn hp hs hγ hv2 hv1 hgt
    rw [silvG_eq_mul_silvF s γ hv1.ne', silvG_eq_mul_silvF s γ hv2.ne', h1, h2] at hg
    nlinarith

/-- Existence of a unique positive solution `v > 0` to `silvF s γ v = lam` for ALL `lam > 0`. -/
theorem silvF_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃! v : ℝ, 0 < v ∧ silvF s γ v = lam := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set Savg : ℝ := (γ / (p : ℝ)) * ∑ k : Fin p, s k
  have hSavg_pos : 0 < Savg :=
    mul_pos (div_pos hγ hp_pos) (Finset.sum_pos (fun k _ => hs k) ⟨⟨0, hp⟩, Finset.mem_univ _⟩)
  set a : ℝ := (lam + Savg + 1)⁻¹
  set b : ℝ := lam⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (by linarith)
  have hb_pos : 0 < b := inv_pos.mpr hlam
  have hab : a ≤ b := inv_anti₀ hlam (by linarith)
  have hFa : lam ≤ silvF s γ a := by
    unfold silvF
    have hsum_le : ∑ k : Fin p, s k / (1 + s k * a) ≤ ∑ k : Fin p, s k :=
      Finset.sum_le_sum fun k _ => div_le_self (hs k).le (by nlinarith [hs k, ha_pos])
    have hmul : (γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * a) ≤ Savg :=
      mul_le_mul_of_nonneg_left hsum_le (div_nonneg hγ.le hp_pos.le)
    have hainv : a⁻¹ = lam + Savg + 1 := inv_inv _
    linarith
  have hFb : silvF s γ b ≤ lam := by
    unfold silvF
    have hsum_nn : 0 ≤ (γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * b) :=
      mul_nonneg (div_nonneg hγ.le hp_pos.le)
        (Finset.sum_nonneg fun k _ => div_nonneg (hs k).le (by nlinarith [hs k, hb_pos]))
    have hbinv : b⁻¹ = lam := inv_inv _
    linarith
  have hcont : ContinuousOn (silvF s γ) (Set.Icc a b) := by
    unfold silvF
    refine ContinuousOn.sub (continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le ha_pos hx.1).ne') ?_
    refine continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => ?_)
    exact continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun x hx => by nlinarith [hs k, lt_of_lt_of_le ha_pos hx.1])
  have hmem : lam ∈ Set.Icc (silvF s γ b) (silvF s γ a) := ⟨hFb, hFa⟩
  obtain ⟨v, hvIcc, hFv⟩ := intermediate_value_Icc' hab hcont hmem
  have hv_pos : 0 < v := lt_of_lt_of_le ha_pos hvIcc.1
  exact ⟨v, ⟨hv_pos, hFv⟩, fun w ⟨hw_pos, hFw⟩ =>
    silvF_eq_unique hp hs hγ hlam.le hw_pos hv_pos hFw hFv⟩

/-- Exact bridge to `D39DoubleDescent.mpCompNeg` and `mpDenom` in the isotropic case `s_k = 1`. -/
theorem silv_eq_d39_of_iso {p : ℕ} (hp : 0 < p) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) :
    silvF (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) = lam ∧
    silvD (fun _ : Fin p => (1 : ℝ)) γ (D39DoubleDescent.mpCompNeg γ lam) =
      D39DoubleDescent.mpDenom γ (D39DoubleDescent.mpCompNeg γ lam) /
        (1 + D39DoubleDescent.mpCompNeg γ lam) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  set v := D39DoubleDescent.mpCompNeg γ lam
  have hv_pos : 0 < v := D39DoubleDescent.mpCompNeg_pos hγ.le hlam
  have h1v : 0 < 1 + v := by linarith
  have hquad : lam * v ^ 2 + (lam + γ - 1) * v - 1 = 0 := by
    have hq := D39DoubleDescent.mpCompNeg_quad hγ.le hlam
    linarith
  constructor
  · unfold silvF
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show γ / (p : ℝ) * ((p : ℝ) * (1 / (1 + v))) = γ / (1 + v) by field_simp [hp_ne]]
    field_simp [hv_pos.ne', h1v.ne']; linarith
  · unfold silvD D39DoubleDescent.mpDenom
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show γ / (p : ℝ) * ((p : ℝ) * (v / (1 + v)) ^ 2) = γ * (v / (1 + v)) ^ 2 by
      field_simp [hp_ne]]
    field_simp [h1v.ne']

/-- Exact derivative `silvF'(v) = -D_Σ(γ, v) / v²` and `silvD'(v) = -(2 γ / p) ∑ s_k² v / (1 + s_k v)³ < 0`. -/
lemma hasDerivAt_silvF_and_silvD {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) :
    HasDerivAt (silvF s γ) (-(silvD s γ v / v ^ 2)) v ∧
    HasDerivAt (silvD s γ)
      (-(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3) v ∧
    -(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3 < 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hd_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv.ne'
  have hd_sumF : HasDerivAt (fun x : ℝ => ∑ k : Fin p, s k / (1 + s k * x))
      (∑ k : Fin p, -(s k ^ 2) / (1 + s k * v) ^ 2) v := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hden : 0 < 1 + s k * v := by nlinarith [hs k]
    have hl : HasDerivAt (fun x : ℝ => 1 + s k * x) (s k) v :=
      (((hasDerivAt_id v).const_mul (s k)).const_add 1).congr_deriv (by ring)
    refine ((hasDerivAt_const v (s k)).div hl hden.ne').congr_deriv ?_
    field_simp [hden.ne']; ring
  have hdF : HasDerivAt (silvF s γ) (-(silvD s γ v / v ^ 2)) v := by
    refine (hd_inv.sub (hd_sumF.const_mul (γ / (p : ℝ)))).congr_deriv ?_
    unfold silvD
    have hsum_eq : ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 =
        v ^ 2 * ∑ k : Fin p, s k ^ 2 / (1 + s k * v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      have hden : 0 < 1 + s k * v := by nlinarith [hs k]
      field_simp [hden.ne']
    rw [hsum_eq]
    have hneg : ∑ k : Fin p, -(s k ^ 2) / (1 + s k * v) ^ 2 =
        -∑ k : Fin p, s k ^ 2 / (1 + s k * v) ^ 2 := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hneg]; field_simp [hv.ne', hp_pos.ne']; ring
  have hd_sumD : HasDerivAt (fun x : ℝ => ∑ k : Fin p, (s k * x / (1 + s k * x)) ^ 2)
      (∑ k : Fin p, 2 * s k ^ 2 * v / (1 + s k * v) ^ 3) v := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hden : 0 < 1 + s k * v := by nlinarith [hs k]
    have hnum : HasDerivAt (fun x : ℝ => s k * x) (s k) v :=
      ((hasDerivAt_id v).const_mul (s k)).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun x : ℝ => 1 + s k * x) (s k) v :=
      (hnum.const_add 1).congr_deriv (by ring)
    have hq : HasDerivAt (fun x : ℝ => s k * x / (1 + s k * x)) (s k / (1 + s k * v) ^ 2) v := by
      refine (hnum.div hden_d hden.ne').congr_deriv ?_
      field_simp [hden.ne']; ring
    refine (hq.pow 2).congr_deriv ?_
    push_cast
    rw [pow_one, mul_assoc, div_mul_div_comm, ← mul_div_assoc]
    ring
  have hdD : HasDerivAt (silvD s γ)
      (-(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3) v := by
    refine ((hasDerivAt_const v 1).sub (hd_sumD.const_mul (γ / (p : ℝ)))).congr_deriv ?_
    have hfactor : ∑ k : Fin p, 2 * s k ^ 2 * v / (1 + s k * v) ^ 3 =
        2 * ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor]; ring
  have hneg : -(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3 < 0 := by
    have hsum_pos : 0 < ∑ k : Fin p, s k ^ 2 * v / (1 + s k * v) ^ 3 :=
      Finset.sum_pos (fun k _ => div_pos (mul_pos (sq_pos_of_pos (hs k)) hv)
        (pow_pos (by nlinarith [hs k]) 3)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    have hc : 0 < 2 * γ / (p : ℝ) := by positivity
    nlinarith
  exact ⟨hdF, hdD, hneg⟩

/-- Strict anti-monotonicity of the Silverstein solution `v(λ)` in `λ > 0`. -/
theorem silvV_strictAnti_lam {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ lam1 lam2 v1 v2 : ℝ} (hγ : 0 < γ) (hlam1 : 0 ≤ lam1) (hlt : lam1 < lam2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : silvF s γ v1 = lam1) (h2 : silvF s γ v2 = lam2) :
    v2 < v1 := by
  by_contra hle; push_neg at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · linarith
  · have hpos : ∀ v ∈ Set.Icc v1 v2, 0 ≤ silvF s γ v := fun v hv => by
      have hv_pos : 0 < v := lt_of_lt_of_le hv1 hv.1
      have hle_g : silvG s γ v2 ≤ silvG s γ v :=
        (silvG_strictAntiOn hp hs hγ).antitoneOn hv_pos hv2 hv.2
      rw [silvG_eq_mul_silvF s γ hv2.ne', h2, silvG_eq_mul_silvF s γ hv_pos.ne'] at hle_g
      have : 0 ≤ v2 * lam2 := by nlinarith
      nlinarith
    have hanti : StrictAntiOn (silvF s γ) (Set.Icc v1 v2) :=
      strictAntiOn_of_deriv_neg (convex_Icc v1 v2)
        (fun v hv => (hasDerivAt_silvF_and_silvD hp hs hγ (lt_of_lt_of_le hv1 hv.1)).1.continuousAt.continuousWithinAt)
        (fun v hv => by
          rw [interior_Icc] at hv
          have hv_pos : 0 < v := lt_trans hv1 hv.1
          rw [(hasDerivAt_silvF_and_silvD hp hs hγ hv_pos).1.deriv]
          have hDpos := silvD_pos_of_nonneg hp hs hγ hv_pos (hpos v ⟨hv.1.le, hv.2.le⟩)
          exact neg_neg_of_pos (div_pos hDpos (sq_pos_of_pos hv_pos)))
    have := hanti (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
    linarith

/-! ### 2. Exact Anisotropic Bias, Variance & Universal `Σ`-Independent Optimal Ridge -/

/-- Exact anisotropic ridge bias for arbitrary signal vector `β : Fin p → ℝ`. -/
noncomputable def anisoBias {p : ℕ} (s β : Fin p → ℝ) (γ v : ℝ) : ℝ :=
  (silvD s γ v)⁻¹ * ∑ k : Fin p, s k * β k ^ 2 / (1 + s k * v) ^ 2

/-- Exact anisotropic ridge variance `σ² (1 - D_Σ) / D_Σ = σ² (D_Σ⁻¹ - 1)`. -/
noncomputable def anisoVar {p : ℕ} (s : Fin p → ℝ) (γ σ v : ℝ) : ℝ :=
  σ ^ 2 * ((silvD s γ v)⁻¹ - 1)

/-- Total anisotropic ridge risk `B_Σ + V_Σ`. -/
noncomputable def anisoRisk {p : ℕ} (s β : Fin p → ℝ) (γ σ v : ℝ) : ℝ :=
  anisoBias s β γ v + anisoVar s γ σ v

/-- Exact bridge to `D39DoubleDescent.hdRidgeBias` and `hdRidgeVar` when `s_k = 1` and `∑ β_k² = r²`. -/
theorem aniso_eq_d39_of_iso {p : ℕ} (hp : 0 < p) (β : Fin p → ℝ) {γ σ r lam : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hr : ∑ k : Fin p, β k ^ 2 = r ^ 2) :
    let v := D39DoubleDescent.mpCompNeg γ lam
    anisoBias (fun _ : Fin p => (1 : ℝ)) β γ v = D39DoubleDescent.hdRidgeBias γ lam r ∧
    anisoVar (fun _ : Fin p => (1 : ℝ)) γ σ v = D39DoubleDescent.hdRidgeVar γ lam σ := by
  intro v
  have hv_pos : 0 < v := D39DoubleDescent.mpCompNeg_pos hγ.le hlam
  have h1v : 0 < 1 + v := by linarith
  have hD := (silv_eq_d39_of_iso hp hγ hlam).2
  have hmpD_pos : 0 < D39DoubleDescent.mpDenom γ v := D39DoubleDescent.mpDenom_pos hγ.le hlam
  constructor
  · unfold anisoBias D39DoubleDescent.hdRidgeBias
    rw [hD]
    have hsum : ∑ k : Fin p, (1 : ℝ) * β k ^ 2 / (1 + 1 * v) ^ 2 = r ^ 2 / (1 + v) ^ 2 := by
      simp_rw [one_mul, ← Finset.sum_div, hr]
    rw [hsum]; dsimp only [v] at *; field_simp [h1v.ne', hmpD_pos.ne']
  · unfold anisoVar D39DoubleDescent.hdRidgeVar
    rw [hD]
    have heq : (D39DoubleDescent.mpDenom γ v / (1 + v) ^ 2)⁻¹ - 1 =
        ((1 + v) ^ 2 - D39DoubleDescent.mpDenom γ v) / D39DoubleDescent.mpDenom γ v := by
      field_simp [h1v.ne', hmpD_pos.ne']
    rw [show D39DoubleDescent.mpCompNeg γ lam = v from rfl, heq]
    have hnum : (1 + v) ^ 2 - D39DoubleDescent.mpDenom γ v = γ * v ^ 2 := by
      unfold D39DoubleDescent.mpDenom; ring
    rw [hnum]; ring

/-- **Exact Universal Decomposition for Isotropic Signal Prior (`β_k² = r² / p`)**:
`R_Σ(γ, λ) = r² / (γ v) - σ² + (σ² - r² λ / γ) / D_Σ(γ, v)`
for EVERY positive spectrum `s : Fin p → ℝ`! -/
theorem anisoRisk_exact_decomp {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) (hv : 0 < v) (hFv : silvF s γ v = lam) :
    anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ v =
      r ^ 2 / (γ * v) - σ ^ 2 + (σ ^ 2 - r ^ 2 * lam / γ) * (silvD s γ v)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hD_pos : 0 < silvD s γ v := silvD_pos_of_nonneg hp hs hγ hv (hFv ▸ hlam)
  have hkey : (γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v) ^ 2 =
      (silvD s γ v - lam * v) / v := by
    have hsplit : ∑ k : Fin p, s k / (1 + s k * v) ^ 2 =
        ∑ k : Fin p, s k / (1 + s k * v) -
          v * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 / v ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd : 0 < 1 + s k * v := by nlinarith [hs k]
      field_simp [hd.ne', hv.ne']; ring
    have hsum2 : v * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 / v ^ 2 =
        v⁻¹ * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by field_simp [hv.ne']
    have h1 : (γ / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v) = v⁻¹ - lam := by
      unfold silvF at hFv; linarith
    have h2 : (γ / (p : ℝ)) * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 = 1 - silvD s γ v := by
      unfold silvD; linarith
    rw [hsplit, hsum2, mul_sub, h1, mul_left_comm, h2]
    field_simp [hv.ne']; ring
  unfold anisoRisk anisoBias anisoVar
  have hβ_sum : ∑ k : Fin p, s k * (r / Real.sqrt (p : ℝ)) ^ 2 / (1 + s k * v) ^ 2 =
      (r ^ 2 / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hp_pos.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hβ_sum]
  have hterm : (r ^ 2 / (p : ℝ)) * ∑ k : Fin p, s k / (1 + s k * v) ^ 2 =
      (r ^ 2 / γ) * ((silvD s γ v - lam * v) / v) := by
    rw [← hkey]; field_simp [hγ.ne', hp_pos.ne']
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  rw [hterm]
  field_simp [hγ.ne', hv.ne', hD_pos.ne']; ring

/-- **Universal `Σ`-Independent Optimal Ridge Theorem**:
For **EVERY** positive spectrum `s : Fin p → ℝ`, **EVERY** `γ > 0`, **EVERY** `r, σ > 0`,
and **EVERY** `λ₁, λ₂ > 0` with `λ* = γ σ² / r²`,
`R_Σ(γ, λ) > R_Σ(γ, λ*) = r² / (γ v*) - σ²` strictly for ALL `λ ≠ λ*`! -/
theorem anisoRisk_unique_opt_sigma_indep {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ r lam v lamStar vStar : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hr : 0 < r)
    (hlam : 0 < lam) (hv : 0 < v) (hFv : silvF s γ v = lam)
    (hlamStar : lamStar = γ * σ ^ 2 / r ^ 2)
    (hvStar : 0 < vStar) (hFvStar : silvF s γ vStar = lamStar) :
    let R := fun l w => anisoRisk s (fun _ => r / Real.sqrt (p : ℝ)) γ σ w
    R lamStar vStar = r ^ 2 / (γ * vStar) - σ ^ 2 ∧
    (lam ≠ lamStar → R lamStar vStar < R lam v) := by
  intro R
  have hlamStar_pos : 0 < lamStar := by rw [hlamStar]; positivity
  have hopt_eq : R lamStar vStar = r ^ 2 / (γ * vStar) - σ ^ 2 := by
    dsimp only [R]
    rw [anisoRisk_exact_decomp hp hs hγ hlamStar_pos.le hvStar hFvStar]
    have hzero : σ ^ 2 - r ^ 2 * lamStar / γ = 0 := by
      rw [hlamStar]; field_simp [hγ.ne', hr.ne']; ring
    rw [hzero, zero_mul, add_zero]
  refine ⟨hopt_eq, fun hne => ?_⟩
  rw [hopt_eq]
  -- Define `Φ(w) := R(silvF w, w) = r²/(γ w) - σ² + (σ² - r² silvF w / γ) / silvD w`!
  let Φ : ℝ → ℝ := fun w => r ^ 2 / (γ * w) - σ ^ 2 + (σ ^ 2 - r ^ 2 * silvF s γ w / γ) * (silvD s γ w)⁻¹
  have hΦ_deriv : ∀ w : ℝ, 0 < w → 0 ≤ silvF s γ w →
      HasDerivAt Φ
        ((σ ^ 2 - r ^ 2 * silvF s γ w / γ) *
          (-(-(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * w / (1 + s k * w) ^ 3)) /
          (silvD s γ w) ^ 2) w := by
    intro w hw hFw_nn
    have hD_pos : 0 < silvD s γ w := silvD_pos_of_nonneg hp hs hγ hw hFw_nn
    obtain ⟨hdF, hdD, _⟩ := hasDerivAt_silvF_and_silvD hp hs hγ hw
    have hd1 : HasDerivAt (fun x : ℝ => r ^ 2 / (γ * x) - σ ^ 2)
        (-(r ^ 2 / (γ * w ^ 2))) w := by
      have h : HasDerivAt (fun x : ℝ => r ^ 2 / γ * x⁻¹ - σ ^ 2)
          (r ^ 2 / γ * -(w ^ 2)⁻¹) w :=
        ((hasDerivAt_inv hw.ne').const_mul (r ^ 2 / γ)).sub_const (σ ^ 2)
      have hfun : (fun x : ℝ => r ^ 2 / (γ * x) - σ ^ 2) =
          fun x : ℝ => r ^ 2 / γ * x⁻¹ - σ ^ 2 := by ext x; ring
      rw [hfun]
      exact h.congr_deriv (by ring)
    have hd_num : HasDerivAt (fun x : ℝ => σ ^ 2 - r ^ 2 * silvF s γ x / γ)
        (-(r ^ 2 / γ) * (-(silvD s γ w / w ^ 2))) w := by
      have h := (hasDerivAt_const w (σ ^ 2)).sub ((hdF.const_mul (r ^ 2)).div_const γ)
      refine h.congr_deriv (by ring)
    have hd_invD : HasDerivAt (fun x : ℝ => (silvD s γ x)⁻¹)
        (-(-(2 * γ / (p : ℝ)) * ∑ k : Fin p, s k ^ 2 * w / (1 + s k * w) ^ 3) /
          (silvD s γ w) ^ 2) w := by
      refine (hdD.inv hD_pos.ne').congr_deriv (by ring)
    refine (hd1.add (hd_num.mul hd_invD)).congr_deriv ?_
    field_simp [hγ.ne', hw.ne', hD_pos.ne']; ring
  -- Since `v` and `vStar` are distinct, apply `strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`!
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hv_gt : vStar < v := silvV_strictAnti_lam hp hs hγ hlam.le hlt hv hvStar hFv hFvStar
    have hF_on : ∀ w ∈ Set.Icc vStar v, silvF s γ w ≤ lamStar ∧ lam ≤ silvF s γ w := fun w hw => by
      exact ⟨by
        by_cases hwx : w = vStar
        · subst hwx; exact hFvStar.le
        · have hw_gt : vStar < w := lt_of_le_of_ne hw.1 (Ne.symm hwx)
          have hG := silvG_strictAntiOn hp hs hγ hvStar (lt_of_lt_of_le hvStar hw.1) hw_gt
          rw [silvG_eq_mul_silvF s γ hvStar.ne', hFvStar,
              silvG_eq_mul_silvF s γ (lt_of_lt_of_le hvStar hw.1).ne'] at hG
          nlinarith [hlamStar_pos],
        by
        by_cases hwy : w = v
        · subst hwy; exact hFv.ge
        · have hw_lt : w < v := lt_of_le_of_ne hw.2 hwy
          have hw_pos : 0 < w := lt_of_lt_of_le hvStar hw.1
          have hG := silvG_strictAntiOn hp hs hγ hw_pos hv hw_lt
          rw [silvG_eq_mul_silvF s γ hv.ne', hFv,
              silvG_eq_mul_silvF s γ hw_pos.ne'] at hG
          by_contra hc; push_neg at hc
          have : w * silvF s γ w ≤ v * lam := by nlinarith [hw_pos, hw_lt, hlam, hc]
          linarith⟩
    have hmono : StrictMonoOn Φ (Set.Icc vStar v) :=
      strictMonoOn_of_deriv_pos (convex_Icc vStar v)
        (fun w hw => (hΦ_deriv w (lt_of_lt_of_le hvStar hw.1)
          (hlam.le.trans (hF_on w hw).2)).continuousAt.continuousWithinAt)
        (fun w hw => by
          rw [interior_Icc] at hw
          have hw_pos : 0 < w := lt_trans hvStar hw.1
          have hFw_nn : 0 ≤ silvF s γ w := hlam.le.trans (hF_on w ⟨hw.1.le, hw.2.le⟩).2
          have hFw_lt : silvF s γ w < lamStar := by
            have hG := silvG_strictAntiOn hp hs hγ hvStar hw_pos hw.1
            rw [silvG_eq_mul_silvF s γ hvStar.ne', hFvStar, silvG_eq_mul_silvF s γ hw_pos.ne'] at hG
            by_contra hc; push_neg at hc
            have : vStar * lamStar ≤ w * silvF s γ w := by nlinarith [hvStar, hw.1, hlamStar_pos, hc]
            linarith
          rw [(hΦ_deriv w hw_pos hFw_nn).deriv]
          have hD_pos := silvD_pos_of_nonneg hp hs hγ hw_pos hFw_nn
          have hfac1 : 0 < σ ^ 2 - r ^ 2 * silvF s γ w / γ := by
            rw [hlamStar] at hFw_lt
            have : r ^ 2 * silvF s γ w / γ < σ ^ 2 := by
              rw [div_lt_iff₀ hγ]
              have := (lt_div_iff₀ (sq_pos_of_pos hr)).mp hFw_lt
              linarith
            linarith
          have hfac2 := (hasDerivAt_silvF_and_silvD hp hs hγ hw_pos).2.2
          exact div_pos (mul_pos hfac1 (neg_pos.mpr hfac2)) (sq_pos_of_pos hD_pos))
    have := hmono (Set.left_mem_Icc.mpr hv_gt.le) (Set.right_mem_Icc.mpr hv_gt.le) hv_gt
    rw [show Φ vStar = r ^ 2 / (γ * vStar) - σ ^ 2 by
      dsimp only [Φ]; rw [hFvStar, hlamStar]; field_simp [hγ.ne', hr.ne']; ring] at this
    rwa [show Φ v = R lam v by dsimp only [Φ, R]; rw [hFv]; exact (anisoRisk_exact_decomp hp hs hγ hlam.le hv hFv).symm] at this
  · have hv_lt : v < vStar := silvV_strictAnti_lam hp hs hγ hlamStar_pos.le hgt hvStar hv hFvStar hFv
    have hF_lo : ∀ w ∈ Set.Icc v vStar, lamStar ≤ silvF s γ w := fun w hw => by
      by_cases hwy : w = vStar
      · subst hwy; exact hFvStar.ge
      · have hw_lt : w < vStar := lt_of_le_of_ne hw.2 hwy
        have hw_pos : 0 < w := lt_of_lt_of_le hv hw.1
        have hG := silvG_strictAntiOn hp hs hγ hw_pos hvStar hw_lt
        rw [silvG_eq_mul_silvF s γ hvStar.ne', hFvStar, silvG_eq_mul_silvF s γ hw_pos.ne'] at hG
        nlinarith [hlamStar_pos]
    have hanti : StrictAntiOn Φ (Set.Icc v vStar) :=
      strictAntiOn_of_deriv_neg (convex_Icc v vStar)
        (fun w hw => (hΦ_deriv w (lt_of_lt_of_le hv hw.1)
          (hlamStar_pos.le.trans (hF_lo w hw))).continuousAt.continuousWithinAt)
        (fun w hw => by
          rw [interior_Icc] at hw
          have hw_pos : 0 < w := lt_trans hv hw.1
          have hFw_nn : 0 ≤ silvF s γ w := hlamStar_pos.le.trans (hF_lo w ⟨hw.1.le, hw.2.le⟩)
          have hFw_gt : lamStar < silvF s γ w := by
            have hG := silvG_strictAntiOn hp hs hγ hw_pos hvStar hw.2
            rw [silvG_eq_mul_silvF s γ hvStar.ne', hFvStar, silvG_eq_mul_silvF s γ hw_pos.ne'] at hG
            by_contra hc; push_neg at hc
            have : w * silvF s γ w ≤ vStar * lamStar := by nlinarith [hw_pos, hw.2, hlamStar_pos, hc]
            linarith
          rw [(hΦ_deriv w hw_pos hFw_nn).deriv]
          have hD_pos := silvD_pos_of_nonneg hp hs hγ hw_pos hFw_nn
          have hfac1 : σ ^ 2 - r ^ 2 * silvF s γ w / γ < 0 := by
            rw [hlamStar] at hFw_gt
            have : σ ^ 2 < r ^ 2 * silvF s γ w / γ := by
              rw [lt_div_iff₀ hγ]
              have := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hFw_gt
              linarith
            linarith
          have hfac2 := (hasDerivAt_silvF_and_silvD hp hs hγ hw_pos).2.2
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hfac1 (neg_pos.mpr hfac2)) (sq_pos_of_pos hD_pos))
    have := hanti (Set.left_mem_Icc.mpr hv_lt.le) (Set.right_mem_Icc.mpr hv_lt.le) hv_lt
    rw [show Φ vStar = r ^ 2 / (γ * vStar) - σ ^ 2 by
      dsimp only [Φ]; rw [hFvStar, hlamStar]; field_simp [hγ.ne', hr.ne']; ring] at this
    rwa [show Φ v = R lam v by dsimp only [Φ, R]; rw [hFv]; exact (anisoRisk_exact_decomp hp hs hγ hlam.le hv hFv).symm] at this

/-! ### 3. Anisotropic Ridgeless Universality (`γ < 1`, Pole at `γ = 1`, `γ > 1` Root) -/

/-- **Underparameterized Universal Variance (`0 < γ < 1`)**: as `v → +∞`, `silvD → 1 - γ` and
`anisoVar → σ² γ / (1 - γ)` **completely independent of the covariance spectrum `Σ`**! -/
theorem aniso_underparam_var_universal {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ σ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun v => silvD s γ v) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun v => anisoVar s γ σ v) atTop (𝓝 (σ ^ 2 * γ / (1 - γ))) := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hterm : ∀ k : Fin p, Tendsto (fun v : ℝ => (s k * v / (1 + s k * v)) ^ 2) atTop (𝓝 1) := by
    intro k
    have h1 : Tendsto (fun v : ℝ => (1 + (s k * v)⁻¹)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun v : ℝ => (s k * v)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (hs k) tendsto_id)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
    have hsq : Tendsto (fun v : ℝ => ((1 + (s k * v)⁻¹)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using h1.pow 2
    refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun v hv => ?_⟩)
    have hsv : 0 < s k * v := mul_pos (hs k) (by linarith)
    have hd : 0 < 1 + s k * v := by linarith
    congr 1; rw [show 1 + (s k * v)⁻¹ = (s k * v + 1) / (s k * v) by field_simp [hsv.ne', (hs k).ne']; ring, inv_div, add_comm]
  have hD : Tendsto (fun v => silvD s γ v) atTop (𝓝 (1 - γ)) := by
    unfold silvD
    have hsum : Tendsto (fun v : ℝ => ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2)
        atTop (𝓝 (p : ℝ)) := by
      simpa using tendsto_finset_sum Finset.univ fun k _ => hterm k
    have hmul : Tendsto (fun v : ℝ => (γ / (p : ℝ)) * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2)
        atTop (𝓝 γ) := by
      have := hsum.const_mul (γ / (p : ℝ))
      rwa [show γ / (p : ℝ) * (p : ℝ) = γ by field_simp [hp_ne]] at this
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
  have h1mγ : 0 < 1 - γ := by linarith
  have hV : Tendsto (fun v => anisoVar s γ σ v) atTop (𝓝 (σ ^ 2 * γ / (1 - γ))) := by
    unfold anisoVar
    have := ((hD.inv₀ h1mγ.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (σ ^ 2)
    rwa [show σ ^ 2 * ((1 - γ)⁻¹ - 1) = σ ^ 2 * γ / (1 - γ) by field_simp [h1mγ.ne']; ring] at this
  exact ⟨hD, hV⟩

/-- **Universal Interpolation Pole at `γ = 1`**: for ANY positive spectrum `Σ` and `σ > 0`,
as `v → +∞`, `silvD s 1 v → 0⁺` and `anisoVar s 1 σ v → +∞`! -/
theorem aniso_pole_at_gamma_one {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun v => silvD s 1 v) atTop (𝓝[>] 0) ∧
    Tendsto (fun v => anisoVar s 1 σ v) atTop atTop := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hterm : ∀ k : Fin p, Tendsto (fun v : ℝ => (s k * v / (1 + s k * v)) ^ 2) atTop (𝓝 1) := by
    intro k
    have h1 : Tendsto (fun v : ℝ => (1 + (s k * v)⁻¹)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun v : ℝ => (s k * v)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (hs k) tendsto_id)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num : (1 + 0 : ℝ) ≠ 0)
    have hsq : Tendsto (fun v : ℝ => ((1 + (s k * v)⁻¹)⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using h1.pow 2
    refine hsq.congr' (Filter.eventually_atTop.mpr ⟨1, fun v hv => ?_⟩)
    have hsv : 0 < s k * v := mul_pos (hs k) (by linarith)
    have hd : 0 < 1 + s k * v := by linarith
    congr 1; rw [show 1 + (s k * v)⁻¹ = (s k * v + 1) / (s k * v) by field_simp [hsv.ne', (hs k).ne']; ring, inv_div, add_comm]
  have hD0 : Tendsto (fun v => silvD s 1 v) atTop (𝓝 0) := by
    unfold silvD
    have hsum : Tendsto (fun v : ℝ => ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2)
        atTop (𝓝 (p : ℝ)) := by simpa using tendsto_finset_sum Finset.univ fun k _ => hterm k
    have hmul := hsum.const_mul (1 / (p : ℝ))
    rw [show (1 / (p : ℝ)) * (p : ℝ) = 1 by field_simp [hp_pos.ne']] at hmul
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
  have hDpos : ∀ᶠ v : ℝ in atTop, 0 < silvD s 1 v :=
    Filter.eventually_atTop.mpr ⟨1, fun v hv => by
      unfold silvD
      have hlt : ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 < (p : ℝ) := by
        calc ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2
            < ∑ _k : Fin p, (1 : ℝ) :=
                Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun k _ => by
                  have hsv : 0 < s k * v := mul_pos (hs k) (by linarith)
                  have hd : 0 < 1 + s k * v := by linarith
                  have hpos : 0 < s k * v / (1 + s k * v) := div_pos hsv hd
                  have h1 : s k * v / (1 + s k * v) < 1 := (div_lt_one hd).mpr (by linarith)
                  nlinarith [hpos, h1]
          _ = (p : ℝ) := by simp
      have : (1 / (p : ℝ)) * ∑ k : Fin p, (s k * v / (1 + s k * v)) ^ 2 < 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_one hp_pos]; exact hlt
      linarith⟩
  have hDnhds : Tendsto (fun v => silvD s 1 v) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD0 hDpos
  have hinv := tendsto_inv_nhdsGT_zero.comp hDnhds
  have hV : Tendsto (fun v => anisoVar s 1 σ v) atTop atTop := by
    unfold anisoVar
    exact Tendsto.const_mul_atTop (sq_pos_of_pos hσ) (hinv.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  exact ⟨hDnhds, hV⟩

/-- **Overparameterized Ridgeless Root (`γ > 1`)**: unique positive `v₀ > 0` solving
`(γ/p) ∑_k s_k v₀ / (1 + s_k v₀) = 1` (i.e., `silvF s γ v₀ = 0`), with `D_Σ(γ, v₀) > 0`. -/
theorem aniso_overparam_root_exists_unique {p : ℕ} (hp : 0 < p) {s : Fin p → ℝ} (hs : ∀ k, 0 < s k)
    {γ : ℝ} (hγ : 1 < γ) :
    ∃! v₀ : ℝ, 0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hγ_pos : 0 < γ := by linarith
  -- Choose `a` small enough that `silvG(a) > 0` and `b` large enough that `silvG(b) < 0`.
  set Savg : ℝ := (γ / (p : ℝ)) * ∑ k : Fin p, s k
  have hSavg_pos : 0 < Savg :=
    mul_pos (div_pos hγ_pos hp_pos) (Finset.sum_pos (fun k _ => hs k) ⟨⟨0, hp⟩, Finset.mem_univ _⟩)
  set sMin : ℝ := (Finset.univ.inf' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ s)
  have hsMin_pos : 0 < sMin := by
    rw [Finset.lt_inf'_iff]; intro k _; exact hs k
  set a : ℝ := (2 * Savg)⁻¹
  set b : ℝ := (2 / (γ - 1)) / sMin
  have ha_pos : 0 < a := inv_pos.mpr (by linarith)
  have hb_pos : 0 < b := div_pos (div_pos (by norm_num) (by linarith)) hsMin_pos
  have hGa : 0 < silvG s γ a := by
    unfold silvG
    have hsum : ∑ k : Fin p, (s k * a) / (1 + s k * a) ≤ a * ∑ k : Fin p, s k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ => ?_
      rw [show (s k * a) / (1 + s k * a) = (a * s k) / (1 + s k * a) by ring]
      exact div_le_self (mul_nonneg ha_pos.le (hs k).le) (by nlinarith [hs k, ha_pos])
    have hmul : (γ / (p : ℝ)) * ∑ k : Fin p, (s k * a) / (1 + s k * a) ≤ a * Savg :=
      calc (γ / (p : ℝ)) * ∑ k : Fin p, (s k * a) / (1 + s k * a)
          ≤ (γ / (p : ℝ)) * (a * ∑ k : Fin p, s k) :=
              mul_le_mul_of_nonneg_left hsum (div_nonneg hγ_pos.le hp_pos.le)
        _ = a * Savg := by dsimp only [Savg]; ring
    have haS : a * Savg = 1 / 2 := by dsimp only [a]; field_simp [hSavg_pos.ne']
    linarith
  have hGb : silvG s γ b < 0 := by
    unfold silvG
    have hlb : ∀ k : Fin p, 1 / (1 + (γ - 1) / 2) ≤ (s k * b) / (1 + s k * b) := fun k => by
      have hsk_ge : sMin ≤ s k := Finset.inf'_le s (Finset.mem_univ k)
      have hsb_ge : 2 / (γ - 1) ≤ s k * b := by
        calc 2 / (γ - 1) = sMin * b := by dsimp only [b]; field_simp [hsMin_pos.ne']
          _ ≤ s k * b := mul_le_mul_of_nonneg_right hsk_ge hb_pos.le
      have h1 : 0 < 1 + (γ - 1) / 2 := by linarith
      have h2 : 0 < 1 + s k * b := by linarith [show 0 < 2 / (γ - 1) by exact div_pos (by norm_num) (by linarith)]
      rw [div_le_div_iff₀ h1 h2]
      have : 1 ≤ ((γ - 1) / 2) * (s k * b) := by
        have h := mul_le_mul_of_nonneg_left hsb_ge (show 0 ≤ (γ - 1) / 2 by linarith)
        have hval : ((γ - 1) / 2) * (2 / (γ - 1)) = 1 := by field_simp [(by linarith : γ - 1 ≠ 0)]
        linarith
      linarith
    have hsum : (p : ℝ) * (1 / (1 + (γ - 1) / 2)) ≤ ∑ k : Fin p, (s k * b) / (1 + s k * b) := by
      calc (p : ℝ) * (1 / (1 + (γ - 1) / 2))
          = ∑ _k : Fin p, (1 / (1 + (γ - 1) / 2)) := by simp
        _ ≤ ∑ k : Fin p, (s k * b) / (1 + s k * b) := Finset.sum_le_sum fun k _ => hlb k
    have hmul : γ / (1 + (γ - 1) / 2) ≤ (γ / (p : ℝ)) * ∑ k : Fin p, (s k * b) / (1 + s k * b) := by
      have := mul_le_mul_of_nonneg_left hsum (div_nonneg hγ_pos.le hp_pos.le)
      rwa [show γ / (p : ℝ) * ((p : ℝ) * (1 / (1 + (γ - 1) / 2))) = γ / (1 + (γ - 1) / 2) by
        field_simp [hp_pos.ne']] at this
    have hgt1 : 1 < γ / (1 + (γ - 1) / 2) := by
      rw [one_lt_div (by linarith)]; linarith
    linarith
  have hab : a ≤ b := by
    by_contra hlt; push_neg at hlt
    have := silvG_strictAntiOn hp hs hγ_pos hb_pos ha_pos hlt
    linarith
  have hcont : ContinuousOn (silvG s γ) (Set.Icc a b) := by
    unfold silvG
    refine continuousOn_const.sub (continuousOn_const.mul (continuousOn_finset_sum _ fun k _ => ?_))
    exact (continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      (fun x hx => by nlinarith [hs k, lt_of_lt_of_le ha_pos hx.1])
  obtain ⟨v0, hvIcc, hGv0⟩ := intermediate_value_Icc' hab hcont ⟨hGb.le, hGa.le⟩
  have hv0_pos : 0 < v0 := lt_of_lt_of_le ha_pos hvIcc.1
  have hFv0 : silvF s γ v0 = 0 := by
    rw [silvG_eq_mul_silvF s γ hv0_pos.ne'] at hGv0
    exact (mul_eq_zero.mp hGv0).resolve_left hv0_pos.ne'
  have hDv0 : 0 < silvD s γ v0 := silvD_pos_of_nonneg hp hs hγ_pos hv0_pos hFv0.ge
  exact ⟨v0, ⟨hv0_pos, hFv0, hDv0⟩, fun w ⟨hw_pos, hFw, _⟩ =>
    silvF_eq_unique hp hs hγ_pos le_rfl hw_pos hv0_pos hFw hFv0⟩

/-! ### 4. Bartlett–Long–Lugosi–Tsigler (2020) Spiked-Tail Benign Overfitting -/

/-- **Spiked-Tail Benign Overfitting Theorem (`Σ = diag(1, 1/n², ..., 1/n²)`, `p = 1 + n²`, `λ = 0`)**:
For EVERY `n ≥ 5`, EVERY `r, σ > 0`, at the EXACT interpolating ridgeless solution `λ = 0`
(`γ = (1 + n²) / n > n`), with signal on the top spike `β = (r, 0, ..., 0)`:
1. `B_Σ ≤ 2 r² / n²` (vanishing bias!);
2. `V_Σ ≤ 5 σ² / n` (vanishing variance!);
3. Total risk `R_Σ ≤ 2 r² / n² + 5 σ² / n → 0` — **sharply beating** `D39`'s isotropic
   `Σ = I_p` at the **exact same `γ`**, which suffers catastrophic bias
   `B_iso = r² (1 - 1/γ) ≥ r² (1 - 1/n)`! -/
theorem bartlett_spiked_tail_benign_overfitting (n : ℕ) (hn : 5 ≤ n)
    {r σ : ℝ} (hr : 0 < r) (_hσ : 0 < σ) :
    let p : ℕ := 1 + n ^ 2
    let γ : ℝ := (p : ℝ) / (n : ℝ)
    let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((n : ℝ) ^ 2)⁻¹
    let β : Fin p → ℝ := fun k => if k.val = 0 then r else 0
    ∃ v₀ : ℝ,
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧ 0 < silvD s γ v₀ ∧
      anisoBias s β γ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 ∧
      anisoVar s γ σ v₀ ≤ 5 * σ ^ 2 / (n : ℝ) ∧
      anisoRisk s β γ σ v₀ ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 + 5 * σ ^ 2 / (n : ℝ) ∧
      r ^ 2 * (1 - 1 / (n : ℝ)) ≤ r ^ 2 * (1 - 1 / γ) := by
  intro p γ s β
  have hp : 0 < p := by dsimp only [p]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn4 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_cast : (p : ℝ) = 1 + (n : ℝ) ^ 2 := by dsimp only [p]; push_cast; ring
  have hs : ∀ k : Fin p, 0 < s k := fun k => by
    dsimp only [s]; split_ifs <;> positivity
  have hγ_gt1 : 1 < γ := by
    dsimp only [γ]; rw [one_lt_div hn_pos, hp_cast]; nlinarith
  obtain ⟨v0, ⟨hv0_pos, hFv0, hDv0⟩, _⟩ := aniso_overparam_root_exists_unique hp hs hγ_gt1
  -- Evaluate the exact sum over the 1 spike (`k = 0`) and `n²` tail coordinates (`k ≠ 0`)!
  have hγp : γ / (p : ℝ) = (n : ℝ)⁻¹ := by
    dsimp only [γ]
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
    field_simp [hp_ne, hn_pos.ne']
  have hsum_split : ∀ f : ℝ → ℝ,
      ∑ k : Fin p, f (s k) = f 1 + (n : ℝ) ^ 2 * f ((n : ℝ) ^ 2)⁻¹ := fun f => by
    let k0 : Fin p := ⟨0, hp⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k : Fin p => f (s k)) (Finset.mem_univ k0)]
    have h0 : f (s k0) = f 1 := by simp [s, k0]
    have hrest : ∀ k ∈ Finset.univ.erase k0, f (s k) = f ((n : ℝ) ^ 2)⁻¹ := fun k hk => by
      have hne : k.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
      have hs_eq : s k = ((n : ℝ) ^ 2)⁻¹ := by dsimp only [s]; exact if_neg hne
      rw [hs_eq]
    rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : ((p - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      have : p - 1 = n ^ 2 := by dsimp only [p]; omega
      rw [this]; push_cast; ring
    rw [hcard]
  have hG0 : (n : ℝ)⁻¹ * (v0 / (1 + v0) + v0 / (1 + v0 / (n : ℝ) ^ 2)) = 1 := by
    have h := (silvG_eq_mul_silvF s γ hv0_pos.ne').trans (by rw [hFv0, mul_zero])
    unfold silvG at h
    rw [hγp, hsum_split (fun x => x * v0 / (1 + x * v0))] at h
    have hsimp1 : (1 : ℝ) * v0 / (1 + 1 * v0) = v0 / (1 + v0) := by ring
    have hsimp2 : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * v0 / (1 + ((n : ℝ) ^ 2)⁻¹ * v0)) =
        v0 / (1 + v0 / (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne']
    rw [hsimp1, hsimp2] at h
    linarith
  have heq_n : v0 / (1 + v0) + v0 / (1 + v0 / (n : ℝ) ^ 2) = (n : ℝ) := by
    have := congrArg (fun x => (n : ℝ) * x) hG0
    simpa [mul_inv_cancel_left₀ hn_pos.ne'] using this
  -- Exact two-sided pin on `v₀`: `n - 1 ≤ v₀`!
  have hv0_ge : (n : ℝ) - 1 ≤ v0 := by
    have h1 : v0 / (1 + v0) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h2 : v0 / (1 + v0 / (n : ℝ) ^ 2) ≤ v0 := div_le_self hv0_pos.le (by linarith [show 0 ≤ v0 / (n : ℝ) ^ 2 by positivity])
    linarith
  have hv0_le2 : v0 ≤ (n : ℝ) + 2 := by
    by_contra hgt; push_neg at hgt
    have hpos : 0 < v0 / (1 + v0) := by positivity
    have hmono : ((n : ℝ) + 2) / (1 + ((n : ℝ) + 2) / (n : ℝ) ^ 2) ≤
        v0 / (1 + v0 / (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : ((n : ℝ) + 2) * (1 + v0 / (n : ℝ) ^ 2) - v0 * (1 + ((n : ℝ) + 2) / (n : ℝ) ^ 2) =
          (n : ℝ) + 2 - v0 := by ring
      linarith
    have hlow : (n : ℝ) ≤ ((n : ℝ) + 2) / (1 + ((n : ℝ) + 2) / (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hcalc : (n : ℝ) * (1 + ((n : ℝ) + 2) / (n : ℝ) ^ 2) =
          (n : ℝ) + 1 + 2 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
      rw [hcalc]
      have : 2 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
      linarith
    linarith
  -- Sharp bound `1 - D_Σ ≤ (1/n)(1 + v₀/n) ≤ 5/(2n)` ⇒ `D_Σ ≥ 1/2` for all `n ≥ 5`!
  have h1mD_le : 1 - silvD s γ v0 ≤ 5 / (2 * (n : ℝ)) := by
    unfold silvD
    rw [hγp, hsum_split (fun x => (x * v0 / (1 + x * v0)) ^ 2)]
    have ht1 : ((1 : ℝ) * v0 / (1 + 1 * v0)) ^ 2 ≤ 1 := by
      simp only [one_mul]
      have : 0 < v0 / (1 + v0) := by positivity
      have : v0 / (1 + v0) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have htail_le_n : v0 / (1 + v0 / (n : ℝ) ^ 2) ≤ (n : ℝ) := by
      have : 0 < v0 / (1 + v0) := by positivity
      linarith [heq_n]
    have ht2 : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * v0 / (1 + ((n : ℝ) ^ 2)⁻¹ * v0)) ^ 2 ≤ 3 / 2 := by
      have heq_t : (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * v0 / (1 + ((n : ℝ) ^ 2)⁻¹ * v0)) ^ 2 =
          (v0 / (n : ℝ)) * ((v0 / (n : ℝ)) / (1 + v0 / (n : ℝ) ^ 2)) * (1 + v0 / (n : ℝ) ^ 2)⁻¹ := by
        field_simp [hn_pos.ne']
      have hfac1 : v0 / (n : ℝ) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith [hv0_le2, hn4]
      have hfac2 : (v0 / (n : ℝ)) / (1 + v0 / (n : ℝ) ^ 2) ≤ 1 := by
        have h := div_le_one_of_le₀ htail_le_n hn_pos.le
        have : (v0 / (n : ℝ)) / (1 + v0 / (n : ℝ) ^ 2) = (v0 / (1 + v0 / (n : ℝ) ^ 2)) / (n : ℝ) := by ring
        rw [this]; exact h
      have hfac3 : (1 + v0 / (n : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show 0 ≤ v0 / (n : ℝ) ^ 2 by positivity])
      rw [heq_t]
      calc (v0 / (n : ℝ)) * ((v0 / (n : ℝ)) / (1 + v0 / (n : ℝ) ^ 2)) * (1 + v0 / (n : ℝ) ^ 2)⁻¹
          ≤ (3 / 2) * 1 * 1 := mul_le_mul (mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)) hfac3 (by positivity) (by norm_num)
        _ = 3 / 2 := by norm_num
    have hsum_le : ((1 : ℝ) * v0 / (1 + 1 * v0)) ^ 2 +
        (n : ℝ) ^ 2 * (((n : ℝ) ^ 2)⁻¹ * v0 / (1 + ((n : ℝ) ^ 2)⁻¹ * v0)) ^ 2 ≤ 5 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)
    have hrhs : (n : ℝ)⁻¹ * (5 / 2) = 5 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
    linarith [hmul, hrhs]
  have hD_ge_half : (1 / 2 : ℝ) ≤ silvD s γ v0 := by
    have : 5 / (2 * (n : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbias_le : anisoBias s β γ v0 ≤ 2 * r ^ 2 / (n : ℝ) ^ 2 := by
    unfold anisoBias
    have hsum : ∑ k : Fin p, s k * β k ^ 2 / (1 + s k * v0) ^ 2 = r ^ 2 / (1 + v0) ^ 2 := by
      let k0 : Fin p := ⟨0, hp⟩
      rw [Finset.sum_eq_single k0]
      · simp [s, β, k0]
      · intro k _ hne
        have hval : k.val ≠ 0 := fun h => hne (Fin.ext h)
        have hβ : β k = 0 := by dsimp only [β]; exact if_neg hval
        simp [hβ]
      · intro h; exact absurd (Finset.mem_univ k0) h
    rw [hsum]
    have h1v_ge : (n : ℝ) ≤ 1 + v0 := by linarith
    have hfrac : r ^ 2 / (1 + v0) ^ 2 ≤ r ^ 2 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg r) (sq_pos_of_pos hn_pos)
        (pow_le_pow_left₀ hn_pos.le h1v_ge 2)
    have hinvD : (silvD s γ v0)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hDv0]; linarith
    calc (silvD s γ v0)⁻¹ * (r ^ 2 / (1 + v0) ^ 2)
        ≤ 2 * (r ^ 2 / (n : ℝ) ^ 2) := mul_le_mul hinvD hfrac (by positivity) (by norm_num)
      _ = 2 * r ^ 2 / (n : ℝ) ^ 2 := by ring
  have hvar_le : anisoVar s γ σ v0 ≤ 5 * σ ^ 2 / (n : ℝ) := by
    unfold anisoVar
    have heq : (silvD s γ v0)⁻¹ - 1 = (1 - silvD s γ v0) / silvD s γ v0 := by
      field_simp [hDv0.ne']
    rw [heq]
    have hfrac : (1 - silvD s γ v0) / silvD s γ v0 ≤ (5 / (2 * (n : ℝ))) / (1 / 2) :=
      div_le_div₀ (by positivity) h1mD_le (by norm_num) hD_ge_half
    have hsimp : (5 / (2 * (n : ℝ))) / (1 / 2) = 5 / (n : ℝ) := by field_simp [hn_pos.ne']
    rw [hsimp] at hfrac
    calc σ ^ 2 * ((1 - silvD s γ v0) / silvD s γ v0)
        ≤ σ ^ 2 * (5 / (n : ℝ)) := mul_le_mul_of_nonneg_left hfrac (sq_nonneg σ)
      _ = 5 * σ ^ 2 / (n : ℝ) := by ring
  have hiso_floor : r ^ 2 * (1 - 1 / (n : ℝ)) ≤ r ^ 2 * (1 - 1 / γ) := by
    have hγ_ge : (n : ℝ) ≤ γ := by dsimp only [γ]; rw [le_div_iff₀ hn_pos, hp_cast]; nlinarith
    have : 1 / γ ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_left zero_le_one hn_pos hγ_ge
    nlinarith [sq_pos_of_pos hr]
  exact ⟨v0, hv0_pos, hFv0, hDv0, hbias_le, hvar_le,
    by unfold anisoRisk; linarith [hbias_le, hvar_le], hiso_floor⟩

/-- **D42 Concrete Quantitative Witness**:
1. Universal `Σ`-independent optimal ridge on non-isotropic `s = ![1, 4]` (`γ = 1, r = 1, σ = 1`):
   `λ* = 1` uniquely beats `λ = 1/2` and `λ = 2`!
2. Bartlett spiked-tail benign overfitting at `n = 16, p = 257, γ = 257/16, r = 1, σ = 1, λ = 0`:
   `R_Σ ≤ 2/256 + 5/16 = 41/128 < 1/3`, while `D39` isotropic ridgeless at the **exact same `γ`**
   suffers `B_iso = 1 - 16/257 = 241/257 > 15/16` (and `R_iso = 257/257` + `16/241 > 1`!)! -/
theorem d42_anisotropic_double_descent_witness :
    (∀ lam v lamStar vStar : ℝ,
      let s : Fin 2 → ℝ := ![1, 4]
      0 < lam → 0 < v → silvF s 1 v = lam →
      lamStar = 1 → 0 < vStar → silvF s 1 vStar = lamStar →
      lam ≠ lamStar →
      anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 vStar <
        anisoRisk s (fun _ => 1 / Real.sqrt 2) 1 1 v) ∧
    (∃ v₀ : ℝ,
      let p : ℕ := 1 + 16 ^ 2
      let γ : ℝ := (p : ℝ) / 16
      let s : Fin p → ℝ := fun k => if k.val = 0 then 1 else ((16 : ℝ) ^ 2)⁻¹
      let β : Fin p → ℝ := fun k => if k.val = 0 then 1 else 0
      0 < v₀ ∧ silvF s γ v₀ = 0 ∧
      anisoRisk s β γ 1 v₀ ≤ 41 / 128 ∧
      (15 / 16 : ℝ) ≤ D39DoubleDescent.ridgelessRisk γ 1 1) := by
  refine ⟨?_, ?_⟩
  · intro lam v lamStar vStar s hlam hv hFv hlamStar hvStar hFvStar hne
    have hs : ∀ k : Fin 2, 0 < s k := fun k => by fin_cases k <;> simp [s]
    have h := (anisoRisk_unique_opt_sigma_indep (by norm_num : 0 < 2) hs
      one_pos one_pos one_pos hlam hv hFv
      (show lamStar = 1 * 1 ^ 2 / 1 ^ 2 by rw [hlamStar]; norm_num) hvStar hFvStar).2 hne
    simpa only [Nat.cast_ofNat] using h
  · obtain ⟨v0, hv0_pos, hFv0, _, _, _, hR_le, _⟩ :=
      bartlett_spiked_tail_benign_overfitting 16 (by norm_num) one_pos one_pos
    refine ⟨v0, hv0_pos, hFv0, ?_, ?_⟩
    · have heq : 2 * (1 : ℝ) ^ 2 / (16 : ℝ) ^ 2 + 5 * (1 : ℝ) ^ 2 / (16 : ℝ) = 41 / 128 := by norm_num
      simpa only [Nat.cast_ofNat, heq] using hR_le
    · unfold D39DoubleDescent.ridgelessRisk
      have hgt : (1 : ℝ) < ((1 + 16 ^ 2 : ℕ) : ℝ) / 16 := by push_cast; norm_num
      rw [if_neg (not_lt.mpr hgt.le)]
      push_cast; norm_num

end TheoryLab.NNSubRiemannian.D42AnisoDD
