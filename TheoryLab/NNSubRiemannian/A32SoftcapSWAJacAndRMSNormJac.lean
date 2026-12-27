import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.A27SoftcapCETempKLAndMHAStack
import TheoryLab.NNSubRiemannian.A30CEFisherSWAAndGQAStack
import TheoryLab.NNSubRiemannian.A31SWAScoreJacobianAndTempFisher

/-!
# A32 (`A31 × A30 × A27 × A24` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — **opens Round 24, 160th Lean file milestone!**):
# Soft-Capped `SWA` Score Jacobian (`sech²` Outlier Damping & Anti-Collapse) and Exact `RMSNorm-ε` Directional Jacobian (`1/r ≤ 1/√ε` Global Lipschitz & Radial Damping)

Opens Round 24 (`A32 → O33 → D32 → M33`) and marks the **160th Lean file milestone**:

1. **Soft-Capped `SWA` Attention Score-to-Output Exact Jacobian & `sech²` Outlier Damping
   (`softcap_swa_score_jacobian_and_damping`)**:
   - For Gemma-2 `logitSoftcap27 c z = c * Real.tanh (z / c)` (`c > 0`), `W, T, d : ℕ`, query
     `i : Fin T`, values `‖V j‖ ≤ B_v` on `Win = swaWin W i`, scores `z`, perturbation `u`:
     - Exact directional derivative at `s = 0`:
       `D_sc = ∑ j ∈ Win, (p_sc j * (w j - μ_sc)) • V j`, where
       `w j = (1 / Real.cosh (z j / c) ^ 2) * u j` and `p_sc = swaCausalSmax W (logitSoftcap27 c ∘ z) i`;
     - Exact `0 < sech²(z j / c) ≤ 1` damping:
       `‖D_sc‖ ≤ (B_v / √2) * κ * √(∑ j ∈ Win, (u j)²) ≤ (B_v / √2) * √(∑ j ∈ Win, (u j)²)`
       whenever `∀ j ∈ Win, 1 / Real.cosh (z j / c) ^ 2 ≤ κ` (and `0 ≤ κ ≤ 1`);
     - Universal exponential outlier damping `1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|)` for ALL `x : ℝ`;
     - Exact sliding-window softcap anti-collapse cap
       `swaCausalSmax W (logitSoftcap27 c ∘ z) i j ≤ exp (2 * c) / (exp (2 * c) + ((Win.card : ℝ) - 1))`!

2. **Exact `RMSNorm-ε` Directional Jacobian, Radial Shrinkage & Global `1/r ≤ 1/√ε` Bound
   (`rmsnorm_eps_jacobian_and_contraction`)**:
   - Over ANY real inner-product space `E` and `ε > 0`, using `A24.rmsNormEpsVec ε x = (√(‖x‖² + ε))⁻¹ • x`
     and letting `r = √(‖x‖² + ε)`:
     - Exact directional derivative `HasDerivAt (s ↦ rmsNormEpsVec ε (x + s • v)) D 0`
       where `D = r⁻¹ • (v - (r ^ 2)⁻¹ * inner ℝ x v • x)`;
     - Orthogonal direction (`inner ℝ x v = 0`): `D = r⁻¹ • v` and `‖D‖ = ‖v‖ / r ≤ ‖v‖ / √ε`;
     - Radial direction (`v = x`): `D = (ε / r ^ 3) • x` and `‖D‖ = ε * ‖x‖ / r ^ 3`
       (strictly `< ‖x‖ / r` whenever `x ≠ 0`);
     - Exact Pythagorean identity
       `‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖² = ‖v‖² - ((‖x‖² + 2 * ε) / r ^ 4) * (inner ℝ x v)² ≤ ‖v‖²`,
       proving the global dimension-free Jacobian bound `‖D‖ ≤ ‖v‖ / r ≤ ‖v‖ / √ε` for ALL `x, v : E`!

3. **Concrete Quantitative Witnesses (`softcap_swa_rmsnorm_a32_witness`)**:
   - `T = 4, W = 1, i = 2, c = 1, z = ![0, 0, 0, 0], u = ![999, 1, -1, 999],
     V = ![e ![999,999], e ![1,0], e ![-1,0], e ![999,999]]`: exact `D_sc = e ![1, 0]`,
     `‖D_sc‖ = 1`, anti-collapse cap `≤ e² / (e² + 1) < 1`, AND extreme outlier `x = 10` gives
     `1 / cosh 10 ^ 2 ≤ 4 * exp (-20) < 1 / 1000`!
   - `E = EuclideanSpace ℝ (Fin 2), ε = 1, x = e ![1, 0]`: orthogonal `v = e ![0, 1]` gives
     `‖D‖ = 1 / √2`, radial `v = x` gives `D = (1 / (2 √2)) • x` and `‖D‖ = 1 / (2 √2) < 1 / √2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Soft-Capped `SWA` Score Jacobian & `sech²` Outlier Damping (`A27 × A30 × A31`) -/

section SoftcapSWAJac

/-- Derivative of `logitSoftcap27 c (z + s * u)` at `s = 0` equals `(1 / cosh (z / c) ^ 2) * u`. -/
lemma hasDerivAt_logitSoftcap27_dir {c : ℝ} (hc : 0 < c) (z u : ℝ) :
    HasDerivAt (fun s : ℝ => logitSoftcap27 c (z + s * u))
      ((1 / Real.cosh (z / c) ^ 2) * u) 0 := by
  have htanh_deriv : ∀ x : ℝ, HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    intro x
    have hq := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
        1 / Real.cosh x ^ 2 := by
      have hid := Real.cosh_sq_sub_sinh_sq x
      have : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by linarith
      rw [this]
    have hq' := hq.congr_deriv hval
    have heq : Real.tanh = fun y : ℝ => Real.sinh y / Real.cosh y := by
      funext y; exact Real.tanh_eq_sinh_div_cosh y
    rw [heq]; exact hq'
  have hinner : HasDerivAt (fun s : ℝ => (z + s * u) / c) (u / c) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z + s * u) u 0 := by
      simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add z
    exact h1.div_const c
  have hcomp := ((htanh_deriv ((z + 0 * u) / c)).comp 0 hinner).const_mul c
  have hval : c * ((1 / Real.cosh ((z + 0 * u) / c) ^ 2) * (u / c)) =
      (1 / Real.cosh (z / c) ^ 2) * u := by
    simp only [zero_mul, add_zero]
    field_simp [hc.ne']
  have hcomp' := hcomp.congr_deriv hval
  exact hcomp'

/-- Universal `sech²` exponential outlier damping: `0 < 1 / cosh x ^ 2 ≤ 4 * exp (-2 * |x|)` and `≤ 1`. -/
lemma sech_sq_bounds (x : ℝ) :
    0 < 1 / Real.cosh x ^ 2 ∧
    1 / Real.cosh x ^ 2 ≤ 1 ∧
    1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|) := by
  have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hsq1 : 1 ≤ Real.cosh x ^ 2 := by nlinarith
  have hlo : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_neg (lt_of_not_ge hx)]; linarith [Real.exp_pos x]
  have hsq_lo : Real.exp (2 * |x|) / 4 ≤ Real.cosh x ^ 2 := by
    have hexp : (Real.exp |x|) ^ 2 = Real.exp (2 * |x|) := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos |x|]
  have hdamp : 1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|) := by
    have hpos : 0 < Real.exp (2 * |x|) := Real.exp_pos _
    have hinv : 1 / Real.cosh x ^ 2 ≤ 4 / Real.exp (2 * |x|) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) hpos]
      linarith
    have heq : 4 / Real.exp (2 * |x|) = 4 * Real.exp (-2 * |x|) := by
      rw [show -2 * |x| = -(2 * |x|) by ring, Real.exp_neg, div_eq_mul_inv]
    rwa [heq] at hinv
  exact ⟨by positivity, (div_le_one (sq_pos_of_pos hc_pos)).mpr hsq1, hdamp⟩

/-- **A32 Theorem 1 (Soft-Capped `SWA` Attention Score-to-Output Exact Jacobian & `sech²` Outlier Damping)**:
Proves exact chain-rule directional derivative with `sech²(z j / c)` damping, sharp
`(B_v / √2) * κ` Lipschitz bound, universal `4 e^{-2|x|}` outlier tail decay, and exact
sliding-window softcap anti-collapse cap `exp(2c) / (exp(2c) + (Win.card - 1))`. -/
theorem softcap_swa_score_jacobian_and_damping {T d : ℕ} (W : ℕ) (i : Fin T)
    {c B_v κ : ℝ} (hc : 0 < c)
    (z u : Fin T → ℝ) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (hV : ∀ j ∈ swaWin W i, ‖V j‖ ≤ B_v)
    (hκ : ∀ j ∈ swaWin W i, 1 / Real.cosh (z j / c) ^ 2 ≤ κ) :
    let Win := swaWin W i
    let zsc : Fin T → ℝ := fun k => logitSoftcap27 c (z k)
    let psc : Fin T → ℝ := swaCausalSmax W zsc i
    let w : Fin T → ℝ := fun k => (1 / Real.cosh (z k / c) ^ 2) * u k
    let μsc : ℝ := ∑ j ∈ Win, psc j * w j
    let Dsc : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
    HasDerivAt (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) V i)
      Dsc 0 ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) ∧
    (∀ x : ℝ, 1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * |x|)) ∧
    (∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1))) := by
  intro Win zsc psc w μsc Dsc
  have hi_mem : i ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega, le_rfl⟩
  have hWin_ne : Win.Nonempty := ⟨i, hi_mem⟩
  have hBv_nn : 0 ≤ B_v := le_trans (norm_nonneg (V i)) (hV i hi_mem)
  have hκ_nn : 0 ≤ κ := le_trans (sech_sq_bounds (z i / c)).1.le (hκ i hi_mem)
  have hderiv_smax : ∀ j ∈ Win,
      HasDerivAt (fun s : ℝ => swaCausalSmax W (fun k => logitSoftcap27 c (z k + s * u k)) i j)
        (psc j * (w j - μsc)) 0 := by
    intro j hj
    have hj_pred : i.val ≤ j.val + W ∧ j.val ≤ i.val := (Finset.mem_filter.mp hj).2
    set Z : ℝ := ∑ k ∈ Win, Real.exp (zsc k)
    have hZpos : 0 < Z := Finset.sum_pos (fun k _ => Real.exp_pos _) hWin_ne
    have hterm : ∀ k : Fin T,
        HasDerivAt (fun s : ℝ => Real.exp (logitSoftcap27 c (z k + s * u k)))
          (Real.exp (zsc k) * w k) 0 := by
      intro k
      have hd := (hasDerivAt_logitSoftcap27_dir hc (z k) (u k)).exp
      simpa only [zero_mul, add_zero, zsc, w] using hd
    have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Win, Real.exp (logitSoftcap27 c (z k + s * u k)))
        (∑ k ∈ Win, Real.exp (zsc k) * w k) 0 :=
      HasDerivAt.fun_sum (u := Win) (fun k _ => hterm k)
    have hZ0_ne : ∑ k ∈ Win, Real.exp (logitSoftcap27 c (z k + (0 : ℝ) * u k)) ≠ 0 := by
      simpa only [zero_mul, add_zero, zsc] using hZpos.ne'
    have hq := (hterm j).div hsum hZ0_ne
    have hsm_eq : ∀ k ∈ Win, psc k = Real.exp (zsc k) / Z := fun k hk => by
      unfold psc swaCausalSmax; rw [if_pos (Finset.mem_filter.mp hk).2]; rfl
    have hμ_eq : (∑ k ∈ Win, Real.exp (zsc k) * w k) / Z = μsc := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hsm_eq k hk]; ring
    have hval : (Real.exp (zsc j) * w j * Z - Real.exp (zsc j) * ∑ k ∈ Win, Real.exp (zsc k) * w k) /
        Z ^ 2 = psc j * (w j - μsc) := by
      rw [hsm_eq j hj, ← hμ_eq]; field_simp [hZpos.ne']
    have hq' := hq.congr_deriv (by simpa only [zero_mul, add_zero, zsc, Z] using hval)
    have heq : (fun s : ℝ => swaCausalSmax W (fun k => logitSoftcap27 c (z k + s * u k)) i j) =
        fun s : ℝ => Real.exp (logitSoftcap27 c (z j + s * u j)) /
          ∑ k ∈ Win, Real.exp (logitSoftcap27 c (z k + s * u k)) := by
      funext s; unfold swaCausalSmax; exact if_pos hj_pred
    rw [heq]; exact hq'
  have hderiv : HasDerivAt
      (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) V i) Dsc 0 := by
    have hsum := HasDerivAt.fun_sum (u := Win) fun j hj => (hderiv_smax j hj).smul_const (V j)
    have heq : (fun s : ℝ => swaCausalAttnOut W (fun k => logitSoftcap27 c (z k + s * u k)) V i) =
        fun s : ℝ => ∑ j ∈ Win, swaCausalSmax W (fun k => logitSoftcap27 c (z k + s * u k)) i j • V j := by
      funext s; unfold swaCausalAttnOut; symm
      refine Finset.sum_subset (Finset.subset_univ Win) fun j _ hj => ?_
      have h0 : swaCausalSmax W (fun k => logitSoftcap27 c (z k + s * u k)) i j = 0 := by
        unfold swaCausalSmax
        exact if_neg (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      rw [h0, zero_smul]
    rw [heq]; exact hsum
  have hjac := swa_attn_score_jacobian_and_lipschitz W i zsc w V hV
  have hbase : ‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (w j) ^ 2) :=
    le_trans hjac.2.2.2.2.1 hjac.2.2.2.2.2
  have hsq_κ : ∑ j ∈ Win, (w j) ^ 2 ≤ κ ^ 2 * ∑ j ∈ Win, (u j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hsb := sech_sq_bounds (z j / c)
    have hsq : (1 / Real.cosh (z j / c) ^ 2) ^ 2 ≤ κ ^ 2 :=
      pow_le_pow_left₀ hsb.1.le (hκ j hj) 2
    dsimp only [w]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (u j))
  have hsq_1 : ∑ j ∈ Win, (w j) ^ 2 ≤ ∑ j ∈ Win, (u j) ^ 2 :=
    Finset.sum_le_sum fun j _ => by
      have hsb := sech_sq_bounds (z j / c)
      have hsq : (1 / Real.cosh (z j / c) ^ 2) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ hsb.1.le hsb.2.1 2
      dsimp only [w]; rw [mul_pow]
      nlinarith [sq_nonneg (u j)]
  have hbound_κ : ‖Dsc‖ ≤ (B_v / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by
    have hs : Real.sqrt (∑ j ∈ Win, (w j) ^ 2) ≤ κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by
      calc Real.sqrt (∑ j ∈ Win, (w j) ^ 2)
          ≤ Real.sqrt (κ ^ 2 * ∑ j ∈ Win, (u j) ^ 2) := Real.sqrt_le_sqrt hsq_κ
        _ = Real.sqrt (κ ^ 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := Real.sqrt_mul (sq_nonneg κ) _
        _ = κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by rw [Real.sqrt_sq hκ_nn]
    calc ‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (w j) ^ 2) := hbase
      _ ≤ (B_v / Real.sqrt 2) * (κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (B_v / Real.sqrt 2) * κ * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) := by ring
  have hbound_1 : ‖Dsc‖ ≤ (B_v / Real.sqrt 2) * Real.sqrt (∑ j ∈ Win, (u j) ^ 2) :=
    le_trans hbase (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_1) (by positivity))
  have hcap : ∀ j : Fin T,
      psc j ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)) := by
    intro j
    have hcard_ge1 : (1 : ℝ) ≤ (Win.card : ℝ) := by exact_mod_cast hWin_ne.card_pos
    have hrhs_nn : 0 ≤ Real.exp (2 * c) / (Real.exp (2 * c) + ((Win.card : ℝ) - 1)) := by
      have : 0 < Real.exp (2 * c) + ((Win.card : ℝ) - 1) := by linarith [Real.exp_pos (2 * c)]
      exact div_nonneg (Real.exp_pos _).le this.le
    by_cases hj : i.val ≤ j.val + W ∧ j.val ≤ i.val
    · have hj_mem : j ∈ Win := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      have hsc_bd : ∀ k : Fin T, -c ≤ zsc k ∧ zsc k ≤ c := fun k => by
        have ht : |Real.tanh (z k / c)| ≤ 1 := by
          have h1 : Real.sinh (z k / c) ^ 2 < Real.cosh (z k / c) ^ 2 := by
            linarith [Real.cosh_sq_sub_sinh_sq (z k / c)]
          rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _),
            div_le_one (Real.cosh_pos _)]
          nlinarith [sq_abs (Real.sinh (z k / c)), abs_nonneg (Real.sinh (z k / c)),
            Real.cosh_pos (z k / c)]
        have habs := abs_le.mp ht
        dsimp only [zsc, logitSoftcap27]
        constructor <;> nlinarith
      set a : ℝ := Real.exp (zsc j)
      set rest : ℝ := ∑ k ∈ Win.erase j, Real.exp (zsc k)
      have ha_pos : 0 < a := Real.exp_pos _
      have ha_le : a ≤ Real.exp c := Real.exp_le_exp.mpr (hsc_bd j).2
      have hrest_ge : ((Win.card : ℝ) - 1) * Real.exp (-c) ≤ rest := by
        calc ((Win.card : ℝ) - 1) * Real.exp (-c)
            = ((Win.erase j).card : ℝ) * Real.exp (-c) := by
              rw [Finset.card_erase_of_mem hj_mem, Nat.cast_sub hWin_ne.card_pos]; norm_num
          _ = ∑ _k ∈ Win.erase j, Real.exp (-c) := by simp
          _ ≤ ∑ k ∈ Win.erase j, Real.exp (zsc k) := Finset.sum_le_sum fun k _ =>
              Real.exp_le_exp.mpr (hsc_bd k).1
      have hrest_nn : 0 ≤ rest := Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
      have hden : ∑ k ∈ Win, Real.exp (zsc k) = a + rest := by
        rw [← Finset.add_sum_erase _ _ hj_mem]
      have hpsc_eq : psc j = a / (a + rest) := by
        unfold psc swaCausalSmax; rw [if_pos hj]; exact congrArg (a / ·) hden
      have hden_pos : 0 < a + rest := by linarith
      have hrden_pos : 0 < Real.exp (2 * c) + ((Win.card : ℝ) - 1) := by
        linarith [Real.exp_pos (2 * c)]
      rw [hpsc_eq, div_le_div_iff₀ hden_pos hrden_pos]
      have hexp2 : Real.exp (2 * c) * Real.exp (-c) = Real.exp c := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : a * ((Win.card : ℝ) - 1) ≤ Real.exp c * ((Win.card : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right ha_le (by linarith)
      have h2 : Real.exp (2 * c) * (((Win.card : ℝ) - 1) * Real.exp (-c)) ≤
          Real.exp (2 * c) * rest :=
        mul_le_mul_of_nonneg_left hrest_ge (Real.exp_pos _).le
      have h3 : Real.exp (2 * c) * (((Win.card : ℝ) - 1) * Real.exp (-c)) =
          Real.exp c * ((Win.card : ℝ) - 1) := by
        calc Real.exp (2 * c) * (((Win.card : ℝ) - 1) * Real.exp (-c))
            = (Real.exp (2 * c) * Real.exp (-c)) * ((Win.card : ℝ) - 1) := by ring
          _ = Real.exp c * ((Win.card : ℝ) - 1) := by rw [hexp2]
      linarith
    · have h0 : psc j = 0 := by unfold psc swaCausalSmax; exact if_neg hj
      rwa [h0]
  exact ⟨hderiv, hbound_κ, hbound_1, fun x => (sech_sq_bounds x).2.2, hcap⟩

end SoftcapSWAJac

/-! ### 2. Exact `RMSNorm-ε` Directional Jacobian & Global `1/r ≤ 1/√ε` Bound (`A24`) -/

section RMSNormJac

/-- **A32 Theorem 2 (Exact `RMSNorm-ε` Directional Jacobian, Radial Shrinkage & Global `1/r ≤ 1/√ε` Bound)**:
Over ANY real inner-product space `E` and `ε > 0`, letting `r = √(‖x‖² + ε)`:
1. Exact directional derivative `D = r⁻¹ • (v - ((r ^ 2)⁻¹ * ⟪x, v⟫) • x)`;
2. Orthogonal direction (`⟪x, v⟫ = 0`): `D = r⁻¹ • v` and `‖D‖ = ‖v‖ / r ≤ ‖v‖ / √ε`;
3. Radial direction (`v = x`): `D = (ε / r ^ 3) • x`, `‖D‖ = ε * ‖x‖ / r ^ 3` (strictly `< ‖x‖ / r` if `x ≠ 0`);
4. Exact Pythagorean identity `‖v - ((r ^ 2)⁻¹ * ⟪x, v⟫) • x‖² = ‖v‖² - ((‖x‖² + 2 ε) / r ^ 4) * ⟪x, v⟫²`;
5. Global dimension-free Jacobian norm bound `‖D‖ ≤ ‖v‖ / r ≤ ‖v‖ / √ε` for ALL `x, v : E`! -/
theorem rmsnorm_eps_jacobian_and_contraction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (x v : E) :
    let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ε)
    let D : E := r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
    HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) D 0 ∧
    (inner ℝ x v = 0 → D = r⁻¹ • v ∧ ‖D‖ = ‖v‖ / r) ∧
    (v = x → D = (ε / r ^ 3) • x ∧ ‖D‖ = ε * ‖x‖ / r ^ 3 ∧ (x ≠ 0 → ‖D‖ < ‖x‖ / r)) ∧
    (‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 =
      ‖v‖ ^ 2 - ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2) ∧
    (‖D‖ ≤ ‖v‖ / r) ∧
    (‖v‖ / r ≤ ‖v‖ / Real.sqrt ε) := by
  intro r D
  have hsq_pos : 0 < ‖x‖ ^ 2 + ε := by linarith [sq_nonneg ‖x‖]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_sq : r ^ 2 = ‖x‖ ^ 2 + ε := Real.sq_sqrt hsq_pos.le
  have hnorm_deriv : HasDerivAt (fun s : ℝ => ‖x + s • v‖ ^ 2 + ε) (2 * inner ℝ x v) 0 := by
    have heq : (fun s : ℝ => ‖x + s • v‖ ^ 2 + ε) =
        fun s : ℝ => (‖x‖ ^ 2 + ε) + 2 * inner ℝ x v * s + ‖v‖ ^ 2 * s ^ 2 := by
      funext s
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [heq]
    have hd1 := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ x v)).const_add (‖x‖ ^ 2 + ε)
    have hd2 := ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖v‖ ^ 2)
    exact (hd1.add hd2).congr_deriv (by simp)
  have hsqrt_deriv : HasDerivAt (fun s : ℝ => Real.sqrt (‖x + s • v‖ ^ 2 + ε))
      (inner ℝ x v / r) 0 := by
    have h0 : ‖x + (0 : ℝ) • v‖ ^ 2 + ε ≠ 0 := by simp; linarith [hsq_pos]
    have hd := hnorm_deriv.sqrt h0
    have hval : 2 * inner ℝ x v / (2 * Real.sqrt (‖x + (0 : ℝ) • v‖ ^ 2 + ε)) =
        inner ℝ x v / r := by
      simp only [zero_smul, add_zero]; change 2 * inner ℝ x v / (2 * r) = inner ℝ x v / r
      field_simp [hr_pos.ne']
    exact hd.congr_deriv hval
  have hinv_deriv : HasDerivAt (fun s : ℝ => (Real.sqrt (‖x + s • v‖ ^ 2 + ε))⁻¹)
      (-(inner ℝ x v / r ^ 3)) 0 := by
    have hr0 : Real.sqrt (‖x + (0 : ℝ) • v‖ ^ 2 + ε) ≠ 0 := by simp; exact hr_pos.ne'
    have hd := hsqrt_deriv.inv hr0
    have hval : -(inner ℝ x v / r) / (Real.sqrt (‖x + (0 : ℝ) • v‖ ^ 2 + ε)) ^ 2 =
        -(inner ℝ x v / r ^ 3) := by
      simp only [zero_smul, add_zero]; change -(inner ℝ x v / r) / r ^ 2 = -(inner ℝ x v / r ^ 3)
      field_simp [hr_pos.ne']
    exact hd.congr_deriv hval
  have hlin_deriv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hderiv : HasDerivAt (fun s : ℝ => rmsNormEpsVec ε (x + s • v)) D 0 := by
    have hd := hinv_deriv.smul hlin_deriv
    have hval : (Real.sqrt (‖x + (0 : ℝ) • v‖ ^ 2 + ε))⁻¹ • v +
        (-(inner ℝ x v / r ^ 3)) • (x + (0 : ℝ) • v) = D := by
      simp only [zero_smul, add_zero]
      change r⁻¹ • v + (-(inner ℝ x v / r ^ 3)) • x = r⁻¹ • (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x)
      rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2; field_simp [hr_pos.ne']
    exact hd.congr_deriv hval
  have horth : inner ℝ x v = 0 → D = r⁻¹ • v ∧ ‖D‖ = ‖v‖ / r := by
    intro h0
    have hD : D = r⁻¹ • v := by dsimp only [D]; rw [h0]; simp
    refine ⟨hD, ?_⟩
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), div_eq_inv_mul]
  have hrad : v = x → D = (ε / r ^ 3) • x ∧ ‖D‖ = ε * ‖x‖ / r ^ 3 ∧ (x ≠ 0 → ‖D‖ < ‖x‖ / r) := by
    intro hvx
    have hcoef : r⁻¹ * (1 - (r ^ 2)⁻¹ * ‖x‖ ^ 2) = ε / r ^ 3 := by
      have : ‖x‖ ^ 2 = r ^ 2 - ε := by linarith
      rw [this]; field_simp [hr_pos.ne']; ring
    have hD : D = (ε / r ^ 3) • x := by
      dsimp only [D]; rw [hvx]
      rw [real_inner_self_eq_norm_sq, show x - ((r ^ 2)⁻¹ * ‖x‖ ^ 2) • x =
        (1 - (r ^ 2)⁻¹ * ‖x‖ ^ 2) • x by rw [sub_smul, one_smul], smul_smul, hcoef]
    have hnorm : ‖D‖ = ε * ‖x‖ / r ^ 3 := by
      rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
    have hlt : x ≠ 0 → ‖D‖ < ‖x‖ / r := fun hx => by
      rw [hnorm]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hε_lt : ε < r ^ 2 := by linarith [sq_pos_of_pos hx_pos]
      rw [div_lt_div_iff₀ (pow_pos hr_pos 3) hr_pos]
      nlinarith [mul_pos hx_pos hr_pos]
    exact ⟨hD, hnorm, hlt⟩
  have hpyth : ‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 =
      ‖v‖ ^ 2 - ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcomm : inner ℝ v x = inner ℝ x v := real_inner_comm x v
    rw [hcomm]
    have h1 : 2 * ((r ^ 2)⁻¹ * inner ℝ x v * inner ℝ x v) -
        (r ^ 2)⁻¹ ^ 2 * ‖x‖ ^ 2 * (inner ℝ x v) ^ 2 =
        ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2 := by
      have : r ^ 2 = ‖x‖ ^ 2 + ε := hr_sq
      field_simp [hr_pos.ne']
      nlinarith
    linarith
  have hle_r : ‖D‖ ≤ ‖v‖ / r := by
    have hproj_le : ‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ≤ ‖v‖ := by
      have hnn : 0 ≤ ((‖x‖ ^ 2 + 2 * ε) / r ^ 4) * (inner ℝ x v) ^ 2 := by positivity
      have hsq : ‖v - ((r ^ 2)⁻¹ * inner ℝ x v) • x‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [hpyth]
      nlinarith [norm_nonneg (v - ((r ^ 2)⁻¹ * inner ℝ x v) • x), norm_nonneg v]
    dsimp only [D]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hproj_le (inv_pos.mpr hr_pos).le
  have hle_eps : ‖v‖ / r ≤ ‖v‖ / Real.sqrt ε := by
    have hsqrt_le : Real.sqrt ε ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
    exact div_le_div_of_nonneg_left (norm_nonneg v) (Real.sqrt_pos.mpr hε) hsqrt_le
  exact ⟨hderiv, horth, hrad, hpyth, hle_r, hle_eps⟩

end RMSNormJac

/-! ### 3. Concrete Quantitative Witnesses (`softcap_swa_rmsnorm_a32_witness`) -/

section Witnesses

/-- **A32 Theorem 3 (Concrete Quantitative Witnesses — Opens Round 24, 160th Lean File Milestone!)**:
1. Soft-capped `SWA` (`T = 4, W = 1, i = 2, c = 1, z = ![0,0,0,0], u = ![999, 1, -1, 999],
   V = ![e ![999,999], e ![1,0], e ![-1,0], e ![999,999]]`):
   exact `D_sc = e ![1, 0]`, `‖D_sc‖ = 1`, anti-collapse cap `≤ e² / (e² + 1) < 1`, AND extreme
   outlier `x = 10` gives `1 / cosh 10 ^ 2 ≤ 4 * exp (-20) < 1 / 1000`!
2. `RMSNorm-ε` (`E = EuclideanSpace ℝ (Fin 2), ε = 1, x = e ![1, 0]`):
   orthogonal `v = e ![0, 1]` gives `‖D‖ = 1 / √2`, radial `v = x` gives
   `D = (1 / (2 √2)) • x` and `‖D‖ = 1 / (2 √2) < 1 / √2`! -/
theorem softcap_swa_rmsnorm_a32_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let Win := swaWin (T := 4) 1 2
     let z : Fin 4 → ℝ := ![0, 0, 0, 0]
     let u : Fin 4 → ℝ := ![999, 1, -1, 999]
     let V : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
       ![e ![999, 999], e ![1, 0], e ![-1, 0], e ![999, 999]]
     let zsc : Fin 4 → ℝ := fun k => logitSoftcap27 1 (z k)
     let psc := swaCausalSmax 1 zsc 2
     let w : Fin 4 → ℝ := fun k => (1 / Real.cosh (z k / 1) ^ 2) * u k
     let μsc := ∑ j ∈ Win, psc j * w j
     let Dsc := ∑ j ∈ Win, (psc j * (w j - μsc)) • V j
     HasDerivAt (fun s : ℝ => swaCausalAttnOut 1 (fun k => logitSoftcap27 1 (z k + s * u k)) V 2)
       Dsc 0 ∧
     Dsc = e ![1, 0] ∧
     ‖Dsc‖ = 1 ∧
     (∀ j : Fin 4, psc j ≤ Real.exp 2 / (Real.exp 2 + 1) ∧ Real.exp 2 / (Real.exp 2 + 1) < 1) ∧
     1 / Real.cosh (10 : ℝ) ^ 2 ≤ 4 * Real.exp (-20) ∧
     4 * Real.exp (-20) < (1 : ℝ) / 1000) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let x : EuclideanSpace ℝ (Fin 2) := e ![1, 0]
     let v_orth : EuclideanSpace ℝ (Fin 2) := e ![0, 1]
     let r := Real.sqrt (‖x‖ ^ 2 + (1 : ℝ))
     let D_orth := r⁻¹ • (v_orth - ((r ^ 2)⁻¹ * inner ℝ x v_orth) • x)
     let D_rad := r⁻¹ • (x - ((r ^ 2)⁻¹ * inner ℝ x x) • x)
     ‖D_orth‖ = 1 / Real.sqrt 2 ∧
     D_rad = (1 / (2 * Real.sqrt 2)) • x ∧
     ‖D_rad‖ = 1 / (2 * Real.sqrt 2) ∧
     ‖D_rad‖ < ‖D_orth‖) := by
  refine ⟨?_, ?_⟩
  · intro e Win z u V zsc psc w μsc Dsc
    have hWin : Win = ({1, 2} : Finset (Fin 4)) := by
      ext j; fin_cases j <;> simp [Win, swaWin]
    have hV : ∀ j ∈ Win, ‖V j‖ ≤ (1 : ℝ) := by
      intro j hj; rw [hWin] at hj
      rcases (by simpa using hj : j = 1 ∨ j = 2) with rfl | rfl
      · have hsq : ‖V 1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]
        nlinarith [norm_nonneg (V 1)]
      · have hsq : ‖V 2‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]
        nlinarith [norm_nonneg (V 2)]
    have hth := softcap_swa_score_jacobian_and_damping (T := 4) (d := 2) 1 2 (c := 1) (B_v := 1)
      (κ := 1) (by norm_num) z u V hV (fun j _ => (sech_sq_bounds (z j / 1)).2.1)
    have hzsc0 : ∀ k : Fin 4, zsc k = 0 := fun k => by
      fin_cases k <;> simp [zsc, logitSoftcap27, z, Real.tanh_zero]
    have hZ : ∑ k ∈ Win, Real.exp (zsc k) = 2 := by
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; simp [hzsc0]; norm_num
    have hp1 : psc 1 = 1 / 2 := by
      change swaCausalSmax 1 zsc 2 1 = 1 / 2
      unfold swaCausalSmax
      rw [if_pos (by decide : (2 : Fin 4).val ≤ (1 : Fin 4).val + 1 ∧ (1 : Fin 4).val ≤ (2 : Fin 4).val)]
      change Real.exp (zsc 1) / ∑ k ∈ Win, Real.exp (zsc k) = 1 / 2
      rw [hZ, hzsc0]; simp
    have hp2 : psc 2 = 1 / 2 := by
      change swaCausalSmax 1 zsc 2 2 = 1 / 2
      unfold swaCausalSmax
      rw [if_pos (by decide : (2 : Fin 4).val ≤ (2 : Fin 4).val + 1 ∧ (2 : Fin 4).val ≤ (2 : Fin 4).val)]
      change Real.exp (zsc 2) / ∑ k ∈ Win, Real.exp (zsc k) = 1 / 2
      rw [hZ, hzsc0]; simp
    have hw1 : w 1 = 1 := by simp [w, z, u, Real.cosh_zero]
    have hw2 : w 2 = -1 := by simp [w, z, u, Real.cosh_zero]
    have hμ : μsc = 0 := by
      change ∑ j ∈ Win, psc j * w j = 0
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hp1, hp2, hw1, hw2]; norm_num
    have hD : Dsc = e ![1, 0] := by
      change ∑ j ∈ Win, (psc j * (w j - μsc)) • V j = e ![1, 0]
      rw [hWin, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hp1, hp2, hw1, hw2, hμ]
      ext c; fin_cases c
      · simp [V, e]; norm_num
      · simp [V, e]
    have hDn : ‖Dsc‖ = 1 := by
      rw [hD]
      have hsq : ‖e ![1, 0]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e]
      nlinarith [norm_nonneg (e ![1, 0])]
    have hcard : (Win.card : ℝ) - 1 = 1 := by
      rw [hWin, Finset.card_pair (by decide : (1 : Fin 4) ≠ 2)]; norm_num
    have hcap_lt : Real.exp 2 / (Real.exp 2 + 1) < 1 := by
      rw [div_lt_one (by linarith [Real.exp_pos 2])]; linarith
    have h10 : 1 / Real.cosh (10 : ℝ) ^ 2 ≤ 4 * Real.exp (-20) := by
      simpa only [show |((10 : ℝ))| = 10 by norm_num,
        show -(2 : ℝ) * 10 = -20 by norm_num] using hth.2.2.2.1 10
    have hsmall : 4 * Real.exp (-20) < (1 : ℝ) / 1000 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he20 : (4000 : ℝ) < Real.exp 20 := by
        have hpow : (Real.exp 1) ^ 20 = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
        rw [← hpow]
        have h1 : (2 : ℝ) ^ 20 < (Real.exp 1) ^ 20 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        norm_num at h1 ⊢; linarith
      rw [show (-20 : ℝ) = -(20 : ℝ) by norm_num, Real.exp_neg]
      have hpos : 0 < Real.exp 20 := Real.exp_pos 20
      calc 4 * (Real.exp 20)⁻¹ = 4 / Real.exp 20 := by ring
        _ < 1 / 1000 := by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
    exact ⟨hth.1, hD, hDn, fun j => ⟨by
      have hc1 := hth.2.2.2.2 j
      rw [hcard, show (2 : ℝ) * 1 = 2 by norm_num] at hc1
      exact hc1, hcap_lt⟩, h10, hsmall⟩
  · intro e x v_orth r D_orth D_rad
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x, e]
      nlinarith [norm_nonneg x]
    have hv_norm : ‖v_orth‖ = 1 := by
      have hsq : ‖v_orth‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_orth, e]
      nlinarith [norm_nonneg v_orth]
    have hinner0 : inner ℝ x v_orth = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [x, v_orth, e]
    have hr_eq : r = Real.sqrt 2 := by
      dsimp only [r]; rw [hx_norm]; norm_num
    have horth := (rmsnorm_eps_jacobian_and_contraction (ε := 1) (by norm_num) x v_orth).2.1 hinner0
    have hrad := (rmsnorm_eps_jacobian_and_contraction (ε := 1) (by norm_num) x x).2.2.1 rfl
    have hr3 : r ^ 3 = 2 * Real.sqrt 2 := by
      rw [hr_eq, pow_succ, Real.sq_sqrt (by norm_num)]
    have hDo : ‖D_orth‖ = 1 / Real.sqrt 2 := by
      have h1 : ‖D_orth‖ = ‖v_orth‖ / r := horth.2
      rwa [hv_norm, hr_eq] at h1
    have hDr_eq : D_rad = (1 / (2 * Real.sqrt 2)) • x := by
      have h1 : D_rad = (1 / r ^ 3) • x := hrad.1
      rwa [hr3] at h1
    have hDr_norm : ‖D_rad‖ = 1 / (2 * Real.sqrt 2) := by
      have h1 : ‖D_rad‖ = 1 * ‖x‖ / r ^ 3 := hrad.2.1
      rw [hx_norm, hr3, one_mul] at h1; exact h1
    have hlt : ‖D_rad‖ < ‖D_orth‖ := by
      rw [hDr_norm, hDo]
      have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ (by positivity) hs]; linarith
    exact ⟨hDo, hDr_eq, hDr_norm, hlt⟩

end Witnesses

end TheoryLab.NNSubRiemannian
