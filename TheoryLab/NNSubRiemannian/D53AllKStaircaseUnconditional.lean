import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D52AllKStaircaseDiscreteAndOvershoot

/-!
# D53 (`D-1` | `D40 × D50 × D52`):
# Truly Zero-Hypothesis All-`K` Nonnegativity, `K`-Independent Sublevel Exponential Convergence,
# Unconditional `K = 2` & `K = 3` Global GF Convergence from Exact Zero `w(0) = 0`

Removes the remaining behavioral hypotheses (`hnn`, `hbound`, `htail`) left by `D50` and `D52`
for continuous `C¹` gradient flow on the `K`-staircase (`α = 1`) from `w(0) = 0`:

1. **Universal All-`K` Nonnegativity (`staircase_all_K_gf_nonneg`)**:
   For ALL `K ≥ 1` and ANY `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` with
   `∀ i, 0 ≤ w 0 i` (including `w(0) = 0`), proves `∀ t ≥ 0, ∀ i, 0 ≤ w t i`.

2. **All-`K` Phase-1 Ordering Invariant (`staircase_all_K_gf_phase1_ordering`)**:
   For ALL `K ≥ 1`, `w 0 = 0`, and any `T ≥ 0` with `∀ s ∈ [0, T], w s 0 ≤ 1`:
   `∀ s ∈ [0, T]`, `0 ≤ w s i`, `w s j ≤ w s i` (`i ≤ j`), and `0 ≤ prefixProdW (w s) m ≤ 1`.

3. **`K`-Independent All-`K` Sublevel Global Exponential Convergence (`staircase_all_K_sublevel_global_exp_conv`)**:
   For ALL `K ≥ 1`, ALL `0 < δ < 1`, and ANY `C¹` GF trajectory with `w T₀ ≥ 0` and
   `L(T₀) ≤ δ² / 2`: proves `1 - δ ≤ p_m(t) ≤ 1 + δ`, `0 < w_i(t) ≤ (1 + δ)/(1 - δ)`,
   exact `K`-independent decay `L(t) ≤ L(T₀) * exp(-2 μ (t - T₀))` with
   `μ = (1 - δ)⁴ / (4 (1 + δ)²)`, `L(t) → 0`, and `w(t) → (1, ..., 1)`.

4. **Truly Zero-Hypothesis `K = 2` Global GF Convergence (`staircase_k2_gf_unconditional_d50`)**:
   Eliminates `hnn` from `D52.staircase_k2_gf_discharges_d50`: ONLY `hode` and `w 0 = 0`.

5. **Truly Zero-Hypothesis `K = 3` Global GF Convergence (`staircase_k3_gf_unconditional`)**:
   ONLY `hode` and `w 0 = 0` (ZERO `hnn`, `hbound`, `htail`, `hL_hit`!): via exact polynomial
   barriers `y ≥ x² / 2` on `[0, t₁]` and `z ≥ y² / 3` on `[0, t₂]`, proves `L` enters
   `{L ≤ (19/20)² / 2}` in finite time `T ≤ 120`, then converges exponentially to `(1, 1, 1)`.

6. **Concrete Witness (`d53_staircase_unconditional_witness`)**.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D40Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D52StaircaseFull

namespace TheoryLab.NNSubRiemannian.D53StaircaseUncond

/-! ### 0. Reusable Helpers -/

private lemma hasDerivAt_posPartSq (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, max_self, mul_zero]
    simp only [zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hnn : 0 ≤ max 0 h := le_max_left 0 h
    have hle : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h))]
    nlinarith [sq_abs h]
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun t => t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPartSq_comp {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => (max 0 (f s)) ^ 2) (2 * max 0 (f x) * f') x :=
  (hasDerivAt_posPartSq (f x)).comp x hf

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (a * u)) (a * Real.exp (a * x)) x := by
  have h1 : HasDerivAt (fun u : ℝ => a * u) a x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul a
  exact ((Real.hasDerivAt_exp (a * x)).comp x h1).congr_deriv (by ring)

private lemma prefixProdW_eq_mul_prodExcept {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K)
    (hi : i.val ≤ m) :
    prefixProdW w m = w i * prodExcept w m i := by
  unfold prefixProdW prodExcept
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · intro _ _; rfl

private lemma prefixProdW_step_mul {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi : i.val ≠ 0) :
    prefixProdW w i.val = w i * prefixProdW w (i.val - 1) := by
  unfold prefixProdW
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ i.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle⟩
      have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
    · intro hle
      exact ⟨fun h => by have := congr_arg Fin.val h; omega, by omega⟩
  · intro _ _; rfl

private lemma hasDerivAt_loss_ode {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (t : ℝ) :
    HasDerivAt (fun τ => staircaseLoss (fun _ => 1) (w τ))
      (- ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2) t :=
  (hasDerivAt_staircaseLoss_comp (fun _ => 1) (hode t)).congr_deriv (by
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)

private lemma staircaseLoss_nonincreasing_all_K {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    Antitone (fun t => staircaseLoss (fun _ => 1) (w t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (hasDerivAt_loss_ode hode t).differentiableAt) fun t => ?_
  rw [(hasDerivAt_loss_ode hode t).deriv]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### 1. Universal All-`K` Continuous-GF Nonnegativity (`FULL_TARGET`) -/

/-- **Universal All-`K` Nonnegativity Invariance (`FULL_TARGET`)**:
For ALL `K ≥ 1` and ANY `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` of the `K`-staircase
(`α = 1`) starting with `∀ i, 0 ≤ w 0 i` (including `w 0 = 0`), proves `∀ t ≥ 0, ∀ i, 0 ≤ w t i`. -/
theorem staircase_all_K_gf_nonneg {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, 0 ≤ w 0 i) :
    ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i := by
  intro T hT
  have hcont_i : ∀ i : Fin K, Continuous (fun s => w s i) :=
    fun i => continuous_iff_continuousAt.mpr fun s => (hode s i).continuousAt
  have hbdd_sum : ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ j : Fin K, |w s j| ≤ R := by
    have hcont_s : Continuous (fun s => ∑ j : Fin K, |w s j|) :=
      continuous_finset_sum _ fun j _ => (hcont_i j).abs
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hcont_s.continuousOn
    refine ⟨max 1 (∑ j : Fin K, |w s₀ j|), le_max_left _ _, fun s hs j => ?_⟩
    exact le_trans (Finset.single_le_sum (fun k _ => abs_nonneg (w s k)) (Finset.mem_univ j))
      (le_trans (hs₀ hs) (le_max_right _ _))
  obtain ⟨R, hR1, hRbd⟩ := hbdd_sum
  have hR0 : 0 ≤ R := by linarith
  set C : ℝ := (K : ℝ) ^ 2 * (1 + R ^ K) * R ^ K
  let N : ℝ → ℝ := fun s => ∑ i : Fin K, (max 0 (-w s i)) ^ 2
  let E : ℝ → ℝ := fun s => Real.exp (-(C * s)) * N s
  have hNd : ∀ s : ℝ, HasDerivAt N
      (∑ i : Fin K, 2 * max 0 (-w s i) * (-(stairNegGrad (fun _ => 1) (w s) i))) s := fun s =>
    HasDerivAt.fun_sum fun i _ => hasDerivAt_posPartSq_comp (hode s i).neg
  have hEd : ∀ s : ℝ, HasDerivAt E
      (Real.exp (-(C * s)) *
        ((∑ i : Fin K, 2 * max 0 (-w s i) * (-(stairNegGrad (fun _ => 1) (w s) i))) - C * N s)) s := by
    intro s
    have he : HasDerivAt (fun u => Real.exp (-(C * u))) (-C * Real.exp (-(C * s))) s := by
      simpa only [neg_mul] using hasDerivAt_exp_mul (-C) s
    exact (he.mul (hNd s)).congr_deriv (by ring)
  have hprod_abs : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (S : Finset (Fin K)),
      |∏ j ∈ S, w s j| ≤ R ^ S.card := fun s hs S => by
    rw [Finset.abs_prod]
    calc ∏ j ∈ S, |w s j| ≤ ∏ _j ∈ S, R :=
          Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hRbd s hs j)
      _ = R ^ S.card := by simp
  have hanti : AntitoneOn E (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s _ => (hEd s).continuousAt.continuousWithinAt)
      (fun s _ => (hEd s).differentiableAt.differentiableWithinAt) fun s hs => by
        have hsI : s ∈ Set.Icc 0 T := interior_subset hs
        rw [(hEd s).deriv]
        have hsum_le :
            ∑ i : Fin K, 2 * max 0 (-w s i) * (-(stairNegGrad (fun _ => 1) (w s) i)) ≤ C * N s := by
          have hterm : ∀ i : Fin K,
              2 * max 0 (-w s i) * (-(stairNegGrad (fun _ => 1) (w s) i)) ≤
                (K : ℝ) * (1 + R ^ K) * R ^ K * N s := fun i => by
            by_cases hi : 0 ≤ w s i
            · rw [max_eq_left (by linarith)]; simp only [mul_zero, zero_mul]
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · push_neg at hi
              rw [max_eq_right (by linarith)]
              unfold stairNegGrad
              rw [← Finset.sum_filter, ← Finset.sum_neg_distrib, Finset.mul_sum]
              have hcard_le : (Finset.univ.filter (fun m : Fin K => i.val ≤ m.val)).card ≤ K :=
                le_trans (Finset.card_le_univ _) (by simp)
              calc ∑ m ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val),
                      2 * -w s i * -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i)
                  ≤ ∑ _m ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val),
                      (1 + R ^ K) * R ^ K * N s := by
                    apply Finset.sum_le_sum; intro m hm
                    have him : i.val ≤ m.val := (Finset.mem_filter.mp hm).2
                    set Sm := Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)
                    by_cases hall : ∀ j ∈ Sm, 0 ≤ w s j
                    · have hq_nn : 0 ≤ prodExcept (w s) m.val i := by
                        unfold prodExcept; rw [← Finset.prod_filter]
                        exact Finset.prod_nonneg fun j hj => hall j hj
                      have hp_np : prefixProdW (w s) m.val ≤ 0 := by
                        rw [prefixProdW_eq_mul_prodExcept (w s) m.val i him]
                        exact mul_nonpos_of_nonpos_of_nonneg hi.le hq_nn
                      have hLHS : 2 * -w s i * -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i) ≤ 0 := by
                        have : 0 ≤ (1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i :=
                          mul_nonneg (by linarith) hq_nn
                        nlinarith
                      exact le_trans hLHS (mul_nonneg (by positivity)
                        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                    · push_neg at hall
                      obtain ⟨j, hjS, hjneg⟩ := hall
                      have hji : j ≠ i := (Finset.mem_filter.mp hjS).2.2
                      have hq_abs : |prodExcept (w s) m.val i| ≤ (-w s j) * R ^ K := by
                        unfold prodExcept
                        rw [← Finset.prod_filter]
                        change |∏ k ∈ Sm, w s k| ≤ (-w s j) * R ^ K
                        rw [← Finset.mul_prod_erase Sm (fun k => w s k) hjS, abs_mul, abs_of_neg hjneg]
                        have hcard : (Sm.erase j).card ≤ K := le_trans (Finset.card_le_univ _) (by simp)
                        exact mul_le_mul_of_nonneg_left
                          (le_trans (hprod_abs s hsI (Sm.erase j)) (pow_le_pow_right₀ hR1 hcard))
                          (by linarith)
                      have hp_abs : |1 - prefixProdW (w s) m.val| ≤ 1 + R ^ K := by
                        have hcard : (Finset.univ.filter (fun k : Fin K => k.val ≤ m.val)).card ≤ K :=
                          le_trans (Finset.card_le_univ _) (by simp)
                        have h2 : |prefixProdW (w s) m.val| ≤ R ^ K := by
                          unfold prefixProdW; rw [← Finset.prod_filter]
                          exact le_trans (hprod_abs s hsI _) (pow_le_pow_right₀ hR1 hcard)
                        exact le_trans (abs_sub _ _) (by simp; linarith)
                      have hpair : 2 * (-w s i) * (-w s j) ≤ N s := by
                        have hsum_pair : ∑ k ∈ ({i, j} : Finset (Fin K)), (max 0 (-w s k)) ^ 2 ≤ N s :=
                          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
                        rw [Finset.sum_pair hji.symm, max_eq_right (by linarith : 0 ≤ -w s i),
                            max_eq_right (by linarith : 0 ≤ -w s j)] at hsum_pair
                        nlinarith [sq_nonneg ((-w s i) - (-w s j))]
                      have hprod_le : -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i) ≤
                          (1 + R ^ K) * ((-w s j) * R ^ K) :=
                        calc -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i)
                            ≤ |(1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i| := neg_le_abs _
                          _ = |1 - prefixProdW (w s) m.val| * |prodExcept (w s) m.val i| := abs_mul _ _
                          _ ≤ (1 + R ^ K) * ((-w s j) * R ^ K) :=
                              mul_le_mul hp_abs hq_abs (abs_nonneg _) (by positivity)
                      calc 2 * -w s i * -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i)
                          ≤ 2 * -w s i * ((1 + R ^ K) * ((-w s j) * R ^ K)) :=
                            mul_le_mul_of_nonneg_left hprod_le (by linarith)
                        _ = (1 + R ^ K) * R ^ K * (2 * (-w s i) * (-w s j)) := by ring
                        _ ≤ (1 + R ^ K) * R ^ K * N s :=
                            mul_le_mul_of_nonneg_left hpair (by positivity)
                _ = ((Finset.univ.filter (fun m : Fin K => i.val ≤ m.val)).card : ℝ) *
                      ((1 + R ^ K) * R ^ K * N s) := by simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (K : ℝ) * ((1 + R ^ K) * R ^ K * N s) :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
                      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
                _ = (K : ℝ) * (1 + R ^ K) * R ^ K * N s := by ring
          calc ∑ i : Fin K, 2 * max 0 (-w s i) * (-(stairNegGrad (fun _ => 1) (w s) i))
              ≤ ∑ _i : Fin K, (K : ℝ) * (1 + R ^ K) * R ^ K * N s :=
                Finset.sum_le_sum fun i _ => hterm i
            _ = (K : ℝ) * ((K : ℝ) * (1 + R ^ K) * R ^ K * N s) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ = C * N s := by dsimp only [C]; ring
        nlinarith [Real.exp_pos (-(C * s))]
  have hle := hanti (Set.left_mem_Icc.mpr hT) (Set.right_mem_Icc.mpr hT) hT
  have hN0 : N 0 = 0 := Finset.sum_eq_zero fun i _ => by
    rw [max_eq_left (by linarith [hw0 i])]; norm_num
  have hE0 : E 0 = 0 := by dsimp only [E]; rw [hN0, mul_zero]
  rw [hE0] at hle
  have hNT_zero : N T = 0 := le_antisymm
    (by dsimp only [E] at hle; nlinarith [Real.exp_pos (-(C * T))])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (max 0 (-w T j)))).mp
    hNT_zero i (Finset.mem_univ i)
  linarith [le_max_right 0 (-w T i), sq_eq_zero_iff.mp hi0]

/-! ### 2. All-`K` Phase-1 Ordering Invariant (`FULL_TARGET`) -/

/-- **All-`K` Phase-1 Monotone Ordering Invariant (`FULL_TARGET`)**:
For ALL `K ≥ 1` and ANY `C¹` GF trajectory from `w(0) = 0`: on any `[0, T]` where `w s 0 ≤ 1`,
`0 ≤ w_{K-1} ≤ ⋯ ≤ w₁ ≤ w₀ ≤ 1` and `0 ≤ prefixProdW (w s) m ≤ 1`. -/
theorem staircase_all_K_gf_phase1_ordering {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ i : Fin K, 0 ≤ w s i ∧ w s i ≤ 1) ∧
      (∀ i j : Fin K, i.val ≤ j.val → w s j ≤ w s i) ∧
      (∀ m : ℕ, 0 ≤ prefixProdW (w s) m ∧ prefixProdW (w s) m ≤ 1) := by
  have hnn : ∀ s ≥ 0, ∀ i : Fin K, 0 ≤ w s i :=
    staircase_all_K_gf_nonneg hode (fun i => by rw [hw0 i])
  have hbal_ind : ∀ k : ℕ,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        (∀ j : Fin K, j.val ≤ k → w s j ≤ 1) ∧
        (∀ h : k < K, prefixProdW (w s) k ≤ 1) ∧
        (∀ i j : Fin K, i.val ≤ j.val → j.val ≤ k → w s j ≤ w s i) := by
    intro k; induction k with
    | zero =>
      intro s hs
      have hle1 : ∀ j : Fin K, j.val ≤ 0 → w s j ≤ 1 := fun j hj => by
        have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have : j = ⟨0, hK⟩ := Fin.ext (by change j.val = 0; omega)
        rw [this]; exact hw0_le1 s hs hK
      refine ⟨hle1, fun hk => ?_, fun i j hij hjk => by
        have : i = j := Fin.ext (by omega); rw [this]⟩
      unfold prefixProdW; rw [← Finset.prod_filter]
      exact Finset.prod_le_one (fun j _ => hnn s hs.1 j)
        (fun j hj => hle1 j (Finset.mem_filter.mp hj).2)
    | succ k ih =>
      intro s hs
      have hord_step : ∀ hsk : k + 1 < K, ∀ u ∈ Set.Icc (0 : ℝ) T,
          w u ⟨k + 1, hsk⟩ ≤ w u ⟨k, Nat.lt_of_succ_lt hsk⟩ := fun hsk u hu => by
        have hk : k < K := Nat.lt_of_succ_lt hsk
        have hd_bal : ∀ τ : ℝ, HasDerivAt (fun t => w t ⟨k, hk⟩ ^ 2 - w t ⟨k + 1, hsk⟩ ^ 2)
            (2 * (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k) τ := fun τ => by
          have h1 : HasDerivAt (fun t => w t ⟨k, hk⟩ ^ 2)
              (2 * w τ ⟨k, hk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k, hk⟩) τ :=
            ((hode τ ⟨k, hk⟩).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
          have h2 : HasDerivAt (fun t => w t ⟨k + 1, hsk⟩ ^ 2)
              (2 * w τ ⟨k + 1, hsk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k + 1, hsk⟩) τ :=
            ((hode τ ⟨k + 1, hsk⟩).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
          refine (h1.sub h2).congr_deriv ?_
          have hbal := staircase_adj_balance_diff (fun _ => 1) (w τ) ⟨k, hk⟩ hsk
          change w τ ⟨k, hk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k, hk⟩ -
              w τ ⟨k + 1, hsk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k + 1, hsk⟩ =
            (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k at hbal
          linarith
        have hmono : MonotoneOn (fun t => w t ⟨k, hk⟩ ^ 2 - w t ⟨k + 1, hsk⟩ ^ 2) (Set.Icc 0 T) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
            (fun τ _ => (hd_bal τ).continuousAt.continuousWithinAt)
            (fun τ _ => (hd_bal τ).differentiableAt.differentiableWithinAt) fun τ hτ => by
              have hτI : τ ∈ Set.Icc 0 T := interior_subset hτ
              rw [(hd_bal τ).deriv]
              have hp_le : prefixProdW (w τ) k ≤ 1 := (ih τ hτI).2.1 hk
              have hp_nn : 0 ≤ prefixProdW (w τ) k := prefixProdW_nonneg_of_nonneg (hnn τ hτI.1) k
              nlinarith
        have hle := hmono (Set.left_mem_Icc.mpr hT) hu hu.1
        simp only [hw0] at hle
        nlinarith [hnn u hu.1 ⟨k, hk⟩, hnn u hu.1 ⟨k + 1, hsk⟩]
      have hle1 : ∀ j : Fin K, j.val ≤ k + 1 → w s j ≤ 1 := fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
        · have hk : k < K := by omega
          have hsk : k + 1 < K := by omega
          have hje : j = ⟨k + 1, hsk⟩ := Fin.ext hjeq
          exact le_trans (by rw [hje]; exact hord_step hsk s hs)
            ((ih s hs).1 ⟨k, hk⟩ (le_refl k))
        · exact (ih s hs).1 j (Nat.lt_succ_iff.mp hjlt)
      refine ⟨hle1, fun _ => ?_, fun i j hij hjk => ?_⟩
      · unfold prefixProdW; rw [← Finset.prod_filter]
        exact Finset.prod_le_one (fun j _ => hnn s hs.1 j)
          (fun j hj => hle1 j (Finset.mem_filter.mp hj).2)
      · rcases Nat.eq_or_lt_of_le hjk with hjeq | hjlt
        · rcases Nat.eq_or_lt_of_le hij with hieq | hilt
          · have : i = j := Fin.ext hieq; rw [this]
          · have hk : k < K := by omega
            have hsk : k + 1 < K := by omega
            have hje : j = ⟨k + 1, hsk⟩ := Fin.ext hjeq
            have h1 : w s j ≤ w s ⟨k, hk⟩ := by rw [hje]; exact hord_step hsk s hs
            exact le_trans h1 ((ih s hs).2.2 i ⟨k, hk⟩ (by change i.val ≤ k; omega) (le_refl k))
        · exact (ih s hs).2.2 i j hij (Nat.lt_succ_iff.mp hjlt)
  intro s hs
  refine ⟨fun i => ⟨hnn s hs.1 i, (hbal_ind i.val s hs).1 i (le_refl _)⟩,
    fun i j hij => (hbal_ind j.val s hs).2.2 i j hij (le_refl _),
    fun m => ⟨prefixProdW_nonneg_of_nonneg (hnn s hs.1) m, by
      unfold prefixProdW; rw [← Finset.prod_filter]
      exact Finset.prod_le_one (fun j _ => hnn s hs.1 j)
        (fun j _ => (hbal_ind j.val s hs).1 j (le_refl _))⟩⟩

/-! ### 3. `K`-Independent All-`K` Sublevel Global Exponential Convergence -/

set_option maxHeartbeats 400000 in
/-- **All-`K`, `K`-Independent Sublevel Global Exponential Convergence (`FULL_TARGET`)**:
For ALL `K ≥ 1`, ALL `0 < δ < 1`, and ANY `C¹` GF trajectory `w` with `w T₀ ≥ 0` and
`L(T₀) ≤ δ² / 2`: proves `1 - δ ≤ p_m(t) ≤ 1 + δ`, `0 < w_i(t) ≤ (1 + δ)/(1 - δ)`,
`L(t) ≤ L(T₀) * exp(-2 μ (t - T₀))` with `μ = (1 - δ)⁴ / (4 (1 + δ)²)`, `L(t) → 0`,
and `w(t) → (1, ..., 1)`. -/
theorem staircase_all_K_sublevel_global_exp_conv {K : ℕ} {w : ℝ → Fin K → ℝ} {δ T₀ : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hL_init : staircaseLoss (fun _ => 1) (w T₀) ≤ δ ^ 2 / 2)
    (hw_nn0 : ∀ i : Fin K, 0 ≤ w T₀ i) :
    let μ : ℝ := (1 - δ) ^ 4 / (4 * (1 + δ) ^ 2)
    0 < μ ∧
    (∀ t ≥ T₀, ∀ m : Fin K, 1 - δ ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val ≤ 1 + δ) ∧
    (∀ t ≥ T₀, ∀ i : Fin K, 0 < w t i ∧ w t i ≤ (1 + δ) / (1 - δ)) ∧
    (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
      staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) := by
  intro μ
  have h1m : 0 < 1 - δ := by linarith
  have h1p : 0 < 1 + δ := by linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hL_anti := staircaseLoss_nonincreasing_all_K hode
  have hL_le : ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤ δ ^ 2 / 2 :=
    fun t ht => le_trans (hL_anti ht) hL_init
  have hp_band : ∀ t ≥ T₀, ∀ m : Fin K,
      1 - δ ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val ≤ 1 + δ := fun t ht m => by
    have hsq : (1 - prefixProdW (w t) m.val) ^ 2 ≤ δ ^ 2 := by
      have h1 := Finset.single_le_sum (f := fun j : Fin K => (1 - prefixProdW (w t) j.val) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      have h2 := hL_le t ht; unfold staircaseLoss at h2
      have hsum_eq : ∑ j : Fin K, (prefixProdW (w t) j.val - 1) ^ 2 =
          ∑ j : Fin K, (1 - prefixProdW (w t) j.val) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq] at h2; dsimp only at h1; linarith
    have habs : |1 - prefixProdW (w t) m.val| ≤ δ := by
      rw [← sq_abs] at hsq; nlinarith [abs_nonneg (1 - prefixProdW (w t) m.val)]
    have := abs_le.mp habs; constructor <;> linarith
  have hnn : ∀ t ≥ T₀, ∀ i : Fin K, 0 ≤ w t i := fun t ht => by
    have h := staircase_all_K_gf_nonneg (w := fun s => w (T₀ + s))
      (fun s i => ((hode (T₀ + s) i).comp s ((hasDerivAt_id s).const_add T₀)).congr_deriv (by ring))
      (fun i => by simpa using hw_nn0 i) (t - T₀) (by linarith)
    simpa [add_sub_cancel] using h
  have hw_ratio : ∀ t ≥ T₀, ∀ i : Fin K,
      (1 - δ) / (1 + δ) ≤ w t i ∧ w t i ≤ (1 + δ) / (1 - δ) := fun t ht i => by
    by_cases hi0 : i.val = 0
    · have hp0 : prefixProdW (w t) i.val = w t i := by
        unfold prefixProdW; rw [← Finset.prod_filter, Finset.prod_eq_single i]
        · intro j hj hne
          have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
          exact absurd (Fin.ext (by omega : j.val = i.val)) hne
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl i.val⟩) h
      obtain ⟨hlo, hhi⟩ := hp_band t ht i; rw [hp0] at hlo hhi
      exact ⟨le_trans (div_le_self h1m.le (by linarith)) hlo,
        le_trans hhi ((le_div_iff₀ h1m).mpr (by nlinarith))⟩
    · let ip : Fin K := ⟨i.val - 1, by omega⟩
      have hfac := prefixProdW_step_mul (w t) i hi0
      obtain ⟨hlo_i, hhi_i⟩ := hp_band t ht i
      obtain ⟨hlo_p, hhi_p⟩ := hp_band t ht ip
      rw [hfac] at hlo_i hhi_i
      have hnn_i := hnn t ht i
      exact ⟨(div_le_iff₀ h1p).mpr (by nlinarith), (le_div_iff₀ h1m).mpr (by nlinarith)⟩
  have hpl : ∀ t ≥ T₀,
      2 * μ * staircaseLoss (fun _ => 1) (w t) ≤
        ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2 := fun t ht => by
    set M : ℝ := (1 + δ) / (1 - δ)
    have hM_pos : 0 < M := div_pos h1p h1m
    have hterm_sq : ∀ i : Fin K,
        (1 - prefixProdW (w t) i.val) ^ 2 ≤
          2 * (M / (1 - δ)) ^ 2 *
            ((stairNegGrad (fun _ => 1) (w t) i) ^ 2 +
              if h : i.val + 1 < K then (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, h⟩) ^ 2 else 0) := by
      intro i
      obtain ⟨hlo_p, _⟩ := hp_band t ht i
      have hwi_hi : w t i ≤ M := (hw_ratio t ht i).2
      have hwi_nn : 0 ≤ w t i := hnn t ht i
      by_cases hs : i.val + 1 < K
      · rw [dif_pos hs]
        have hdiff := staircase_adj_balance_diff (fun _ => 1) (w t) i hs
        change w t i * stairNegGrad (fun _ => 1) (w t) i -
            w t ⟨i.val + 1, hs⟩ * stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩ =
          (1 - prefixProdW (w t) i.val) * prefixProdW (w t) i.val at hdiff
        have hwn_hi : w t ⟨i.val + 1, hs⟩ ≤ M := (hw_ratio t ht ⟨i.val + 1, hs⟩).2
        have hwn_nn : 0 ≤ w t ⟨i.val + 1, hs⟩ := hnn t ht ⟨i.val + 1, hs⟩
        have h1 : |1 - prefixProdW (w t) i.val| * (1 - δ) ≤
            M * (|stairNegGrad (fun _ => 1) (w t) i| +
              |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|) :=
          calc |1 - prefixProdW (w t) i.val| * (1 - δ)
              ≤ |1 - prefixProdW (w t) i.val| * |prefixProdW (w t) i.val| := by
                rw [abs_of_pos (lt_of_lt_of_le h1m hlo_p)]
                exact mul_le_mul_of_nonneg_left hlo_p (abs_nonneg _)
            _ = |w t i * stairNegGrad (fun _ => 1) (w t) i -
                  w t ⟨i.val + 1, hs⟩ * stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩| := by
                rw [← abs_mul, hdiff]
            _ ≤ |w t i * stairNegGrad (fun _ => 1) (w t) i| +
                  |w t ⟨i.val + 1, hs⟩ * stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩| :=
                abs_sub _ _
            _ = w t i * |stairNegGrad (fun _ => 1) (w t) i| +
                  w t ⟨i.val + 1, hs⟩ * |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hwi_nn, abs_of_nonneg hwn_nn]
            _ ≤ M * (|stairNegGrad (fun _ => 1) (w t) i| +
                  |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|) := by
                have ha := mul_le_mul_of_nonneg_right hwi_hi (abs_nonneg (stairNegGrad (fun _ => 1) (w t) i))
                have hb := mul_le_mul_of_nonneg_right hwn_hi (abs_nonneg (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩))
                linarith
        have hsq1 : (1 - prefixProdW (w t) i.val) ^ 2 * (1 - δ) ^ 2 ≤
            M ^ 2 * (|stairNegGrad (fun _ => 1) (w t) i| +
              |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|) ^ 2 := by
          rw [← sq_abs (1 - prefixProdW (w t) i.val)]
          have hsq' : (|1 - prefixProdW (w t) i.val| * (1 - δ)) ^ 2 ≤
              (M * (|stairNegGrad (fun _ => 1) (w t) i| +
                |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|)) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h1m.le) h1 2
          linarith
        have hcs : (|stairNegGrad (fun _ => 1) (w t) i| +
            |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|) ^ 2 ≤
            2 * ((stairNegGrad (fun _ => 1) (w t) i) ^ 2 +
              (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩) ^ 2) := by
          nlinarith [sq_nonneg (|stairNegGrad (fun _ => 1) (w t) i| -
            |stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩|),
            sq_abs (stairNegGrad (fun _ => 1) (w t) i),
            sq_abs (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, hs⟩)]
        rw [div_pow]; field_simp [h1m.ne']; nlinarith
      · rw [dif_neg hs, add_zero]
        have hlast : stairNegGrad (fun _ => 1) (w t) i =
            (1 - prefixProdW (w t) i.val) * prodExcept (w t) i.val i := by
          unfold stairNegGrad; rw [← Finset.sum_filter, Finset.sum_eq_single i]
          · intro m hm hne
            have hle : i.val ≤ m.val := (Finset.mem_filter.mp hm).2
            exact absurd (Fin.ext (by have := m.isLt; omega : m.val = i.val)) hne
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl i.val⟩) h
        have hmul : w t i * stairNegGrad (fun _ => 1) (w t) i =
            (1 - prefixProdW (w t) i.val) * prefixProdW (w t) i.val := by
          rw [hlast, prefixProdW_eq_mul_prodExcept (w t) i.val i (le_refl _)]; ring
        have h1 : |1 - prefixProdW (w t) i.val| * (1 - δ) ≤
            M * |stairNegGrad (fun _ => 1) (w t) i| :=
          calc |1 - prefixProdW (w t) i.val| * (1 - δ)
              ≤ |1 - prefixProdW (w t) i.val| * |prefixProdW (w t) i.val| := by
                rw [abs_of_pos (lt_of_lt_of_le h1m hlo_p)]
                exact mul_le_mul_of_nonneg_left hlo_p (abs_nonneg _)
            _ = w t i * |stairNegGrad (fun _ => 1) (w t) i| := by
                rw [← abs_mul, ← hmul, abs_mul, abs_of_nonneg hwi_nn]
            _ ≤ M * |stairNegGrad (fun _ => 1) (w t) i| :=
                mul_le_mul_of_nonneg_right hwi_hi (abs_nonneg _)
        have hsq1 : (1 - prefixProdW (w t) i.val) ^ 2 * (1 - δ) ^ 2 ≤
            M ^ 2 * (stairNegGrad (fun _ => 1) (w t) i) ^ 2 := by
          rw [← sq_abs (1 - prefixProdW (w t) i.val), ← sq_abs (stairNegGrad (fun _ => 1) (w t) i)]
          have hsq' : (|1 - prefixProdW (w t) i.val| * (1 - δ)) ^ 2 ≤
              (M * |stairNegGrad (fun _ => 1) (w t) i|) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h1m.le) h1 2
          linarith
        rw [div_pow]; field_simp [h1m.ne']; nlinarith
    have hsum_shift :
        ∑ i : Fin K,
          (if h : i.val + 1 < K then (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, h⟩) ^ 2 else 0) ≤
        ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2 := by
      classical
      let g := fun j : Fin K => (stairNegGrad (fun _ => 1) (w t) j) ^ 2
      let f : Fin K → Fin K := fun i => if h : i.val + 1 < K then ⟨i.val + 1, h⟩ else i
      calc ∑ i : Fin K, (if h : i.val + 1 < K then g ⟨i.val + 1, h⟩ else 0)
          = ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val + 1 < K), g (f i) := by
              rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro i _
              by_cases h : i.val + 1 < K <;> simp [f, h]
        _ = ∑ j ∈ (Finset.univ.filter (fun i : Fin K => i.val + 1 < K)).image f, g j := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              have ha' : a.val + 1 < K := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb' : b.val + 1 < K := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              dsimp only [f] at hab; rw [dif_pos ha', dif_pos hb'] at hab
              have hval := congr_arg Fin.val hab; dsimp only at hval; exact Fin.ext (by omega)
        _ ≤ ∑ j : Fin K, g j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm_sq i
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hcoef : 4 * (M / (1 - δ)) ^ 2 * μ = 1 := by
      dsimp only [μ, M]; field_simp [h1m.ne', h1p.ne']
    have hsum_le : ∑ i : Fin K, (1 - prefixProdW (w t) i.val) ^ 2 ≤
        4 * (M / (1 - δ)) ^ 2 * ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2 := by
      have hc0 : 0 ≤ 2 * (M / (1 - δ)) ^ 2 := by positivity
      calc ∑ i : Fin K, (1 - prefixProdW (w t) i.val) ^ 2
          ≤ 2 * (M / (1 - δ)) ^ 2 *
              (∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2 +
                ∑ i : Fin K, if h : i.val + 1 < K then (stairNegGrad (fun _ => 1) (w t) ⟨i.val + 1, h⟩) ^ 2 else 0) := hsum
        _ ≤ 2 * (M / (1 - δ)) ^ 2 *
              (∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2 +
                ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_shift) hc0
        _ = 4 * (M / (1 - δ)) ^ 2 * ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2 := by ring
    unfold staircaseLoss
    have hsum_eq : ∑ i : Fin K, (prefixProdW (w t) i.val - 1) ^ 2 =
        ∑ i : Fin K, (1 - prefixProdW (w t) i.val) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq]
    calc 2 * μ * ((1 / 2 : ℝ) * ∑ i : Fin K, (1 - prefixProdW (w t) i.val) ^ 2)
        = μ * ∑ i : Fin K, (1 - prefixProdW (w t) i.val) ^ 2 := by ring
      _ ≤ μ * (4 * (M / (1 - δ)) ^ 2 * ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le hμ_pos.le
      _ = (4 * (M / (1 - δ)) ^ 2 * μ) * ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2 := by ring
      _ = ∑ j : Fin K, (stairNegGrad (fun _ => 1) (w t) j) ^ 2 := by rw [hcoef, one_mul]
  have hL_exp : ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
      staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀))) := fun t ht => by
    let E := fun s => Real.exp (2 * μ * (s - T₀)) * staircaseLoss (fun _ => 1) (w s)
    have hEd : ∀ s : ℝ, HasDerivAt E
        (Real.exp (2 * μ * (s - T₀)) *
          (2 * μ * staircaseLoss (fun _ => 1) (w s) -
            ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w s) i) ^ 2)) s := fun s => by
      have hlin : HasDerivAt (fun u : ℝ => 2 * μ * (u - T₀)) (2 * μ) s := by
        simpa only [mul_one] using ((hasDerivAt_id s).sub_const T₀).const_mul (2 * μ)
      have hhe : HasDerivAt (fun u => Real.exp (2 * μ * (u - T₀)))
          (2 * μ * Real.exp (2 * μ * (s - T₀))) s :=
        hlin.exp.congr_deriv (by ring)
      exact (hhe.mul (hasDerivAt_loss_ode hode s)).congr_deriv (by ring)
    have hanti : AntitoneOn E (Set.Ici T₀) :=
      antitoneOn_of_deriv_nonpos (convex_Ici T₀)
        (fun s _ => (hEd s).continuousAt.continuousWithinAt)
        (fun s _ => (hEd s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hEd s).deriv]
          have hpl_s := hpl s (interior_subset hs)
          nlinarith [Real.exp_pos (2 * μ * (s - T₀))]
    have hle := hanti Set.left_mem_Ici ht ht
    dsimp only [E] at hle; simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(2 * μ * (t - T₀)))).le
    have hinv : Real.exp (2 * μ * (t - T₀)) * Real.exp (-(2 * μ * (t - T₀))) = 1 := by
      rw [← Real.exp_add]; simp
    calc staircaseLoss (fun _ => 1) (w t)
        = Real.exp (2 * μ * (t - T₀)) * staircaseLoss (fun _ => 1) (w t) *
            Real.exp (-(2 * μ * (t - T₀))) := by
          rw [mul_assoc, mul_comm (staircaseLoss (fun _ => 1) (w t)), ← mul_assoc, hinv, one_mul]
      _ ≤ staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀))) := hmul
  have hL_lim : Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Filter.eventually_of_mem (Filter.eventually_ge_atTop T₀) fun t _ => by
        unfold staircaseLoss
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun (j : Fin K) _ => sq_nonneg (prefixProdW (w t) j.val - (fun _ => 1) j)))
      (Filter.eventually_of_mem (Filter.eventually_ge_atTop T₀) hL_exp) ?_
    have h1 : Tendsto (fun t : ℝ => -(2 * μ * (t - T₀))) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (by
        have hsub : Tendsto (fun t : ℝ => t - T₀) atTop atTop := by
          simpa only [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -T₀))
        exact hsub.const_mul_atTop (by positivity))
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (staircaseLoss (fun _ => 1) (w T₀))
  have hp_lim : ∀ m : Fin K, Tendsto (fun t => prefixProdW (w t) m.val) atTop (𝓝 1) := fun m => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hL_lim.eventually (Iio_mem_nhds (show 0 < ε ^ 2 / 2 by positivity)))
    refine ⟨T, fun t ht => ?_⟩
    have hsq : (1 - prefixProdW (w t) m.val) ^ 2 ≤ 2 * staircaseLoss (fun _ => 1) (w t) := by
      unfold staircaseLoss
      have hsum_eq : ∑ j : Fin K, (prefixProdW (w t) j.val - 1) ^ 2 =
          ∑ j : Fin K, (1 - prefixProdW (w t) j.val) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq]
      have hs := Finset.single_le_sum (f := fun j : Fin K => (1 - prefixProdW (w t) j.val) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      dsimp only at hs; linarith
    rw [Real.dist_eq, abs_sub_comm]
    nlinarith [sq_abs (1 - prefixProdW (w t) m.val), abs_nonneg (1 - prefixProdW (w t) m.val), hT t ht]
  have hw_lim : ∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1) := fun i => by
    by_cases hi0 : i.val = 0
    · have heq : ∀ t, w t i = prefixProdW (w t) i.val := fun t => by
        unfold prefixProdW; rw [← Finset.prod_filter, Finset.prod_eq_single i]
        · intro j hj hne
          have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
          exact absurd (Fin.ext (by omega : j.val = i.val)) hne
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl i.val⟩) h
      simpa only [← heq] using hp_lim i
    · let ip : Fin K := ⟨i.val - 1, by omega⟩
      have hev : ∀ᶠ t in atTop, w t i = prefixProdW (w t) i.val / prefixProdW (w t) ip.val :=
        Filter.eventually_of_mem (Filter.eventually_ge_atTop T₀) fun t ht => by
          have hp_pos : 0 < prefixProdW (w t) ip.val := lt_of_lt_of_le h1m (hp_band t ht ip).1
          rw [prefixProdW_step_mul (w t) i hi0]; dsimp only [ip] at hp_pos ⊢; field_simp [hp_pos.ne']
      refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      simpa using (hp_lim i).div (hp_lim ip) one_ne_zero
  exact ⟨hμ_pos, hp_band,
    fun t ht i => ⟨lt_of_lt_of_le (div_pos h1m h1p) (hw_ratio t ht i).1, (hw_ratio t ht i).2⟩,
    hL_exp, hL_lim, hw_lim⟩

/-! ### 4. Truly Zero-Hypothesis `K = 2` Global GF Convergence (Removes `hnn` from `D52`) -/

/-- **Truly Zero-Hypothesis `K = 2` Continuous-GF Global Convergence (`FULL_TARGET`)**:
Eliminates `hnn`, `hbound`, and `htail` completely! ONLY `hode` and `w(0) = 0`. -/
theorem staircase_k2_gf_unconditional_d50 {w : ℝ → Fin 2 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 2, w 0 i = 0) :
    (∀ t ≥ 0, 0 ≤ w t 0 ∧ w t 0 ≤ 5 / 4 ∧ 0 ≤ w t 1 ∧ w t 1 ≤ 5 / 4 ∧
      prefixProdW (w t) 1 ≤ 1) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧
      staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
      (∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun t => w t i) atTop (𝓝 1))) := by
  have hnn := staircase_all_K_gf_nonneg hode (fun i => by rw [hw0 i])
  obtain ⟨hbd, hconv⟩ := staircase_k2_gf_discharges_d50 hode hw0 hnn
  exact ⟨fun t ht => ⟨hnn t ht 0, (hbd t ht).1, hnn t ht 1, (hbd t ht).2.1, (hbd t ht).2.2⟩, hconv⟩

/-! ### 5. Truly Zero-Hypothesis `K = 3` Global GF Convergence (`FULL_TARGET`) -/

private lemma k3_grad_exact (w : Fin 3 → ℝ) :
    stairNegGrad (fun _ => 1) w 0 =
      (1 - w 0) + w 1 * (1 - w 0 * w 1) + w 1 * w 2 * (1 - w 0 * w 1 * w 2) ∧
    stairNegGrad (fun _ => 1) w 1 =
      w 0 * (1 - w 0 * w 1) + w 0 * w 2 * (1 - w 0 * w 1 * w 2) ∧
    stairNegGrad (fun _ => 1) w 2 =
      w 0 * w 1 * (1 - w 0 * w 1 * w 2) ∧
    prefixProdW w 0 = w 0 ∧
    prefixProdW w 1 = w 0 * w 1 ∧
    prefixProdW w 2 = w 0 * w 1 * w 2 := by
  have hp0 : prefixProdW w 0 = w 0 := by unfold prefixProdW; rw [Fin.prod_univ_three]; simp
  have hp1 : prefixProdW w 1 = w 0 * w 1 := by unfold prefixProdW; rw [Fin.prod_univ_three]; simp
  have hp2 : prefixProdW w 2 = w 0 * w 1 * w 2 := by unfold prefixProdW; rw [Fin.prod_univ_three]; simp
  have hpe00 : prodExcept w 0 0 = 1 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  have hpe10 : prodExcept w 1 0 = w 1 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  have hpe20 : prodExcept w 2 0 = w 1 * w 2 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  have hpe11 : prodExcept w 1 1 = w 0 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  have hpe21 : prodExcept w 2 1 = w 0 * w 2 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  have hpe22 : prodExcept w 2 2 = w 0 * w 1 := by unfold prodExcept; rw [Fin.prod_univ_three]; simp
  refine ⟨?_, ?_, ?_, hp0, hp1, hp2⟩
  · unfold stairNegGrad; rw [Fin.sum_univ_three]; simp [hp0, hp1, hp2, hpe00, hpe10, hpe20]; ring
  · unfold stairNegGrad; rw [Fin.sum_univ_three]; simp [hp1, hp2, hpe11, hpe21]; ring
  · unfold stairNegGrad; rw [Fin.sum_univ_three]; simp [hp2, hpe22]; ring

set_option maxHeartbeats 1200000 in
/-- **Truly Zero-Hypothesis `K = 3` Continuous-GF Global Convergence (`FULL_TARGET`)**:
ONLY `hode` and `w(0) = 0` (ZERO `hnn`, `hbound`, `htail`, `hL_hit`!): proves `L` enters
`{L ≤ (19/20)² / 2}` in finite time `T ≤ 120`, then converges exponentially to `0` and `(1, 1, 1)`. -/
theorem staircase_k3_gf_unconditional {w : ℝ → Fin 3 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 3, w 0 i = 0) :
    let δ : ℝ := 19 / 20
    let μ : ℝ := (1 - δ) ^ 4 / (4 * (1 + δ) ^ 2)
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ 120 ∧
      staircaseLoss (fun _ => 1) (w T) ≤ δ ^ 2 / 2 ∧
      (∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T) * Real.exp (-(2 * μ * (t - T)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 3, Tendsto (fun t => w t i) atTop (𝓝 1)) := by
  intro δ μ
  set x := fun t => w t 0
  set y := fun t => w t 1
  set z := fun t => w t 2
  set L := fun t => staircaseLoss (fun _ => 1) (w t)
  have hnn := staircase_all_K_gf_nonneg hode (fun i => by rw [hw0 i])
  have hx_d : ∀ t, HasDerivAt x ((1 - x t) + y t * (1 - x t * y t) + y t * z t * (1 - x t * y t * z t)) t :=
    fun t => (hode t 0).congr_deriv (k3_grad_exact (w t)).1
  have hy_d : ∀ t, HasDerivAt y (x t * (1 - x t * y t) + x t * z t * (1 - x t * y t * z t)) t :=
    fun t => (hode t 1).congr_deriv (k3_grad_exact (w t)).2.1
  have hz_d : ∀ t, HasDerivAt z (x t * y t * (1 - x t * y t * z t)) t :=
    fun t => (hode t 2).congr_deriv (k3_grad_exact (w t)).2.2.1
  have hL_eq : ∀ t, L t = (1 / 2 : ℝ) * ((1 - x t) ^ 2 + (1 - x t * y t) ^ 2 + (1 - x t * y t * z t) ^ 2) := by
    intro t; dsimp only [L]; unfold staircaseLoss; rw [Fin.sum_univ_three]
    have hg := k3_grad_exact (w t)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2]; dsimp only [x, y, z]; ring
  have hceil : ∀ t ≥ 0, x t ≤ 137 / 100 := fun t ht => by
    have h1 := staircase_all_K_gf_w0_ceiling (K := 3) (by norm_num) hode hw0 t ht
    have hsq : Real.sqrt (3 : ℝ) ≤ 174 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans h1 (by linarith)
  have hL_hit : ∃ T : ℝ, 0 ≤ T ∧ T ≤ 120 ∧ L T ≤ δ ^ 2 / 2 := by
    by_contra hno; push_neg at hno
    -- Reusable barrier 1: `x² / 2 ≤ y` on any `[0, T]` with `0 ≤ z ≤ y ≤ x ≤ 1`
    have hy_lb : ∀ T ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) T, x s ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, x s ^ 2 / 2 ≤ y s := fun T hT hle1 => by
      have hord := staircase_all_K_gf_phase1_ordering hode hw0 hT (fun s hs _ => hle1 s hs)
      let φ : ℝ → ℝ := fun s => (max 0 (x s ^ 2 / 2 - y s)) ^ 2
      have hφd : ∀ s, HasDerivAt φ
          (2 * max 0 (x s ^ 2 / 2 - y s) *
            (x s * ((1 - x s) + y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s)) -
              (x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s)))) s := fun s => by
        have hx2 : HasDerivAt (fun u => x u ^ 2 / 2)
            (x s * ((1 - x s) + y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s))) s :=
          (((hx_d s).pow 2).div_const 2).congr_deriv (by norm_num; ring)
        exact (hasDerivAt_posPartSq_comp (hx2.sub (hy_d s))).congr_deriv (by simp only [Pi.sub_apply])
      have hanti : AntitoneOn φ (Set.Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          (fun s _ => (hφd s).continuousAt.continuousWithinAt)
          (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s hs => by
            have hsI : s ∈ Set.Icc 0 T := interior_subset hs
            rw [(hφd s).deriv]
            by_cases hge : x s ^ 2 / 2 ≤ y s
            · rw [max_eq_left (by linarith)]; norm_num
            · push_neg at hge
              have hx0 : 0 ≤ x s := (hord s hsI).1 0 |>.1
              have hx1 : x s ≤ 1 := hle1 s hsI
              have hy0 : 0 ≤ y s := (hord s hsI).1 1 |>.1
              have hz0 : 0 ≤ z s := (hord s hsI).1 2 |>.1
              have hp2_le : x s * y s * z s ≤ 1 := by
                have := (hord s hsI).2.2 2 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.2] at this
              have hfac1 : (1 - x s ^ 2 / 2) * (1 - x s ^ 3 / 2) ≤ (1 - y s) * (1 - x s * y s) :=
                mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
              have hpoly : 1 - x s ≤ (1 - x s ^ 2 / 2) * (1 - x s ^ 3 / 2) := by
                have hx4 : 0 ≤ 1 - x s / 2 - x s ^ 2 / 2 + x s ^ 4 / 4 := by
                  nlinarith [sq_nonneg (x s), sq_nonneg (1 - x s)]
                nlinarith
              have hbr : x s * (1 - x s) ≤ x s * ((1 - y s) * (1 - x s * y s)) +
                  x s * z s * (1 - y s) * (1 - x s * y s * z s) := by
                have ht2 : 0 ≤ x s * z s * (1 - y s) * (1 - x s * y s * z s) := by
                  have : y s ≤ 1 := by nlinarith
                  exact mul_nonneg (mul_nonneg (mul_nonneg hx0 hz0) (by linarith)) (by linarith)
                nlinarith
              have halg : x s * ((1 - x s) + y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s)) -
                  (x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s)) =
                  x s * (1 - x s) - (x s * ((1 - y s) * (1 - x s * y s)) +
                    x s * z s * (1 - y s) * (1 - x s * y s * z s)) := by ring
              rw [halg]; nlinarith [le_max_left 0 (x s ^ 2 / 2 - y s)]
      intro s hs
      have hle := hanti (Set.left_mem_Icc.mpr hT) hs hs.1
      have h0 : φ 0 = 0 := by dsimp only [φ, x, y]; simp [hw0]
      rw [h0] at hle
      linarith [le_max_right 0 (x s ^ 2 / 2 - y s), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
    -- Reusable barrier 2: `y² / 3 ≤ z` on any `[0, T]` with `0 ≤ z ≤ y ≤ 1`, `y² ≤ xy ≤ 1`
    have hz_lb : ∀ T ≥ 0,
        (∀ s ∈ Set.Icc (0 : ℝ) T, y s ≤ 1 ∧ y s ^ 2 ≤ x s * y s ∧ x s * y s ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, y s ^ 2 / 3 ≤ z s := fun T hT hreg => by
      let φ : ℝ → ℝ := fun s => (max 0 (y s ^ 2 / 3 - z s)) ^ 2
      have hφd : ∀ s, HasDerivAt φ
          (2 * max 0 (y s ^ 2 / 3 - z s) *
            ((2 / 3 : ℝ) * y s * (x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s)) -
              x s * y s * (1 - x s * y s * z s))) s := fun s => by
        have hy2 : HasDerivAt (fun u => y u ^ 2 / 3)
            ((2 / 3 : ℝ) * y s * (x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s))) s :=
          (((hy_d s).pow 2).div_const 3).congr_deriv (by norm_num; ring)
        exact (hasDerivAt_posPartSq_comp (hy2.sub (hz_d s))).congr_deriv (by simp only [Pi.sub_apply])
      have hanti : AntitoneOn φ (Set.Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          (fun s _ => (hφd s).continuousAt.continuousWithinAt)
          (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s hs => by
            have hsI : s ∈ Set.Icc 0 T := interior_subset hs
            rw [(hφd s).deriv]
            by_cases hge : y s ^ 2 / 3 ≤ z s
            · rw [max_eq_left (by linarith)]; norm_num
            · push_neg at hge
              obtain ⟨hy1, hp_lo, hp_hi⟩ := hreg s hsI
              have hx0 : 0 ≤ x s := hnn s hsI.1 0
              have hy0 : 0 ≤ y s := hnn s hsI.1 1
              have hz0 : 0 ≤ z s := hnn s hsI.1 2
              set p := x s * y s
              have hp0 : 0 ≤ p := mul_nonneg hx0 hy0
              have h1 : 1 - (2 / 9 : ℝ) * y s ^ 2 ≤ 1 - (2 / 3 : ℝ) * z s := by linarith
              have h2 : 1 - (1 / 3 : ℝ) * p * y s ^ 2 ≤ 1 - p * z s := by nlinarith
              have hy2_le1 : y s ^ 2 ≤ 1 := by nlinarith
              have hmul : (1 - (2 / 9 : ℝ) * y s ^ 2) * (1 - (1 / 3 : ℝ) * p * y s ^ 2) ≤
                  (1 - (2 / 3 : ℝ) * z s) * (1 - p * z s) :=
                mul_le_mul h1 h2 (by nlinarith) (by nlinarith)
              have hlin_p : 0 ≤ (1 - (2 / 9 : ℝ) * y s ^ 2) * (1 - (1 / 3 : ℝ) * p * y s ^ 2) -
                  (2 / 3 : ℝ) * (1 - p) := by
                have hc_ge : 1 / 3 ≤ (2 / 3 : ℝ) - (1 / 3) * y s ^ 2 + (2 / 27) * y s ^ 4 := by
                  nlinarith [sq_nonneg (y s ^ 2)]
                have hstep1 : 1 / 3 - (2 / 9 : ℝ) * y s ^ 2 +
                    y s ^ 2 * ((2 / 3) - (1 / 3) * y s ^ 2 + (2 / 27) * y s ^ 4) ≤
                    1 / 3 - (2 / 9 : ℝ) * y s ^ 2 +
                    p * ((2 / 3) - (1 / 3) * y s ^ 2 + (2 / 27) * y s ^ 4) := by nlinarith
                have hstep2 : 0 ≤ 1 / 3 - (2 / 9 : ℝ) * y s ^ 2 +
                    y s ^ 2 * ((2 / 3) - (1 / 3) * y s ^ 2 + (2 / 27) * y s ^ 4) := by
                  nlinarith [sq_nonneg (y s)]
                linarith
              have hbr_nn : 0 ≤ (1 - (2 / 3 : ℝ) * z s) * (1 - p * z s) - (2 / 3) * (1 - p) := by
                linarith
              have halg : (2 / 3 : ℝ) * y s * (x s * (1 - p) + x s * z s * (1 - p * z s)) -
                  p * (1 - p * z s) =
                  -(p * ((1 - (2 / 3 : ℝ) * z s) * (1 - p * z s) - (2 / 3) * (1 - p))) := by
                dsimp only [p]; ring
              change 2 * max 0 (y s ^ 2 / 3 - z s) *
                ((2 / 3 : ℝ) * y s * (x s * (1 - p) + x s * z s * (1 - p * z s)) -
                  p * (1 - p * z s)) ≤ 0
              rw [halg]
              exact mul_nonpos_of_nonneg_of_nonpos
                (mul_nonneg (by norm_num) (le_max_left 0 _))
                (neg_nonpos.mpr (mul_nonneg hp0 hbr_nn))
      intro s hs
      have hle := hanti (Set.left_mem_Icc.mpr hT) hs hs.1
      have h0 : φ 0 = 0 := by dsimp only [φ, y, z]; simp [hw0]
      rw [h0] at hle
      linarith [le_max_right 0 (y s ^ 2 / 3 - z s), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
    -- Step A: `x` must hit `1` on `[0, 65]`
    have hx_hits : ∃ t ∈ Set.Icc (0 : ℝ) 65, 1 ≤ x t := by
      by_contra hlt; push_neg at hlt
      have hle1 : ∀ s ∈ Set.Icc (0 : ℝ) 65, x s ≤ 1 := fun s hs => (hlt s hs).le
      have hord := staircase_all_K_gf_phase1_ordering hode hw0 (by norm_num) (fun s hs _ => hle1 s hs)
      have hylb := hy_lb 65 (by norm_num) hle1
      have hzlb := hz_lb 65 (by norm_num) fun s hs => by
        have ho := hord s hs
        have hxy : y s ≤ x s := ho.2.1 0 1 (by norm_num)
        have hp1 : x s * y s ≤ 1 := by
          have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
        exact ⟨(ho.1 1).2, by nlinarith [(ho.1 1).1], hp1⟩
      -- `1 - x(s) ≤ e^{-s}` on `[0, 65]`, hence `x(1) ≥ 1/2`
      have hdec1 : AntitoneOn (fun s => Real.exp s * (1 - x s)) (Set.Icc 0 65) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 65)
          (fun s _ => ((Real.hasDerivAt_exp s).mul ((hasDerivAt_const s 1).sub (hx_d s))).continuousAt.continuousWithinAt)
          (fun s _ => ((Real.hasDerivAt_exp s).mul ((hasDerivAt_const s 1).sub (hx_d s))).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc 0 65 := interior_subset hs
            have hsub1 : HasDerivAt (fun u => 1 - x u) (-((1 - x s) + y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s))) s :=
              ((hasDerivAt_const s 1).sub (hx_d s)).congr_deriv (by ring)
            have hd : HasDerivAt (fun u => Real.exp u * (1 - x u))
                (-(Real.exp s * (y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s)))) s :=
              ((Real.hasDerivAt_exp s).mul hsub1).congr_deriv (by ring)
            rw [hd.deriv]
            have ho := hord s hsI
            have hp1 : x s * y s ≤ 1 := by
              have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
            have hp2 : x s * y s * z s ≤ 1 := by
              have := ho.2.2 2 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.2] at this
            have hpos_tail : 0 ≤ y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s) :=
              add_nonneg (mul_nonneg (ho.1 1).1 (by linarith))
                (mul_nonneg (mul_nonneg (ho.1 1).1 (ho.1 2).1) (by linarith))
            exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos s).le hpos_tail)
      have hx1_ge : 1 / 2 ≤ x 1 := by
        have h := hdec1 (Set.left_mem_Icc.mpr (by norm_num)) (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc 0 65) (by norm_num)
        simp only [Real.exp_zero, one_mul, x, hw0, sub_zero] at h
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith
      -- `x` is nondecreasing on `[0, 65]` so `x s ≥ 1/2` on `[1, 65]`
      have hx_mono : MonotoneOn x (Set.Icc 0 65) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 65)
          (fun s _ => (hx_d s).continuousAt.continuousWithinAt)
          (fun s _ => (hx_d s).differentiableAt.differentiableWithinAt) fun s hs => by
            have hsI : s ∈ Set.Icc 0 65 := interior_subset hs
            rw [(hx_d s).deriv]; have ho := hord s hsI
            have hp1 : x s * y s ≤ 1 := by
              have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
            have hp2 : x s * y s * z s ≤ 1 := by
              have := ho.2.2 2 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.2] at this
            exact add_nonneg (add_nonneg (by linarith [(ho.1 0).2])
              (mul_nonneg (ho.1 1).1 (by linarith)))
              (mul_nonneg (mul_nonneg (ho.1 1).1 (ho.1 2).1) (by linarith))
      -- On `[1, 65]`, `L(s) > δ² / 2` forces `x' s ≥ 1 / 64`
      have hfast : MonotoneOn (fun s => x s - (1 / 64 : ℝ) * s) (Set.Icc 1 65) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 1 65)
          (fun s _ => ((hx_d s).sub ((hasDerivAt_id s).const_mul (1 / 64))).continuousAt.continuousWithinAt)
          (fun s _ => ((hx_d s).sub ((hasDerivAt_id s).const_mul (1 / 64))).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc 1 65 := interior_subset hs
            have hs0 : s ∈ Set.Icc 0 65 := ⟨by linarith [hsI.1], hsI.2⟩
            have hlin64 : HasDerivAt (fun u : ℝ => (1 / 64 : ℝ) * u) (1 / 64) s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul (1 / 64 : ℝ)
            have hd : HasDerivAt (fun u => x u - (1 / 64 : ℝ) * u)
                ((1 - x s) + y s * (1 - x s * y s) + y s * z s * (1 - x s * y s * z s) - 1 / 64) s :=
              (hx_d s).sub hlin64
            rw [hd.deriv]
            have ho := hord s hs0
            have hxs_ge : 1 / 2 ≤ x s := le_trans hx1_ge (hx_mono ⟨by norm_num, by norm_num⟩ hs0 hsI.1)
            have hys_ge : 1 / 8 ≤ y s := by nlinarith [hylb s hs0]
            have hp1 : x s * y s ≤ 1 := by
              have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
            have hp2 : x s * y s * z s ≤ 1 := by
              have := ho.2.2 2 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.2] at this
            have hnot_both : x s < 7 / 8 ∨ y s < 7 / 8 := by
              by_contra hboth; push_neg at hboth
              have hzs : 49 / 192 ≤ z s := by nlinarith [hzlb s hs0]
              have hL_bd : L s ≤ δ ^ 2 / 2 := by
                rw [hL_eq s]
                have h1 : (1 - x s) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [(ho.1 0).2]
                have hxy_lo : 49 / 64 ≤ x s * y s := by nlinarith
                have h2 : (1 - x s * y s) ^ 2 ≤ (15 / 64 : ℝ) ^ 2 := by nlinarith
                have hxyz_lo : (49 / 64 : ℝ) * (49 / 192) ≤ x s * y s * z s := by
                  exact mul_le_mul hxy_lo hzs (by norm_num) (by linarith)
                have h3 : (1 - x s * y s * z s) ^ 2 ≤ (1 - 49 / 64 * (49 / 192) : ℝ) ^ 2 := by nlinarith
                dsimp only [δ]; linarith
              linarith [hno s hs0.1 (by linarith [hs0.2])]
            have htail : 0 ≤ y s * z s * (1 - x s * y s * z s) :=
              mul_nonneg (mul_nonneg (ho.1 1).1 (ho.1 2).1) (by linarith)
            rcases hnot_both with hxlt | hylt
            · have hm : 0 ≤ y s * (1 - x s * y s) := mul_nonneg (ho.1 1).1 (by linarith)
              linarith
            · have h1m : 1 / 8 ≤ 1 - x s * y s := by nlinarith [(ho.1 0).2]
              have hm : 1 / 64 ≤ y s * (1 - x s * y s) := by nlinarith
              linarith [(ho.1 0).2]
      have hfin := hfast (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
      linarith [hlt 65 ⟨by norm_num, le_refl _⟩]
    -- Step B: First crossing time `t₁ ∈ (0, 65]` with `x t₁ = 1`
    set S₁ : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 65 | 1 ≤ x s}
    have hcont_x : Continuous x := continuous_iff_continuousAt.mpr fun s => (hx_d s).continuousAt
    have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_le continuous_const hcont_x)
    set t₁ : ℝ := sInf S₁
    have hS₁_bdd : BddBelow S₁ := ⟨0, fun _ hs => hs.1.1⟩
    have ht₁S : t₁ ∈ S₁ := hS₁_closed.csInf_mem hx_hits hS₁_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁S.1.1 fun heq => by
      rw [← heq] at ht₁S; have := ht₁S.2; simp [x, hw0] at this; norm_num at this
    have ht₁_le1 : ∀ s ∈ Set.Icc (0 : ℝ) t₁, x s ≤ 1 := fun s hs => by
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine le_antisymm ?_ ht₁S.2 |> fun h => h.le
        by_contra hgt; push_neg at hgt
        obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (x t₁ - 1) (by linarith)
        set u := t₁ - min (ε / 2) (t₁ / 2)
        have hu0 : 0 ≤ u := by dsimp only [u]; linarith [min_le_right (ε / 2) (t₁ / 2)]
        have hult : u < t₁ := by dsimp only [u]; linarith [lt_min (by linarith : 0 < ε / 2) (by linarith : 0 < t₁ / 2)]
        have hdist : dist u t₁ < ε := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [u]; linarith [min_le_left (ε / 2) (t₁ / 2)]
        have hxu : 1 ≤ x u := by have := hball hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
        exact absurd (csInf_le hS₁_bdd ⟨⟨hu0, le_trans hult.le ht₁S.1.2⟩, hxu⟩) (not_le.mpr hult)
      · by_contra hgt; push_neg at hgt
        exact absurd (csInf_le hS₁_bdd ⟨⟨hs.1, le_trans hlt.le ht₁S.1.2⟩, hgt.le⟩) (not_le.mpr hlt)
    have hxt₁ : x t₁ = 1 := le_antisymm (ht₁_le1 t₁ ⟨ht₁S.1.1, le_refl _⟩) ht₁S.2
    have hord₁ := staircase_all_K_gf_phase1_ordering hode hw0 ht₁S.1.1 (fun s hs _ => ht₁_le1 s hs)
    have hylb₁ := hy_lb t₁ ht₁S.1.1 ht₁_le1
    have hyt₁_ge : 1 / 2 ≤ y t₁ := by
      have := hylb₁ t₁ ⟨ht₁S.1.1, le_refl _⟩; rw [hxt₁] at this; linarith
    have hzlb_t1 : y t₁ ^ 2 / 3 ≤ z t₁ := hz_lb t₁ ht₁S.1.1 (fun s hs => by
      have ho := hord₁ s hs
      have hxy : y s ≤ x s := ho.2.1 0 1 (by norm_num)
      have hp1 : x s * y s ≤ 1 := by
        have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
      exact ⟨(ho.1 1).2, by nlinarith [(ho.1 1).1], hp1⟩) t₁ ⟨ht₁S.1.1, le_refl _⟩
    have hLt₁_le : L t₁ ≤ 673 / 1152 := by
      rw [hL_eq t₁, hxt₁]
      have hy1 : y t₁ ≤ 1 := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).1 1 |>.2
      have hzt1 : 1 / 12 ≤ z t₁ := by nlinarith
      have h3 : y t₁ * z t₁ ≤ 1 := by
        have htmp := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).2.2 2 |>.2
        rw [(k3_grad_exact (w t₁)).2.2.2.2.2] at htmp
        change x t₁ * y t₁ * z t₁ ≤ 1 at htmp
        rw [hxt₁, one_mul] at htmp; exact htmp
      have h1 : (1 - y t₁) ^ 2 ≤ 1 / 4 := by nlinarith
      have h2 : (1 - y t₁ * z t₁) ^ 2 ≤ (23 / 24 : ℝ) ^ 2 := by
        have hyz_lo : 1 / 24 ≤ y t₁ * z t₁ := by nlinarith
        nlinarith
      nlinarith
    -- Step C: On `[t₁, 120]`, prove `1 ≤ x s ∧ x s * y s ≤ 19 / 20` throughout!
    have hcont_y : Continuous y := continuous_iff_continuousAt.mpr fun s => (hy_d s).continuousAt
    have hreg_post : ∀ s ∈ Set.Icc t₁ 120, 1 ≤ x s ∧ x s * y s ≤ 19 / 20 := by
      set T_bad : Set ℝ := {s ∈ Set.Icc t₁ 120 | x s < 1 ∨ 19 / 20 < x s * y s}
      by_contra hnot; push_neg at hnot
      obtain ⟨sb, hsb, hbad_b⟩ := hnot
      have hne : T_bad.Nonempty := ⟨sb, hsb, by
        by_cases h1 : x sb < 1; · exact Or.inl h1
        · exact Or.inr (hbad_b (not_lt.mp h1))⟩
      set ta : ℝ := sInf T_bad
      have hT_bdd : BddBelow T_bad := ⟨t₁, fun _ hs => hs.1.1⟩
      have hta_ge : t₁ ≤ ta := le_csInf hne fun _ hs => hs.1.1
      have hta_le : ta ≤ 120 := le_trans (csInf_le hT_bdd hne.some_mem) hne.some_mem.1.2
      have hbefore : ∀ s ∈ Set.Ico t₁ ta, 1 ≤ x s ∧ x s * y s ≤ 19 / 20 := fun s hs => by
        by_contra hb
        have : s ∈ T_bad := ⟨⟨hs.1, le_trans hs.2.le hta_le⟩, by
          by_cases h1 : x s < 1; · exact Or.inl h1
          · exact Or.inr (lt_of_not_ge fun h2 => hb ⟨not_lt.mp h1, h2⟩)⟩
        exact absurd (csInf_le hT_bdd this) (not_le.mpr hs.2)
      have hclosed_ok : ∀ s ∈ Set.Icc t₁ ta, 1 ≤ x s ∧ x s * y s ≤ 19 / 20 := fun s hs => by
        rcases hs.2.eq_or_lt with rfl | hlt
        · rcases hta_ge.eq_or_lt with hta_eq | hgt
          · rw [← hta_eq]
            refine ⟨hxt₁.ge, ?_⟩
            by_contra hgt'; push_neg at hgt'
            have hyt : 19 / 20 < y t₁ := by rwa [hxt₁, one_mul] at hgt'
            have hzt : (19 / 20 : ℝ) ^ 2 / 3 ≤ z t₁ := by nlinarith
            have hy1 : y t₁ ≤ 1 := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).1 1 |>.2
            have hz1 : z t₁ ≤ y t₁ := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).2.1 1 2 (by norm_num)
            have hLbd : L t₁ ≤ δ ^ 2 / 2 := by
              rw [hL_eq t₁, hxt₁]; dsimp only [δ]
              have h1 : (1 - y t₁) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
              have hyz_lo : (19 / 20 : ℝ) ^ 3 / 3 ≤ y t₁ * z t₁ := by nlinarith
              have hyz_hi : y t₁ * z t₁ ≤ 1 := by nlinarith [(hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).1 2 |>.1]
              have h2 : (1 - y t₁ * z t₁) ^ 2 ≤ (1 - (19 / 20) ^ 3 / 3 : ℝ) ^ 2 := by nlinarith
              linarith
            linarith [hno t₁ ht₁S.1.1 (by linarith [ht₁S.1.2])]
          · constructor
            · by_contra hxlt; push_neg at hxlt
              obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (1 - x ta) (by linarith)
              set u := ta - min (ε / 2) ((ta - t₁) / 2)
              have huI : u ∈ Set.Ico t₁ ta := ⟨by dsimp only [u]; linarith [min_le_right (ε / 2) ((ta - t₁) / 2)],
                by dsimp only [u]; linarith [lt_min (by linarith : 0 < ε / 2) (by linarith : 0 < (ta - t₁) / 2)]⟩
              have hd : dist u ta < ε := by
                rw [Real.dist_eq, abs_of_neg (by linarith [huI.2])]; dsimp only [u]; linarith [min_le_left (ε / 2) ((ta - t₁) / 2)]
              have := hb hd; rw [Real.dist_eq] at this; linarith [(hbefore u huI).1, (abs_lt.mp this).2]
            · by_contra hplt; push_neg at hplt
              obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.mp (hcont_x.mul hcont_y).continuousAt (x ta * y ta - 19 / 20) (by linarith)
              set u := ta - min (ε / 2) ((ta - t₁) / 2)
              have huI : u ∈ Set.Ico t₁ ta := ⟨by dsimp only [u]; linarith [min_le_right (ε / 2) ((ta - t₁) / 2)],
                by dsimp only [u]; linarith [lt_min (by linarith : 0 < ε / 2) (by linarith : 0 < (ta - t₁) / 2)]⟩
              have hd : dist u ta < ε := by
                rw [Real.dist_eq, abs_of_neg (by linarith [huI.2])]; dsimp only [u]; linarith [min_le_left (ε / 2) ((ta - t₁) / 2)]
              have := hb hd; rw [Real.dist_eq] at this; linarith [(hbefore u huI).2, (abs_lt.mp this).1]
        · exact hbefore s ⟨hs.1, hlt⟩
      -- Ordering `z ≤ y ≤ 1` and `y² / 3 ≤ z` hold on `[0, ta]`!
      have hreg_all : ∀ s ∈ Set.Icc (0 : ℝ) ta, y s ≤ 1 ∧ y s ^ 2 ≤ x s * y s ∧ x s * y s ≤ 1 := by
        intro s hs
        by_cases hle : s ≤ t₁
        · have ho := hord₁ s ⟨hs.1, hle⟩
          have hxy : y s ≤ x s := ho.2.1 0 1 (by norm_num)
          have hp1 : x s * y s ≤ 1 := by
            have := ho.2.2 1 |>.2; rwa [(k3_grad_exact (w s)).2.2.2.2.1] at this
          exact ⟨(ho.1 1).2, by nlinarith [(ho.1 1).1], hp1⟩
        · push_neg at hle
          have hok := hclosed_ok s ⟨hle.le, hs.2⟩
          have hy0 : 0 ≤ y s := hnn s hs.1 1
          have hy1 : y s ≤ 1 := by nlinarith
          exact ⟨hy1, by nlinarith, by linarith⟩
      have hzlb_ta := hz_lb ta (le_trans ht₁S.1.1 hta_ge) hreg_all ta ⟨le_trans ht₁S.1.1 hta_ge, le_refl _⟩
      have hzy_ta : z ta ≤ y ta := by
        have hmono : MonotoneOn (fun s => y s ^ 2 - z s ^ 2) (Set.Icc t₁ ta) :=
          monotoneOn_of_deriv_nonneg (convex_Icc t₁ ta)
            (fun s _ => (((hy_d s).pow 2).sub ((hz_d s).pow 2)).continuousAt.continuousWithinAt)
            (fun s _ => (((hy_d s).pow 2).sub ((hz_d s).pow 2)).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hsI : s ∈ Set.Icc t₁ ta := interior_subset hs
              have h1 : HasDerivAt (fun u => y u ^ 2)
                  (2 * y s * (x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s))) s :=
                ((hy_d s).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
              have h2 : HasDerivAt (fun u => z u ^ 2)
                  (2 * z s * (x s * y s * (1 - x s * y s * z s))) s :=
                ((hz_d s).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
              have hsub : HasDerivAt (fun u => y u ^ 2 - z u ^ 2)
                  (2 * (1 - x s * y s) * (x s * y s)) s :=
                (h1.sub h2).congr_deriv (by ring)
              rw [hsub.deriv]
              have hok := hclosed_ok s hsI
              have hx0 : 0 ≤ x s := hnn s (le_trans ht₁S.1.1 hsI.1) 0
              have hy0 : 0 ≤ y s := hnn s (le_trans ht₁S.1.1 hsI.1) 1
              exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hok.2])) (mul_nonneg hx0 hy0)
        have hle := hmono (Set.left_mem_Icc.mpr hta_ge) (Set.right_mem_Icc.mpr hta_ge) hta_ge
        have h0 : z t₁ ≤ y t₁ := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).2.1 1 2 (by norm_num)
        nlinarith [hnn t₁ ht₁S.1.1 1, hnn t₁ ht₁S.1.1 2, hnn ta (le_trans ht₁S.1.1 hta_ge) 1,
          hnn ta (le_trans ht₁S.1.1 hta_ge) 2]
      have hy_ge_half : 1 / 2 ≤ y ta := by
        have hmono : MonotoneOn y (Set.Icc t₁ ta) :=
          monotoneOn_of_deriv_nonneg (convex_Icc t₁ ta)
            (fun s _ => (hy_d s).continuousAt.continuousWithinAt)
            (fun s _ => (hy_d s).differentiableAt.differentiableWithinAt) fun s hs => by
              have hsI : s ∈ Set.Icc t₁ ta := interior_subset hs
              rw [(hy_d s).deriv]
              have hok := hclosed_ok s hsI
              have h0s : s ∈ Set.Icc (0 : ℝ) ta := ⟨le_trans ht₁S.1.1 hsI.1, hsI.2⟩
              have hzy_s : z s ≤ y s := by
                have hms : MonotoneOn (fun u => y u ^ 2 - z u ^ 2) (Set.Icc t₁ s) :=
                  monotoneOn_of_deriv_nonneg (convex_Icc t₁ s)
                    (fun u _ => (((hy_d u).pow 2).sub ((hz_d u).pow 2)).continuousAt.continuousWithinAt)
                    (fun u _ => (((hy_d u).pow 2).sub ((hz_d u).pow 2)).differentiableAt.differentiableWithinAt)
                    fun u hu => by
                      have huI : u ∈ Set.Icc t₁ s := interior_subset hu
                      have hu1 : HasDerivAt (fun v => y v ^ 2)
                          (2 * y u * (x u * (1 - x u * y u) + x u * z u * (1 - x u * y u * z u))) u :=
                        ((hy_d u).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
                      have hu2 : HasDerivAt (fun v => z v ^ 2)
                          (2 * z u * (x u * y u * (1 - x u * y u * z u))) u :=
                        ((hz_d u).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
                      have hsubu : HasDerivAt (fun v => y v ^ 2 - z v ^ 2)
                          (2 * (1 - x u * y u) * (x u * y u)) u :=
                        (hu1.sub hu2).congr_deriv (by ring)
                      rw [hsubu.deriv]
                      have hoku := hclosed_ok u ⟨huI.1, le_trans huI.2 hsI.2⟩
                      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hoku.2]))
                        (mul_nonneg (hnn u (le_trans ht₁S.1.1 huI.1) 0) (hnn u (le_trans ht₁S.1.1 huI.1) 1))
                have := hms (Set.left_mem_Icc.mpr hsI.1) (Set.right_mem_Icc.mpr hsI.1) hsI.1
                have h0 : z t₁ ≤ y t₁ := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).2.1 1 2 (by norm_num)
                nlinarith [hnn t₁ ht₁S.1.1 1, hnn t₁ ht₁S.1.1 2, hnn s h0s.1 1, hnn s h0s.1 2]
              have hy1 : y s ≤ 1 := (hreg_all s h0s).1
              have hz0 : 0 ≤ z s := hnn s h0s.1 2
              have hp2 : x s * y s * z s ≤ 1 := by nlinarith
              exact add_nonneg (mul_nonneg (hnn s h0s.1 0) (by linarith [hok.2]))
                (mul_nonneg (mul_nonneg (hnn s h0s.1 0) hz0) (by linarith))
        exact le_trans hyt₁_ge (hmono (Set.left_mem_Icc.mpr hta_ge) (Set.right_mem_Icc.mpr hta_ge) hta_ge)
      -- At `ta`, prove `x ta * y ta < 19 / 20` strictly (else `L ta ≤ δ² / 2`!)
      have hp1_lt : x ta * y ta < 19 / 20 := by
        refine lt_of_le_of_ne (hclosed_ok ta ⟨hta_ge, le_refl _⟩).2 fun heq => ?_
        have hx_hi : x ta ≤ 137 / 100 := hceil ta (le_trans ht₁S.1.1 hta_ge)
        have hyt_lo : 95 / 137 ≤ y ta := by nlinarith
        have hzt_lo : (95 / 137 : ℝ) ^ 2 / 3 ≤ z ta := by nlinarith
        have hp2_lo : (19 / 20 : ℝ) * ((95 / 137) ^ 2 / 3) ≤ x ta * y ta * z ta := by nlinarith
        have hp2_hi : x ta * y ta * z ta ≤ 1 := by
          have hy1 : y ta ≤ 1 := by nlinarith [(hclosed_ok ta ⟨hta_ge, le_refl _⟩).1]
          nlinarith
        have hLbd : L ta ≤ δ ^ 2 / 2 := by
          rw [hL_eq ta, heq]; dsimp only [δ]
          have h1 : (1 - x ta) ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by
            nlinarith [(hclosed_ok ta ⟨hta_ge, le_refl _⟩).1]
          have h2 : (1 - x ta * y ta * z ta) ^ 2 ≤ (1 - (19 / 20) * ((95 / 137) ^ 2 / 3) : ℝ) ^ 2 := by
            nlinarith
          nlinarith
        linarith [hno ta (le_trans ht₁S.1.1 hta_ge) hta_le]
      -- Find `ε > 0` such that on `[ta, ta + ε]`, `1 ≤ x` and `x * y ≤ 19 / 20`, contradicting `ta = sInf T_bad`!
      obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.continuousAt_iff.mp (hcont_x.mul hcont_y).continuousAt (19 / 20 - x ta * y ta) (by linarith)
      have hx_stay : ∃ ε₂ > 0, ∀ s ∈ Set.Icc ta (ta + ε₂), 1 ≤ x s := by
        rcases (hclosed_ok ta ⟨hta_ge, le_refl _⟩).1.eq_or_lt with hxeq | hxgt
        · have hdx_pos : 0 < (1 - x ta) + y ta * (1 - x ta * y ta) + y ta * z ta * (1 - x ta * y ta * z ta) := by
            have hy1 : y ta ≤ 19 / 20 := by linarith [hxeq.symm ▸ hp1_lt]
            have hz0 : 0 ≤ z ta := hnn ta (le_trans ht₁S.1.1 hta_ge) 2
            have hp2 : x ta * y ta * z ta ≤ 1 := by nlinarith
            have h1 : 0 < y ta * (1 - x ta * y ta) := mul_pos (by linarith) (by linarith)
            have h2 : 0 ≤ y ta * z ta * (1 - x ta * y ta * z ta) :=
              mul_nonneg (mul_nonneg (by linarith) hz0) (by linarith)
            linarith
          have htend : Tendsto (fun s => (x s - x ta) / (s - ta)) (𝓝[>] ta)
              (𝓝 ((1 - x ta) + y ta * (1 - x ta * y ta) + y ta * z ta * (1 - x ta * y ta * z ta))) := by
            have hsub_t : Tendsto (fun s => s - ta) (𝓝[>] ta) (𝓝[>] 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by simp))
                (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => Set.mem_Ioi.mpr (sub_pos.mpr hs))
            exact ((hx_d ta).tendsto_slope_zero_right.comp hsub_t).congr fun s => by
              simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel, div_eq_inv_mul]
          obtain ⟨ε₂, hε₂, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (htend.eventually (Ioi_mem_nhds hdx_pos))
          refine ⟨ε₂ / 2, by linarith, fun s hs => ?_⟩
          rcases hs.1.eq_or_lt with rfl | hgt
          · linarith
          · have hmem : s ∈ Metric.ball ta ε₂ ∩ Set.Ioi ta :=
              ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [hs.2], hgt⟩
            have hpos := (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp (hsub hmem)
            linarith
        · obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.continuousAt_iff.mp hcont_x.continuousAt (x ta - 1) (by linarith)
          refine ⟨ε₂ / 2, by linarith, fun s hs => ?_⟩
          have hd : dist s ta < ε₂ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
          have := hb₂ hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      obtain ⟨ε₂, hε₂, hx_ok⟩ := hx_stay
      set ε : ℝ := min (ε₁ / 2) ε₂
      have hε_pos : 0 < ε := lt_min (by linarith) hε₂
      have hno_in : ∀ s ∈ Set.Icc ta (ta + ε), s ∉ T_bad := fun s hs hmem => by
        have h1 : 1 ≤ x s := hx_ok s ⟨hs.1, le_trans hs.2 (by linarith [min_le_right (ε₁ / 2) ε₂])⟩
        have hd : dist s ta < ε₁ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2, min_le_left (ε₁ / 2) ε₂]
        have h2 : x s * y s < 19 / 20 := by
          have := hb₁ hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
        rcases hmem.2 with hxlt | hplt <;> linarith
      have hlb_new : ta + ε ≤ ta := le_csInf hne fun s hs => by
        by_contra hlt; push_neg at hlt
        exact hno_in s ⟨csInf_le hT_bdd hs, hlt.le⟩ hs
      linarith
    -- Step D: On `[t₁, 120]`, `y' s ≥ 1 / 20` ⇒ `L' s ≤ -1 / 400` ⇒ `L 120 < δ² / 2`!
    have hL_drop : AntitoneOn (fun s => L s + (1 / 400 : ℝ) * s) (Set.Icc t₁ 120) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₁ 120)
        (fun s _ => ((hasDerivAt_loss_ode hode s).add
          ((hasDerivAt_id s).const_mul (1 / 400))).continuousAt.continuousWithinAt)
        (fun s _ => ((hasDerivAt_loss_ode hode s).add
          ((hasDerivAt_id s).const_mul (1 / 400))).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hsI : s ∈ Set.Icc t₁ 120 := interior_subset hs
          have hlin : HasDerivAt (fun u => (1 / 400 : ℝ) * u) (1 / 400) s := by
            simpa only [mul_one] using (hasDerivAt_id s).const_mul (1 / 400 : ℝ)
          have hd : HasDerivAt (fun u => L u + (1 / 400 : ℝ) * u)
              (- ∑ i : Fin 3, (stairNegGrad (fun _ => 1) (w s) i) ^ 2 + 1 / 400) s :=
            (hasDerivAt_loss_ode hode s).add hlin
          rw [hd.deriv]
          have hok := hreg_post s hsI
          have h0s : 0 ≤ s := le_trans ht₁S.1.1 hsI.1
          have hzy_s : z s ≤ y s := by
            have hms : MonotoneOn (fun u => y u ^ 2 - z u ^ 2) (Set.Icc t₁ s) :=
              monotoneOn_of_deriv_nonneg (convex_Icc t₁ s)
                (fun u _ => (((hy_d u).pow 2).sub ((hz_d u).pow 2)).continuousAt.continuousWithinAt)
                (fun u _ => (((hy_d u).pow 2).sub ((hz_d u).pow 2)).differentiableAt.differentiableWithinAt)
                fun u hu => by
                  have huI : u ∈ Set.Icc t₁ s := interior_subset hu
                  have hu1 : HasDerivAt (fun v => y v ^ 2)
                      (2 * y u * (x u * (1 - x u * y u) + x u * z u * (1 - x u * y u * z u))) u :=
                    ((hy_d u).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
                  have hu2 : HasDerivAt (fun v => z v ^ 2)
                      (2 * z u * (x u * y u * (1 - x u * y u * z u))) u :=
                    ((hz_d u).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
                  have hsubu : HasDerivAt (fun v => y v ^ 2 - z v ^ 2)
                      (2 * (1 - x u * y u) * (x u * y u)) u :=
                    (hu1.sub hu2).congr_deriv (by ring)
                  rw [hsubu.deriv]
                  have hoku := hreg_post u ⟨huI.1, le_trans huI.2 hsI.2⟩
                  exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [hoku.2]))
                    (mul_nonneg (hnn u (le_trans ht₁S.1.1 huI.1) 0) (hnn u (le_trans ht₁S.1.1 huI.1) 1))
            have := hms (Set.left_mem_Icc.mpr hsI.1) (Set.right_mem_Icc.mpr hsI.1) hsI.1
            have h0 : z t₁ ≤ y t₁ := (hord₁ t₁ ⟨ht₁S.1.1, le_refl _⟩).2.1 1 2 (by norm_num)
            nlinarith [hnn t₁ ht₁S.1.1 1, hnn t₁ ht₁S.1.1 2, hnn s h0s 1, hnn s h0s 2]
          have hy1 : y s ≤ 1 := by nlinarith [hnn s h0s 1]
          have hp2 : x s * y s * z s ≤ 1 := by nlinarith [hnn s h0s 2]
          have hys_ge : 1 / 20 ≤ stairNegGrad (fun _ => 1) (w s) 1 := by
            rw [(k3_grad_exact (w s)).2.1]
            change 1 / 20 ≤ x s * (1 - x s * y s) + x s * z s * (1 - x s * y s * z s)
            have ht1 : 1 / 20 ≤ x s * (1 - x s * y s) := by nlinarith [hok.1, hok.2]
            have ht2 : 0 ≤ x s * z s * (1 - x s * y s * z s) :=
              mul_nonneg (mul_nonneg (hnn s h0s 0) (hnn s h0s 2)) (by linarith)
            linarith
          have hsq_ge : (1 / 400 : ℝ) ≤ ∑ i : Fin 3, (stairNegGrad (fun _ => 1) (w s) i) ^ 2 := by
            have := Finset.single_le_sum (f := fun i : Fin 3 => (stairNegGrad (fun _ => 1) (w s) i) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
            nlinarith
          linarith
    have hfin := hL_drop (Set.left_mem_Icc.mpr (by linarith [ht₁S.1.2]))
      (Set.right_mem_Icc.mpr (by linarith [ht₁S.1.2])) (by linarith [ht₁S.1.2])
    have hL120 := hno 120 (by norm_num) (le_refl _)
    dsimp only [δ] at hL120
    linarith [ht₁S.1.2, hLt₁_le]
  obtain ⟨T, hT0, hTbd, hLT⟩ := hL_hit
  have hsub := staircase_all_K_sublevel_global_exp_conv hode (δ := δ) (T₀ := T)
    (by norm_num) (by norm_num) hLT (hnn T hT0)
  exact ⟨T, hT0, hTbd, hLT, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2⟩

/-! ### 6. Concrete Witness -/

/-- **D53 Concrete Witnesses**:
1. Zero-hypothesis `K = 2` unconditional `D50` convergence (`T ≤ 100`, `e^{-2(t-T)/25}`);
2. Zero-hypothesis `K = 3` unconditional global exponential convergence (`T ≤ 120`, `δ = 19/20`);
3. Exact `K`-independent sublevel PL rate `μ(1/2) = 1 / 144` for all `K ≥ 1`. -/
theorem d53_staircase_unconditional_witness :
    (∀ w : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 2, w 0 i = 0) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
        ∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
    (∀ w : ℝ → Fin 3 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 3, w 0 i = 0) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 120 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 361 / 800 ∧
        Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
        (∀ i : Fin 3, Tendsto (fun t => w t i) atTop (𝓝 1))) ∧
    ((1 - (1 / 2 : ℝ)) ^ 4 / (4 * (1 + (1 / 2 : ℝ)) ^ 2) = 1 / 144) := by
  refine ⟨fun w hode hw0 => ?_, fun w hode hw0 => ?_, by norm_num⟩
  · obtain ⟨T, hT0, hTbd, hLT, hdec, _, _⟩ := (staircase_k2_gf_unconditional_d50 hode hw0).2
    exact ⟨T, hT0, hTbd, hLT, hdec⟩
  · obtain ⟨T, hT0, hTbd, hLT, _, hLlim, hwlim⟩ := staircase_k3_gf_unconditional hode hw0
    exact ⟨T, hT0, hTbd, by norm_num at hLT; exact hLT, hLlim, hwlim⟩

end TheoryLab.NNSubRiemannian.D53StaircaseUncond
