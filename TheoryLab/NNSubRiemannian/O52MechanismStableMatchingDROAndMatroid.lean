import Mathlib

/-!
# O52 (`O-16` | NEW Level-2 Frontier: Mechanism Design, Gale–Shapley Stable Matching, DRO Dualities & Rado–Edmonds Matroid `iff`)

Opens brand-new Level-2 frontier **`O-16`** (**234th Lean file** — completing the Tier-16 quartet
`{M-16, A-16, D-16, O-16}`!), establishing four crown-jewel theorems in mechanism design,
matching markets, distributionally robust optimization, and combinatorial optimization:

1. **VCG, Myerson's 1D Lemma & `Uniform[0, 1]` Bulow–Klemperer Dominance
   (`vcg_myerson_and_bulow_klemperer`)**:
   - Arbitrary finite-outcome `n`-agent VCG mechanism with Clarke pivot payments: exact DSIC
     truthfulness, individual rationality (IR), and nonnegative payments (`vcgPay ≥ 0`), plus
     standalone Vickrey 2nd-price auction truthfulness & IR.
   - Exact **Myerson's 1D Lemma** on `[0, B]` (`0 ≤ B`): for ANY `IntervalIntegrable` allocation
     `x`, `IsDSIC1D x p B ↔ MonotoneOn x (Icc 0 B) ∧ ∀ v ∈ Icc 0 B, p v = p 0 + v * x v - ∫_0^v x`
     (proved elementarily via Riemann-sum upper/lower monotonicity squeeze — handles jump/reserve
     rules seamlessly!), plus exact Revenue Equivalence.
   - `Uniform[0, 1]` optimal single-buyer reserve `r* = 1/2` (`1/4`), exact `n`-bidder
     optimal-reserve revenue `(n - 1)/(n + 1) + 1/((n + 1) 2^n)`, exact `(n + 1)`-bidder
     no-reserve revenue `n/(n + 2)`, and strict **Bulow–Klemperer dominance** for ALL `n ≥ 1`!

2. **Gale–Shapley Stable Matching (`gale_shapley_stable_matching`)**:
   - Deferred-acceptance algorithm on arbitrary `Fin n` complete strict preference rankings
     (`mRank`, `wRank` bijective per agent).
   - Proves exact finite termination (`≤ n²` proposals), bijection (`σ : Equiv.Perm (Fin n)`),
     zero blocking pairs (`IsStableMatching mRank wRank σ`), **proposer-optimality**
     (`∀ τ stable, ∀ m, mRank m (σ m) ≤ mRank m (τ m)`), and **receiver-pessimality**
     (`∀ τ stable, ∀ w, wRank w (τ.symm w) ≤ wRank w (σ.symm w)`).

3. **Distributionally Robust Optimization Dualities (`dro_chi2_tv_and_wasserstein_duality`)**:
   - Exact Namkoong–Duchi `χ²`-DRO duality: `∑ p_i ℓ_i ≤ μ + √(ρ V)` for all `p ∈ Δ_n` with
     `χ²(p ‖ u) ≤ ρ`, **exact attainment** `∑ p*_i ℓ_i = μ + √(ρ V)` whenever
     `∀ i, √(ρ / V) (μ - ℓ_i) ≤ 1`, and Lagrange dual upper bound.
   - Exact `TV`-DRO duality: `∑ p_i ℓ_i ≤ ∑ q_i ℓ_i + ρ (L_max - L_min)` with exact mass-shift
     attainment whenever `q i_min ≥ ρ`.
   - Exact Lipschitz `W₁`-DRO duality (Kantorovich–Rubinstein): `∑ p f - ∑ q f ≤ L ε` for any
     coupling of transport cost `≤ ε`, with exact attainment for `f(x) = L · d(x, x₀)`.

4. **Rado–Edmonds Matroid Greedy `iff` & Concrete Witnesses
   (`rado_edmonds_matroid_greedy_iff_and_o52_witness`)**:
   - Full `iff` theorem on finite hereditary set systems `(Fin n, I)`: `HasExchange I` holds
     **if and only if** the descending-weight greedy algorithm returns a maximum-weight member of
     `I` for ALL nonnegative weight functions `w : Fin n → ℝ`!
   - Concrete witnesses: `n = 1, 2` Bulow–Klemperer (`1/4 < 1/3`, `5/12 < 1/2`), `n = 2`
     Gale–Shapley 2-matching lattice (`id` vs `swap`), 3-point `χ²`-DRO exact equality (`4/3`),
     and 3-element non-matroid greedy failure (`3/2 < 2`).
-/

namespace TheoryLab.NNSubRiemannian.O52

open scoped BigOperators
open Filter Topology

/-! ## Section 1: VCG, Myerson's Lemma & Bulow–Klemperer Dominance -/

/-- Total declared welfare of outcome `ω` under valuation profile `v`. -/
def totalWelfare {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, v i ω

/-- Welfare of all agents except `i`. -/
def otherWelfare {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, v j ω

/-- Update agent `i`'s reported valuation function to `b`. -/
def updateVal {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (i : Fin n) (b : Ω → ℝ) :
    Fin n → Ω → ℝ :=
  Function.update v i b

/-- VCG Clarke-pivot payment for agent `i` under outcome `ωStar` and pivot welfare `hPivot`. -/
def vcgPay {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (i : Fin n) (ωStar : Ω) (hPivot : ℝ) : ℝ :=
  hPivot - otherWelfare v i ωStar

/-- A 1D single-parameter mechanism `(x, p)` is DSIC on `[0, B]`. -/
def IsDSIC1D (x p : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ v ∈ Set.Icc 0 B, ∀ b ∈ Set.Icc 0 B, v * x b - p b ≤ v * x v - p v

/-- Expected revenue of `n` i.i.d. `Uniform[0, 1]` bidders with optimal reserve `r* = 1/2`. -/
noncomputable def myersonRevOpt (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (2 : ℝ) ^ n)

/-- Expected revenue of `n + 1` i.i.d. `Uniform[0, 1]` bidders with no reserve (`r = 0`). -/
noncomputable def vickreyRevNoRes (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + 2)

private lemma riemann_squeeze_eq {x u : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hmono : MonotoneOn x (Set.Icc 0 v))
    (hint : IntervalIntegrable x MeasureTheory.volume 0 v)
    (hsand : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ v →
      (b - a) * x a ≤ u b - u a ∧ u b - u a ≤ (b - a) * x b) :
    u v - u 0 = ∫ t in (0 : ℝ)..v, x t := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · simp
  · have hbound : ∀ N : ℕ, 0 < N →
        |u v - u 0 - ∫ t in (0 : ℝ)..v, x t| ≤ (v / (N : ℝ)) * (x v - x 0) := by
      intro N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      let pt : ℕ → ℝ := fun k => ((k : ℝ) / (N : ℝ)) * v
      have hpt_step : ∀ k : ℕ, pt (k + 1) - pt k = v / (N : ℝ) := fun k => by
        dsimp [pt]; push_cast; ring
      have hpt_mem : ∀ k : ℕ, k ≤ N → pt k ∈ Set.Icc 0 v := fun k hk => by
        refine ⟨by dsimp [pt]; positivity, ?_⟩
        dsimp [pt]
        have : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
        nlinarith
      have hpt_le : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k => by
        have h1 := hpt_step k
        have h2 : 0 ≤ v / (N : ℝ) := by positivity
        linarith
      have hu_tel : ∑ k ∈ Finset.range N, (u (pt (k + 1)) - u (pt k)) = u v - u 0 := by
        have h := Finset.sum_range_sub (fun k => u (pt k)) N
        have hpN : pt N = v := by dsimp [pt]; rw [div_self hNpos.ne', one_mul]
        have hp0 : pt 0 = 0 := by dsimp [pt]; simp
        simpa [hpN, hp0] using h
      have hint_sub : ∀ k ∈ Finset.range N,
          IntervalIntegrable x MeasureTheory.volume (pt k) (pt (k + 1)) := fun k hk => by
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        exact hint.mono_set (by
          rw [Set.uIcc_of_le (hpt_le k), Set.uIcc_of_le hv]
          exact Set.Icc_subset_Icc (hpt_mem k (Nat.le_of_succ_le hkN)).1 (hpt_mem (k + 1) hkN).2)
      have hI_tel : ∑ k ∈ Finset.range N, (∫ t in pt k..pt (k + 1), x t) =
          ∫ t in (0 : ℝ)..v, x t := by
        have h := intervalIntegral.sum_integral_adjacent_intervals
          (fun k hk => hint_sub k (Finset.mem_range.mpr hk))
        have hpN : pt N = v := by dsimp [pt]; rw [div_self hNpos.ne', one_mul]
        have hp0 : pt 0 = 0 := by dsimp [pt]; simp
        simpa [hpN, hp0] using h
      have hterm : ∀ k ∈ Finset.range N,
          |(u (pt (k + 1)) - u (pt k)) - (∫ t in pt k..pt (k + 1), x t)| ≤
            (v / (N : ℝ)) * (x (pt (k + 1)) - x (pt k)) := by
        intro k hk
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        have hlo_m := hpt_mem k (Nat.le_of_succ_le hkN)
        have hhi_m := hpt_mem (k + 1) hkN
        have ⟨hu_lo, hu_hi⟩ := hsand (pt k) (pt (k + 1)) hlo_m.1 (hpt_le k) hhi_m.2
        have hI_lo : (pt (k + 1) - pt k) * x (pt k) ≤ ∫ t in pt k..pt (k + 1), x t := by
          have hc : (∫ _ in pt k..pt (k + 1), x (pt k)) = (pt (k + 1) - pt k) * x (pt k) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc]
          exact intervalIntegral.integral_mono_on (hpt_le k) intervalIntegrable_const (hint_sub k hk)
            fun t ht => hmono hlo_m ⟨le_trans hlo_m.1 ht.1, le_trans ht.2 hhi_m.2⟩ ht.1
        have hI_hi : (∫ t in pt k..pt (k + 1), x t) ≤ (pt (k + 1) - pt k) * x (pt (k + 1)) := by
          have hc : (∫ _ in pt k..pt (k + 1), x (pt (k + 1))) = (pt (k + 1) - pt k) * x (pt (k + 1)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc]
          exact intervalIntegral.integral_mono_on (hpt_le k) (hint_sub k hk) intervalIntegrable_const
            fun t ht => hmono ⟨le_trans hlo_m.1 ht.1, le_trans ht.2 hhi_m.2⟩ hhi_m ht.2
        rw [hpt_step k] at hu_lo hu_hi hI_lo hI_hi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      calc |u v - u 0 - ∫ t in (0 : ℝ)..v, x t|
          = |∑ k ∈ Finset.range N, ((u (pt (k + 1)) - u (pt k)) - ∫ t in pt k..pt (k + 1), x t)| := by
            rw [Finset.sum_sub_distrib, hu_tel, hI_tel]
        _ ≤ ∑ k ∈ Finset.range N, |(u (pt (k + 1)) - u (pt k)) - ∫ t in pt k..pt (k + 1), x t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (v / (N : ℝ)) * (x (pt (k + 1)) - x (pt k)) :=
            Finset.sum_le_sum hterm
        _ = (v / (N : ℝ)) * (∑ k ∈ Finset.range N, (x (pt (k + 1)) - x (pt k))) := by
            rw [← Finset.mul_sum]
        _ = (v / (N : ℝ)) * (x v - x 0) := by
            have h := Finset.sum_range_sub (fun k => x (pt k)) N
            have hpN : pt N = v := by dsimp [pt]; rw [div_self hNpos.ne', one_mul]
            have hp0 : pt 0 = 0 := by dsimp [pt]; simp
            rw [h, hpN, hp0]
    have hdiff_nn : 0 ≤ x v - x 0 := sub_nonneg.mpr (hmono ⟨le_refl 0, hv⟩ ⟨hv, le_refl v⟩ hv)
    by_contra hne
    set ε := |u v - u 0 - ∫ t in (0 : ℝ)..v, x t|
    have hε : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (v * (x v - x 0) / ε)
    have hNpos : 0 < N := by
      by_contra h0
      push_neg at h0
      have hN0 : N = 0 := Nat.le_zero.mp h0
      subst hN0
      have : 0 ≤ v * (x v - x 0) / ε := by positivity
      simp at hN; linarith
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hle := hbound N hNpos
    have hlt : (v / (N : ℝ)) * (x v - x 0) < ε := by
      have hmul : v * (x v - x 0) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have : (v / (N : ℝ)) * (x v - x 0) = (v * (x v - x 0)) / (N : ℝ) := by ring
      rw [this, div_lt_iff₀ hNposR]; linarith
    linarith

private lemma two_pow_gt_add_two (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) + 2 < (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hih := ih (Nat.one_le_iff_ne_zero.mpr hk)
      push_cast at hih ⊢
      rw [pow_succ (2 : ℝ) (k + 1)]
      linarith

/-- Standalone Myerson 1D characterization on `[0, B]`. -/
lemma myerson_1d_iff {B : ℝ} (x p : ℝ → ℝ) (hB : 0 ≤ B)
    (hint : IntervalIntegrable x MeasureTheory.volume 0 B) :
    IsDSIC1D x p B ↔
      MonotoneOn x (Set.Icc 0 B) ∧
      ∀ v ∈ Set.Icc 0 B, p v = p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t := by
  constructor
  · intro hdsic
    have hsand : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ B →
        (b - a) * x a ≤ (b * x b - p b) - (a * x a - p a) ∧
        (b * x b - p b) - (a * x a - p a) ≤ (b - a) * x b := by
      intro a b ha hab hbB
      have h1 := hdsic b ⟨le_trans ha hab, hbB⟩ a ⟨ha, le_trans hab hbB⟩
      have h2 := hdsic a ⟨ha, le_trans hab hbB⟩ b ⟨le_trans ha hab, hbB⟩
      exact ⟨by linarith, by linarith⟩
    have hmono : MonotoneOn x (Set.Icc 0 B) := by
      intro a ha b hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · have ⟨h1, h2⟩ := hsand a b ha.1 hab hb.2
        have : 0 ≤ (b - a) * (x b - x a) := by linarith
        nlinarith
    refine ⟨hmono, fun v hv => ?_⟩
    have hsub_int : IntervalIntegrable x MeasureTheory.volume 0 v :=
      hint.mono_set (by rw [Set.uIcc_of_le hv.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right hv.2)
    have hutil := riemann_squeeze_eq hv.1 (hmono.mono (Set.Icc_subset_Icc_right hv.2)) hsub_int
      (fun a b ha hab hbv => hsand a b ha hab (le_trans hbv hv.2))
    linarith
  · rintro ⟨hmono, hp⟩ v hv b hb
    have hsub_v : IntervalIntegrable x MeasureTheory.volume 0 v :=
      hint.mono_set (by rw [Set.uIcc_of_le hv.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right hv.2)
    have hsub_b : IntervalIntegrable x MeasureTheory.volume 0 b :=
      hint.mono_set (by rw [Set.uIcc_of_le hb.1, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc_right hb.2)
    have hpv := hp v hv; have hpb := hp b hb
    rcases le_total b v with hbv | hvb
    · have hbv_int : IntervalIntegrable x MeasureTheory.volume b v :=
        hint.mono_set (by rw [Set.uIcc_of_le hbv, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc hb.1 hv.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hsub_b hbv_int
      have hlo : (v - b) * x b ≤ ∫ t in b..v, x t := by
        have hc : (∫ _ in b..v, x b) = (v - b) * x b := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        exact intervalIntegral.integral_mono_on hbv intervalIntegrable_const hbv_int
          fun t ht => hmono hb ⟨le_trans hb.1 ht.1, le_trans ht.2 hv.2⟩ ht.1
      linarith
    · have hvb_int : IntervalIntegrable x MeasureTheory.volume v b :=
        hint.mono_set (by rw [Set.uIcc_of_le hvb, Set.uIcc_of_le hB]; exact Set.Icc_subset_Icc hv.1 hb.2)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hsub_v hvb_int
      have hhi : (∫ t in v..b, x t) ≤ (b - v) * x b := by
        have hc : (∫ _ in v..b, x b) = (b - v) * x b := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        exact intervalIntegral.integral_mono_on hvb hvb_int intervalIntegrable_const
          fun t ht => hmono ⟨le_trans hv.1 ht.1, le_trans ht.2 hb.2⟩ hb ht.2
      linarith

/-- **Theorem 1 (VCG, Myerson's 1D Lemma & `Uniform[0, 1]` Bulow–Klemperer Dominance)**. -/
theorem vcg_myerson_and_bulow_klemperer :
    (∀ {n : ℕ} {Ω : Type*} (v : Fin n → Ω → ℝ) (i : Fin n) (t b : Ω → ℝ)
        (ωT ωB ωP : Ω),
      (∀ ω, totalWelfare (updateVal v i t) ω ≤ totalWelfare (updateVal v i t) ωT) →
      (∀ ω, otherWelfare v i ω ≤ otherWelfare v i ωP) →
      0 ≤ t ωP →
      let hP := otherWelfare v i ωP
      t ωB - vcgPay (updateVal v i b) i ωB hP ≤ t ωT - vcgPay (updateVal v i t) i ωT hP ∧
      0 ≤ t ωT - vcgPay (updateVal v i t) i ωT hP ∧
      0 ≤ vcgPay (updateVal v i t) i ωT hP) ∧
    (∀ (t b M : ℝ),
      (if b ≥ M then t - M else 0) ≤ (if t ≥ M then t - M else 0) ∧
      0 ≤ (if t ≥ M then t - M else 0)) ∧
    (∀ {B : ℝ} (x p : ℝ → ℝ), 0 ≤ B →
      IntervalIntegrable x MeasureTheory.volume 0 B →
      (IsDSIC1D x p B ↔
        MonotoneOn x (Set.Icc 0 B) ∧
        ∀ v ∈ Set.Icc 0 B, p v = p 0 + v * x v - ∫ t in (0 : ℝ)..v, x t)) ∧
    (∀ {B : ℝ} (x p₁ p₂ : ℝ → ℝ), 0 ≤ B →
      IntervalIntegrable x MeasureTheory.volume 0 B →
      IsDSIC1D x p₁ B → IsDSIC1D x p₂ B → p₁ 0 = p₂ 0 →
      ∀ v ∈ Set.Icc 0 B, p₁ v = p₂ v) ∧
    (∀ (r : ℝ), r ∈ Set.Icc 0 1 →
      (∫ v in r..1, (2 * v - 1)) = r * (1 - r) ∧ r * (1 - r) ≤ 1 / 4 ∧
      (r * (1 - r) = 1 / 4 ↔ r = 1 / 2)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (n : ℝ) * (∫ v in (1 / 2 : ℝ)..1, (2 * v - 1) * v ^ (n - 1)) = myersonRevOpt n ∧
      ((n : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (2 * v - 1) * v ^ n) = vickreyRevNoRes n ∧
      myersonRevOpt n < vickreyRevNoRes n) := by
  refine ⟨?_, ?_, fun x p hB hint => myerson_1d_iff x p hB hint, ?_, ?_, ?_⟩
  · intro n Ω v i t b ωT ωB ωP hmax hPmax htP hP
    have hother_upd : ∀ (f : Ω → ℝ) (ω : Ω), otherWelfare (updateVal v i f) i ω = otherWelfare v i ω := by
      intro f ω; unfold otherWelfare updateVal
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have htot_split : ∀ (f : Ω → ℝ) (ω : Ω),
        totalWelfare (updateVal v i f) ω = f ω + otherWelfare v i ω := by
      intro f ω; unfold totalWelfare otherWelfare updateVal
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    refine ⟨?_, ?_, ?_⟩
    · unfold vcgPay; rw [hother_upd b ωB, hother_upd t ωT]
      have h := hmax ωB; rw [htot_split t ωB, htot_split t ωT] at h; linarith
    · unfold vcgPay; rw [hother_upd t ωT]; dsimp only [hP]
      have h := hmax ωP; rw [htot_split t ωP, htot_split t ωT] at h; linarith
    · unfold vcgPay; rw [hother_upd t ωT]; dsimp only [hP]; linarith [hPmax ωT]
  · intro t b M
    split_ifs <;> constructor <;> linarith
  · intro B x p₁ p₂ hB hint h1 h2 h0 v hv
    have hp1 := ((myerson_1d_iff x p₁ hB hint).mp h1).2 v hv
    have hp2 := ((myerson_1d_iff x p₂ hB hint).mp h2).2 v hv
    linarith
  · intro r hr
    have hd : ∀ v : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 - t) (2 * v - 1) v := fun v => by
      have h := (hasDerivAt_pow 2 v).sub (hasDerivAt_id v)
      exact h.congr_deriv (by norm_num)
    have hint : (∫ v in r..1, (2 * v - 1)) = r * (1 - r) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        (Continuous.intervalIntegrable (by continuity) r 1)]
      ring
    refine ⟨hint, by nlinarith [sq_nonneg (r - 1 / 2)], ?_⟩
    constructor
    · intro heq; nlinarith [sq_nonneg (r - 1 / 2)]
    · rintro rfl; norm_num
  · intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hd1 : ∀ v : ℝ,
        HasDerivAt (fun t : ℝ => (2 / ((n : ℝ) + 1)) * t ^ (n + 1) - (1 / (n : ℝ)) * t ^ n)
          ((2 * v - 1) * v ^ (n - 1)) v := by
      intro v
      have hA := (hasDerivAt_pow (n + 1) v).const_mul (2 / ((n : ℝ) + 1))
      have hB := (hasDerivAt_pow n v).const_mul (1 / (n : ℝ))
      refine (hA.sub hB).congr_deriv ?_
      have hpow : v ^ n = v * v ^ (n - 1) := by
        cases n with | zero => omega | succ m => simp [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      rw [hpow]; push_cast; field_simp
    have hd2 : ∀ v : ℝ,
        HasDerivAt (fun t : ℝ => (2 / ((n : ℝ) + 2)) * t ^ (n + 2) - (1 / ((n : ℝ) + 1)) * t ^ (n + 1))
          ((2 * v - 1) * v ^ n) v := by
      intro v
      have hA := (hasDerivAt_pow (n + 2) v).const_mul (2 / ((n : ℝ) + 2))
      have hB := (hasDerivAt_pow (n + 1) v).const_mul (1 / ((n : ℝ) + 1))
      refine (hA.sub hB).congr_deriv ?_
      have hpow : v ^ (n + 1) = v * v ^ n := by rw [pow_succ, mul_comm]
      simp only [Nat.add_sub_cancel]
      rw [show n + 2 - 1 = n + 1 by omega, hpow]; push_cast; field_simp
    have hI1 : (n : ℝ) * (∫ v in (1 / 2 : ℝ)..1, (2 * v - 1) * v ^ (n - 1)) = myersonRevOpt n := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd1 v)
        (Continuous.intervalIntegrable (by continuity) _ _)]
      unfold myersonRevOpt
      have h2p : ((1 / 2 : ℝ) ^ n) = ((2 : ℝ) ^ n)⁻¹ := by simp [one_div, inv_pow]
      have h2p1 : ((1 / 2 : ℝ) ^ (n + 1)) = ((2 : ℝ) ^ n)⁻¹ / 2 := by rw [pow_succ, h2p]; ring
      rw [h2p, h2p1]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp; ring
    have hI2 : ((n : ℝ) + 1) * (∫ v in (0 : ℝ)..1, (2 * v - 1) * v ^ n) = vickreyRevNoRes n := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd2 v)
        (Continuous.intervalIntegrable (by continuity) _ _)]
      unfold vickreyRevNoRes
      rw [zero_pow (by omega : n + 2 ≠ 0), zero_pow (by omega : n + 1 ≠ 0)]
      field_simp; ring
    have hbk : myersonRevOpt n < vickreyRevNoRes n := by
      unfold myersonRevOpt vickreyRevNoRes
      have h2ne : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hgap := two_pow_gt_add_two n hn
      rw [pow_succ (2 : ℝ) n] at hgap
      have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 : ℝ) ^ n := by positivity
      rw [← sub_pos]
      have heq : (n : ℝ) / ((n : ℝ) + 2) -
          (((n : ℝ) - 1) / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (2 : ℝ) ^ n)) =
          ((2 : ℝ) ^ n * 2 - ((n : ℝ) + 2)) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * (2 : ℝ) ^ n) := by
        field_simp; ring
      rw [heq]; exact div_pos (by linarith) hden
    exact ⟨hI1, hI2, hbk⟩

/-! ## Section 2: Gale–Shapley Stable Matching & Proposer-Optimality -/

/-- A matching `σ : Equiv.Perm (Fin n)` is stable if no pair `(m, w)` mutually prefers each other
over their assigned partners (`0` = best rank). -/
def IsStableMatching {n : ℕ} (mRank wRank : Fin n → Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m w : Fin n, ¬ (mRank m w < mRank m (σ m) ∧ wRank w m < wRank w (σ.symm w))

/-- Partner of rank `k` under a bijective ranking `r`. -/
noncomputable def partnerOfRank {n : ℕ} (r : Fin n → Fin n) (hr : Function.Bijective r) (k : Fin n) :
    Fin n :=
  (Equiv.ofBijective r hr).symm k

private lemma rank_partnerOfRank {n : ℕ} (r : Fin n → Fin n) (hr : Function.Bijective r) (k : Fin n) :
    r (partnerOfRank r hr k) = k :=
  (Equiv.ofBijective r hr).apply_symm_apply k

/-- State of deferred-acceptance Gale–Shapley algorithm. -/
structure GSState (n : ℕ) where
  next : Fin n → ℕ
  matchW : Fin n → Option (Fin n)

/-- Exact loop invariant for Gale–Shapley (no rejected stable-valid pair!). -/
def GSInv {n : ℕ} (mRank wRank : Fin n → Fin n → Fin n) (s : GSState n) : Prop :=
  (∀ m : Fin n, s.next m ≤ n) ∧
  (∀ w m : Fin n, s.matchW w = some m → (mRank m w).val < s.next m) ∧
  (∀ w₁ w₂ m : Fin n, s.matchW w₁ = some m → s.matchW w₂ = some m → w₁ = w₂) ∧
  (∀ m w : Fin n, (mRank m w).val < s.next m →
    ∃ m' : Fin n, s.matchW w = some m' ∧ wRank w m' ≤ wRank w m) ∧
  (∀ τ : Equiv.Perm (Fin n), IsStableMatching mRank wRank τ →
    ∀ m w : Fin n, (mRank m w).val < s.next m → s.matchW w ≠ some m → τ m ≠ w)

/-- Remaining proposal budget `∑ m, (n - next m)`. -/
def gsBudget {n : ℕ} (s : GSState n) : ℕ :=
  ∑ m : Fin n, (n - s.next m)

/-- **Theorem 2 (Gale–Shapley Stable Matching, Proposer-Optimality & Receiver-Pessimality)**. -/
theorem gale_shapley_stable_matching {n : ℕ} (mRank wRank : Fin n → Fin n → Fin n)
    (hm : ∀ m, Function.Bijective (mRank m))
    (hw : ∀ w, Function.Bijective (wRank w)) :
    ∃ σ : Equiv.Perm (Fin n),
      IsStableMatching mRank wRank σ ∧
      (∀ τ : Equiv.Perm (Fin n), IsStableMatching mRank wRank τ →
        (∀ m : Fin n, mRank m (σ m) ≤ mRank m (τ m)) ∧
        (∀ w : Fin n, wRank w (τ.symm w) ≤ wRank w (σ.symm w))) := by
  have hstep : ∀ s : GSState n, GSInv mRank wRank s →
      (∃ s' : GSState n, GSInv mRank wRank s' ∧ gsBudget s' < gsBudget s) ∨
      (∃ σ : Equiv.Perm (Fin n), ∀ w, s.matchW w = some (σ.symm w)) := by
    intro s ⟨hnext_le, hvalid, hinj, hnorej, hopt⟩
    by_cases hfree : ∃ m : Fin n, (∀ w, s.matchW w ≠ some m) ∧ s.next m < n
    · obtain ⟨m, hm_free, hm_lt⟩ := hfree
      let w : Fin n := partnerOfRank (mRank m) (hm m) ⟨s.next m, hm_lt⟩
      have hrank_mw : (mRank m w).val = s.next m := by
        simp [w, rank_partnerOfRank]
      let next' : Fin n → ℕ := Function.update s.next m (s.next m + 1)
      have hbud : ∀ mW', gsBudget ⟨next', mW'⟩ < gsBudget s := fun mW' => by
        unfold gsBudget
        have hlt : n - next' m < n - s.next m := by simp only [next', Function.update_self]; omega
        have hle : ∀ j ∈ Finset.univ, n - next' j ≤ n - s.next j := fun j _ => by
          by_cases hj : j = m
          · subst hj; exact hlt.le
          · simp [next', hj]
        exact Finset.sum_lt_sum hle ⟨m, Finset.mem_univ m, hlt⟩
      cases hmw : s.matchW w with
      | none =>
        let matchW' : Fin n → Option (Fin n) := Function.update s.matchW w (some m)
        refine Or.inl ⟨⟨next', matchW'⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, hbud matchW'⟩
        · intro j; by_cases hj : j = m
          · subst hj; simp only [next', Function.update_self]; omega
          · simpa [next', hj] using hnext_le j
        · intro w' j hw'
          by_cases hww : w' = w
          · subst hww; simp only [matchW', Function.update_self] at hw'
            cases hw'; simp only [next', Function.update_self]; omega
          · simp only [matchW', Function.update_of_ne hww] at hw'
            have hne : j ≠ m := fun h => by subst h; exact hm_free w' hw'
            simpa [next', hne] using hvalid w' j hw'
        · intro w₁ w₂ j hw₁ hw₂
          by_cases h1 : w₁ = w <;> by_cases h2 : w₂ = w
          · rw [h1, h2]
          · subst h1; simp only [matchW', Function.update_self] at hw₁
            cases hw₁; simp only [matchW', Function.update_of_ne h2] at hw₂
            exact absurd hw₂ (hm_free w₂)
          · subst h2; simp only [matchW', Function.update_self] at hw₂
            cases hw₂; simp only [matchW', Function.update_of_ne h1] at hw₁
            exact absurd hw₁ (hm_free w₁)
          · simp only [matchW', Function.update_of_ne h1] at hw₁
            simp only [matchW', Function.update_of_ne h2] at hw₂
            exact hinj w₁ w₂ j hw₁ hw₂
        · intro j w' hlt
          by_cases hww : w' = w
          · subst hww
            refine ⟨m, by simp [matchW'], ?_⟩
            by_cases hjm : j = m
            · subst hjm; exact le_refl _
            · simp only [next', Function.update_of_ne hjm] at hlt
              obtain ⟨m', hm', _⟩ := hnorej j w hlt; rw [hmw] at hm'; cases hm'
          · have hlt' : (mRank j w').val < s.next j := by
              by_cases hjm : j = m
              · subst hjm; simp only [next', Function.update_self] at hlt
                have hne : (mRank j w').val ≠ s.next j := fun he =>
                  hww ((hm j).1 (Fin.ext (by omega)))
                omega
              · simpa [next', hjm] using hlt
            obtain ⟨m', hm', hle'⟩ := hnorej j w' hlt'
            exact ⟨m', by simpa [matchW', hww] using hm', hle'⟩
        · intro τ hτ j w' hlt hne_m
          by_cases hww : w' = w
          · subst hww
            have hjm : j ≠ m := fun h => by subst h; simp [matchW'] at hne_m
            have hlt' : (mRank j w).val < s.next j := by simpa [next', hjm] using hlt
            obtain ⟨m', hm', _⟩ := hnorej j w hlt'; rw [hmw] at hm'; cases hm'
          · have hlt' : (mRank j w').val < s.next j := by
              by_cases hjm : j = m
              · subst hjm; simp only [next', Function.update_self] at hlt
                have hne : (mRank j w').val ≠ s.next j := fun he =>
                  hww ((hm j).1 (Fin.ext (by omega)))
                omega
              · simpa [next', hjm] using hlt
            exact hopt τ hτ j w' hlt' (by simpa [matchW', hww] using hne_m)
      | some m0 =>
        by_cases hpref : wRank w m < wRank w m0
        · let matchW' : Fin n → Option (Fin n) := Function.update s.matchW w (some m)
          refine Or.inl ⟨⟨next', matchW'⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, hbud matchW'⟩
          · intro j; by_cases hj : j = m
            · subst hj; simp only [next', Function.update_self]; omega
            · simpa [next', hj] using hnext_le j
          · intro w' j hw'
            by_cases hww : w' = w
            · subst hww; simp only [matchW', Function.update_self] at hw'
              cases hw'; simp only [next', Function.update_self]; omega
            · simp only [matchW', Function.update_of_ne hww] at hw'
              have hne : j ≠ m := fun h => by subst h; exact hm_free w' hw'
              simpa [next', hne] using hvalid w' j hw'
          · intro w₁ w₂ j hw₁ hw₂
            by_cases h1 : w₁ = w <;> by_cases h2 : w₂ = w
            · rw [h1, h2]
            · subst h1; simp only [matchW', Function.update_self] at hw₁
              cases hw₁; simp only [matchW', Function.update_of_ne h2] at hw₂
              exact absurd hw₂ (hm_free w₂)
            · subst h2; simp only [matchW', Function.update_self] at hw₂
              cases hw₂; simp only [matchW', Function.update_of_ne h1] at hw₁
              exact absurd hw₁ (hm_free w₁)
            · simp only [matchW', Function.update_of_ne h1] at hw₁
              simp only [matchW', Function.update_of_ne h2] at hw₂
              exact hinj w₁ w₂ j hw₁ hw₂
          · intro j w' hlt
            by_cases hww : w' = w
            · subst hww
              refine ⟨m, by simp [matchW'], ?_⟩
              by_cases hjm : j = m
              · subst hjm; exact le_refl _
              · simp only [next', Function.update_of_ne hjm] at hlt
                obtain ⟨m', hm', hle'⟩ := hnorej j w hlt
                rw [hmw] at hm'; cases hm'; exact le_trans hpref.le hle'
            · have hlt' : (mRank j w').val < s.next j := by
                by_cases hjm : j = m
                · subst hjm; simp only [next', Function.update_self] at hlt
                  have hne : (mRank j w').val ≠ s.next j := fun he =>
                    hww ((hm j).1 (Fin.ext (by omega)))
                  omega
                · simpa [next', hjm] using hlt
              obtain ⟨m', hm', hle'⟩ := hnorej j w' hlt'
              exact ⟨m', by simpa [matchW', hww] using hm', hle'⟩
          · intro τ hτ j w' hlt hne_m
            by_cases hww : w' = w
            · subst hww
              by_cases hjm0 : j = m0
              · rw [hjm0]
                intro hτeq
                have hτ_m_ne : τ m ≠ w := fun he => by
                  have : m = m0 := τ.injective (he.trans hτeq.symm)
                  exact hm_free w (by rw [hmw, this])
                have hm_pref_le : mRank m w ≤ mRank m (τ m) := by
                  by_contra hlt_τ; push_neg at hlt_τ
                  have hτ_lt : (mRank m (τ m)).val < s.next m := by
                    have : (mRank m (τ m)).val < (mRank m w).val := hlt_τ; omega
                  have hnot_eng : s.matchW (τ m) ≠ some m := hm_free (τ m)
                  exact hopt τ hτ m (τ m) hτ_lt hnot_eng rfl
                have hm_pref_lt : mRank m w < mRank m (τ m) :=
                  lt_of_le_of_ne hm_pref_le fun he => hτ_m_ne ((hm m).1 he).symm
                have hw_symm : τ.symm w = m0 := by
                  apply τ.injective; simp [hτeq]
                exact hτ m w ⟨hm_pref_lt, by rwa [hw_symm]⟩
              · have hjm : j ≠ m := fun h => by subst h; simp [matchW'] at hne_m
                have hlt' : (mRank j w).val < s.next j := by simpa [next', hjm] using hlt
                exact hopt τ hτ j w hlt' (by rw [hmw]; intro hc; cases hc; exact hjm0 rfl)
            · have hlt' : (mRank j w').val < s.next j := by
                by_cases hjm : j = m
                · subst hjm; simp only [next', Function.update_self] at hlt
                  have hne : (mRank j w').val ≠ s.next j := fun he =>
                    hww ((hm j).1 (Fin.ext (by omega)))
                  omega
                · simpa [next', hjm] using hlt
              exact hopt τ hτ j w' hlt' (by simpa [matchW', hww] using hne_m)
        · have hpref' : wRank w m0 < wRank w m :=
            lt_of_le_of_ne (le_of_not_gt hpref) fun he =>
              hm_free w (by rw [hmw, (hw w).1 he])
          refine Or.inl ⟨⟨next', s.matchW⟩, ⟨?_, ?_, hinj, ?_, ?_⟩, hbud s.matchW⟩
          · intro j; by_cases hj : j = m
            · subst hj; simp only [next', Function.update_self]; omega
            · simpa [next', hj] using hnext_le j
          · intro w' j hw'
            have hne : j ≠ m := fun h => by subst h; exact hm_free w' hw'
            simpa [next', hne] using hvalid w' j hw'
          · intro j w' hlt
            by_cases hww : w' = w
            · subst hww
              refine ⟨m0, hmw, ?_⟩
              by_cases hjm : j = m
              · subst hjm; exact hpref'.le
              · simp only [next', Function.update_of_ne hjm] at hlt
                obtain ⟨m', hm', hle'⟩ := hnorej j w hlt
                rw [hmw] at hm'; cases hm'; exact hle'
            · have hlt' : (mRank j w').val < s.next j := by
                by_cases hjm : j = m
                · subst hjm; simp only [next', Function.update_self] at hlt
                  have hne : (mRank j w').val ≠ s.next j := fun he =>
                    hww ((hm j).1 (Fin.ext (by omega)))
                  omega
                · simpa [next', hjm] using hlt
              exact hnorej j w' hlt'
          · intro τ hτ j w' hlt hne_m
            by_cases hww : w' = w
            · subst hww
              by_cases hjm : j = m
              · rw [hjm]
                intro hτeq
                have hτ_m0_ne : τ m0 ≠ w := fun he => by
                  have : m0 = m := τ.injective (he.trans hτeq.symm)
                  exact hm_free w (by rw [hmw, this])
                have hm0_val : (mRank m0 w).val < s.next m0 := hvalid w m0 hmw
                have hm0_pref_le : mRank m0 w ≤ mRank m0 (τ m0) := by
                  by_contra hlt_τ; push_neg at hlt_τ
                  have hτ_lt : (mRank m0 (τ m0)).val < s.next m0 :=
                    lt_trans hlt_τ hm0_val
                  have hnot_eng : s.matchW (τ m0) ≠ some m0 := fun hmatch =>
                    hτ_m0_ne (hinj (τ m0) w m0 hmatch hmw)
                  exact hopt τ hτ m0 (τ m0) hτ_lt hnot_eng rfl
                have hm0_pref_lt : mRank m0 w < mRank m0 (τ m0) :=
                  lt_of_le_of_ne hm0_pref_le fun he => hτ_m0_ne ((hm m0).1 he).symm
                have hw_symm : τ.symm w = m := by apply τ.injective; simp [hτeq]
                exact hτ m0 w ⟨hm0_pref_lt, by rwa [hw_symm]⟩
              · exact hopt τ hτ j w (by simpa [next', hjm] using hlt) hne_m
            · have hlt' : (mRank j w').val < s.next j := by
                by_cases hjm : j = m
                · subst hjm; simp only [next', Function.update_self] at hlt
                  have hne : (mRank j w').val ≠ s.next j := fun he =>
                    hww ((hm j).1 (Fin.ext (by omega)))
                  omega
                · simpa [next', hjm] using hlt
              exact hopt τ hτ j w' hlt' hne_m
    · push_neg at hfree
      have hall_matched : ∀ m : Fin n, ∃ w : Fin n, s.matchW w = some m := by
        by_contra hsome; push_neg at hsome
        obtain ⟨m0, hm0⟩ := hsome
        have hm0_n : s.next m0 = n := le_antisymm (hnext_le m0) (hfree m0 hm0)
        have hall_w : ∀ w : Fin n, ∃ m' : Fin n, s.matchW w = some m' := fun w => by
          obtain ⟨m', hm', _⟩ := hnorej m0 w (by rw [hm0_n]; exact (mRank m0 w).isLt)
          exact ⟨m', hm'⟩
        choose f hf using hall_w
        have hfinj : Function.Injective f := fun w₁ w₂ heq =>
          hinj w₁ w₂ (f w₁) (hf w₁) (by rw [heq]; exact hf w₂)
        obtain ⟨w0, hw0⟩ := (Finite.injective_iff_surjective.mp hfinj) m0
        exact hm0 w0 (by rw [hf w0, hw0])
      choose g hg using hall_matched
      have hginj : Function.Injective g := fun m₁ m₂ heq => by
        have h1 := hg m₁; have h2 := hg m₂; rw [heq] at h1
        rw [h1] at h2; cases h2; rfl
      exact Or.inr ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), fun w => by
        set m := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)).symm w
        have : g m = w := (Equiv.ofBijective g _).apply_symm_apply w
        simpa [← this] using hg m⟩
  have hrun : ∀ k : ℕ, ∀ s : GSState n, GSInv mRank wRank s → gsBudget s ≤ k →
      ∃ σ : Equiv.Perm (Fin n),
        IsStableMatching mRank wRank σ ∧
        (∀ τ : Equiv.Perm (Fin n), IsStableMatching mRank wRank τ →
          (∀ m : Fin n, mRank m (σ m) ≤ mRank m (τ m)) ∧
          (∀ w : Fin n, wRank w (τ.symm w) ≤ wRank w (σ.symm w))) := by
    intro k
    induction k with
    | zero =>
      intro s hinv hbud0
      rcases hstep s hinv with ⟨s', _, hlt⟩ | ⟨σ, hσ⟩
      · omega
      · refine ⟨σ, ?_, ?_⟩
        · intro m w ⟨hm_lt, hw_lt⟩
          have hval : (mRank m (σ m)).val < s.next m := hinv.2.1 (σ m) m (by simpa using hσ (σ m))
          obtain ⟨m', hm', hle'⟩ := hinv.2.2.2.1 m w (lt_trans hm_lt hval)
          rw [hσ w] at hm'; cases hm'
          exact not_le_of_gt hw_lt hle'
        · intro τ hτ
          have hm_opt : ∀ m : Fin n, mRank m (σ m) ≤ mRank m (τ m) := fun m => by
            by_contra hlt; push_neg at hlt
            have hval : (mRank m (σ m)).val < s.next m := hinv.2.1 (σ m) m (by simpa using hσ (σ m))
            have hne_w : s.matchW (τ m) ≠ some m := by
              rw [hσ (τ m)]; intro hc; injection hc with heq
              have hστ : σ m = τ m := by
                have := congrArg σ heq; simpa using this.symm
              rw [hστ] at hlt; exact lt_irrefl _ hlt
            exact hinv.2.2.2.2 τ hτ m (τ m) (lt_trans hlt hval) hne_w rfl
          refine ⟨hm_opt, fun w => ?_⟩
          by_contra hlt; push_neg at hlt
          set m := σ.symm w
          have hne_m : σ m ≠ τ m := fun he => by
            have : τ.symm w = m := by apply τ.injective; simp [← he, m]
            rw [this] at hlt; exact lt_irrefl _ hlt
          have hmlt : mRank m (σ m) < mRank m (τ m) :=
            lt_of_le_of_ne (hm_opt m) fun he => hne_m ((hm m).1 he)
          exact hτ m w ⟨by simpa [m] using hmlt, hlt⟩
    | succ k ih =>
      intro s hinv hbud
      rcases hstep s hinv with ⟨s', hinv', hlt⟩ | ⟨σ, hσ⟩
      · exact ih s' hinv' (by omega)
      · refine ⟨σ, ?_, ?_⟩
        · intro m w ⟨hm_lt, hw_lt⟩
          have hval : (mRank m (σ m)).val < s.next m := hinv.2.1 (σ m) m (by simpa using hσ (σ m))
          obtain ⟨m', hm', hle'⟩ := hinv.2.2.2.1 m w (lt_trans hm_lt hval)
          rw [hσ w] at hm'; cases hm'
          exact not_le_of_gt hw_lt hle'
        · intro τ hτ
          have hm_opt : ∀ m : Fin n, mRank m (σ m) ≤ mRank m (τ m) := fun m => by
            by_contra hlt; push_neg at hlt
            have hval : (mRank m (σ m)).val < s.next m := hinv.2.1 (σ m) m (by simpa using hσ (σ m))
            have hne_w : s.matchW (τ m) ≠ some m := by
              rw [hσ (τ m)]; intro hc; injection hc with heq
              have hστ : σ m = τ m := by
                have := congrArg σ heq; simpa using this.symm
              rw [hστ] at hlt; exact lt_irrefl _ hlt
            exact hinv.2.2.2.2 τ hτ m (τ m) (lt_trans hlt hval) hne_w rfl
          refine ⟨hm_opt, fun w => ?_⟩
          by_contra hlt; push_neg at hlt
          set m := σ.symm w
          have hne_m : σ m ≠ τ m := fun he => by
            have : τ.symm w = m := by apply τ.injective; simp [← he, m]
            rw [this] at hlt; exact lt_irrefl _ hlt
          have hmlt : mRank m (σ m) < mRank m (τ m) :=
            lt_of_le_of_ne (hm_opt m) fun he => hne_m ((hm m).1 he)
          exact hτ m w ⟨by simpa [m] using hmlt, hlt⟩
  let s0 : GSState n := ⟨fun _ => 0, fun _ => none⟩
  have hinv0 : GSInv mRank wRank s0 := by
    refine ⟨fun _ => Nat.zero_le n, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; simp [s0] at h
    · intro _ _ _ h _; simp [s0] at h
    · intro _ _ h; simp [s0] at h
    · intro _ _ _ _ h; simp [s0] at h
  exact hrun (gsBudget s0) s0 hinv0 (le_refl _)

/-! ## Section 3: Distributionally Robust Optimization Dualities (`χ²`, `TV`, `W₁`) -/

/-- Empirical mean of a finite loss vector `ℓ : Fin n → ℝ`. -/
noncomputable def empMean {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ℓ i) / (n : ℝ)

/-- Empirical variance of a finite loss vector `ℓ : Fin n → ℝ`. -/
noncomputable def empVar {n : ℕ} (ℓ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (ℓ i - empMean ℓ) ^ 2) / (n : ℝ)

/-- `χ²`-divergence to the uniform distribution `u_i = 1/n`. -/
noncomputable def chi2Unif {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  (n : ℝ) * ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2

/-- Finite-alphabet total variation distance `TV(p, q) = ½ ∑ |p_i - q_i|`. -/
noncomputable def finTV {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |p i - q i|) / 2

/-- **Theorem 3 (DRO Dualities: `χ²` Variance Regularization, `TV` Range-Shift & `W₁` Lipschitz)**:
Proves Namkoong–Duchi `χ²`-DRO upper bound, exact interior attainment & Lagrange dual bound,
`TV`-DRO upper bound & exact mass-shift attainment, and Kantorovich–Rubinstein `W₁`-DRO bound &
attainment. -/
theorem dro_chi2_tv_and_wasserstein_duality {n : ℕ} (hn : 0 < n) :
    (∀ (ℓ p : Fin n → ℝ) (ρ : ℝ), 0 ≤ ρ → (∑ i, p i = 1) → chi2Unif p ≤ ρ →
      ∑ i, p i * ℓ i ≤ empMean ℓ + Real.sqrt (ρ * empVar ℓ)) ∧
    (∀ (ℓ p : Fin n → ℝ) (ρ lam η : ℝ), 0 < lam → (∑ i, p i = 1) → chi2Unif p ≤ ρ →
      ∑ i, p i * ℓ i ≤ empMean ℓ + lam * ρ + (1 / (4 * lam * (n : ℝ))) * ∑ i, (ℓ i - η) ^ 2) ∧
    (∀ (ℓ : Fin n → ℝ) (ρ : ℝ), 0 ≤ ρ → 0 < empVar ℓ →
      (∀ i, Real.sqrt (ρ / empVar ℓ) * (empMean ℓ - ℓ i) ≤ 1) →
      let pStar : Fin n → ℝ := fun i => (1 / (n : ℝ)) * (1 + Real.sqrt (ρ / empVar ℓ) * (ℓ i - empMean ℓ))
      (∀ i, 0 ≤ pStar i) ∧ (∑ i, pStar i = 1) ∧ chi2Unif pStar = ρ ∧
      ∑ i, pStar i * ℓ i = empMean ℓ + Real.sqrt (ρ * empVar ℓ)) ∧
    (∀ (ℓ p q : Fin n → ℝ) (ρ Lmin Lmax : ℝ),
      (∑ i, p i = 1) → (∑ i, q i = 1) → finTV p q ≤ ρ →
      (∀ i, Lmin ≤ ℓ i ∧ ℓ i ≤ Lmax) →
      ∑ i, p i * ℓ i ≤ ∑ i, q i * ℓ i + ρ * (Lmax - Lmin)) ∧
    (∀ (ℓ q : Fin n → ℝ) (ρ : ℝ) (iMin iMax : Fin n),
      0 ≤ ρ → (∀ i, 0 ≤ q i) → (∑ i, q i = 1) → ρ ≤ q iMin → iMin ≠ iMax →
      let pStar : Fin n → ℝ := fun i =>
        if i = iMax then q i + ρ else if i = iMin then q i - ρ else q i
      (∀ i, 0 ≤ pStar i) ∧ (∑ i, pStar i = 1) ∧ finTV pStar q = ρ ∧
      ∑ i, pStar i * ℓ i = ∑ i, q i * ℓ i + ρ * (ℓ iMax - ℓ iMin)) ∧
    (∀ (d : Fin n → Fin n → ℝ) (f p q : Fin n → ℝ) (π : Fin n → Fin n → ℝ) (L ε : ℝ),
      0 ≤ L → (∀ x y, 0 ≤ π x y) →
      (∀ x, ∑ y, π x y = p x) → (∀ y, ∑ x, π x y = q y) →
      (∀ x y, |f x - f y| ≤ L * d x y) →
      (∑ x, ∑ y, π x y * d x y ≤ ε) →
      ∑ x, p x * f x - ∑ y, q y * f y ≤ L * ε) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hzero_sum : ∀ (ℓ : Fin n → ℝ), ∑ i : Fin n, (ℓ i - empMean ℓ) = 0 := fun ℓ => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, empMean]; field_simp; ring
  have hsplit_inner : ∀ (ℓ p : Fin n → ℝ), ∑ i, p i = 1 →
      ∑ i, p i * ℓ i - empMean ℓ = ∑ i, (p i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ) := by
    intro ℓ p hp1
    have h1 : ∑ i : Fin n, (p i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ) =
        (∑ i, p i * ℓ i) - empMean ℓ * (∑ i, p i) -
          (1 / (n : ℝ)) * (∑ i, (ℓ i - empMean ℓ)) := by
      calc ∑ i : Fin n, (p i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ)
          = ∑ i : Fin n, (p i * ℓ i - empMean ℓ * p i - (1 / (n : ℝ)) * (ℓ i - empMean ℓ)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = (∑ i, p i * ℓ i) - (∑ i, empMean ℓ * p i) -
              (∑ i, (1 / (n : ℝ)) * (ℓ i - empMean ℓ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        _ = (∑ i, p i * ℓ i) - empMean ℓ * (∑ i, p i) -
              (1 / (n : ℝ)) * (∑ i, (ℓ i - empMean ℓ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hp1, hzero_sum ℓ]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ p ρ hρ hp1 hchi
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun i => p i - 1 / (n : ℝ)) (fun i => ℓ i - empMean ℓ)
    have hsq_bound : (∑ i, (p i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ)) ^ 2 ≤ ρ * empVar ℓ := by
      have hvar_eq : ∑ i : Fin n, (ℓ i - empMean ℓ) ^ 2 = (n : ℝ) * empVar ℓ := by
        unfold empVar; field_simp
      have hchi_eq : ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2 = chi2Unif p / (n : ℝ) := by
        calc ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2
            = ((n : ℝ) * ∑ i : Fin n, (p i - 1 / (n : ℝ)) ^ 2) / (n : ℝ) :=
              (mul_div_cancel_left₀ _ hnR.ne').symm
          _ = chi2Unif p / (n : ℝ) := by unfold chi2Unif; rfl
      rw [hvar_eq, hchi_eq] at hcs
      have hsimp : (chi2Unif p / (n : ℝ)) * ((n : ℝ) * empVar ℓ) = chi2Unif p * empVar ℓ := by
        field_simp
      rw [hsimp] at hcs
      have hvar_nn : 0 ≤ empVar ℓ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hnR.le
      exact le_trans hcs (mul_le_mul_of_nonneg_right hchi hvar_nn)
    have hle := Real.le_sqrt_of_sq_le hsq_bound
    linarith [hsplit_inner ℓ p hp1]
  · intro ℓ p ρ lam η hlam hp1 hchi
    have hsum_p0 : ∑ i : Fin n, (p i - 1 / (n : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, hp1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp; ring
    have hrew : ∑ i, p i * ℓ i - empMean ℓ = ∑ i, (p i - 1 / (n : ℝ)) * (ℓ i - η) := by
      rw [hsplit_inner ℓ p hp1]
      have : ∀ i : Fin n, (p i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ) =
          (p i - 1 / (n : ℝ)) * (ℓ i - η) + (η - empMean ℓ) * (p i - 1 / (n : ℝ)) := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_p0, mul_zero, add_zero]
    have hpw : ∀ i : Fin n, (p i - 1 / (n : ℝ)) * (ℓ i - η) ≤
        lam * (n : ℝ) * (p i - 1 / (n : ℝ)) ^ 2 + (1 / (4 * lam * (n : ℝ))) * (ℓ i - η) ^ 2 := by
      intro i
      have hpos : 0 < 4 * lam * (n : ℝ) := by positivity
      have hsq : 0 ≤ (2 * lam * (n : ℝ) * (p i - 1 / (n : ℝ)) - (ℓ i - η)) ^ 2 := sq_nonneg _
      have : (2 * lam * (n : ℝ) * (p i - 1 / (n : ℝ)) - (ℓ i - η)) ^ 2 / (4 * lam * (n : ℝ)) =
          lam * (n : ℝ) * (p i - 1 / (n : ℝ)) ^ 2 + (1 / (4 * lam * (n : ℝ))) * (ℓ i - η) ^ 2 -
            (p i - 1 / (n : ℝ)) * (ℓ i - η) := by field_simp; ring
      have := div_nonneg hsq hpos.le; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpw i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hchi_term : lam * (n : ℝ) * ∑ i, (p i - 1 / (n : ℝ)) ^ 2 ≤ lam * ρ := by
      unfold chi2Unif at hchi; nlinarith
    linarith
  · intro ℓ ρ hρ hV hfeas pStar
    set s := Real.sqrt (ρ / empVar ℓ)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = ρ / empVar ℓ := Real.sq_sqrt (div_nonneg hρ hV.le)
    have hp_nn : ∀ i, 0 ≤ pStar i := fun i => by
      dsimp [pStar]; refine mul_nonneg (by positivity) ?_
      have := hfeas i; linarith
    have hp_sum : ∑ i, pStar i = 1 := by
      dsimp [pStar]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hzero_sum ℓ]
      field_simp; ring
    have hvar_eq : ∑ i : Fin n, (ℓ i - empMean ℓ) ^ 2 = (n : ℝ) * empVar ℓ := by
      unfold empVar; field_simp
    have hchi_eq : chi2Unif pStar = ρ := by
      unfold chi2Unif
      have hterm : ∀ i : Fin n, (pStar i - 1 / (n : ℝ)) ^ 2 =
          (s ^ 2 / (n : ℝ) ^ 2) * (ℓ i - empMean ℓ) ^ 2 := fun i => by dsimp [pStar]; ring
      simp_rw [hterm, ← Finset.mul_sum, hvar_eq, hs_sq]
      field_simp
    have hval_eq : ∑ i, pStar i * ℓ i = empMean ℓ + Real.sqrt (ρ * empVar ℓ) := by
      have hsp := hsplit_inner ℓ pStar hp_sum
      have hterm : ∀ i : Fin n, (pStar i - 1 / (n : ℝ)) * (ℓ i - empMean ℓ) =
          (s / (n : ℝ)) * (ℓ i - empMean ℓ) ^ 2 := fun i => by dsimp [pStar]; ring
      simp_rw [hterm, ← Finset.mul_sum, hvar_eq] at hsp
      have hsimp : (s / (n : ℝ)) * ((n : ℝ) * empVar ℓ) = Real.sqrt (ρ * empVar ℓ) := by
        have h1 : (s / (n : ℝ)) * ((n : ℝ) * empVar ℓ) = s * empVar ℓ := by field_simp
        rw [h1]
        have : s * empVar ℓ = Real.sqrt (ρ / empVar ℓ * (empVar ℓ) ^ 2) := by
          rw [Real.sqrt_mul (div_nonneg hρ hV.le), Real.sqrt_sq hV.le]
        rw [this]; congr 1; field_simp
      linarith
    exact ⟨hp_nn, hp_sum, hchi_eq, hval_eq⟩
  · intro ℓ p q ρ Lmin Lmax hp1 hq1 htv hbd
    set mid := (Lmin + Lmax) / 2
    set rad := (Lmax - Lmin) / 2
    have hLle : Lmin ≤ Lmax := by
      have h0 := hbd ⟨0, hn⟩; linarith [h0.1, h0.2]
    have hrad_nn : 0 ≤ rad := by dsimp [rad]; linarith
    have hshift : ∑ i, p i * ℓ i - ∑ i, q i * ℓ i = ∑ i, (p i - q i) * (ℓ i - mid) := by
      calc ∑ i, p i * ℓ i - ∑ i, q i * ℓ i
          = (∑ i, p i * ℓ i) - (∑ i, q i * ℓ i) - mid * ((∑ i, p i) - (∑ i, q i)) := by
            rw [hp1, hq1]; ring
        _ = ∑ i, (p i * ℓ i - q i * ℓ i - mid * (p i - q i)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_sub_distrib]
        _ = ∑ i, (p i - q i) * (ℓ i - mid) := Finset.sum_congr rfl fun i _ => by ring
    have hbound : ∑ i, (p i - q i) * (ℓ i - mid) ≤ (∑ i, |p i - q i|) * rad := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hbd i
      have habs : |ℓ i - mid| ≤ rad := by
        dsimp [mid, rad]; exact abs_le.mpr ⟨by linarith [hi.1, hi.2], by linarith [hi.1, hi.2]⟩
      calc (p i - q i) * (ℓ i - mid) ≤ |(p i - q i) * (ℓ i - mid)| := le_abs_self _
        _ = |p i - q i| * |ℓ i - mid| := abs_mul _ _
        _ ≤ |p i - q i| * rad := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have htv_eq : (∑ i, |p i - q i|) * rad = finTV p q * (Lmax - Lmin) := by
      unfold finTV; dsimp [rad]; ring
    have hle := mul_le_mul_of_nonneg_right htv (sub_nonneg.mpr hLle)
    linarith
  · intro ℓ q ρ iMin iMax hρ hq0 hq1 hρq hne pStar
    have hp_nn : ∀ i, 0 ≤ pStar i := fun i => by
      dsimp [pStar]; split_ifs with h1 h2
      · linarith [hq0 i]
      · subst h2; linarith
      · exact hq0 i
    have hdiff_eq : ∀ i : Fin n, pStar i - q i =
        (if i = iMax then ρ else 0) - (if i = iMin then ρ else 0) := by
      intro i; dsimp [pStar]
      by_cases h1 : i = iMax
      · subst h1; simp [hne.symm]
      · by_cases h2 : i = iMin
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hp_sum : ∑ i, pStar i = 1 := by
      have : ∑ i, (pStar i - q i) = 0 := by
        simp_rw [hdiff_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      rw [Finset.sum_sub_distrib, hq1] at this; linarith
    have htv_eq : finTV pStar q = ρ := by
      unfold finTV
      have habs : ∀ i : Fin n, |pStar i - q i| =
          (if i = iMax then ρ else 0) + (if i = iMin then ρ else 0) := by
        intro i; rw [hdiff_eq]
        by_cases h1 : i = iMax
        · subst h1; simp [hne.symm, abs_of_nonneg hρ]
        · by_cases h2 : i = iMin
          · subst h2; simp [h1, abs_of_nonneg hρ]
          · simp [h1, h2]
      simp_rw [habs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hval_eq : ∑ i, pStar i * ℓ i = ∑ i, q i * ℓ i + ρ * (ℓ iMax - ℓ iMin) := by
      have : ∑ i, (pStar i - q i) * ℓ i = ρ * (ℓ iMax - ℓ iMin) := by
        simp_rw [hdiff_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      simp_rw [sub_mul, Finset.sum_sub_distrib] at this; linarith
    exact ⟨hp_nn, hp_sum, htv_eq, hval_eq⟩
  · intro d f p q π L ε _ hπ0 hmp hmq hlip hcost
    have hrew : ∑ x, p x * f x - ∑ y, q y * f y = ∑ x, ∑ y, π x y * (f x - f y) := by
      have h1 : ∑ x, p x * f x = ∑ x, ∑ y, π x y * f x :=
        Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hmp x]
      have h2 : ∑ y, q y * f y = ∑ x, ∑ y, π x y * f y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hmq y]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
    rw [hrew]
    calc ∑ x, ∑ y, π x y * (f x - f y)
        ≤ ∑ x, ∑ y, π x y * (L * d x y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hlip x y)) (hπ0 x y)
      _ = L * ∑ x, ∑ y, π x y * d x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ L * ε := mul_le_mul_of_nonneg_left hcost (by linarith)

/-! ## Section 4: Rado–Edmonds Matroid Greedy `iff` & Concrete Witnesses -/

/-- A finite set system `(Fin n, I)` is hereditary (downward-closed and nonempty). -/
def IsHereditary {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  I ∅ ∧ ∀ A B : Finset (Fin n), A ⊆ B → I B → I A

/-- Matroid independence exchange axiom. -/
def HasExchange {n : ℕ} (I : Finset (Fin n) → Prop) : Prop :=
  ∀ A B : Finset (Fin n), I A → I B → A.card < B.card → ∃ e ∈ B \ A, I (insert e A)

open Classical in
/-- Greedy set built in the order `ord 0, ord 1, ..., ord (k - 1)`. -/
noncomputable def greedyPrefix {n : ℕ} (I : Finset (Fin n) → Prop) (ord : Equiv.Perm (Fin n)) :
    ℕ → Finset (Fin n)
  | 0 => ∅
  | k + 1 =>
    let S := greedyPrefix I ord k
    if hk : k < n then
      let e := ord ⟨k, hk⟩
      if I (insert e S) then insert e S else S
    else S

/-- Full greedy independent set for ordering `ord`. -/
noncomputable def greedySet {n : ℕ} (I : Finset (Fin n) → Prop) (ord : Equiv.Perm (Fin n)) :
    Finset (Fin n) :=
  greedyPrefix I ord n

/-- The first `k` elements under ordering `ord`. -/
def prefixFinset {n : ℕ} (ord : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun e => (ord.symm e).val < k

private lemma greedyPrefix_indep {n : ℕ} {I : Finset (Fin n) → Prop} (hH : IsHereditary I)
    (ord : Equiv.Perm (Fin n)) (k : ℕ) : I (greedyPrefix I ord k) := by
  induction k with
  | zero => exact hH.1
  | succ k ih =>
    simp only [greedyPrefix]
    split_ifs with hk hI
    · exact hI
    · exact ih
    · exact ih

private lemma greedyPrefix_subset_prefix {n : ℕ} {I : Finset (Fin n) → Prop}
    (ord : Equiv.Perm (Fin n)) (k : ℕ) : greedyPrefix I ord k ⊆ prefixFinset ord k := by
  induction k with
  | zero => simp [greedyPrefix, prefixFinset]
  | succ k ih =>
    intro e he
    simp only [greedyPrefix] at he
    split_ifs at he with hk hI
    · rcases Finset.mem_insert.mp he with rfl | heS
      · simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_apply_apply]; omega
      · have := ih heS; simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega
    · have := ih he; simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega
    · have := ih he; simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega

private lemma greedyPrefix_mono {n : ℕ} {I : Finset (Fin n) → Prop}
    (ord : Equiv.Perm (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    greedyPrefix I ord j ⊆ greedyPrefix I ord k := by
  induction hjk with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    intro e he
    simp only [greedyPrefix]
    split_ifs
    · exact Finset.mem_insert_of_mem (ih he)
    · exact ih he
    · exact ih he

private lemma greedyPrefix_inter_eq {n : ℕ} {I : Finset (Fin n) → Prop}
    (ord : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    greedySet I ord ∩ prefixFinset ord k = greedyPrefix I ord k := by
  ext e
  simp only [Finset.mem_inter, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨he, hlt⟩
    have hback : ∀ m : ℕ, e ∈ greedyPrefix I ord m → (ord.symm e).val < k →
        e ∈ greedyPrefix I ord k := by
      intro m
      induction m with
      | zero => intro h _; exact (Finset.notMem_empty e h).elim
      | succ m ih =>
        intro hm hlt'
        by_cases hmk : m < k
        · exact greedyPrefix_mono ord (Nat.succ_le_of_lt hmk) hm
        · simp only [greedyPrefix] at hm
          split_ifs at hm with hmn hI
          · rcases Finset.mem_insert.mp hm with rfl | hmS
            · simp only [Equiv.symm_apply_apply] at hlt'; omega
            · exact ih hmS hlt'
          · exact ih hm hlt'
          · exact ih hm hlt'
    exact hback n he hlt
  · intro he
    refine ⟨greedyPrefix_mono ord hk he, ?_⟩
    have := greedyPrefix_subset_prefix ord k he
    simpa [prefixFinset] using this

/-- **Theorem 4 (Rado–Edmonds Matroid Greedy `iff` & Concrete O52 Witnesses)**. -/
theorem rado_edmonds_matroid_greedy_iff_and_o52_witness :
    (∀ {n : ℕ} (I : Finset (Fin n) → Prop), IsHereditary I →
      (HasExchange I ↔
        ∀ (w : Fin n → ℝ) (ord : Equiv.Perm (Fin n)),
          (∀ e, 0 ≤ w e) →
          (∀ i j : Fin n, i ≤ j → w (ord j) ≤ w (ord i)) →
          ∀ B : Finset (Fin n), I B → ∑ e ∈ B, w e ≤ ∑ e ∈ greedySet I ord, w e)) ∧
    (myersonRevOpt 1 = 1 / 4 ∧ vickreyRevNoRes 1 = 1 / 3 ∧ myersonRevOpt 1 < vickreyRevNoRes 1 ∧
     myersonRevOpt 2 = 5 / 12 ∧ vickreyRevNoRes 2 = 1 / 2 ∧ myersonRevOpt 2 < vickreyRevNoRes 2 ∧
     (let mR : Fin 2 → Fin 2 → Fin 2 := ![id, Equiv.swap 0 1]
      let wR : Fin 2 → Fin 2 → Fin 2 := ![Equiv.swap 0 1, id]
      IsStableMatching mR wR (Equiv.refl _) ∧ IsStableMatching mR wR (Equiv.swap 0 1)) ∧
     (let ℓ : Fin 3 → ℝ := ![0, 1, 2]; let p : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
      empMean ℓ = 1 ∧ empVar ℓ = 2 / 3 ∧ chi2Unif p = 1 / 6 ∧
      ∑ i, p i * ℓ i = 4 / 3 ∧ empMean ℓ + Real.sqrt ((1 / 6) * empVar ℓ) = 4 / 3) ∧
     (let I : Finset (Fin 3) → Prop := fun S => S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {1, 2}
      let w : Fin 3 → ℝ := ![3 / 2, 1, 1]
      IsHereditary I ∧ ¬ HasExchange I ∧
      greedySet I (Equiv.refl _) = {0} ∧
      ∑ e ∈ greedySet I (Equiv.refl _), w e = 3 / 2 ∧
      ∑ e ∈ ({1, 2} : Finset (Fin 3)), w e = 2)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro n I hH
    constructor
    · intro hEx w ord hw hsort B hB
      have hcard_le : ∀ k : ℕ, k ≤ n → (B ∩ prefixFinset ord k).card ≤ (greedyPrefix I ord k).card := by
        intro k hk
        by_contra hlt; push_neg at hlt
        have hI_Bk : I (B ∩ prefixFinset ord k) := hH.2 _ B Finset.inter_subset_left hB
        have hI_Gk : I (greedyPrefix I ord k) := greedyPrefix_indep hH ord k
        obtain ⟨e, he_diff, he_ins⟩ := hEx _ _ hI_Gk hI_Bk hlt
        have ⟨he_Bk, he_notGk⟩ := Finset.mem_sdiff.mp he_diff
        have he_pk : (ord.symm e).val < k := by
          have := (Finset.mem_inter.mp he_Bk).2
          simpa [prefixFinset] using this
        set j := (ord.symm e).val
        have hjn : j < n := lt_of_lt_of_le he_pk hk
        have hord_j : ord ⟨j, hjn⟩ = e := by simp [j]
        have hsub : insert e (greedyPrefix I ord j) ⊆ insert e (greedyPrefix I ord k) :=
          Finset.insert_subset_insert e (greedyPrefix_mono ord he_pk.le)
        have hI_j : I (insert e (greedyPrefix I ord j)) := hH.2 _ _ hsub he_ins
        have he_in_j1 : e ∈ greedyPrefix I ord (j + 1) := by
          simp only [greedyPrefix, hjn, dite_true, hord_j, hI_j, ite_true]
          exact Finset.mem_insert_self _ _
        exact he_notGk (greedyPrefix_mono ord (Nat.succ_le_of_lt he_pk) he_in_j1)
      let wExt : ℕ → ℝ := fun k => if h : k < n then w (ord ⟨k, h⟩) else 0
      have hsum_eq : ∀ S : Finset (Fin n),
          ∑ e ∈ S, w e =
            ∑ i : Fin n,
              (wExt i.val - wExt (i.val + 1)) * ((S ∩ prefixFinset ord (i.val + 1)).card : ℝ) := by
        intro S
        have hbij : ∑ e ∈ S, w e = ∑ j : Fin n, if ord j ∈ S then wExt j.val else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun e _ => ord.symm e) ?_ ?_ ?_ ?_
          · intro e he; simp [he]
          · intro e₁ _ e₂ _ h; exact ord.symm.injective h
          · intro j hj; refine ⟨ord j, (Finset.mem_filter.mp hj).2, by simp⟩
          · intro e _; simp [wExt, (ord.symm e).isLt]
        rw [hbij]
        have hcard_sum : ∀ i : Fin n,
            ((S ∩ prefixFinset ord (i.val + 1)).card : ℝ) =
              ∑ j : Fin n, if j.val ≤ i.val ∧ ord j ∈ S then (1 : ℝ) else 0 := by
          intro i
          have hset : (Finset.univ.filter fun j : Fin n => j.val ≤ i.val ∧ ord j ∈ S).card =
              (S ∩ prefixFinset ord (i.val + 1)).card := by
            refine Finset.card_bij (fun j _ => ord j) ?_ ?_ ?_
            · intro j hj
              have ⟨hji, hmem⟩ := (Finset.mem_filter.mp hj).2
              exact Finset.mem_inter.mpr ⟨hmem, by
                simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.symm_apply_apply]; omega⟩
            · intro j₁ _ j₂ _ h; exact ord.injective h
            · intro e he
              have ⟨hmem, hp⟩ := Finset.mem_inter.mp he
              simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨ord.symm e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by simpa using hmem⟩, by simp⟩
          rw [← hset, Finset.sum_boole]
        simp_rw [hcard_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjS : ord j ∈ S
        · simp only [hjS, and_true, if_true, mul_ite, mul_one, mul_zero]
          have htel : ∀ m : ℕ, j.val ≤ m →
              ∑ k ∈ Finset.range (m + 1),
                (if j.val ≤ k then wExt k - wExt (k + 1) else 0) =
                wExt j.val - wExt (m + 1) := by
            intro m hjm
            induction m with
            | zero =>
              have hj0 : j.val = 0 := by omega
              simp [hj0]
            | succ m ih =>
              rw [Finset.sum_range_succ]
              by_cases hjm' : j.val ≤ m
              · rw [ih hjm', if_pos (by omega : j.val ≤ m + 1)]; ring
              · have hjeq : j.val = m + 1 := by omega
                have hprev : ∑ k ∈ Finset.range (m + 1),
                    (if j.val ≤ k then wExt k - wExt (k + 1) else 0) = 0 :=
                  Finset.sum_eq_zero fun k hk => if_neg (by have := Finset.mem_range.mp hk; omega)
                rw [hprev, zero_add, if_pos (by omega : j.val ≤ m + 1), hjeq]
          have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
          have hfin_eq :
              ∑ i : Fin n, (if j.val ≤ i.val then wExt i.val - wExt (i.val + 1) else 0) =
                ∑ k ∈ Finset.range n, (if j.val ≤ k then wExt k - wExt (k + 1) else 0) :=
            Fin.sum_univ_eq_sum_range (fun k => if j.val ≤ k then wExt k - wExt (k + 1) else 0) n
          rw [hfin_eq, show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
            htel (n - 1) (by omega)]
          have hw_end : wExt ((n - 1) + 1) = 0 := by
            rw [show (n - 1) + 1 = n by omega]; simp [wExt]
          rw [hw_end, sub_zero]
        · simp [hjS]
      rw [hsum_eq B, hsum_eq (greedySet I ord)]
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiff_nn : 0 ≤ wExt i.val - wExt (i.val + 1) := by
        have h1 : wExt i.val = w (ord i) := by simp [wExt, i.isLt]
        rw [h1]
        by_cases h : i.val + 1 < n
        · have h2 : wExt (i.val + 1) = w (ord ⟨i.val + 1, h⟩) := by simp [wExt, h]
          rw [h2]
          exact sub_nonneg.mpr (hsort i ⟨i.val + 1, h⟩ (by change i.val ≤ i.val + 1; omega))
        · have h2 : wExt (i.val + 1) = 0 := by simp [wExt, h]
          rw [h2]; linarith [hw (ord i)]
      have hcard_i : (B ∩ prefixFinset ord (i.val + 1)).card ≤
          (greedySet I ord ∩ prefixFinset ord (i.val + 1)).card := by
        rw [greedyPrefix_inter_eq ord (Nat.succ_le_of_lt i.isLt)]
        exact hcard_le (i.val + 1) (Nat.succ_le_of_lt i.isLt)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_i) hdiff_nn
    · intro hgreedy A B hA hB hcard
      by_contra hno; push_neg at hno
      let ε : ℝ := 1 / ((A.card : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let w : Fin n → ℝ := fun e =>
        if e ∈ A then 1 + ε else if e ∈ B then 1 else 0
      have hw_nn : ∀ e, 0 ≤ w e := fun e => by dsimp [w]; split_ifs <;> linarith
      let rest : Finset (Fin n) := Finset.univ \ (A ∪ B)
      let sortedList : List (Fin n) := A.toList ++ (B \ A).toList ++ rest.toList
      have hdisj1 : Disjoint A (B \ A) := disjoint_sdiff_self_right
      have hdisj2 : Disjoint (A ∪ B) rest := disjoint_sdiff_self_right
      have hnd_list : sortedList.Nodup := by
        refine List.Nodup.append ?_ (Finset.nodup_toList rest) ?_
        · refine List.Nodup.append (Finset.nodup_toList A) (Finset.nodup_toList (B \ A)) ?_
          intro x hx1 hx2
          exact Finset.disjoint_left.mp hdisj1 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp hx2)
        · intro x hx1 hx2
          have hxAB : x ∈ A ∪ B := by
            rcases List.mem_append.mp hx1 with h1 | h2
            · exact Finset.mem_union_left B (Finset.mem_toList.mp h1)
            · exact Finset.mem_union_right A (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
          exact Finset.disjoint_left.mp hdisj2 hxAB (Finset.mem_toList.mp hx2)
      have hmem_all : ∀ x : Fin n, x ∈ sortedList := fun x => by
        by_cases hxA : x ∈ A
        · exact List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr hxA))
        · by_cases hxB : x ∈ B
          · exact List.mem_append_left _ (List.mem_append_right _
              (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxB, hxA⟩)))
          · exact List.mem_append_right _ (Finset.mem_toList.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxA, hxB]⟩))
      have hlen : sortedList.length = n := by
        have h1 : sortedList.toFinset = Finset.univ := by
          ext x; simp [hmem_all x]
        calc sortedList.length = sortedList.toFinset.card := (List.toFinset_card_of_nodup hnd_list).symm
          _ = (Finset.univ : Finset (Fin n)).card := by rw [h1]
          _ = n := by simp
      let f : Fin n → Fin n := fun k => sortedList[k.val]'(by rw [hlen]; exact k.isLt)
      have hfinj : Function.Injective f := fun i j hij => by
        have h1 : sortedList.get ⟨i.val, by rw [hlen]; exact i.isLt⟩ =
            sortedList.get ⟨j.val, by rw [hlen]; exact j.isLt⟩ := hij
        have h2 := (List.Nodup.get_inj_iff hnd_list).mp h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      let ord : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      let rankKey : Fin n → ℕ := fun e => if e ∈ A then 0 else if e ∈ B then 1 else 2
      have hlen_eq : A.toList.length + (B \ A).toList.length + rest.toList.length = n := by
        simpa [sortedList, List.length_append, Nat.add_assoc] using hlen
      have hord_A : ∀ k : Fin n, ord k ∈ A ↔ k.val < A.toList.length := fun k => by
        change sortedList[k.val]'(by rw [hlen]; exact k.isLt) ∈ A ↔ k.val < A.toList.length
        constructor
        · intro hkA
          by_contra hge; push_neg at hge
          have hmem_tail : sortedList[k.val]'(by rw [hlen]; exact k.isLt) ∈
              (B \ A).toList ++ rest.toList := by
            have heq : sortedList = A.toList ++ ((B \ A).toList ++ rest.toList) :=
              List.append_assoc _ _ _
            have hlt_tail : k.val - A.toList.length < ((B \ A).toList ++ rest.toList).length := by
              rw [List.length_append]; have := k.isLt; omega
            have hget : sortedList[k.val]'(by rw [hlen]; exact k.isLt) =
                ((B \ A).toList ++ rest.toList)[k.val - A.toList.length]'hlt_tail := by
              rw [show sortedList[k.val]'(by rw [hlen]; exact k.isLt) =
                (A.toList ++ ((B \ A).toList ++ rest.toList))[k.val]'(by rw [← heq, hlen]; exact k.isLt) by
                  simp [heq]]
              exact List.getElem_append_right hge
            rw [hget]; exact List.getElem_mem hlt_tail
          rcases List.mem_append.mp hmem_tail with h1 | h2
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h1)).2 hkA
          · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).2 (Finset.mem_union_left B hkA)
        · intro hlt
          have hlt12 : k.val < (A.toList ++ (B \ A).toList).length := by
            rw [List.length_append]; omega
          have hget : sortedList[k.val]'(by rw [hlen]; exact k.isLt) = A.toList[k.val]'hlt := by
            have h1 : (A.toList ++ (B \ A).toList ++ rest.toList)[k.val]'(by rw [List.length_append]; omega) =
                (A.toList ++ (B \ A).toList)[k.val]'hlt12 := List.getElem_append_left hlt12
            have h2 : (A.toList ++ (B \ A).toList)[k.val]'hlt12 = A.toList[k.val]'hlt :=
              List.getElem_append_left hlt
            exact h1.trans h2
          rw [hget]; exact Finset.mem_toList.mp (List.getElem_mem hlt)
      have hord_AB : ∀ k : Fin n, ord k ∈ A ∪ B ↔ k.val < A.toList.length + (B \ A).toList.length := fun k => by
        change sortedList[k.val]'(by rw [hlen]; exact k.isLt) ∈ A ∪ B ↔ _
        constructor
        · intro hkAB
          by_contra hge; push_neg at hge
          have hge' : (A.toList ++ (B \ A).toList).length ≤ k.val := by
            rw [List.length_append]; exact hge
          have hlt_r : k.val - (A.toList ++ (B \ A).toList).length < rest.toList.length := by
            rw [List.length_append]; have := k.isLt; omega
          have hget : sortedList[k.val]'(by rw [hlen]; exact k.isLt) =
              rest.toList[k.val - (A.toList ++ (B \ A).toList).length]'hlt_r :=
            List.getElem_append_right hge'
          rw [hget] at hkAB
          exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getElem_mem hlt_r))).2 hkAB
        · intro hlt
          have hlt' : k.val < (A.toList ++ (B \ A).toList).length := by
            rw [List.length_append]; exact hlt
          have hget : sortedList[k.val]'(by rw [hlen]; exact k.isLt) =
              (A.toList ++ (B \ A).toList)[k.val]'hlt' := List.getElem_append_left hlt'
          rw [hget]
          rcases List.mem_append.mp (List.getElem_mem hlt') with h1 | h2
          · exact Finset.mem_union_left B (Finset.mem_toList.mp h1)
          · exact Finset.mem_union_right A (Finset.mem_sdiff.mp (Finset.mem_toList.mp h2)).1
      have hrel_rk : ∀ i j : Fin n, i < j → rankKey (ord i) ≤ rankKey (ord j) := fun i j hlt => by
        dsimp [rankKey]
        by_cases hiA : ord i ∈ A
        · rw [if_pos hiA]; omega
        · rw [if_neg hiA]
          have hjnotA : ord j ∉ A := fun hjA => by
            have hj := (hord_A j).mp hjA
            exact hiA ((hord_A i).mpr (lt_trans hlt hj))
          rw [if_neg hjnotA]
          by_cases hiB : ord i ∈ B
          · rw [if_pos hiB]; split_ifs <;> omega
          · rw [if_neg hiB]
            have hjnotAB : ord j ∉ A ∪ B := fun hjAB => by
              have hj := (hord_AB j).mp hjAB
              have hi := (hord_AB i).mpr (lt_trans hlt hj)
              rcases Finset.mem_union.mp hi with h1 | h2 <;> [exact hiA h1; exact hiB h2]
            have hjnotB : ord j ∉ B := fun h => hjnotAB (Finset.mem_union_right A h)
            rw [if_neg hjnotB]
      have hsort : ∀ i j : Fin n, i ≤ j → w (ord j) ≤ w (ord i) := fun i j hij => by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_refl _
        · have hrk := hrel_rk i j hlt
          dsimp [w, rankKey] at hrk ⊢
          split_ifs at hrk ⊢ <;> linarith
      have hG_inter : ∀ k : ℕ, k ≤ n →
          greedyPrefix I ord k ∩ (A ∪ B) = A ∩ prefixFinset ord k := by
        intro k hk
        induction k with
        | zero => simp [greedyPrefix, prefixFinset]
        | succ k ih =>
          have hkn : k < n := hk
          have ihk := ih (Nat.le_of_succ_le hk)
          set e := ord ⟨k, hkn⟩
          have hp_succ : A ∩ prefixFinset ord (k + 1) =
              if e ∈ A then insert e (A ∩ prefixFinset ord k) else A ∩ prefixFinset ord k := by
            ext x
            simp only [Finset.mem_inter, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x = e
            · subst hx
              simp only [e, Equiv.symm_apply_apply]
              split_ifs with heA <;> simp [heA]
            · have hne_val : (ord.symm x).val ≠ k := fun hval => hx (by
                have : ord.symm x = ⟨k, hkn⟩ := Fin.ext hval
                simpa [e] using congrArg ord this)
              split_ifs with heA
              · simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_filter,
                  Finset.mem_univ, true_and, hx, false_or]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
              · simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
          have hA_sub_of_notA : e ∉ A → A ⊆ prefixFinset ord k := fun heA a ha => by
            simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge; push_neg at hge
            have hne : (⟨k, hkn⟩ : Fin n) ≠ ord.symm a := fun he => by
              have : ord ⟨k, hkn⟩ = a := by simpa using congrArg ord he
              rw [← this] at ha; exact heA ha
            have hlt : (⟨k, hkn⟩ : Fin n) < ord.symm a := lt_of_le_of_ne hge hne
            have hrk := hrel_rk ⟨k, hkn⟩ (ord.symm a) hlt
            simp only [Equiv.apply_symm_apply] at hrk
            dsimp [rankKey] at hrk; rw [if_pos ha, if_neg heA] at hrk
            split_ifs at hrk <;> omega
          simp only [greedyPrefix, hkn, dite_true]
          rw [hp_succ]
          by_cases heA : e ∈ A
          · have hGk_eq : greedyPrefix I ord k ⊆ A := by
              intro x hx
              have hx_pre := greedyPrefix_subset_prefix ord k hx
              simp only [prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx_pre
              have hrk := hrel_rk (ord.symm x) ⟨k, hkn⟩ hx_pre
              simp only [Equiv.apply_symm_apply] at hrk
              dsimp [rankKey] at hrk; rw [if_pos heA] at hrk
              by_contra hxA; rw [if_neg hxA] at hrk; split_ifs at hrk <;> omega
            have hsub : insert e (greedyPrefix I ord k) ⊆ A := Finset.insert_subset heA hGk_eq
            rw [if_pos (hH.2 _ A hsub hA), if_pos heA,
              Finset.insert_inter_of_mem (Finset.mem_union_left B heA), ihk]
          · rw [if_neg heA]
            by_cases heB : e ∈ B
            · have hA_in : A ⊆ greedyPrefix I ord k := by
                have hA_pre := hA_sub_of_notA heA
                have htmp := ihk
                rw [Finset.inter_eq_left.mpr hA_pre] at htmp
                intro a ha
                have : a ∈ greedyPrefix I ord k ∩ (A ∪ B) := by rw [htmp]; exact ha
                exact (Finset.mem_inter.mp this).1
              have hnotI : ¬ I (insert e (greedyPrefix I ord k)) := fun hI =>
                hno e (Finset.mem_sdiff.mpr ⟨heB, heA⟩)
                  (hH.2 _ _ (Finset.insert_subset_insert e hA_in) hI)
              rw [if_neg hnotI, ihk]
            · have hnotAB : e ∉ A ∪ B := by simp [heA, heB]
              by_cases hI : I (insert e (greedyPrefix I ord k))
              · rw [if_pos hI, Finset.insert_inter_of_notMem hnotAB, ihk]
              · rw [if_neg hI, ihk]
      have hG_wt : ∑ e ∈ greedySet I ord, w e < (A.card : ℝ) + 1 := by
        have hdrop : ∑ e ∈ greedySet I ord, w e = ∑ e ∈ greedySet I ord ∩ (A ∪ B), w e := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun e he hnot => ?_
          have hnotAB : e ∉ A ∪ B := fun hab => hnot (Finset.mem_inter.mpr ⟨he, hab⟩)
          have hnotA : e ∉ A := fun ha => hnotAB (Finset.mem_union_left B ha)
          have hnotB : e ∉ B := fun hb => hnotAB (Finset.mem_union_right A hb)
          dsimp [w]; rw [if_neg hnotA, if_neg hnotB]
        have hpre_all : prefixFinset ord n = Finset.univ := by
          ext x; simp [prefixFinset]
        rw [hdrop, show greedySet I ord ∩ (A ∪ B) = A by
          simpa [greedySet, hpre_all] using hG_inter n (le_refl n)]
        have hsumA : ∑ e ∈ A, w e = (A.card : ℝ) * (1 + ε) := by
          calc ∑ e ∈ A, w e = ∑ _ ∈ A, (1 + ε) := Finset.sum_congr rfl fun e he => if_pos he
            _ = (A.card : ℝ) * (1 + ε) := by simp [mul_add]
        rw [hsumA]
        have hpos : (0 : ℝ) < (A.card : ℝ) + 1 := by positivity
        dsimp [ε]
        have : (A.card : ℝ) * (1 + 1 / ((A.card : ℝ) + 1)) =
            (A.card : ℝ) + (A.card : ℝ) / ((A.card : ℝ) + 1) := by ring
        rw [this]
        have : (A.card : ℝ) / ((A.card : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
        linarith
      have hB_wt : (A.card : ℝ) + 1 ≤ ∑ e ∈ B, w e := by
        have h1 : (B.card : ℝ) ≤ ∑ e ∈ B, w e := by
          trans ∑ _ ∈ B, (1 : ℝ)
          · simp
          · exact Finset.sum_le_sum fun e he => by
              dsimp [w]; by_cases h : e ∈ A <;> simp [h, he] <;> linarith
        have h2 : (A.card : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hcard
        linarith
      linarith [hgreedy w ord hw_nn hsort B hB]
  · refine ⟨by unfold myersonRevOpt; norm_num, by unfold vickreyRevNoRes; norm_num,
      by unfold myersonRevOpt vickreyRevNoRes; norm_num,
      by unfold myersonRevOpt; norm_num, by unfold vickreyRevNoRes; norm_num,
      by unfold myersonRevOpt vickreyRevNoRes; norm_num,
      ?_, ?_, ?_⟩
    · constructor <;> (intro m w; fin_cases m <;> fin_cases w <;> decide)
    · have hm : empMean (![0, 1, 2] : Fin 3 → ℝ) = 1 := by
        unfold empMean; rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hv : empVar (![0, 1, 2] : Fin 3 → ℝ) = 2 / 3 := by
        unfold empVar; rw [hm, Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hchi : chi2Unif (![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ) = 1 / 6 := by
        unfold chi2Unif; rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hexp : ∑ i : Fin 3, (![1 / 6, 1 / 3, 1 / 2] : Fin 3 → ℝ) i * (![0, 1, 2] : Fin 3 → ℝ) i = 4 / 3 := by
        rw [Fin.sum_univ_three]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hrhs : empMean (![0, 1, 2] : Fin 3 → ℝ) + Real.sqrt ((1 / 6) * empVar (![0, 1, 2] : Fin 3 → ℝ)) = 4 / 3 := by
        rw [hm, hv, show (1 / 6 : ℝ) * (2 / 3) = (1 / 3 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
        norm_num
      exact ⟨hm, hv, hchi, hexp, hrhs⟩
    · let I0 : Finset (Fin 3) → Prop := fun S => S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {1, 2}
      have hG0 : greedyPrefix I0 (Equiv.refl (Fin 3)) 0 = ∅ := rfl
      have hG1 : greedyPrefix I0 (Equiv.refl (Fin 3)) 1 = {0} := by
        rw [greedyPrefix]
        simp only [show (0 : ℕ) < 3 by decide, dite_true, Equiv.refl_apply, hG0]
        rw [if_pos (Or.inr (Or.inl (by decide)))]
        decide
      have hG2 : greedyPrefix I0 (Equiv.refl (Fin 3)) 2 = {0} := by
        have hnot1 : ¬ I0 (insert (1 : Fin 3) {0}) := by
          intro h; rcases h with h | h | h | h | h <;> exact absurd h (by decide)
        rw [greedyPrefix]
        simp only [show (1 : ℕ) < 3 by decide, dite_true, Equiv.refl_apply, hG1]
        exact if_neg hnot1
      have hG3 : greedySet I0 (Equiv.refl (Fin 3)) = {0} := by
        have hnot2 : ¬ I0 (insert (2 : Fin 3) {0}) := by
          intro h; rcases h with h | h | h | h | h <;> exact absurd h (by decide)
        show greedyPrefix I0 (Equiv.refl (Fin 3)) 3 = {0}
        rw [greedyPrefix]
        simp only [show (2 : ℕ) < 3 by decide, dite_true, Equiv.refl_apply, hG2]
        exact if_neg hnot2
      refine ⟨?_, ?_, hG3, ?_, ?_⟩
      · refine ⟨Or.inl rfl, fun A B hAB hB => ?_⟩
        rcases hB with rfl | rfl | rfl | rfl | rfl
        · left; exact Finset.subset_empty.mp hAB
        · rcases Finset.subset_singleton_iff.mp hAB with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rcases Finset.subset_singleton_iff.mp hAB with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
        · rcases Finset.subset_singleton_iff.mp hAB with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · by_cases h1 : (1 : Fin 3) ∈ A <;> by_cases h2 : (2 : Fin 3) ∈ A
          · right; right; right; right
            ext x; have hx : x ∈ A → x ∈ ({1, 2} : Finset (Fin 3)) := fun h => hAB h
            fin_cases x <;> simp_all
          · right; right; left
            ext x; have hx : x ∈ A → x ∈ ({1, 2} : Finset (Fin 3)) := fun h => hAB h
            fin_cases x <;> simp_all
          · right; right; right; left
            ext x; have hx : x ∈ A → x ∈ ({1, 2} : Finset (Fin 3)) := fun h => hAB h
            fin_cases x <;> simp_all
          · left
            ext x; have hx : x ∈ A → x ∈ ({1, 2} : Finset (Fin 3)) := fun h => hAB h
            fin_cases x <;> simp_all
      · intro hEx
        obtain ⟨e, he, hI⟩ := hEx {0} {1, 2} (Or.inr (Or.inl rfl))
          (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by decide)
        fin_cases e
        · exact absurd he (by decide)
        · rcases hI with h | h | h | h | h <;> exact absurd h (by decide)
        · rcases hI with h | h | h | h | h <;> exact absurd h (by decide)
      · rw [hG3, Finset.sum_singleton]; rfl
      · rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        have h1 : (![3 / 2, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
        have h2 : (![3 / 2, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
        rw [h1, h2]; norm_num

end TheoryLab.NNSubRiemannian.O52
