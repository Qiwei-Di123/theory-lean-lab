import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.Support.LiYorkeREMFKGSandpile
import TheoryLab.NNSubRiemannian.M46FactoredInductionDynamicsAndAsymEoS
import TheoryLab.NNSubRiemannian.M47FactoredDupPeriod2EoS

/-!
# M48 (`M-5` | `M46 × M47 × D-17 × C01`):
# Factored Induction-Head Sub-Threshold Attraction `iff`, Full 2-Branch Horseshoe &
# All-Minimal-Period Chaos, and Strict `C01` Imbalance Geometric Decay vs. Sign-Flip Blowup

Closes the stability/chaos and strict-imbalance-decay gaps left open by `M47` (`M-5`):

1. **Odd Symmetry & Exact Sub-Threshold Stability `iff` (`factoredBalStep_odd`,
   `factoredBalStep_sub_threshold_attracting`)**:
   - `factoredBalStep p r η (-x) = -factoredBalStep p r η x` (readout sign-flip symmetry).
   - For ALL `0 < r < p` (`π = p/(p+r), δ* = log(p/r) > 0, xs = √δ*`) and ALL `η > 0`:
     `|f'(xs)| < 1 ↔ η < η_c = 1 / (δ* π (1 - π))` (exact complement to `M47`'s period-2
     bifurcation!), super-attracting `f'(xs) = 0 ↔ η = 1 / (2 δ* π (1 - π))`, and explicit
     local geometric contraction `|f^[t] x - xs| ≤ ρ^t |x - xs| → 0` for every `|f'(xs)| < ρ < 1`.

2. **2-Branch Horseshoe, All Minimal Periods `k ≥ 1` & Sign-Flip Sensitivity
   (`factoredBalStep_horseshoe_of_endpoints`, `factoredBalStep_large_eta_chaos`)**:
   - Reusing `TheoryLab/Support/LiYorkeREMFKGSandpile.lean` (`D52.covers_of_endpoints`,
     `D52.chain_pullback`, `D52.exists_fixed_of_covers_self`) and `isCompact_Icc.tendsto_subseq`:
     whenever `0 < x₀ < x_hi` satisfies `x_hi < f x₀` and `f x_hi < 0`, constructs disjoint
     closed intervals `I₀ = [0, a]`, `I₁ = [b, c]` (`0 < a < x₀ < b < c < x_hi`) both covering
     `[0, x_hi]`, proving:
     * full 2-branch symbolic coding (`∀ σ : ℕ → Bool, ∃ x ∈ [0, x_hi], ∀ t, f^[t] x ∈ I (σ t)`),
     * ALL minimal periods `k ≥ 1` with `0 < x ≤ x_hi` (incl. pairwise-distinct Period-3),
     * `≥ b - a > 0` prefix-agreement branch divergence.
   - Proves for **ALL `0 < r < p`**, `∃ η_chaos > 0, ∀ η ≥ η_chaos`, `factoredBalStep p r η`
     exhibits all chaos properties above plus an explicit sign-flip `x > 0, f x < 0`!

3. **Strict `C01` Imbalance Geometric Decay vs. Super-Critical Sign-Flip Blowup
   (`factoredDup_imbalance_geometric_decay`, `factoredDup_imbalance_supercrit_blowup`)**:
   - Closes `M47`'s `MINOR_DIFF`: under `0 < c ≤ |η g_t| ≤ ρ < 1`, proves exact geometric decay
     `|imb t| ≤ (1 - c²) ^ t |imb 0| → 0`.
   - Under `2 < (η g)²` and `α² ≠ w²`, proves strict sign-flip `imb' * imb < 0` and
     strict amplification `|imb| < |imb'|`.

4. **Concrete Witness (`m48_factored_chaos_and_decay_witness`, `p = 3, r = 1`)**:
   - Super-attracting `η = 8 / (3 log 3)` (`f'(√(log 3)) = 0`);
   - Explicit **`η = 20`** (`x₀ = 1/2, x_hi = 2`): `f(1/2) > 2`, `f(2) < 0` → full horseshoe,
     all minimal periods `k ≥ 1`, pairwise-distinct `x > 0` Period-3, and branch divergence;
   - Concrete `η = 10, α = 2, w = 0`: `g = -1/4`, `(η g)² = 25/4 > 2`, imbalance flips sign
     and amplifies from `4` to `21`!
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M46FactoredInd
open TheoryLab.NNSubRiemannian.M47FactoredPeriod2
open TheoryLab.NNSubRiemannian.D52

namespace TheoryLab.NNSubRiemannian.M48FactoredChaos

/-! ### 1. Odd Symmetry, Continuity & Exact Sub-Threshold Stability `iff` -/

lemma continuous_factoredBal (p r η : ℝ) : Continuous (factoredBalStep p r η) := by
  unfold factoredBalStep
  have hsig : Continuous selSigmoid := by
    unfold selSigmoid
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun x => (add_pos one_pos (Real.exp_pos (-x))).ne')
  exact continuous_id.sub
    ((continuous_const.mul continuous_id).mul ((hsig.comp (continuous_pow 2)).sub continuous_const))

/-- Readout sign-flip symmetry: `factoredBalStep` is an odd function of `x`. -/
theorem factoredBalStep_odd (p r η x : ℝ) :
    factoredBalStep p r η (-x) = -factoredBalStep p r η x := by
  unfold factoredBalStep; simp only [neg_sq]; ring

/-- **Exact Sub-Threshold Stability `iff`, Super-Attracting Point & Local Geometric Contraction**:
for ALL `0 < r < p` and ALL `η > 0`, complements `M47`'s `η > η_c` period-2 bifurcation. -/
theorem factoredBalStep_sub_threshold_attracting {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη : 0 < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let ηc := 1 / (δs * (π * (1 - π)))
    let lam := 1 - 2 * η * δs * (π * (1 - π))
    let f := factoredBalStep p r η
    (|lam| < 1 ↔ η < ηc) ∧
    (lam = 0 ↔ η = 1 / (2 * δs * (π * (1 - π)))) ∧
    (∀ ρ : ℝ, |lam| < ρ → ρ < 1 →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - xs| < δ →
        (∀ t : ℕ, |f^[t] x - xs| ≤ ρ ^ t * |x - xs|) ∧
        Tendsto (fun t : ℕ => f^[t] x) atTop (𝓝 xs)) := by
  intro π δs xs ηc lam f
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have h1π : 0 < 1 - π := by have : π < 1 := (div_lt_one hpr).mpr (by linarith); linarith
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 h1π
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hc_pos : 0 < δs * (π * (1 - π)) := mul_pos hδs_pos hπp
  have heos := factoredDup_balanced_eos_instability hr hrp (η := η)
  have hfix : f xs = xs := heos.1
  have hfd : HasDerivAt f lam xs := heos.2.1
  have hstab_iff : |lam| < 1 ↔ η < ηc := by
    rw [abs_lt]
    constructor
    · intro h
      have hmul : η * (δs * (π * (1 - π))) < 1 := by dsimp only [lam] at h; linarith
      dsimp only [ηc]
      rw [lt_div_iff₀ hc_pos]; exact hmul
    · intro h
      have hmul : η * (δs * (π * (1 - π))) < 1 := (lt_div_iff₀ hc_pos).mp h
      dsimp only [lam]
      exact ⟨by linarith, by nlinarith only [hη, hc_pos]⟩
  have hsuper_iff : lam = 0 ↔ η = 1 / (2 * δs * (π * (1 - π))) := by
    constructor
    · intro h
      have hmul : η * (2 * δs * (π * (1 - π))) = 1 := by dsimp only [lam] at h; linarith
      rw [eq_div_iff (by positivity : 2 * δs * (π * (1 - π)) ≠ 0)]; exact hmul
    · intro h
      have hmul : η * (2 * δs * (π * (1 - π))) = 1 :=
        (eq_div_iff (by positivity : 2 * δs * (π * (1 - π)) ≠ 0)).mp h
      dsimp only [lam]; linarith
  refine ⟨hstab_iff, hsuper_iff, fun ρ hlam_lt hρ_lt1 => ?_⟩
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (abs_nonneg lam) hlam_lt
  have hslope : Tendsto (fun x => (f x - f xs) / (x - xs)) (𝓝[≠] xs) (𝓝 lam) :=
    hasDerivAt_iff_tendsto_slope.mp hfd |>.congr fun x => by simp [slope_def_field]
  have hev : ∀ᶠ x in 𝓝[≠] xs, |(f x - f xs) / (x - xs)| < ρ :=
    hslope.abs.eventually (gt_mem_nhds hlam_lt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hstep : ∀ x : ℝ, |x - xs| < δ → |f x - xs| ≤ ρ * |x - xs| := fun x hx => by
    by_cases hxeq : x = xs
    · rw [hxeq, hfix, sub_self, abs_zero, mul_zero]
    · have hmem : x ∈ Metric.ball xs δ ∩ {xs}ᶜ :=
        ⟨by rwa [Metric.mem_ball, Real.dist_eq], hxeq⟩
      have hq : |(f x - xs) / (x - xs)| < ρ := by simpa only [hfix] using hδ hmem
      have hdx_pos : 0 < |x - xs| := abs_pos.mpr (sub_ne_zero.mpr hxeq)
      rw [abs_div, div_lt_iff₀ hdx_pos] at hq
      exact hq.le
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  have hind : ∀ t : ℕ, |f^[t] x - xs| ≤ ρ ^ t * |x - xs| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have hlt_δ : |f^[t] x - xs| < δ := by
          have hpow_le : ρ ^ t ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
          have : ρ ^ t * |x - xs| ≤ |x - xs| := mul_le_of_le_one_left (abs_nonneg _) hpow_le
          linarith
        rw [Function.iterate_succ_apply']
        calc |f (f^[t] x) - xs|
            ≤ ρ * |f^[t] x - xs| := hstep _ hlt_δ
          _ ≤ ρ * (ρ ^ t * |x - xs|) := mul_le_mul_of_nonneg_left ih hρ_pos.le
          _ = ρ ^ (t + 1) * |x - xs| := by ring
  refine ⟨hind, ?_⟩
  have hsq : Tendsto (fun t : ℕ => |f^[t] x - xs|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hind
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).mul_const |x - xs|)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hsq)

/-! ### 2. Full 2-Branch Horseshoe, All Minimal Periods `k ≥ 1` & Sign-Flip Sensitivity -/

/-- **2-Branch Horseshoe Criterion for `factoredBalStep`**:
whenever `0 < x₀ < x_hi` satisfies `x_hi < f x₀` and `f x_hi < 0`, constructs disjoint compact
intervals `I₀ = [0, a]`, `I₁ = [b, c]` (`0 < a < x₀ < b < c < x_hi`) both covering `[0, x_hi]`,
yielding full symbolic coding, ALL minimal periods `k ≥ 1` (with `x > 0`), pairwise-distinct
Period-3, and `≥ b - a` prefix-agreement branch divergence! -/
theorem factoredBalStep_horseshoe_of_endpoints {p r η x₀ x_hi : ℝ}
    (hx₀_pos : 0 < x₀) (hx₀_lt : x₀ < x_hi)
    (hpeak : x_hi < factoredBalStep p r η x₀)
    (hflip : factoredBalStep p r η x_hi < 0) :
    let f := factoredBalStep p r η
    ∃ a b c : ℝ,
      0 < a ∧ a < x₀ ∧ x₀ < b ∧ b < c ∧ c < x_hi ∧
      let I : Bool → ℝ × ℝ := fun s => if s then (b, c) else (0, a)
      (∀ σ : ℕ → Bool, ∃ x ∈ Set.Icc (0 : ℝ) x_hi,
        ∀ t : ℕ, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[3] x = x ∧
        f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x)) ∧
      (∀ (σ : ℕ → Bool) (k : ℕ), ∃ x y : ℝ,
        x ∈ Set.Icc (0 : ℝ) x_hi ∧ y ∈ Set.Icc (0 : ℝ) x_hi ∧
        (∀ t < k, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 ∧
          f^[t] y ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
        b - a ≤ |f^[k] x - f^[k] y|) := by
  intro f
  have hf : Continuous f := continuous_factoredBal p r η
  have hf0 : f 0 = 0 := by dsimp only [f, factoredBalStep]; ring
  have hxhi_pos : 0 < x_hi := lt_trans hx₀_pos hx₀_lt
  obtain ⟨a, ha_mem, hfa⟩ := intermediate_value_Icc hx₀_pos.le hf.continuousOn
    ⟨by rw [hf0]; exact hxhi_pos.le, hpeak.le⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha_mem.1 fun h => by rw [← h, hf0] at hfa; linarith
  have ha_lt : a < x₀ := lt_of_le_of_ne ha_mem.2 fun h => by rw [h] at hfa; linarith
  obtain ⟨b, hb_mem, hfb⟩ := intermediate_value_Icc' hx₀_lt.le hf.continuousOn
    ⟨by linarith, hpeak.le⟩
  have hb_gt : x₀ < b := lt_of_le_of_ne hb_mem.1 fun h => by rw [← h] at hfb; linarith
  have hb_lt : b < x_hi := lt_of_le_of_ne hb_mem.2 fun h => by rw [h] at hfb; linarith
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc' hb_lt.le hf.continuousOn
    ⟨hflip.le, by rw [hfb]; exact hxhi_pos.le⟩
  have hc_gt : b < c := lt_of_le_of_ne hc_mem.1 fun h => by rw [← h] at hfc; linarith
  have hc_lt : c < x_hi := lt_of_le_of_ne hc_mem.2 fun h => by rw [h] at hfc; linarith
  refine ⟨a, b, c, ha_pos, ha_lt, hb_gt, hc_gt, hc_lt, ?_⟩
  intro I
  have hI_ord : ∀ s : Bool, (I s).1 ≤ (I s).2 := fun s => by
    cases s <;> simp only [I, ↓reduceIte, Bool.false_eq_true] <;> linarith
  have hI_sub : ∀ s : Bool, 0 ≤ (I s).1 ∧ (I s).2 ≤ x_hi := fun s => by
    cases s <;> simp only [I, ↓reduceIte, Bool.false_eq_true] <;> constructor <;> linarith
  have hI_closed : ∀ s : Bool, IsClosed (Set.Icc (I s).1 (I s).2) := fun _ => isClosed_Icc
  have hcov_full : ∀ s : Bool, Covers f (I s) (0, x_hi) := fun s => by
    cases s
    · exact covers_of_endpoints hf (hI_ord false) hxhi_pos.le
        ⟨le_rfl, ha_pos.le⟩ ⟨ha_pos.le, le_rfl⟩ (le_of_eq hf0) (le_of_eq hfa.symm)
    · exact covers_of_endpoints hf (hI_ord true) hxhi_pos.le
        ⟨hc_gt.le, le_rfl⟩ ⟨le_rfl, hc_gt.le⟩ (le_of_eq hfc) (le_of_eq hfb.symm)
  have hcov_pair : ∀ s t : Bool, Covers f (I s) (I t) := fun s t =>
    covers_mono_right (hcov_full s) (hI_ord t) (hI_sub t).1 (hI_sub t).2
  have hhorse : ∀ σ : ℕ → Bool, ∃ x ∈ Set.Icc (0 : ℝ) x_hi,
      ∀ t : ℕ, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 := fun σ => by
    have hex : ∀ N : ℕ, ∃ x ∈ Set.Icc (0 : ℝ) x_hi,
        ∀ t ≤ N, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 := fun N => by
      obtain ⟨J, hJ, hJ1, hJ2, hJorb, _⟩ :=
        chain_pullback hf N (fun j => I (σ j)) (fun j _ => hcov_pair (σ j) (σ (j + 1))) (hI_ord (σ 0))
      exact ⟨J.1, ⟨(hI_sub (σ 0)).1.trans hJ1, (hJ.trans hJ2).trans (hI_sub (σ 0)).2⟩,
        fun t ht => hJorb J.1 ⟨le_rfl, hJ⟩ t ht⟩
    choose xs hxs_mem hxs_tr using hex
    obtain ⟨x, hx_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hxs_mem
    refine ⟨x, hx_mem, fun t => ?_⟩
    have hlim_t : Tendsto (fun m => f^[t] (xs (φ m))) atTop (𝓝 (f^[t] x)) :=
      ((hf.iterate t).tendsto x).comp hφ_lim
    have hev : ∀ᶠ m in atTop, f^[t] (xs (φ m)) ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 :=
      Filter.eventually_atTop.mpr ⟨t, fun m hm => hxs_tr (φ m) t (hm.trans (hφ_mono.id_le m))⟩
    exact (hI_closed (σ t)).mem_of_tendsto hlim_t hev
  have hper : ∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[k] x = x ∧
      ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x := fun k hk => by
    let Iseq : ℕ → ℝ × ℝ := fun j => if j % k = 0 then I true else I false
    have hIseq_cov : ∀ j < k, Covers f (Iseq j) (Iseq (j + 1)) := fun j _ => by
      dsimp only [Iseq]
      split_ifs <;> exact hcov_pair _ _
    have hIseq0 : Iseq 0 = I true := by simp [Iseq]
    have hIseqk : Iseq k = I true := by simp [Iseq]
    obtain ⟨J, hJ, hJ1, hJ2, hJorb, hJcov⟩ :=
      chain_pullback hf k Iseq hIseq_cov (by rw [hIseq0]; exact hI_ord true)
    rw [hIseq0] at hJ1 hJ2
    rw [hIseqk] at hJcov
    have hJself : Covers (f^[k]) J J := covers_mono_right hJcov hJ hJ1 hJ2
    obtain ⟨x, hxJ, hfix⟩ := exists_fixed_of_covers_self (hf.iterate k) hJself
    have hx_I1 : x ∈ Set.Icc b c := by
      simpa only [I, ↓reduceIte] using ⟨hJ1.trans hxJ.1, hxJ.2.trans hJ2⟩
    refine ⟨x, by linarith [hx_I1.1], by linarith [hx_I1.2], hfix, fun d hd1 hdk heq => ?_⟩
    have hmod : d % k ≠ 0 := by rw [Nat.mod_eq_of_lt hdk]; omega
    have hmem := hJorb x hxJ d hdk.le
    simp only [Iseq, hmod, ↓reduceIte, I, Bool.false_eq_true] at hmem
    rw [heq] at hmem
    linarith [hx_I1.1, hmem.2]
  have hp3 : ∃ x : ℝ, 0 < x ∧ x ≤ x_hi ∧ f^[3] x = x ∧
      f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x) := by
    obtain ⟨x, hx0, hxhi, hfix3, hmin⟩ := hper 3 (by norm_num)
    have h1 : f x ≠ x := by simpa using hmin 1 (by norm_num) (by norm_num)
    have h2 : f (f x) ≠ x := by simpa [Function.iterate_succ_apply] using hmin 2 (by norm_num) (by norm_num)
    have h12 : f x ≠ f (f x) := fun heq => by
      have h3 : f (f (f x)) = x := by simpa [Function.iterate_succ_apply] using hfix3
      rw [← heq] at h3
      exact h2 h3
    exact ⟨x, hx0, hxhi, hfix3, h1, h2, h12⟩
  have hdiv : ∀ (σ : ℕ → Bool) (k : ℕ), ∃ x y : ℝ,
      x ∈ Set.Icc (0 : ℝ) x_hi ∧ y ∈ Set.Icc (0 : ℝ) x_hi ∧
      (∀ t < k, f^[t] x ∈ Set.Icc (I (σ t)).1 (I (σ t)).2 ∧
        f^[t] y ∈ Set.Icc (I (σ t)).1 (I (σ t)).2) ∧
      b - a ≤ |f^[k] x - f^[k] y| := fun σ k => by
    let σ' : ℕ → Bool := fun t => if t = k then !(σ k) else σ t
    obtain ⟨x, hx_mem, hx_tr⟩ := hhorse σ
    obtain ⟨y, hy_mem, hy_tr⟩ := hhorse σ'
    refine ⟨x, y, hx_mem, hy_mem, fun t ht => ?_, ?_⟩
    · refine ⟨hx_tr t, ?_⟩
      have hne : t ≠ k := ht.ne
      simpa only [σ', hne, ↓reduceIte] using hy_tr t
    · have hxk := hx_tr k
      have hyk : f^[k] y ∈ Set.Icc (I (!(σ k))).1 (I (!(σ k))).2 := by
        simpa only [σ', ↓reduceIte] using hy_tr k
      cases hsk : σ k <;> rw [hsk] at hxk hyk <;>
        simp only [I, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true] at hxk hyk
      · have : b - a ≤ f^[k] y - f^[k] x := by linarith [hxk.2, hyk.1]
        rw [abs_sub_comm]; exact this.trans (le_abs_self _)
      · have : b - a ≤ f^[k] x - f^[k] y := by linarith [hxk.1, hyk.2]
        exact this.trans (le_abs_self _)
  exact ⟨hhorse, hper, hp3, hdiv⟩

/-- **Universal Large-`η` Chaos Theorem for Factored Induction Heads**:
for ALL `0 < r < p`, there exists `η_chaos > 0` such that EVERY `η ≥ η_chaos` induces a full
2-branch horseshoe, ALL minimal periods `k ≥ 1` (with `x > 0`), and explicit readout sign-flip! -/
theorem factoredBalStep_large_eta_chaos {p r : ℝ} (hr : 0 < r) (hrp : r < p) :
    ∃ η_chaos : ℝ, 0 < η_chaos ∧ ∀ η : ℝ, η_chaos ≤ η →
      let f := factoredBalStep p r η
      (∃ x : ℝ, 0 < x ∧ f x < 0) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, 0 < x ∧ f^[k] x = x ∧
        ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x : ℝ, 0 < x ∧ f^[3] x = x ∧ f x ≠ x ∧ f (f x) ≠ x ∧ f x ≠ f (f x)) := by
  have hp : 0 < p := lt_trans hr hrp
  set π := p / (p + r)
  set δs := Real.log (p / r)
  set xs := Real.sqrt δs
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hxs_pos : 0 < xs := Real.sqrt_pos.mpr hδs_pos
  have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
  have hsig_eq : selSigmoid (xs ^ 2) = π := by
    rw [hxs_sq]; unfold selSigmoid; dsimp only [δs, π]
    rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
    field_simp [hp.ne', hr.ne']
    ring
  have hsig_strict : StrictMono selSigmoid := fun x y hxy => by
    unfold selSigmoid
    have hexp : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  let x₀ : ℝ := xs / 2
  let x_hi : ℝ := 2 * xs
  have hx₀_pos : 0 < x₀ := by dsimp only [x₀]; linarith
  have hx₀_lt : x₀ < x_hi := by dsimp only [x₀, x_hi]; linarith
  have hd₀_pos : 0 < π - selSigmoid (x₀ ^ 2) := by
    have : x₀ ^ 2 < xs ^ 2 := by dsimp only [x₀]; nlinarith
    linarith [hsig_strict this]
  have hd₁_pos : 0 < selSigmoid (x_hi ^ 2) - π := by
    have : xs ^ 2 < x_hi ^ 2 := by dsimp only [x_hi]; nlinarith
    linarith [hsig_strict this]
  let η_chaos : ℝ := max ((x_hi - x₀) / (x₀ * (π - selSigmoid (x₀ ^ 2))) + 1)
    (1 / (selSigmoid (x_hi ^ 2) - π) + 1)
  have hηc_pos : 0 < η_chaos :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨η_chaos, hηc_pos, fun η hη => ?_⟩
  have hη1 : (x_hi - x₀) / (x₀ * (π - selSigmoid (x₀ ^ 2))) < η :=
    lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hη)
  have hη2 : 1 / (selSigmoid (x_hi ^ 2) - π) < η :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hη)
  have hpeak : x_hi < factoredBalStep p r η x₀ := by
    have hmul : x_hi - x₀ < η * (x₀ * (π - selSigmoid (x₀ ^ 2))) :=
      (div_lt_iff₀ (mul_pos hx₀_pos hd₀_pos)).mp hη1
    unfold factoredBalStep; dsimp only [π] at hmul; linarith
  have hflip : factoredBalStep p r η x_hi < 0 := by
    have hmul : 1 < η * (selSigmoid (x_hi ^ 2) - π) :=
      (div_lt_iff₀ hd₁_pos).mp hη2
    unfold factoredBalStep; dsimp only [π] at hmul
    nlinarith [hx₀_pos, hx₀_lt]
  obtain ⟨_, _, _, _, _, _, _, _, _, hper, hp3, _⟩ :=
    factoredBalStep_horseshoe_of_endpoints hx₀_pos hx₀_lt hpeak hflip
  refine ⟨⟨x_hi, by linarith, hflip⟩, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, hx0, _, hfix, hmin⟩ := hper k hk
    exact ⟨x, hx0, hfix, hmin⟩
  · obtain ⟨x, hx0, _, hfix3, h1, h2, h12⟩ := hp3
    exact ⟨x, hx0, hfix3, h1, h2, h12⟩

/-! ### 3. Strict `C01` Imbalance Geometric Decay vs. Super-Critical Sign-Flip Blowup -/

/-- **Strict Geometric Imbalance Decay** (closing `M47`'s non-increase `MINOR_DIFF`!):
whenever `0 < c ≤ |η (σ(α_t w_t) - π)| ≤ ρ < 1` along the trajectory,
`|α_t² - w_t²| ≤ (1 - c²) ^ t |α₀² - w₀²| → 0`. -/
theorem factoredDup_imbalance_geometric_decay {p r η c ρ : ℝ} (st₀ : ℝ × ℝ)
    (hc : 0 < c) (hρ : ρ < 1)
    (hband : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      c ≤ |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ∧
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t : ℕ, |imb t| ≤ (1 - c ^ 2) ^ t * |imb 0|) ∧
    Tendsto (fun t : ℕ => |imb t|) atTop (𝓝 0) := by
  intro imb
  have hc_lt1 : c < 1 := lt_of_le_of_lt ((hband 0).1.trans (hband 0).2) hρ
  have hfac_nn : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hfac_lt1 : 1 - c ^ 2 < 1 := by nlinarith [sq_pos_of_pos hc]
  have hind : ∀ t : ℕ, |imb t| ≤ (1 - c ^ 2) ^ t * |imb 0| := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        let st := (factoredDupGDStep p r η)^[t] st₀
        have hEq := (factoredDup_discrete_imbalance_step p r η st.1 st.2).1
        have hiter : (factoredDupGDStep p r η)^[t + 1] st₀ = factoredDupGDStep p r η (st.1, st.2) :=
          Function.iterate_succ_apply' _ _ _
        set u := η * (selSigmoid (st.1 * st.2) - p / (p + r))
        have hc_le_u : c ≤ |u| := (hband t).1
        have hu_le_1 : |u| ≤ 1 := (hband t).2.trans hρ.le
        have hu_sq_ge : c ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ hc.le hc_le_u 2
        have hu_sq_le : u ^ 2 ≤ 1 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
        have hstep_le : |imb (t + 1)| ≤ (1 - c ^ 2) * |imb t| := by
          have hs : imb (t + 1) = (1 - u ^ 2) * imb t := by dsimp only [imb]; rw [hiter]; exact hEq
          rw [hs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u ^ 2)]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        calc |imb (t + 1)|
            ≤ (1 - c ^ 2) * |imb t| := hstep_le
          _ ≤ (1 - c ^ 2) * ((1 - c ^ 2) ^ t * |imb 0|) := mul_le_mul_of_nonneg_left ih hfac_nn
          _ = (1 - c ^ 2) ^ (t + 1) * |imb 0| := by ring
  refine ⟨hind, squeeze_zero (fun _ => abs_nonneg _) hind ?_⟩
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hfac_nn hfac_lt1).mul_const |imb 0|

/-- **Super-Critical `C01` Imbalance Sign-Flip & Amplification**:
whenever `2 < (η (σ(α w) - π))²` and `α² ≠ w²`, one discrete step strictly flips the sign of
the imbalance AND strictly increases `|α² - w²|`. -/
theorem factoredDup_imbalance_supercrit_blowup {p r η α w : ℝ}
    (hne : α ^ 2 ≠ w ^ 2)
    (hgt : 2 < (η * (selSigmoid (α * w) - p / (p + r))) ^ 2) :
    let st' := factoredDupGDStep p r η (α, w)
    let imb := α ^ 2 - w ^ 2
    let imb' := st'.1 ^ 2 - st'.2 ^ 2
    imb' * imb < 0 ∧ |imb| < |imb'| := by
  intro st' imb imb'
  have hEq : imb' = (1 - (η * (selSigmoid (α * w) - p / (p + r))) ^ 2) * imb :=
    (factoredDup_discrete_imbalance_step p r η α w).1
  set c := 1 - (η * (selSigmoid (α * w) - p / (p + r))) ^ 2
  have hcoeff : c < -1 := by dsimp only [c]; linarith
  have himb_ne : imb ≠ 0 := sub_ne_zero.mpr hne
  have himb_sq : 0 < imb ^ 2 := sq_pos_of_ne_zero himb_ne
  refine ⟨by rw [hEq, show c * imb * imb = c * imb ^ 2 by ring]; nlinarith only [hcoeff, himb_sq], ?_⟩
  rw [hEq, abs_mul, abs_of_neg (by linarith : c < 0)]
  have habs_pos : 0 < |imb| := abs_pos.mpr himb_ne
  nlinarith only [hcoeff, habs_pos]

/-! ### 4. Concrete Witness (`m48_factored_chaos_and_decay_witness`, `p = 3, r = 1`) -/

/-- **M48 Concrete Witnesses (`p = 3, r = 1`, `π = 3/4, δ* = log 3`)**:
1. Super-attracting step size `η = 8 / (3 log 3)` achieves exact `f'(√(log 3)) = 0`.
2. Explicit `η = 20` (`x₀ = 1/2, x_hi = 2`): `f(1/2) > 2`, `f(2) < 0` → full 2-branch horseshoe,
   ALL minimal periods `k ≥ 1` (`0 < x ≤ 2`), pairwise-distinct Period-3, and branch divergence.
3. Super-critical imbalance amplification (`η = 10, α = 2, w = 0`): imbalance flips sign from
   `+4` to `-21` (`|-21| = 21 > 4`). -/
theorem m48_factored_chaos_and_decay_witness :
    (1 - 2 * (8 / (3 * Real.log 3)) * Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4)) = 0) ∧
    (2 < factoredBalStep 3 1 20 (1 / 2) ∧ factoredBalStep 3 1 20 2 < 0) ∧
    (∃ x : ℝ, 0 < x ∧ x ≤ 2 ∧ (factoredBalStep 3 1 20)^[3] x = x ∧
      factoredBalStep 3 1 20 x ≠ x ∧
      factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x) ≠ x ∧
      factoredBalStep 3 1 20 x ≠ factoredBalStep 3 1 20 (factoredBalStep 3 1 20 x)) ∧
    (let st' := factoredDupGDStep 3 1 10 (2, 0);
      (st'.1 ^ 2 - st'.2 ^ 2) * ((2 : ℝ) ^ 2 - 0 ^ 2) < 0 ∧
      |(2 : ℝ) ^ 2 - 0 ^ 2| < |st'.1 ^ 2 - st'.2 ^ 2|) := by
  have hlog3 : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  have hsuper : 1 - 2 * (8 / (3 * Real.log 3)) * Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4)) = 0 := by
    field_simp [hlog3]; ring
  have hpeak : 2 < factoredBalStep 3 1 20 (1 / 2) := by
    have he1 : Real.exp 1 < 256 / 81 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have heq4 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
      have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
        calc Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp ((4 : ℕ) * (1 / 4 : ℝ)) :=
              (Real.exp_nat_mul (1 / 4) 4).symm
          _ = Real.exp 1 := by norm_num
          _ < 256 / 81 := he1
          _ = (4 / 3 : ℝ) ^ 4 := by norm_num
      by_contra hge; push_neg at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 4
      linarith
    have hem : (3 / 4 : ℝ) < Real.exp (-(1 / 4 : ℝ)) := by
      rw [Real.exp_neg, show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr heq4
    have hsig : selSigmoid (1 / 4) < 4 / 7 := by
      unfold selSigmoid
      rw [show (4 / 7 : ℝ) = (7 / 4 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr (by linarith)
    unfold factoredBalStep
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num]
    linarith
  have hflip : factoredBalStep 3 1 20 2 < 0 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4 : (50 : ℝ) < Real.exp 4 := by
      have hpow : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      calc (50 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
        _ < Real.exp 1 ^ 4 := hpow
        _ = Real.exp ((4 : ℕ) * 1) := (Real.exp_nat_mul 1 4).symm
        _ = Real.exp 4 := by norm_num
    have hem : Real.exp (-4) < 1 / 50 := by
      rw [Real.exp_neg, show (1 / 50 : ℝ) = (50 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr he4
    have hsig : (50 / 51 : ℝ) < selSigmoid 4 := by
      unfold selSigmoid
      rw [show (50 / 51 : ℝ) = (51 / 50 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
    unfold factoredBalStep
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num, show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num]
    linarith
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hp3, _⟩ :=
    factoredBalStep_horseshoe_of_endpoints (p := 3) (r := 1) (η := 20) (x₀ := 1 / 2) (x_hi := 2)
      (by norm_num) (by norm_num) hpeak hflip
  have himb := factoredDup_imbalance_supercrit_blowup (p := 3) (r := 1) (η := 10) (α := 2) (w := 0)
    (by norm_num) (by
      rw [show (2 : ℝ) * 0 = 0 by norm_num, show selSigmoid 0 = 1 / 2 by unfold selSigmoid; norm_num]
      norm_num)
  exact ⟨hsuper, ⟨hpeak, hflip⟩, hp3, himb⟩

end TheoryLab.NNSubRiemannian.M48FactoredChaos
