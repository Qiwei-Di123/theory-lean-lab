import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M39SampleBatchPosteriorPolar
import TheoryLab.NNSubRiemannian.O65UnequalBetaStochBCAdamW

/-!
# O66 (`O-5` × `O-3` | `O62 × O64 × O65 × M39`):
# Unbounded-Gaussian (`stdGaussMeasure`) Kingma–Ba Bias-Corrected `AdamW`:
# Zero-`Gs` `(-κ/λ, κ/λ)` Invariance vs. Positive-Probability Barrier Escape,
# High-Probability Tail Invariance, `β = 0` & `β → 1⁻` Effective-LR Noise Damping,
# and Two-Timescale `β = 1 - η / c` Tracking vs. Fixed-Step Freezing

Closes BOTH remaining open gaps stated in `O65UnequalBetaStochBCAdamW`
(*"continuous/unbounded noise, formal `β → 1⁻` trajectory limit"*):

1. **Zero-`Gs` Unbounded-Noise Invariance (`bcAdamW_unbounded_ratio_bound`,
   `bcAdamW_unbounded_box_invariant`, `bcAdamW_equal_beta_unbounded_barrier_invariant`)**:
   For ANY completely unbounded gradient sequence `gSt` (zero `Gs` hypothesis!), any
   `0 ≤ β₁ < 1, 0 ≤ β₂ < 1` with `β₁² < β₂` (plus `β₁ = β₂ = 0`), `lam > 0, εa > 0, 0 < η ≤ 1/lam`:
   - `|m̂_{t+1} i / (√v̂_{t+1} i + εa)| < κ := √(bcRatioSup β₁ β₂)` strictly for ALL `ω`,
   - if `|w₀ i| < κ / lam`, then `|(tr t).w i| < κ / lam` for ALL `t ≤ T`;
   - in particular, for equal `β₁ = β₂ ∈ [0, 1)` (`κ = 1`), EVERY unbounded Gaussian path stays
     strictly inside the `adamwPsi` barrier domain **`(-1/lam, 1/lam)^d` forever**!

2. **True `stdGaussMeasure` Positive-Probability Escape & High-Probability Box Invariance
   (`stdGaussMeasure_rect_pos`, `stdGaussMeasure_any_abs_gt_le`,
   `bcAdamW_unequal_beta_gauss_escape_pos_prob`, `bcAdamW_gauss_hp_box_invariant`)**:
   - Proves every non-degenerate rectangle `∏ [a_i, b_i]` has strictly positive
     `stdGaussMeasure` probability, and every `d = 1, T = 2` unequal-`β` trajectory at
     `(β₁, β₂) = (1/10, 99/100), εa = 1/100, lam = 1, η = 1, w₀ = 1/2` under pure unbounded
     Gaussian noise `σ * z` (`σ > 0`, `g = 0`) escapes `(-1, 1)` with **strictly positive
     Gaussian probability** `0 < (stdGaussMeasure 2).real {z | 1 < |(tr z 2).w 0|}`.
   - Proves the exact Chernoff tail `(stdGaussMeasure k).real {z | ∃ j, M < |z j|} ≤ 2 k e^{-M²/2}`
     and lifts `O65`'s sharp `κ Gs / (λ (Gs + κ εa))` box invariance to `stdGaussMeasure (T * d)`
     with probability `≥ 1 - 2 T d e^{-M²/2}`.

3. **Continuous Gaussian `β = 0` & `β → 1⁻` Noise-Damping Effective-LR Laws
   (`gaussBeta0Step_pos`, `gaussBeta0Step_strictMono`, `gaussBeta0Step_odd`,
   `gaussBeta0Step_le_div_sigma`, `tendsto_sigma_mul_gaussBetaInfStep`,
   `gaussBetaInf_eq_exists_unique`, `gaussBetaInf_eq_strictAnti_in_sigma`,
   `gaussBetaInf_eq_sandwich`)**:
   - `β = 0` (`gaussBeta0Step a σ εa = ∫ (a + σ t) / (|a + σ t| + εa) * stdGaussPdf1 t`):
     odd, `|·| < 1`, strictly increasing, strictly positive for `a > 0`, and elementary
     `O(a / σ)` effective-LR damping `gaussBeta0Step a σ εa ≤ (8 / √(2π)) * (a / σ)` for
     all `0 ≤ a ≤ εa, σ > 0`!
   - `β₁ = β₂ → 1⁻` (`gaussBetaInfStep a σ εa = a / (√(a² + σ²) + εa)`):
     exact `σ * gaussBetaInfStep a σ εa → a` transition to damped GD (`η_eff = η / σ`),
     unique equilibrium `w_*(σ) ∈ (0, w*)` for `L(w) = ½ (w - w*)²`, strictly decreasing in `σ`,
     with exact two-sided sandwich `w* / (1 + λ(w* + σ + εa)) ≤ w_*(σ) ≤ w* / (1 + λ(σ + εa))`.

4. **Two-Timescale `β → 1⁻` Tracking vs. Fixed-Step Freezing
   (`bcAdamW_beta_window_tracking`, `bcAdamW_fixed_step_beta_to_one_freeze`)**:
   - Under `|g_{s+1} - g_s| ≤ δ`, `|m̂_{t+1} - g_t| ≤ (β / (1 - β)) δ` for ALL `t : ℕ`, giving
     `O(c Lg κ)` tracking under the scaling `β = 1 - η / c` (`η ≪ c → 0⁺`).
   - Counterexample at fixed step: for `g₀ = 1, g₁ = 0`, `m̂₂(β) = β / (1 + β) → 1/2 ≠ 0`
     as `β → 1⁻`.

5. **Concrete Witness (`o66_gaussian_unbounded_adamw_witness`)**:
   Packs all 5 phenomena together at concrete rational parameters (`σ = 1` escape, `M = 4`
   tail `≤ 4 e^{-8}`, `β = 0` damping at `a = 1/10, σ = 10, εa = 1`, `β → 1⁻` sandwich
   `1/13 ≤ w_* ≤ 1/12`, and `m̂₂(β) → 1/2` freeze).
-/

open scoped BigOperators
open Real Filter Topology Set MeasureTheory
open O46AdamW
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.O62BCAdamW
open TheoryLab.NNSubRiemannian.O64StochBCAdamW
open TheoryLab.NNSubRiemannian.O65UnequalBetaStochBCAdamW

namespace TheoryLab.NNSubRiemannian.O66GaussUnboundedAdamW

/-! ### 1. Zero-`Gs` Unbounded-Noise Invariance -/

/-- Exact strict step bound `|m̂_{t+1} i / (√v̂_{t+1} i + εa)| < √(bcRatioSup β₁ β₂)` for ANY
completely unbounded gradient oracle (zero `Gs` bound!). -/
theorem bcAdamW_unbounded_ratio_bound {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hεa : 0 < εa)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ)
    (ω : Fin T → Ω) (t : ℕ) (ht : t + 1 ≤ T) (i : Fin d) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    |bcMHat β₁ tr (t + 1) i / (Real.sqrt (bcVHat β₂ tr (t + 1) i) + εa)| <
      Real.sqrt (bcRatioSup β₁ β₂) := by
  intro tr
  obtain ⟨_, hm_sq⟩ :=
    bcAdamWStoch_beta_sq_lt_ratio_bound (η := η) (lam := lam) (εa := εa)
      hβ₁0 hβ₁1 hβ₂1 hsq gSt w₀ ω (t + 1) ht i
  set κ := Real.sqrt (bcRatioSup β₁ β₂)
  set sv := Real.sqrt (bcVHat β₂ tr (t + 1) i)
  have hκ_pos : 0 < κ :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [κ] using Real.sqrt_le_sqrt (one_le_bcRatioSup hβ₁0 hβ₁1 hβ₂1 hsq))
  have hsv_nn : 0 ≤ sv := Real.sqrt_nonneg _
  have hden : 0 < sv + εa := by linarith
  have hm_le : |bcMHat β₁ tr (t + 1) i| ≤ κ * sv := by
    have h1 := Real.sqrt_le_sqrt hm_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by linarith [one_le_bcRatioSup hβ₁0 hβ₁1 hβ₂1 hsq])] at h1
    exact h1
  rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  nlinarith

/-- **Zero-`Gs` Unbounded-Noise Box Invariance (`β₁² < β₂`)**:
If `|w₀ i| < κ / lam` (`κ = √(bcRatioSup β₁ β₂)`) and `0 < η ≤ 1 / lam`, then EVERY trajectory
under ANY unbounded gradient oracle stays strictly inside `(-κ / lam, κ / lam)^d` forever. -/
theorem bcAdamW_unbounded_box_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β₁ β₂ η lam εa : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1)
    (hsq : β₁ ^ 2 < β₂) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < Real.sqrt (bcRatioSup β₁ β₂) / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < Real.sqrt (bcRatioSup β₁ β₂) / lam := by
  intro tr t
  set κ := Real.sqrt (bcRatioSup β₁ β₂)
  induction t with
  | zero => intro _ i; exact hw₀ i
  | succ s ih =>
    intro hsT_le i
    have hsT : s < T := by omega
    have hprev : |(tr s).w i| < κ / lam := ih (by omega) i
    have hstep := bcAdamW_unbounded_ratio_bound (η := η) (lam := lam)
      hβ₁0 hβ₁1 hβ₂1 hsq hεa gSt w₀ ω s hsT_le i
    have hst : tr (s + 1) =
        bcAdamWStepAt β₁ β₂ η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
      simp [tr, bcAdamWStochTraj, hsT]
    have hwi : (tr (s + 1)).w i = (1 - η * lam) * (tr s).w i -
        η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa)) := by
      simp [hst, bcAdamWStepAt, bcMHat, bcVHat]
    rw [hwi]
    have h1 : |(1 - η * lam) * (tr s).w i| ≤ (1 - η * lam) * (κ / lam) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hprev.le (by linarith)
    have h2 : |η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa))| <
        η * κ := by
      rw [abs_mul, abs_of_pos hη0]
      exact mul_lt_mul_of_pos_left hstep hη0
    have heq : (1 - η * lam) * (κ / lam) + η * κ = κ / lam := by
      field_simp [hlam.ne']; ring
    linarith [abs_sub ((1 - η * lam) * (tr s).w i)
      (η * (bcMHat β₁ tr (s + 1) i / (Real.sqrt (bcVHat β₂ tr (s + 1) i) + εa)))]

/-- **Equal-`β` Unconditional `(-1/lam, 1/lam)^d` Barrier Invariance Under Unbounded Noise**:
For ALL `0 ≤ β < 1` (including `β = 0`!), `lam > 0, εa > 0, 0 < η ≤ 1 / lam`, and ANY completely
unbounded gradient oracle (e.g. arbitrary-variance Gaussian noise `σ → +∞`), starting inside
`(-1/lam, 1/lam)^d` guarantees `|(tr t).w i| < 1 / lam` for ALL `t ≤ T` and ALL `ω`. -/
theorem bcAdamW_equal_beta_unbounded_barrier_invariant {d : ℕ} {Ω : Type*} {T : ℕ}
    {β η lam εa : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam : 0 < lam) (hεa : 0 < εa)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    (gSt : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ) {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| < 1 / lam)
    (ω : Fin T → Ω) :
    let tr := bcAdamWStochTraj β β η lam εa gSt w₀ ω
    ∀ t ≤ T, ∀ i, |(tr t).w i| < 1 / lam := by
  intro tr t
  induction t with
  | zero => intro _ i; exact hw₀ i
  | succ s ih =>
    intro hsT_le i
    have hsT : s < T := by omega
    have hprev : |(tr s).w i| < 1 / lam := ih (by omega) i
    have hcs := bcAdamWStoch_equal_beta_cs (η := η) (lam := lam) (εa := εa)
      hβ0 hβ1 gSt w₀ ω (s + 1) hsT_le i
    have hd_pos : 0 < 1 - β ^ (s + 1) := one_sub_pow_succ_pos hβ0 hβ1 s
    have hm_le : |bcMHat β tr (s + 1) i| ≤ Real.sqrt (bcVHat β tr (s + 1) i) := by
      have hsq : bcMHat β tr (s + 1) i ^ 2 ≤ bcVHat β tr (s + 1) i := by
        simp only [bcMHat, bcVHat, div_pow]
        rw [div_le_div_iff₀ (pow_pos hd_pos 2) hd_pos]
        nlinarith [hcs.2]
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at h1
    have hden : 0 < Real.sqrt (bcVHat β tr (s + 1) i) + εa := by linarith [Real.sqrt_nonneg (bcVHat β tr (s + 1) i)]
    have hstep : |bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)| < 1 := by
      rw [abs_div, abs_of_pos hden, div_lt_one hden]; linarith
    have hst : tr (s + 1) =
        bcAdamWStepAt β β η lam εa s (tr s) (gSt s (tr s).w (ω ⟨s, hsT⟩)) := by
      simp [tr, bcAdamWStochTraj, hsT]
    have hwi : (tr (s + 1)).w i = (1 - η * lam) * (tr s).w i -
        η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)) := by
      simp [hst, bcAdamWStepAt, bcMHat, bcVHat]
    rw [hwi]
    have h1 : |(1 - η * lam) * (tr s).w i| ≤ (1 - η * lam) * (1 / lam) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hprev.le (by linarith)
    have h2 : |η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa))| < η := by
      rw [abs_mul, abs_of_pos hη0]; nlinarith
    have heq : (1 - η * lam) * (1 / lam) + η = 1 / lam := by field_simp [hlam.ne']; ring
    linarith [abs_sub ((1 - η * lam) * (tr s).w i)
      (η * (bcMHat β tr (s + 1) i / (Real.sqrt (bcVHat β tr (s + 1) i) + εa)))]

/-! ### 2. `stdGaussMeasure` Positivity, Tail Bounds & Barrier Escape -/

private lemma stdGauss_pi_prod {k : ℕ} (f : Fin k → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : Fin k → ℝ => ∏ i : Fin k, f i (z i)) volume ∧
    ∫ z : Fin k → ℝ, ∏ i : Fin k, f i (z i) = ∏ i : Fin k, ∫ t : ℝ, f i t := by
  induction k with
  | zero =>
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    refine ⟨by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, smul_eq_mul, mul_one]
    simp [Measure.real, hv]
  | succ k ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (volume.prod volume) := (hf 0).mul_prod hrest.1
    have hrew : (fun z : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (z i)) =
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) := by
      funext z; rw [Fin.prod_univ_succ]; rfl
    rw [hrew]
    refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mpr
      hprod_int, ?_⟩
    refine (hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
      (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))).trans ?_
    change ∫ p : ℝ × (Fin k → ℝ), f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) ∂(volume.prod volume) = _
    rw [integral_prod_mul (f 0) (fun y : Fin k → ℝ => ∏ i : Fin k, f i.succ (y i)),
      hrest.2, Fin.prod_univ_succ]

private lemma stdGaussMeasure_real_pi_prod {k : ℕ} (S : Fin k → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    (stdGaussMeasure k).real (Set.univ.pi S) =
      ∏ i : Fin k, ∫ t in S i, stdGaussPdf1 t := by
  let f : Fin k → ℝ → ℝ := fun i t => (S i).indicator stdGaussPdf1 t
  have hf : ∀ i, Integrable (f i) volume := fun i => integrable_stdGaussPdf1.indicator (hS i)
  have hp := stdGauss_pi_prod f hf
  have hfac : ∀ z : Fin k → ℝ,
      (Set.univ.pi S).indicator (stdGaussDensity k) z = ∏ i : Fin k, f i (z i) := fun z => by
    by_cases hz : z ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ => by
        simp [f, Set.indicator_of_mem (hz i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hz]
      have ⟨i, hi⟩ : ∃ i : Fin k, z i ∉ S i := by
        by_contra h; push_neg at h; exact hz fun i _ => h i
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, Set.indicator_of_notMem hi])).symm
  have hms : MeasurableSet (Set.univ.pi S) := MeasurableSet.univ_pi hS
  have hmeas_eq : (stdGaussMeasure k).real (Set.univ.pi S) =
      ∫ z : Fin k → ℝ, (Set.univ.pi S).indicator (stdGaussDensity k) z := by
    unfold Measure.real stdGaussMeasure
    rw [withDensity_apply _ hms]
    have h1 : ∫⁻ z in Set.univ.pi S, ENNReal.ofReal (stdGaussDensity k z) =
        ∫⁻ z : Fin k → ℝ, ENNReal.ofReal ((Set.univ.pi S).indicator (stdGaussDensity k) z) := by
      rw [← lintegral_indicator hms]
      congr 1; funext z
      by_cases hz : z ∈ Set.univ.pi S <;> simp [hz]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (hp.1.congr (ae_of_all _ fun z => (hfac z).symm))
      (ae_of_all _ fun z => Set.indicator_nonneg (fun y _ => (stdGaussDensity_pos k y).le) z),
      ENNReal.toReal_ofReal (integral_nonneg fun z =>
        Set.indicator_nonneg (fun y _ => (stdGaussDensity_pos k y).le) z)]
  rw [hmeas_eq]
  simp_rw [hfac]
  rw [hp.2]
  exact Finset.prod_congr rfl fun i _ => integral_indicator (hS i)

/-- Every non-degenerate closed box `∏ [a_i, b_i]` (`a_i < b_i`) has strictly positive
`stdGaussMeasure k` probability. -/
theorem stdGaussMeasure_rect_pos {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    0 < (stdGaussMeasure k).real (Set.univ.pi fun i => Set.Icc (a i) (b i)) := by
  rw [stdGaussMeasure_real_pi_prod (fun i => Set.Icc (a i) (b i)) (fun _ => measurableSet_Icc)]
  refine Finset.prod_pos fun i _ => ?_
  set M := max |a i| |b i|
  have hlo : ∀ t ∈ Set.Icc (a i) (b i), stdGaussPdf1 M ≤ stdGaussPdf1 t := fun t ht => by
    unfold stdGaussPdf1
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have htabs : |t| ≤ M := abs_le.mpr
      ⟨by linarith [ht.1, neg_abs_le (a i), le_max_left |a i| |b i|],
       by linarith [ht.2, le_abs_self (b i), le_max_right |a i| |b i|]⟩
    have hsq : t ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) htabs 2
    linarith
  have hconst_int : IntegrableOn (fun _ : ℝ => stdGaussPdf1 M) (Set.Icc (a i) (b i)) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hle : ∫ _t in Set.Icc (a i) (b i), stdGaussPdf1 M ≤
      ∫ t in Set.Icc (a i) (b i), stdGaussPdf1 t :=
    setIntegral_mono_on hconst_int integrable_stdGaussPdf1.integrableOn measurableSet_Icc hlo
  have hval : ∫ _t in Set.Icc (a i) (b i), stdGaussPdf1 M = (b i - a i) * stdGaussPdf1 M := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i).le)]
  linarith [mul_pos (sub_pos.mpr (hab i)) (stdGaussPdf1_pos M)]

/-- **Positive Gaussian Probability of Barrier Escape for Unequal `β₁ ≠ β₂`**:
At `d = 1, T = 2, β₁ = 1/10, β₂ = 99/100, εa = 1/100, lam = 1, η = 1, w₀ = 1/2 ∈ (-1, 1)`
under pure unbounded Gaussian noise `gSt t w ξ = σ * ξ` (for ANY `σ > 0`), the iterate `w₂`
escapes the `adamwPsi` barrier `(-1, 1)` with **strictly positive `stdGaussMeasure 2` probability**. -/
theorem bcAdamW_unequal_beta_gauss_escape_pos_prob {σ : ℝ} (hσ : 0 < σ) :
    let gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ x _ => σ * x
    let tr : (Fin 2 → ℝ) → ℕ → AdamWState 1 :=
      bcAdamWStochTraj (1 / 10) (99 / 100) 1 1 (1 / 100) gSt (fun _ => 1 / 2)
    0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ | 1 < |(tr z 2).w 0|} := by
  intro gSt tr
  let a : Fin 2 → ℝ := ![-(1 / (1000 * σ)), -(2 / σ)]
  let b : Fin 2 → ℝ := ![0, -(1 / σ)]
  have hab : ∀ i : Fin 2, a i < b i := fun i => by
    fin_cases i
    · change -(1 / (1000 * σ)) < 0; exact neg_lt_zero.mpr (by positivity)
    · change -(2 / σ) < -(1 / σ)
      have : 1 / σ < 2 / σ := by rw [div_lt_div_iff₀ hσ hσ]; linarith
      linarith
  let box := Set.univ.pi fun i : Fin 2 => Set.Icc (a i) (b i)
  have hsub : box ⊆ {z : Fin 2 → ℝ | 1 < |(tr z 2).w 0|} := fun z hz => by
    have hz0 := hz 0 (Set.mem_univ 0)
    have hz1 := hz 1 (Set.mem_univ 1)
    set u0 := σ * z 0
    set u1 := σ * z 1
    have hu0_lo : -(1 / 1000 : ℝ) ≤ u0 := by
      have h0 : -(1 / (1000 * σ)) ≤ z 0 := hz0.1
      have h := mul_le_mul_of_nonneg_left h0 hσ.le
      have heq : σ * -(1 / (1000 * σ)) = -(1 / 1000 : ℝ) := by field_simp [hσ.ne']
      linarith
    have hu0_hi : u0 ≤ 0 := by
      have h0 : z 0 ≤ 0 := hz0.2
      have h := mul_le_mul_of_nonneg_left h0 hσ.le
      linarith
    have hu1_lo : (-2 : ℝ) ≤ u1 := by
      have h1 : -(2 / σ) ≤ z 1 := hz1.1
      have h := mul_le_mul_of_nonneg_left h1 hσ.le
      have heq : σ * -(2 / σ) = (-2 : ℝ) := by field_simp [hσ.ne']
      linarith
    have hu1_hi : u1 ≤ (-1 : ℝ) := by
      have h1 : z 1 ≤ -(1 / σ) := hz1.2
      have h := mul_le_mul_of_nonneg_left h1 hσ.le
      have heq : σ * -(1 / σ) = (-1 : ℝ) := by field_simp [hσ.ne']
      linarith
    have hw2 : (tr z 2).w 0 =
        -(((1 / 11 : ℝ) * u0 + (10 / 11 : ℝ) * u1) /
          (Real.sqrt ((99 / 199 : ℝ) * u0 ^ 2 + (100 / 199 : ℝ) * u1 ^ 2) + 1 / 100)) := by
      simp [tr, gSt, bcAdamWStochTraj, bcAdamWStepAt, u0, u1]; ring
    change 1 < |(tr z 2).w 0|
    rw [hw2]
    set m2 := (1 / 11 : ℝ) * u0 + (10 / 11 : ℝ) * u1
    set v2 := (99 / 199 : ℝ) * u0 ^ 2 + (100 / 199 : ℝ) * u1 ^ 2
    have hm2_neg : m2 ≤ -(10 / 11 : ℝ) * (-u1) := by dsimp only [m2]; linarith
    have hm2_abs : (10 / 11 : ℝ) * (-u1) ≤ -m2 := by linarith
    have hv2_nn : 0 ≤ v2 := by dsimp only [v2]; positivity
    have hu0_sq : u0 ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by nlinarith
    have hu1_sq : (1 : ℝ) ≤ (-u1) ^ 2 := by nlinarith
    have hv2_le : v2 ≤ (101 / 199 : ℝ) * (-u1) ^ 2 := by
      dsimp only [v2]; nlinarith
    have hsv_le : Real.sqrt v2 ≤ (72 / 100 : ℝ) * (-u1) := by
      have h1 : Real.sqrt v2 ≤ Real.sqrt (((72 / 100 : ℝ) * (-u1)) ^ 2) :=
        Real.sqrt_le_sqrt (hv2_le.trans (by nlinarith))
      rwa [Real.sqrt_sq (by linarith)] at h1
    have hden_pos : 0 < Real.sqrt v2 + 1 / 100 := by linarith [Real.sqrt_nonneg v2]
    have hden_le : Real.sqrt v2 + 1 / 100 ≤ (73 / 100 : ℝ) * (-u1) := by linarith
    have hquot : 1 < (-m2) / (Real.sqrt v2 + 1 / 100) := by
      rw [one_lt_div hden_pos]; linarith
    rw [show -(m2 / (Real.sqrt v2 + 1 / 100)) = (-m2) / (Real.sqrt v2 + 1 / 100) by ring,
      abs_of_pos (lt_trans zero_lt_one hquot)]
    exact hquot
  exact lt_of_lt_of_le (stdGaussMeasure_rect_pos hab)
    (measureReal_mono hsub (measure_ne_top _ _))

private lemma setIntegral_Ioi_stdGaussPdf1_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ t in Set.Ioi M, stdGaussPdf1 t ≤ Real.exp (-M ^ 2 / 2) := by
  have hle : ∀ t ∈ Set.Ioi M, stdGaussPdf1 t ≤ Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t - M) :=
    fun t ht => by
      have htM : M < t := ht
      unfold stdGaussPdf1
      have hmul : 0 ≤ M * (t - M) := mul_nonneg hM (by linarith)
      have hexp : Real.exp (-t ^ 2 / 2) ≤
          Real.exp (-M ^ 2 / 2) * Real.exp (-(t - M) ^ 2 / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-M ^ 2 / 2) * Real.exp (-(t - M) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = Real.exp (-M ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t - M) ^ 2 / 2)) := by ring
  have hrhs_int : Integrable (fun t : ℝ => Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t - M)) volume :=
    (integrable_stdGaussPdf1.comp_sub_right M).const_mul _
  calc ∫ t in Set.Ioi M, stdGaussPdf1 t
      ≤ ∫ t in Set.Ioi M, Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t - M) :=
        setIntegral_mono_on integrable_stdGaussPdf1.integrableOn hrhs_int.integrableOn
          measurableSet_Ioi hle
    _ ≤ ∫ t : ℝ, Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t - M) :=
        setIntegral_le_integral hrhs_int
          (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (stdGaussPdf1_pos _).le)
    _ = Real.exp (-M ^ 2 / 2) * ∫ t : ℝ, stdGaussPdf1 (t - M) := integral_const_mul _ _
    _ = Real.exp (-M ^ 2 / 2) := by
        rw [integral_sub_right_eq_self stdGaussPdf1 M, integral_stdGaussPdf1, mul_one]

private lemma setIntegral_Iio_stdGaussPdf1_le {M : ℝ} (hM : 0 ≤ M) :
    ∫ t in Set.Iio (-M), stdGaussPdf1 t ≤ Real.exp (-M ^ 2 / 2) := by
  have hle : ∀ t ∈ Set.Iio (-M), stdGaussPdf1 t ≤ Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t + M) :=
    fun t ht => by
      have htM : t < -M := ht
      unfold stdGaussPdf1
      have hmul : 0 ≤ (-M) * (t + M) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hexp : Real.exp (-t ^ 2 / 2) ≤
          Real.exp (-M ^ 2 / 2) * Real.exp (-(t + M) ^ 2 / 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-M ^ 2 / 2) * Real.exp (-(t + M) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = Real.exp (-M ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + M) ^ 2 / 2)) := by ring
  have hrhs_int : Integrable (fun t : ℝ => Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t + M)) volume :=
    (integrable_stdGaussPdf1.comp_add_right M).const_mul _
  calc ∫ t in Set.Iio (-M), stdGaussPdf1 t
      ≤ ∫ t in Set.Iio (-M), Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t + M) :=
        setIntegral_mono_on integrable_stdGaussPdf1.integrableOn hrhs_int.integrableOn
          measurableSet_Iio hle
    _ ≤ ∫ t : ℝ, Real.exp (-M ^ 2 / 2) * stdGaussPdf1 (t + M) :=
        setIntegral_le_integral hrhs_int
          (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (stdGaussPdf1_pos _).le)
    _ = Real.exp (-M ^ 2 / 2) * ∫ t : ℝ, stdGaussPdf1 (t + M) := integral_const_mul _ _
    _ = Real.exp (-M ^ 2 / 2) := by
        rw [integral_add_right_eq_self stdGaussPdf1 M, integral_stdGaussPdf1, mul_one]

/-- Exact Gaussian coordinate-supremum Chernoff union bound on `stdGaussMeasure k`. -/
theorem stdGaussMeasure_any_abs_gt_le {k : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (stdGaussMeasure k).real {z : Fin k → ℝ | ∃ j : Fin k, M < |z j|} ≤
      2 * (k : ℝ) * Real.exp (-M ^ 2 / 2) := by
  have hcoord : ∀ j : Fin k,
      (stdGaussMeasure k).real {z : Fin k → ℝ | M < |z j|} ≤ 2 * Real.exp (-M ^ 2 / 2) := fun j => by
    let S : Fin k → Set ℝ := fun i => if i = j then Set.Ioi M ∪ Set.Iio (-M) else Set.univ
    have hset : {z : Fin k → ℝ | M < |z j|} = Set.univ.pi S := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, S]
      constructor
      · intro h i; split_ifs with hij
        · subst hij; rcases lt_abs.mp h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (show z i < -M by linarith)
        · trivial
      · intro h; have hj := h j; simp only [↓reduceIte] at hj
        rcases hj with h1 | h2
        · exact lt_abs.mpr (Or.inl h1)
        · exact lt_abs.mpr (Or.inr (by linarith [show z j < -M from h2]))
    rw [hset, stdGaussMeasure_real_pi_prod S fun i => by
      dsimp only [S]; split_ifs
      · exact measurableSet_Ioi.union measurableSet_Iio
      · exact MeasurableSet.univ]
    rw [Finset.prod_eq_single j]
    · simp only [S, ↓reduceIte]
      have hdisj : Disjoint (Set.Ioi M) (Set.Iio (-M)) :=
        Set.disjoint_left.mpr fun t ht1 ht2 => by
          have h1 : M < t := ht1; have h2 : t < -M := ht2; linarith
      rw [setIntegral_union hdisj measurableSet_Iio integrable_stdGaussPdf1.integrableOn
        integrable_stdGaussPdf1.integrableOn]
      linarith [setIntegral_Ioi_stdGaussPdf1_le hM, setIntegral_Iio_stdGaussPdf1_le hM]
    · intro i _ hij; simp [S, hij, integral_stdGaussPdf1]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hunion : {z : Fin k → ℝ | ∃ j : Fin k, M < |z j|} =
      ⋃ j ∈ (Finset.univ : Finset (Fin k)), {z : Fin k → ℝ | M < |z j|} := by
    ext z; simp
  rw [hunion]
  calc (stdGaussMeasure k).real (⋃ j ∈ (Finset.univ : Finset (Fin k)), {z | M < |z j|})
      ≤ (∑ j : Fin k, stdGaussMeasure k {z | M < |z j|}).toReal := by
        unfold Measure.real
        exact ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _).ne
          (measure_biUnion_finset_le _ _)
    _ = ∑ j : Fin k, (stdGaussMeasure k).real {z | M < |z j|} :=
        ENNReal.toReal_sum fun _ _ => measure_ne_top _ _
    _ ≤ ∑ _j : Fin k, 2 * Real.exp (-M ^ 2 / 2) := Finset.sum_le_sum fun j _ => hcoord j
    _ = 2 * (k : ℝ) * Real.exp (-M ^ 2 / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Flatten index `(t, i) ∈ Fin T × Fin d ↦ Fin (T * d)`. -/
def flatIdx {T d : ℕ} (t : Fin T) (i : Fin d) : Fin (T * d) :=
  ⟨t.val * d + i.val, by
    have h1 : (t.val + 1) * d ≤ T * d := Nat.mul_le_mul_right d t.isLt
    have h2 : (t.val + 1) * d = t.val * d + d := by ring
    omega⟩

/-- **High-Probability `stdGaussMeasure` Unequal-`(β₁, β₂)` Box Invariance**:
Lifts `O65`'s sharp `κ Gs / (λ (Gs + κ εa))` box invariance (`Gs = G + σ M`) to unbounded
Gaussian noise on `stdGaussMeasure (T * d)` with probability `≥ 1 - 2 T d e^{-M²/2}`. -/
theorem bcAdamW_gauss_hp_box_invariant {d T : ℕ}
    {β₁ β₂ η lam εa G σ M R : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂1 : β₂ < 1) (hsq : β₁ ^ 2 < β₂)
    (hlam : 0 < lam) (hεa : 0 < εa) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hM : 0 ≤ M)
    (hη0 : 0 < η) (hη_lam : η * lam ≤ 1)
    {g : (Fin d → ℝ) → Fin d → ℝ} {w₀ : Fin d → ℝ}
    (hw₀ : ∀ i, |w₀ i| ≤ R)
    (hg_bd : ∀ w, (∀ i, |w i| ≤ R) → ∀ i, |g w i| ≤ G)
    (hR_gs : Real.sqrt (bcRatioSup β₁ β₂) * (G + σ * M) /
      (lam * ((G + σ * M) + Real.sqrt (bcRatioSup β₁ β₂) * εa)) ≤ R) :
    let gSt : ℕ → (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ := fun _ w ξ i => g w i + σ * ξ i
    let unpack : (Fin (T * d) → ℝ) → Fin T → Fin d → ℝ := fun z t i => z (flatIdx t i)
    let tr := fun z => bcAdamWStochTraj β₁ β₂ η lam εa gSt w₀ (unpack z)
    1 - 2 * ((T * d : ℕ) : ℝ) * Real.exp (-M ^ 2 / 2) ≤
      (stdGaussMeasure (T * d)).real {z : Fin (T * d) → ℝ |
        ∀ t ≤ T, ∀ i,
          |(tr z t).w i| ≤ R ∧
          |bcMHat β₁ (tr z) t i| ≤ G + σ * M ∧
          0 ≤ bcVHat β₂ (tr z) t i ∧ bcVHat β₂ (tr z) t i ≤ (G + σ * M) ^ 2} := by
  intro gSt unpack tr
  set good : Set (Fin (T * d) → ℝ) := {z | ∀ j : Fin (T * d), |z j| ≤ M}
  set bad : Set (Fin (T * d) → ℝ) := {z | ∃ j : Fin (T * d), M < |z j|}
  have hcomp : goodᶜ = bad := by
    ext z; simp only [Set.mem_compl_iff, good, bad, Set.mem_setOf_eq, not_forall, not_le]
  have hgood_meas : MeasurableSet good := by
    have : good = Set.univ.pi fun _ : Fin (T * d) => Set.Icc (-M) M := by
      ext z; simp [good, abs_le, Pi.le_def, forall_and]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hprob_good : 1 - 2 * ((T * d : ℕ) : ℝ) * Real.exp (-M ^ 2 / 2) ≤
      (stdGaussMeasure (T * d)).real good := by
    have hadd : (stdGaussMeasure (T * d)).real good + (stdGaussMeasure (T * d)).real bad = 1 := by
      rw [← hcomp]
      unfold Measure.real
      have hsum := measure_add_measure_compl (μ := stdGaussMeasure (T * d)) hgood_meas
      rw [measure_univ] at hsum
      have h1 : (stdGaussMeasure (T * d) good).toReal + (stdGaussMeasure (T * d) goodᶜ).toReal =
          ((stdGaussMeasure (T * d) good) + (stdGaussMeasure (T * d) goodᶜ)).toReal :=
        (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)).symm
      rw [h1, hsum, ENNReal.toReal_one]
    linarith [stdGaussMeasure_any_abs_gt_le (k := T * d) hM]
  have hsub : good ⊆ {z : Fin (T * d) → ℝ |
      ∀ t ≤ T, ∀ i,
        |(tr z t).w i| ≤ R ∧
        |bcMHat β₁ (tr z) t i| ≤ G + σ * M ∧
        0 ≤ bcVHat β₂ (tr z) t i ∧ bcVHat β₂ (tr z) t i ≤ (G + σ * M) ^ 2} := fun z hz => by
    let gClamp : ℕ → (Fin d → ℝ) → {ξ : Fin d → ℝ // ∀ i, |ξ i| ≤ M} → Fin d → ℝ :=
      fun _ w ξ i => g w i + σ * ξ.val i
    let ωClamp : Fin T → {ξ : Fin d → ℝ // ∀ i, |ξ i| ≤ M} :=
      fun t => ⟨unpack z t, fun i => hz (flatIdx t i)⟩
    have htr_eq : ∀ t : ℕ,
        bcAdamWStochTraj β₁ β₂ η lam εa gClamp w₀ ωClamp t = tr z t := fun t => by
      induction t with
      | zero => rfl
      | succ s ih =>
        by_cases hsT : s < T
        · simp only [bcAdamWStochTraj, tr, hsT, ↓reduceDIte, ih, gClamp, gSt, ωClamp]
        · simp only [bcAdamWStochTraj, tr, hsT, ↓reduceDIte, ih]
    have hbd_c : ∀ t w (ξ : {ξ : Fin d → ℝ // ∀ i, |ξ i| ≤ M}), (∀ i, |w i| ≤ R) → ∀ i,
        |gClamp t w ξ i| ≤ G + σ * M := fun _ w ξ hw i => by
      calc |g w i + σ * ξ.val i|
          ≤ |g w i| + |σ * ξ.val i| := abs_add_le _ _
        _ = |g w i| + σ * |ξ.val i| := by rw [abs_mul, abs_of_nonneg hσ]
        _ ≤ G + σ * M := add_le_add (hg_bd w hw i) (mul_le_mul_of_nonneg_left (ξ.property i) hσ)
    have hinv := bcAdamWStoch_unequal_beta_box_invariant
      hβ₁0 hβ₁1 hβ₂1 hsq hlam hεa (add_nonneg hG (mul_nonneg hσ hM)) hη0 hη_lam
      hw₀ hR_gs hbd_c ωClamp
    intro t ht i
    have h := hinv t ht i
    have hmeq : bcMHat β₁ (bcAdamWStochTraj β₁ β₂ η lam εa gClamp w₀ ωClamp) t i =
        bcMHat β₁ (tr z) t i := by cases t <;> simp [bcMHat, htr_eq]
    have hveq : bcVHat β₂ (bcAdamWStochTraj β₁ β₂ η lam εa gClamp w₀ ωClamp) t i =
        bcVHat β₂ (tr z) t i := by cases t <;> simp [bcVHat, htr_eq]
    rwa [htr_eq t, hmeq, hveq] at h
  exact hprob_good.trans (measureReal_mono hsub (measure_ne_top _ _))

/-! ### 3. Continuous Gaussian `β = 0` & `β → 1⁻` Noise-Damping Effective-LR Laws -/

/-- Scalar AdamW shrinkage direction `x / (|x| + εa)`. -/
noncomputable def adamwScalarDir (εa x : ℝ) : ℝ := x / (|x| + εa)

lemma adamwScalarDir_odd (εa x : ℝ) : adamwScalarDir εa (-x) = -adamwScalarDir εa x := by
  simp [adamwScalarDir, abs_neg, neg_div]

lemma abs_adamwScalarDir_lt_one {εa : ℝ} (hεa : 0 < εa) (x : ℝ) : |adamwScalarDir εa x| < 1 := by
  have hd : 0 < |x| + εa := by linarith [abs_nonneg x]
  rw [adamwScalarDir, abs_div, abs_of_pos hd, div_lt_one hd]; linarith

lemma adamwScalarDir_strictMono {εa : ℝ} (hεa : 0 < εa) : StrictMono (adamwScalarDir εa) := by
  intro u v huv
  unfold adamwScalarDir
  have hdu : 0 < |u| + εa := by linarith [abs_nonneg u]
  have hdv : 0 < |v| + εa := by linarith [abs_nonneg v]
  rw [div_lt_div_iff₀ hdu hdv]
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hu, abs_of_nonneg hv]; nlinarith
  · linarith
  · have : u < 0 := lt_of_not_ge hu
    nlinarith [abs_nonneg u, abs_nonneg v]
  · rw [abs_of_neg (lt_of_not_ge hu), abs_of_neg (lt_of_not_ge hv)]; nlinarith

lemma adamwScalarDir_sub_le_lip {εa : ℝ} (hεa : 0 < εa) {u v : ℝ} (hvu : v ≤ u) :
    adamwScalarDir εa u - adamwScalarDir εa v ≤ (u - v) / εa := by
  unfold adamwScalarDir
  have hdu : 0 < |u| + εa := by linarith [abs_nonneg u]
  have hdv : 0 < |v| + εa := by linarith [abs_nonneg v]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg (hv.trans hvu)] at hdu ⊢
    rw [abs_of_nonneg hv] at hdv ⊢
    have hdiff : u / (u + εa) - v / (v + εa) = εa * (u - v) / ((u + εa) * (v + εa)) := by
      field_simp [hdu.ne', hdv.ne']; ring
    rw [hdiff, div_le_div_iff₀ (mul_pos hdu hdv) hεa]
    nlinarith [mul_nonneg (sub_nonneg.mpr hvu) (show 0 ≤ u * v + εa * (u + v) by nlinarith)]
  · by_cases hu : u ≤ 0
    · rw [abs_of_nonpos hu] at hdu ⊢
      rw [abs_of_neg (lt_of_not_ge hv)] at hdv ⊢
      have hdiff : u / (-u + εa) - v / (-v + εa) = εa * (u - v) / ((-u + εa) * (-v + εa)) := by
        field_simp [hdu.ne', hdv.ne']; ring
      rw [hdiff, div_le_div_iff₀ (mul_pos hdu hdv) hεa]
      have huv_nn : 0 ≤ u - v := sub_nonneg.mpr hvu
      have hnn : 0 ≤ (-u) * (-v) + εa * ((-u) + (-v)) := by nlinarith
      nlinarith
    · have h1 : u / (|u| + εa) ≤ u / εa :=
        div_le_div_of_nonneg_left (by linarith) hεa (by linarith [abs_nonneg u])
      have h2 : -(v / (|v| + εa)) ≤ (-v) / εa := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_left (by linarith) hεa (by linarith [abs_nonneg v])
      have hsum : u / εa + (-v) / εa = (u - v) / εa := by ring
      linarith

lemma adamwScalarDir_diff_tail_le {εa a y : ℝ} (hεa : 0 < εa) (ha0 : 0 ≤ a) (haε : a ≤ εa)
    (hy : 2 * εa ≤ |y|) :
    adamwScalarDir εa (y + a) - adamwScalarDir εa (y - a) ≤ 8 * a * εa / y ^ 2 := by
  have hpos_case : ∀ z : ℝ, 2 * εa ≤ z →
      adamwScalarDir εa (z + a) - adamwScalarDir εa (z - a) ≤ 8 * a * εa / z ^ 2 := fun z hz => by
    have hz_pos : 0 < z := by linarith
    have h1 : 0 < z + a := by linarith
    have h2 : 0 < z - a := by linarith
    have hd1 : 0 < z + a + εa := by linarith
    have hd2 : 0 < z - a + εa := by linarith
    rw [adamwScalarDir, adamwScalarDir, abs_of_pos h1, abs_of_pos h2]
    have hdiff : (z + a) / (z + a + εa) - (z - a) / (z - a + εa) =
        2 * a * εa / ((z + a + εa) * (z - a + εa)) := by
      field_simp [hd1.ne', hd2.ne']; ring
    rw [hdiff, div_le_div_iff₀ (mul_pos hd1 hd2) (sq_pos_of_pos hz_pos)]
    have hprod : (z / 2) * (z / 2) ≤ (z + a + εa) * (z - a + εa) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hd1.le
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha0) hεa.le]
  by_cases hy0 : 0 ≤ y
  · rw [abs_of_nonneg hy0] at hy; exact hpos_case y hy
  · rw [abs_of_neg (lt_of_not_ge hy0)] at hy
    have heq : adamwScalarDir εa (y + a) - adamwScalarDir εa (y - a) =
        adamwScalarDir εa (-y + a) - adamwScalarDir εa (-y - a) := by
      have h1 : adamwScalarDir εa (y + a) = -adamwScalarDir εa (-y - a) := by
        rw [show y + a = -(-y - a) by ring, adamwScalarDir_odd]
      have h2 : adamwScalarDir εa (y - a) = -adamwScalarDir εa (-y + a) := by
        rw [show y - a = -(-y + a) by ring, adamwScalarDir_odd]
      rw [h1, h2]; ring
    rw [heq, show y ^ 2 = (-y) ^ 2 by ring]
    exact hpos_case (-y) hy

/-- Expected `β₁ = β₂ = 0` `AdamW` update under unbounded 1D Gaussian noise `a + σ z`. -/
noncomputable def gaussBeta0Step (a σ εa : ℝ) : ℝ :=
  ∫ t : ℝ, adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t

lemma integrable_gaussBeta0Step {a σ εa : ℝ} (hεa : 0 < εa) :
    Integrable (fun t : ℝ => adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t) volume := by
  refine integrable_stdGaussPdf1.mono'
    ((Continuous.div (continuous_const.add (continuous_const.mul continuous_id))
      ((continuous_const.add (continuous_const.mul continuous_id)).abs.add continuous_const)
      (fun t => (by linarith [abs_nonneg (a + σ * t)] : |a + σ * t| + εa ≠ 0))).mul
      (continuous_const.mul (Real.continuous_exp.comp
        (((continuous_id.pow 2).neg).div_const 2)))).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf1_pos t)]
  nlinarith [abs_adamwScalarDir_lt_one hεa (a + σ * t), stdGaussPdf1_pos t]

lemma gaussBeta0Step_odd (a σ εa : ℝ) :
    gaussBeta0Step (-a) σ εa = -gaussBeta0Step a σ εa := by
  unfold gaussBeta0Step
  have hcomp := integral_neg_eq_self (fun t : ℝ => adamwScalarDir εa (-a + σ * t) * stdGaussPdf1 t) volume
  rw [← hcomp]
  have heq : (fun t : ℝ => adamwScalarDir εa (-a + σ * -t) * stdGaussPdf1 (-t)) =
      fun t : ℝ => -(adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t) := by
    funext t
    rw [show -a + σ * -t = -(a + σ * t) by ring, adamwScalarDir_odd,
      show stdGaussPdf1 (-t) = stdGaussPdf1 t by simp [stdGaussPdf1, neg_sq]]
    ring
  rw [heq, integral_neg]

lemma gaussBeta0Step_pair_eq {a σ εa : ℝ} (hεa : 0 < εa) :
    gaussBeta0Step a σ εa =
      (1 / 2 : ℝ) * ∫ t : ℝ,
        (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) * stdGaussPdf1 t := by
  unfold gaussBeta0Step
  have h1 := integrable_gaussBeta0Step (a := a) (σ := σ) hεa
  have h2 : Integrable (fun t : ℝ => adamwScalarDir εa (a - σ * t) * stdGaussPdf1 t) volume := by
    have := h1.comp_neg
    simpa [stdGaussPdf1, neg_sq, sub_eq_add_neg] using this
  have hneg : ∫ t : ℝ, adamwScalarDir εa (a - σ * t) * stdGaussPdf1 t =
      ∫ t : ℝ, adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t := by
    rw [← integral_neg_eq_self (fun t : ℝ => adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t) volume]
    congr 1; funext t; simp [stdGaussPdf1, neg_sq, sub_eq_add_neg]
  have hsum : ∫ t : ℝ, (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) *
      stdGaussPdf1 t =
      2 * ∫ t : ℝ, adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t := by
    have heq : (fun t : ℝ => (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) *
        stdGaussPdf1 t) =
        fun t : ℝ => adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t +
          adamwScalarDir εa (a - σ * t) * stdGaussPdf1 t := by
      funext t
      have hodd : -adamwScalarDir εa (σ * t - a) = adamwScalarDir εa (a - σ * t) := by
        rw [← adamwScalarDir_odd]; congr 1; ring
      rw [show σ * t + a = a + σ * t by ring, sub_eq_add_neg, add_mul, ← hodd]; ring
    rw [heq, integral_add h1 h2, hneg]; ring
  linarith

private lemma integral_pos_of_all_pos {f : ℝ → ℝ} (hf : Integrable f volume)
    (hpos : ∀ t : ℝ, 0 < f t) : 0 < ∫ t : ℝ, f t := by
  refine (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (hpos t).le) hf).mpr ?_
  have hsupp : Function.support f = Set.univ := by
    ext t; simp [Function.mem_support, (hpos t).ne']
  rw [hsupp, Real.volume_univ]; simp

lemma gaussBeta0Step_pos {a σ εa : ℝ} (ha : 0 < a) (hεa : 0 < εa) :
    0 < gaussBeta0Step a σ εa := by
  rw [gaussBeta0Step_pair_eq hεa]
  have hpos_pt : ∀ t : ℝ,
      0 < (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) * stdGaussPdf1 t :=
    fun t => mul_pos (sub_pos.mpr (adamwScalarDir_strictMono hεa (by linarith))) (stdGaussPdf1_pos t)
  have hint : Integrable (fun t : ℝ =>
      (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) * stdGaussPdf1 t) volume := by
    have h1 := integrable_gaussBeta0Step (a := a) (σ := σ) hεa
    have h2 : Integrable (fun t : ℝ => adamwScalarDir εa (a - σ * t) * stdGaussPdf1 t) volume := by
      simpa [stdGaussPdf1, neg_sq, sub_eq_add_neg] using h1.comp_neg
    refine (h1.add h2).congr (ae_of_all _ fun t => ?_)
    have hodd : -adamwScalarDir εa (σ * t - a) = adamwScalarDir εa (a - σ * t) := by
      rw [← adamwScalarDir_odd]; congr 1; ring
    dsimp only [Pi.add_apply]
    rw [show σ * t + a = a + σ * t by ring, show a + -(σ * t) = a - σ * t by ring, ← hodd]; ring
  exact mul_pos (by norm_num) (integral_pos_of_all_pos hint hpos_pt)

lemma gaussBeta0Step_strictMono {σ εa : ℝ} (hεa : 0 < εa) :
    StrictMono (fun a : ℝ => gaussBeta0Step a σ εa) := fun a1 a2 hlt => by
  unfold gaussBeta0Step
  have h1 := integrable_gaussBeta0Step (a := a1) (σ := σ) hεa
  have h2 := integrable_gaussBeta0Step (a := a2) (σ := σ) hεa
  have hpos := integral_pos_of_all_pos
    (f := fun t : ℝ => (adamwScalarDir εa (a2 + σ * t) - adamwScalarDir εa (a1 + σ * t)) * stdGaussPdf1 t)
    ((h2.sub h1).congr (ae_of_all _ fun t => by dsimp only [Pi.sub_apply]; ring))
    (fun t => mul_pos (sub_pos.mpr (adamwScalarDir_strictMono hεa (by linarith))) (stdGaussPdf1_pos t))
  have hsub_eq : ∫ t : ℝ, (adamwScalarDir εa (a2 + σ * t) - adamwScalarDir εa (a1 + σ * t)) *
      stdGaussPdf1 t =
      (∫ t : ℝ, adamwScalarDir εa (a2 + σ * t) * stdGaussPdf1 t) -
      ∫ t : ℝ, adamwScalarDir εa (a1 + σ * t) * stdGaussPdf1 t := by
    rw [← integral_sub h2 h1]; congr 1; funext t; ring
  linarith

lemma abs_gaussBeta0Step_lt_one {a σ εa : ℝ} (hεa : 0 < εa) :
    |gaussBeta0Step a σ εa| < 1 := by
  unfold gaussBeta0Step
  calc |∫ t : ℝ, adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t|
      ≤ ∫ t : ℝ, |adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t| := abs_integral_le_integral_abs
    _ < ∫ t : ℝ, stdGaussPdf1 t := by
        have h1 : Integrable (fun t : ℝ => |adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t|) volume :=
          (integrable_gaussBeta0Step hεa).abs
        have hpos := integral_pos_of_all_pos
          (f := fun t : ℝ => stdGaussPdf1 t - |adamwScalarDir εa (a + σ * t) * stdGaussPdf1 t|)
          (integrable_stdGaussPdf1.sub h1)
          (fun t => by
            dsimp only
            rw [abs_mul, abs_of_pos (stdGaussPdf1_pos t)]
            nlinarith [abs_adamwScalarDir_lt_one hεa (a + σ * t), stdGaussPdf1_pos t])
        rw [integral_sub integrable_stdGaussPdf1 h1] at hpos
        linarith
    _ = 1 := integral_stdGaussPdf1

/-- **Elementary Exact `O(a / σ)` Effective-LR Noise Damping for `β₁ = β₂ = 0` Gaussian `AdamW`**:
For ALL `εa > 0`, `0 ≤ a ≤ εa`, and `σ > 0`,
`gaussBeta0Step a σ εa ≤ (8 / √(2π)) * (a / σ)`! -/
theorem gaussBeta0Step_le_div_sigma {a σ εa : ℝ} (hεa : 0 < εa) (ha0 : 0 ≤ a) (haε : a ≤ εa)
    (hσ : 0 < σ) :
    gaussBeta0Step a σ εa ≤ 8 / Real.sqrt (2 * Real.pi) * (a / σ) := by
  rw [gaussBeta0Step_pair_eq hεa]
  set F : ℝ → ℝ := fun t =>
    (adamwScalarDir εa (σ * t + a) - adamwScalarDir εa (σ * t - a)) * stdGaussPdf1 t
  have hF_int : Integrable F volume := by
    have h1 := integrable_gaussBeta0Step (a := a) (σ := σ) hεa
    have h2 : Integrable (fun t : ℝ => adamwScalarDir εa (a - σ * t) * stdGaussPdf1 t) volume := by
      simpa [stdGaussPdf1, neg_sq, sub_eq_add_neg] using h1.comp_neg
    refine (h1.add h2).congr (ae_of_all _ fun t => ?_)
    have hodd : -adamwScalarDir εa (σ * t - a) = adamwScalarDir εa (a - σ * t) := by
      rw [← adamwScalarDir_odd]; congr 1; ring
    dsimp only [F, Pi.add_apply]
    rw [show σ * t + a = a + σ * t by ring, show a + -(σ * t) = a - σ * t by ring, ← hodd]; ring
  set c := 2 * εa / σ
  have hc_pos : 0 < c := by positivity
  have hpdf_le : ∀ t : ℝ, stdGaussPdf1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := fun t => by
    unfold stdGaussPdf1
    have h1 : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))]
  -- Middle piece `[-c, c]`.
  have hmid : ∫ t in Set.Icc (-c) c, F t ≤ 8 / Real.sqrt (2 * Real.pi) * (a / σ) := by
    have hle : ∀ t ∈ Set.Icc (-c) c, F t ≤ (2 * a / εa) * (Real.sqrt (2 * Real.pi))⁻¹ := fun t _ => by
      have hd := adamwScalarDir_sub_le_lip hεa (u := σ * t + a) (v := σ * t - a) (by linarith)
      rw [show (σ * t + a) - (σ * t - a) = 2 * a by ring] at hd
      exact mul_le_mul hd (hpdf_le t) (stdGaussPdf1_pos t).le (by positivity)
    calc ∫ t in Set.Icc (-c) c, F t
        ≤ ∫ _t in Set.Icc (-c) c, (2 * a / εa) * (Real.sqrt (2 * Real.pi))⁻¹ :=
          setIntegral_mono_on hF_int.integrableOn
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hle
      _ = (2 * c) * ((2 * a / εa) * (Real.sqrt (2 * Real.pi))⁻¹) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]; ring
      _ = 8 / Real.sqrt (2 * Real.pi) * (a / σ) := by
          dsimp only [c]; field_simp [hεa.ne', hσ.ne']; ring
  -- Right tail `(c, ∞)`.
  have htail_val : ∫ t in Set.Ioi c, (t ^ 2)⁻¹ = 1 / c := by
    have hderiv : ∀ t ∈ Set.Ici c, HasDerivAt (fun x : ℝ => -x⁻¹) (t ^ 2)⁻¹ t := fun t ht => by
      have ht_pos : 0 < t := lt_of_lt_of_le hc_pos ht
      simpa using (hasDerivAt_inv ht_pos.ne').neg
    have hlim : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).neg
    have hint : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi c) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi c) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hc_pos
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have ht_pos : 0 < t := lt_trans hc_pos ht
      rw [Real.rpow_neg ht_pos.le, Real.rpow_two]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
    simpa [one_div] using h
  have hright : ∫ t in Set.Ioi c, F t ≤ 4 / Real.sqrt (2 * Real.pi) * (a / σ) := by
    set K := (8 * a * εa / σ ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹
    have hK_nn : 0 ≤ K := by positivity
    have hle : ∀ t ∈ Set.Ioi c, F t ≤ K * (t ^ 2)⁻¹ := fun t ht => by
      have ht_gt : c < t := ht
      have hy : 2 * εa ≤ |σ * t| := by
        rw [abs_of_pos (mul_pos hσ (lt_trans hc_pos ht_gt))]
        have := (div_lt_iff₀ hσ).mp ht_gt; linarith
      have hd := adamwScalarDir_diff_tail_le hεa ha0 haε hy
      calc F t ≤ (8 * a * εa / (σ * t) ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ :=
            mul_le_mul hd (hpdf_le t) (stdGaussPdf1_pos t).le (by positivity)
        _ = K * (t ^ 2)⁻¹ := by dsimp only [K]; field_simp [hσ.ne']
    have hint_rhs : IntegrableOn (fun t : ℝ => K * (t ^ 2)⁻¹) (Set.Ioi c) volume := by
      have h1 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi c) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hc_pos
      exact (h1.congr_fun (fun t ht => by
        rw [Real.rpow_neg (lt_trans hc_pos ht).le, Real.rpow_two]) measurableSet_Ioi).const_mul K
    calc ∫ t in Set.Ioi c, F t
        ≤ ∫ t in Set.Ioi c, K * (t ^ 2)⁻¹ :=
          setIntegral_mono_on hF_int.integrableOn hint_rhs measurableSet_Ioi hle
      _ = K * (1 / c) := by rw [integral_const_mul, htail_val]
      _ = 4 / Real.sqrt (2 * Real.pi) * (a / σ) := by
          dsimp only [K, c]; field_simp [hεa.ne', hσ.ne']; ring
  -- Left tail `(-∞, -c)` equals right tail by evenness of `F`.
  have hF_even : ∀ t : ℝ, F (-t) = F t := fun t => by
    dsimp only [F]
    have h1 : adamwScalarDir εa (σ * -t + a) = -adamwScalarDir εa (σ * t - a) := by
      rw [show σ * -t + a = -(σ * t - a) by ring, adamwScalarDir_odd]
    have h2 : adamwScalarDir εa (σ * -t - a) = -adamwScalarDir εa (σ * t + a) := by
      rw [show σ * -t - a = -(σ * t + a) by ring, adamwScalarDir_odd]
    have hp : stdGaussPdf1 (-t) = stdGaussPdf1 t := by simp [stdGaussPdf1, neg_sq]
    rw [h1, h2, hp]; ring
  have hleft : ∫ t in Set.Iio (-c), F t = ∫ t in Set.Ioi c, F t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Set.Ioi c).indicator F) volume]
    congr 1; funext t
    by_cases ht : t < -c
    · have h1 : t ∈ Set.Iio (-c) := ht
      have h2 : -t ∈ Set.Ioi c := show c < -t by linarith
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hF_even]
    · have h1 : t ∉ Set.Iio (-c) := ht
      have h2 : -t ∉ Set.Ioi c := fun hc' => ht (by linarith [show c < -t from hc'])
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hsplit : ∫ t : ℝ, F t =
      (∫ t in Set.Iio (-c), F t) + (∫ t in Set.Icc (-c) c, F t) + (∫ t in Set.Ioi c, F t) := by
    have huniv : (Set.univ : Set ℝ) = (Set.Iio (-c) ∪ Set.Icc (-c) c) ∪ Set.Ioi c := by
      ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
      by_cases h1 : t < -c
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : t ≤ c
        · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
        · exact Or.inr (by linarith)
    have hd1 : Disjoint (Set.Iio (-c)) (Set.Icc (-c) c) :=
      Set.disjoint_left.mpr fun t h1 h2 => by
        have : t < -c := h1; linarith [h2.1]
    have hd2 : Disjoint (Set.Iio (-c) ∪ Set.Icc (-c) c) (Set.Ioi c) :=
      Set.disjoint_left.mpr fun t h1 h2 => by
        have : c < t := h2
        rcases h1 with h1 | h1
        · have : t < -c := h1; linarith
        · linarith [h1.2]
    rw [← setIntegral_univ, huniv,
      setIntegral_union hd2 measurableSet_Ioi hF_int.integrableOn hF_int.integrableOn,
      setIntegral_union hd1 measurableSet_Icc hF_int.integrableOn hF_int.integrableOn]
  have hsum_eq :
      4 / Real.sqrt (2 * Real.pi) * (a / σ) +
      8 / Real.sqrt (2 * Real.pi) * (a / σ) +
      4 / Real.sqrt (2 * Real.pi) * (a / σ) =
      2 * (8 / Real.sqrt (2 * Real.pi) * (a / σ)) := by ring
  linarith [hsplit, hleft, hmid, hright, hsum_eq]

/-- Stationary `β₁ = β₂ → 1⁻` Gaussian `AdamW` step `a / (√(a² + σ²) + εa)`. -/
noncomputable def gaussBetaInfStep (a σ εa : ℝ) : ℝ :=
  a / (Real.sqrt (a ^ 2 + σ ^ 2) + εa)

/-- Exact high-noise GD limit: `σ * gaussBetaInfStep a σ εa → a` as `σ → +∞` (`η_eff = η / σ`). -/
theorem tendsto_sigma_mul_gaussBetaInfStep (a εa : ℝ) :
    Tendsto (fun σ : ℝ => σ * gaussBetaInfStep a σ εa) atTop (𝓝 a) := by
  have hden : Tendsto (fun σ : ℝ => Real.sqrt (a ^ 2 / σ ^ 2 + 1) + εa / σ) atTop (𝓝 1) := by
    have h1 : Tendsto (fun σ : ℝ => a ^ 2 / σ ^ 2 + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := a ^ 2)).div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0) : Tendsto (fun σ : ℝ => σ ^ 2) atTop atTop)).add
        tendsto_const_nhds
    have h2 : Tendsto (fun σ : ℝ => εa / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa [Real.sqrt_one] using (Real.continuous_sqrt.continuousAt.tendsto.comp h1).add h2
  have hq : Tendsto (fun σ : ℝ => a / (Real.sqrt (a ^ 2 / σ ^ 2 + 1) + εa / σ)) atTop (𝓝 a) := by
    simpa [div_one] using tendsto_const_nhds.div hden one_ne_zero
  refine hq.congr' (eventually_atTop.mpr ⟨max 1 (2 * |εa| + 1), fun σ hσ => ?_⟩)
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hσ)
  unfold gaussBetaInfStep
  have hsq : Real.sqrt (a ^ 2 + σ ^ 2) = σ * Real.sqrt (a ^ 2 / σ ^ 2 + 1) := by
    have h1 : a ^ 2 + σ ^ 2 = σ ^ 2 * (a ^ 2 / σ ^ 2 + 1) := by field_simp [hσ_pos.ne']
    rw [h1, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ_pos.le]
  dsimp only; rw [hsq]
  have hden_pos : 0 < σ * Real.sqrt (a ^ 2 / σ ^ 2 + 1) + εa := by
    have h1 : 1 ≤ Real.sqrt (a ^ 2 / σ ^ 2 + 1) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ a ^ 2 / σ ^ 2 + 1 by linarith [div_nonneg (sq_nonneg a) (sq_nonneg σ)])
    have h2 : 2 * |εa| + 1 ≤ σ := le_trans (le_max_right _ _) hσ
    nlinarith [neg_abs_le εa]
  field_simp [hσ_pos.ne', hden_pos.ne']

/-- Existence & uniqueness of the `β₁ = β₂ → 1⁻` Gaussian `AdamW` equilibrium `w_*(σ) ∈ (0, w*)`
for `L(w) = ½ (w - w*)²` (`w* > 0, lam > 0, εa > 0, σ ≥ 0`). -/
theorem gaussBetaInf_eq_exists_unique {wStar lam εa σ : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (_hσ : 0 ≤ σ) :
    ∃! w : ℝ, w ∈ Set.Ioo 0 wStar ∧ lam * w = gaussBetaInfStep (wStar - w) σ εa := by
  let h : ℝ → ℝ := fun w => lam * w - gaussBetaInfStep (wStar - w) σ εa
  have hcont : Continuous h :=
    (continuous_const.mul continuous_id).sub
      (Continuous.div (continuous_const.sub continuous_id)
        ((Real.continuous_sqrt.comp (((continuous_const.sub continuous_id).pow 2).add continuous_const)).add
          continuous_const)
        (fun w => by linarith [Real.sqrt_nonneg ((wStar - w) ^ 2 + σ ^ 2)]))
  have h0 : h 0 < 0 := by
    simp only [h, mul_zero, zero_sub, sub_zero, gaussBetaInfStep]
    exact neg_lt_zero.mpr (div_pos hwS (by linarith [Real.sqrt_nonneg (wStar ^ 2 + σ ^ 2)]))
  have h1 : 0 < h wStar := by
    simp only [h, sub_self, gaussBetaInfStep, zero_div, sub_zero]
    exact mul_pos hlam hwS
  have hstrict : StrictMono h := fun u v huv => by
    have ha_gt : wStar - v < wStar - u := by linarith
    have hf_lt : gaussBetaInfStep (wStar - v) σ εa ≤ gaussBetaInfStep (wStar - u) σ εa := by
      unfold gaussBetaInfStep
      by_cases hu : 0 ≤ wStar - u
      · by_cases hv : 0 ≤ wStar - v
        · have hdu : 0 < Real.sqrt ((wStar - u) ^ 2 + σ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - u) ^ 2 + σ ^ 2)]
          have hdv : 0 < Real.sqrt ((wStar - v) ^ 2 + σ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - v) ^ 2 + σ ^ 2)]
          rw [div_le_div_iff₀ hdv hdu]
          set su := Real.sqrt ((wStar - u) ^ 2 + σ ^ 2)
          set sv := Real.sqrt ((wStar - v) ^ 2 + σ ^ 2)
          have hdiff : (wStar - u) * sv - (wStar - v) * su ≥ 0 := by
            have hsq : ((wStar - v) * su) ^ 2 ≤ ((wStar - u) * sv) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              have hdif : 0 ≤ (wStar - u) ^ 2 - (wStar - v) ^ 2 := by
                nlinarith [mul_nonneg hv (sub_nonneg.mpr ha_gt.le)]
              nlinarith [mul_nonneg (sq_nonneg σ) hdif]
            have := le_of_sq_le_sq hsq (mul_nonneg hu (Real.sqrt_nonneg _))
            linarith
          nlinarith
        · have hl : (wStar - v) / (Real.sqrt ((wStar - v) ^ 2 + σ ^ 2) + εa) < 0 :=
            div_neg_of_neg_of_pos (lt_of_not_ge hv) (by linarith [Real.sqrt_nonneg ((wStar - v) ^ 2 + σ ^ 2)])
          have hr : 0 ≤ (wStar - u) / (Real.sqrt ((wStar - u) ^ 2 + σ ^ 2) + εa) :=
            div_nonneg hu (by linarith [Real.sqrt_nonneg ((wStar - u) ^ 2 + σ ^ 2)])
          linarith
      · have hdu : 0 < Real.sqrt ((wStar - u) ^ 2 + σ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - u) ^ 2 + σ ^ 2)]
        have hdv : 0 < Real.sqrt ((wStar - v) ^ 2 + σ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - v) ^ 2 + σ ^ 2)]
        rw [div_le_div_iff₀ hdv hdu]
        set su := Real.sqrt ((wStar - u) ^ 2 + σ ^ 2)
        set sv := Real.sqrt ((wStar - v) ^ 2 + σ ^ 2)
        have hsq : ((-(wStar - u)) * sv) ^ 2 ≤ ((-(wStar - v)) * su) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hdif : 0 ≤ (-(wStar - v)) ^ 2 - (-(wStar - u)) ^ 2 := by
            have hu_neg : 0 ≤ -(wStar - u) := by linarith
            nlinarith [mul_nonneg hu_neg (show 0 ≤ (-(wStar - v)) - (-(wStar - u)) by linarith)]
          nlinarith [mul_nonneg (sq_nonneg σ) hdif]
        have hle' : (-(wStar - u)) * sv ≤ (-(wStar - v)) * su :=
          le_of_sq_le_sq hsq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        nlinarith
    dsimp only [h]; nlinarith
  have hmem : (0 : ℝ) ∈ Set.Icc (h 0) (h wStar) := ⟨h0.le, h1.le⟩
  obtain ⟨w, hw_icc, hw_eq⟩ := intermediate_value_Icc hwS.le hcont.continuousOn hmem
  have hw_pos : 0 < w := lt_of_le_of_ne hw_icc.1 fun he => by subst he; linarith
  have hw_lt : w < wStar := lt_of_le_of_ne hw_icc.2 fun he => by subst he; linarith
  refine ⟨w, ⟨⟨hw_pos, hw_lt⟩, sub_eq_zero.mp hw_eq⟩, fun w' hw' => ?_⟩
  have heq : h w' = h w := by
    have h1 : h w' = 0 := sub_eq_zero.mpr hw'.2
    rw [h1, hw_eq]
  exact hstrict.injective heq

/-- Stronger Gaussian noise `σ₂ > σ₁ ≥ 0` strictly shrinks the `β → 1⁻` `AdamW` equilibrium
toward `0` (noise amplifies decoupled weight decay). -/
theorem gaussBetaInf_eq_strictAnti_in_sigma {wStar lam εa σ₁ σ₂ w₁ w₂ : ℝ}
    (hlam : 0 < lam) (hεa : 0 < εa) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂)
    (hw₁ : w₁ ∈ Set.Ioo 0 wStar) (hw₂ : w₂ ∈ Set.Ioo 0 wStar)
    (heq₁ : lam * w₁ = gaussBetaInfStep (wStar - w₁) σ₁ εa)
    (heq₂ : lam * w₂ = gaussBetaInfStep (wStar - w₂) σ₂ εa) :
    w₂ < w₁ := by
  by_contra h
  push_neg at h
  have ha1 : 0 < wStar - w₁ := sub_pos.mpr hw₁.2
  have ha2 : 0 < wStar - w₂ := sub_pos.mpr hw₂.2
  have hstep_lt : gaussBetaInfStep (wStar - w₂) σ₂ εa < gaussBetaInfStep (wStar - w₁) σ₁ εa := by
    unfold gaussBetaInfStep
    have hd1 : 0 < Real.sqrt ((wStar - w₁) ^ 2 + σ₁ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - w₁) ^ 2 + σ₁ ^ 2)]
    have hd2 : 0 < Real.sqrt ((wStar - w₂) ^ 2 + σ₂ ^ 2) + εa := by linarith [Real.sqrt_nonneg ((wStar - w₂) ^ 2 + σ₂ ^ 2)]
    rw [div_lt_div_iff₀ hd2 hd1]
    set s1 := Real.sqrt ((wStar - w₁) ^ 2 + σ₁ ^ 2)
    set s2 := Real.sqrt ((wStar - w₂) ^ 2 + σ₂ ^ 2)
    have hsq : ((wStar - w₂) * s1) ^ 2 < ((wStar - w₁) * s2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hterm1 : 0 ≤ ((wStar - w₁) ^ 2 - (wStar - w₂) ^ 2) * σ₂ ^ 2 :=
        mul_nonneg (by nlinarith [mul_nonneg ha2.le (sub_nonneg.mpr (show wStar - w₂ ≤ wStar - w₁ by linarith))]) (sq_nonneg σ₂)
      have hterm2 : 0 < (wStar - w₂) ^ 2 * (σ₂ ^ 2 - σ₁ ^ 2) :=
        mul_pos (sq_pos_of_pos ha2) (by nlinarith)
      have hident : (wStar - w₁) ^ 2 * ((wStar - w₂) ^ 2 + σ₂ ^ 2) -
          (wStar - w₂) ^ 2 * ((wStar - w₁) ^ 2 + σ₁ ^ 2) =
          ((wStar - w₁) ^ 2 - (wStar - w₂) ^ 2) * σ₂ ^ 2 +
          (wStar - w₂) ^ 2 * (σ₂ ^ 2 - σ₁ ^ 2) := by ring
      linarith
    have hs_lt : (wStar - w₂) * s1 < (wStar - w₁) * s2 := by
      nlinarith [mul_nonneg ha1.le (Real.sqrt_nonneg ((wStar - w₂) ^ 2 + σ₂ ^ 2)),
        mul_nonneg ha2.le (Real.sqrt_nonneg ((wStar - w₁) ^ 2 + σ₁ ^ 2))]
    nlinarith
  nlinarith

/-- Two-sided `Θ(w* / (lam * σ))` equilibrium sandwich for ALL `σ ≥ 0`. -/
theorem gaussBetaInf_eq_sandwich {wStar lam εa σ w : ℝ}
    (hwS : 0 < wStar) (hlam : 0 < lam) (hεa : 0 < εa) (hσ : 0 ≤ σ)
    (hw : w ∈ Set.Ioo 0 wStar)
    (heq : lam * w = gaussBetaInfStep (wStar - w) σ εa) :
    wStar / (1 + lam * (wStar + σ + εa)) ≤ w ∧ w ≤ wStar / (1 + lam * (σ + εa)) := by
  set s := Real.sqrt ((wStar - w) ^ 2 + σ ^ 2)
  have ha_pos : 0 < wStar - w := sub_pos.mpr hw.2
  have hs_lo : σ ≤ s := by
    calc σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ).symm
      _ ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (wStar - w)])
  have hs_hi : s ≤ wStar + σ := by
    have h1 : (wStar - w) ^ 2 + σ ^ 2 ≤ (wStar + σ) ^ 2 := by nlinarith [hw.1, hw.2]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by linarith)] at h2
  have hden : 0 < s + εa := by linarith
  have hmul : lam * w * (s + εa) = wStar - w := by
    unfold gaussBetaInfStep at heq
    exact (eq_div_iff hden.ne').mp heq
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hlam.le hw.1.le]
  · rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hlam.le hw.1.le]

/-! ### 4. Two-Timescale `β → 1⁻` Tracking vs. Fixed-Step Freezing -/

/-- Exact finite-`t` gradient-tracking bound for Kingma–Ba bias-corrected `m̂`:
if `|g (s + 1) - g s| ≤ δ` for all `s < t`, then `|m̂_{t+1} - g t| ≤ (β / (1 - β)) * δ`
for ALL `0 ≤ β < 1` and ALL `t : ℕ` (so `β = 1 - η / c` with `δ = Lg * η * κ` tracks with
`O(c Lg κ)` error!). -/
theorem bcAdamW_beta_window_tracking {β δ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ : 0 ≤ δ)
    (g : ℕ → ℝ) (t : ℕ)
    (hlip : ∀ s < t, |g (s + 1) - g s| ≤ δ) :
    |emaM β g (t + 1) / (1 - β ^ (t + 1)) - g t| ≤ β / (1 - β) * δ := by
  have h1β : 0 < 1 - β := by linarith
  induction t with
  | zero =>
    simp only [emaM, pow_one, mul_zero, zero_add]
    rw [mul_div_cancel_left₀ _ h1β.ne', sub_self, abs_zero]
    positivity
  | succ n ih =>
    have hprev := ih (fun s hs => hlip s (by omega))
    have hdn : 0 < 1 - β ^ (n + 1) := one_sub_pow_succ_pos hβ0 hβ1 n
    have hdn1 : 0 < 1 - β ^ (n + 2) := one_sub_pow_succ_pos hβ0 hβ1 (n + 1)
    set γ := bcGamma β (n + 1)
    have hγ := bcGamma_bounds hβ0 hβ1 (n + 1)
    have hrec : emaM β g (n + 2) / (1 - β ^ (n + 2)) - g (n + 1) =
        γ * (emaM β g (n + 1) / (1 - β ^ (n + 1)) - g n) +
        γ * (g n - g (n + 1)) := by
      have hstep : emaM β g (n + 2) = β * emaM β g (n + 1) + (1 - β) * g (n + 1) := rfl
      have h1γ : 1 - γ = (1 - β) / (1 - β ^ (n + 2)) := by
        dsimp only [γ, bcGamma]; field_simp [hdn1.ne']; rw [pow_succ]; ring
      rw [hstep]
      have hlin : (β * emaM β g (n + 1) + (1 - β) * g (n + 1)) / (1 - β ^ (n + 2)) =
          γ * (emaM β g (n + 1) / (1 - β ^ (n + 1))) + (1 - γ) * g (n + 1) := by
        rw [h1γ]; dsimp only [γ, bcGamma]; field_simp [hdn.ne', hdn1.ne']
      rw [hlin]; ring
    rw [hrec]
    have hgn : |g n - g (n + 1)| ≤ δ := by
      rw [abs_sub_comm]; exact hlip n (Nat.lt_succ_self n)
    calc |γ * (emaM β g (n + 1) / (1 - β ^ (n + 1)) - g n) + γ * (g n - g (n + 1))|
        ≤ |γ * (emaM β g (n + 1) / (1 - β ^ (n + 1)) - g n)| + |γ * (g n - g (n + 1))| :=
          abs_add_le _ _
      _ = γ * (|emaM β g (n + 1) / (1 - β ^ (n + 1)) - g n| + |g n - g (n + 1)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hγ.1]; ring
      _ ≤ β * (β / (1 - β) * δ + δ) :=
          mul_le_mul hγ.2 (add_le_add hprev hgn) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hβ0
      _ = β / (1 - β) * δ := by field_simp [h1β.ne']; ring

/-- **Fixed-Step `β → 1⁻` Freezing Separation**:
For `g₀ = 1, g₁ = 0`, at fixed step count `t = 2`, bias-corrected `m̂₂(β) = β / (1 + β) → 1/2 ≠ 0`
as `β → 1⁻` (proving `β → 1⁻` without the scaling `1 - β = η / c` freezes `m̂` at `g₀`!). -/
theorem bcAdamW_fixed_step_beta_to_one_freeze :
    let g : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    (∀ β ∈ Set.Ico (0 : ℝ) 1, emaM β g 2 / (1 - β ^ 2) = β / (1 + β)) ∧
    Tendsto (fun β : ℝ => emaM β g 2 / (1 - β ^ 2)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  intro g
  have hform : ∀ β : ℝ, β ∈ Set.Ico (0 : ℝ) 1 → emaM β g 2 / (1 - β ^ 2) = β / (1 + β) :=
    fun β hβ => by
      have h1 : 1 - β ≠ 0 := by linarith [hβ.2]
      have h2 : 1 + β ≠ 0 := by linarith [hβ.1]
      simp only [emaM, g, ↓reduceIte, Nat.one_ne_zero]
      rw [show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
      field_simp [h1, h2]; ring
  refine ⟨hform, ?_⟩
  have hlim : Tendsto (fun β : ℝ => β / (1 + β)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun β : ℝ => β / (1 + β)) 1 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (Filter.Eventually.mono
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin)
    fun β hβ => (hform β ⟨hβ.1.le, hβ.2⟩).symm)

/-! ### 5. Concrete Witness (`o66_gaussian_unbounded_adamw_witness`) -/

/-- Bundles all 5 `O66` phenomena at concrete rational parameters:
1. Equal-`β = 9/10` unconditional `(-1, 1)` invariance for ALL unbounded noise vectors.
2. Unequal `(1/10, 99/100)` **strictly positive `stdGaussMeasure 2` escape probability** (`σ = 1`).
3. `M = 4, d = 1, T = 2` Gaussian tail bound `≤ 4 e^{-8}`.
4. `β = 0` damping at `a = 1/10, σ = 10, εa = 1`: `0 < gaussBeta0Step ≤ 8 / √(2π) * (1/100)`.
5. `β → 1⁻` equilibrium at `w* = 1, lam = 1, εa = 1, σ = 10`: `1/13 ≤ w_* ≤ 1/12 < w_*(0)`. -/
theorem o66_gaussian_unbounded_adamw_witness :
    (∀ (gSt : ℕ → (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ) (ω : Fin 5 → ℝ) (t : ℕ), t ≤ 5 →
      |(bcAdamWStochTraj (9 / 10) (9 / 10) 1 1 (1 / 100) gSt (fun _ => 1 / 2) ω t).w 0| < 1) ∧
    (0 < (stdGaussMeasure 2).real {z : Fin 2 → ℝ |
      1 < |(bcAdamWStochTraj (d := 1) (1 / 10) (99 / 100) 1 1 (1 / 100)
        (fun _ _ (x : ℝ) _ => (1 : ℝ) * x) (fun _ => 1 / 2) z 2).w 0|}) ∧
    ((stdGaussMeasure 2).real {z : Fin 2 → ℝ | ∃ j : Fin 2, 4 < |z j|} ≤ 4 * Real.exp (-8)) ∧
    (0 < gaussBeta0Step (1 / 10) 10 1 ∧
      gaussBeta0Step (1 / 10) 10 1 ≤ 8 / Real.sqrt (2 * Real.pi) * (1 / 100)) ∧
    (∃ w10 w0 : ℝ,
      w10 ∈ Set.Ioo (0 : ℝ) 1 ∧ w0 ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 * w10 = gaussBetaInfStep (1 - w10) 10 1 ∧
      1 * w0 = gaussBetaInfStep (1 - w0) 0 1 ∧
      (1 / 13 : ℝ) ≤ w10 ∧ w10 ≤ (1 / 12 : ℝ) ∧ w10 < w0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro gSt ω t ht
    have h := bcAdamW_equal_beta_unbounded_barrier_invariant (d := 1) (T := 5)
      (β := 9 / 10) (η := 1) (lam := 1) (εa := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      gSt (fun _ => by norm_num) ω t ht 0
    norm_num at h ⊢; exact h
  · exact bcAdamW_unequal_beta_gauss_escape_pos_prob zero_lt_one
  · have h := stdGaussMeasure_any_abs_gt_le (k := 2) (M := 4) (by norm_num)
    simpa [show (-(4 : ℝ) ^ 2 / 2 : ℝ) = -8 by norm_num, show (2 * (2 : ℝ) : ℝ) = 4 by norm_num] using h
  · refine ⟨gaussBeta0Step_pos (by norm_num) (by norm_num), ?_⟩
    have h := gaussBeta0Step_le_div_sigma (a := 1 / 10) (σ := 10) (εa := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1 / 10 : ℝ) / 10 = 1 / 100 := by norm_num
    rwa [heq] at h
  · obtain ⟨w10, ⟨hw10_mem, hw10_eq⟩, _⟩ :=
      gaussBetaInf_eq_exists_unique (wStar := 1) (lam := 1) (εa := 1) (σ := 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨w0, ⟨hw0_mem, hw0_eq⟩, _⟩ :=
      gaussBetaInf_eq_exists_unique (wStar := 1) (lam := 1) (εa := 1) (σ := 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hs := gaussBetaInf_eq_sandwich (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hw10_mem hw10_eq
    have hlt := gaussBetaInf_eq_strictAnti_in_sigma (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hw0_mem hw10_mem hw0_eq hw10_eq
    exact ⟨w10, w0, hw10_mem, hw0_mem, hw10_eq, hw0_eq,
      by norm_num at hs; exact hs.1, by norm_num at hs; exact hs.2, hlt⟩

end TheoryLab.NNSubRiemannian.O66GaussUnboundedAdamW
