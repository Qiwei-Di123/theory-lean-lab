import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TheoryLab.NNSubRiemannian.D01LongTimeDynamics

/-!
# D08 (`D01 × D04 × M04 × D05` | Deepens `D-1`, `D-3`, `D-5`):
# Multi-Mode Depth-`L` Power-Law Staircase Hierarchy & Spectral-Bias Optimal Early Stopping

Addresses deep-network saddle-escape ordering and Rahaman et al. (2019) spectral-bias /
U-shaped early-stopping generalization tradeoffs:

1. **Multi-Mode Depth-`L ≥ 3` Power-Law Staircase Hierarchy (`multimode_depthGe3_powerlaw_staircase`)**:
   Reuses `D01.depthGe3_powerlaw_escape_bounds` across arbitrary finite rank `r` orthogonal modes
   with singular-value targets `σ : Fin r → ℝ` (`σ_k > 0`) and uniform small initialization `ε > 0`.
   For `α := 1 - 2 / L = (L - 2) / L > 0`, each mode's `y_k(0) = ε → y_k(T_k) = σ_k / 2` plateau
   time satisfies the exact two-sided power-law bound `T_lo(k) < T_k < T_hi(k)` with scaling
   `Θ(ε^{-(L-2)/L} / σ_k)` (note the exact exponent `(L - 2) / L`, correcting informal `L - 2`).
   Whenever `σ_i > 4 * σ_j` and `ε^{-α} ≥ 2 * (σ_j / 2)^{-α}`, the plateau windows are **strictly
   non-overlapping**: `T_hi(i) < T_lo(j)` (mode `i` reaches 50% strictly before mode `j` does, and
   under the strict gap `σ_k > 4 σ_{k+1}` along a chain all `r` modes emerge in strict sequence!).

2. **Spectral Bias & Exact U-Shaped Early-Stopping Tradeoff (`spectralRisk_*`)**:
   On an arbitrary finite eigenbasis `ι` with curvatures `lam : ι → ℝ` (`lam_k > 0`), signal
   energies `cSq : ι → ℝ` (`cSq_k ≥ 0`), and isotropic label-noise variance `σSq : ℝ`, analyze
   the exact continuous-time gradient-flow excess population risk:
     `R(t) = ∑_k (cSq_k e^{-2 lam_k t} + σSq (1 - e^{-lam_k t})²)`.
   - `spectralRisk_endpoints_and_halflife`: exact `R(0) = ∑ cSq`, exact `R(t) → |ι| σSq` as
     `t → +∞`, exact mode-wise half-life `t_{1/2}(k) = log 2 / lam_k` with strict spectral-bias
     ordering `lam_j < lam_i → t_{1/2}(i) < t_{1/2}(j)`.
   - `spectralRisk_deriv_and_ushape`: exact `C¹` derivative everywhere, strict initial descent
     `R'(0) = -2 ∑ lam_k cSq_k < 0`, exact first-order optimality condition
     `∑ (cSq_k + σSq) lam_k e^{-2 lam_k t} = σSq ∑ lam_k e^{-lam_k t}`, and guaranteed late-time
     overfitting reversal (`∃ T_over > 0, ∀ t ≥ T_over, R'(t) > 0`) whenever `σSq > 0`!
   - `spectralRisk_isotropic_global_opt`: for uniform spectrum `lam_k = l > 0, cSq_k = c > 0`,
     completing the square in `u = e^{-l t}` proves the UNIQUE global minimizer
     `t* = log((c + σSq) / σSq) / l > 0` with exact optimal risk
     `R(t*) = |ι| (c σSq / (c + σSq)) < min (|ι| c) (|ι| σSq)`!

3. **Concrete Quantitative Witnesses (`staircase_spectralBias_d08_witness`)**:
   - `L = 3, r = 2` (`σ = ![10, 2]`, `ε = 1/8`): exact strict power-law separation `T_hi(0) < T_lo(1)`;
   - `d = 2` isotropic spectral-bias U-shape (`l = 1, c = 2, σSq = 1`): `R(0) = 4`,
     `R(log 3) = 4/3 < min(4, 2) = 2`, `R(∞) = 2`, `R'(0) = -8 < 0`, `R'(log 4) > 0`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Multi-Mode Depth-`L ≥ 3` Power-Law Staircase Hierarchy (`D01 × D06`) -/

section PowerLawStaircase

/-- Lower bound constant for the depth-`L ≥ 3` balanced power-law escape time of mode `σ_k`. -/
noncomputable def powerLawTLow (L : ℕ) (σk ε : ℝ) : ℝ :=
  let α : ℝ := 1 - 2 / (L : ℝ)
  (ε ^ (-α) - (σk / 2) ^ (-α)) / (((L : ℝ) - 2) * σk)

/-- Upper bound constant `2 * powerLawTLow` for the depth-`L ≥ 3` escape time of mode `σ_k`. -/
noncomputable def powerLawTHigh (L : ℕ) (σk ε : ℝ) : ℝ :=
  2 * powerLawTLow L σk ε

/-- **D08 Theorem 1 (Multi-Mode Depth-`L ≥ 3` Power-Law Staircase Hierarchy)**:
For arbitrary finite rank `r` and depth `L ≥ 3` (`α = 1 - 2/L = (L-2)/L > 0`):
1. Each mode `k` satisfying the balanced `L`-layer ODE `ẏ_k = L y_k^{2 - 2/L} (σ_k - y_k)` from
   `y_k(0) = ε` to `y_k(T_k) = σ_k / 2` obeys the sharp two-sided power-law plateau sandwich
   `powerLawTLow L (σ k) ε < T k < powerLawTHigh L (σ k) ε` (directly via `D01`);
2. For ANY pair `(i, j)` with `σ i > 4 * σ j > 0` and small initialization
   `ε^{-α} ≥ 2 * (σ j / 2)^{-α}`, the escape windows are strictly non-overlapping:
   `powerLawTHigh L (σ i) ε < powerLawTLow L (σ j) ε`, forcing `T i < T j`! -/
theorem multimode_depthGe3_powerlaw_staircase {L r : ℕ} (hL : 3 ≤ L)
    {σ T : Fin r → ℝ} {ε : ℝ} {y : Fin r → ℝ → ℝ}
    (hε : 0 < ε) (hε_half : ∀ k, ε < σ k / 2) (hT : ∀ k, 0 < T k)
    (hcont : ∀ k, ContinuousOn (y k) (Set.Icc 0 (T k)))
    (hode : ∀ k, ∀ t ∈ Set.Ioo 0 (T k),
      HasDerivAt (y k) ((L : ℝ) * (y k t) ^ (2 - 2 / (L : ℝ)) * (σ k - y k t)) t)
    (hy_pos : ∀ k, ∀ t ∈ Set.Icc 0 (T k), 0 < y k t)
    (hy_lt : ∀ k, ∀ t ∈ Set.Ioo 0 (T k), y k t < σ k / 2)
    (hy0 : ∀ k, y k 0 = ε) (hyT : ∀ k, y k (T k) = σ k / 2) :
    (∀ k, powerLawTLow L (σ k) ε < T k ∧ T k < powerLawTHigh L (σ k) ε) ∧
    (∀ i j : Fin r, 4 * σ j < σ i →
      2 * (σ j / 2) ^ (-(1 - 2 / (L : ℝ))) ≤ ε ^ (-(1 - 2 / (L : ℝ))) →
      powerLawTHigh L (σ i) ε < powerLawTLow L (σ j) ε ∧ T i < T j) := by
  have hbounds : ∀ k, powerLawTLow L (σ k) ε < T k ∧ T k < powerLawTHigh L (σ k) ε := fun k =>
    depthGe3_powerlaw_escape_bounds hL hε (hε_half k) (hT k)
      (hcont k) (hode k) (hy_pos k) (hy_lt k) (hy0 k) (hyT k)
  refine ⟨hbounds, fun i j hgap hsmall => ?_⟩
  set α : ℝ := 1 - 2 / (L : ℝ)
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLm2_pos : 0 < (L : ℝ) - 2 := by linarith
  have hσj_pos : 0 < σ j := by linarith [hε_half j]
  have hσi_pos : 0 < σ i := by linarith
  have hpow_i_pos : 0 < (σ i / 2) ^ (-α) := Real.rpow_pos_of_pos (by linarith) (-α)
  have hpow_ε_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  have hhi_le : powerLawTHigh L (σ i) ε ≤ 2 * ε ^ (-α) / (((L : ℝ) - 2) * σ i) := by
    unfold powerLawTHigh powerLawTLow
    have hden_pos : 0 < ((L : ℝ) - 2) * σ i := mul_pos hLm2_pos hσi_pos
    have : 2 * ((ε ^ (-α) - (σ i / 2) ^ (-α)) / (((L : ℝ) - 2) * σ i)) =
        (2 * (ε ^ (-α) - (σ i / 2) ^ (-α))) / (((L : ℝ) - 2) * σ i) := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hlo_ge : (ε ^ (-α) / 2) / (((L : ℝ) - 2) * σ j) ≤ powerLawTLow L (σ j) ε := by
    unfold powerLawTLow
    have hden_pos : 0 < ((L : ℝ) - 2) * σ j := mul_pos hLm2_pos hσj_pos
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hstrict : 2 * ε ^ (-α) / (((L : ℝ) - 2) * σ i) <
      (ε ^ (-α) / 2) / (((L : ℝ) - 2) * σ j) := by
    have hdi : 0 < ((L : ℝ) - 2) * σ i := mul_pos hLm2_pos hσi_pos
    have hdj : 0 < ((L : ℝ) - 2) * σ j := mul_pos hLm2_pos hσj_pos
    rw [div_lt_div_iff₀ hdi hdj]
    nlinarith [mul_pos hpow_ε_pos hLm2_pos]
  have hsep : powerLawTHigh L (σ i) ε < powerLawTLow L (σ j) ε :=
    lt_of_le_of_lt hhi_le (lt_of_lt_of_le hstrict hlo_ge)
  exact ⟨hsep, lt_trans (hbounds i).2 (lt_trans hsep (hbounds j).1)⟩

/-- Pure algebraic gap separation lemma for `powerLawTHigh < powerLawTLow` (reusable witness tool). -/
lemma powerLaw_window_separation {L : ℕ} (hL : 3 ≤ L) {σi σj ε : ℝ}
    (hε : 0 < ε) (hσj : 0 < σj) (hgap : 4 * σj < σi)
    (hsmall : 2 * (σj / 2) ^ (-(1 - 2 / (L : ℝ))) ≤ ε ^ (-(1 - 2 / (L : ℝ)))) :
    powerLawTHigh L σi ε < powerLawTLow L σj ε := by
  set α : ℝ := 1 - 2 / (L : ℝ)
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLm2_pos : 0 < (L : ℝ) - 2 := by linarith
  have hσi : 0 < σi := by linarith
  have hpow_i_pos : 0 < (σi / 2) ^ (-α) := Real.rpow_pos_of_pos (by linarith) (-α)
  have hpow_ε_pos : 0 < ε ^ (-α) := Real.rpow_pos_of_pos hε (-α)
  have hhi_le : powerLawTHigh L σi ε ≤ 2 * ε ^ (-α) / (((L : ℝ) - 2) * σi) := by
    unfold powerLawTHigh powerLawTLow
    rw [show 2 * ((ε ^ (-α) - (σi / 2) ^ (-α)) / (((L : ℝ) - 2) * σi)) =
        (2 * (ε ^ (-α) - (σi / 2) ^ (-α))) / (((L : ℝ) - 2) * σi) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hLm2_pos hσi).le
  have hlo_ge : (ε ^ (-α) / 2) / (((L : ℝ) - 2) * σj) ≤ powerLawTLow L σj ε := by
    unfold powerLawTLow
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hLm2_pos hσj).le
  have hstrict : 2 * ε ^ (-α) / (((L : ℝ) - 2) * σi) <
      (ε ^ (-α) / 2) / (((L : ℝ) - 2) * σj) := by
    rw [div_lt_div_iff₀ (mul_pos hLm2_pos hσi) (mul_pos hLm2_pos hσj)]
    nlinarith [mul_pos hpow_ε_pos hLm2_pos]
  exact lt_of_le_of_lt hhi_le (lt_of_lt_of_le hstrict hlo_ge)

end PowerLawStaircase

/-! ### 2. Spectral Bias & Exact U-Shaped Early-Stopping Tradeoff (`D04 × M04 × D05`) -/

section SpectralBias

/-- Exact continuous-time gradient-flow excess population risk on an orthogonal eigenbasis `ι`
with curvatures `lam`, signal energies `cSq`, and isotropic label-noise variance `σSq`. -/
noncomputable def spectralRisk {ι : Type*} [Fintype ι]
    (lam cSq : ι → ℝ) (σSq t : ℝ) : ℝ :=
  ∑ k : ι, (cSq k * Real.exp (-2 * lam k * t) + σSq * (1 - Real.exp (-lam k * t)) ^ 2)

/-- Exact derivative formula for `spectralRisk`. -/
noncomputable def spectralRiskDeriv {ι : Type*} [Fintype ι]
    (lam cSq : ι → ℝ) (σSq t : ℝ) : ℝ :=
  2 * ∑ k : ι, lam k * (σSq * Real.exp (-lam k * t) - (cSq k + σSq) * Real.exp (-2 * lam k * t))

/-- Mode-wise half-life `t_{1/2}(λ) = log 2 / λ` to learn 50% of mode amplitude `1 - e^{-λ t}`. -/
noncomputable def modeHalfLife (lam : ℝ) : ℝ := Real.log 2 / lam

/-- **D08 Theorem 2a (Boundary Limits & Strict Spectral-Bias Mode Ordering)**:
1. `R(0) = ∑_k cSq_k` (pure signal bias at initialization);
2. `R(t) → |ι| * σSq` as `t → +∞` (pure noise variance after full interpolation);
3. Each mode reaches `1 - e^{-λ t} = 1/2` at exact `t_{1/2}(λ) = log 2 / λ`, and higher-eigenvalue
   (lower-frequency) modes are learned strictly earlier: `0 < λ_j < λ_i → t_{1/2}(λ_i) < t_{1/2}(λ_j)`. -/
theorem spectralRisk_endpoints_and_halflife {ι : Type*} [Fintype ι]
    {lam cSq : ι → ℝ} {σSq : ℝ} (hlam : ∀ k, 0 < lam k) :
    spectralRisk lam cSq σSq 0 = ∑ k, cSq k ∧
    Tendsto (spectralRisk lam cSq σSq) atTop (𝓝 ((Fintype.card ι : ℝ) * σSq)) ∧
    (∀ k, 1 - Real.exp (-lam k * modeHalfLife (lam k)) = 1 / 2) ∧
    (∀ i j, lam j < lam i → modeHalfLife (lam i) < modeHalfLife (lam j)) := by
  have h0 : spectralRisk lam cSq σSq 0 = ∑ k, cSq k := by
    unfold spectralRisk; simp
  have hlim : Tendsto (spectralRisk lam cSq σSq) atTop (𝓝 ((Fintype.card ι : ℝ) * σSq)) := by
    unfold spectralRisk
    have hsum_eq : (Fintype.card ι : ℝ) * σSq = ∑ _k : ι, σSq := by simp
    rw [hsum_eq]
    refine tendsto_finset_sum Finset.univ fun k _ => ?_
    have hk := hlam k
    have hlin1 : Tendsto (fun t : ℝ => -lam k * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : -lam k < 0)
    have hlin2 : Tendsto (fun t : ℝ => -2 * lam k * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * lam k < 0)
    have he1 : Tendsto (fun t : ℝ => Real.exp (-lam k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin1
    have he2 : Tendsto (fun t : ℝ => Real.exp (-2 * lam k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlin2
    have hterm1 : Tendsto (fun t : ℝ => cSq k * Real.exp (-2 * lam k * t)) atTop (𝓝 0) := by
      simpa using he2.const_mul (cSq k)
    have hterm2 : Tendsto (fun t : ℝ => σSq * (1 - Real.exp (-lam k * t)) ^ 2) atTop (𝓝 σSq) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub he1).pow 2).const_mul σSq
    simpa using hterm1.add hterm2
  have hhalf : ∀ k, 1 - Real.exp (-lam k * modeHalfLife (lam k)) = 1 / 2 := fun k => by
    unfold modeHalfLife
    have hk := hlam k
    have harg : -lam k * (Real.log 2 / lam k) = -Real.log 2 := by field_simp [hk.ne']
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hord : ∀ i j, lam j < lam i → modeHalfLife (lam i) < modeHalfLife (lam j) :=
    fun i j hij => by
      unfold modeHalfLife
      exact div_lt_div_of_pos_left (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (hlam j) hij
  exact ⟨h0, hlim, hhalf, hord⟩

/-- **D08 Theorem 2b (Exact Derivative, First-Order Optimality & U-Shaped Overfitting Reversal)**:
1. `HasDerivAt (spectralRisk lam cSq σSq) (spectralRiskDeriv lam cSq σSq t) t` everywhere;
2. `R'(0) = -2 ∑_k lam_k cSq_k < 0` whenever some mode carries positive signal (`cSq_k ≥ 0`, `∃ k₀, cSq k₀ > 0`);
3. Exact stationary condition `R'(t) = 0 ↔ ∑_k (cSq_k + σSq) lam_k e^{-2 lam_k t} = σSq ∑_k lam_k e^{-lam_k t}`;
4. Whenever `Nonempty ι` and `σSq > 0` (`cSq_k ≥ 0`, `lam_k > 0`), training eventually overfits:
   `∃ T_over > 0, ∀ t ≥ T_over, 0 < spectralRiskDeriv lam cSq σSq t`! -/
theorem spectralRisk_deriv_and_ushape {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam cSq : ι → ℝ} {σSq : ℝ}
    (hlam : ∀ k, 0 < lam k) (hc : ∀ k, 0 ≤ cSq k) (hσ : 0 < σSq) :
    (∀ t : ℝ, HasDerivAt (spectralRisk lam cSq σSq) (spectralRiskDeriv lam cSq σSq t) t) ∧
    ((∃ k₀, 0 < cSq k₀) → spectralRiskDeriv lam cSq σSq 0 < 0) ∧
    (∀ t : ℝ, spectralRiskDeriv lam cSq σSq t = 0 ↔
      ∑ k, (cSq k + σSq) * lam k * Real.exp (-2 * lam k * t) =
      σSq * ∑ k, lam k * Real.exp (-lam k * t)) ∧
    (∃ T_over : ℝ, 0 < T_over ∧ ∀ t ≥ T_over, 0 < spectralRiskDeriv lam cSq σSq t) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (spectralRisk lam cSq σSq) (spectralRiskDeriv lam cSq σSq t) t :=
    fun t => by
      unfold spectralRisk spectralRiskDeriv
      have hterm : ∀ k : ι,
          HasDerivAt (fun s => cSq k * Real.exp (-2 * lam k * s) +
            σSq * (1 - Real.exp (-lam k * s)) ^ 2)
          (2 * (lam k * (σSq * Real.exp (-lam k * t) -
            (cSq k + σSq) * Real.exp (-2 * lam k * t)))) t := fun k => by
        have h1 : HasDerivAt (fun s => -2 * lam k * s) (-2 * lam k) t := by
          simpa using (hasDerivAt_id t).const_mul (-2 * lam k)
        have h2 : HasDerivAt (fun s => -lam k * s) (-lam k) t := by
          simpa using (hasDerivAt_id t).const_mul (-lam k)
        have he2 := (Real.hasDerivAt_exp (-2 * lam k * t)).comp t h1
        have he1 := (Real.hasDerivAt_exp (-lam k * t)).comp t h2
        have hp := (he2.const_mul (cSq k)).add
          ((((hasDerivAt_const t (1 : ℝ)).sub he1).pow 2).const_mul σSq)
        refine hp.congr_deriv ?_
        have hsq_exp : Real.exp (-lam k * t) ^ 2 = Real.exp (-2 * lam k * t) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        simp only [Pi.sub_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        calc cSq k * (Real.exp (-2 * lam k * t) * (-2 * lam k)) +
              σSq * (2 * (1 - Real.exp (-lam k * t)) * (0 - Real.exp (-lam k * t) * -lam k))
            = 2 * (lam k * (σSq * Real.exp (-lam k * t) -
                cSq k * Real.exp (-2 * lam k * t) - σSq * Real.exp (-lam k * t) ^ 2)) := by ring
          _ = 2 * (lam k * (σSq * Real.exp (-lam k * t) -
                (cSq k + σSq) * Real.exp (-2 * lam k * t))) := by rw [hsq_exp]; ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm k
      refine hsum.congr_deriv ?_
      rw [← Finset.mul_sum]
  have hd0 : (∃ k₀, 0 < cSq k₀) → spectralRiskDeriv lam cSq σSq 0 < 0 := fun ⟨k₀, hk₀⟩ => by
    unfold spectralRiskDeriv
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hsimp : ∑ k : ι, lam k * (σSq - (cSq k + σSq)) = -∑ k : ι, lam k * cSq k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsimp]
    have hpos : 0 < ∑ k : ι, lam k * cSq k :=
      Finset.sum_pos' (fun k _ => mul_nonneg (hlam k).le (hc k))
        ⟨k₀, Finset.mem_univ k₀, mul_pos (hlam k₀) hk₀⟩
    linarith
  have hstat : ∀ t : ℝ, spectralRiskDeriv lam cSq σSq t = 0 ↔
      ∑ k, (cSq k + σSq) * lam k * Real.exp (-2 * lam k * t) =
      σSq * ∑ k, lam k * Real.exp (-lam k * t) := fun t => by
    unfold spectralRiskDeriv
    have hrew : ∑ k : ι, lam k * (σSq * Real.exp (-lam k * t) -
          (cSq k + σSq) * Real.exp (-2 * lam k * t)) =
        σSq * ∑ k, lam k * Real.exp (-lam k * t) -
        ∑ k, (cSq k + σSq) * lam k * Real.exp (-2 * lam k * t) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]; constructor <;> intro h <;> linarith
  have hover : ∃ T_over : ℝ, 0 < T_over ∧ ∀ t ≥ T_over, 0 < spectralRiskDeriv lam cSq σSq t := by
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
    obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ cSq Finset.univ_nonempty
    set lmin := lam k_min
    set cmax := cSq k_max
    have hlmin_pos : 0 < lmin := hlam k_min
    have hcmax_nn : 0 ≤ cmax := hc k_max
    set T_over : ℝ := Real.log ((cmax + σSq) / σSq + 1) / lmin
    have harg_gt1 : 1 < (cmax + σSq) / σSq + 1 := by
      have : 0 < (cmax + σSq) / σSq := div_pos (by linarith) hσ
      linarith
    have hT_pos : 0 < T_over := div_pos (Real.log_pos harg_gt1) hlmin_pos
    refine ⟨T_over, hT_pos, fun t ht => ?_⟩
    unfold spectralRiskDeriv
    refine mul_pos (by norm_num) (Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty)
    have hlk : lmin ≤ lam k := hk_min k (Finset.mem_univ k)
    have hck : cSq k ≤ cmax := hk_max k (Finset.mem_univ k)
    have hexp_eq : Real.exp (-2 * lam k * t) = Real.exp (-lam k * t) * Real.exp (-lam k * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have hfact : lam k * (σSq * Real.exp (-lam k * t) -
          (cSq k + σSq) * (Real.exp (-lam k * t) * Real.exp (-lam k * t))) =
        lam k * Real.exp (-lam k * t) * (σSq - (cSq k + σSq) * Real.exp (-lam k * t)) := by ring
    rw [hfact]
    have hexp_le : Real.exp (-lam k * t) ≤ Real.exp (-lmin * T_over) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_val : Real.exp (-lmin * T_over) = 1 / ((cmax + σSq) / σSq + 1) := by
      dsimp only [T_over]
      rw [show -lmin * (Real.log ((cmax + σSq) / σSq + 1) / lmin) =
          -Real.log ((cmax + σSq) / σSq + 1) by field_simp [hlmin_pos.ne']]
      rw [Real.exp_neg, Real.exp_log (by linarith)]; ring
    have hstrict : (cSq k + σSq) * Real.exp (-lam k * t) < σSq := by
      have h1 : (cSq k + σSq) * Real.exp (-lam k * t) ≤ (cmax + σSq) / ((cmax + σSq) / σSq + 1) := by
        calc (cSq k + σSq) * Real.exp (-lam k * t)
            ≤ (cmax + σSq) * Real.exp (-lmin * T_over) :=
              mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by linarith)
          _ = (cmax + σSq) / ((cmax + σSq) / σSq + 1) := by rw [hexp_val]; ring
      have h2 : (cmax + σSq) / ((cmax + σSq) / σSq + 1) < σSq := by
        rw [div_lt_iff₀ (by linarith)]
        have hpos_div : (cmax + σSq) / σSq * σSq = cmax + σSq := div_mul_cancel₀ _ hσ.ne'
        linarith
      exact lt_of_le_of_lt h1 h2
    exact mul_pos (mul_pos (hlam k) (Real.exp_pos _)) (by linarith)
  exact ⟨hderiv, hd0, hstat, hover⟩

/-- **D08 Theorem 2c (Exact Global Optimal Early-Stopping Time for Isotropic Spectrum)**:
For uniform `lam_k = l > 0`, `cSq_k = c > 0`, and noise `σSq = s > 0` (`Nonempty ι`),
`t* = log((c + s) / s) / l > 0` is the UNIQUE global minimizer of `spectralRisk`, achieving
`R(t*) = |ι| * (c * s / (c + s)) < min (|ι| * c) (|ι| * s)` (strictly beating both `t = 0` and
`t = +∞` full interpolation!). -/
theorem spectralRisk_isotropic_global_opt {ι : Type*} [Fintype ι] [Nonempty ι]
    {l c s : ℝ} (hl : 0 < l) (hc : 0 < c) (hs : 0 < s) :
    let t_star := Real.log ((c + s) / s) / l
    let R_star := (Fintype.card ι : ℝ) * (c * s / (c + s))
    0 < t_star ∧
    spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t_star = R_star ∧
    (∀ t : ℝ, R_star ≤ spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t) ∧
    (∀ t : ℝ, spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t = R_star ↔ t = t_star) ∧
    R_star < (Fintype.card ι : ℝ) * c ∧
    R_star < (Fintype.card ι : ℝ) * s := by
  intro t_star R_star
  have hratio_gt1 : 1 < (c + s) / s := by rw [one_lt_div hs]; linarith
  have hts_pos : 0 < t_star := div_pos (Real.log_pos hratio_gt1) hl
  have hu_star : Real.exp (-l * t_star) = s / (c + s) := by
    dsimp only [t_star]
    rw [show -l * (Real.log ((c + s) / s) / l) = -Real.log ((c + s) / s) by field_simp [hl.ne']]
    rw [Real.exp_neg, Real.exp_log (by linarith)]
    field_simp [hs.ne', (by linarith : c + s ≠ 0)]
  have hsq_id : ∀ t : ℝ, spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t - R_star =
      (Fintype.card ι : ℝ) * ((c + s) * (Real.exp (-l * t) - s / (c + s)) ^ 2) := fun t => by
    unfold spectralRisk
    have hterm : ∀ _k : ι,
        c * Real.exp (-2 * l * t) + s * (1 - Real.exp (-l * t)) ^ 2 =
        (c + s) * (Real.exp (-l * t) - s / (c + s)) ^ 2 + c * s / (c + s) := fun _ => by
      have hexp2 : Real.exp (-2 * l * t) = Real.exp (-l * t) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp2]; field_simp [(by linarith : c + s ≠ 0)]; ring
    have hsum_eq : ∑ _k : ι, (c * Real.exp (-2 * l * t) + s * (1 - Real.exp (-l * t)) ^ 2) =
        ∑ _k : ι, ((c + s) * (Real.exp (-l * t) - s / (c + s)) ^ 2 + c * s / (c + s)) :=
      Finset.sum_congr rfl fun k _ => hterm k
    rw [hsum_eq, Finset.sum_add_distrib]
    simp [R_star]
  have hval : spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t_star = R_star := by
    have := hsq_id t_star; rw [hu_star] at this; linarith
  have hge : ∀ t : ℝ, R_star ≤ spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t := fun t => by
    have := hsq_id t
    have hnn : 0 ≤ (Fintype.card ι : ℝ) * ((c + s) * (Real.exp (-l * t) - s / (c + s)) ^ 2) := by
      positivity
    linarith
  have huniq : ∀ t : ℝ, spectralRisk (fun _ : ι => l) (fun _ : ι => c) s t = R_star ↔ t = t_star :=
    fun t => by
      constructor
      · intro heq
        have h := hsq_id t; rw [heq, sub_self] at h
        have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        have hfac_pos : 0 < (Fintype.card ι : ℝ) * (c + s) := mul_pos hcard_pos (by linarith)
        have hsq0 : (Real.exp (-l * t) - s / (c + s)) ^ 2 = 0 := by nlinarith
        have hu_eq : Real.exp (-l * t) = Real.exp (-l * t_star) := by
          rw [hu_star]; linarith [sq_eq_zero_iff.mp hsq0]
        have := Real.exp_injective hu_eq
        nlinarith
      · rintro rfl; exact hval
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlt_c : R_star < (Fintype.card ι : ℝ) * c := by
    dsimp only [R_star]
    refine mul_lt_mul_of_pos_left ?_ hcard_pos
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hlt_s : R_star < (Fintype.card ι : ℝ) * s := by
    dsimp only [R_star]
    refine mul_lt_mul_of_pos_left ?_ hcard_pos
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  exact ⟨hts_pos, hval, hge, huniq, hlt_c, hlt_s⟩

end SpectralBias

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **D08 Concrete Witnesses**:
1. **Depth `L = 3`, rank `r = 2` power-law staircase** (`σ₁ = 10, σ₂ = 2, ε = 1/8`):
   strictly non-overlapping escape windows `powerLawTHigh 3 10 (1/8) < powerLawTLow 3 2 (1/8)`;
2. **`d = 2` isotropic spectral-bias U-shape** (`l = 1, c = 2, s = 1`):
   `R(0) = 4`, global minimum `R(log 3) = 4/3 < 2`, `R(t) → 2`, `R'(0) = -8 < 0`, `R'(log 4) > 0`! -/
theorem staircase_spectralBias_d08_witness :
    powerLawTHigh 3 10 (1 / 8) < powerLawTLow 3 2 (1 / 8) ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = 4 ∧
    spectralRisk (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 3) = 4 / 3 ∧
    spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 0 = -8 ∧
    0 < spectralRiskDeriv (fun _ : Fin 2 => (1 : ℝ)) (fun _ : Fin 2 => (2 : ℝ)) 1 (Real.log 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine powerLaw_window_separation (L := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    have hα : -(1 - 2 / ((3 : ℕ) : ℝ)) = -(1 / 3 : ℝ) := by norm_num
    rw [hα]
    have h1 : ((2 : ℝ) / 2) ^ (-(1 / 3 : ℝ)) = 1 := by norm_num
    have h2 : ((1 / 8 : ℝ)) ^ (-(1 / 3 : ℝ)) = 2 := by
      have : (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ := by norm_num
      rw [this, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h1, h2]; norm_num
  · unfold spectralRisk; simp; norm_num
  · have hopt := spectralRisk_isotropic_global_opt (ι := Fin 2) (l := 1) (c := 2) (s := 1)
      (by norm_num) (by norm_num) (by norm_num)
    have harg : Real.log (((2 : ℝ) + 1) / 1) / 1 = Real.log 3 := by norm_num
    rw [← harg]; simpa using hopt.2.1.trans (by norm_num)
  · unfold spectralRiskDeriv; simp; norm_num
  · unfold spectralRiskDeriv
    simp only [Fin.sum_univ_two, neg_mul, one_mul, mul_one]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hexp2 : Real.exp (-(2 * Real.log 4)) = 1 / 16 := by
      rw [Real.exp_neg, show 2 * Real.log 4 = Real.log (4 ^ 2) by
        rw [Real.log_pow]; ring]
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4 ^ 2)]; norm_num
    rw [hexp2]; norm_num

end TheoryLab.NNSubRiemannian
