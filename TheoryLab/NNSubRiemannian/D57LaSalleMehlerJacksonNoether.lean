import Mathlib
import TheoryLab.NNSubRiemannian.D51BranchingQueueingEigenAndBraess
import TheoryLab.NNSubRiemannian.D45MarkovMixingCheegerAndCutoff

/-!
# D57 (`D-21` | NEW Level-2 Frontier — Opening Tier-21 Pillar `D`, 253rd Lean File!)

Barbalat's Lemma, LaSalle Invariance, Chetaev Instability & Global Damped Pendulum Convergence,
Ornstein–Uhlenbeck Fokker–Planck Generator / Hermite Eigenfunctions / Mehler Kernel & Spectral Gap,
General Birth–Death / Gambler's Ruin / Jackson Product-Form Network (`D57 × D51`) / Ehrenfest Urn
Spectral Gap (`D57 × D45`), and 1D Euler–Lagrange / Beltrami / Noether / Kepler's 2nd Law +
Roughgarden–Tardos `4/3` Price of Anarchy (`D57 × D51`).

1. **`barbalat_lasalle_chetaev_and_damped_pendulum`**:
   - Barbalat's lemma (`UniformContinuousOn` on `[0, ∞)` + convergent improper integral ⇒ `f(t) → 0`)
     plus the bounded-derivative corollary.
   - LaSalle invariance principle in any `MetricSpace E` with compact positively invariant set `K`
     and continuous semiflow `φ`: nonempty positively invariant `ω(x) ⊆ {y ∈ K | V y = L ∧ Vdot y = 0}`,
     containment in any set `M` capturing all positively invariant subsets of `{y ∈ K | Vdot y = 0}`,
     and `Metric.infDist (x t) M → 0`.
   - Chetaev instability theorem in any real normed space `E` with open set `U` inside a compact
     closed ball `closedBall 0 r`.
   - Global damped pendulum (`θ̈ + c θ̇ + g sin θ = 0`, `c, g > 0`) energy dissipation, `ω(t) → 0`,
     `sin(θ(t)) → 0`, and convergence `θ(t) → k π` for some `k : ℤ` (via two applications of
     Barbalat's lemma!).

2. **`ou_fokker_planck_hermite_and_mehler`**:
   - Probabilists' Hermite polynomials `hermiteProb n`, Appell derivative `H_{n+1}' = (n+1) H_n`,
     OU generator eigenvalue `L H_n = -n H_n`, and Fokker–Planck duality `L* (f γ) = (L f) γ`
     (giving `L* γ = 0` and `L* (H_n γ) = -n H_n γ`).
   - Exact `L²(γ)` orthogonality and norm `∫ H_m H_n γ = δ_{mn} n!` via Gaussian IBP on `ℝ`.
   - Exact Mehler kernel `mehlerK t x y`: unit normalization, detailed balance / reversibility,
     Chapman–Kolmogorov semigroup property, exact Kolmogorov backward & forward Fokker–Planck PDEs,
     exact eigenfunction decay `P_t H_n = e^{-nt} H_n`, general `L²(γ)` contraction, and `e^{-t}`
     `L²(γ)` spectral-gap decay on mean-zero Hermite expansions.

3. **`birth_death_jackson_and_ehrenfest`**:
   - Finite birth–death chain detailed balance, global balance, & uniqueness; countable `ℕ`
     birth–death chain detailed balance, `HasSum` normalization, & exact `D51.mm1Pi` bridge.
   - Gambler's ruin exact absorption probability & uniqueness (fair `k/N`, biased `(1-r^k)/(1-r^N)`)
     and exact expected absorption time.
   - **Jackson (1957) Open Queueing Network Exact Product-Form Theorem** (closing `D51`'s single-queue
     gap, directly reusing `D51.mm1Pi`!): `HasSum (jacksonPi ρ) 1`, exact global balance (handling
     `λ_j = 0` and self-loops `i = j`!), traffic-equation uniqueness under strict sub-stochasticity,
     exact marginal `D51.mm1Pi (ρ i)`, and exact mean total jobs `∑ ρ_i / (1 - ρ_i)`.
   - **Ehrenfest Urn Model** (`D57 × D45`): Binomial reversibility, exact linear eigenfunction
     `2 k - N` with eigenvalue `1 - 2/N`, and **exact spectral gap `2/N`** reusing `D45.dirichlet`,
     `D45.piVar`, `D45.hammingWeight`, `D45.walshSign`, & `D45.hypercube_walsh_mixing_and_cutoff`!

4. **`euler_lagrange_noether_kepler_and_roughgarden_tardos`**:
   - Fundamental Lemma of the Calculus of Variations (`C¹` compactly supported bump test function).
   - 1D Euler–Lagrange first-variation derivative (via compact uniform continuity & MVT), IBP, and
     ODE `L_q = d/dt L_v`, Beltrami identity `q' L_v - L₀ = const`, and `n`-D Noether quasi-symmetry
     conservation law (with cyclic coordinate, translation, and 2D rotation corollaries).
   - Kepler's 2nd Law (central force angular momentum conservation & constant areal velocity `L₀/2`).
   - **Roughgarden–Tardos (2002) Universal `4/3` Affine-Latency Price of Anarchy** (general finite
     congestion-game VI + path-set Wardrop equilibrium bridge + direct **`D51.IsBraessWardrop` /
     `D51.braessTotalLatency`** bridge closing `D51`'s Braess PoA gap + sharpness at `c = 0`).
   - Concrete witnesses covering all 4 sections.
-/

namespace TheoryLab.NNSubRiemannian.D57

open scoped BigOperators Topology
open Filter MeasureTheory Set Finset

/-! ## Section 1: Barbalat's Lemma, LaSalle Invariance, Chetaev Instability & Damped Pendulum -/

/-- The `ω`-limit set of a trajectory `x : ℝ → E`. -/
def omegaLimit {E : Type*} [TopologicalSpace E] (x : ℝ → E) : Set E :=
  {y : E | ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => x (s n)) atTop (𝓝 y)}

/-- Energy of the unit-mass, unit-length damped pendulum `θ̈ + c θ̇ + g sin θ = 0`. -/
noncomputable def pendulumEnergy (g θ ω : ℝ) : ℝ :=
  ω ^ 2 / 2 + g * (1 - Real.cos θ)

private lemma barbalat_lemma_aux {f : ℝ → ℝ} {L : ℝ}
    (huc : UniformContinuousOn f (Ici 0))
    (hint : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (htend : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push_neg at hnot
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hF_cauchy : CauchySeq (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) := htend.cauchySeq
  have hη : 0 < ε * δ / 4 := by positivity
  rw [Metric.cauchySeq_iff] at hF_cauchy
  obtain ⟨N₀, hN₀⟩ := hF_cauchy (ε * δ / 4) hη
  let N : ℝ := max N₀ 0
  have hN_ge0 : 0 ≤ N := le_max_right N₀ 0
  have hN_geN0 : N₀ ≤ N := le_max_left N₀ 0
  obtain ⟨t₀, ht₀_ge, ht₀_abs⟩ := hnot N
  rw [Real.dist_eq, sub_zero] at ht₀_abs
  have ht₀_nonneg : 0 ≤ t₀ := hN_ge0.trans ht₀_ge
  let t₁ : ℝ := t₀ + δ / 2
  have ht₀_le_t₁ : t₀ ≤ t₁ := by dsimp [t₁]; linarith
  have ht₁_nonneg : 0 ≤ t₁ := ht₀_nonneg.trans ht₀_le_t₁
  have hint_sub : IntervalIntegrable f volume t₀ t₁ :=
    (hint t₁ ht₁_nonneg).mono_set (by
      intro x hx
      rw [Set.uIcc_of_le ht₀_le_t₁] at hx
      rw [Set.uIcc_of_le ht₁_nonneg]
      exact ⟨ht₀_nonneg.trans hx.1, hx.2⟩)
  have hF_diff : |∫ t in t₀..t₁, f t| < ε * δ / 4 := by
    have h1 := hN₀ t₁ (hN_geN0.trans (ht₀_ge.trans ht₀_le_t₁)) t₀ (hN_geN0.trans ht₀_ge)
    rw [Real.dist_eq] at h1
    have hsplit : (∫ t in (0 : ℝ)..t₀, f t) + ∫ t in t₀..t₁, f t = ∫ t in (0 : ℝ)..t₁, f t :=
      intervalIntegral.integral_add_adjacent_intervals (hint t₀ ht₀_nonneg) hint_sub
    have hsub : (∫ t in t₀..t₁, f t) = (∫ t in (0 : ℝ)..t₁, f t) - ∫ t in (0 : ℝ)..t₀, f t := by
      linarith
    rwa [hsub]
  have hclose : ∀ t ∈ Icc t₀ t₁, |f t - f t₀| < ε / 2 := by
    intro t ht
    have hd : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have : t - t₀ ≤ δ / 2 := by dsimp only [t₁] at ht; linarith [ht.2]
      linarith
    have h := hδ_uc t (ht₀_nonneg.trans ht.1) t₀ ht₀_nonneg hd
    rwa [Real.dist_eq] at h
  have hbig : ε * δ / 4 ≤ |∫ t in t₀..t₁, f t| := by
    rcases le_or_gt 0 (f t₀) with hpos | hneg
    · rw [abs_of_nonneg hpos] at ht₀_abs
      have hlo : ∀ t ∈ Icc t₀ t₁, ε / 2 ≤ f t := by
        intro t ht; linarith [(abs_lt.mp (hclose t ht)).1]
      have hmono : ∫ _ in t₀..t₁, (ε / 2 : ℝ) ≤ ∫ t in t₀..t₁, f t :=
        intervalIntegral.integral_mono_on ht₀_le_t₁ intervalIntegrable_const hint_sub hlo
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hval : (t₁ - t₀) * (ε / 2) = ε * δ / 4 := by dsimp [t₁]; ring
      linarith [le_abs_self (∫ t in t₀..t₁, f t)]
    · rw [abs_of_neg hneg] at ht₀_abs
      have hhi : ∀ t ∈ Icc t₀ t₁, f t ≤ -(ε / 2) := by
        intro t ht; linarith [(abs_lt.mp (hclose t ht)).2]
      have hmono : ∫ t in t₀..t₁, f t ≤ ∫ _ in t₀..t₁, -(ε / 2 : ℝ) :=
        intervalIntegral.integral_mono_on ht₀_le_t₁ hint_sub intervalIntegrable_const hhi
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hval : (t₁ - t₀) * -(ε / 2) = -(ε * δ / 4) := by dsimp [t₁]; ring
      linarith [neg_le_abs (∫ t in t₀..t₁, f t)]
  linarith

private lemma barbalat_of_bounded_deriv_aux {f f' : ℝ → ℝ} {M L : ℝ}
    (hM : 0 ≤ M)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hbd : ∀ t : ℝ, 0 ≤ t → |f' t| ≤ M)
    (hint : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T)
    (htend : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hlip : LipschitzOnWith ⟨M, hM⟩ f (Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Ici 0)
      (fun t ht => (hd t ht).hasDerivWithinAt) (fun t ht => ?_)
    exact_mod_cast (by simpa [Real.norm_eq_abs] using hbd t ht : ‖f' t‖ ≤ M)
  exact barbalat_lemma_aux hlip.uniformContinuousOn hint htend

private lemma tendsto_of_antitone_bdd {g : ℝ → ℝ} {B : ℝ}
    (hanti : AntitoneOn g (Ici 0))
    (hbdd : ∀ t : ℝ, 0 ≤ t → B ≤ g t) :
    ∃ L : ℝ, Tendsto g atTop (𝓝 L) ∧ ∀ t : ℝ, 0 ≤ t → L ≤ g t := by
  let S : Set ℝ := g '' Ici 0
  have hne : S.Nonempty := ⟨g 0, 0, Set.left_mem_Ici, rfl⟩
  have hbl : BddBelow S := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hbdd t ht⟩
  let L : ℝ := sInf S
  refine ⟨L, ?_, fun t ht => csInf_le hbl ⟨t, ht, rfl⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨T, hT, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne (show L < L + ε by linarith)
  refine ⟨T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := hT.trans ht
  have hlo : L ≤ g t := csInf_le hbl ⟨t, ht0, rfl⟩
  have hhi : g t ≤ g T := hanti hT ht0 ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

private lemma damped_pendulum_angle_tendsto {θ : ℝ → ℝ}
    (hcont : ContinuousOn θ (Ici 0))
    (hsin : Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 0)) :
    ∃ k : ℤ, Tendsto θ atTop (𝓝 ((k : ℝ) * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hsin) (1 / 2) (by norm_num)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hT_sin : ∀ t : ℝ, T ≤ t → |Real.sin (θ t)| < 1 / 2 := by
    intro t ht
    have h := hT₀ t ((le_max_left T₀ 0).trans ht)
    rwa [Real.dist_eq, sub_zero] at h
  let k : ℤ := ⌊θ T / Real.pi + 1 / 2⌋
  have hk_lo : (k : ℝ) ≤ θ T / Real.pi + 1 / 2 := Int.floor_le _
  have hk_hi : θ T / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hshift_sin : ∀ x : ℝ, |Real.sin (x - (k : ℝ) * Real.pi)| = |Real.sin x| := by
    intro x
    rw [show x - (k : ℝ) * Real.pi = x + ((-k : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_abs_eq : ∀ x : ℝ, |x - (k : ℝ) * Real.pi| ≤ Real.pi / 2 →
      Real.sin |x - (k : ℝ) * Real.pi| = |Real.sin x| := by
    intro x hx
    rw [← hshift_sin x]
    have h := abs_le.mp hx
    rcases le_or_gt 0 (x - (k : ℝ) * Real.pi) with hp | hn
    · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hp, by linarith⟩)]
    · have hsnn : 0 ≤ Real.sin (-(x - (k : ℝ) * Real.pi)) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [Real.sin_neg] at hsnn
      rw [abs_of_neg hn, Real.sin_neg, abs_of_nonpos (by linarith : Real.sin (x - (k : ℝ) * Real.pi) ≤ 0)]
  have hT_abs_lt : |θ T - (k : ℝ) * Real.pi| < Real.pi / 6 := by
    have hrange_lo : -(Real.pi / 2) ≤ θ T - (k : ℝ) * Real.pi := by
      have : -1 / 2 ≤ θ T / Real.pi - (k : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_right this hpi.le
      have hcalc : (θ T / Real.pi - (k : ℝ)) * Real.pi = θ T - (k : ℝ) * Real.pi := by field_simp
      linarith
    have hrange_hi : θ T - (k : ℝ) * Real.pi ≤ Real.pi / 2 := by
      have : θ T / Real.pi - (k : ℝ) ≤ 1 / 2 := by linarith
      have := mul_le_mul_of_nonneg_right this hpi.le
      have hcalc : (θ T / Real.pi - (k : ℝ)) * Real.pi = θ T - (k : ℝ) * Real.pi := by field_simp
      linarith
    have hlt_sin : Real.sin |θ T - (k : ℝ) * Real.pi| < Real.sin (Real.pi / 6) := by
      rw [hsin_abs_eq (θ T) (abs_le.mpr ⟨hrange_lo, hrange_hi⟩), hsin_pi6]; exact hT_sin T le_rfl
    by_contra hge
    push_neg at hge
    have hmono : Real.sin (Real.pi / 6) ≤ Real.sin |θ T - (k : ℝ) * Real.pi| :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith [abs_nonneg (θ T - (k : ℝ) * Real.pi)], abs_le.mpr ⟨hrange_lo, hrange_hi⟩⟩ hge
    linarith
  have htrap : ∀ t : ℝ, T ≤ t → |θ t - (k : ℝ) * Real.pi| < Real.pi / 6 := by
    intro t ht
    by_contra hge
    push_neg at hge
    have hcont_sub : ContinuousOn (fun s => θ s - (k : ℝ) * Real.pi) (Icc T t) :=
      (hcont.mono (fun s hs => hT_nonneg.trans hs.1)).sub continuousOn_const
    rcases le_or_gt 0 (θ t - (k : ℝ) * Real.pi) with hp | hn
    · have hhi : Real.pi / 6 ≤ θ t - (k : ℝ) * Real.pi := by rwa [abs_of_nonneg hp] at hge
      obtain ⟨s, hs, hval⟩ := intermediate_value_Icc ht hcont_sub ⟨(abs_lt.mp hT_abs_lt).2.le, hhi⟩
      have h1 := hT_sin s hs.1
      rw [← hshift_sin (θ s), show θ s - (k : ℝ) * Real.pi = Real.pi / 6 from hval, hsin_pi6, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    · have hlo : θ t - (k : ℝ) * Real.pi ≤ -(Real.pi / 6) := by
        rw [abs_of_neg hn] at hge; linarith
      obtain ⟨s, hs, hval⟩ := intermediate_value_Icc' ht hcont_sub ⟨hlo, (abs_lt.mp hT_abs_lt).1.le⟩
      have h1 := hT_sin s hs.1
      rw [← hshift_sin (θ s), show θ s - (k : ℝ) * Real.pi = -(Real.pi / 6) from hval, Real.sin_neg, hsin_pi6, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
  refine ⟨k, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε (Real.pi / 6)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le_pi6 : ε' ≤ Real.pi / 6 := min_le_right _ _
  have hsin_eps : 0 < Real.sin ε' := Real.sin_pos_of_pos_of_lt_pi hε'_pos (by linarith)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hsin) (Real.sin ε') hsin_eps
  refine ⟨max T T₁, fun t ht => ?_⟩
  have htr : |θ t - (k : ℝ) * Real.pi| < Real.pi / 6 := htrap t ((le_max_left T T₁).trans ht)
  have hs1 : |Real.sin (θ t)| < Real.sin ε' := by
    have := hT₁ t ((le_max_right T T₁).trans ht); rwa [Real.dist_eq, sub_zero] at this
  rw [Real.dist_eq]
  by_contra hge
  push_neg at hge
  have hge' : ε' ≤ |θ t - (k : ℝ) * Real.pi| := (min_le_left _ _).trans hge
  have hmono : Real.sin ε' ≤ Real.sin |θ t - (k : ℝ) * Real.pi| :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [abs_nonneg (θ t - (k : ℝ) * Real.pi)], by linarith⟩ hge'
  rw [hsin_abs_eq (θ t) (by linarith)] at hmono
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (`barbalat_lasalle_chetaev_and_damped_pendulum`)**:
1. Barbalat's lemma and its bounded-derivative corollary.
2. LaSalle invariance principle in any metric space `E` with compact set `K` and continuous semiflow.
3. Chetaev instability theorem in any real normed space `E` with open set `U` in `closedBall 0 r`.
4. Global damped pendulum (`θ̈ + c θ̇ + g sin θ = 0`, `c, g > 0`) dissipation and convergence to
   an equilibrium `(k π, 0)` with `k : ℤ`. -/
theorem barbalat_lasalle_chetaev_and_damped_pendulum :
    -- (1) Barbalat's lemma + bounded-derivative corollary
    (∀ (f : ℝ → ℝ) (L : ℝ),
      UniformContinuousOn f (Ici 0) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) →
      Tendsto f atTop (𝓝 0)) ∧
    (∀ (f f' : ℝ → ℝ) (M L : ℝ),
      0 ≤ M →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t) →
      (∀ t : ℝ, 0 ≤ t → |f' t| ≤ M) →
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable f volume 0 T) →
      Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) →
      Tendsto f atTop (𝓝 0)) ∧
    -- (2) LaSalle Invariance Principle in any MetricSpace E
    (∀ {E : Type*} [MetricSpace E] (K : Set E) (φ : ℝ → E → E) (x₀ : E) (V Vdot : E → ℝ),
      IsCompact K →
      (∀ s : ℝ, 0 ≤ s → Continuous (φ s)) →
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → φ (s + t) x₀ = φ s (φ t x₀)) →
      (∀ y ∈ K, φ 0 y = y) →
      (∀ t : ℝ, 0 ≤ t → φ t x₀ ∈ K) →
      ContinuousOn V K →
      AntitoneOn (fun t => V (φ t x₀)) (Ici 0) →
      (∀ y ∈ K, HasDerivAt (fun s => V (φ s y)) (Vdot y) 0) →
      let x := fun t => φ t x₀
      (∃ L : ℝ,
        Tendsto (fun t => V (x t)) atTop (𝓝 L) ∧
        (omegaLimit x).Nonempty ∧
        omegaLimit x ⊆ K ∧
        (∀ y ∈ omegaLimit x, V y = L ∧ Vdot y = 0) ∧
        (∀ y ∈ omegaLimit x, ∀ s : ℝ, 0 ≤ s → φ s y ∈ omegaLimit x) ∧
        (∀ M : Set E,
          (∀ S : Set E, S ⊆ {y ∈ K | Vdot y = 0} →
            (∀ y ∈ S, ∀ s : ℝ, 0 ≤ s → φ s y ∈ S) → S ⊆ M) →
          omegaLimit x ⊆ M ∧ Tendsto (fun t => Metric.infDist (x t) M) atTop (𝓝 0)))) ∧
    -- (3) Chetaev Instability Theorem in any real normed space E
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (r : ℝ) (U : Set E) (V Vdot : E → ℝ) (x : ℝ → E),
      0 < r → IsCompact (Metric.closedBall (0 : E) r) → IsOpen U →
      ContinuousOn V (Metric.closedBall (0 : E) r) →
      ContinuousOn Vdot (Metric.closedBall (0 : E) r) →
      (∀ y ∈ frontier U ∩ Metric.closedBall (0 : E) r, V y ≤ 0) →
      (∀ y ∈ U ∩ Metric.closedBall (0 : E) r, 0 < V y → 0 < Vdot y) →
      x 0 ∈ U ∩ Metric.closedBall (0 : E) r → 0 < V (x 0) →
      ContinuousOn x (Ici 0) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => V (x s)) (Vdot (x t)) t) →
      ∃ T : ℝ, 0 < T ∧ r < ‖x T‖) ∧
    -- (4) Damped pendulum global dissipation & convergence to (k π, 0)
    (∀ (c g : ℝ) (θ ω : ℝ → ℝ), 0 < c → 0 < g →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt θ (ω t) t ∧ HasDerivAt ω (-c * ω t - g * Real.sin (θ t)) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => pendulumEnergy g (θ s) (ω s)) (-c * (ω t) ^ 2) t) ∧
      Tendsto ω atTop (𝓝 0) ∧
      Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 0) ∧
      ∃ k : ℤ, Tendsto θ atTop (𝓝 ((k : ℝ) * Real.pi))) := by
  refine ⟨fun f L => barbalat_lemma_aux, fun f f' M L => barbalat_of_bounded_deriv_aux, ?_, ?_, ?_⟩
  · -- (2) LaSalle Invariance Principle
    intro E _ K φ x₀ V Vdot hK hφ_cont hsemi hφ0 hxK hV_cont hV_anti hV_deriv
    dsimp only
    obtain ⟨v0, hv0⟩ := (hK.image_of_continuousOn hV_cont).bddBelow
    obtain ⟨L, hVL, _⟩ := tendsto_of_antitone_bdd hV_anti (fun t ht => hv0 ⟨φ t x₀, hxK t ht, rfl⟩)
    have hω_sub : omegaLimit (fun t => φ t x₀) ⊆ K := by
      rintro y ⟨s, hs_top, hsy⟩
      have hev : ∀ᶠ n in atTop, φ (s n) x₀ ∈ K :=
        (hs_top.eventually_ge_atTop 0).mono (fun n hn => hxK (s n) hn)
      exact hK.isClosed.mem_of_tendsto hsy hev
    have hω_ne : (omegaLimit (fun t => φ t x₀)).Nonempty := by
      obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ :=
        hK.tendsto_subseq (fun n : ℕ => hxK (n : ℝ) (Nat.cast_nonneg n))
      exact ⟨y, fun n => (ψ n : ℝ), tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop, hψ_lim⟩
    have hω_inv : ∀ y ∈ omegaLimit (fun t => φ t x₀), ∀ s : ℝ, 0 ≤ s →
        φ s y ∈ omegaLimit (fun t => φ t x₀) := by
      rintro y ⟨seq, hseq_top, hseq_lim⟩ s hs
      refine ⟨fun n => s + seq n, tendsto_atTop_add_const_left atTop s hseq_top, ?_⟩
      have hev : (fun n => φ (s + seq n) x₀) =ᶠ[atTop] (fun n => φ s (φ (seq n) x₀)) :=
        (hseq_top.eventually_ge_atTop 0).mono (fun n hn => hsemi s (seq n) hs hn)
      exact ((hφ_cont s hs).continuousAt.tendsto.comp hseq_lim).congr' hev.symm
    have hω_VL : ∀ y ∈ omegaLimit (fun t => φ t x₀), V y = L := by
      rintro y ⟨seq, hseq_top, hseq_lim⟩
      have h1 : Tendsto (fun n => V (φ (seq n) x₀)) atTop (𝓝 (V y)) := by
        refine (hV_cont y (hω_sub ⟨seq, hseq_top, hseq_lim⟩)).tendsto.comp ?_
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
          ((hseq_top.eventually_ge_atTop 0).mono (fun n hn => hxK (seq n) hn))
      exact tendsto_nhds_unique h1 (hVL.comp hseq_top)
    have hω_prop : ∀ y ∈ omegaLimit (fun t => φ t x₀), V y = L ∧ Vdot y = 0 := by
      intro y hy
      refine ⟨hω_VL y hy, ?_⟩
      have hconst : HasDerivWithinAt (fun s => V (φ s y)) 0 (Ici 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) L).congr ?_ (by rw [hφ0 y (hω_sub hy)]; exact hω_VL y hy)
        intro s hs; exact hω_VL (φ s y) (hω_inv y hy s hs)
      have hd : HasDerivWithinAt (fun s => V (φ s y)) (Vdot y) (Ici 0) 0 :=
        (hV_deriv y (hω_sub hy)).hasDerivWithinAt
      have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 Set.left_mem_Ici
      exact (hd.derivWithin hu).symm.trans (hconst.derivWithin hu)
    refine ⟨L, hVL, hω_ne, hω_sub, hω_prop, hω_inv, ?_⟩
    intro M hM
    have hω_M : omegaLimit (fun t => φ t x₀) ⊆ M :=
      hM (omegaLimit (fun t => φ t x₀)) (fun y hy => ⟨hω_sub hy, (hω_prop y hy).2⟩) hω_inv
    refine ⟨hω_M, ?_⟩
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push_neg at hnot
    obtain ⟨ε, hε, hseq_ex⟩ := hnot
    have hex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ε ≤ Metric.infDist (φ t x₀) M := by
      intro n
      obtain ⟨t, ht, hdist⟩ := hseq_ex (n : ℝ)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
      exact ⟨t, ht, hdist⟩
    choose seq hseq_ge hseq_dist using hex
    have hseq_top : Tendsto seq atTop atTop :=
      tendsto_atTop_mono hseq_ge tendsto_natCast_atTop_atTop
    obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ :=
      hK.tendsto_subseq (fun n : ℕ => hxK (seq n) ((Nat.cast_nonneg n).trans (hseq_ge n)))
    have hy_M : y ∈ M := hω_M ⟨seq ∘ ψ, hseq_top.comp hψ_mono.tendsto_atTop, hψ_lim⟩
    have hd_lim : Tendsto (fun n => Metric.infDist (φ (seq (ψ n)) x₀) M) atTop
        (𝓝 (Metric.infDist y M)) :=
      (Metric.continuous_infDist_pt M).continuousAt.tendsto.comp hψ_lim
    rw [Metric.infDist_zero_of_mem hy_M] at hd_lim
    linarith [ge_of_tendsto' hd_lim (fun n => hseq_dist (ψ n))]
  · -- (3) Chetaev Instability Theorem
    intro E _ _ r U V Vdot x _ hK hU hV_cont hVdot_cont hfront hVdot_pos hx0 hV0 hx_cont hV_deriv
    by_contra hstay
    push_neg at hstay
    have hxK : ∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall (0 : E) r := fun t ht => by
      rcases eq_or_lt_of_le ht with ht0 | hpos
      · rw [← ht0]; exact hx0.2
      · rw [Metric.mem_closedBall, dist_zero_right]; exact hstay t hpos
    have hstay_UV : ∀ t : ℝ, 0 ≤ t → x t ∈ U ∧ V (x 0) ≤ V (x t) := by
      intro T hT
      by_contra hbad
      let Bad : Set ℝ := {t ∈ Icc 0 T | ¬ (x t ∈ U ∧ V (x 0) ≤ V (x t))}
      have hBad_ne : Bad.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hbad⟩
      have hBad_bdd : BddBelow Bad := ⟨0, fun t ht => ht.1.1⟩
      let t₀ : ℝ := sInf Bad
      have ht₀_ge0 : 0 ≤ t₀ := le_csInf hBad_ne (fun t ht => ht.1.1)
      have ht₀_leT : t₀ ≤ T := csInf_le hBad_bdd ⟨⟨hT, le_rfl⟩, hbad⟩
      have hbefore : ∀ t : ℝ, 0 ≤ t → t < t₀ → x t ∈ U ∧ V (x 0) ≤ V (x t) := by
        intro t ht0 htt0
        by_contra hnt
        exact not_lt_of_ge (csInf_le hBad_bdd ⟨⟨ht0, htt0.le.trans ht₀_leT⟩, hnt⟩) htt0
      have hVt₀_ge : V (x 0) ≤ V (x t₀) := by
        rcases eq_or_lt_of_le ht₀_ge0 with ht0 | hpos
        · rw [← ht0]
        · have hVx_cont : ContinuousOn (fun s => V (x s)) (Ici 0) :=
            hV_cont.comp hx_cont (fun s hs => hxK s hs)
          have hlim : Tendsto (fun s => V (x s)) (𝓝[<] t₀) (𝓝 (V (x t₀))) :=
            (hVx_cont.continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left nhdsWithin_le_nhds
          exact ge_of_tendsto hlim (by
            filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
            exact (hbefore s hs.1.le hs.2).2)
      have hxt₀_U : x t₀ ∈ U := by
        rcases eq_or_lt_of_le ht₀_ge0 with ht0 | hpos
        · rw [← ht0]; exact hx0.1
        · have hcl : x t₀ ∈ closure U := by
            have hlim : Tendsto x (𝓝[<] t₀) (𝓝 (x t₀)) :=
              (hx_cont.continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left nhdsWithin_le_nhds
            exact mem_closure_of_tendsto hlim (by
              filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
              exact (hbefore s hs.1.le hs.2).1)
          by_contra hnotU
          have hfr : x t₀ ∈ frontier U := ⟨hcl, fun hi => hnotU (interior_subset hi)⟩
          linarith [hfront (x t₀) ⟨hfr, hxK t₀ ht₀_ge0⟩]
      have hderiv_pos : 0 < Vdot (x t₀) :=
        hVdot_pos (x t₀) ⟨hxt₀_U, hxK t₀ ht₀_ge0⟩ (hV0.trans_le hVt₀_ge)
      obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ :=
        Metric.mem_nhdsWithin_iff.mp
          ((hV_deriv t₀ ht₀_ge0).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos))
      obtain ⟨δ₂, hδ₂, hδ₂_prop⟩ :=
        Metric.mem_nhdsWithin_iff.mp ((hx_cont t₀ ht₀_ge0).eventually (hU.mem_nhds hxt₀_U))
      let δ : ℝ := min δ₁ δ₂
      have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
      have hgood : ∀ t : ℝ, t₀ ≤ t → t < t₀ + δ → x t ∈ U ∧ V (x 0) ≤ V (x t) := by
        intro t ht_lo ht_hi
        have ht_ge0 : 0 ≤ t := ht₀_ge0.trans ht_lo
        have hU_t : x t ∈ U := by
          refine hδ₂_prop ⟨?_, ht_ge0⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_lo)]
          exact (sub_lt_iff_lt_add'.mpr ht_hi).trans_le (min_le_right _ _)
        refine ⟨hU_t, ?_⟩
        rcases eq_or_lt_of_le ht_lo with rfl | hgt
        · exact hVt₀_ge
        · have hh_pos : 0 < t - t₀ := sub_pos.mpr hgt
          have hh_dist : dist (t - t₀) 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
            exact (sub_lt_iff_lt_add'.mpr ht_hi).trans_le (min_le_left _ _)
          have hsl : 0 < (t - t₀)⁻¹ • (V (x (t₀ + (t - t₀))) - V (x t₀)) := hδ₁_prop ⟨hh_dist, hh_pos⟩
          rw [show t₀ + (t - t₀) = t by ring, smul_eq_mul] at hsl
          have hpos_diff : 0 < V (x t) - V (x t₀) := by
            by_contra hle; push_neg at hle
            linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh_pos.le) hle]
          linarith
      have hlb : t₀ + δ ≤ t₀ :=
        le_csInf hBad_ne fun t ht => by
          by_contra hlt; push_neg at hlt
          exact ht.2 (hgood t (csInf_le hBad_bdd ht) hlt)
      linarith
    let S : Set E := Metric.closedBall (0 : E) r ∩ closure U ∩ {y : E | V (x 0) ≤ V y}
    have hS_closed : IsClosed {y : E | y ∈ Metric.closedBall (0 : E) r ∧ V (x 0) ≤ V y} :=
      hV_cont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Ici
    have hS_comp : IsCompact (Metric.closedBall (0 : E) r ∩ closure U ∩ {y : E | V (x 0) ≤ V y}) := by
      refine hK.of_isClosed_subset ?_ (fun y hy => hy.1.1)
      have heq : Metric.closedBall (0 : E) r ∩ closure U ∩ {y : E | V (x 0) ≤ V y} =
          closure U ∩ {y : E | y ∈ Metric.closedBall (0 : E) r ∧ V (x 0) ≤ V y} := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
      rw [heq]; exact isClosed_closure.inter hS_closed
    have hS_ne : S.Nonempty := ⟨x 0, ⟨⟨hx0.2, subset_closure hx0.1⟩, show V (x 0) ≤ V (x 0) from le_rfl⟩⟩
    have hVdot_S_pos : ∀ y ∈ S, 0 < Vdot y := by
      rintro y ⟨⟨hyK, hycl⟩, hyV⟩
      have hyU : y ∈ U := by
        by_contra hnotU
        have hVy_pos : 0 < V y := hV0.trans_le hyV
        linarith [hfront y ⟨⟨hycl, fun hi => hnotU (interior_subset hi)⟩, hyK⟩]
      exact hVdot_pos y ⟨hyU, hyK⟩ (hV0.trans_le hyV)
    obtain ⟨yStar, hyStarS, hyStarMin⟩ :=
      hS_comp.exists_isMinOn hS_ne (hVdot_cont.mono (fun y hy => hy.1.1))
    let β : ℝ := Vdot yStar
    have hβ_pos : 0 < β := hVdot_S_pos yStar hyStarS
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hV_cont).bddAbove
    let T : ℝ := max 1 ((M - V (x 0) + 1) / β)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hV_cont_Icc : ContinuousOn (fun t => V (x t)) (Icc 0 T) :=
      hV_cont.comp (hx_cont.mono (fun t ht => ht.1)) (fun t ht => hxK t ht.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => V (x t)) (fun t => Vdot (x t))
      hT_pos hV_cont_Icc (fun t ht => hV_deriv t ht.1.le)
    have hξS : x ξ ∈ S :=
      ⟨⟨hxK ξ hξ.1.le, subset_closure (hstay_UV ξ hξ.1.le).1⟩, (hstay_UV ξ hξ.1.le).2⟩
    have hge_β : β ≤ Vdot (x ξ) := hyStarMin hξS
    have hgrowth : V (x 0) + β * T ≤ V (x T) := by
      have h1 : β * T ≤ (V (x T) - V (x 0)) / T * T :=
        mul_le_mul_of_nonneg_right (by rw [sub_zero] at hslope; exact hslope ▸ hge_β) hT_pos.le
      rw [div_mul_cancel₀ _ hT_pos.ne'] at h1
      linarith
    have hT_big : M - V (x 0) + 1 ≤ β * T := by
      have h1 : (M - V (x 0) + 1) / β * β ≤ T * β :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hβ_pos.le
      rw [div_mul_cancel₀ _ hβ_pos.ne'] at h1
      linarith
    linarith [hM ⟨x T, hxK T hT_pos.le, rfl⟩]
  · -- (4) Damped pendulum global convergence
    intro c g θ ω hc hg hode
    have hEd : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s => pendulumEnergy g (θ s) (ω s)) (-c * (ω t) ^ 2) t := by
      intro t ht
      obtain ⟨hθd, hωd⟩ := hode t ht
      have h1 : HasDerivAt (fun s => ω s ^ 2 / 2) (ω t * (-c * ω t - g * Real.sin (θ t))) t := by
        refine (((hωd.pow 2).div_const 2)).congr_deriv ?_; ring
      have h2 : HasDerivAt (fun s => g * (1 - Real.cos (θ s))) (g * (Real.sin (θ t) * ω t)) t := by
        refine ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_cos (θ t)).comp t hθd)).const_mul g
          |>.congr_deriv ?_
        ring
      exact (h1.add h2).congr_deriv (by ring)
    have hE_anti : AntitoneOn (fun t => pendulumEnergy g (θ t) (ω t)) (Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hEd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hEd t (interior_subset ht)).hasDerivWithinAt)
        (fun t _ => by nlinarith [sq_nonneg (ω t)])
    have hE_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ pendulumEnergy g (θ t) (ω t) := fun t _ => by
      unfold pendulumEnergy
      have := Real.cos_le_one (θ t)
      nlinarith [sq_nonneg (ω t)]
    obtain ⟨E_lim, hE_lim, _⟩ := tendsto_of_antitone_bdd hE_anti hE_nonneg
    have hω_sq_le : ∀ t : ℝ, 0 ≤ t → (ω t) ^ 2 ≤ 2 * pendulumEnergy g (θ 0) (ω 0) := by
      intro t ht
      have h1 := hE_anti Set.left_mem_Ici ht ht
      have := Real.cos_le_one (θ t)
      unfold pendulumEnergy at h1 ⊢
      nlinarith
    let W : ℝ := Real.sqrt (2 * pendulumEnergy g (θ 0) (ω 0))
    have hW_nonneg : 0 ≤ W := Real.sqrt_nonneg _
    have hω_abs : ∀ t : ℝ, 0 ≤ t → |ω t| ≤ W := fun t ht => by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hω_sq_le t ht)
    have hωd_abs : ∀ t : ℝ, 0 ≤ t → |-c * ω t - g * Real.sin (θ t)| ≤ c * W + g := fun t ht => by
      have hsin_le : |Real.sin (θ t)| ≤ 1 := Real.abs_sin_le_one (θ t)
      calc |-c * ω t - g * Real.sin (θ t)|
          ≤ |-c * ω t| + |g * Real.sin (θ t)| := abs_sub _ _
        _ = c * |ω t| + g * |Real.sin (θ t)| := by
              rw [abs_mul, abs_neg, abs_of_pos hc, abs_mul, abs_of_pos hg]
        _ ≤ c * W + g * 1 := by gcongr; exact hω_abs t ht
        _ = c * W + g := by ring
    have hω_cont : ContinuousOn ω (Ici 0) := fun t ht => (hode t ht).2.continuousAt.continuousWithinAt
    have hθ_cont : ContinuousOn θ (Ici 0) := fun t ht => (hode t ht).1.continuousAt.continuousWithinAt
    have hω2_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t => c * (ω t) ^ 2) volume 0 T := by
      intro T hT
      refine (ContinuousOn.intervalIntegrable ?_)
      rw [Set.uIcc_of_le hT]
      exact continuousOn_const.mul ((hω_cont.mono (fun t ht => ht.1)).pow 2)
    have hω2_ftc : ∀ T : ℝ, 0 ≤ T →
        ∫ t in (0 : ℝ)..T, c * (ω t) ^ 2 =
          pendulumEnergy g (θ 0) (ω 0) - pendulumEnergy g (θ T) (ω T) := by
      intro T hT
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -pendulumEnergy g (θ s) (ω s))
        (f' := fun t => c * (ω t) ^ 2)
        (fun t ht => by
          rw [Set.uIcc_of_le hT] at ht
          exact (hEd t ht.1).neg.congr_deriv (by ring))
        (hω2_int T hT)
      linarith
    have hω2_tend : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, c * (ω t) ^ 2) atTop
        (𝓝 (pendulumEnergy g (θ 0) (ω 0) - E_lim)) := by
      have h := (tendsto_const_nhds (x := pendulumEnergy g (θ 0) (ω 0))).sub hE_lim
      exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => (hω2_ftc T hT).symm)
    have hcω2_zero : Tendsto (fun t => c * (ω t) ^ 2) atTop (𝓝 0) :=
      barbalat_of_bounded_deriv_aux
        (f' := fun t => 2 * c * ω t * (-c * ω t - g * Real.sin (θ t)))
        (M := 2 * c * W * (c * W + g)) (by positivity)
        (fun t ht => (((hode t ht).2.pow 2).const_mul c).congr_deriv (by ring))
        (fun t ht => by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc]
          have h1 := hω_abs t ht
          have h2 := hωd_abs t ht
          have : 0 ≤ 2 * c * |ω t| := by positivity
          calc 2 * c * |ω t| * |-c * ω t - g * Real.sin (θ t)|
              ≤ (2 * c * W) * (c * W + g) := by gcongr
            _ = 2 * c * W * (c * W + g) := by ring)
        hω2_int hω2_tend
    have hω_sq_zero : Tendsto (fun t => (ω t) ^ 2) atTop (𝓝 0) := by
      have := hcω2_zero.const_mul c⁻¹
      simpa [inv_mul_cancel_left₀ hc.ne'] using this
    have hω_zero : Tendsto ω atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hω_sq_zero)
      simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs] at h
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h)
    -- Apply Barbalat a second time to `ω'(t) = -c ω(t) - g sin(θ(t))`.
    let ω' : ℝ → ℝ := fun t => -c * ω t - g * Real.sin (θ t)
    have hω'_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable ω' volume 0 T := by
      intro T hT
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hT]
      exact (continuousOn_const.mul (hω_cont.mono (fun t ht => ht.1))).sub
        (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (hθ_cont.mono (fun t ht => ht.1))))
    have hω'_ftc : ∀ T : ℝ, 0 ≤ T → ∫ t in (0 : ℝ)..T, ω' t = ω T - ω 0 := by
      intro T hT
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le hT] at ht; exact (hode t ht.1).2)
        (hω'_int T hT)
    have hω'_tend : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, ω' t) atTop (𝓝 (-ω 0)) := by
      have h := hω_zero.sub (tendsto_const_nhds (x := ω 0))
      rw [zero_sub] at h
      exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => (hω'_ftc T hT).symm)
    have hω'_zero : Tendsto ω' atTop (𝓝 0) :=
      barbalat_of_bounded_deriv_aux (M := c * (c * W + g) + g * W) (by positivity)
        (fun t ht => (((hode t ht).2.const_mul (-c)).sub
          (((Real.hasDerivAt_sin (θ t)).comp t (hode t ht).1).const_mul g)))
        (fun t ht => by
          have hcos := Real.abs_cos_le_one (θ t)
          have h1 := hωd_abs t ht
          have h2 := hω_abs t ht
          calc |-c * ω' t - g * (Real.cos (θ t) * ω t)|
              ≤ |-c * ω' t| + |g * (Real.cos (θ t) * ω t)| := abs_sub _ _
            _ = c * |ω' t| + g * (|Real.cos (θ t)| * |ω t|) := by
                  rw [abs_mul, abs_neg, abs_of_pos hc, abs_mul, abs_of_pos hg, abs_mul]
            _ ≤ c * (c * W + g) + g * (1 * W) := by gcongr
            _ = c * (c * W + g) + g * W := by ring)
        hω'_int hω'_tend
    have hsin_zero : Tendsto (fun t => Real.sin (θ t)) atTop (𝓝 0) := by
      have h := ((hω_zero.const_mul (-c)).sub hω'_zero).const_mul g⁻¹
      simp only [mul_zero, sub_zero] at h
      refine h.congr fun t => ?_
      dsimp only [ω']; field_simp; ring
    exact ⟨hEd, hω_zero, hsin_zero, damped_pendulum_angle_tendsto hθ_cont hsin_zero⟩

/-! ## Section 2: OU Fokker–Planck Generator, Hermite Eigenfunctions & Mehler Kernel -/

/-- Probabilists' Hermite polynomials: `H_0 = 1`, `H_{n+1} = X H_n - H_n'`. -/
noncomputable def hermiteProb : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => Polynomial.X * hermiteProb n - (hermiteProb n).derivative

/-- Standard 1D Gaussian density `γ(x) = (2π)^{-1/2} exp(-x² / 2)`. -/
noncomputable def stdGaussPdf (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

/-- Ornstein–Uhlenbeck backward generator `L f(x) = f''(x) - x f'(x)`. -/
noncomputable def ouGen (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x - x * deriv f x

/-- Ornstein–Uhlenbeck Fokker–Planck (forward) operator `L* p(x) = p''(x) + (x p(x))'`. -/
noncomputable def fpGen (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv p) x + deriv (fun y => y * p y) x

/-- Mehler transition kernel of the 1D OU process: `N(e^{-t} x, 1 - e^{-2t})`. -/
noncomputable def mehlerK (t x y : ℝ) : ℝ :=
  let v := 1 - Real.exp (-2 * t)
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(y - Real.exp (-t) * x) ^ 2 / (2 * v))

/-- Ornstein–Uhlenbeck Markov semigroup `P_t f(x) = ∫ K(t, x, y) f(y) dy`. -/
noncomputable def ouSemigroup (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, mehlerK t x y * f y

private lemma hermiteProb_deriv_succ (n : ℕ) :
    (hermiteProb (n + 1)).derivative = (n + 1 : ℝ) • hermiteProb n := by
  induction n with
  | zero =>
    simp [hermiteProb]
  | succ k ih =>
    change (Polynomial.X * hermiteProb (k + 1) - (hermiteProb (k + 1)).derivative).derivative = _
    rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      ih, Polynomial.derivative_smul]
    change hermiteProb (k + 1) + Polynomial.X * ((k + 1 : ℝ) • hermiteProb k) -
      (k + 1 : ℝ) • (hermiteProb k).derivative = _
    have hrec : hermiteProb (k + 1) = Polynomial.X * hermiteProb k - (hermiteProb k).derivative := rfl
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    push_cast
    rw [hrec]
    ring

private lemma hermiteProb_ou_eigen (n : ℕ) (x : ℝ) :
    ouGen (fun y => (hermiteProb n).eval y) x = -(n : ℝ) * (hermiteProb n).eval x := by
  have hd1 : deriv (fun y => (hermiteProb n).eval y) = fun y => (hermiteProb n).derivative.eval y :=
    funext fun y => (hermiteProb n).hasDerivAt y |>.deriv
  have hd2 : deriv (fun y => (hermiteProb n).derivative.eval y) x =
      (hermiteProb n).derivative.derivative.eval x :=
    (hermiteProb n).derivative.hasDerivAt x |>.deriv
  unfold ouGen
  rw [hd1, hd2]
  cases n with
  | zero => simp [hermiteProb]
  | succ k =>
    rw [hermiteProb_deriv_succ k, Polynomial.derivative_smul]
    simp only [Polynomial.eval_smul, smul_eq_mul]
    have hrec : (hermiteProb (k + 1)).eval x =
        x * (hermiteProb k).eval x - (hermiteProb k).derivative.eval x := by
      simp [hermiteProb]
    rw [hrec]; push_cast; ring

private lemma hasDerivAt_stdGaussPdf (x : ℝ) :
    HasDerivAt stdGaussPdf (-x * stdGaussPdf x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x :=
    (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
  exact ((Real.hasDerivAt_exp _).comp x h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    |>.congr_deriv (by dsimp [stdGaussPdf]; ring)

private lemma fpGen_mul_stdGaussPdf {f : ℝ → ℝ} {x : ℝ}
    (hf1 : ∀ y, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (deriv f) x) :
    fpGen (fun y => f y * stdGaussPdf y) x = ouGen f x * stdGaussPdf x := by
  have hdp : deriv (fun y => f y * stdGaussPdf y) =
      fun y => (deriv f y - y * f y) * stdGaussPdf y := by
    ext y
    exact ((hf1 y).hasDerivAt.mul (hasDerivAt_stdGaussPdf y)).congr_deriv (by ring) |>.deriv
  have hd_inner : HasDerivAt (fun y => y * (f y * stdGaussPdf y))
      ((f x + x * deriv f x - x ^ 2 * f x) * stdGaussPdf x) x := by
    have h1 := ((hasDerivAt_id x).mul ((hf1 x).hasDerivAt.mul (hasDerivAt_stdGaussPdf x)))
    exact h1.congr_deriv (by dsimp only [id_eq, Pi.mul_apply]; ring)
  have hd_dp : HasDerivAt (fun y => (deriv f y - y * f y) * stdGaussPdf y)
      ((deriv (deriv f) x - f x - x * deriv f x - x * (deriv f x - x * f x)) * stdGaussPdf x) x := by
    have hsub := hf2.hasDerivAt.sub ((hasDerivAt_id x).mul (hf1 x).hasDerivAt)
    exact (hsub.mul (hasDerivAt_stdGaussPdf x)).congr_deriv (by dsimp only [id_eq, Pi.mul_apply, Pi.sub_apply]; ring)
  unfold fpGen ouGen
  rw [hdp, hd_dp.deriv, hd_inner.deriv]
  ring

private lemma pow_exp_neg_integrable {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) := by
  let C : ℝ := max 1 ((Nat.factorial k : ℝ) / (b / 2) ^ k)
  refine (integrable_exp_neg_mul_sq (half_pos hb)).const_mul C |>.mono'
    ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases hx : |x| ≤ 1
  · calc |x| ^ k * Real.exp (-(b / 2) * x ^ 2)
        ≤ 1 * 1 := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg x) hx
          · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      _ = 1 := one_mul 1
      _ ≤ C := le_max_left _ _
  · push_neg at hx
    have hpow_le : |x| ^ k ≤ (x ^ 2) ^ k := by
      have h1 : |x| ≤ x ^ 2 := by
        rw [← sq_abs x]; nlinarith
      exact pow_le_pow_left₀ (abs_nonneg x) h1 k
    have hfact := Real.pow_div_factorial_le_exp ((b / 2) * x ^ 2) (by positivity) k
    have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hbk : (0 : ℝ) < (b / 2) ^ k := by positivity
    have hmul : (b / 2) ^ k * (x ^ 2) ^ k * Real.exp (-(b / 2) * x ^ 2) ≤ (Nat.factorial k : ℝ) := by
      rw [← mul_pow, show -(b / 2) * x ^ 2 = -((b / 2) * x ^ 2) by ring, Real.exp_neg]
      have h1 := (div_le_iff₀ hfk).mp hfact
      calc ((b / 2) * x ^ 2) ^ k * (Real.exp ((b / 2) * x ^ 2))⁻¹
          ≤ (Real.exp ((b / 2) * x ^ 2) * (Nat.factorial k : ℝ)) * (Real.exp ((b / 2) * x ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Nat.factorial k : ℝ) := by field_simp
    calc |x| ^ k * Real.exp (-(b / 2) * x ^ 2)
        ≤ (x ^ 2) ^ k * Real.exp (-(b / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ ≤ (Nat.factorial k : ℝ) / (b / 2) ^ k := by
          rw [le_div_iff₀' hbk]; linarith
      _ ≤ C := le_max_right _ _

private lemma poly_exp_neg_integrable {b : ℝ} (hb : 0 < b) (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : (fun x : ℝ => (p + q).eval x * Real.exp (-b * x ^ 2)) =
        fun x => p.eval x * Real.exp (-b * x ^ 2) + q.eval x * Real.exp (-b * x ^ 2) := by
      ext x; simp [add_mul]
    rw [this]; exact hp.add hq
  | monomial k a =>
    have : (fun x : ℝ => (Polynomial.monomial k a).eval x * Real.exp (-b * x ^ 2)) =
        fun x => a * (x ^ k * Real.exp (-b * x ^ 2)) := by
      ext x; simp [Polynomial.eval_monomial, mul_assoc]
    rw [this]; exact (pow_exp_neg_integrable hb k).const_mul a

private lemma pow_exp_neg_tendsto_zero {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  let K : ℝ := (Nat.factorial (k + 1) : ℝ) / b ^ (k + 1)
  have hbound : ∀ x : ℝ, 1 ≤ |x| → ‖x ^ k * Real.exp (-b * x ^ 2)‖ ≤ K * |x|⁻¹ := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hpow : |x| ^ (k + 1) ≤ (x ^ 2) ^ (k + 1) := by
      have : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
      exact pow_le_pow_left₀ (abs_nonneg x) this (k + 1)
    have hfact := Real.pow_div_factorial_le_exp (b * x ^ 2) (by positivity) (k + 1)
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ))).mp hfact
    have hbk : (0 : ℝ) < b ^ (k + 1) := by positivity
    have hax : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hcore : |x| ^ (k + 1) * Real.exp (-b * x ^ 2) ≤ K := by
      rw [show -b * x ^ 2 = -(b * x ^ 2) by ring, Real.exp_neg, le_div_iff₀' hbk]
      calc b ^ (k + 1) * (|x| ^ (k + 1) * (Real.exp (b * x ^ 2))⁻¹)
          ≤ b ^ (k + 1) * ((x ^ 2) ^ (k + 1) * (Real.exp (b * x ^ 2))⁻¹) := by gcongr
        _ = (b * x ^ 2) ^ (k + 1) * (Real.exp (b * x ^ 2))⁻¹ := by rw [mul_pow]; ring
        _ ≤ (Real.exp (b * x ^ 2) * (Nat.factorial (k + 1) : ℝ)) * (Real.exp (b * x ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Nat.factorial (k + 1) : ℝ) := by field_simp
    have hmul : |x| ^ k * Real.exp (-b * x ^ 2) =
        (|x| ^ (k + 1) * Real.exp (-b * x ^ 2)) * |x|⁻¹ := by
      rw [pow_succ |x| k]; field_simp [hax.ne']
    rw [hmul]; exact mul_le_mul_of_nonneg_right hcore (by positivity)
  constructor
  · refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).const_mul K)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact hbound x (by rwa [abs_of_nonneg (by linarith)])
  · refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop).const_mul K)
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    exact hbound x (by rw [abs_of_nonpos (by linarith)]; linarith)

private lemma poly_exp_neg_tendsto_zero {b : ℝ} (hb : 0 < b) (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => p.eval x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x : ℝ => (p + q).eval x * Real.exp (-b * x ^ 2)) =
        fun x => p.eval x * Real.exp (-b * x ^ 2) + q.eval x * Real.exp (-b * x ^ 2) := by
      ext x; simp [add_mul]
    rw [heq]; exact ⟨by simpa using hp.1.add hq.1, by simpa using hp.2.add hq.2⟩
  | monomial k a =>
    have heq : (fun x : ℝ => (Polynomial.monomial k a).eval x * Real.exp (-b * x ^ 2)) =
        fun x => a * (x ^ k * Real.exp (-b * x ^ 2)) := by
      ext x; simp [Polynomial.eval_monomial, mul_assoc]
    rw [heq]
    have h := pow_exp_neg_tendsto_zero hb k
    exact ⟨by simpa using h.1.const_mul a, by simpa using h.2.const_mul a⟩

private lemma stdGaussPdf_eq (x : ℝ) :
    stdGaussPdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  unfold stdGaussPdf; congr 2; ring

private lemma integral_stdGaussPdf : ∫ x : ℝ, stdGaussPdf x = 1 := by
  have heq : stdGaussPdf = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
    funext stdGaussPdf_eq
  rw [heq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma poly_stdGaussPdf_integrable (p : Polynomial ℝ) :
    Integrable (fun x : ℝ => p.eval x * stdGaussPdf x) := by
  have heq : (fun x : ℝ => p.eval x * stdGaussPdf x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * (p.eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; rw [stdGaussPdf_eq]; ring
  rw [heq]; exact (poly_exp_neg_integrable (by norm_num) p).const_mul _

private lemma hermite_ibp_sym (p q : Polynomial ℝ) :
    ∫ x : ℝ, p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x) * stdGaussPdf x =
      -∫ x : ℝ, p.derivative.eval x * q.derivative.eval x * stdGaussPdf x := by
  let F : ℝ → ℝ := fun x => p.eval x * q.derivative.eval x * stdGaussPdf x
  let G : ℝ → ℝ := fun x =>
    (p.derivative.eval x * q.derivative.eval x +
      p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x)) * stdGaussPdf x
  have hd : ∀ x : ℝ, HasDerivAt F (G x) x := fun x =>
    (((p.hasDerivAt x).mul (q.derivative.hasDerivAt x)).mul (hasDerivAt_stdGaussPdf x)).congr_deriv
      (by dsimp [G]; ring)
  have h1 : Integrable (fun x => p.derivative.eval x * q.derivative.eval x * stdGaussPdf x) := by
    simpa [Polynomial.eval_mul] using poly_stdGaussPdf_integrable (p.derivative * q.derivative)
  have h2 : Integrable (fun x =>
      p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x) * stdGaussPdf x) := by
    exact (poly_stdGaussPdf_integrable (p * (q.derivative.derivative - Polynomial.X * q.derivative))).congr
      (ae_of_all _ fun x => by simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X])
  have hint_G : Integrable G := by
    have : G = fun x =>
        p.derivative.eval x * q.derivative.eval x * stdGaussPdf x +
        p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x) * stdGaussPdf x := by
      ext x; dsimp [G]; ring
    rw [this]; exact h1.add h2
  have ht := poly_exp_neg_tendsto_zero (b := (1 / 2 : ℝ)) (by norm_num) (p * q.derivative)
  have hFeq : F = fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
      ((p * q.derivative).eval x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x; dsimp [F]; rw [stdGaussPdf_eq, Polynomial.eval_mul]; ring
  have h0 : ∫ x : ℝ, G x = 0 := by
    have hbotF : Tendsto F atBot (𝓝 0) := by
      rw [hFeq]; simpa only [mul_zero] using ht.2.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have htopF : Tendsto F atTop (𝓝 0) := by
      rw [hFeq]; simpa only [mul_zero] using ht.1.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    have hi := integral_of_hasDerivAt_of_tendsto hd hint_G hbotF htopF
    linarith
  have hsplit : ∫ x : ℝ, G x =
      (∫ x : ℝ, p.derivative.eval x * q.derivative.eval x * stdGaussPdf x) +
      (∫ x : ℝ, p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x) * stdGaussPdf x) := by
    have : G = fun x =>
        p.derivative.eval x * q.derivative.eval x * stdGaussPdf x +
        p.eval x * (q.derivative.derivative.eval x - x * q.derivative.eval x) * stdGaussPdf x := by
      ext x; dsimp [G]; ring
    rw [this, integral_add h1 h2]
  linarith

private lemma hermite_orth_aux (m n : ℕ) :
    ∫ x : ℝ, (hermiteProb m).eval x * (hermiteProb n).eval x * stdGaussPdf x =
      if m = n then (Nat.factorial n : ℝ) else 0 := by
  have heig : ∀ k : ℕ, ∀ x : ℝ,
      (hermiteProb k).derivative.derivative.eval x - x * (hermiteProb k).derivative.eval x =
        -(k : ℝ) * (hermiteProb k).eval x := fun k x => by
    have h := hermiteProb_ou_eigen k x
    unfold ouGen at h
    have hd1 : deriv (fun y => (hermiteProb k).eval y) = fun y => (hermiteProb k).derivative.eval y :=
      funext fun y => (hermiteProb k).hasDerivAt y |>.deriv
    rw [hd1, (hermiteProb k).derivative.hasDerivAt x |>.deriv] at h
    exact h
  have hsym : ∀ a b : ℕ,
      (b : ℝ) * ∫ x, (hermiteProb a).eval x * (hermiteProb b).eval x * stdGaussPdf x =
        ∫ x, (hermiteProb a).derivative.eval x * (hermiteProb b).derivative.eval x * stdGaussPdf x := by
    intro a b
    have h := hermite_ibp_sym (hermiteProb a) (hermiteProb b)
    have hlhs : (fun x => (hermiteProb a).eval x *
        ((hermiteProb b).derivative.derivative.eval x - x * (hermiteProb b).derivative.eval x) *
        stdGaussPdf x) =
      fun x => (-(b : ℝ)) * ((hermiteProb a).eval x * (hermiteProb b).eval x * stdGaussPdf x) := by
      ext x; rw [heig b x]; ring
    rw [hlhs, integral_const_mul] at h
    linarith
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    induction m with
    | zero => simpa [hermiteProb] using integral_stdGaussPdf
    | succ k ih =>
      have h1 := hsym (k + 1) (k + 1)
      rw [hermiteProb_deriv_succ k] at h1
      have hpull : (fun x => ((k + 1 : ℝ) • hermiteProb k).eval x *
          ((k + 1 : ℝ) • hermiteProb k).eval x * stdGaussPdf x) =
        fun x => ((k + 1 : ℝ) * (k + 1 : ℝ)) *
          ((hermiteProb k).eval x * (hermiteProb k).eval x * stdGaussPdf x) := by
        ext x; simp [Polynomial.eval_smul]; ring
      rw [hpull, integral_const_mul, ih] at h1
      have hkpos : (k + 1 : ℝ) ≠ 0 := by positivity
      have h2 : ∫ x, (hermiteProb (k + 1)).eval x * (hermiteProb (k + 1)).eval x * stdGaussPdf x =
          (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
        have h1' : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; ring
        rw [h1'] at h1
        exact mul_left_cancel₀ hkpos (by linarith)
      rw [h2, Nat.factorial_succ]; push_cast; ring
  · simp only [hmn, ↓reduceIte]
    have h1 := hsym m n
    have h2 := hsym n m
    have hcomm1 : (fun x => (hermiteProb n).eval x * (hermiteProb m).eval x * stdGaussPdf x) =
        fun x => (hermiteProb m).eval x * (hermiteProb n).eval x * stdGaussPdf x := by
      ext x; ring
    have hcomm2 : (fun x => (hermiteProb n).derivative.eval x * (hermiteProb m).derivative.eval x * stdGaussPdf x) =
        fun x => (hermiteProb m).derivative.eval x * (hermiteProb n).derivative.eval x * stdGaussPdf x := by
      ext x; ring
    rw [hcomm1, hcomm2] at h2
    have hne : (n : ℝ) - (m : ℝ) ≠ 0 := by
      intro heq; apply hmn; exact_mod_cast (sub_eq_zero.mp heq).symm
    exact mul_left_cancel₀ hne (by linarith)

private lemma mehlerK_norm_and_shift (t x : ℝ) (ht : 0 < t) :
    let v := 1 - Real.exp (-2 * t)
    0 < v ∧ ∫ y : ℝ, mehlerK t x y = 1 := by
  dsimp only
  have hv : 0 < 1 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  refine ⟨hv, ?_⟩
  let v := 1 - Real.exp (-2 * t)
  let μ := Real.exp (-t) * x
  have h1 : (fun y : ℝ => mehlerK t x y) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(2 * v)⁻¹ * (y - μ) ^ 2) := by
    ext y; unfold mehlerK; dsimp [v, μ]; congr 2; ring
  rw [h1, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-(2 * v)⁻¹ * u ^ 2)) μ,
    integral_gaussian (2 * v)⁻¹]
  have hpi : Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v := by field_simp
  rw [hpi, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma mehlerK_poly_ibp (t x : ℝ) (ht : 0 < t) (p : Polynomial ℝ) :
    let v := 1 - Real.exp (-2 * t)
    let μ := Real.exp (-t) * x
    Integrable (fun y : ℝ => p.eval y * mehlerK t x y) ∧
    ∫ y : ℝ, y * p.eval y * mehlerK t x y =
      μ * (∫ y : ℝ, p.eval y * mehlerK t x y) +
        v * (∫ y : ℝ, p.derivative.eval y * mehlerK t x y) := by
  dsimp only
  let v := 1 - Real.exp (-2 * t)
  let μ := Real.exp (-t) * x
  have hv : 0 < v := by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hb : 0 < (2 * v)⁻¹ := by positivity
  have hint_gen : ∀ q : Polynomial ℝ, Integrable (fun y : ℝ => q.eval y * mehlerK t x y) := by
    intro q
    let qs : Polynomial ℝ := q.comp (Polynomial.X + Polynomial.C μ)
    have h0 := (poly_exp_neg_integrable hb qs).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
    have hshift := h0.comp_sub_right μ
    refine hshift.congr (ae_of_all _ fun y => ?_)
    dsimp only [qs, mehlerK, v, μ]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel]
    ring_nf
  refine ⟨hint_gen p, ?_⟩
  let F : ℝ → ℝ := fun y => -v * p.eval y * mehlerK t x y
  let G : ℝ → ℝ := fun y => ((y - μ) * p.eval y - v * p.derivative.eval y) * mehlerK t x y
  have hKm : ∀ y : ℝ, HasDerivAt (mehlerK t x) (-((y - μ) / v) * mehlerK t x y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => -(z - μ) ^ 2 / (2 * v)) (-(y - μ) / v) y := by
      have hsub : HasDerivAt (fun z : ℝ => z - μ) 1 y := (hasDerivAt_id y).sub_const μ
      exact (((hsub.pow 2).neg).div_const (2 * v)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp y h1).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
      |>.congr_deriv (by unfold mehlerK; dsimp [v, μ]; ring)
  have hd : ∀ y : ℝ, HasDerivAt F (G y) y := fun y =>
    (((p.hasDerivAt y).const_mul (-v)).mul (hKm y)).congr_deriv (by dsimp [G]; field_simp; ring)
  have hint_yp : Integrable (fun y => y * p.eval y * mehlerK t x y) :=
    (hint_gen (Polynomial.X * p)).congr (ae_of_all _ fun y => by simp [Polynomial.eval_mul, Polynomial.eval_X])
  have hint_p : Integrable (fun y => p.eval y * mehlerK t x y) := hint_gen p
  have hint_dp : Integrable (fun y => p.derivative.eval y * mehlerK t x y) := hint_gen p.derivative
  have hint_G : Integrable G := by
    have : G = fun y => y * p.eval y * mehlerK t x y -
        (μ * (p.eval y * mehlerK t x y) + v * (p.derivative.eval y * mehlerK t x y)) := by
      ext y; dsimp [G]; ring
    rw [this]; exact hint_yp.sub ((hint_p.const_mul μ).add (hint_dp.const_mul v))
  let ps : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C μ)
  have ht := poly_exp_neg_tendsto_zero hb ps
  have hF_eq : F = fun y => (-v * (Real.sqrt (2 * Real.pi * v))⁻¹) *
      (ps.eval (y - μ) * Real.exp (-(2 * v)⁻¹ * (y - μ) ^ 2)) := by
    ext y; dsimp [F, ps, mehlerK, v, μ]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel]
    ring_nf
  have hsub_top : Tendsto (fun y : ℝ => y - μ) atTop atTop := tendsto_atTop_add_const_right atTop (-μ) tendsto_id
  have hsub_bot : Tendsto (fun y : ℝ => y - μ) atBot atBot := tendsto_atBot_add_const_right atBot (-μ) tendsto_id
  have h0 : ∫ y : ℝ, G y = 0 := by
    have htop : Tendsto F atTop (𝓝 0) := by
      rw [hF_eq]; simpa using (ht.1.comp hsub_top).const_mul (-v * (Real.sqrt (2 * Real.pi * v))⁻¹)
    have hbot : Tendsto F atBot (𝓝 0) := by
      rw [hF_eq]; simpa using (ht.2.comp hsub_bot).const_mul (-v * (Real.sqrt (2 * Real.pi * v))⁻¹)
    simpa using integral_of_hasDerivAt_of_tendsto hd hint_G hbot htop
  have hsplit : ∫ y : ℝ, G y =
      (∫ y, y * p.eval y * mehlerK t x y) -
      (μ * (∫ y, p.eval y * mehlerK t x y) + v * (∫ y, p.derivative.eval y * mehlerK t x y)) := by
    have hsum_int : Integrable (fun y => μ * (p.eval y * mehlerK t x y) + v * (p.derivative.eval y * mehlerK t x y)) :=
      (hint_p.const_mul μ).add (hint_dp.const_mul v)
    have hGeq : G = fun y => y * p.eval y * mehlerK t x y -
        (μ * (p.eval y * mehlerK t x y) + v * (p.derivative.eval y * mehlerK t x y)) := by
      ext y; dsimp [G]; ring
    rw [hGeq, integral_sub hint_yp hsum_int,
      integral_add (hint_p.const_mul μ) (hint_dp.const_mul v),
      integral_const_mul, integral_const_mul]
  dsimp only [μ, v] at hsplit; linarith [h0, hsplit]

private lemma ouSemigroup_hermite_aux (t : ℝ) (ht : 0 < t) :
    ∀ n : ℕ, ∀ x : ℝ,
      ouSemigroup t (fun y => (hermiteProb n).eval y) x =
        Real.exp (-(n : ℝ) * t) * (hermiteProb n).eval x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x
    have hcomm : ∀ f : ℝ → ℝ, ouSemigroup t f x = ∫ y : ℝ, f y * mehlerK t x y := fun f => by
      unfold ouSemigroup; congr 1; ext y; ring
    match n with
    | 0 =>
      simpa [ouSemigroup, hermiteProb] using (mehlerK_norm_and_shift t x ht).2
    | 1 =>
      rw [hcomm]
      obtain ⟨_, hibp⟩ := mehlerK_poly_ibp t x ht (hermiteProb 0)
      have h0 : ∫ y, mehlerK t x y = 1 := (mehlerK_norm_and_shift t x ht).2
      have heq : (fun y => (hermiteProb 1).eval y * mehlerK t x y) =
          fun y => y * (hermiteProb 0).eval y * mehlerK t x y := by
        ext y; simp [hermiteProb]
      rw [heq, hibp]
      simp [hermiteProb, h0]
    | j + 2 =>
      rw [hcomm]
      obtain ⟨_, hibp⟩ := mehlerK_poly_ibp t x ht (hermiteProb (j + 1))
      have hint_dk := (mehlerK_poly_ibp t x ht (hermiteProb (j + 1)).derivative).1
      have hint_yk : Integrable (fun y => y * (hermiteProb (j + 1)).eval y * mehlerK t x y) :=
        (mehlerK_poly_ibp t x ht (Polynomial.X * hermiteProb (j + 1))).1.congr
          (ae_of_all _ fun y => by simp [Polynomial.eval_mul, Polynomial.eval_X])
      have hsplit : (fun y => (hermiteProb (j + 2)).eval y * mehlerK t x y) =
          fun y => y * (hermiteProb (j + 1)).eval y * mehlerK t x y -
            (hermiteProb (j + 1)).derivative.eval y * mehlerK t x y := by
        ext y; simp [hermiteProb]; ring
      rw [hsplit, integral_sub hint_yk hint_dk, hibp]
      have ih1 : ∫ y, (hermiteProb (j + 1)).eval y * mehlerK t x y =
          Real.exp (-((j + 1 : ℕ) : ℝ) * t) * (hermiteProb (j + 1)).eval x := by
        rw [← hcomm]; exact ih (j + 1) (by omega) x
      have ih0 : ∫ y, (hermiteProb j).eval y * mehlerK t x y =
          Real.exp (-(j : ℝ) * t) * (hermiteProb j).eval x := by
        rw [← hcomm]; exact ih j (by omega) x
      have hdk : ∫ y, (hermiteProb (j + 1)).derivative.eval y * mehlerK t x y =
          (j + 1 : ℝ) * (Real.exp (-(j : ℝ) * t) * (hermiteProb j).eval x) := by
        rw [hermiteProb_deriv_succ j]
        have heq : (fun y => ((j + 1 : ℝ) • hermiteProb j).eval y * mehlerK t x y) =
            fun y => (j + 1 : ℝ) * ((hermiteProb j).eval y * mehlerK t x y) := by
          ext y; simp [Polynomial.eval_smul]; ring
        rw [heq, integral_const_mul, ih0]
      have ih1' : (∫ y : ℝ, Polynomial.eval y (hermiteProb (j + 1)) * mehlerK t x y) =
          Real.exp (-((j + 1 : ℕ) : ℝ) * t) * (hermiteProb (j + 1)).eval x := by
        exact (integral_congr_ae (ae_of_all _ fun _ => rfl)).trans ih1
      rw [show (∫ y : ℝ, Polynomial.eval y (hermiteProb (j + 1)) * mehlerK t x y) = _ from ih1',
        show (∫ y : ℝ, Polynomial.eval y (hermiteProb (j + 1)).derivative * mehlerK t x y) = _ from hdk]
      have hrec : (hermiteProb (j + 2)).eval x =
          x * (hermiteProb (j + 1)).eval x - (j + 1 : ℝ) * (hermiteProb j).eval x := by
        change (Polynomial.X * hermiteProb (j + 1) - (hermiteProb (j + 1)).derivative).eval x = _
        rw [hermiteProb_deriv_succ j, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
          Polynomial.eval_smul, smul_eq_mul]
      rw [hrec]
      have he1 : Real.exp (-t) * Real.exp (-((j + 1 : ℕ) : ℝ) * t) =
          Real.exp (-((j + 2 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have he2 : Real.exp (-2 * t) * Real.exp (-(j : ℝ) * t) =
          Real.exp (-((j + 2 : ℕ) : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc Real.exp (-t) * x * (Real.exp (-((j + 1 : ℕ) : ℝ) * t) * (hermiteProb (j + 1)).eval x) +
            (1 - Real.exp (-2 * t)) * ((j + 1 : ℝ) * (Real.exp (-(j : ℝ) * t) * (hermiteProb j).eval x)) -
            (j + 1 : ℝ) * (Real.exp (-(j : ℝ) * t) * (hermiteProb j).eval x)
          = (Real.exp (-t) * Real.exp (-((j + 1 : ℕ) : ℝ) * t)) * (x * (hermiteProb (j + 1)).eval x) -
            (Real.exp (-2 * t) * Real.exp (-(j : ℝ) * t)) * ((j + 1 : ℝ) * (hermiteProb j).eval x) := by ring
        _ = Real.exp (-((j + 2 : ℕ) : ℝ) * t) *
            (x * (hermiteProb (j + 1)).eval x - (j + 1 : ℝ) * (hermiteProb j).eval x) := by
            rw [he1, he2]; ring

private lemma mehlerK_reversibility (t x y : ℝ) :
    stdGaussPdf x * mehlerK t x y = stdGaussPdf y * mehlerK t y x := by
  by_cases hv : 1 - Real.exp (-2 * t) = 0
  · unfold mehlerK; rw [hv]; simp
  · unfold stdGaussPdf mehlerK
    rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ *
            Real.exp (-(y - Real.exp (-t) * x) ^ 2 / (2 * (1 - Real.exp (-2 * t))))) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹) *
          Real.exp (-x ^ 2 / 2 + -(y - Real.exp (-t) * x) ^ 2 / (2 * (1 - Real.exp (-2 * t)))) by
      rw [Real.exp_add]; ring]
    rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ *
            Real.exp (-(x - Real.exp (-t) * y) ^ 2 / (2 * (1 - Real.exp (-2 * t))))) =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹) *
          Real.exp (-y ^ 2 / 2 + -(x - Real.exp (-t) * y) ^ 2 / (2 * (1 - Real.exp (-2 * t)))) by
      rw [Real.exp_add]; ring]
    congr 2
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq' : Real.exp (-t) ^ 2 = Real.exp (-(2 * t)) := by
      rw [show -(2 * t) = -2 * t by ring]; exact hsq
    have hv' : 1 - Real.exp (-(2 * t)) ≠ 0 := by rw [show -(2 * t) = -2 * t by ring]; exact hv
    field_simp [hv']
    nlinarith [hsq']

private lemma mehlerK_semigroup_aux (s t x z : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∫ y : ℝ, mehlerK s x y * mehlerK t y z = mehlerK (s + t) x z := by
  let r₁ := Real.exp (-s)
  let r₂ := Real.exp (-t)
  let v₁ := 1 - Real.exp (-2 * s)
  let v₂ := 1 - Real.exp (-2 * t)
  let v₃ := 1 - Real.exp (-2 * (s + t))
  have hr1 : r₁ ^ 2 = Real.exp (-2 * s) := by dsimp [r₁]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hr2 : r₂ ^ 2 = Real.exp (-2 * t) := by dsimp [r₂]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hr12 : r₁ * r₂ = Real.exp (-(s + t)) := by dsimp [r₁, r₂]; rw [← Real.exp_add]; congr 1; ring
  have hv1 : 0 < v₁ := by dsimp [v₁]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)]
  have hv2 : 0 < v₂ := by dsimp [v₂]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  have hv3 : 0 < v₃ := by dsimp [v₃]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * (s + t) < 0)]
  have hv3_eq : v₃ = v₂ + r₂ ^ 2 * v₁ := by
    dsimp [v₁, v₂, v₃]; rw [hr2]
    have : Real.exp (-2 * t) * Real.exp (-2 * s) = Real.exp (-2 * (s + t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  let m : ℝ := (r₁ * v₂ * x + r₂ * v₁ * z) / v₃
  let b : ℝ := v₃ / (2 * v₁ * v₂)
  have hb : 0 < b := by positivity
  have hcomp : ∀ y : ℝ,
      -(y - r₁ * x) ^ 2 / (2 * v₁) + -(z - r₂ * y) ^ 2 / (2 * v₂) =
        -(z - r₁ * r₂ * x) ^ 2 / (2 * v₃) + (-b * (y - m) ^ 2) := by
    intro y
    dsimp only [b, m]
    field_simp
    rw [hv3_eq]
    ring
  have heq : (fun y : ℝ => mehlerK s x y * mehlerK t y z) =
      fun y => ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ *
        Real.exp (-(z - r₁ * r₂ * x) ^ 2 / (2 * v₃))) * Real.exp (-b * (y - m) ^ 2) := by
    ext y
    unfold mehlerK
    dsimp only [v₁, v₂, r₁, r₂]
    rw [show (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * s))))⁻¹ *
          Real.exp (-(y - Real.exp (-s) * x) ^ 2 / (2 * (1 - Real.exp (-2 * s)))) *
          ((Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ *
            Real.exp (-(z - Real.exp (-t) * y) ^ 2 / (2 * (1 - Real.exp (-2 * t))))) =
        (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * s))))⁻¹ *
          (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * t))))⁻¹ *
          Real.exp (-(y - Real.exp (-s) * x) ^ 2 / (2 * (1 - Real.exp (-2 * s))) +
            -(z - Real.exp (-t) * y) ^ 2 / (2 * (1 - Real.exp (-2 * t)))) by
      rw [Real.exp_add]; ring]
    rw [hcomp y, Real.exp_add]; ring
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun u => Real.exp (-b * u ^ 2)) m,
    integral_gaussian b]
  have hpi : Real.pi / b = (2 * Real.pi * v₁) * (2 * Real.pi * v₂) / (2 * Real.pi * v₃) := by
    dsimp only [b]; field_simp
  have hsqrt : Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.pi * v₁) * Real.sqrt (2 * Real.pi * v₂) / Real.sqrt (2 * Real.pi * v₃) := by
    rw [hpi, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  rw [hsqrt]
  unfold mehlerK
  dsimp only [v₃]
  rw [← hr12]
  have hs1 : Real.sqrt (2 * Real.pi * v₁) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : Real.sqrt (2 * Real.pi * v₂) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs3 : Real.sqrt (2 * Real.pi * v₃) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma mehlerK_backward_pde (t x y : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => mehlerK s x y) (ouGen (fun z => mehlerK t z y) x) t := by
  let r := Real.exp (-t)
  let v := 1 - Real.exp (-2 * t)
  let u := y - r * x
  have hv : 0 < v := by dsimp [v]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  have hr2 : r ^ 2 = Real.exp (-2 * t) := by dsimp [r]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hd_r : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-r) t := by
    simpa [r] using (Real.hasDerivAt_exp (-t)).comp t ((hasDerivAt_id t).neg)
  have hd_v : HasDerivAt (fun s : ℝ => 1 - Real.exp (-2 * s)) (2 * r ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp _).comp t h1)).congr_deriv
      (by rw [hr2]; ring)
  have hd_sqrt : HasDerivAt (fun s : ℝ => (Real.sqrt (2 * Real.pi * (1 - Real.exp (-2 * s))))⁻¹)
      (-(r ^ 2 / v) * (Real.sqrt (2 * Real.pi * v))⁻¹) t := by
    have h1 := (hd_v.const_mul (2 * Real.pi)).sqrt (by positivity)
    refine (h1.inv (Real.sqrt_pos.mpr (by positivity)).ne').congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt (by positivity)
    field_simp
    rw [show 1 - Real.exp (-(2 * t)) = v by dsimp [v]; ring_nf]
    rw [show Real.sqrt (2 * Real.pi * v) ^ 3 = Real.sqrt (2 * Real.pi * v) ^ 2 * Real.sqrt (2 * Real.pi * v) by ring, hsq]
    field_simp
  have hd_u : HasDerivAt (fun s : ℝ => y - Real.exp (-s) * x) (r * x) t := by
    exact ((hasDerivAt_const t y).sub (hd_r.mul_const x)).congr_deriv (by ring)
  have hd_exp : HasDerivAt
      (fun s : ℝ => Real.exp (-(y - Real.exp (-s) * x) ^ 2 / (2 * (1 - Real.exp (-2 * s)))))
      (Real.exp (-u ^ 2 / (2 * v)) * (-(r * x * u) / v + r ^ 2 * u ^ 2 / v ^ 2)) t := by
    have hnum := (hd_u.pow 2).neg
    have hden := hd_v.const_mul 2
    have hq := hnum.div hden (by positivity)
    exact ((Real.hasDerivAt_exp _).comp t hq).congr_deriv (by
      dsimp only [u, v, r, Pi.div_apply, Pi.neg_apply, Pi.pow_apply]; field_simp; ring)
  have hdt : HasDerivAt (fun s => mehlerK s x y)
      ((-(r ^ 2 / v) - r * x * u / v + r ^ 2 * u ^ 2 / v ^ 2) * mehlerK t x y) t := by
    unfold mehlerK
    exact (hd_sqrt.mul hd_exp).congr_deriv (by dsimp [u, v, r]; ring)
  -- Compute `ouGen (fun z => mehlerK t z y) x`.
  have hdx : ∀ z : ℝ, HasDerivAt (fun w => mehlerK t w y)
      ((r * (y - r * z) / v) * mehlerK t z y) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℝ => y - r * w) (-r) z :=
      ((hasDerivAt_const z y).sub ((hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
    have h2 := ((h1.pow 2).neg).div_const (2 * v)
    exact (((Real.hasDerivAt_exp _).comp z h2).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr_deriv
      (by unfold mehlerK; dsimp [v, r]; field_simp)
  have hdx_eq : deriv (fun w => mehlerK t w y) = fun z => (r * (y - r * z) / v) * mehlerK t z y :=
    funext fun z => (hdx z).deriv
  have hd2x : HasDerivAt (fun z => (r * (y - r * z) / v) * mehlerK t z y)
      ((-(r ^ 2 / v) + r ^ 2 * u ^ 2 / v ^ 2) * mehlerK t x y) x := by
    have h1 : HasDerivAt (fun z : ℝ => r * (y - r * z) / v) (-(r ^ 2 / v)) x := by
      have ha : HasDerivAt (fun z : ℝ => y - r * z) (-r) x :=
        ((hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul r)).congr_deriv (by ring)
      exact ((ha.const_mul r).div_const v).congr_deriv (by ring)
    exact (h1.mul (hdx x)).congr_deriv (by dsimp [u]; field_simp)
  refine hdt.congr_deriv ?_
  unfold ouGen
  rw [hdx_eq, hd2x.deriv]
  dsimp [u]; ring

private lemma mehlerK_forward_pde (t x y : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => mehlerK s x y) (fpGen (fun z => mehlerK t x z) y) t := by
  have hgx_pos : 0 < stdGaussPdf x := by unfold stdGaussPdf; positivity
  have hgy_pos : 0 < stdGaussPdf y := by unfold stdGaussPdf; positivity
  have hrev_fun : (fun s => mehlerK s x y) =
      fun s => (stdGaussPdf y / stdGaussPdf x) * mehlerK s y x := by
    ext s
    have h := mehlerK_reversibility s x y
    field_simp; linarith
  have hdt : HasDerivAt (fun s => mehlerK s x y)
      ((stdGaussPdf y / stdGaussPdf x) * ouGen (fun w => mehlerK t w x) y) t := by
    rw [hrev_fun]
    exact (mehlerK_backward_pde t y x ht).const_mul _
  have hrev_y : (fun z => mehlerK t x z) =
      fun z => ((stdGaussPdf x)⁻¹ * mehlerK t z x) * stdGaussPdf z := by
    ext z
    have h := mehlerK_reversibility t x z
    field_simp; linarith
  have hdiff_k : ∀ z : ℝ, DifferentiableAt ℝ (fun w => mehlerK t w x) z := by
    intro z
    have hv : 0 < 1 - Real.exp (-2 * t) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
    unfold mehlerK
    fun_prop (disch := positivity)
  have hdiff_dk : DifferentiableAt ℝ (deriv (fun w => mehlerK t w x)) y := by
    let r := Real.exp (-t)
    let v := 1 - Real.exp (-2 * t)
    have hv : 0 < v := by dsimp [v]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
    have hderiv_eq : deriv (fun w => mehlerK t w x) =
        fun z => (r * (x - r * z) / v) * mehlerK t z x := by
      ext z
      have h1 : HasDerivAt (fun w : ℝ => x - r * w) (-r) z :=
        ((hasDerivAt_const z x).sub ((hasDerivAt_id z).const_mul r)).congr_deriv (by ring)
      have h2 := ((h1.pow 2).neg).div_const (2 * v)
      exact (((Real.hasDerivAt_exp _).comp z h2).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹).congr_deriv
        (by unfold mehlerK; dsimp [v, r]; field_simp) |>.deriv
    rw [hderiv_eq]
    exact (by fun_prop (disch := positivity) : DifferentiableAt ℝ (fun z => r * (x - r * z) / v) y).mul (hdiff_k y)
  have hfp := fpGen_mul_stdGaussPdf
    (f := fun z => (stdGaussPdf x)⁻¹ * mehlerK t z x)
    (fun z => (hdiff_k z).const_mul _)
    (by
      have : deriv (fun z => (stdGaussPdf x)⁻¹ * mehlerK t z x) =
          fun z => (stdGaussPdf x)⁻¹ * deriv (fun w => mehlerK t w x) z :=
        funext fun z => deriv_const_mul _ (hdiff_k z)
      rw [this]; exact hdiff_dk.const_mul _)
  have hou_scale : ouGen (fun z => (stdGaussPdf x)⁻¹ * mehlerK t z x) y =
      (stdGaussPdf x)⁻¹ * ouGen (fun w => mehlerK t w x) y := by
    unfold ouGen
    have hd1 : deriv (fun z => (stdGaussPdf x)⁻¹ * mehlerK t z x) =
        fun z => (stdGaussPdf x)⁻¹ * deriv (fun w => mehlerK t w x) z :=
      funext fun z => deriv_const_mul _ (hdiff_k z)
    rw [hd1, deriv_const_mul _ hdiff_dk]; ring
  refine hdt.congr_deriv ?_
  rw [hrev_y, hfp, hou_scale]; field_simp

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`ou_fokker_planck_hermite_and_mehler`)**:
1. Probabilists' Hermite Appell derivative, OU eigenfunction `L H_n = -n H_n`, and Fokker–Planck
   duality `L* (f γ) = (L f) γ` (`L* γ = 0`, `L* (H_n γ) = -n H_n γ`).
2. Exact `L²(γ)` orthogonality and norm `∫ H_m H_n γ = δ_{mn} n!`.
3. Mehler kernel normalization, reversibility, Chapman–Kolmogorov semigroup property, exact
   Kolmogorov backward PDE `∂_t K = L_x K`, and forward Fokker–Planck PDE `∂_t K = L*_y K`.
4. Exact eigenfunction decay `P_t H_n = e^{-nt} H_n`, `L²(γ)` spectral-gap decay `e^{-t}` on
   any mean-zero finite Hermite expansion, and general `L²(γ)` contraction. -/
theorem ou_fokker_planck_hermite_and_mehler :
    -- (1) Hermite Appell derivative, OU eigenfunction, and Fokker–Planck duality
    (∀ n : ℕ, (hermiteProb (n + 1)).derivative = (n + 1 : ℝ) • hermiteProb n) ∧
    (∀ n : ℕ, ∀ x : ℝ,
      ouGen (fun y => (hermiteProb n).eval y) x = -(n : ℝ) * (hermiteProb n).eval x) ∧
    (∀ f : ℝ → ℝ, ∀ x : ℝ,
      (∀ y, DifferentiableAt ℝ f y) → DifferentiableAt ℝ (deriv f) x →
      fpGen (fun y => f y * stdGaussPdf y) x = ouGen f x * stdGaussPdf x) ∧
    (∀ n : ℕ, ∀ x : ℝ,
      fpGen (fun y => (hermiteProb n).eval y * stdGaussPdf y) x =
        -(n : ℝ) * ((hermiteProb n).eval x * stdGaussPdf x)) ∧
    -- (2) Exact L²(γ) orthogonality and normalization
    (∀ m n : ℕ,
      ∫ x : ℝ, (hermiteProb m).eval x * (hermiteProb n).eval x * stdGaussPdf x =
        if m = n then (Nat.factorial n : ℝ) else 0) ∧
    -- (3) Mehler kernel normalization, reversibility, semigroup, backward & forward PDEs
    (∀ t x : ℝ, 0 < t → ∫ y : ℝ, mehlerK t x y = 1) ∧
    (∀ t x y : ℝ, stdGaussPdf x * mehlerK t x y = stdGaussPdf y * mehlerK t y x) ∧
    (∀ s t x z : ℝ, 0 < s → 0 < t →
      ∫ y : ℝ, mehlerK s x y * mehlerK t y z = mehlerK (s + t) x z) ∧
    (∀ t x y : ℝ, 0 < t →
      HasDerivAt (fun s => mehlerK s x y) (ouGen (fun z => mehlerK t z y) x) t ∧
      HasDerivAt (fun s => mehlerK s x y) (fpGen (fun z => mehlerK t x z) y) t) ∧
    -- (4) Exact eigenfunction decay, spectral-gap e^{-t} decay, and general L²(γ) contraction
    (∀ t : ℝ, 0 < t → ∀ n : ℕ, ∀ x : ℝ,
      ouSemigroup t (fun y => (hermiteProb n).eval y) x =
        Real.exp (-(n : ℝ) * t) * (hermiteProb n).eval x) ∧
    (∀ t : ℝ, 0 < t → ∀ N : ℕ, ∀ c : ℕ → ℝ, c 0 = 0 →
      let f := fun x : ℝ => ∑ k ∈ Finset.range (N + 1), c k * (hermiteProb k).eval x
      (∫ x : ℝ, (ouSemigroup t f x) ^ 2 * stdGaussPdf x) ≤
        Real.exp (-2 * t) * ∫ x : ℝ, (f x) ^ 2 * stdGaussPdf x) ∧
    (∀ t : ℝ, 0 < t → ∀ f : ℝ → ℝ, AEStronglyMeasurable f volume →
      Integrable (fun x : ℝ => (f x) ^ 2 * stdGaussPdf x) →
      (∫ x : ℝ, (ouSemigroup t f x) ^ 2 * stdGaussPdf x) ≤
        ∫ x : ℝ, (f x) ^ 2 * stdGaussPdf x) := by
  refine ⟨hermiteProb_deriv_succ, hermiteProb_ou_eigen,
    fun f x h1 h2 => fpGen_mul_stdGaussPdf h1 h2, ?_, hermite_orth_aux,
    fun t x ht => (mehlerK_norm_and_shift t x ht).2, mehlerK_reversibility,
    mehlerK_semigroup_aux, fun t x y ht => ⟨mehlerK_backward_pde t x y ht, mehlerK_forward_pde t x y ht⟩,
    ouSemigroup_hermite_aux, ?_, ?_⟩
  · intro n x
    rw [fpGen_mul_stdGaussPdf (fun y => (hermiteProb n).differentiableAt)
      (by
        have hd : deriv (fun y => (hermiteProb n).eval y) = fun y => (hermiteProb n).derivative.eval y :=
          funext fun y => (hermiteProb n).hasDerivAt y |>.deriv
        rw [hd]; exact (hermiteProb n).derivative.differentiableAt),
      hermiteProb_ou_eigen]; ring
  · -- Spectral gap on mean-zero finite Hermite expansions
    intro t ht N c hc0
    dsimp only
    have hlin : ∀ (a : ℕ → ℝ) (x : ℝ),
        ouSemigroup t (fun y => ∑ k ∈ Finset.range (N + 1), a k * (hermiteProb k).eval y) x =
          ∑ k ∈ Finset.range (N + 1), (a k * Real.exp (-(k : ℝ) * t)) * (hermiteProb k).eval x := by
      intro a x
      unfold ouSemigroup
      have heq : (fun y => mehlerK t x y * ∑ k ∈ Finset.range (N + 1), a k * (hermiteProb k).eval y) =
          fun y => ∑ k ∈ Finset.range (N + 1), a k * (mehlerK t x y * (hermiteProb k).eval y) := by
        ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [heq, integral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul]
        have h := ouSemigroup_hermite_aux t ht k x
        unfold ouSemigroup at h; rw [h]; ring
      · intro k _
        have h := (mehlerK_poly_ibp t x ht (hermiteProb k)).1
        exact (h.congr (ae_of_all _ fun y => by ring)).const_mul (a k)
    have hparseval : ∀ a : ℕ → ℝ,
        ∫ x : ℝ, (∑ k ∈ Finset.range (N + 1), a k * (hermiteProb k).eval x) ^ 2 * stdGaussPdf x =
          ∑ k ∈ Finset.range (N + 1), (a k) ^ 2 * (Nat.factorial k : ℝ) := by
      intro a
      have hexp : (fun x => (∑ k ∈ Finset.range (N + 1), a k * (hermiteProb k).eval x) ^ 2 * stdGaussPdf x) =
          fun x => ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            (a i * a j) * ((hermiteProb i).eval x * (hermiteProb j).eval x * stdGaussPdf x) := by
        ext x; rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, integral_finset_sum]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_finset_sum]
        · trans ∑ j ∈ Finset.range (N + 1),
              if i = j then (a i) ^ 2 * (Nat.factorial j : ℝ) else 0
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_const_mul, hermite_orth_aux i j]
            split_ifs with h
            · subst h; ring
            · ring
          · simp [hi]
        · intro j _
          exact ((poly_stdGaussPdf_integrable (hermiteProb i * hermiteProb j)).congr
            (ae_of_all _ fun x => by simp [Polynomial.eval_mul])).const_mul _
      · intro i _
        refine integrable_finset_sum _ fun j _ => ?_
        exact ((poly_stdGaussPdf_integrable (hermiteProb i * hermiteProb j)).congr
          (ae_of_all _ fun x => by simp [Polynomial.eval_mul])).const_mul _
    have hfun : (fun x => (ouSemigroup t (fun y => ∑ k ∈ Finset.range (N + 1), c k * (hermiteProb k).eval y) x) ^ 2 * stdGaussPdf x) =
        fun x => (∑ k ∈ Finset.range (N + 1), (c k * Real.exp (-(k : ℝ) * t)) * (hermiteProb k).eval x) ^ 2 * stdGaussPdf x := by
      ext x; rw [hlin c x]
    rw [hfun, hparseval, hparseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    cases k with
    | zero => simp [hc0]
    | succ j =>
      have hle : Real.exp (-((j + 1 : ℕ) : ℝ) * t) ^ 2 ≤ Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
      calc (c (j + 1) * Real.exp (-((j + 1 : ℕ) : ℝ) * t)) ^ 2 * (Nat.factorial (j + 1) : ℝ)
          = Real.exp (-((j + 1 : ℕ) : ℝ) * t) ^ 2 * ((c (j + 1)) ^ 2 * (Nat.factorial (j + 1) : ℝ)) := by ring
        _ ≤ Real.exp (-2 * t) * ((c (j + 1)) ^ 2 * (Nat.factorial (j + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
  · -- General L²(γ) contraction via pointwise Cauchy–Schwarz + Tonelli/Fubini
    intro t ht f hmeas hf2
    have hK_nn : ∀ x y : ℝ, 0 ≤ mehlerK t x y := fun x y => by unfold mehlerK; positivity
    have hγ_nn : ∀ x : ℝ, 0 ≤ stdGaussPdf x := fun x => by unfold stdGaussPdf; positivity
    have hprod_int : Integrable (fun p : ℝ × ℝ => stdGaussPdf p.1 * mehlerK t p.1 p.2 * (f p.2) ^ 2)
        (volume.prod volume) := by
      have hmeas_p : AEStronglyMeasurable
          (fun p : ℝ × ℝ => stdGaussPdf p.1 * mehlerK t p.1 p.2 * (f p.2) ^ 2)
          (volume.prod volume) := by
        have h1 : Continuous (fun p : ℝ × ℝ => stdGaussPdf p.1 * mehlerK t p.1 p.2) := by
          have hv : 0 < 1 - Real.exp (-2 * t) := by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
          unfold stdGaussPdf mehlerK; fun_prop (disch := positivity)
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => (f p.2) ^ 2) (volume.prod volume) :=
          (hmeas.pow 2).comp_snd
        exact h1.aestronglyMeasurable.mul h2
      rw [integrable_prod_iff' hmeas_p]
      refine ⟨ae_of_all _ fun y => ?_, ?_⟩
      · have heq : (fun x => stdGaussPdf x * mehlerK t x y * (f y) ^ 2) =
            fun x => ((f y) ^ 2 * stdGaussPdf y) * mehlerK t y x := by
          ext x; rw [mehlerK_reversibility t x y]; ring
        rw [heq]
        exact ((mehlerK_poly_ibp t y ht 1).1.congr (ae_of_all _ fun x => by simp)).const_mul _
      · refine hf2.congr (ae_of_all _ fun y => ?_)
        dsimp only
        have heq : (fun x => ‖stdGaussPdf x * mehlerK t x y * (f y) ^ 2‖) =
            fun x => ((f y) ^ 2 * stdGaussPdf y) * mehlerK t y x := by
          ext x
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hγ_nn x, hK_nn x y, sq_nonneg (f y)]),
            mehlerK_reversibility t x y]; ring
        rw [heq, integral_const_mul, (mehlerK_norm_and_shift t y ht).2, mul_one]
    have hpt_int : ∀ᵐ x : ℝ ∂volume, Integrable (fun y : ℝ => mehlerK t x y * (f y) ^ 2) volume := by
      have h := (integrable_prod_iff hprod_int.aestronglyMeasurable).mp hprod_int |>.1
      refine h.mono fun x hx => ?_
      have hγ_pos : 0 < stdGaussPdf x := by unfold stdGaussPdf; positivity
      exact (hx.const_mul (stdGaussPdf x)⁻¹).congr (ae_of_all _ fun y => by field_simp)
    have hcs_ae : ∀ᵐ x : ℝ ∂volume,
        (ouSemigroup t f x) ^ 2 * stdGaussPdf x ≤
          ∫ y : ℝ, stdGaussPdf x * mehlerK t x y * (f y) ^ 2 := by
      refine hpt_int.mono fun x hfx2 => ?_
      have hnorm : ∫ y : ℝ, mehlerK t x y = 1 := (mehlerK_norm_and_shift t x ht).2
      have hK_int : Integrable (fun y : ℝ => mehlerK t x y) :=
        (mehlerK_poly_ibp t x ht 1).1.congr (ae_of_all _ fun y => by simp)
      have hf1_int : Integrable (fun y : ℝ => mehlerK t x y * f y) := by
        refine ((hK_int.add hfx2).const_mul (1 / 2 : ℝ)).mono' ?_ (ae_of_all _ fun y => ?_)
        · have hKc : Continuous (mehlerK t x) := by
            have hv : 0 < 1 - Real.exp (-2 * t) := by
              linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
            unfold mehlerK; fun_prop (disch := positivity)
          exact hKc.aestronglyMeasurable.mul hmeas
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn x y)]
          have h1 : |f y| ≤ (1 + (f y) ^ 2) / 2 := by
            have hsq := sq_nonneg (|f y| - 1)
            have habs : |f y| ^ 2 = (f y) ^ 2 := sq_abs (f y)
            nlinarith
          dsimp only [Pi.add_apply]; nlinarith [hK_nn x y, h1]
      let c := ouSemigroup t f x
      have hnn : 0 ≤ ∫ y : ℝ, mehlerK t x y * (f y - c) ^ 2 :=
        integral_nonneg fun y => mul_nonneg (hK_nn x y) (sq_nonneg _)
      have hsub : (fun y => mehlerK t x y * (f y - c) ^ 2) =
          fun y => (mehlerK t x y * (f y) ^ 2 - (2 * c) * (mehlerK t x y * f y)) +
            c ^ 2 * mehlerK t x y := by ext y; ring
      have hsub_int : Integrable (fun y => mehlerK t x y * (f y) ^ 2 - (2 * c) * (mehlerK t x y * f y)) :=
        hfx2.sub (hf1_int.const_mul (2 * c))
      rw [hsub, integral_add hsub_int (hK_int.const_mul (c ^ 2)),
        integral_sub hfx2 (hf1_int.const_mul (2 * c)), integral_const_mul, integral_const_mul, hnorm] at hnn
      have hc_eq : ∫ y : ℝ, mehlerK t x y * f y = c := rfl
      rw [hc_eq] at hnn
      have hsq_le : c ^ 2 ≤ ∫ y : ℝ, mehlerK t x y * (f y) ^ 2 := by nlinarith
      have hpull : (∫ y : ℝ, stdGaussPdf x * mehlerK t x y * (f y) ^ 2) =
          stdGaussPdf x * ∫ y : ℝ, mehlerK t x y * (f y) ^ 2 := by
        rw [← integral_const_mul]; congr 1; ext y; ring
      rw [hpull]; nlinarith [hγ_nn x]
    have hlhs_int : Integrable (fun x : ℝ => (ouSemigroup t f x) ^ 2 * stdGaussPdf x) := by
      refine hprod_int.integral_prod_left.mono' ?_ (hcs_ae.mono fun x hx => ?_)
      · have hKc : Continuous (fun p : ℝ × ℝ => mehlerK t p.1 p.2) := by
          have hv : 0 < 1 - Real.exp (-2 * t) := by
            linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
          unfold mehlerK; fun_prop (disch := positivity)
        have hP : AEStronglyMeasurable (ouSemigroup t f) volume :=
          (hKc.aestronglyMeasurable.mul hmeas.comp_snd).integral_prod_right'
        exact (hP.pow 2).mul (by unfold stdGaussPdf; fun_prop : Continuous stdGaussPdf).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [hγ_nn x, sq_nonneg (ouSemigroup t f x)])]
        exact hx
    calc ∫ x : ℝ, (ouSemigroup t f x) ^ 2 * stdGaussPdf x
        ≤ ∫ x : ℝ, ∫ y : ℝ, stdGaussPdf x * mehlerK t x y * (f y) ^ 2 :=
          integral_mono_ae hlhs_int hprod_int.integral_prod_left hcs_ae
      _ = ∫ y : ℝ, ∫ x : ℝ, stdGaussPdf x * mehlerK t x y * (f y) ^ 2 :=
          integral_integral_swap hprod_int
      _ = ∫ y : ℝ, (f y) ^ 2 * stdGaussPdf y := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          have heq : (fun x => stdGaussPdf x * mehlerK t x y * (f y) ^ 2) =
              fun x => ((f y) ^ 2 * stdGaussPdf y) * mehlerK t y x := by
            ext x; rw [mehlerK_reversibility t x y]; ring
          rw [heq, integral_const_mul, (mehlerK_norm_and_shift t y ht).2, mul_one]

/-! ## Section 3: Birth–Death, Gambler's Ruin, Jackson Product-Form & Ehrenfest Urn -/

/-- Unnormalized finite birth–death product weight `w_k = ∏_{i < k} (λ_i / μ_i)`. -/
noncomputable def bdWeight {N : ℕ} (lam mu : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∏ i : Fin N, if (i : ℕ) < (k : ℕ) then lam i / mu i else 1

/-- Gambler's ruin absorption probability at `N` starting from `k` (`0 < p < 1`). -/
noncomputable def gamblerProb (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if p = 1 / 2 then (k : ℝ) / (N : ℝ)
  else (1 - ((1 - p) / p) ^ k) / (1 - ((1 - p) / p) ^ N)

/-- Gambler's ruin expected time to reach `{0, N}` starting from `k`. -/
noncomputable def gamblerTime (N : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  if p = 1 / 2 then (k : ℝ) * ((N : ℝ) - (k : ℝ))
  else (1 / (1 - 2 * p)) * ((k : ℝ) - (N : ℝ) * gamblerProb N p k)

/-- Jackson (1957) product-form stationary distribution reusing `D51.mm1Pi`. -/
def jacksonPi {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) : ℝ :=
  ∏ i : Fin M, D51.mm1Pi (ρ i) (n i)

/-- Increment queue `i` by 1 job. -/
def incState {M : ℕ} (n : Fin M → ℕ) (i : Fin M) : Fin M → ℕ :=
  Function.update n i (n i + 1)

/-- Decrement queue `i` by 1 job (truncated at 0). -/
def decState {M : ℕ} (n : Fin M → ℕ) (i : Fin M) : Fin M → ℕ :=
  Function.update n i (n i - 1)

/-- Pre-transfer state `n + e_i - e_j` that jumps to `n` when a job routes `i → j`. -/
def shiftState {M : ℕ} (n : Fin M → ℕ) (i j : Fin M) : Fin M → ℕ :=
  incState (decState n j) i

/-- Ehrenfest urn transition matrix on `{0, 1, ..., N}` (`N ≥ 1`). -/
noncomputable def ehrenfestP (N : ℕ) (k j : Fin (N + 1)) : ℝ :=
  if (j : ℕ) = (k : ℕ) + 1 then ((N - (k : ℕ) : ℕ) : ℝ) / (N : ℝ)
  else if (k : ℕ) = (j : ℕ) + 1 then ((k : ℕ) : ℝ) / (N : ℝ)
  else 0

/-- Ehrenfest Binomial stationary distribution `π(k) = C(N, k) / 2^N`. -/
noncomputable def ehrenfestPi (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (Nat.choose N (k : ℕ) : ℝ) / (2 : ℝ) ^ N

private lemma hasSum_prod_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y)
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : α × β => f p.1 * g p.2) (a * b) := by
  classical
  have hsum : Summable (fun p : α × β => f p.1 * g p.2) := by
    refine summable_of_sum_le (c := a * b) (fun p => mul_nonneg (hf_nn p.1) (hg_nn p.2)) ?_
    intro s
    calc ∑ p ∈ s, f p.1 * g p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f p.1 * g p.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (hf_nn p.1) (hg_nn p.2))
            intro p hp
            exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      _ = (∑ x ∈ s.image Prod.fst, f x) * (∑ y ∈ s.image Prod.snd, g y) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => by dsimp only; rw [← Finset.mul_sum]
      _ ≤ a * b := by
            exact mul_le_mul (hf.summable.sum_le_tsum _ (fun x _ => hf_nn x) |>.trans_eq hf.tsum_eq)
              (hg.summable.sum_le_tsum _ (fun y _ => hg_nn y) |>.trans_eq hg.tsum_eq)
              (Finset.sum_nonneg fun y _ => hg_nn y)
              (hf.nonneg hf_nn)
  have htsum : ∑' p : α × β, f p.1 * g p.2 = a * b := by
    rw [hsum.tsum_prod' (fun x => hg.summable.mul_left (f x))]
    simp_rw [tsum_mul_left, hg.tsum_eq, tsum_mul_right, hf.tsum_eq]
  exact htsum ▸ hsum.hasSum

private lemma mm1Pi_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) : 0 ≤ D51.mm1Pi ρ n := by
  unfold D51.mm1Pi
  exact mul_nonneg (by linarith) (pow_nonneg h0 n)

private lemma hasSum_mm1Pi {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : HasSum (D51.mm1Pi ρ) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ)
  have hne : 1 - ρ ≠ 0 := by linarith
  rwa [mul_inv_cancel₀ hne] at h

private lemma hasSum_jacksonPi {M : ℕ} (ρ : Fin M → ℝ) (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i < 1) :
    HasSum (jacksonPi ρ) 1 := by
  induction M with
  | zero =>
    have h := hasSum_fintype (jacksonPi ρ)
    simpa [jacksonPi] using h
  | succ m ih =>
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hprod := hasSum_prod_of_nonneg
      (fun k : ℕ => mm1Pi_nonneg (hρ 0).1 (hρ 0).2 k)
      (fun (n : Fin m → ℕ) => Finset.prod_nonneg fun i _ => mm1Pi_nonneg (hρ i.succ).1 (hρ i.succ).2 (n i))
      (hasSum_mm1Pi (hρ 0).1 (hρ 0).2)
      (ih (fun i => ρ i.succ) (fun i => hρ i.succ))
    rw [mul_one] at hprod
    refine (e.hasSum_iff (f := jacksonPi ρ)).mp ?_
    refine hprod.congr_fun fun p => ?_
    simp only [Function.comp_apply, jacksonPi, Fin.prod_univ_succ, e, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ]

private lemma jacksonPi_inc {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) (i : Fin M) :
    jacksonPi ρ (incState n i) = ρ i * jacksonPi ρ n := by
  unfold jacksonPi incState
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ k ∈ Finset.univ.erase i, D51.mm1Pi (ρ k) (Function.update n i (n i + 1) k) =
      ∏ k ∈ Finset.univ.erase i, D51.mm1Pi (ρ k) (n k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hrest, Function.update_self]
  unfold D51.mm1Pi; rw [pow_succ]; ring

private lemma jacksonPi_dec_mul {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) (i : Fin M)
    (hni : 0 < n i) :
    ρ i * jacksonPi ρ (decState n i) = jacksonPi ρ n := by
  have hinc : incState (decState n i) i = n := by
    ext k; by_cases hk : k = i
    · subst hk; simp [incState, decState]; omega
    · simp [incState, decState, hk]
  rw [← jacksonPi_inc ρ (decState n i) i, hinc]

private lemma jacksonPi_shift_mul {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) (i j : Fin M)
    (hnj : 0 < n j) :
    ρ j * jacksonPi ρ (shiftState n i j) = ρ i * jacksonPi ρ n := by
  unfold shiftState
  rw [jacksonPi_inc ρ (decState n j) i,
    show ρ j * (ρ i * jacksonPi ρ (decState n j)) = ρ i * (ρ j * jacksonPi ρ (decState n j)) by ring,
    jacksonPi_dec_mul ρ n j hnj]

private lemma jacksonPi_eq_zero_of_rho_zero {M : ℕ} (ρ : Fin M → ℝ) (n : Fin M → ℕ) (j : Fin M)
    (hρ0 : ρ j = 0) (hnj : 0 < n j) : jacksonPi ρ n = 0 := by
  unfold jacksonPi
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  unfold D51.mm1Pi
  rw [hρ0, zero_pow hnj.ne', mul_zero]

private lemma card_hammingWeight_eq {N k : ℕ} :
    (Finset.univ.filter fun x : Fin N → Bool => D45.hammingWeight x = k).card = Nat.choose N k := by
  have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card = Nat.choose N k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij (fun x _ => Finset.univ.filter fun j : Fin N => x j = true) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ heq
    ext j
    have hj : (x₁ j = true) ↔ (x₂ j = true) := by
      have := Finset.ext_iff.mp heq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
    cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp_all
  · intro S hS
    refine ⟨fun j => decide (j ∈ S), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, D45.hammingWeight, decide_eq_true_eq]
      have : (Finset.univ.filter fun j : Fin N => j ∈ S) = S := by ext j; simp
      rw [this]; exact (Finset.mem_powersetCard.mp hS).2
    · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

private lemma cube_sum_of_weight {N : ℕ} (g : ℕ → ℝ) :
    ∑ x : Fin N → Bool, g (D45.hammingWeight x) =
      ∑ k : Fin (N + 1), (Nat.choose N (k : ℕ) : ℝ) * g (k : ℕ) := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)),
      (⟨D45.hammingWeight x, Nat.lt_succ_of_le (by
        calc D45.hammingWeight x = (Finset.univ.filter fun j : Fin N => x j = true).card := rfl
          _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := Fintype.card_fin N)⟩ : Fin (N + 1)) ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool =>
      (⟨D45.hammingWeight x, Nat.lt_succ_of_le (by
        calc D45.hammingWeight x = (Finset.univ.filter fun j : Fin N => x j = true).card := rfl
          _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := Fintype.card_fin N)⟩ : Fin (N + 1)) = k), g (D45.hammingWeight x) =
      ∑ _x ∈ Finset.univ.filter (fun x : Fin N → Bool => D45.hammingWeight x = (k : ℕ)),
        g (k : ℕ) := by
    refine Finset.sum_congr (by ext x; simp [Fin.ext_iff]) fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq]

private lemma ehrenfest_walsh_spectral_gap {N : ℕ} (hN : 1 ≤ N) (f : Fin (N + 1) → ℝ) :
    (2 / (N : ℝ)) * D45.piVar (ehrenfestPi N) f ≤
      D45.dirichlet (ehrenfestP N) (ehrenfestPi N) f := by
  let unif : (Fin N → Bool) → ℝ := fun _ => 1 / (2 : ℝ) ^ N
  let toFin : (Fin N → Bool) → Fin (N + 1) := fun x =>
    ⟨D45.hammingWeight x, Nat.lt_succ_of_le (by
      calc D45.hammingWeight x = (Finset.univ.filter fun j : Fin N => x j = true).card := rfl
        _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := Fintype.card_fin N)⟩
  let F : (Fin N → Bool) → ℝ := fun x => f (toFin x)
  have hmean : D45.piMean (ehrenfestPi N) f = D45.piMean unif F := by
    unfold D45.piMean unif ehrenfestPi F
    have h := cube_sum_of_weight (N := N) (fun k => if hk : k < N + 1 then f ⟨k, hk⟩ else 0)
    have hlhs : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * f (toFin x) =
        (1 / (2 : ℝ) ^ N) * ∑ x : Fin N → Bool, (if hk : D45.hammingWeight x < N + 1 then f ⟨D45.hammingWeight x, hk⟩ else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        have hk : D45.hammingWeight x < N + 1 := (toFin x).isLt
        simp [toFin, hk]
    rw [hlhs, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]; ring
  have hvar : D45.piVar (ehrenfestPi N) f = D45.piVar unif F := by
    unfold D45.piVar; rw [hmean]
    unfold unif ehrenfestPi F
    have h := cube_sum_of_weight (N := N) (fun k => if hk : k < N + 1 then (f ⟨k, hk⟩ - D45.piMean (fun _ => 1 / (2 : ℝ) ^ N) (fun x => f (toFin x))) ^ 2 else 0)
    have hlhs : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * (f (toFin x) - D45.piMean (fun _ => 1 / (2 : ℝ) ^ N) (fun x => f (toFin x))) ^ 2 =
        (1 / (2 : ℝ) ^ N) * ∑ x : Fin N → Bool, (if hk : D45.hammingWeight x < N + 1 then (f ⟨D45.hammingWeight x, hk⟩ - D45.piMean (fun _ => 1 / (2 : ℝ) ^ N) (fun x => f (toFin x))) ^ 2 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
        have hk : D45.hammingWeight x < N + 1 := (toFin x).isLt
        simp [toFin, hk]
    rw [hlhs, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by simp [k.isLt]; ring
  -- Link `D45.dirichlet ehrenfestP` to `2 * D45.dirichlet cubeLazyKernel`.
  have hdir_eq : D45.dirichlet (ehrenfestP N) (ehrenfestPi N) f =
      2 * D45.dirichlet (D45.cubeLazyKernel N) unif F := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hinner : ∀ x : Fin N → Bool,
        ∑ y : Fin N → Bool, D45.cubeLazyKernel N x y * (F x - F y) ^ 2 =
          (1 / 2 : ℝ) * ∑ j : Fin (N + 1), ehrenfestP N (toFin x) j * (f (toFin x) - f j) ^ 2 := by
      intro x
      let flip : Fin N → (Fin N → Bool) := fun i => Function.update x i (!x i)
      have hdist1 : ∀ y : Fin N → Bool, D45.hammingDist x y = 1 ↔ ∃ i : Fin N, y = flip i := by
        intro y; constructor
        · intro h1
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          refine ⟨i, funext fun r => ?_⟩
          by_cases hr : r = i
          · subst hr
            have hm : r ∈ Finset.univ.filter (fun t => x t ≠ y t) := by rw [hi]; simp
            have hne := (Finset.mem_filter.mp hm).2
            simp only [flip, Function.update_self]
            cases h1x : x r <;> cases h2y : y r <;> simp_all
          · have hm : r ∉ Finset.univ.filter (fun t => x t ≠ y t) := by rw [hi]; simp [hr]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
            simp [flip, Function.update_of_ne hr, hm]
        · rintro ⟨i, rfl⟩
          unfold D45.hammingDist
          have hset : Finset.univ.filter (fun r : Fin N => x r ≠ flip i r) = {i} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hr : r = i
            · subst hr; simp [flip]
            · simp [flip, hr]
          rw [hset, Finset.card_singleton]
      have hinj : Function.Injective flip := fun i j hij => by
        by_contra hne
        have := congrFun hij i; simp [flip, Function.update_of_ne hne] at this
      have hsum_nb : ∑ y : Fin N → Bool, D45.cubeLazyKernel N x y * (F x - F y) ^ 2 =
          (1 / (2 * (N : ℝ))) * ∑ i : Fin N, (F x - F (flip i)) ^ 2 := by
        have h1 : ∑ y : Fin N → Bool, D45.cubeLazyKernel N x y * (F x - F y) ^ 2 =
            ∑ y ∈ Finset.univ.filter (fun y => D45.hammingDist x y = 1),
              (1 / (2 * (N : ℝ))) * (F x - F y) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => D45.hammingDist x y = 1)]
          have hzero : ∑ y ∈ Finset.univ.filter (fun y => ¬D45.hammingDist x y = 1),
              D45.cubeLazyKernel N x y * (F x - F y) ^ 2 = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have hne := (Finset.mem_filter.mp hy).2
              by_cases hxy : x = y
              · subst hxy; simp
              · simp [D45.cubeLazyKernel, hxy, hne]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun y hy => ?_
          have h1d := (Finset.mem_filter.mp hy).2
          have hxy : x ≠ y := by rintro rfl; simp [D45.hammingDist] at h1d
          simp [D45.cubeLazyKernel, hxy, h1d]
        have hset : Finset.univ.filter (fun y : Fin N → Bool => D45.hammingDist x y = 1) =
            Finset.univ.image flip := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact (hdist1 y).trans (by constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩)
        rw [h1, hset, Finset.sum_image (fun i _ j _ h => hinj h), Finset.mul_sum]
      rw [hsum_nb]
      -- Split `i : Fin N` by `x i = false` (weight + 1) vs `x i = true` (weight - 1).
      have hw_false : ∀ i : Fin N, x i = false → D45.hammingWeight (flip i) = D45.hammingWeight x + 1 := by
        intro i hi
        unfold D45.hammingWeight
        have hset : Finset.univ.filter (fun r : Fin N => flip i r = true) =
            insert i (Finset.univ.filter fun r : Fin N => x r = true) := by
          ext r; by_cases hr : r = i
          · subst hr; simp [flip, hi]
          · simp [flip, hr]
        have hni : i ∉ Finset.univ.filter (fun r : Fin N => x r = true) := by simp [hi]
        rw [hset, Finset.card_insert_of_notMem hni]
      have hw_true : ∀ i : Fin N, x i = true → D45.hammingWeight (flip i) + 1 = D45.hammingWeight x := by
        intro i hi
        unfold D45.hammingWeight
        have hset : Finset.univ.filter (fun r : Fin N => x r = true) =
            insert i (Finset.univ.filter fun r : Fin N => flip i r = true) := by
          ext r; by_cases hr : r = i
          · subst hr; simp [flip, hi]
          · simp [flip, hr]
        have hni : i ∉ Finset.univ.filter (fun r : Fin N => flip i r = true) := by simp [flip, hi]
        rw [hset, Finset.card_insert_of_notMem hni]
      have hsplit_i : ∑ i : Fin N, (F x - F (flip i)) ^ 2 =
          ((N - D45.hammingWeight x : ℕ) : ℝ) *
            (if hk : D45.hammingWeight x + 1 < N + 1 then (f (toFin x) - f ⟨D45.hammingWeight x + 1, hk⟩) ^ 2 else 0) +
          (D45.hammingWeight x : ℝ) *
            (if hk : 0 < D45.hammingWeight x then (f (toFin x) - f ⟨D45.hammingWeight x - 1, Nat.lt_trans (Nat.sub_lt hk zero_lt_one) (toFin x).isLt⟩) ^ 2 else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => x i = false)]
        have hcF : (Finset.univ.filter fun i : Fin N => x i = false).card = N - D45.hammingWeight x := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N))) (fun i => x i = false)
          have hT : (Finset.univ.filter fun i : Fin N => ¬x i = false) =
              Finset.univ.filter fun i : Fin N => x i = true := by
            ext i; cases x i <;> simp
          rw [hT, Finset.card_univ, Fintype.card_fin] at htot
          unfold D45.hammingWeight; omega
        have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => x i = false), (F x - F (flip i)) ^ 2 =
            ((N - D45.hammingWeight x : ℕ) : ℝ) *
              (if hk : D45.hammingWeight x + 1 < N + 1 then (f (toFin x) - f ⟨D45.hammingWeight x + 1, hk⟩) ^ 2 else 0) := by
          trans ∑ _i ∈ Finset.univ.filter (fun i : Fin N => x i = false),
              (if hk : D45.hammingWeight x + 1 < N + 1 then (f (toFin x) - f ⟨D45.hammingWeight x + 1, hk⟩) ^ 2 else 0)
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hfi := (Finset.mem_filter.mp hi).2
            have hw := hw_false i hfi
            have hlt : D45.hammingWeight x + 1 < N + 1 := by have := (toFin (flip i)).isLt; dsimp [toFin] at this; omega
            simp only [F, hlt, ↓reduceDIte]
            rw [show toFin (flip i) = ⟨D45.hammingWeight x + 1, hlt⟩ from Fin.ext hw]
          · rw [Finset.sum_const, nsmul_eq_mul, hcF]
        have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬x i = false), (F x - F (flip i)) ^ 2 =
            (D45.hammingWeight x : ℝ) *
              (if hk : 0 < D45.hammingWeight x then (f (toFin x) - f ⟨D45.hammingWeight x - 1, Nat.lt_trans (Nat.sub_lt hk zero_lt_one) (toFin x).isLt⟩) ^ 2 else 0) := by
          have hT : (Finset.univ.filter fun i : Fin N => ¬x i = false) =
              Finset.univ.filter fun i : Fin N => x i = true := by
            ext i; cases x i <;> simp
          rw [hT]
          trans ∑ _i ∈ Finset.univ.filter (fun i : Fin N => x i = true),
              (if hk : 0 < D45.hammingWeight x then (f (toFin x) - f ⟨D45.hammingWeight x - 1, Nat.lt_trans (Nat.sub_lt hk zero_lt_one) (toFin x).isLt⟩) ^ 2 else 0)
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hti := (Finset.mem_filter.mp hi).2
            have hw := hw_true i hti
            have hpos : 0 < D45.hammingWeight x := by omega
            simp only [F, hpos, ↓reduceDIte]
            rw [show toFin (flip i) = ⟨D45.hammingWeight x - 1, Nat.lt_trans (Nat.sub_lt hpos zero_lt_one) (toFin x).isLt⟩ from Fin.ext (by dsimp [toFin]; omega)]
          · rw [Finset.sum_const, nsmul_eq_mul]; rfl
        rw [hpart1, hpart2]
      rw [hsplit_i]
      let k := toFin x
      have hsum_j : ∑ j : Fin (N + 1), ehrenfestP N k j * (f k - f j) ^ 2 =
          (((N - (k : ℕ) : ℕ) : ℝ) / (N : ℝ)) *
            (if hk : (k : ℕ) + 1 < N + 1 then (f k - f ⟨(k : ℕ) + 1, hk⟩) ^ 2 else 0) +
          (((k : ℕ) : ℝ) / (N : ℝ)) *
            (if hk : 0 < (k : ℕ) then (f k - f ⟨(k : ℕ) - 1, by omega⟩) ^ 2 else 0) := by
        have hp_zero : ∀ j : Fin (N + 1), (j : ℕ) ≠ (k : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 →
            ehrenfestP N k j * (f k - f j) ^ 2 = 0 := fun j h1 h2 => by
          simp [ehrenfestP, h1, h2]
        by_cases hup : (k : ℕ) + 1 < N + 1 <;> by_cases hdn : 0 < (k : ℕ)
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          have hne : jup ≠ jdn := by intro h; have := congrArg Fin.val h; dsimp [jup, jdn] at this; omega
          have hred : ∑ j : Fin (N + 1), ehrenfestP N k j * (f k - f j) ^ 2 =
              ehrenfestP N k jup * (f k - f jup) ^ 2 + ehrenfestP N k jdn * (f k - f jdn) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ {jup, jdn}), Finset.sum_pair hne]
            intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact hp_zero j (fun h => hj.1 (Fin.ext h)) (fun h => hj.2 (Fin.ext (by dsimp [jdn]; omega)))
          rw [hred]
          have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
          have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
          simp only [hup, hdn, ↓reduceDIte, ehrenfestP, jup, jdn, ↓reduceIte]
          rw [if_neg h1, if_pos h2]
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          have hred : ∑ j : Fin (N + 1), ehrenfestP N k j * (f k - f j) ^ 2 =
              ehrenfestP N k jup * (f k - f jup) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ {jup}), Finset.sum_singleton]
            intro j _ hj
            simp only [Finset.mem_singleton] at hj
            exact hp_zero j (fun h => hj (Fin.ext h)) (by omega)
          rw [hred]; simp [hup, hdn, ehrenfestP, jup]
        · let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          have hred : ∑ j : Fin (N + 1), ehrenfestP N k j * (f k - f j) ^ 2 =
              ehrenfestP N k jdn * (f k - f jdn) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ {jdn}), Finset.sum_singleton]
            intro j _ hj
            simp only [Finset.mem_singleton] at hj
            exact hp_zero j (by omega) (fun h => hj (Fin.ext (by dsimp [jdn]; omega)))
          rw [hred]
          have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
          have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
          simp only [hup, hdn, ↓reduceDIte, ehrenfestP, jdn]
          rw [if_neg h1, if_pos h2]; simp
        · omega
      rw [hsum_j]; field_simp; rfl
    unfold D45.dirichlet
    calc (1 / 2 : ℝ) * ∑ k : Fin (N + 1), ∑ j : Fin (N + 1), ehrenfestPi N k * ehrenfestP N k j * (f k - f j) ^ 2
        = (1 / 2 : ℝ) * ∑ k : Fin (N + 1), ehrenfestPi N k *
            ∑ j : Fin (N + 1), ehrenfestP N k j * (f k - f j) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ N) * ∑ x : Fin N → Bool,
            ∑ j : Fin (N + 1), ehrenfestP N (toFin x) j * (f (toFin x) - f j) ^ 2) := by
            congr 1
            have h := cube_sum_of_weight (N := N) (fun k =>
              if hk : k < N + 1 then ∑ j : Fin (N + 1), ehrenfestP N ⟨k, hk⟩ j * (f ⟨k, hk⟩ - f j) ^ 2 else 0)
            rw [show (∑ x : Fin N → Bool, ∑ j : Fin (N + 1), ehrenfestP N (toFin x) j * (f (toFin x) - f j) ^ 2) =
                ∑ x : Fin N → Bool, (if hk : D45.hammingWeight x < N + 1 then
                  ∑ j : Fin (N + 1), ehrenfestP N ⟨D45.hammingWeight x, hk⟩ j * (f ⟨D45.hammingWeight x, hk⟩ - f j) ^ 2 else 0)
              by refine Finset.sum_congr rfl fun x _ => by simp [toFin, (toFin x).isLt],
              h, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by
              unfold ehrenfestPi; simp [k.isLt]; ring
      _ = 2 * ((1 / 2 : ℝ) * ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
            unif x * D45.cubeLazyKernel N x y * (F x - F y) ^ 2) := by
            have hpull_u : (∑ x : Fin N → Bool, ∑ y : Fin N → Bool, unif x * D45.cubeLazyKernel N x y * (F x - F y) ^ 2) =
                (1 / (2 : ℝ) ^ N) * ∑ x : Fin N → Bool, ∑ y : Fin N → Bool, D45.cubeLazyKernel N x y * (F x - F y) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by dsimp [unif]; ring
            rw [hpull_u]
            simp_rw [hinner, ← Finset.mul_sum]
            ring
  -- Walsh–Fourier Parseval on `Fin N → Bool` using `D45.walshSign` & `D45.hypercube_walsh_mixing_and_cutoff`.
  have horth : ∀ S T : Fin N → Bool,
      ∑ x : Fin N → Bool, D45.walshSign S x * D45.walshSign T x =
        if S = T then (2 : ℝ) ^ N else 0 := by
    intro S T
    have hmul : ∀ x : Fin N → Bool, D45.walshSign S x * D45.walshSign T x =
        ∏ j : Fin N, if xor (S j) (T j) && x j then (-1 : ℝ) else 1 := fun x => by
      unfold D45.walshSign; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by cases S j <;> cases T j <;> cases x j <;> norm_num
    simp_rw [hmul]
    rw [← Fintype.prod_sum (fun j b => if xor (S j) (T j) && b then (-1 : ℝ) else 1)]
    by_cases hST : S = T
    · subst hST; simp
    · simp only [hST, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ : ∃ j, S j ≠ T j := by by_contra h; push_neg at h; exact hST (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [Fintype.sum_bool]; cases h1 : S j₀ <;> cases h2 : T j₀ <;> simp_all)
  let Fhat : (Fin N → Bool) → ℝ := fun S => (1 / (2 : ℝ) ^ N) * ∑ x : Fin N → Bool, F x * D45.walshSign S x
  have hinv : ∀ x : Fin N → Bool, F x = ∑ S : Fin N → Bool, Fhat S * D45.walshSign S x := by
    intro x
    have hsym : ∀ S y : Fin N → Bool, D45.walshSign S y * D45.walshSign S x =
        D45.walshSign y S * D45.walshSign x S := fun S y => by
      unfold D45.walshSign
      congr 1 <;> refine Finset.prod_congr rfl fun j _ => by
        cases S j <;> cases y j <;> cases x j <;> simp
    have hsum : ∑ S : Fin N → Bool, Fhat S * D45.walshSign S x =
        (1 / (2 : ℝ) ^ N) * ∑ y : Fin N → Bool, F y * ∑ S : Fin N → Bool, D45.walshSign y S * D45.walshSign x S := by
      calc ∑ S : Fin N → Bool, Fhat S * D45.walshSign S x
          = (1 / (2 : ℝ) ^ N) * ∑ S : Fin N → Bool, ∑ y : Fin N → Bool, F y * (D45.walshSign S y * D45.walshSign S x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by
                dsimp [Fhat]; rw [mul_assoc, Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun y _ => by ring
        _ = (1 / (2 : ℝ) ^ N) * ∑ y : Fin N → Bool, F y * ∑ S : Fin N → Bool, D45.walshSign y S * D45.walshSign x S := by
              congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by rw [hsym S y]
    rw [hsum]; simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
  have hparseval_l2 : ∀ g : (Fin N → Bool) → ℝ,
      let ghat := fun S : Fin N → Bool => (1 / (2 : ℝ) ^ N) * ∑ x, g x * D45.walshSign S x
      (∀ x, g x = ∑ S, ghat S * D45.walshSign S x) →
      D45.piInner unif g g = ∑ S : Fin N → Bool, (ghat S) ^ 2 := by
    intro g ghat hginv
    unfold D45.piInner unif
    have : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * g x * g x =
        (1 / (2 : ℝ) ^ N) * ∑ S : Fin N → Bool, ∑ T : Fin N → Bool,
          ghat S * ghat T * ∑ x : Fin N → Bool, D45.walshSign S x * D45.walshSign T x := by
      calc ∑ x, (1 / (2 : ℝ) ^ N) * g x * g x
          = (1 / (2 : ℝ) ^ N) * ∑ x, (∑ S, ghat S * D45.walshSign S x) * (∑ T, ghat T * D45.walshSign T x) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [← hginv x]; ring
        _ = (1 / (2 : ℝ) ^ N) * ∑ S, ∑ T, ghat S * ghat T * ∑ x, D45.walshSign S x * D45.walshSign T x := by
              congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => by
                  refine Finset.sum_congr rfl fun x _ => by ring
    rw [this]; simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by field_simp
  have hmean_zero : D45.piMean unif F = Fhat (fun _ => false) := by
    unfold D45.piMean unif; dsimp [Fhat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by simp [D45.walshSign]
  have hvar_walsh : D45.piVar unif F = ∑ S ∈ Finset.univ.erase (fun _ : Fin N => false), (Fhat S) ^ 2 := by
    have hv_eq : D45.piVar unif F = D45.piInner unif F F - (D45.piMean unif F) ^ 2 := by
      unfold D45.piVar D45.piInner D45.piMean unif
      let m := ∑ y : Fin N → Bool, (1 / (2 : ℝ) ^ N) * F y
      have h1 : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * (F x - m) ^ 2 =
          (∑ x, (1 / (2 : ℝ) ^ N) * F x * F x) - 2 * m * m +
            m ^ 2 * ∑ _x : Fin N → Bool, (1 / (2 : ℝ) ^ N) := by
        have hstep : ∀ x : Fin N → Bool,
            (1 / (2 : ℝ) ^ N) * (F x - m) ^ 2 =
              (1 / (2 : ℝ) ^ N) * F x * F x - 2 * m * ((1 / (2 : ℝ) ^ N) * F x) +
                m ^ 2 * (1 / (2 : ℝ) ^ N) := fun x => by ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [show (1 / (2 : ℝ) ^ N) * ∑ i, F i = m by dsimp only [m]; rw [Finset.mul_sum]]
      change ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * (F x - m) ^ 2 =
        (∑ x, (1 / (2 : ℝ) ^ N) * F x * F x) - m ^ 2
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp; ring
    rw [hv_eq, hparseval_l2 F hinv, hmean_zero,
      ← Finset.add_sum_erase Finset.univ (fun S => (Fhat S) ^ 2) (Finset.mem_univ (fun _ : Fin N => false))]
    ring
  -- Express `dirichlet cubeLazyKernel unif F = piInner unif F (F - P F)`.
  obtain ⟨_, hsym_c, hstoch_c, heig_c⟩ := D45.hypercube_walsh_mixing_and_cutoff.1 N hN
  have hdir_walsh : D45.dirichlet (D45.cubeLazyKernel N) unif F =
      ∑ S : Fin N → Bool, ((D45.hammingWeight S : ℝ) / (N : ℝ)) * (Fhat S) ^ 2 := by
    have hquad : D45.dirichlet (D45.cubeLazyKernel N) unif F =
        D45.piInner unif F (fun x => F x - D45.markovApply (D45.cubeLazyKernel N) F x) := by
      unfold D45.dirichlet D45.piInner D45.markovApply unif
      have hexp : ∑ x : Fin N → Bool, ∑ y : Fin N → Bool,
          (1 / (2 : ℝ) ^ N) * D45.cubeLazyKernel N x y * (F x - F y) ^ 2 =
          (∑ x, (1 / (2 : ℝ) ^ N) * F x ^ 2 * ∑ y, D45.cubeLazyKernel N x y) +
          (∑ y, (1 / (2 : ℝ) ^ N) * F y ^ 2 * ∑ x, D45.cubeLazyKernel N y x) -
          2 * ∑ x, (1 / (2 : ℝ) ^ N) * F x * ∑ y, D45.cubeLazyKernel N x y * F y := by
        simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hA : ∑ x, ∑ y, (1 / (2 : ℝ) ^ N) * D45.cubeLazyKernel N x y * F x ^ 2 =
            ∑ x, (1 / (2 : ℝ) ^ N) * F x ^ 2 * ∑ y, D45.cubeLazyKernel N x y :=
          Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        have hB : ∑ x, ∑ y, (1 / (2 : ℝ) ^ N) * D45.cubeLazyKernel N x y * F y ^ 2 =
            ∑ y, (1 / (2 : ℝ) ^ N) * F y ^ 2 * ∑ x, D45.cubeLazyKernel N y x := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hsym_c x y]; ring
        have hC : ∑ x, ∑ y, (1 / (2 : ℝ) ^ N) * D45.cubeLazyKernel N x y * (2 * F x * F y) =
            2 * ∑ x, (1 / (2 : ℝ) ^ N) * F x * ∑ y, D45.cubeLazyKernel N x y * F y := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
        rw [hA, hB, hC]; ring
      rw [hexp]; simp_rw [hstoch_c, mul_one]
      have hsub : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * F x * (F x - ∑ y, D45.cubeLazyKernel N x y * F y) =
          (∑ x, (1 / (2 : ℝ) ^ N) * F x ^ 2) - ∑ x, (1 / (2 : ℝ) ^ N) * F x * ∑ y, D45.cubeLazyKernel N x y * F y := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hPF : ∀ x : Fin N → Bool, F x - D45.markovApply (D45.cubeLazyKernel N) F x =
        ∑ S : Fin N → Bool, ((D45.hammingWeight S : ℝ) / (N : ℝ)) * Fhat S * D45.walshSign S x := by
      intro x
      have happly : D45.markovApply (D45.cubeLazyKernel N) F x =
          ∑ S : Fin N → Bool, (1 - (D45.hammingWeight S : ℝ) / (N : ℝ)) * Fhat S * D45.walshSign S x := by
        unfold D45.markovApply
        calc ∑ y, D45.cubeLazyKernel N x y * F y
            = ∑ y, D45.cubeLazyKernel N x y * ∑ S, Fhat S * D45.walshSign S y := by
                refine Finset.sum_congr rfl fun y _ => by rw [← hinv y]
          _ = ∑ S, Fhat S * ∑ y, D45.cubeLazyKernel N x y * D45.walshSign S y := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun S _ => by exact Finset.sum_congr rfl fun y _ => by ring
          _ = ∑ S, (1 - (D45.hammingWeight S : ℝ) / (N : ℝ)) * Fhat S * D45.walshSign S x := by
                refine Finset.sum_congr rfl fun S _ => by
                  have h := heig_c S x; unfold D45.markovApply at h; rw [h]; ring
      rw [happly, hinv x, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [hquad]
    unfold D45.piInner unif
    have hcalc : ∑ x : Fin N → Bool, (1 / (2 : ℝ) ^ N) * F x *
        (F x - D45.markovApply (D45.cubeLazyKernel N) F x) =
        (1 / (2 : ℝ) ^ N) * ∑ S, ∑ T,
          Fhat S * (((D45.hammingWeight T : ℝ) / (N : ℝ)) * Fhat T) *
            ∑ x, D45.walshSign S x * D45.walshSign T x := by
      calc ∑ x, (1 / (2 : ℝ) ^ N) * F x * (F x - D45.markovApply (D45.cubeLazyKernel N) F x)
          = (1 / (2 : ℝ) ^ N) * ∑ x, (∑ S, Fhat S * D45.walshSign S x) *
              (∑ T, ((D45.hammingWeight T : ℝ) / (N : ℝ)) * Fhat T * D45.walshSign T x) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by
                  rw [← hinv x, ← hPF x]; ring
        _ = (1 / (2 : ℝ) ^ N) * ∑ S, ∑ T,
              Fhat S * (((D45.hammingWeight T : ℝ) / (N : ℝ)) * Fhat T) *
                ∑ x, D45.walshSign S x * D45.walshSign T x := by
                congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ => by
                    exact Finset.sum_congr rfl fun x _ => by ring
    rw [hcalc]; simp_rw [horth]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by field_simp
  rw [hvar, hdir_eq, hvar_walsh, hdir_walsh,
    ← Finset.add_sum_erase Finset.univ (fun S => ((D45.hammingWeight S : ℝ) / (N : ℝ)) * (Fhat S) ^ 2)
      (Finset.mem_univ (fun _ : Fin N => false))]
  have hw0 : D45.hammingWeight (fun _ : Fin N => false) = 0 := by simp [D45.hammingWeight]
  rw [hw0, Nat.cast_zero, zero_div, zero_mul, zero_add]
  rw [show (2 / (N : ℝ)) * ∑ S ∈ Finset.univ.erase (fun _ : Fin N => false), (Fhat S) ^ 2 =
      2 * ((1 / (N : ℝ)) * ∑ S ∈ Finset.univ.erase (fun _ : Fin N => false), (Fhat S) ^ 2) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S ≠ (fun _ : Fin N => false) := (Finset.mem_erase.mp hS).1
  have hge1 : 1 ≤ D45.hammingWeight S := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, S j ≠ false := by by_contra h; push_neg at h; exact hne (funext h)
    have htrue : S j = true := by cases h : S j <;> simp [h] at hj ⊢
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, htrue⟩⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hge1) (by positivity)

set_option maxHeartbeats 800000 in
/-- **Theorem 3 (`birth_death_jackson_and_ehrenfest`)**:
1. Finite birth–death chain detailed balance, global balance, and uniqueness of stationary
   distribution; countable `ℕ` birth–death chain detailed balance & exact `D51.mm1Pi` bridge.
2. Gambler's ruin exact absorption probability & uniqueness (fair `k/N` and biased
   `(1-r^k)/(1-r^N)`) and exact expected absorption time.
3. **Jackson (1957) Open Queueing Network Exact Product-Form Theorem** (reusing `D51.mm1Pi` and
   closing `D51`'s single-queue gap): normalization `HasSum (jacksonPi ρ) 1`, exact global balance
   (all `λ_j ≥ 0`, handling self-loops), traffic-equation uniqueness, exact station marginal
   `D51.mm1Pi (ρ i)`, and exact mean total jobs `∑ ρ_i / (1 - ρ_i)`.
4. **Ehrenfest Urn Model** (`D57 × D45`): Binomial detailed balance, exact eigenfunction `2 k - N`
   with eigenvalue `1 - 2/N`, and **exact spectral gap `2/N`** reusing `D45.dirichlet` & `D45.piVar`. -/
theorem birth_death_jackson_and_ehrenfest :
    -- (1a) Finite birth–death detailed balance, global balance, and uniqueness
    (∀ (N : ℕ) (lam mu : Fin N → ℝ), (∀ i, 0 < lam i) → (∀ i, 0 < mu i) →
      let w := bdWeight lam mu
      let Z := ∑ k : Fin (N + 1), w k
      let π := fun k : Fin (N + 1) => w k / Z
      (0 < Z ∧ ∑ k : Fin (N + 1), π k = 1) ∧
      (∀ i : Fin N, π i.castSucc * lam i = π i.succ * mu i) ∧
      (∀ π' : Fin (N + 1) → ℝ, (∑ k, π' k = 1) →
        (∀ i : Fin N, π' i.castSucc * lam i = π' i.succ * mu i) → π' = π)) ∧
    -- (1b) Countable `ℕ` birth–death detailed balance & D51.mm1Pi bridge
    (∀ (lam mu : ℝ), 0 < lam → 0 < mu → lam < mu →
      let ρ := lam / mu
      (∀ n : ℕ, D51.mm1Pi ρ n * lam = D51.mm1Pi ρ (n + 1) * mu) ∧
      HasSum (D51.mm1Pi ρ) 1) ∧
    -- (2) Gambler's ruin exact harmonic absorption probability, uniqueness & expected time
    (∀ (N : ℕ) (p : ℝ), 1 ≤ N → 0 < p → p < 1 →
      gamblerProb N p 0 = 0 ∧ gamblerProb N p N = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k < N →
        gamblerProb N p k = p * gamblerProb N p (k + 1) + (1 - p) * gamblerProb N p (k - 1)) ∧
      (∀ h : ℕ → ℝ, h 0 = 0 → h N = 1 →
        (∀ k : ℕ, 1 ≤ k → k < N → h k = p * h (k + 1) + (1 - p) * h (k - 1)) →
        ∀ k ≤ N, h k = gamblerProb N p k) ∧
      gamblerTime N p 0 = 0 ∧ gamblerTime N p N = 0 ∧
      (∀ k : ℕ, 1 ≤ k → k < N →
        gamblerTime N p k = 1 + p * gamblerTime N p (k + 1) + (1 - p) * gamblerTime N p (k - 1))) ∧
    -- (3) Jackson (1957) Open Queueing Network Exact Product-Form Theorem (closing D51 gap!)
    (∀ {M : ℕ} (γ μ lam : Fin M → ℝ) (P : Fin M → Fin M → ℝ),
      (∀ i, 0 ≤ γ i) → (∀ i, 0 < μ i) →
      (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j : Fin M, P i j ≤ 1) →
      (∀ j, lam j = γ j + ∑ i : Fin M, lam i * P i j) →
      (∀ j, 0 ≤ lam j ∧ lam j < μ j) →
      let ρ := fun i => lam i / μ i
      let π := jacksonPi ρ
      HasSum π 1 ∧
      (∀ n : Fin M → ℕ,
        ((∑ i : Fin M, γ i) + ∑ i : Fin M, if 0 < n i then μ i else 0) * π n =
          (∑ i : Fin M, if 0 < n i then γ i * π (decState n i) else 0) +
          (∑ i : Fin M, μ i * (1 - ∑ j : Fin M, P i j) * π (incState n i)) +
          (∑ i : Fin M, ∑ j : Fin M, if 0 < n j then μ i * P i j * π (shiftState n i j) else 0)) ∧
      (∀ lam' : Fin M → ℝ, (∀ i, ∑ j : Fin M, P i j < 1) →
        (∀ j, lam' j = γ j + ∑ i : Fin M, lam' i * P i j) → lam' = lam) ∧
      (∑ i : Fin M, ρ i / (1 - ρ i) = ∑ i : Fin M, ∑' k : ℕ, (k : ℝ) * D51.mm1Pi (ρ i) k)) ∧
    -- (4) Ehrenfest Urn Model (D57 × D45): reversibility, eigenfunction & exact spectral gap 2/N
    (∀ (N : ℕ), 1 ≤ N →
      (∀ k j : Fin (N + 1), 0 ≤ ehrenfestP N k j) ∧
      (∀ k : Fin (N + 1), ∑ j : Fin (N + 1), ehrenfestP N k j = 1) ∧
      (∀ k j : Fin (N + 1), ehrenfestPi N k * ehrenfestP N k j = ehrenfestPi N j * ehrenfestP N j k) ∧
      (∀ f : Fin (N + 1) → ℝ,
        (2 / (N : ℝ)) * D45.piVar (ehrenfestPi N) f ≤
          D45.dirichlet (ehrenfestP N) (ehrenfestPi N) f) ∧
      (let g1 : Fin (N + 1) → ℝ := fun k => 2 * (k : ℝ) - (N : ℝ)
       (∀ k : Fin (N + 1),
         D45.markovApply (ehrenfestP N) g1 k = (1 - 2 / (N : ℝ)) * g1 k) ∧
       D45.dirichlet (ehrenfestP N) (ehrenfestPi N) g1 =
         (2 / (N : ℝ)) * D45.piVar (ehrenfestPi N) g1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Finite birth–death
    intro N lam mu hlam hmu
    dsimp only
    have hw_pos : ∀ k : Fin (N + 1), 0 < bdWeight lam mu k := fun k =>
      Finset.prod_pos fun i _ => by split_ifs <;> [exact div_pos (hlam i) (hmu i); exact one_pos]
    have hZ_pos : 0 < ∑ k : Fin (N + 1), bdWeight lam mu k :=
      Finset.sum_pos (fun k _ => hw_pos k) Finset.univ_nonempty
    have hstep_w : ∀ i : Fin N, bdWeight lam mu i.castSucc * lam i = bdWeight lam mu i.succ * mu i := by
      intro i
      unfold bdWeight
      have hsucc : (∏ j : Fin N, if (j : ℕ) < (i.succ : ℕ) then lam j / mu j else 1) =
          (lam i / mu i) * ∏ j : Fin N, if (j : ℕ) < (i.castSucc : ℕ) then lam j / mu j else 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have h1 : (if (i : ℕ) < (i.succ : ℕ) then lam i / mu i else 1) = lam i / mu i := by simp
        have h2 : (if (i : ℕ) < (i.castSucc : ℕ) then lam i / mu i else 1) = 1 := by simp
        have hrest : ∏ j ∈ Finset.univ.erase i, (if (j : ℕ) < (i.succ : ℕ) then lam j / mu j else 1) =
            ∏ j ∈ Finset.univ.erase i, (if (j : ℕ) < (i.castSucc : ℕ) then lam j / mu j else 1) :=
          Finset.prod_congr rfl fun j hj => by
            have hne : (j : ℕ) ≠ (i : ℕ) := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_castSucc]; split_ifs <;> first | rfl | omega
        rw [h1, h2, hrest, one_mul]
      rw [hsucc]; field_simp [(hmu i).ne']
    refine ⟨⟨hZ_pos, by rw [← Finset.sum_div, div_self hZ_pos.ne']⟩, ?_, ?_⟩
    · intro i; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hstep_w i]
    · intro π' hsum' hdb'
      have hratio : ∀ k : Fin (N + 1), π' k = π' 0 * bdWeight lam mu k := by
        intro k
        obtain ⟨kv, hk⟩ := k
        induction kv with
        | zero => simp [bdWeight]
        | succ m ih =>
          let i : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
          have hd := hdb' i
          have h1 := ih (Nat.lt_of_succ_lt hk)
          have hw := hstep_w i
          have h2 : π' ⟨m + 1, hk⟩ * mu i = (π' 0 * bdWeight lam mu i.succ) * mu i := by
            change π' i.succ * mu i = (π' 0 * bdWeight lam mu i.succ) * mu i
            rw [← hd]
            change π' ⟨m, Nat.lt_of_succ_lt hk⟩ * lam i = _
            rw [h1]
            change π' 0 * bdWeight lam mu i.castSucc * lam i = _
            rw [mul_assoc, hw]; ring
          exact mul_right_cancel₀ (hmu i).ne' h2
      have hπ'0 : π' 0 = 1 / ∑ k : Fin (N + 1), bdWeight lam mu k := by
        have h : π' 0 * ∑ k : Fin (N + 1), bdWeight lam mu k = 1 := by
          rw [Finset.mul_sum]; simpa [← hratio] using hsum'
        field_simp [hZ_pos.ne']; linarith
      ext k; rw [hratio k, hπ'0]; ring
  · -- (1b) Countable `ℕ` birth–death / D51.mm1Pi bridge
    intro lam mu hlam hmu hlt
    have hρ0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
    have hρ1 : lam / mu < 1 := (div_lt_one hmu).mpr hlt
    refine ⟨fun n => ?_, hasSum_mm1Pi hρ0 hρ1⟩
    unfold D51.mm1Pi; rw [pow_succ]; field_simp [hmu.ne']
  · -- (2) Gambler's ruin
    intro N p hN hp0 hp1
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrec_p : ∀ k : ℕ, 1 ≤ k → k < N →
        gamblerProb N p k = p * gamblerProb N p (k + 1) + (1 - p) * gamblerProb N p (k - 1) := by
      intro k hk1 hkN
      unfold gamblerProb
      by_cases hfair : p = 1 / 2
      · subst hfair; simp only [↓reduceIte]
        have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        push_cast; rw [hkm]; ring
      · simp only [hfair, ↓reduceIte]
        let r := (1 - p) / p
        have hr_ne : r ≠ 1 := by
          intro h; apply hfair; have := (div_eq_one_iff_eq hp0.ne').mp h; linarith
        have hden_ne : 1 - r ^ N ≠ 0 := by
          have hr_pos : 0 < r := div_pos (by linarith) hp0
          rcases lt_or_gt_of_ne hr_ne with hlt | hgt
          · linarith [pow_lt_one₀ hr_pos.le hlt (by omega : N ≠ 0)]
          · linarith [one_lt_pow₀ hgt (by omega : N ≠ 0)]
        have hkm : r ^ k = r * r ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hkp : r ^ (k + 1) = r * r ^ k := pow_succ' r k
        have hp_mul : p * r = 1 - p := mul_div_cancel₀ _ hp0.ne'
        have h1mp_mul : (1 - p) * r ^ (k - 1) = p * r ^ k := by rw [← hp_mul, mul_assoc, ← hkm]
        have heq : p * r ^ (k + 1) + (1 - p) * r ^ (k - 1) = r ^ k := by
          rw [hkp]
          calc p * (r * r ^ k) + (1 - p) * r ^ (k - 1)
              = (p * r) * r ^ k + p * r ^ k := by rw [h1mp_mul]; ring
            _ = (1 - p) * r ^ k + p * r ^ k := by rw [hp_mul]
            _ = r ^ k := by ring
        have hnum : p * (1 - r ^ (k + 1)) + (1 - p) * (1 - r ^ (k - 1)) = 1 - r ^ k := by linarith
        change (1 - r ^ k) / (1 - r ^ N) =
          p * ((1 - r ^ (k + 1)) / (1 - r ^ N)) + (1 - p) * ((1 - r ^ (k - 1)) / (1 - r ^ N))
        rw [← hnum]; ring
    refine ⟨by unfold gamblerProb; split_ifs <;> simp, ?_, hrec_p, ?_, ?_, ?_, ?_⟩
    · unfold gamblerProb
      by_cases hfair : p = 1 / 2
      · simp [hfair, hNpos.ne']
      · simp only [hfair, ↓reduceIte]
        have hr_ne : (1 - p) / p ≠ 1 := by
          intro h; apply hfair; have := (div_eq_one_iff_eq hp0.ne').mp h; linarith
        have hden_ne : 1 - ((1 - p) / p) ^ N ≠ 0 := by
          have hr_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
          rcases lt_or_gt_of_ne hr_ne with hlt | hgt
          · linarith [pow_lt_one₀ hr_pos.le hlt (by omega : N ≠ 0)]
          · linarith [one_lt_pow₀ hgt (by omega : N ≠ 0)]
        exact div_self hden_ne
    · -- Uniqueness of harmonic solution via discrete linear step difference
      intro h hh0 hhN hhrec k hk
      let d : ℕ → ℝ := fun j => h j - gamblerProb N p j
      have hd0 : d 0 = 0 := by dsimp [d]; rw [hh0]; unfold gamblerProb; split_ifs <;> simp
      have hdN : d N = 0 := by
        dsimp [d]; rw [hhN]; unfold gamblerProb
        by_cases hfair : p = 1 / 2
        · simp [hfair, hNpos.ne']
        · simp only [hfair, ↓reduceIte]
          have hr_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
          have hr_ne : (1 - p) / p ≠ 1 := fun heq => hfair (by
            have := (div_eq_one_iff_eq hp0.ne').mp heq; linarith)
          have hden_ne : 1 - ((1 - p) / p) ^ N ≠ 0 := by
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · linarith [pow_lt_one₀ hr_pos.le hlt (by omega : N ≠ 0)]
            · linarith [one_lt_pow₀ hgt (by omega : N ≠ 0)]
          rw [div_self hden_ne, sub_self]
      have hd_step : ∀ j : ℕ, 1 ≤ j → j < N →
          d (j + 1) - d j = ((1 - p) / p) * (d j - d (j - 1)) := by
        intro j hj1 hjN
        have h1 := hhrec j hj1 hjN
        have h2 := hrec_p j hj1 hjN
        dsimp [d]; field_simp [hp0.ne']; linarith
      let r := (1 - p) / p
      have hdiff : ∀ j : ℕ, j < N → d (j + 1) - d j = r ^ j * d 1 := by
        intro j; induction j with
        | zero => intro _; simp [hd0]
        | succ m ih =>
          intro hm
          rw [hd_step (m + 1) (by omega) hm, Nat.add_sub_cancel, ih (by omega), pow_succ']
          ring
      have htel : ∀ j : ℕ, j ≤ N → d j = (∑ i ∈ Finset.range j, r ^ i) * d 1 := by
        intro j; induction j with
        | zero => intro _; simp [hd0]
        | succ m ih =>
          intro hm
          have h1 := hdiff m (by omega)
          rw [Finset.sum_range_succ, add_mul, ← ih (by omega)]
          linarith
      have hsum_pos : 0 < ∑ i ∈ Finset.range N, r ^ i :=
        Finset.sum_pos (fun i _ => pow_pos (div_pos (by linarith) hp0) i)
          (Finset.nonempty_range_iff.mpr (by omega))
      have hd1 : d 1 = 0 := by
        have h := htel N le_rfl; rw [hdN] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hsum_pos.ne'
      have hdk : d k = 0 := by rw [htel k hk, hd1, mul_zero]
      linarith
    · unfold gamblerTime; split_ifs with hfair
      · simp
      · have hg0 : gamblerProb N p 0 = 0 := by unfold gamblerProb; simp [hfair]
        rw [hg0]; simp
    · unfold gamblerTime
      by_cases hfair : p = 1 / 2
      · simp [hfair]
      · simp only [hfair, ↓reduceIte]
        have hgN : gamblerProb N p N = 1 := by
          unfold gamblerProb; simp only [hfair, ↓reduceIte]
          have hr_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
          have hr_ne : (1 - p) / p ≠ 1 := fun heq => hfair (by
            have := (div_eq_one_iff_eq hp0.ne').mp heq; linarith)
          have hden_ne : 1 - ((1 - p) / p) ^ N ≠ 0 := by
            rcases lt_or_gt_of_ne hr_ne with hlt | hgt
            · linarith [pow_lt_one₀ hr_pos.le hlt (by omega : N ≠ 0)]
            · linarith [one_lt_pow₀ hgt (by omega : N ≠ 0)]
          exact div_self hden_ne
        rw [hgN]; simp
    · intro k hk1 hkN
      unfold gamblerTime
      by_cases hfair : p = 1 / 2
      · subst hfair; simp only [↓reduceIte]
        have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        push_cast; rw [hkm]; ring
      · simp only [hfair, ↓reduceIte]
        have hne : 1 - 2 * p ≠ 0 := fun h => hfair (by linarith)
        have hprec := hrec_p k hk1 hkN
        have hNrec : (N : ℝ) * gamblerProb N p k =
            (N : ℝ) * (p * gamblerProb N p (k + 1) + (1 - p) * gamblerProb N p (k - 1)) := by
          rw [hprec]
        have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
        push_cast; rw [hkm]; field_simp [hne]; linarith
  · -- (3) Jackson (1957) Open Queueing Network Exact Product-Form Theorem
    intro M γ μ lam P hγ hμ hP_nn hP_sub htraf hlam
    dsimp only
    let ρ : Fin M → ℝ := fun i => lam i / μ i
    have hρ : ∀ i, 0 ≤ ρ i ∧ ρ i < 1 := fun i =>
      ⟨div_nonneg (hlam i).1 (hμ i).le, (div_lt_one (hμ i)).mpr (hlam i).2⟩
    refine ⟨hasSum_jacksonPi ρ hρ, ?_, ?_, ?_⟩
    · -- Exact Global Balance (handles `lam j = 0` and self-loops `i = j`!)
      intro n
      have hdep_sum : ∑ i : Fin M, μ i * (1 - ∑ j : Fin M, P i j) * jacksonPi ρ (incState n i) =
          (∑ i : Fin M, γ i) * jacksonPi ρ n := by
        have h1 : ∀ i : Fin M, μ i * (1 - ∑ j : Fin M, P i j) * jacksonPi ρ (incState n i) =
            (lam i * (1 - ∑ j : Fin M, P i j)) * jacksonPi ρ n := fun i => by
          rw [jacksonPi_inc ρ n i]; dsimp [ρ]; field_simp [(hμ i).ne']
        simp_rw [h1, ← Finset.sum_mul]; congr 1
        have hsum_lam : ∑ i : Fin M, lam i * (1 - ∑ j : Fin M, P i j) =
            (∑ i : Fin M, lam i) - ∑ j : Fin M, ∑ i : Fin M, lam i * P i j := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hsum_lam, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by linarith [htraf j]
      have harr_sum :
          (∑ i : Fin M, if 0 < n i then γ i * jacksonPi ρ (decState n i) else 0) +
          (∑ i : Fin M, ∑ j : Fin M, if 0 < n j then μ i * P i j * jacksonPi ρ (shiftState n i j) else 0) =
          (∑ j : Fin M, if 0 < n j then μ j else 0) * jacksonPi ρ n := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hnj : 0 < n j
        · simp only [hnj, ↓reduceIte]
          by_cases hlj : lam j = 0
          · have hρj : ρ j = 0 := by dsimp [ρ]; rw [hlj, zero_div]
            have hπ0 : jacksonPi ρ n = 0 := jacksonPi_eq_zero_of_rho_zero ρ n j hρj hnj
            have ht0 := htraf j; rw [hlj] at ht0
            have hγj0 : γ j = 0 := by
              have hs_nn : 0 ≤ ∑ i : Fin M, lam i * P i j :=
                Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).1 (hP_nn i j)
              linarith [hγ j]
            have hP0 : ∀ i : Fin M, lam i * P i j = 0 := fun i => by
              have hsum0 : ∑ k : Fin M, lam k * P k j = 0 := by linarith [hγ j]
              exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hlam k).1 (hP_nn k j)).mp hsum0 i (Finset.mem_univ i)
            rw [hγj0, zero_mul, zero_add, hπ0, mul_zero]
            refine Finset.sum_eq_zero fun i _ => ?_
            unfold shiftState; rw [jacksonPi_inc ρ (decState n j) i]
            have : μ i * P i j * (ρ i * jacksonPi ρ (decState n j)) =
                (lam i * P i j) * jacksonPi ρ (decState n j) := by
              dsimp [ρ]; field_simp [(hμ i).ne']
            rw [this, hP0 i, zero_mul]
          · have hlj_pos : 0 < lam j := lt_of_le_of_ne (hlam j).1 (Ne.symm hlj)
            have hρj_pos : 0 < ρ j := div_pos hlj_pos (hμ j)
            have hdec : jacksonPi ρ (decState n j) = (μ j / lam j) * jacksonPi ρ n := by
              have h := jacksonPi_dec_mul ρ n j hnj
              dsimp [ρ] at h; field_simp [hlj, (hμ j).ne'] at h ⊢; linarith
            have hsh : ∀ i : Fin M, jacksonPi ρ (shiftState n i j) =
                (ρ i * (μ j / lam j)) * jacksonPi ρ n := fun i => by
              have h := jacksonPi_shift_mul ρ n i j hnj
              dsimp [ρ] at h ⊢; field_simp [hlj, (hμ j).ne'] at h ⊢; linarith
            rw [hdec]; simp_rw [hsh]
            have hpull : ∑ i : Fin M, μ i * P i j * (ρ i * (μ j / lam j) * jacksonPi ρ n) =
                (∑ i : Fin M, lam i * P i j) * ((μ j / lam j) * jacksonPi ρ n) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by
                dsimp [ρ]; field_simp [(hμ i).ne']
            rw [hpull, show γ j * (μ j / lam j * jacksonPi ρ n) +
                (∑ i, lam i * P i j) * (μ j / lam j * jacksonPi ρ n) =
                (γ j + ∑ i, lam i * P i j) * (μ j / lam j) * jacksonPi ρ n by ring,
              ← htraf j]
            field_simp [hlj]
        · simp [hnj]
      linarith
    · -- Traffic-equation uniqueness under strict sub-stochasticity `∀ i, ∑ j, P i j < 1`
      intro lam' hstrict htraf'
      have hdiff : ∀ j : Fin M, lam' j - lam j = ∑ i : Fin M, (lam' i - lam i) * P i j := fun j => by
        rw [htraf' j, htraf j]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
      have hsum_abs : ∑ j : Fin M, |lam' j - lam j| ≤ ∑ i : Fin M, |lam' i - lam i| * (∑ j : Fin M, P i j) := by
        calc ∑ j : Fin M, |lam' j - lam j|
            ≤ ∑ j : Fin M, ∑ i : Fin M, |lam' i - lam i| * P i j :=
                Finset.sum_le_sum fun j _ => by
                  rw [hdiff j]
                  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
                    (Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hP_nn i j)])
          _ = ∑ i : Fin M, |lam' i - lam i| * ∑ j : Fin M, P i j := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hsum0 : ∑ i : Fin M, |lam' i - lam i| * (1 - ∑ j : Fin M, P i j) ≤ 0 := by
        have : ∑ i : Fin M, |lam' i - lam i| * (1 - ∑ j : Fin M, P i j) =
            (∑ i : Fin M, |lam' i - lam i|) - ∑ i : Fin M, |lam' i - lam i| * ∑ j : Fin M, P i j := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (abs_nonneg _) (by linarith [hstrict i])).mp
        (le_antisymm hsum0 (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (by linarith [hstrict i])))
      ext i
      have hi := mul_eq_zero.mp (hzero i (Finset.mem_univ i))
      have hpos : 0 < 1 - ∑ j : Fin M, P i j := by linarith [hstrict i]
      exact sub_eq_zero.mp (abs_eq_zero.mp (hi.resolve_right hpos.ne'))
    · -- Exact expected total jobs `∑ ρ_i / (1 - ρ_i)`
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 := (hρ i).1
      have h1 := (hρ i).2
      have hmean : HasSum (fun k : ℕ => (k : ℝ) * (ρ i) ^ k) (ρ i / (1 - ρ i) ^ 2) := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_of_nonneg h0] : ‖ρ i‖ < 1)
        exact h
      have h2 := hmean.mul_left (1 - ρ i)
      have hne : 1 - ρ i ≠ 0 := by linarith
      have heq : (1 - ρ i) * (ρ i / (1 - ρ i) ^ 2) = ρ i / (1 - ρ i) := by field_simp
      rw [heq] at h2
      have hcongr : (fun k : ℕ => (k : ℝ) * D51.mm1Pi (ρ i) k) =
          fun k : ℕ => (1 - ρ i) * ((k : ℝ) * (ρ i) ^ k) := by
        ext k; unfold D51.mm1Pi; ring
      rw [hcongr, h2.tsum_eq]
  · -- (4) Ehrenfest Urn Model
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    refine ⟨?_, ?_, ?_, ehrenfest_walsh_spectral_gap hN, ?_⟩
    · intro k j; unfold ehrenfestP; split_ifs <;> positivity
    · intro k
      have hp0 : ∀ j : Fin (N + 1), (j : ℕ) ≠ (k : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → ehrenfestP N k j = 0 :=
        fun j h1 h2 => by simp [ehrenfestP, h1, h2]
      by_cases hup : (k : ℕ) + 1 < N + 1 <;> by_cases hdn : 0 < (k : ℕ)
      · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
        let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
        have hne : jup ≠ jdn := fun h => by have := congrArg Fin.val h; dsimp [jup, jdn] at this; omega
        rw [← Finset.sum_subset (Finset.subset_univ {jup, jdn}), Finset.sum_pair hne]
        · have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
          have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
          simp only [ehrenfestP, jup, jdn, ↓reduceIte]
          rw [if_neg h1, if_pos h2]
          rw [← add_div, Nat.cast_sub (by omega : (k : ℕ) ≤ N)]; field_simp; ring
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hp0 j (fun h => hj.1 (Fin.ext h)) (fun h => hj.2 (Fin.ext (by dsimp [jdn]; omega)))
      · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
        rw [← Finset.sum_subset (Finset.subset_univ {jup}), Finset.sum_singleton]
        · have hk0 : (k : ℕ) = 0 := by omega
          simp [ehrenfestP, jup, hk0, hNpos.ne']
        · intro j _ hj; simp only [Finset.mem_singleton] at hj
          exact hp0 j (fun h => hj (Fin.ext h)) (by omega)
      · let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
        rw [← Finset.sum_subset (Finset.subset_univ {jdn}), Finset.sum_singleton]
        · have hkN : (k : ℕ) = N := by omega
          have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
          have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
          simp only [ehrenfestP, jdn]
          rw [if_neg h1, if_pos h2, hkN, div_self hNpos.ne']
        · intro j _ hj; simp only [Finset.mem_singleton] at hj
          exact hp0 j (by omega) (fun h => hj (Fin.ext (by dsimp [jdn]; omega)))
      · omega
    · -- Detailed balance: `(N - k) * C(N, k) = (k + 1) * C(N, k + 1)`
      intro k j
      unfold ehrenfestPi ehrenfestP
      by_cases h1 : (j : ℕ) = (k : ℕ) + 1
      · have h2 : ¬((k : ℕ) = (j : ℕ) + 1) := by omega
        rw [if_pos h1, if_neg h2, if_pos h1, h1]
        have hcr : (Nat.choose N (k : ℕ) : ℝ) * ((N - (k : ℕ) : ℕ) : ℝ) =
            (Nat.choose N ((k : ℕ) + 1) : ℝ) * ((k : ℕ) + 1 : ℝ) := by exact_mod_cast (Nat.choose_succ_right_eq N _).symm
        push_cast; field_simp; linarith
      · by_cases h2 : (k : ℕ) = (j : ℕ) + 1
        · rw [if_neg h1, if_pos h2, if_pos h2, h2]
          have hcr : (Nat.choose N (j : ℕ) : ℝ) * ((N - (j : ℕ) : ℕ) : ℝ) =
              (Nat.choose N ((j : ℕ) + 1) : ℝ) * ((j : ℕ) + 1 : ℝ) := by exact_mod_cast (Nat.choose_succ_right_eq N _).symm
          push_cast; field_simp; linarith
        · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; ring
    · -- Exact linear eigenfunction `g1 k = 2k - N` attaining equality `2 / N`
      dsimp only
      let g1 : Fin (N + 1) → ℝ := fun k => 2 * (k : ℝ) - (N : ℝ)
      have heig1 : ∀ k : Fin (N + 1), D45.markovApply (ehrenfestP N) g1 k = (1 - 2 / (N : ℝ)) * g1 k := by
        intro k
        unfold D45.markovApply
        have hp0 : ∀ j : Fin (N + 1), (j : ℕ) ≠ (k : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → ehrenfestP N k j * g1 j = 0 :=
          fun j h1 h2 => by simp [ehrenfestP, h1, h2]
        by_cases hup : (k : ℕ) + 1 < N + 1 <;> by_cases hdn : 0 < (k : ℕ)
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          have hne : jup ≠ jdn := fun h => by have := congrArg Fin.val h; dsimp [jup, jdn] at this; omega
          rw [← Finset.sum_subset (Finset.subset_univ {jup, jdn}), Finset.sum_pair hne]
          · have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
            have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
            simp only [ehrenfestP, g1, jup, jdn, ↓reduceIte]
            rw [if_neg h1, if_pos h2]
            rw [Nat.cast_sub (by omega : (k : ℕ) ≤ N), Nat.cast_sub (by omega : 1 ≤ (k : ℕ))]
            push_cast; field_simp; ring
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact hp0 j (fun h => hj.1 (Fin.ext h)) (fun h => hj.2 (Fin.ext (by dsimp [jdn]; omega)))
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          rw [← Finset.sum_subset (Finset.subset_univ {jup}), Finset.sum_singleton]
          · have hk0 : (k : ℕ) = 0 := by omega
            simp only [ehrenfestP, g1, jup, ↓reduceIte, hk0, Nat.sub_zero]
            push_cast; field_simp; ring
          · intro j _ hj; simp only [Finset.mem_singleton] at hj
            exact hp0 j (fun h => hj (Fin.ext h)) (by omega)
        · let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          rw [← Finset.sum_subset (Finset.subset_univ {jdn}), Finset.sum_singleton]
          · have hkN : (k : ℕ) = N := by omega
            have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
            have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
            simp only [ehrenfestP, g1, jdn]
            rw [if_neg h1, if_pos h2, hkN]
            rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; field_simp; ring
          · intro j _ hj; simp only [Finset.mem_singleton] at hj
            exact hp0 j (by omega) (fun h => hj (Fin.ext (by dsimp [jdn]; omega)))
        · omega
      refine ⟨heig1, ?_⟩
      -- Show `piMean = 0` via symmetry `k ↦ N - k`, and `dirichlet = (2 / N) * piVar`.
      have hmean0 : D45.piMean (ehrenfestPi N) g1 = 0 := by
        have hrev : D45.piMean (ehrenfestPi N) g1 = -D45.piMean (ehrenfestPi N) g1 := by
          unfold D45.piMean
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_equiv Fin.revPerm (fun _ => by simp) fun k _ => ?_
          unfold ehrenfestPi g1
          simp only [Fin.revPerm_apply, Fin.val_rev]
          rw [show N + 1 - ((k : ℕ) + 1) = N - (k : ℕ) by omega,
            Nat.choose_symm (by omega : (k : ℕ) ≤ N),
            Nat.cast_sub (by omega : (k : ℕ) ≤ N)]
          ring
        linarith
      have hdb : ∀ k j : Fin (N + 1), ehrenfestPi N k * ehrenfestP N k j = ehrenfestPi N j * ehrenfestP N j k := by
        intro k j; unfold ehrenfestPi ehrenfestP
        by_cases h1 : (j : ℕ) = (k : ℕ) + 1
        · have h2 : ¬((k : ℕ) = (j : ℕ) + 1) := by omega
          rw [if_pos h1, if_neg h2, if_pos h1, h1]
          have hcr : (Nat.choose N (k : ℕ) : ℝ) * ((N - (k : ℕ) : ℕ) : ℝ) =
              (Nat.choose N ((k : ℕ) + 1) : ℝ) * ((k : ℕ) + 1 : ℝ) := by exact_mod_cast (Nat.choose_succ_right_eq N _).symm
          push_cast; field_simp; linarith
        · by_cases h2 : (k : ℕ) = (j : ℕ) + 1
          · rw [if_neg h1, if_pos h2, if_pos h2, h2]
            have hcr : (Nat.choose N (j : ℕ) : ℝ) * ((N - (j : ℕ) : ℕ) : ℝ) =
                (Nat.choose N ((j : ℕ) + 1) : ℝ) * ((j : ℕ) + 1 : ℝ) := by exact_mod_cast (Nat.choose_succ_right_eq N _).symm
            push_cast; field_simp; linarith
          · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]; ring
      have hst : ∀ k : Fin (N + 1), ∑ j : Fin (N + 1), ehrenfestP N k j = 1 := by
        intro k
        have hp0 : ∀ j : Fin (N + 1), (j : ℕ) ≠ (k : ℕ) + 1 → (k : ℕ) ≠ (j : ℕ) + 1 → ehrenfestP N k j = 0 :=
          fun j h1 h2 => by simp [ehrenfestP, h1, h2]
        by_cases hup : (k : ℕ) + 1 < N + 1 <;> by_cases hdn : 0 < (k : ℕ)
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          have hne : jup ≠ jdn := fun hh => by have := congrArg Fin.val hh; dsimp [jup, jdn] at this; omega
          rw [← Finset.sum_subset (Finset.subset_univ {jup, jdn}), Finset.sum_pair hne]
          · have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
            have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
            simp only [ehrenfestP, jup, jdn, ↓reduceIte]
            rw [if_neg h1, if_pos h2]
            rw [← add_div, Nat.cast_sub (by omega : (k : ℕ) ≤ N)]; field_simp; ring
          · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact hp0 j (fun hh => hj.1 (Fin.ext hh)) (fun hh => hj.2 (Fin.ext (by dsimp [jdn]; omega)))
        · let jup : Fin (N + 1) := ⟨(k : ℕ) + 1, hup⟩
          rw [← Finset.sum_subset (Finset.subset_univ {jup}), Finset.sum_singleton]
          · simp [ehrenfestP, jup, (by omega : (k : ℕ) = 0), hNpos.ne']
          · intro j _ hj; simp only [Finset.mem_singleton] at hj
            exact hp0 j (fun hh => hj (Fin.ext hh)) (by omega)
        · let jdn : Fin (N + 1) := ⟨(k : ℕ) - 1, by omega⟩
          rw [← Finset.sum_subset (Finset.subset_univ {jdn}), Finset.sum_singleton]
          · have h1 : ¬((k : ℕ) - 1 = (k : ℕ) + 1) := by omega
            have h2 : (k : ℕ) = (k : ℕ) - 1 + 1 := by omega
            simp only [ehrenfestP, jdn]
            rw [if_neg h1, if_pos h2, (by omega : (k : ℕ) = N), div_self hNpos.ne']
          · intro j _ hj; simp only [Finset.mem_singleton] at hj
            exact hp0 j (by omega) (fun hh => hj (Fin.ext (by dsimp [jdn]; omega)))
        · omega
      unfold D45.dirichlet D45.piVar
      rw [hmean0]
      simp_rw [sub_zero]
      have hquad : ∑ k : Fin (N + 1), ∑ j : Fin (N + 1), ehrenfestPi N k * ehrenfestP N k j * (g1 k - g1 j) ^ 2 =
          2 * ∑ k : Fin (N + 1), ehrenfestPi N k * g1 k * (g1 k - D45.markovApply (ehrenfestP N) g1 k) := by
        simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hA : ∑ k, ∑ j, ehrenfestPi N k * ehrenfestP N k j * g1 k ^ 2 = ∑ k, ehrenfestPi N k * g1 k ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← Finset.mul_sum, hst k, mul_one]
        have hB : ∑ k, ∑ j, ehrenfestPi N k * ehrenfestP N k j * g1 j ^ 2 = ∑ j, ehrenfestPi N j * g1 j ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
            trans ∑ k, ehrenfestPi N j * ehrenfestP N j k * g1 j ^ 2
            · exact Finset.sum_congr rfl fun k _ => by rw [hdb k j]
            · rw [← Finset.sum_mul, ← Finset.mul_sum, hst j, mul_one]
        have hC : ∑ k, ∑ j, ehrenfestPi N k * ehrenfestP N k j * (2 * g1 k * g1 j) =
            2 * ∑ k, ehrenfestPi N k * g1 k * D45.markovApply (ehrenfestP N) g1 k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
            unfold D45.markovApply; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        have hS : ∑ k, ehrenfestPi N k * g1 k * (g1 k - D45.markovApply (ehrenfestP N) g1 k) =
            (∑ k, ehrenfestPi N k * g1 k ^ 2) - ∑ k, ehrenfestPi N k * g1 k * D45.markovApply (ehrenfestP N) g1 k := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hA, hB, hC]
        have hS' : ∑ k : Fin (N + 1), ehrenfestPi N k * g1 k * g1 k =
            ∑ k : Fin (N + 1), ehrenfestPi N k * g1 k ^ 2 :=
          Finset.sum_congr rfl fun k _ => by ring
        rw [hS']; ring
      rw [hquad]; simp_rw [heig1]
      have : ∑ k : Fin (N + 1), ehrenfestPi N k * g1 k * (g1 k - (1 - 2 / (N : ℝ)) * g1 k) =
          (2 / (N : ℝ)) * ∑ k : Fin (N + 1), ehrenfestPi N k * g1 k ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      linarith

/-! ## Section 4: Euler–Lagrange, Beltrami, Noether, Kepler's 2nd Law & Roughgarden–Tardos `4/3` PoA -/

/-- `C¹` compactly supported bump function `((t - u)(v - t))²` on `[u, v]`, zero outside. -/
private noncomputable def covBump (u v t : ℝ) : ℝ :=
  if u ≤ t ∧ t ≤ v then ((t - u) * (v - t)) ^ 2 else 0

private noncomputable def covBumpDeriv (u v t : ℝ) : ℝ :=
  if u ≤ t ∧ t ≤ v then 2 * ((t - u) * (v - t)) * ((v - t) - (t - u)) else 0

private lemma covBump_hasDerivAt {u v : ℝ} (huv : u < v) (t : ℝ) :
    HasDerivAt (covBump u v) (covBumpDeriv u v t) t := by
  let p : ℝ → ℝ := fun s => ((s - u) * (v - s)) ^ 2
  let p' : ℝ → ℝ := fun s => 2 * ((s - u) * (v - s)) * ((v - s) - (s - u))
  have hp : ∀ s : ℝ, HasDerivAt p (p' s) s := fun s => by
    have h1 : HasDerivAt (fun x => x - u) 1 s := (hasDerivAt_id s).sub_const u
    have h2 : HasDerivAt (fun x => v - x) (-1) s :=
      ((hasDerivAt_const s v).sub (hasDerivAt_id s)).congr_deriv (by ring)
    exact ((h1.mul h2).pow 2).congr_deriv (by dsimp [p']; ring)
  by_cases hlt_u : t < u
  · have hev : covBump u v =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt_u] with s hs
      have hsu : s < u := hs
      simp [covBump, not_le_of_gt hsu]
    have hd0 : covBumpDeriv u v t = 0 := by simp [covBumpDeriv, not_le_of_gt hlt_u]
    rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt_v : v < t
    · have hev : covBump u v =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hgt_v] with s hs
        have hvs : v < s := hs
        simp [covBump, not_le_of_gt hvs]
      have hd0 : covBumpDeriv u v t = 0 := by simp [covBumpDeriv, not_le_of_gt hgt_v]
      rw [hd0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · push_neg at hlt_u hgt_v
      rcases eq_or_lt_of_le hlt_u with htu | hgt_u
      · rw [htu] at huv ⊢
        have hleft : HasDerivWithinAt (covBump t v) 0 (Iic t) t := by
          refine (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr ?_ (by unfold covBump; simp)
          intro s hs; rcases eq_or_lt_of_le (show s ≤ t from hs) with hst | hs'
          · rw [hst]; unfold covBump; simp
          · simp [covBump, not_le_of_gt hs']
        have hright : HasDerivWithinAt (covBump t v) 0 (Ici t) t := by
          have h1 : HasDerivWithinAt p 0 (Ici t) t := by
            simpa [p', htu] using (hp t).hasDerivWithinAt
          refine (h1.congr_of_eventuallyEq ?_ (by simp [covBump, p, htu]))
          filter_upwards [Ico_mem_nhdsGE huv] with s hs
          simp [covBump, p, htu, hs.1, hs.2.le]
        have h0 : covBumpDeriv t v t = 0 := by unfold covBumpDeriv; simp
        rw [h0]
        exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := t)]; exact hleft.union hright)
      · rcases eq_or_lt_of_le hgt_v with htv | hlt_v
        · rw [← htv] at huv ⊢
          have hright : HasDerivWithinAt (covBump u t) 0 (Ici t) t := by
            refine (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr ?_ (by unfold covBump; simp)
            intro s hs; rcases eq_or_lt_of_le (show t ≤ s from hs) with hts | hs'
            · rw [← hts]; unfold covBump; simp
            · simp [covBump, not_le_of_gt hs']
          have hleft : HasDerivWithinAt (covBump u t) 0 (Iic t) t := by
            have h1 : HasDerivWithinAt p 0 (Iic t) t := by
              simpa [p', ← htv] using (hp t).hasDerivWithinAt
            refine (h1.congr_of_eventuallyEq ?_ (by simp [covBump, p, ← htv]))
            filter_upwards [Ioc_mem_nhdsLE huv] with s hs
            simp [covBump, p, ← htv, hs.1.le, hs.2]
          have h0 : covBumpDeriv u t t = 0 := by unfold covBumpDeriv; simp
          rw [h0]
          exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := t)]; exact hleft.union hright)
        · have hev : covBump u v =ᶠ[𝓝 t] p := by
            filter_upwards [Ioo_mem_nhds hgt_u hlt_v] with s hs
            simp [covBump, p, hs.1.le, hs.2.le]
          have hd : covBumpDeriv u v t = p' t := by simp [covBumpDeriv, p', hgt_u.le, hlt_v.le]
          rw [hd]; exact (hp t).congr_of_eventuallyEq hev

private lemma covBump_contDiff {u v : ℝ} (huv : u < v) : ContDiff ℝ 1 (covBump u v) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (covBump_hasDerivAt huv t).differentiableAt, ?_⟩
  have heq : deriv (covBump u v) = covBumpDeriv u v :=
    funext fun t => (covBump_hasDerivAt huv t).deriv
  rw [heq]
  have heq2 : covBumpDeriv u v = fun t =>
      if t ≤ u then 0 else if t ≤ v then 2 * ((t - u) * (v - t)) * ((v - t) - (t - u)) else 0 := by
    ext t; unfold covBumpDeriv
    by_cases htu : t ≤ u
    · rw [if_pos htu]
      by_cases h1 : u ≤ t ∧ t ≤ v
      · rw [if_pos h1]; have : t = u := le_antisymm htu h1.1; subst this; ring
      · rw [if_neg h1]
    · rw [if_neg htu]
      by_cases htv : t ≤ v
      · rw [if_pos htv, if_pos ⟨le_of_not_ge htu, htv⟩]
      · rw [if_neg htv, if_neg (fun h => htv h.2)]
  rw [heq2]
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const (fun t ht => by subst ht; ring))
    continuous_id continuous_const (fun t ht => by subst ht; simp [huv.le])

private lemma fund_lemma_cov {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (horth : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 → ∫ t in a..b, g t * η t = 0) :
    ∀ t ∈ Icc a b, g t = 0 := by
  have hioo : ∀ t₀ ∈ Ioo a b, g t₀ = 0 := by
    intro t₀ ht₀
    by_contra hne
    have hpos_case : ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) →
        (∀ η, ContDiff ℝ 1 η → η a = 0 → η b = 0 → ∫ t in a..b, h t * η t = 0) →
        0 < h t₀ → False := by
      intro h hh horth_h hpos
      have hcont_at : ContinuousAt h t₀ := hh.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
      obtain ⟨δ₁, hδ₁, hδ₁_p⟩ := Metric.continuousAt_iff.mp hcont_at (h t₀ / 2) (half_pos hpos)
      let δ : ℝ := min (min δ₁ (t₀ - a)) (b - t₀) / 2
      have hδ_pos : 0 < δ := by
        have h1 : 0 < t₀ - a := sub_pos.mpr ht₀.1
        have h2 : 0 < b - t₀ := sub_pos.mpr ht₀.2
        positivity
      let u : ℝ := t₀ - δ
      let v : ℝ := t₀ + δ
      have hau : a < u := by
        have : δ ≤ (t₀ - a) / 2 := by
          dsimp [δ]; linarith [min_le_left (min δ₁ (t₀ - a)) (b - t₀), min_le_right δ₁ (t₀ - a)]
        dsimp [u]; linarith
      have hvb : v < b := by
        have : δ ≤ (b - t₀) / 2 := by
          dsimp [δ]; linarith [min_le_right (min δ₁ (t₀ - a)) (b - t₀)]
        dsimp [v]; linarith
      have huv : u < v := by dsimp [u, v]; linarith
      have hηa : covBump u v a = 0 := by simp [covBump, not_le_of_gt hau]
      have hηb : covBump u v b = 0 := by simp [covBump, not_le_of_gt hvb]
      have h0 := horth_h (covBump u v) (covBump_contDiff huv) hηa hηb
      have hη_cont : Continuous (covBump u v) := (covBump_contDiff huv).continuous
      have hint_all : ∀ s₁ s₂, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
          IntervalIntegrable (fun t => h t * covBump u v t) volume s₁ s₂ := fun s₁ s₂ hs1 hs12 hs2 =>
        ((hh.mono (fun t ht => by
          rw [Set.uIcc_of_le hs12] at ht; exact ⟨hs1.trans ht.1, ht.2.trans hs2⟩)).mul
          hη_cont.continuousOn).intervalIntegrable
      have hsplit : ∫ t in a..b, h t * covBump u v t = ∫ t in u..v, h t * covBump u v t := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all a u le_rfl hau.le (huv.le.trans hvb.le))
          (hint_all u v hau.le huv.le hvb.le)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_all a v le_rfl (hau.le.trans huv.le) hvb.le)
          (hint_all v b (hau.le.trans huv.le) hvb.le le_rfl)
        have hz1 : ∫ t in a..u, h t * covBump u v t = 0 := by
          have : ∫ t in a..u, h t * covBump u v t = ∫ _t in a..u, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hau.le] at ht
              rcases eq_or_lt_of_le ht.2 with rfl | hlt
              · simp [covBump]
              · simp [covBump, not_le_of_gt hlt]
          rw [this, intervalIntegral.integral_zero]
        have hz2 : ∫ t in v..b, h t * covBump u v t = 0 := by
          have : ∫ t in v..b, h t * covBump u v t = ∫ _t in v..b, (0 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hvb.le] at ht
              rcases eq_or_lt_of_le ht.1 with rfl | hlt
              · simp [covBump]
              · simp [covBump, not_le_of_gt hlt]
          rw [this, intervalIntegral.integral_zero]
        linarith
      have hlo_pt : ∀ t ∈ Icc u v, (h t₀ / 2) * covBump u v t ≤ h t * covBump u v t := by
        intro t ht
        have hdist : dist t t₀ < δ₁ := by
          have hδ_le : δ ≤ δ₁ / 2 := by
            dsimp [δ]; linarith [min_le_left (min δ₁ (t₀ - a)) (b - t₀), min_le_left δ₁ (t₀ - a)]
          rw [Real.dist_eq]
          have : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          linarith
        have hht : h t₀ / 2 ≤ h t := by
          have := (abs_lt.mp (Real.dist_eq _ _ ▸ hδ₁_p hdist)).1; linarith
        have hη_nn : 0 ≤ covBump u v t := by unfold covBump; split_ifs <;> positivity
        exact mul_le_mul_of_nonneg_right hht hη_nn
      have hmid_pos : 0 < ∫ t in u..v, covBump u v t := by
        refine intervalIntegral.integral_pos huv hη_cont.continuousOn
          (fun t _ => by unfold covBump; split_ifs <;> positivity)
          ⟨t₀, ⟨by dsimp [u]; linarith, by dsimp [v]; linarith⟩, ?_⟩
        simp only [covBump, show u ≤ t₀ by dsimp [u]; linarith,
          show t₀ ≤ v by dsimp [v]; linarith, and_self, ↓reduceIte]
        have h1 : t₀ - u = δ := by dsimp [u]; ring
        have h2 : v - t₀ = δ := by dsimp [v]; ring
        rw [h1, h2]; positivity
      have hge : (h t₀ / 2) * (∫ t in u..v, covBump u v t) ≤ ∫ t in u..v, h t * covBump u v t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on huv.le
          ((continuous_const.mul hη_cont).intervalIntegrable u v)
          (hint_all u v hau.le huv.le hvb.le) hlo_pt
      linarith [mul_pos (half_pos hpos) hmid_pos]
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact hpos_case (fun t => -g t) hg.neg
        (fun η h1 h2 h3 => by
          have : (fun t => -g t * η t) = fun t => -(g t * η t) := by ext t; ring
          rw [this, intervalIntegral.integral_neg, horth η h1 h2 h3, neg_zero])
        (by linarith)
    · exact hpos_case g hg horth hpos
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hta | hgt_a
  · rw [← hta] at ht ⊢
    have hlim : Tendsto g (𝓝[>] a) (𝓝 (g a)) :=
      (hg a ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT hab] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs; exact (hioo s hs).symm
  · rcases eq_or_lt_of_le ht.2 with htb | hlt_b
    · rw [htb] at ht ⊢
      have hlim : Tendsto g (𝓝[<] b) (𝓝 (g b)) :=
        (hg b ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_id.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [Ioo_mem_nhdsLT hab] with s hs; exact ⟨hs.1.le, hs.2.le⟩))
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT hab] with s hs; exact (hioo s hs).symm
    · exact hioo t ⟨hgt_a, hlt_b⟩

/-- **Roughgarden–Tardos (2002) core algebraic inequality** for affine latencies `a u + b`. -/
private lemma rt_affine_ineq {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) :
    (a * u + b) * v ≤ (1 / 4 : ℝ) * ((a * u + b) * u) + (a * v + b) * v := by
  nlinarith [sq_nonneg (v - u / 2), mul_nonneg hb hu, mul_nonneg ha (sq_nonneg (v - u / 2))]

/-- **Theorem 4 (`euler_lagrange_noether_kepler_and_roughgarden_tardos`)**:
1. Fundamental Lemma of the Calculus of Variations & 1D Euler–Lagrange equation (exact IBP +
   first-variation `HasDerivAt` via compact uniform continuity & MVT + ODE `L_q = d/dt L_v`).
2. Beltrami identity (`q' L_v - L₀ = const` for autonomous Lagrangians) & `n`-D Noether
   quasi-symmetry conservation law (plus cyclic coordinate, translation, and 2D rotation laws).
3. Kepler's 2nd Law (central-force angular momentum conservation & constant areal velocity `L₀/2`).
4. **Roughgarden–Tardos (2002) Universal `4/3` Affine-Latency Price of Anarchy** (general finite
   congestion-game VI + finite path-set Wardrop bridge + direct **`D51.IsBraessWardrop` /
   `D51.braessTotalLatency`** bridge closing `D51`'s Braess PoA gap + sharpness at `c = 0`).
5. Concrete witnesses covering all 4 sections. -/
theorem euler_lagrange_noether_kepler_and_roughgarden_tardos :
    -- (1) Fundamental Lemma of CoV + 1D Euler–Lagrange equation
    (∀ (a b : ℝ) (g : ℝ → ℝ), a < b → ContinuousOn g (Icc a b) →
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 → ∫ t in a..b, g t * η t = 0) →
      ∀ t ∈ Icc a b, g t = 0) ∧
    (∀ (a b : ℝ) (F dF : ℝ → ℝ → ℝ), a < b →
      (∀ ε ∈ Icc (-1 : ℝ) 1, IntervalIntegrable (fun t => F ε t) volume a b) →
      (∀ t ∈ Icc a b, ∀ s ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun r => F r t) (dF s t) s) →
      ContinuousOn (Function.uncurry dF) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) →
      HasDerivAt (fun ε => ∫ t in a..b, F ε t) (∫ t in a..b, dF 0 t) 0) ∧
    (∀ (a b : ℝ) (Lq Lv dLv : ℝ → ℝ),
      a < b →
      (∀ t ∈ Icc a b, HasDerivAt Lv (dLv t) t) →
      ContinuousOn Lq (Icc a b) → ContinuousOn Lv (Icc a b) → ContinuousOn dLv (Icc a b) →
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 →
        ∫ t in a..b, (Lq t * η t + Lv t * deriv η t) = 0) →
      ∀ t ∈ Icc a b, Lq t = dLv t) ∧
    -- (2) Beltrami identity & n-D Noether quasi-symmetry conservation law
    (∀ (L₀ : ℝ → ℝ → ℝ) (q q' Lq Lv dLv : ℝ → ℝ) (t : ℝ),
      HasDerivAt q (q' t) t → HasDerivAt q' (deriv q' t) t →
      HasDerivAt (fun s => L₀ (q s) (q' s)) (Lq t * q' t + Lv t * deriv q' t) t →
      HasDerivAt Lv (dLv t) t → Lq t = dLv t →
      HasDerivAt (fun s => q' s * Lv s - L₀ (q s) (q' s)) 0 t) ∧
    (∀ {n : ℕ} (Lq Lv dLv ξ dξ : Fin n → ℝ → ℝ) (K dK : ℝ → ℝ) (t : ℝ),
      (∀ i, HasDerivAt (Lv i) (dLv i t) t) →
      (∀ i, HasDerivAt (ξ i) (dξ i t) t) →
      HasDerivAt K (dK t) t →
      (∀ i, Lq i t = dLv i t) →
      (∑ i : Fin n, (Lq i t * ξ i t + Lv i t * dξ i t)) = dK t →
      HasDerivAt (fun s => (∑ i : Fin n, Lv i s * ξ i s) - K s) 0 t) ∧
    -- (3) Kepler's 2nd Law (angular momentum conservation & constant areal velocity)
    (∀ (x y vx vy f : ℝ → ℝ) (r θ dr dθ : ℝ → ℝ) (a b : ℝ),
      (∀ t : ℝ, HasDerivAt x (vx t) t ∧ HasDerivAt y (vy t) t ∧
        HasDerivAt vx (f t * x t) t ∧ HasDerivAt vy (f t * y t) t) →
      (∀ t : ℝ, HasDerivAt (fun s => x s * vy s - y s * vx s) 0 t) ∧
      (∀ t : ℝ, x t * vy t - y t * vx t = x a * vy a - y a * vx a) ∧
      ((∀ t : ℝ, x t = r t * Real.cos (θ t) ∧ y t = r t * Real.sin (θ t) ∧
          HasDerivAt r (dr t) t ∧ HasDerivAt θ (dθ t) t ∧
          vx t = dr t * Real.cos (θ t) - r t * Real.sin (θ t) * dθ t ∧
          vy t = dr t * Real.sin (θ t) + r t * Real.cos (θ t) * dθ t) →
        ∀ t : ℝ,
          (1 / 2 : ℝ) * (r t) ^ 2 * dθ t = (1 / 2 : ℝ) * (x a * vy a - y a * vx a) ∧
          ∫ s in a..b, (1 / 2 : ℝ) * (r s) ^ 2 * dθ s =
            ((x a * vy a - y a * vx a) / 2) * (b - a))) ∧
    -- (4) Roughgarden–Tardos (2002) Universal 4/3 Affine-Latency Price of Anarchy + D51 Braess bridge
    (∀ {E : Type*} (S : Finset E) (a b u v : E → ℝ),
      (∀ e ∈ S, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ u e ∧ 0 ≤ v e) →
      (∑ e ∈ S, (a e * u e + b e) * (u e - v e) ≤ 0) →
      (∑ e ∈ S, (a e * u e + b e) * u e) ≤ (4 / 3 : ℝ) * ∑ e ∈ S, (a e * v e + b e) * v e) ∧
    (∀ (c x y z x' y' z' : ℝ), 0 ≤ c →
      D51.IsBraessWardrop c x y z → D51.IsBraessFlow x' y' z' →
      D51.braessTotalLatency c x y z ≤ (4 / 3 : ℝ) * D51.braessTotalLatency c x' y' z') ∧
    -- (5) Concrete witnesses across all 4 sections
    (pendulumEnergy 1 0 1 = 1 / 2 ∧
     (hermiteProb 0 = 1 ∧ hermiteProb 1 = Polynomial.X ∧
      hermiteProb 2 = Polynomial.X ^ 2 - 1 ∧
      ouGen (fun x => (hermiteProb 3).eval x) 2 = -3 * (hermiteProb 3).eval 2 ∧
      ∫ x : ℝ, (hermiteProb 2).eval x * (hermiteProb 2).eval x * stdGaussPdf x = 2) ∧
     (gamblerProb 4 (1 / 2) 1 = 1 / 4 ∧ gamblerProb 4 (2 / 3) 1 = 8 / 15 ∧
      (∑ i : Fin 2, (![1 / 2, 1 / 4] : Fin 2 → ℝ) i / (1 - ![1 / 2, 1 / 4] i)) = 4 / 3) ∧
     (D51.IsBraessWardrop 0 0 0 1 ∧ D51.braessTotalLatency 0 0 0 1 = 2 ∧
      D51.braessTotalLatency 0 (1 / 2) (1 / 2) 0 = 3 / 2 ∧
      (2 : ℝ) = (4 / 3 : ℝ) * (3 / 2 : ℝ))) := by
  refine ⟨fun a b g => fund_lemma_cov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- First variation differentiation under the integral sign via compact uniform continuity & MVT
    intro a b F dF hab hint_F hdF hcont_dF
    have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have huc : UniformContinuousOn (Function.uncurry dF) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) :=
      hcomp.uniformContinuousOn_of_continuous hcont_dF
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have hba : 0 < b - a := sub_pos.mpr hab
    have hη_pos : 0 < δ / (2 * (b - a)) := by positivity
    obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / (2 * (b - a))) hη_pos
    refine ⟨min ρ 1, lt_min hρ_pos zero_lt_one, fun ε hε_ne hε_dist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hε_dist
    have hε_abs_le1 : |ε| ≤ 1 := hε_dist.le.trans (min_le_right _ _)
    have hε_mem : ε ∈ Icc (-1 : ℝ) 1 := abs_le.mp hε_abs_le1
    have hε_ne0 : ε ≠ 0 := hε_ne
    have hdiff_bound : ∀ t ∈ Icc a b, |ε⁻¹ * (F ε t - F 0 t) - dF 0 t| ≤ δ / (2 * (b - a)) := by
      intro t ht
      have hcont_s : ContinuousOn (fun s => F s t) (Icc (min 0 ε) (max 0 ε)) :=
        fun s hs => (hdF t ht s (by
          constructor
          · exact (le_min (by norm_num) hε_mem.1).trans hs.1
          · exact hs.2.trans (max_le (by norm_num) hε_mem.2))).continuousAt.continuousWithinAt
      have hmvt : ∃ c ∈ Ioo (min 0 ε) (max 0 ε), dF c t = (F ε t - F 0 t) / ε := by
        rcases lt_or_gt_of_ne hε_ne0 with hneg | hpos
        · obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope (fun s => F s t) (fun s => dF s t) hneg
            (by simpa [min_eq_right hneg.le, max_eq_left hneg.le] using hcont_s)
            (fun s hs => hdF t ht s ⟨hε_mem.1.trans hs.1.le, hs.2.le.trans (by norm_num)⟩)
          refine ⟨c, by simpa [min_eq_right hneg.le, max_eq_left hneg.le] using hc, ?_⟩
          rw [hval, zero_sub]; field_simp; ring
        · obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope (fun s => F s t) (fun s => dF s t) hpos
            (by simpa [min_eq_left hpos.le, max_eq_right hpos.le] using hcont_s)
            (fun s hs => hdF t ht s ⟨by linarith [hs.1], hs.2.le.trans hε_mem.2⟩)
          refine ⟨c, by simpa [min_eq_left hpos.le, max_eq_right hpos.le] using hc, ?_⟩
          rw [hval]; ring
      obtain ⟨c, hc, hval⟩ := hmvt
      have hc_mem : c ∈ Icc (-1 : ℝ) 1 :=
        ⟨(le_min (by norm_num) hε_mem.1).trans hc.1.le, hc.2.le.trans (max_le (by norm_num) hε_mem.2)⟩
      have hcd : dist (c, t) (0, t) < ρ := by
        have hc_abs : |c| < |ε| := by
          rcases lt_or_gt_of_ne hε_ne0 with hneg | hpos
          · rw [min_eq_right hneg.le, max_eq_left hneg.le] at hc
            rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
          · rw [min_eq_left hpos.le, max_eq_right hpos.le] at hc
            rw [abs_of_pos hc.1, abs_of_pos hpos]; linarith [hc.2]
        have hlt : dist c 0 < ρ := by
          rw [Real.dist_eq, sub_zero]; exact hc_abs.trans (hε_dist.trans_le (min_le_left _ _))
        simpa [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg : (0 : ℝ) ≤ dist c 0)] using hlt
      have hclose := hρ_uc (c, t) ⟨hc_mem, ht⟩ (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩ hcd
      rw [Real.dist_eq] at hclose
      have heq_sl : ε⁻¹ * (F ε t - F 0 t) = dF c t := by rw [hval]; ring
      rw [heq_sl]; exact hclose.le
    have hslope_eq : slope (fun ε => ∫ t in a..b, F ε t) 0 ε - ∫ t in a..b, dF 0 t =
        ∫ t in a..b, (ε⁻¹ * (F ε t - F 0 t) - dF 0 t) := by
      have hdF0_int : IntervalIntegrable (fun t => dF 0 t) volume a b :=
        (hcont_dF.comp (continuousOn_const.prodMk continuousOn_id)
          (fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩)).intervalIntegrable_of_Icc hab.le
      rw [slope_def_field, sub_zero, ← intervalIntegral.integral_sub (hint_F ε hε_mem) (hint_F 0 ⟨by norm_num, by norm_num⟩),
        div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (((hint_F ε hε_mem).sub (hint_F 0 ⟨by norm_num, by norm_num⟩)).const_mul ε⁻¹) hdF0_int]
    rw [Real.dist_eq, hslope_eq]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ / (2 * (b - a)))
      (f := fun t => ε⁻¹ * (F ε t - F 0 t) - dF 0 t)
      (fun t ht => by
        rw [Set.uIoc_of_le hab.le] at ht
        simpa [Real.norm_eq_abs] using hdiff_bound t ⟨ht.1.le, ht.2⟩)
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hnorm
    have : δ / (2 * (b - a)) * (b - a) = δ / 2 := by field_simp [hba.ne']
    linarith
  · -- 1D Euler–Lagrange from exact first-variation orthogonality + IBP
    intro a b Lq Lv dLv hab hLv_d hLq_c hLv_c hdLv_c hvar
    have hEL : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η a = 0 → η b = 0 →
        ∫ t in a..b, (Lq t - dLv t) * η t = 0 := by
      intro η hη hηa hηb
      have h0 := hvar η hη hηa hηb
      have hη_d : ∀ t : ℝ, HasDerivAt η (deriv η t) t := fun t =>
        (hη.differentiable le_rfl t).hasDerivAt
      have hη'_c : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη).2
      have hibp : ∫ t in a..b, (dLv t * η t + Lv t * deriv η t) = 0 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => Lv t * η t) (f' := fun t => dLv t * η t + Lv t * deriv η t)
          (fun t ht => by
            rw [Set.uIcc_of_le hab.le] at ht
            exact (hLv_d t ht).mul (hη_d t))
          (((hdLv_c.mul hη.continuous.continuousOn).add (hLv_c.mul hη'_c.continuousOn)).intervalIntegrable_of_Icc hab.le)
        dsimp only at h; rw [h, hηa, hηb, mul_zero, mul_zero, sub_self]
      have hsplit : (fun t => (Lq t - dLv t) * η t) =
          fun t => (Lq t * η t + Lv t * deriv η t) - (dLv t * η t + Lv t * deriv η t) := by
        ext t; ring
      have hint1 : IntervalIntegrable (fun t => Lq t * η t + Lv t * deriv η t) volume a b :=
        ((hLq_c.mul hη.continuous.continuousOn).add (hLv_c.mul hη'_c.continuousOn)).intervalIntegrable_of_Icc hab.le
      have hint2 : IntervalIntegrable (fun t => dLv t * η t + Lv t * deriv η t) volume a b :=
        ((hdLv_c.mul hη.continuous.continuousOn).add (hLv_c.mul hη'_c.continuousOn)).intervalIntegrable_of_Icc hab.le
      rw [hsplit, intervalIntegral.integral_sub hint1 hint2, h0, hibp, sub_self]
    intro t ht
    exact sub_eq_zero.mp (fund_lemma_cov hab (hLq_c.sub hdLv_c) hEL t ht)
  · -- Beltrami identity
    intro L₀ q q' Lq Lv dLv t _ hq'd hL₀d hLvd hEL
    exact ((hq'd.mul hLvd).sub hL₀d).congr_deriv (by rw [hEL]; ring)
  · -- n-D Noether quasi-symmetry conservation law
    intro n Lq Lv dLv ξ dξ K dK t hLvd hξd hKd hEL hsym
    have hsum_d : HasDerivAt (fun s => ∑ i : Fin n, Lv i s * ξ i s)
        (∑ i : Fin n, (dLv i t * ξ i t + Lv i t * dξ i t)) t := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hLvd i).mul (hξd i)
      exact h.congr_deriv (Finset.sum_congr rfl fun i _ => rfl)
    refine (hsum_d.sub hKd).congr_deriv ?_
    have : ∑ i : Fin n, (dLv i t * ξ i t + Lv i t * dξ i t) =
        ∑ i : Fin n, (Lq i t * ξ i t + Lv i t * dξ i t) :=
      Finset.sum_congr rfl fun i _ => by rw [hEL i]
    rw [this, hsym, sub_self]
  · -- Kepler's 2nd Law
    intro x y vx vy f r θ dr dθ a b hode
    have hLd : ∀ t : ℝ, HasDerivAt (fun s => x s * vy s - y s * vx s) 0 t := fun t => by
      obtain ⟨hx, hy, hvx, hvy⟩ := hode t
      exact ((hx.mul hvy).sub (hy.mul hvx)).congr_deriv (by ring)
    have hLconst : ∀ t : ℝ, x t * vy t - y t * vx t = x a * vy a - y a * vx a := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hLd s).differentiableAt) (fun s => (hLd s).deriv) t a
    refine ⟨hLd, hLconst, ?_⟩
    intro hpol t
    have hcalc : ∀ s : ℝ, (1 / 2 : ℝ) * (r s) ^ 2 * dθ s = (x a * vy a - y a * vx a) / 2 := fun s => by
      obtain ⟨hxs, hys, _, _, hvxs, hvys⟩ := hpol s
      have htrig := Real.sin_sq_add_cos_sq (θ s)
      have hxy : x s * vy s - y s * vx s = (r s) ^ 2 * dθ s := by
        rw [hxs, hys, hvxs, hvys]; linear_combination (r s) ^ 2 * dθ s * htrig
      linarith [hLconst s]
    exact ⟨by linarith [hcalc t], by simp_rw [hcalc, intervalIntegral.integral_const, smul_eq_mul]; ring⟩
  · -- Roughgarden–Tardos (2002) Universal 4/3 Affine-Latency Price of Anarchy
    intro E S a b u v hnn hvi
    have h1 : ∑ e ∈ S, (a e * u e + b e) * u e ≤ ∑ e ∈ S, (a e * u e + b e) * v e := by
      have : (∑ e ∈ S, (a e * u e + b e) * u e) - (∑ e ∈ S, (a e * u e + b e) * v e) =
          ∑ e ∈ S, (a e * u e + b e) * (u e - v e) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
      linarith
    have h2 : ∑ e ∈ S, (a e * u e + b e) * v e ≤
        (1 / 4 : ℝ) * (∑ e ∈ S, (a e * u e + b e) * u e) + ∑ e ∈ S, (a e * v e + b e) * v e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun e he => rt_affine_ineq (hnn e he).1 (hnn e he).2.1 (hnn e he).2.2.1
    linarith
  · -- Direct D51 Braess bridge: every Braess Wardrop equilibrium has PoA ≤ 4/3 for all c ≥ 0
    intro c x y z x' y' z' hc hW hF
    obtain ⟨⟨hx, hy, hz, hsum⟩, h1, h2, h3⟩ := hW
    obtain ⟨hx', hy', hz', hsum'⟩ := hF
    let aE : Fin 5 → ℝ := ![1, 0, 0, 1, 0]
    let bE : Fin 5 → ℝ := ![0, 1, 1, 0, c]
    let uE : Fin 5 → ℝ := ![x + z, y, x, y + z, z]
    let vE : Fin 5 → ℝ := ![x' + z', y', x', y' + z', z']
    have hcu : D51.braessTotalLatency c x y z = ∑ e : Fin 5, (aE e * uE e + bE e) * uE e := by
      simp [D51.braessTotalLatency, Fin.sum_univ_five, aE, bE, uE]; ring
    have hcv : D51.braessTotalLatency c x' y' z' = ∑ e : Fin 5, (aE e * vE e + bE e) * vE e := by
      simp [D51.braessTotalLatency, Fin.sum_univ_five, aE, bE, vE]; ring
    let c1 := (x + z) + 1
    let c2 := 1 + (y + z)
    let c3 := (x + z) + c + (y + z)
    let m := min c1 (min c2 c3)
    have hvi : ∑ e : Fin 5, (aE e * uE e + bE e) * (uE e - vE e) ≤ 0 := by
      have hlhs : ∑ e : Fin 5, (aE e * uE e + bE e) * (uE e - vE e) =
          (x * c1 + y * c2 + z * c3) - (x' * c1 + y' * c2 + z' * c3) := by
        simp [Fin.sum_univ_five, aE, bE, uE, vE, c1, c2, c3]; ring
      have heq_m : x * c1 + y * c2 + z * c3 = m := by
        have hx_m : x * c1 = x * m := by
          rcases eq_or_lt_of_le hx with rfl | hpx
          · simp
          · have hle := h1 hpx; rw [show m = c1 by exact le_antisymm (min_le_left _ _) (le_min le_rfl (le_min hle.1 hle.2))]
        have hy_m : y * c2 = y * m := by
          rcases eq_or_lt_of_le hy with rfl | hpy
          · simp
          · have hle := h2 hpy; rw [show m = c2 by exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) (le_min hle.1 (le_min le_rfl hle.2))]
        have hz_m : z * c3 = z * m := by
          rcases eq_or_lt_of_le hz with rfl | hpz
          · simp
          · have hle := h3 hpz; rw [show m = c3 by exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) (le_min hle.1 (le_min hle.2 le_rfl))]
        rw [hx_m, hy_m, hz_m]; linear_combination hsum * m
      have hge_m : m ≤ x' * c1 + y' * c2 + z' * c3 := by
        have hm1 : m ≤ c1 := min_le_left _ _
        have hm2 : m ≤ c2 := (min_le_right _ _).trans (min_le_left _ _)
        have hm3 : m ≤ c3 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left hm1 hx', mul_le_mul_of_nonneg_left hm2 hy',
          mul_le_mul_of_nonneg_left hm3 hz']
      linarith
    have h1_rt : ∑ e : Fin 5, (aE e * uE e + bE e) * uE e ≤ ∑ e : Fin 5, (aE e * uE e + bE e) * vE e := by
      have : (∑ e : Fin 5, (aE e * uE e + bE e) * uE e) - (∑ e : Fin 5, (aE e * uE e + bE e) * vE e) =
          ∑ e : Fin 5, (aE e * uE e + bE e) * (uE e - vE e) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
      linarith
    have h2_rt : ∑ e : Fin 5, (aE e * uE e + bE e) * vE e ≤
        (1 / 4 : ℝ) * (∑ e : Fin 5, (aE e * uE e + bE e) * uE e) +
          ∑ e : Fin 5, (aE e * vE e + bE e) * vE e := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ => rt_affine_ineq ?_ ?_ ?_
      · fin_cases e <;> norm_num [aE]
      · fin_cases e <;> (simp [bE]; try linarith)
      · fin_cases e <;> (simp [uE]; try linarith)
    rw [hcu, hcv]; linarith
  · -- Concrete witnesses across all 4 sections
    refine ⟨by unfold pendulumEnergy; norm_num, ?_, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, hermiteProb_ou_eigen 3 2, ?_⟩
      · simp [hermiteProb]
      · simp [hermiteProb]; ring
      · simpa using hermite_orth_aux 2 2
    · refine ⟨by norm_num [gamblerProb], by norm_num [gamblerProb], ?_⟩
      norm_num [Fin.sum_univ_two]
    · refine ⟨?_, ?_, ?_, by norm_num⟩
      · refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          fun h => by norm_num at h, fun h => by norm_num at h, fun _ => by norm_num⟩
      · norm_num [D51.braessTotalLatency]
      · norm_num [D51.braessTotalLatency]

end TheoryLab.NNSubRiemannian.D57
