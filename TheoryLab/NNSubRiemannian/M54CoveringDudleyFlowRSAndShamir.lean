import Mathlib
import TheoryLab.NNSubRiemannian.M51CodingBoundsBellTsirelsonAndQuantum

/-!
# M54 (`M-19` | NEW Level-2 Frontier: Covering–Packing & Volumetric `ℝ^d` Bounds, Multi-Scale Dudley Chaining, Ford–Fulkerson Max-Flow Min-Cut & Dilworth/Mirsky, Berlekamp–Welch RS Decoding & Shamir `(t, n)` Secret Sharing, and 1D Gaussian EPI / De Bruijn / Stam & Exact Gumbel–Max Softmax)

Opens brand-new Level-2 frontier **`M-19`** (**243rd Lean file**, opening **Tier-19**!), uniting
metric entropy & chaining (closing **`M-10`**'s Dudley chaining gap!), combinatorial optimization
& poset duality, algebraic coding & threshold cryptography, and exact continuous information theory:

1. **Covering–Packing Duality, `MeasureTheory.volume` Ball Bounds, Sub-Gaussian Max, Multi-Scale
   Dudley Chaining, GEV Max-Stability & Exact Gumbel–Max Softmax
   (`covering_packing_dudley_and_gumbel_max`)**:
   - Arbitrary pseudo-metric duality `M(2ε) ≤ N(ε) ≤ N_int(ε) ≤ M(ε)` for every totally bounded set.
   - True `MeasureTheory.volume` bounds on `EuclideanSpace ℝ (Fin d)` unit ball `B₂^d`:
     `(1 / ε)^d ≤ N(ε, B₂^d) ≤ N_int(ε, B₂^d) ≤ (1 + 2 / ε)^d` for all `d : ℕ` and `ε > 0`.
   - Finite sub-Gaussian maximal inequality `𝔼[max_{a ∈ S} X_a] ≤ σ √(2 log |S|)` for all `σ ≥ 0`
     and nonempty `S`, via Jensen on `Real.exp` and optimal Chernoff tuning.
   - Full multi-scale finite Dudley chaining (tree form + metric `ε_k`-cover corollary + `B₂^d`
     volumetric corollary closing `M-10`'s chaining gap!).
   - GEV max-stability for Gumbel, Fréchet, and Weibull families for all `n ≥ 1`.
   - Exact continuous `MeasureTheory.integral` Gumbel–Max Softmax theorem
     `∫ x : ℝ, gumbelPdf x * ∏_{j ≠ i} gumbelCdf (x + z i - z j) = exp(z i) / ∑_j exp(z j)`,
     plus exact Gumbel-max CDF `∏_j gumbelCdf (y - z j) = gumbelCdf (y - log (∑_j exp(z j)))`.

2. **Ford–Fulkerson Max-Flow Min-Cut & Mirsky / Dilworth Poset Dualities
   (`max_flow_min_cut_and_dilworth_mirsky`)**:
   - Weak duality for arbitrary real-valued skew-symmetric flows across all `(s, t)`-cuts.
   - Full Ford–Fulkerson augmenting-path theorem on any finite network `(Fin n, cap : Fin n → Fin n → ℕ)`:
     existence of an integer optimal flow `f*` (and nonnegative flow `fPos* : Fin n → Fin n → ℕ`)
     and an `(s, t)`-cut `S*` with `flowVal s f* = cutCap cap S*`, dominating all real flows.
   - Mirsky's theorem (min antichain cover = max chain) on any finite partial order.
   - Dilworth's theorem (min chain cover = max antichain, Galvin's 1994 induction) on any finite
     partial order, with pairwise disjoint nonempty chains and exact weak duality.

3. **Berlekamp–Welch Reed–Solomon Decoding & Shamir `(t, n)` Secret Sharing
   (`berlekamp_welch_and_shamir_secret_sharing`)**:
   - Extending `M51`'s RS-MDS attainment: Berlekamp–Welch (1986) key-equation existence
     (`E.Monic`, `E.natDegree ≤ t`, `Q = E * P`) and uniqueness (`Q' = E' * P`, `Q' / E' = P`) over
     ANY field `K` whenever `1 ≤ k` and `k + 2t ≤ n`, plus unique codeword recovery and direct
     bridge to `M51`'s polynomial-evaluation encoder.
   - Shamir `(t, n)` threshold secret sharing over ANY finite field `K`: exact Lagrange
     reconstruction from ANY `t` shares, exact `(t - 1)`-share bijection, and exact uniform
     fiber count `|K|^(t - 1 - |T|)` for every subset `T` with `|T| ≤ t - 1`.

4. **1D Gaussian EPI / De Bruijn / Stam & Concrete Witnesses
   (`gaussian_epi_debruijn_stam_and_m54_witness`)**:
   - Exact 1D Gaussian Entropy Power Inequality (both `v₁ + v₂` and `a² v₁ + b² v₂`).
   - Exact De Bruijn identity `∂_t h(v + t) = ½ I(v + t)`, exact 1D heat equation
     `∂_v g(v, x) = ½ ∂_x² g(v, x)`, exact unit density `∫ g(v, x) dx = 1`, and exact Fisher
     information integral `∫ (-x / v)² g(v, x) dx = 1 / v`.
   - Exact Gaussian Stam equality `1 / I(v₁ + v₂) = 1 / I(v₁) + 1 / I(v₂)` and general
     Cauchy–Schwarz / variational Stam inequality `I₁ I₂ / (I₁ + I₂) ≤ a² I₁ + b² I₂`.
   - Concrete witnesses: `d = 2` unit ball `4 ≤ N(1/2) ≤ 25`, `4`-node network flow = cut = `3`,
     `[5, 2, 4]_7` RS Berlekamp–Welch decoding, `(2, 3)` Shamir over `ZMod 5`, exact Gumbel–Max
     `softmax(0, log 3) = (1/4, 3/4)`, and Gaussian EPI/Stam at `(v₁, v₂) = (3, 1)`.
-/

namespace TheoryLab.NNSubRiemannian.M54

open scoped BigOperators Pointwise
open MeasureTheory Filter Topology Polynomial

/-! ### Section 1: Covering–Packing, `ℝ^d` Volume Bounds, Dudley Chaining & Gumbel–Max -/

/-- External `ε`-cover of a set `S` in a pseudo-metric space. -/
def IsEpsCover {X : Type*} [PseudoMetricSpace X] (S : Set X) (T : Finset X) (ε : ℝ) : Prop :=
  ∀ x ∈ S, ∃ t ∈ T, dist x t ≤ ε

/-- Internal `ε`-cover of a set `S` (`T ⊆ S`). -/
def IsInternalEpsCover {X : Type*} [PseudoMetricSpace X] (S : Set X) (T : Finset X) (ε : ℝ) :
    Prop :=
  (∀ t ∈ T, t ∈ S) ∧ IsEpsCover S T ε

/-- Strict `ε`-packing of a set `S` (`P ⊆ S`, pairwise distance `> ε`). -/
def IsEpsPacking {X : Type*} [PseudoMetricSpace X] (S : Set X) (P : Finset X) (ε : ℝ) : Prop :=
  (∀ p ∈ P, p ∈ S) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ε < dist p q

/-- External covering number `N(S, ε)`. -/
noncomputable def covNum {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset X, IsEpsCover S T ε ∧ T.card = k}

/-- Internal covering number `N_int(S, ε)`. -/
noncomputable def intCovNum {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset X, IsInternalEpsCover S T ε ∧ T.card = k}

/-- Packing number `M(S, ε)`. -/
noncomputable def packNum {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset X, IsEpsPacking S P ε ∧ P.card = k}

private lemma packing_card_le_cover_card {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P T : Finset X} {ε : ℝ}
    (hP : IsEpsPacking S P (2 * ε)) (hT : IsEpsCover S T ε) :
    P.card ≤ T.card := by
  classical
  have hmap : ∀ p ∈ P, ∃ t ∈ T, dist p t ≤ ε := fun p hp => hT p (hP.1 p hp)
  choose f hfT hfdist using hmap
  let g : X → X := fun p => if hp : p ∈ P then f p hp else p
  have hg_maps : ∀ p ∈ P, g p ∈ T := by
    intro p hp; simp [g, hp, hfT p hp]
  have hg_inj : Set.InjOn g (P : Set X) := by
    intro p hp q hq hEq
    by_contra hne
    have hp' : p ∈ P := hp
    have hq' : q ∈ P := hq
    simp only [g, hp', hq', dite_true] at hEq
    have hgt : 2 * ε < dist p q := hP.2 p hp' q hq' hne
    have htri : dist p q ≤ 2 * ε := by
      calc dist p q ≤ dist p (f p hp') + dist (f p hp') q := dist_triangle _ _ _
        _ = dist p (f p hp') + dist q (f q hq') := by rw [hEq, dist_comm (f q hq') q]
        _ ≤ ε + ε := add_le_add (hfdist p hp') (hfdist q hq')
        _ = 2 * ε := by ring
    linarith
  exact Finset.card_le_card_of_injOn g hg_maps hg_inj

private lemma exists_max_packing {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {ε : ℝ} (hTB : TotallyBounded S) (hε : 0 < ε) :
    ∃ P : Finset X, IsEpsPacking S P ε ∧ P.card = packNum S ε ∧
      ∀ Q : Finset X, IsEpsPacking S Q ε → Q.card ≤ P.card := by
  classical
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp hTB) (ε / 2) (half_pos hε)
  let T : Finset X := ht_fin.toFinset
  have hTcov : IsEpsCover S T (ε / 2) := by
    intro x hx
    have hx' : x ∈ ⋃ y ∈ t, Metric.ball y (ε / 2) := ht_cov hx
    rcases Set.mem_iUnion₂.mp hx' with ⟨y, hyt, hxy⟩
    exact ⟨y, ht_fin.mem_toFinset.mpr hyt, (Metric.mem_ball.mp hxy).le⟩
  let A : Set ℕ := {k : ℕ | ∃ P : Finset X, IsEpsPacking S P ε ∧ P.card = k}
  have hAne : A.Nonempty := ⟨0, ∅, ⟨fun _ h => absurd h (Finset.not_mem_empty _),
    fun _ h => absurd h (Finset.not_mem_empty _)⟩, rfl⟩
  have hAbdd : BddAbove A := ⟨T.card, by
    rintro k ⟨P, hP, rfl⟩
    have hP2 : IsEpsPacking S P (2 * (ε / 2)) := by
      simpa [mul_div_cancel₀ ε (two_ne_zero : (2 : ℝ) ≠ 0)] using hP
    exact packing_card_le_cover_card hP2 hTcov⟩
  have hmem : sSup A ∈ A := Nat.sSup_mem hAne hAbdd
  rcases hmem with ⟨P, hP, hcard⟩
  refine ⟨P, hP, hcard, fun Q hQ => ?_⟩
  rw [hcard]
  exact le_csSup hAbdd ⟨Q, hQ, rfl⟩

private lemma max_packing_is_internal_cover {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {P : Finset X} {ε : ℝ} (hε : 0 < ε)
    (hP : IsEpsPacking S P ε) (hmax : ∀ Q : Finset X, IsEpsPacking S Q ε → Q.card ≤ P.card) :
    IsInternalEpsCover S P ε := by
  classical
  refine ⟨hP.1, fun x hx => ?_⟩
  by_contra hno
  push_neg at hno
  have hxnot : x ∉ P := fun hxP => by
    have := hno x hxP
    rw [dist_self] at this
    linarith
  have hQ : IsEpsPacking S (insert x P) ε := by
    refine ⟨fun y hy => ?_, fun p hp q hq hne => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hyP
      · exact hx
      · exact hP.1 y hyP
    · rcases Finset.mem_insert.mp hp with rfl | hpP <;>
        rcases Finset.mem_insert.mp hq with rfl | hqP
      · exact absurd rfl hne
      · exact hno q hqP
      · rw [dist_comm]; exact hno p hpP
      · exact hP.2 p hpP q hqP hne
  have hle := hmax (insert x P) hQ
  rw [Finset.card_insert_of_not_mem hxnot] at hle
  omega

private lemma covering_packing_duality_aux {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {ε : ℝ} (hTB : TotallyBounded S) (hε : 0 < ε) :
    packNum S (2 * ε) ≤ covNum S ε ∧ covNum S ε ≤ intCovNum S ε ∧
      intCovNum S ε ≤ packNum S ε := by
  classical
  obtain ⟨P, hP, hPcard, hPmax⟩ := exists_max_packing hTB hε
  obtain ⟨P2, hP2, hP2card, _⟩ := exists_max_packing hTB (by linarith : 0 < 2 * ε)
  have hPint : IsInternalEpsCover S P ε := max_packing_is_internal_cover hε hP hPmax
  have hInt_ne : {k : ℕ | ∃ T : Finset X, IsInternalEpsCover S T ε ∧ T.card = k}.Nonempty :=
    ⟨P.card, P, hPint, rfl⟩
  have hExt_ne : {k : ℕ | ∃ T : Finset X, IsEpsCover S T ε ∧ T.card = k}.Nonempty :=
    ⟨P.card, P, hPint.2, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hP2card]
    rcases Nat.sInf_mem hExt_ne with ⟨T, hT, hTcard⟩
    rw [covNum, ← hTcard]
    exact packing_card_le_cover_card hP2 hT
  · rcases Nat.sInf_mem hInt_ne with ⟨T, hT, hTcard⟩
    exact csInf_le (OrderBot.bddBelow _) ⟨T, hT.2, hTcard⟩
  · rw [← hPcard]
    exact csInf_le (OrderBot.bddBelow _) ⟨P, hPint, rfl⟩

private lemma euclid_volume_closedBall (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have htrans : Metric.closedBall x r = (fun y => (-x) + y) ⁻¹' Metric.closedBall 0 r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rw [show -x + y = y - x by abel]
  have hscale : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext y
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz
  rw [htrans, measure_preimage_add, hscale, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hr d), smul_eq_mul]

private lemma euclid_unit_ball_vol_bounds (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (1 / ε) ^ d ≤ (covNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ∧
    (intCovNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ≤
      (1 + 2 / ε) ^ d := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.closedBall (0 : E) 1
  have hTB : TotallyBounded B := (isCompact_closedBall (0 : E) 1).totallyBounded
  have hv_pos : 0 < volume B :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hv_lt_top : volume B < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  obtain ⟨P, hP, hPcard, hPmax⟩ := exists_max_packing hTB hε
  have hPint : IsInternalEpsCover B P ε := max_packing_is_internal_cover hε hP hPmax
  constructor
  · -- Lower bound: (1 / ε)^d ≤ N(B, ε)
    have hExt_ne : {k : ℕ | ∃ T : Finset E, IsEpsCover B T ε ∧ T.card = k}.Nonempty :=
      ⟨P.card, P, hPint.2, rfl⟩
    rcases Nat.sInf_mem hExt_ne with ⟨T, hT, hTcard⟩
    have hcov : B ⊆ ⋃ t ∈ T, Metric.closedBall t ε := by
      intro x hx
      rcases hT x hx with ⟨t, htT, hdist⟩
      exact Set.mem_biUnion htT (Metric.mem_closedBall.mpr hdist)
    have hvol : volume B ≤ (T.card : ENNReal) * (ENNReal.ofReal (ε ^ d) * volume B) := by
      calc volume B ≤ volume (⋃ t ∈ T, Metric.closedBall t ε) := measure_mono hcov
        _ ≤ ∑ t ∈ T, volume (Metric.closedBall t ε) := measure_biUnion_finset_le T _
        _ = ∑ _t ∈ T, ENNReal.ofReal (ε ^ d) * volume B :=
            Finset.sum_congr rfl fun t _ => euclid_volume_closedBall d t hε
        _ = (T.card : ENNReal) * (ENNReal.ofReal (ε ^ d) * volume B) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal ((T.card : ℝ) * ε ^ d) := by
      have hmul : volume B * (1 : ENNReal) ≤
          volume B * ((T.card : ENNReal) * ENNReal.ofReal (ε ^ d)) := by
        simpa [mul_one, mul_comm, mul_left_comm, mul_assoc] using hvol
      have h2 := (ENNReal.mul_le_mul_iff_right hv_pos.ne' hv_lt_top.ne).mp hmul
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hreal : (1 : ℝ) ≤ (T.card : ℝ) * ε ^ d := by
      rw [← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    rw [covNum, ← hTcard, one_div, inv_pow]
    calc (ε ^ d)⁻¹ = 1 * (ε ^ d)⁻¹ := by ring
      _ ≤ ((T.card : ℝ) * ε ^ d) * (ε ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (T.card : ℝ) := by field_simp
  · -- Upper bound: N_int(B, ε) ≤ M(B, ε) ≤ (1 + 2 / ε)^d
    have hdisj : (P : Set E).PairwiseDisjoint fun p => Metric.closedBall p (ε / 2) := by
      intro p hp q hq hne
      rw [Function.onFun, Set.disjoint_left]
      intro z hzp hzq
      have hgt : ε < dist p q := hP.2 p hp q hq hne
      have hle : dist p q ≤ ε := by
        calc dist p q ≤ dist p z + dist z q := dist_triangle _ _ _
          _ = dist z p + dist z q := by rw [dist_comm p z]
          _ ≤ ε / 2 + ε / 2 :=
              add_le_add (Metric.mem_closedBall.mp hzp) (Metric.mem_closedBall.mp hzq)
          _ = ε := by ring
      linarith
    have hsub : (⋃ p ∈ P, Metric.closedBall p (ε / 2)) ⊆ Metric.closedBall (0 : E) (1 + ε / 2) := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨p, hpP, hzp⟩
      rw [Metric.mem_closedBall]
      calc dist z 0 ≤ dist z p + dist p 0 := dist_triangle _ _ _
        _ ≤ ε / 2 + 1 := add_le_add (Metric.mem_closedBall.mp hzp)
            (Metric.mem_closedBall.mp (hP.1 p hpP))
        _ = 1 + ε / 2 := by ring
    have hvol : (P.card : ENNReal) * (ENNReal.ofReal ((ε / 2) ^ d) * volume B) ≤
        ENNReal.ofReal ((1 + ε / 2) ^ d) * volume B := by
      calc (P.card : ENNReal) * (ENNReal.ofReal ((ε / 2) ^ d) * volume B)
          = ∑ _p ∈ P, ENNReal.ofReal ((ε / 2) ^ d) * volume B := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ p ∈ P, volume (Metric.closedBall p (ε / 2)) :=
              Finset.sum_congr rfl fun p _ => (euclid_volume_closedBall d p (half_pos hε)).symm
        _ = volume (⋃ p ∈ P, Metric.closedBall p (ε / 2)) :=
              (measure_biUnion_finset hdisj fun _ _ => Metric.isClosed_closedBall.measurableSet).symm
        _ ≤ volume (Metric.closedBall (0 : E) (1 + ε / 2)) := measure_mono hsub
        _ = ENNReal.ofReal ((1 + ε / 2) ^ d) * volume B :=
              euclid_volume_closedBall d 0 (by linarith)
    have hcancel : ENNReal.ofReal ((P.card : ℝ) * (ε / 2) ^ d) ≤
        ENNReal.ofReal ((1 + ε / 2) ^ d) := by
      have hmul : volume B * ((P.card : ENNReal) * ENNReal.ofReal ((ε / 2) ^ d)) ≤
          volume B * ENNReal.ofReal ((1 + ε / 2) ^ d) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hvol
      have h2 := (ENNReal.mul_le_mul_iff_right hv_pos.ne' hv_lt_top.ne).mp hmul
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hreal : (P.card : ℝ) * (ε / 2) ^ d ≤ (1 + ε / 2) ^ d :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hPbound : (P.card : ℝ) ≤ (1 + 2 / ε) ^ d := by
      have hfrac : (1 + ε / 2) / (ε / 2) = 1 + 2 / ε := by field_simp; ring
      rw [← hfrac, div_pow]
      exact (le_div_iff₀ (by positivity)).mpr hreal
    have hInt_le_P : intCovNum B ε ≤ P.card :=
      csInf_le (OrderBot.bddBelow _) ⟨P, hPint, rfl⟩
    exact (Nat.cast_le.mpr hInt_le_P).trans hPbound

private lemma subGauss_max_le {Ω α : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (S : Finset α) (hS : S.Nonempty) (X : α → Ω → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (hSG : ∀ a ∈ S, ∀ lam : ℝ, 0 < lam →
      ∑ ω, p ω * Real.exp (lam * X a ω) ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) :
    ∑ ω, p ω * S.sup' hS (fun a => X a ω) ≤ σ * Real.sqrt (2 * Real.log (S.card : ℝ)) := by
  let Emax : ℝ := ∑ ω, p ω * S.sup' hS (fun a => X a ω)
  have hbound : ∀ lam : ℝ, 0 < lam →
      Emax ≤ Real.log (S.card : ℝ) / lam + lam * σ ^ 2 / 2 := by
    intro lam hlam
    have h1 : Real.exp (lam * Emax) ≤ ∑ ω, p ω * Real.exp (lam * S.sup' hS (fun a => X a ω)) := by
      have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
        (p := fun ω => lam * S.sup' hS (fun a => X a ω)) (fun ω _ => hp_nn ω) hp_sum
        (fun _ _ => Set.mem_univ _)
      simpa [Emax, Finset.mul_sum, mul_left_comm, smul_eq_mul] using hj
    have h2 : ∑ ω, p ω * Real.exp (lam * S.sup' hS (fun a => X a ω)) ≤
        (S.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
      calc ∑ ω, p ω * Real.exp (lam * S.sup' hS (fun a => X a ω))
          ≤ ∑ ω, p ω * ∑ a ∈ S, Real.exp (lam * X a ω) := by
              refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp_nn ω)
              obtain ⟨a₀, ha₀, heq⟩ := Finset.exists_mem_eq_sup' hS (fun a => X a ω)
              rw [heq]
              exact Finset.single_le_sum (f := fun a => Real.exp (lam * X a ω))
                (fun a _ => (Real.exp_pos _).le) ha₀
        _ = ∑ a ∈ S, ∑ ω, p ω * Real.exp (lam * X a ω) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ ≤ ∑ _a ∈ S, Real.exp (lam ^ 2 * σ ^ 2 / 2) :=
              Finset.sum_le_sum fun a ha => hSG a ha lam hlam
        _ = (S.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpos_card : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hlog := Real.log_le_log (Real.exp_pos _) (h1.trans h2)
    rw [Real.log_exp, Real.log_mul hpos_card.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := (le_div_iff₀' hlam).mpr hlog
    calc Emax ≤ (Real.log (S.card : ℝ) + lam ^ 2 * σ ^ 2 / 2) / lam := hdiv
      _ = Real.log (S.card : ℝ) / lam + lam * σ ^ 2 / 2 := by field_simp
  by_cases hσ0 : σ = 0
  · rw [hσ0, zero_mul]
    by_contra hpos
    push_neg at hpos
    have hlog_nn : 0 ≤ Real.log (S.card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hS.card_pos)
    let lam : ℝ := (Real.log (S.card : ℝ) + 1) / Emax
    have hlam : 0 < lam := div_pos (by linarith) hpos
    have hb := hbound lam hlam
    rw [hσ0] at hb
    simp only [zero_pow (two_ne_zero : 2 ≠ 0), mul_zero, zero_div, add_zero] at hb
    have hmul := (le_div_iff₀ hlam).mp hb
    have heq : Emax * lam = Real.log (S.card : ℝ) + 1 := mul_div_cancel₀ _ hpos.ne'
    linarith
  · have hσp : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
    by_cases hc1 : S.card = 1
    · rw [hc1, Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push_neg at hpos
      let lam : ℝ := Emax / σ ^ 2
      have hlam : 0 < lam := div_pos hpos (sq_pos_of_pos hσp)
      have hb := hbound lam hlam
      rw [hc1, Nat.cast_one, Real.log_one, zero_div, zero_add] at hb
      have : lam * σ ^ 2 / 2 = Emax / 2 := by dsimp only [lam]; field_simp
      linarith
    · have hlog_pos : 0 < Real.log (S.card : ℝ) :=
        Real.log_pos (by
          have : 1 < S.card := Nat.lt_of_le_of_ne hS.card_pos (Ne.symm hc1)
          exact_mod_cast this)
      let lam : ℝ := Real.sqrt (2 * Real.log (S.card : ℝ)) / σ
      have hlam : 0 < lam := div_pos (Real.sqrt_pos.mpr (by linarith)) hσp
      have hb := hbound lam hlam
      refine hb.trans_eq ?_
      have hsq : Real.sqrt (2 * Real.log (S.card : ℝ)) ^ 2 = 2 * Real.log (S.card : ℝ) :=
        Real.sq_sqrt (by linarith)
      have hsq' : Real.sqrt (Real.log (S.card : ℝ) * 2) ^ 2 = Real.log (S.card : ℝ) * 2 :=
        Real.sq_sqrt (by linarith)
      have hsne : Real.sqrt (2 * Real.log (S.card : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith)).ne'
      dsimp only [lam]
      field_simp
      nlinarith [hsq, hsq']

private lemma dudley_chaining_tree {Ω α : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1)
    (X : α → Ω → ℝ) :
    ∀ (K : ℕ) (T : Fin (K + 1) → Finset α) (hT_ne : ∀ k, (T k).Nonempty)
      (x₀ : α) (_hT0 : T 0 = {x₀}) (π : Fin K → α → α)
      (_hπ : ∀ k y, y ∈ T k.succ → π k y ∈ T k.castSucc)
      (δ : Fin K → ℝ) (_hδ : ∀ k, 0 ≤ δ k)
      (_hSG : ∀ k, ∀ y ∈ T k.succ, ∀ lam : ℝ, 0 < lam →
        ∑ ω, p ω * Real.exp (lam * (X y ω - X (π k y) ω)) ≤
          Real.exp (lam ^ 2 * (δ k) ^ 2 / 2)),
      ∑ ω, p ω * (T (Fin.last K)).sup' (hT_ne (Fin.last K)) (fun x => X x ω) ≤
        (∑ ω, p ω * X x₀ ω) +
          ∑ k : Fin K, δ k * Real.sqrt (2 * Real.log ((T k.succ).card : ℝ)) := by
  intro K
  induction K with
  | zero =>
    intro T hT_ne x₀ hT0 _ _ _ _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    refine le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)
    congr 1
    have hT' : T (Fin.last 0) = {x₀} := hT0
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun x hx => by
        rw [hT', Finset.mem_singleton] at hx; rw [hx]
    · exact Finset.le_sup' (fun x => X x ω) (by rw [hT']; exact Finset.mem_singleton_self x₀)
  | succ K ih =>
    intro T hT_ne x₀ hT0 π hπ δ hδ hSG
    let T' : Fin (K + 1) → Finset α := fun k => T k.castSucc
    let hT'_ne : ∀ k, (T' k).Nonempty := fun k => hT_ne k.castSucc
    let π' : Fin K → α → α := fun k => π k.castSucc
    let δ' : Fin K → ℝ := fun k => δ k.castSucc
    have hIH := ih T' hT'_ne x₀ hT0 π'
      (fun k y hy => hπ k.castSucc y hy) δ' (fun k => hδ k.castSucc)
      (fun k y hy lam hlam => hSG k.castSucc y hy lam hlam)
    let kL : Fin (K + 1) := Fin.last K
    have hstep_pt : ∀ ω,
        (T (Fin.last (K + 1))).sup' (hT_ne (Fin.last (K + 1))) (fun x => X x ω) ≤
        (T' (Fin.last K)).sup' (hT'_ne (Fin.last K)) (fun y => X y ω) +
        (T kL.succ).sup' (hT_ne kL.succ) (fun y => X y ω - X (π kL y) ω) := by
      intro ω
      refine Finset.sup'_le _ _ fun x hx => ?_
      have hpx : π kL x ∈ T' (Fin.last K) := hπ kL x hx
      have h1 : X (π kL x) ω ≤ (T' (Fin.last K)).sup' (hT'_ne (Fin.last K)) (fun y => X y ω) :=
        Finset.le_sup' (fun y => X y ω) hpx
      have h2 : X x ω - X (π kL x) ω ≤
          (T kL.succ).sup' (hT_ne kL.succ) (fun y => X y ω - X (π kL y) ω) :=
        Finset.le_sup' (fun y => X y ω - X (π kL y) ω) hx
      linarith
    have hE_split :
        ∑ ω, p ω * (T (Fin.last (K + 1))).sup' (hT_ne (Fin.last (K + 1))) (fun x => X x ω) ≤
        ∑ ω, p ω * (T' (Fin.last K)).sup' (hT'_ne (Fin.last K)) (fun y => X y ω) +
        ∑ ω, p ω * (T kL.succ).sup' (hT_ne kL.succ) (fun y => X y ω - X (π kL y) ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hstep_pt ω) (hp_nn ω)
    have hSG_last := subGauss_max_le p hp_nn hp_sum (T kL.succ) (hT_ne kL.succ)
      (fun y ω => X y ω - X (π kL y) ω) (hδ kL) (hSG kL)
    calc ∑ ω, p ω * (T (Fin.last (K + 1))).sup' (hT_ne (Fin.last (K + 1))) (fun x => X x ω)
        ≤ ((∑ ω, p ω * X x₀ ω) +
            ∑ k : Fin K, δ' k * Real.sqrt (2 * Real.log ((T' k.succ).card : ℝ))) +
          δ kL * Real.sqrt (2 * Real.log ((T kL.succ).card : ℝ)) :=
            hE_split.trans (add_le_add hIH hSG_last)
      _ = (∑ ω, p ω * X x₀ ω) +
          ∑ k : Fin (K + 1), δ k * Real.sqrt (2 * Real.log ((T k.succ).card : ℝ)) := by
            rw [Fin.sum_univ_castSucc, add_assoc]

/-- Standard Gumbel CDF `exp(-exp(-x))`. -/
noncomputable def gumbelCdf (x : ℝ) : ℝ := Real.exp (-Real.exp (-x))

/-- Standard Gumbel PDF `exp(-x) * exp(-exp(-x))`. -/
noncomputable def gumbelPdf (x : ℝ) : ℝ := Real.exp (-x) * Real.exp (-Real.exp (-x))

/-- Standard Fréchet CDF `exp(-x^(-α))` (`x > 0`). -/
noncomputable def frechetCdf (α x : ℝ) : ℝ := Real.exp (-(x ^ (-α)))

/-- Standard Weibull CDF `exp(-(-x)^α)` (`x < 0`). -/
noncomputable def weibullCdf (α x : ℝ) : ℝ := Real.exp (-((-x) ^ α))

private lemma gumbel_weighted_integral {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-x) * Real.exp (-c * Real.exp (-x))) ∧
    ∫ x : ℝ, Real.exp (-x) * Real.exp (-c * Real.exp (-x)) = c⁻¹ := by
  let F : ℝ → ℝ := fun x => c⁻¹ * Real.exp (-c * Real.exp (-x))
  let f : ℝ → ℝ := fun x => Real.exp (-x) * Real.exp (-c * Real.exp (-x))
  have hderiv : ∀ x : ℝ, HasDerivAt F (f x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ => -c * Real.exp (-t)) (-c * (Real.exp (-x) * (-1))) x :=
      h2.const_mul (-c)
    have h4 : HasDerivAt (fun t : ℝ => Real.exp (-c * Real.exp (-t)))
        (Real.exp (-c * Real.exp (-x)) * (-c * (Real.exp (-x) * (-1)))) x :=
      (Real.hasDerivAt_exp _).comp x h3
    have h5 := h4.const_mul c⁻¹
    refine h5.congr_deriv ?_
    dsimp only [f]
    field_simp
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have htop : Tendsto F atTop (𝓝 c⁻¹) := by
    have h0 : Tendsto (fun x : ℝ => -c * Real.exp (-x)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      simpa using hexp0.const_mul (-c)
    simpa [F] using (Real.continuous_exp.continuousAt.tendsto.comp h0).const_mul c⁻¹
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -c * Real.exp (-x)) atBot atBot := by
      have hexpTop : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
        Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
      have hpos : Tendsto (fun x : ℝ => c * Real.exp (-x)) atBot atTop :=
        Tendsto.const_mul_atTop hc hexpTop
      exact (tendsto_neg_atTop_atBot.comp hpos).congr (fun x => by
        dsimp only [Function.comp_apply]; ring)
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).const_mul c⁻¹
  have hint_top : IntegrableOn f (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (continuous_iff_continuousAt.mpr fun x =>
      (hderiv x).continuousAt).continuousWithinAt
      (fun x _ => hderiv x) (fun x _ => hf_nn x) htop
  have hneg_deriv : ∀ x : ℝ, HasDerivAt (fun t => -F (-t)) (f (-x)) x := fun x => by
    have := ((hderiv (-x)).comp x (hasDerivAt_id x).neg).neg
    refine this.congr_deriv (by ring)
  have hneg_top : Tendsto (fun t : ℝ => -F (-t)) atTop (𝓝 0) := by
    simpa using (hbot.comp tendsto_neg_atTop_atBot).neg
  have hint_neg : IntegrableOn (fun x => f (-x)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (continuous_iff_continuousAt.mpr fun x =>
      (hneg_deriv x).continuousAt).continuousWithinAt
      (fun x _ => hneg_deriv x) (fun x _ => hf_nn (-x)) hneg_top
  have hint_Iio : IntegrableOn f (Set.Iio 0) := by
    have hpre : (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext x; simp
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) volume := by
      rw [hpre]; exact hint_neg
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Iio (0 : ℝ))).mp hcomp
  have hint_bot : IntegrableOn f (Set.Iic 0) :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable f := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hint_bot.union hint_top
  refine ⟨hint, ?_⟩
  have heq := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  dsimp only [f] at heq
  simpa using heq

/-- **Theorem 1 (`covering_packing_dudley_and_gumbel_max`)**:
1. Pseudo-metric covering–packing duality `M(2ε) ≤ N(ε) ≤ N_int(ε) ≤ M(ε)`.
2. `MeasureTheory.volume` bounds `(1 / ε)^d ≤ N(ε, B₂^d) ≤ N_int(ε, B₂^d) ≤ (1 + 2 / ε)^d`.
3. Finite sub-Gaussian maximal inequality `𝔼[max_{a ∈ S} X_a] ≤ σ √(2 log |S|)`.
4. Full multi-scale finite Dudley chaining (metric `ε_k`-cover form, closing `M-10`'s gap!).
5. GEV max-stability (Gumbel, Fréchet, Weibull) for all `n ≥ 1`.
6. Exact continuous `MeasureTheory.integral` Gumbel–Max Softmax identity & Gumbel-max CDF. -/
theorem covering_packing_dudley_and_gumbel_max :
    -- (1) Arbitrary pseudo-metric covering–packing duality
    (∀ {X : Type*} [PseudoMetricSpace X] (S : Set X) (ε : ℝ),
      TotallyBounded S → 0 < ε →
      packNum S (2 * ε) ≤ covNum S ε ∧ covNum S ε ≤ intCovNum S ε ∧
        intCovNum S ε ≤ packNum S ε) ∧
    -- (2) True volume ball covering bounds on EuclideanSpace ℝ (Fin d)
    (∀ (d : ℕ) (ε : ℝ), 0 < ε →
      (1 / ε) ^ d ≤ (covNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ∧
      (intCovNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ε : ℝ) ≤
        (1 + 2 / ε) ^ d) ∧
    -- (3) Finite sub-Gaussian maximal inequality
    (∀ {Ω α : Type*} [Fintype Ω] (p : Ω → ℝ) (S : Finset α) (hS : S.Nonempty)
       (X : α → Ω → ℝ) (σ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → 0 ≤ σ →
      (∀ a ∈ S, ∀ lam : ℝ, 0 < lam →
        ∑ ω, p ω * Real.exp (lam * X a ω) ≤ Real.exp (lam ^ 2 * σ ^ 2 / 2)) →
      ∑ ω, p ω * S.sup' hS (fun a => X a ω) ≤ σ * Real.sqrt (2 * Real.log (S.card : ℝ))) ∧
    -- (4) Multi-scale metric Dudley chaining (closing M-10's gap!)
    (∀ {Ω α : Type*} [Fintype Ω] [PseudoMetricSpace α] (K : ℕ) (p : Ω → ℝ)
       (S : Finset α) (hS : S.Nonempty) (T : Fin (K + 1) → Finset α) (hT_ne : ∀ k, (T k).Nonempty)
       (x₀ : α) (ε : Fin (K + 1) → ℝ) (X : α → Ω → ℝ) (σ : ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 → 0 ≤ σ → (∀ k, 0 ≤ ε k) →
      T 0 = {x₀} → T (Fin.last K) = S →
      (∀ k, IsInternalEpsCover (S : Set α) (T k) (ε k)) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ lam : ℝ, 0 < lam →
        ∑ ω, p ω * Real.exp (lam * (X x ω - X y ω)) ≤
          Real.exp (lam ^ 2 * (σ * dist x y) ^ 2 / 2)) →
      ∑ ω, p ω * S.sup' hS (fun x => X x ω) ≤
        (∑ ω, p ω * X x₀ ω) +
          ∑ k : Fin K, σ * ε k.castSucc * Real.sqrt (2 * Real.log ((T k.succ).card : ℝ))) ∧
    -- (5) GEV max-stability (Gumbel, Fréchet, Weibull)
    (∀ (n : ℕ), 0 < n →
      (∀ x : ℝ, gumbelCdf (x + Real.log (n : ℝ)) ^ n = gumbelCdf x) ∧
      (∀ α x : ℝ, 0 < α → 0 < x → frechetCdf α ((n : ℝ) ^ α⁻¹ * x) ^ n = frechetCdf α x) ∧
      (∀ α x : ℝ, 0 < α → x < 0 → weibullCdf α ((n : ℝ) ^ (-α⁻¹) * x) ^ n = weibullCdf α x)) ∧
    -- (6) Exact Gumbel–Max Softmax integral & Gumbel-max CDF
    (∀ (d : ℕ) (z : Fin d → ℝ) (i : Fin d),
      (∫ x : ℝ, gumbelPdf x = 1) ∧
      Integrable (fun x : ℝ =>
        gumbelPdf x * ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j)) ∧
      (∫ x : ℝ, gumbelPdf x * ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j)) =
        Real.exp (z i) / ∑ j : Fin d, Real.exp (z j) ∧
      (∀ y : ℝ, ∏ j : Fin d, gumbelCdf (y - z j) =
        gumbelCdf (y - Real.log (∑ j : Fin d, Real.exp (z j))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X _ S ε hTB hε
    exact covering_packing_duality_aux hTB hε
  · intro d ε hε
    exact euclid_unit_ball_vol_bounds d hε
  · intro Ω α _ p S hS X σ hp_nn hp_sum hσ hSG
    exact subGauss_max_le p hp_nn hp_sum S hS X hσ hSG
  · intro Ω α _ _ K p S hS T hT_ne x₀ ε X σ hp_nn hp_sum hσ hε hT0 hTK hcov hSG
    have hpick : ∀ (k : Fin K) (y : α), y ∈ T k.succ →
        ∃ z ∈ T k.castSucc, dist y z ≤ ε k.castSucc := fun k y hy =>
      (hcov k.castSucc).2 y ((hcov k.succ).1 y hy)
    classical
    let π : Fin K → α → α := fun k y =>
      if hy : y ∈ T k.succ then Classical.choose (hpick k y hy) else x₀
    have hπ_mem : ∀ k y, y ∈ T k.succ → π k y ∈ T k.castSucc := by
      intro k y hy; simp only [π, hy, dite_true]; exact (Classical.choose_spec (hpick k y hy)).1
    have hπ_dist : ∀ k y, y ∈ T k.succ → dist y (π k y) ≤ ε k.castSucc := by
      intro k y hy; simp only [π, hy, dite_true]; exact (Classical.choose_spec (hpick k y hy)).2
    have htree := dudley_chaining_tree p hp_nn hp_sum X K T hT_ne x₀ hT0 π hπ_mem
      (fun k => σ * ε k.castSucc) (fun k => mul_nonneg hσ (hε k.castSucc))
      (fun k y hy lam hlam => by
        have hyS : y ∈ S := (hcov k.succ).1 y hy
        have hzS : π k y ∈ S := (hcov k.castSucc).1 (π k y) (hπ_mem k y hy)
        refine (hSG y hyS (π k y) hzS lam hlam).trans (Real.exp_le_exp.mpr ?_)
        have hd := hπ_dist k y hy
        have hmul : σ * dist y (π k y) ≤ σ * ε k.castSucc :=
          mul_le_mul_of_nonneg_left hd hσ
        have hsq : (σ * dist y (π k y)) ^ 2 ≤ (σ * ε k.castSucc) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hσ dist_nonneg) hmul 2
        nlinarith [sq_nonneg lam])
    subst hTK
    exact htree
  · intro n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine ⟨fun x => ?_, fun α x hα hx => ?_, fun α x hα hx => ?_⟩
    · simp only [gumbelCdf, ← Real.exp_nat_mul]
      congr 1
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hnp]
      field_simp
    · simp only [frechetCdf, ← Real.exp_nat_mul]
      congr 1
      have hexp : α⁻¹ * (-α) = -1 := by field_simp [hα.ne']
      rw [Real.mul_rpow (Real.rpow_nonneg hnp.le _) hx.le,
        ← Real.rpow_mul hnp.le, hexp, Real.rpow_neg_one]
      have : (n : ℝ) * -((n : ℝ)⁻¹ * x ^ (-α)) = -(x ^ (-α)) := by field_simp
      rw [this]
    · simp only [weibullCdf, ← Real.exp_nat_mul]
      congr 1
      have hnx : 0 < -x := by linarith
      have heq : -((n : ℝ) ^ (-α⁻¹) * x) = (n : ℝ) ^ (-α⁻¹) * (-x) := by ring
      rw [heq, Real.mul_rpow (Real.rpow_nonneg hnp.le _) hnx.le,
        ← Real.rpow_mul hnp.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
      have : (n : ℝ) * -((n : ℝ)⁻¹ * (-x) ^ α) = -((-x) ^ α) := by field_simp
      rw [this]
  · intro d z i
    have hsum_pos : 0 < ∑ j : Fin d, Real.exp (z j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
    let c : ℝ := (∑ j : Fin d, Real.exp (z j)) / Real.exp (z i)
    have hc_pos : 0 < c := div_pos hsum_pos (Real.exp_pos _)
    have hfun_eq : ∀ x : ℝ,
        gumbelPdf x * ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j) =
        Real.exp (-x) * Real.exp (-c * Real.exp (-x)) := by
      intro x
      simp only [gumbelPdf, gumbelCdf, mul_assoc, ← Real.exp_sum]
      congr 1
      rw [← Real.exp_add]
      congr 1
      have hsum_exp : -Real.exp (-x) + ∑ j ∈ Finset.univ.erase i, -Real.exp (-(x + z i - z j)) =
          -(∑ j : Fin d, Real.exp (z j) / Real.exp (z i)) * Real.exp (-x) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_erase_add Finset.univ
          (fun j : Fin d => Real.exp (z j) / Real.exp (z i)) (Finset.mem_univ i)]
        rw [div_self (Real.exp_pos _).ne', neg_add, add_mul, neg_mul,
          Finset.sum_mul, ← Finset.sum_neg_distrib]
        have hstep : -Real.exp (-x) + -∑ j ∈ Finset.univ.erase i, Real.exp (-(x + z i - z j)) =
            -(∑ j ∈ Finset.univ.erase i, Real.exp (z j) / Real.exp (z i)) * Real.exp (-x) +
              (-Real.exp (-x)) := by
          rw [add_comm]
          congr 1
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [show -(x + z i - z j) = (z j - z i) + (-x) by ring, Real.exp_add, Real.exp_sub]
          ring
        linarith
      have hdiv_sum : ∑ j : Fin d, Real.exp (z j) / Real.exp (z i) = c := by
        dsimp only [c]; rw [Finset.sum_div]
      rw [hsum_exp, hdiv_sum]
    have hg := gumbel_weighted_integral hc_pos
    have hg1 := gumbel_weighted_integral one_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (fun x : ℝ => gumbelPdf x) = fun x : ℝ =>
          Real.exp (-x) * Real.exp (-1 * Real.exp (-x)) := by
        ext x; simp [gumbelPdf]
      rw [this, hg1.2, inv_one]
    · exact hg.1.congr (Eventually.of_forall fun x => (hfun_eq x).symm)
    · have hcongr : (∫ x : ℝ, gumbelPdf x *
          ∏ j ∈ Finset.univ.erase i, gumbelCdf (x + z i - z j)) =
          ∫ x : ℝ, Real.exp (-x) * Real.exp (-c * Real.exp (-x)) :=
        integral_congr_ae (Eventually.of_forall hfun_eq)
      rw [hcongr, hg.2]
      dsimp only [c]
      rw [inv_div]
    · intro y
      simp only [gumbelCdf, ← Real.exp_sum]
      congr 1
      rw [Finset.sum_neg_distrib, neg_sub, Real.exp_sub, Real.exp_log hsum_pos,
        show ∑ j : Fin d, Real.exp (-(y - z j)) =
            (∑ j : Fin d, Real.exp (z j)) * Real.exp (-y) by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Real.exp_add]; congr 1; ring]
      rw [Real.exp_neg]; ring

/-! ### Section 2: Ford–Fulkerson Max-Flow Min-Cut & Mirsky / Dilworth -/

/-- Skew-symmetric feasible `(s, t)`-flow with capacities `cap`. -/
def IsSkewFlow {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    (cap : Fin n → Fin n → R) (s t : Fin n) (f : Fin n → Fin n → R) : Prop :=
  (∀ u v, f u v = -f v u) ∧ (∀ u v, f u v ≤ cap u v) ∧
  (∀ v, v ≠ s → v ≠ t → ∑ w, f v w = 0)

/-- Value of a skew-symmetric flow out of source `s`. -/
def flowVal {n : ℕ} {R : Type*} [AddCommMonoid R] (s : Fin n) (f : Fin n → Fin n → R) : R :=
  ∑ w, f s w

/-- An `(s, t)`-cut `S ⊆ Fin n`. -/
def IsCut {n : ℕ} (s t : Fin n) (S : Finset (Fin n)) : Prop :=
  s ∈ S ∧ t ∉ S

/-- Capacity of cut `S`. -/
def cutCap {n : ℕ} {R : Type*} [AddCommMonoid R]
    (cap : Fin n → Fin n → R) (S : Finset (Fin n)) : R :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

private lemma flowVal_eq_cut_sum {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    {cap : Fin n → Fin n → R} {s t : Fin n} {f : Fin n → Fin n → R}
    {S : Finset (Fin n)} (hf : IsSkewFlow cap s t f) (hS : IsCut s t S) :
    flowVal s f = ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
  have h1 : ∑ u ∈ S, ∑ w, f u w = flowVal s f := by
    rw [Finset.sum_eq_single s]
    · rfl
    · intro u hu hne
      exact hf.2.2 u hne (fun ht => hS.2 (ht ▸ hu))
    · intro hs; exact absurd hS.1 hs
  have hsplit : ∑ u ∈ S, ∑ w, f u w =
      (∑ u ∈ S, ∑ v ∈ S, f u v) + (∑ u ∈ S, ∑ v ∈ Sᶜ, f u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_add_sum_compl S (fun v => f u v)).symm
  have hskew0 : ∑ u ∈ S, ∑ v ∈ S, f u v = 0 := by
    set x : R := ∑ u ∈ S, ∑ v ∈ S, f u v
    have hneg : x = -x := by
      calc x = ∑ u ∈ S, ∑ v ∈ S, (-f v u) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hf.1 u v
        _ = -(∑ u ∈ S, ∑ v ∈ S, f v u) := by simp_rw [Finset.sum_neg_distrib]
        _ = -x := by rw [Finset.sum_comm]
    have h2 : x + x = 0 := by
      conv_lhs => arg 1; rw [hneg]
      exact neg_add_cancel x
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : x + x < 0 :=
        calc x + x < 0 + x := add_lt_add_left hlt x
          _ = x := zero_add x
          _ < 0 := hlt
      exact lt_irrefl 0 (h2 ▸ this)
    · have : 0 < x + x :=
        calc 0 < x := hgt
          _ = 0 + x := (zero_add x).symm
          _ < x + x := add_lt_add_left hgt x
      exact lt_irrefl 0 (h2 ▸ this)
  rw [← h1, hsplit, hskew0, zero_add]

private lemma weak_duality_skew {n : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    {cap : Fin n → Fin n → R} {s t : Fin n} {f : Fin n → Fin n → R}
    {S : Finset (Fin n)} (hf : IsSkewFlow cap s t f) (hS : IsCut s t S) :
    flowVal s f ≤ cutCap cap S := by
  rw [flowVal_eq_cut_sum hf hS, cutCap]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hf.2.1 u v

private lemma exists_suffix_of_mem {α : Type*} [DecidableEq α] {R : α → α → Prop}
    : ∀ (l : List α) (x : α), x ∈ l → l.Nodup → l.IsChain R →
      ∃ l' : List α, l'.Nodup ∧ ∃ hne : l' ≠ [],
        l'.head hne = x ∧ (∀ hl : l ≠ [], l'.getLast hne = l.getLast hl) ∧ l'.IsChain R := by
  intro l
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    intro x hx hnd hch
    by_cases hxa : x = a
    · exact ⟨a :: rest, hnd, List.cons_ne_nil _ _, hxa.symm, fun _ => rfl, hch⟩
    · have hxrest : x ∈ rest := (List.mem_cons.mp hx).resolve_left hxa
      have hnd_rest : rest.Nodup := hnd.of_cons
      have hch_rest : rest.IsChain R := hch.tail
      obtain ⟨l', hnd', hne', hhd', hlast', hch'⟩ := ih x hxrest hnd_rest hch_rest
      have hrest_ne : rest ≠ [] := fun h => by subst h; cases hxrest
      refine ⟨l', hnd', hne', hhd', fun _ => ?_, hch'⟩
      rw [hlast' hrest_ne, List.getLast_cons hrest_ne]

private lemma exists_nodup_chain {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {a b : α} (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.Nodup ∧ ∃ hne : l ≠ [],
      l.head hne = a ∧ l.getLast hne = b ∧ l.IsChain R := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[b], List.nodup_singleton b, List.cons_ne_nil _ _, rfl, rfl,
      List.isChain_singleton b⟩
  | @head x y hxy _ ih =>
    obtain ⟨l, hnd, hne, hhd, hlast, hch⟩ := ih
    by_cases hxl : x ∈ l
    · obtain ⟨l', hnd', hne', hhd', hlast', hch'⟩ := exists_suffix_of_mem l x hxl hnd hch
      exact ⟨l', hnd', hne', hhd', (hlast' hne).trans hlast, hch'⟩
    · refine ⟨x :: l, List.nodup_cons.mpr ⟨hxl, hnd⟩, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
      · rw [List.getLast_cons hne, hlast]
      · cases l with
        | nil => exact absurd rfl hne
        | cons z zs =>
          simp only [List.head_cons] at hhd
          subst hhd
          exact List.isChain_cons_cons.mpr ⟨hxy, hch⟩

private def edgeMem {α : Type*} [DecidableEq α] (l : List α) (u v : α) : Prop :=
  (u, v) ∈ l.zip l.tail

private instance {α : Type*} [DecidableEq α] (l : List α) (u v : α) :
    Decidable (edgeMem l u v) := inferInstanceAs (Decidable ((u, v) ∈ l.zip l.tail))

private lemma edgeMem_subset_mem {α : Type*} [DecidableEq α] :
    ∀ {l : List α} {u v : α}, edgeMem l u v → u ∈ l ∧ v ∈ l
  | [], _, _, h => by simp [edgeMem] at h
  | [_], _, _, h => by simp [edgeMem] at h
  | x :: y :: rest, u, v, h => by
    simp only [edgeMem, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have ⟨hu, hv⟩ := edgeMem_subset_mem (l := y :: rest) h
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma edgeMem_rel {α : Type*} [DecidableEq α] {R : α → α → Prop} :
    ∀ {l : List α} {u v : α}, l.IsChain R → edgeMem l u v → R u v
  | [], _, _, _, h => by simp [edgeMem] at h
  | [_], _, _, _, h => by simp [edgeMem] at h
  | x :: y :: rest, u, v, hch, h => by
    simp only [edgeMem, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    have ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hch
    rcases h with h | h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hxy
    · exact edgeMem_rel (l := y :: rest) hrest h

private lemma edgeMem_nodup_ne_and_not_rev {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup →
      (∀ u v, edgeMem l u v → u ≠ v) ∧ (∀ u v, edgeMem l u v → ¬ edgeMem l v u)
  | [], _ => ⟨fun _ _ h => by simp [edgeMem] at h, fun _ _ h => by simp [edgeMem] at h⟩
  | [_], _ => ⟨fun _ _ h => by simp [edgeMem] at h, fun _ _ h => by simp [edgeMem] at h⟩
  | x :: y :: rest, hnd => by
    have ⟨hx_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have ⟨hne_r, hrev_r⟩ := edgeMem_nodup_ne_and_not_rev hnd_rest
    constructor
    · intro u v h
      simp only [edgeMem, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact fun hxy => hx_not (hxy ▸ List.mem_cons_self)
      · exact hne_r u v h
    · intro u v h1 h2
      simp only [edgeMem, List.tail_cons, List.zip_cons_cons, List.mem_cons] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rcases Prod.mk.inj h1 with ⟨ha, hb⟩
        rcases Prod.mk.inj h2 with ⟨hc, _⟩
        exact hx_not ((hc.trans hb.symm) ▸ List.mem_cons_self)
      · rcases Prod.mk.inj h1 with ⟨ha, hb⟩
        have hmem := (edgeMem_subset_mem (l := y :: rest) h2).2
        exact hx_not (ha ▸ hmem)
      · rcases Prod.mk.inj h2 with ⟨ha, hb⟩
        have hmem := (edgeMem_subset_mem (l := y :: rest) h1).2
        exact hx_not (ha ▸ hmem)
      · exact hrev_r u v h1 h2

private def edgeDelta {n : ℕ} (l : List (Fin n)) (u v : Fin n) : ℤ :=
  (if edgeMem l u v then (1 : ℤ) else 0) - (if edgeMem l v u then (1 : ℤ) else 0)

private lemma edgeDelta_row_sum {n : ℕ} :
    ∀ (l : List (Fin n)) (hne : l ≠ []), l.Nodup →
      ∀ v : Fin n,
        ∑ w : Fin n, edgeDelta l v w =
          (if v = l.head hne then (1 : ℤ) else 0) - (if v = l.getLast hne then (1 : ℤ) else 0)
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by
    intro v; simp [edgeDelta, edgeMem]
  | x :: y :: rest, _, hnd => by
    intro v
    have ⟨hx_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hind_add : ∀ (P Q : Prop) [Decidable P] [Decidable Q], ¬ (P ∧ Q) →
        (if P ∨ Q then (1 : ℤ) else 0) = (if P then 1 else 0) + (if Q then 1 else 0) := by
      intro P Q _ _ hndj
      by_cases hp : P <;> by_cases hq : Q
      · exact absurd ⟨hp, hq⟩ hndj
      · simp [hp, hq]
      · simp [hp, hq]
      · simp [hp, hq]
    have hsplit : ∀ w : Fin n,
        edgeDelta (x :: y :: rest) v w =
          ((if v = x ∧ w = y then (1 : ℤ) else 0) - (if w = x ∧ v = y then (1 : ℤ) else 0)) +
          edgeDelta (y :: rest) v w := by
      intro w
      have hvw : edgeMem (x :: y :: rest) v w ↔ (v = x ∧ w = y) ∨ edgeMem (y :: rest) v w := by
        simp [edgeMem]
      have hwv : edgeMem (x :: y :: rest) w v ↔ (w = x ∧ v = y) ∨ edgeMem (y :: rest) w v := by
        simp [edgeMem]
      have hd1 : ¬ ((v = x ∧ w = y) ∧ edgeMem (y :: rest) v w) := by
        rintro ⟨⟨rfl, _⟩, hm⟩; exact hx_not (edgeMem_subset_mem (l := y :: rest) hm).1
      have hd2 : ¬ ((w = x ∧ v = y) ∧ edgeMem (y :: rest) w v) := by
        rintro ⟨⟨rfl, _⟩, hm⟩; exact hx_not (edgeMem_subset_mem (l := y :: rest) hm).1
      simp only [edgeDelta, hvw, hwv]
      rw [hind_add _ _ hd1, hind_add _ _ hd2]
      ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ w : Fin n, (if v = x ∧ w = y then (1 : ℤ) else 0) =
        if v = x then 1 else 0 := by
      by_cases hv : v = x <;> simp [hv]
    have h2 : ∑ w : Fin n, (if w = x ∧ v = y then (1 : ℤ) else 0) =
        if v = y then 1 else 0 := by
      by_cases hv : v = y <;> simp [hv]
    rw [h1, h2, edgeDelta_row_sum (y :: rest) (List.cons_ne_nil _ _) hnd_rest v]
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y rest)]
    ring

private lemma ford_fulkerson_nat {n : ℕ} (cap : Fin n → Fin n → ℕ) (s t : Fin n) (hst : s ≠ t) :
    ∃ (f : Fin n → Fin n → ℤ) (S : Finset (Fin n)),
      IsSkewFlow (fun u v => (cap u v : ℤ)) s t f ∧
      IsCut s t S ∧
      flowVal s f = cutCap (fun u v => (cap u v : ℤ)) S := by
  classical
  have hstep : ∀ k : ℕ, ∀ f : Fin n → Fin n → ℤ,
      IsSkewFlow (fun u v => (cap u v : ℤ)) s t f →
      (cutCap (fun u v => (cap u v : ℤ)) {s} - flowVal s f).toNat ≤ k →
      ∃ (f' : Fin n → Fin n → ℤ) (S : Finset (Fin n)),
        IsSkewFlow (fun u v => (cap u v : ℤ)) s t f' ∧
        IsCut s t S ∧
        flowVal s f' = cutCap (fun u v => (cap u v : ℤ)) S := by
    intro k
    induction k with
    | zero =>
      intro f hf hk
      have hcut_s : IsCut s t {s} := ⟨Finset.mem_singleton_self s, by simpa using hst.symm⟩
      have hle : flowVal s f ≤ cutCap (fun u v => (cap u v : ℤ)) {s} := weak_duality_skew hf hcut_s
      have hgap0 : cutCap (fun u v => (cap u v : ℤ)) {s} - flowVal s f = 0 := by omega
      exact ⟨f, {s}, hf, hcut_s, by omega⟩
    | succ k ih =>
      intro f hf hk
      let adj : Fin n → Fin n → Prop := fun u v => f u v < (cap u v : ℤ)
      let R : Finset (Fin n) := Finset.univ.filter (fun v => Relation.ReflTransGen adj s v)
      by_cases htR : t ∈ R
      · have hreach : Relation.ReflTransGen adj s t := (Finset.mem_filter.mp htR).2
        obtain ⟨l, hnd, hne, hhd, hlast, hch⟩ := exists_nodup_chain hreach
        have ⟨_, hnotrev⟩ := edgeMem_nodup_ne_and_not_rev hnd
        let f' : Fin n → Fin n → ℤ := fun u v => f u v + edgeDelta l u v
        have hf'_skew : IsSkewFlow (fun u v => (cap u v : ℤ)) s t f' := by
          refine ⟨fun u v => ?_, fun u v => ?_, fun v hvs hvt => ?_⟩
          · simp only [f', edgeDelta, hf.1 u v]; ring
          · simp only [f', edgeDelta]
            by_cases h1 : edgeMem l u v
            · have h2 : ¬ edgeMem l v u := hnotrev u v h1
              have hlt : f u v < (cap u v : ℤ) := edgeMem_rel (R := adj) hch h1
              rw [if_pos h1, if_neg h2]; omega
            · by_cases h2 : edgeMem l v u
              · have hle : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
                rw [if_neg h1, if_pos h2]; omega
              · have hle : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
                rw [if_neg h1, if_neg h2]; omega
          · simp only [f', Finset.sum_add_distrib, hf.2.2 v hvs hvt, zero_add]
            rw [edgeDelta_row_sum l hne hnd v, hhd, hlast]
            simp [hvs, hvt]
        have hval : flowVal s f' = flowVal s f + 1 := by
          show ∑ w, (f s w + edgeDelta l s w) = (∑ w, f s w) + 1
          rw [Finset.sum_add_distrib, edgeDelta_row_sum l hne hnd s, hhd, hlast]
          simp [hst]
        have hcut_s : IsCut s t {s} := ⟨Finset.mem_singleton_self s, by simpa using hst.symm⟩
        have hle' : flowVal s f' ≤ cutCap (fun u v => (cap u v : ℤ)) {s} :=
          weak_duality_skew hf'_skew hcut_s
        exact ih f' hf'_skew (by omega)
      · have hS : IsCut s t R := ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, .refl⟩, htR⟩
        refine ⟨f, R, hf, hS, ?_⟩
        rw [flowVal_eq_cut_sum hf hS, cutCap]
        refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
        have hle : f u v ≤ (cap u v : ℤ) := hf.2.1 u v
        have hnotlt : ¬ f u v < (cap u v : ℤ) := by
          intro hlt
          have hu_r : Relation.ReflTransGen adj s u := (Finset.mem_filter.mp hu).2
          have hv_r : Relation.ReflTransGen adj s v := hu_r.tail hlt
          exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_r⟩)
        omega
  have hzero : IsSkewFlow (fun u v => (cap u v : ℤ)) s t (fun _ _ => 0) :=
    ⟨fun _ _ => by simp, fun _ _ => Int.natCast_nonneg _, fun _ _ _ => by simp⟩
  exact hstep (cutCap (fun u v => (cap u v : ℤ)) {s} - flowVal s (fun _ _ => 0)).toNat
    (fun _ _ => 0) hzero le_rfl

private lemma finset_exists_maximal {α : Type*} [PartialOrder α] (S : Finset α)
    (hS : S.Nonempty) : ∃ m ∈ S, ∀ y ∈ S, m ≤ y → m = y := by
  obtain ⟨m, hm, hmax⟩ := S.exists_maximal hS
  exact ⟨m, hm, fun y hy hle => le_antisymm hle (hmax hy hle)⟩

private lemma isChain_empty' {α : Type*} (r : α → α → Prop) : IsChain r (∅ : Set α) :=
  fun _ hx => hx.elim

private lemma isAntichain_empty' {α : Type*} (r : α → α → Prop) : IsAntichain r (∅ : Set α) :=
  fun _ hx => hx.elim

private lemma isChain_singleton' {α : Type*} (r : α → α → Prop) (x : α) :
    IsChain r ({x} : Set α) :=
  fun _ ha _ hb hne => absurd (ha.trans hb.symm) hne

private lemma isAntichain_singleton' {α : Type*} (r : α → α → Prop) (x : α) :
    IsAntichain r ({x} : Set α) :=
  fun _ ha _ hb hne => absurd (ha.trans hb.symm) hne

private lemma mirsky_aux {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] :
    ∀ (k : ℕ) (S : Finset α), S.card ≤ k →
      ∃ (H : ℕ) (As : Fin H → Finset α) (C : Finset α),
        (∀ i, As i ⊆ S ∧ IsAntichain (· ≤ ·) (As i : Set α)) ∧
        (∀ x ∈ S, ∃ i, x ∈ As i) ∧
        C ⊆ S ∧ IsChain (· ≤ ·) (C : Set α) ∧ C.card = H := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hSe
    exact ⟨0, fun i => i.elim0, ∅, fun i => i.elim0,
      fun _ h => absurd h (Finset.not_mem_empty _), Finset.Subset.refl _,
      by simpa using isChain_empty' (· ≤ ·), rfl⟩
  | succ k ih =>
    intro S hS
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨0, fun i => i.elim0, ∅, fun i => i.elim0,
        fun _ h => absurd h (Finset.not_mem_empty _), Finset.Subset.refl _,
        by simpa using isChain_empty' (· ≤ ·), rfl⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      let M : Finset α := S.filter (fun x => ∀ y ∈ S, x ≤ y → x = y)
      have hMne : M.Nonempty := by
        obtain ⟨m, hmS, hmax⟩ := finset_exists_maximal S hSne
        exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hmax⟩⟩
      have hMsub : M ⊆ S := Finset.filter_subset _ _
      have hMant : IsAntichain (· ≤ ·) (M : Set α) := by
        intro x hx y hy hne hle
        exact hne ((Finset.mem_filter.mp hx).2 y (hMsub hy) hle)
      let S' : Finset α := S \ M
      have hS'card : S'.card ≤ k := by
        have hlt : S'.card < S.card := Finset.card_lt_card
          (Finset.sdiff_ssubset hMsub hMne)
        omega
      obtain ⟨H', As', C', hAs', hcov', hC'sub, hC'ch, hC'card⟩ := ih S' hS'card
      let As : Fin (H' + 1) → Finset α := Fin.snoc As' M
      have hAs : ∀ i, As i ⊆ S ∧ IsAntichain (· ≤ ·) (As i : Set α) := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [As, hMsub, hMant]
        · intro j; simp only [As, Fin.snoc_castSucc]
          exact ⟨(hAs' j).1.trans Finset.sdiff_subset, (hAs' j).2⟩
      have hcov : ∀ x ∈ S, ∃ i, x ∈ As i := by
        intro x hx
        by_cases hxM : x ∈ M
        · exact ⟨Fin.last H', by simp [As, hxM]⟩
        · obtain ⟨j, hj⟩ := hcov' x (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
          exact ⟨j.castSucc, by simp [As, hj]⟩
      by_cases hC'e : C' = ∅
      · obtain ⟨m, hmM⟩ := hMne
        refine ⟨H' + 1, As, {m}, hAs, hcov, Finset.singleton_subset_iff.mpr (hMsub hmM),
          by simpa using isChain_singleton' (· ≤ ·) m, by simp [← hC'card, hC'e]⟩
      · have hC'ne : C'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hC'e
        have htop_ex : ∃ top ∈ C', ∀ c ∈ C', c ≤ top := by
          obtain ⟨top, htopC, htopMax⟩ := finset_exists_maximal C' hC'ne
          refine ⟨top, htopC, fun c hc => ?_⟩
          by_cases hct : c = top
          · exact hct.le
          · rcases hC'ch htopC hc (Ne.symm hct) with h1 | h2
            · exact (htopMax c hc h1).symm.le
            · exact h2
        obtain ⟨top, htopC, htop_ge⟩ := htop_ex
        have htopS' : top ∈ S' := hC'sub htopC
        have htopS : top ∈ S := (Finset.mem_sdiff.mp htopS').1
        have htop_nM : top ∉ M := (Finset.mem_sdiff.mp htopS').2
        have habove_ne : (S.filter (fun y => top ≤ y ∧ top ≠ y)).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          apply htop_nM
          refine Finset.mem_filter.mpr ⟨htopS, fun y hyS hle => ?_⟩
          by_contra hne
          have : y ∈ S.filter (fun y => top ≤ y ∧ top ≠ y) :=
            Finset.mem_filter.mpr ⟨hyS, hle, hne⟩
          simp [h] at this
        obtain ⟨m, hm_ab, _⟩ := finset_exists_maximal (S.filter (fun y => top ≤ y ∧ top ≠ y))
          habove_ne
        have hmS : m ∈ S := (Finset.mem_filter.mp hm_ab).1
        have htm : top ≤ m := (Finset.mem_filter.mp hm_ab).2.1
        have htm_ne : top ≠ m := (Finset.mem_filter.mp hm_ab).2.2
        have hm_notC' : m ∉ C' := fun hmC' =>
          htm_ne (le_antisymm htm (htop_ge m hmC'))
        refine ⟨H' + 1, As, insert m C', hAs, hcov,
          Finset.insert_subset_iff.mpr ⟨hmS, hC'sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
        · intro x hx y hy hne
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hxC <;> rcases hy with rfl | hyC
          · exact absurd rfl hne
          · exact Or.inr ((htop_ge y hyC).trans htm)
          · exact Or.inl ((htop_ge x hxC).trans htm)
          · exact hC'ch hxC hyC hne
        · rw [Finset.card_insert_of_notMem hm_notC', hC'card]

private lemma antichain_le_chain_cover {α : Type*} [PartialOrder α] [DecidableEq α]
    {S A : Finset α} {k : ℕ} {Cs : Fin k → Finset α}
    (hAS : A ⊆ S) (hA : IsAntichain (· ≤ ·) (A : Set α))
    (hCs : ∀ i, IsChain (· ≤ ·) (Cs i : Set α))
    (hcov : ∀ x ∈ S, ∃ i, x ∈ Cs i) :
    A.card ≤ k := by
  classical
  have hpick : ∀ x ∈ A, ∃ i : Fin k, x ∈ Cs i := fun x hx => hcov x (hAS hx)
  by_cases hAe : A = ∅
  · subst hAe; simp
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAe
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨i₀, _⟩ := hpick a₀ ha₀
    let g : α → Fin k := fun x => if hx : x ∈ A then Classical.choose (hpick x hx) else i₀
    have hinj : Set.InjOn g (A : Set α) := by
      intro x hx y hy hEq
      by_contra hne
      have hx' : x ∈ A := hx
      have hy' : y ∈ A := hy
      simp only [g, hx', hy', dite_true] at hEq
      have hxC : x ∈ Cs (Classical.choose (hpick y hy')) :=
        hEq ▸ (Classical.choose_spec (hpick x hx'))
      have hyC : y ∈ Cs (Classical.choose (hpick y hy')) := Classical.choose_spec (hpick y hy')
      rcases hCs _ hxC hyC hne with hle | hle
      · exact hA hx' hy' hne hle
      · exact hA hy' hx' (Ne.symm hne) hle
    have hcard := Finset.card_le_card_of_injOn g (s := A) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fin] using hcard

private lemma antichain_hits_chain {α : Type*} [PartialOrder α] [DecidableEq α]
    {S' B : Finset α} {w' : ℕ} {Cs' : Fin w' → Finset α}
    (hw0 : 0 < w') (hBS' : B ⊆ S') (hBant : IsAntichain (· ≤ ·) (B : Set α))
    (hBcard : B.card = w') (hCs' : ∀ i, IsChain (· ≤ ·) (Cs' i : Set α))
    (hcov' : ∀ x ∈ S', ∃ i, x ∈ Cs' i) (i : Fin w') :
    (B ∩ Cs' i).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  let e : Fin (w' - 1) → Fin w' := fun j =>
    if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  have hle := antichain_le_chain_cover (Finset.Subset.refl B) hBant (Cs := fun j => Cs' (e j))
    (fun j => hCs' (e j)) (fun x hx => by
      obtain ⟨r, hr⟩ := hcov' x (hBS' hx)
      have hri : r ≠ i := by
        intro heq; subst heq
        have : x ∈ B ∩ Cs' r := Finset.mem_inter.mpr ⟨hx, hr⟩
        rw [hempty] at this; exact Finset.notMem_empty x this
      by_cases hlt : r.val < i.val
      · refine ⟨⟨r.val, by omega⟩, ?_⟩
        have her : e ⟨r.val, by omega⟩ = r := Fin.ext (by simp [e, hlt])
        dsimp only; rwa [her]
      · have hne_val : r.val ≠ i.val := fun h => hri (Fin.ext h)
        have hgt : i.val < r.val := by omega
        refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
        have her : e ⟨r.val - 1, by omega⟩ = r := by
          apply Fin.ext; dsimp only [e]
          split_ifs with hcond
          · omega
          · exact Nat.sub_add_cancel (by omega)
        dsimp only; rwa [her])
  omega

private lemma dilworth_aux {α : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] :
    ∀ (k : ℕ) (S : Finset α), S.card ≤ k →
      ∃ (w : ℕ) (A : Finset α) (Cs : Fin w → Finset α),
        A ⊆ S ∧ IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = w ∧
        (∀ i, Cs i ⊆ S ∧ (Cs i).Nonempty ∧ IsChain (· ≤ ·) (Cs i : Set α)) ∧
        (∀ i j, i ≠ j → Disjoint (Cs i) (Cs j)) ∧
        (∀ x ∈ S, ∃ i, x ∈ Cs i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst hSe
    exact ⟨0, ∅, fun i => i.elim0, Finset.Subset.refl _,
      by simpa using isAntichain_empty' (· ≤ ·), rfl,
      fun i => i.elim0, fun i => i.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro S hS
    by_cases hSe : S = ∅
    · subst hSe
      exact ⟨0, ∅, fun i => i.elim0, Finset.Subset.refl _,
        by simpa using isAntichain_empty' (· ≤ ·), rfl,
        fun i => i.elim0, fun i => i.elim0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
      obtain ⟨m, hmS, hm_max⟩ := finset_exists_maximal S hSne
      let S' : Finset α := S.erase m
      have hS'card : S'.card ≤ k := by
        have hc : S'.card = S.card - 1 := Finset.card_erase_of_mem hmS
        have hp : 0 < S.card := Finset.card_pos.mpr hSne
        omega
      obtain ⟨w', A', Cs', hA'S, hA'ant, hA'card, hCs', hdisj', hcov'⟩ := ih S' hS'card
      by_cases hw0 : w' = 0
      · subst hw0
        have hS'e : S' = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨i, _⟩ := hcov' x hx
          exact i.elim0
        refine ⟨1, {m}, fun _ => {m},
          Finset.singleton_subset_iff.mpr hmS,
          by simp [isAntichain_singleton'], rfl,
          fun _ => ⟨Finset.singleton_subset_iff.mpr hmS, Finset.singleton_nonempty m,
            by simp [isChain_singleton']⟩,
          fun i j hij => absurd (Subsingleton.elim i j) hij,
          fun x hx => ⟨0, by
            by_cases hxm : x = m
            · simp [hxm]
            · exfalso; have : x ∈ S' := Finset.mem_erase.mpr ⟨hxm, hx⟩; simp [hS'e] at this⟩⟩
      · have hw_pos : 0 < w' := Nat.pos_of_ne_zero hw0
        let good : Fin w' → Finset α := fun i =>
          (Cs' i).filter (fun x => ∃ B : Finset α, B ⊆ S' ∧
            IsAntichain (· ≤ ·) (B : Set α) ∧ B.card = w' ∧ x ∈ B)
        have hgood_ne : ∀ i : Fin w', (good i).Nonempty := by
          intro i
          obtain ⟨x, hx⟩ := antichain_hits_chain hw_pos hA'S hA'ant hA'card
            (fun r => (hCs' r).2.2) hcov' i
          exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).2,
            A', hA'S, hA'ant, hA'card, (Finset.mem_inter.mp hx).1⟩⟩
        have htop_good : ∀ i : Fin w', ∃ a ∈ good i, ∀ x ∈ good i, x ≤ a := by
          intro i
          obtain ⟨a, ha, hamax⟩ := finset_exists_maximal (good i) (hgood_ne i)
          refine ⟨a, ha, fun x hx => ?_⟩
          by_cases hxa : x = a
          · exact hxa.le
          · rcases (hCs' i).2.2 (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hx).1
              (Ne.symm hxa) with h1 | h2
            · exact (hamax x hx h1).symm.le
            · exact h2
        choose a ha_mem ha_max using htop_good
        have ha_C : ∀ i, a i ∈ Cs' i := fun i => (Finset.mem_filter.mp (ha_mem i)).1
        have ha_inj : Function.Injective a := by
          intro i j hij
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj' i j hne) (ha_C i) (hij ▸ ha_C j)
        let Atop : Finset α := Finset.univ.image a
        have hAtop_S' : Atop ⊆ S' := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact (hCs' i).1 (ha_C i)
        have hAtop_card : Atop.card = w' := by
          rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
        have hAtop_ant : IsAntichain (· ≤ ·) (Atop : Set α) := by
          intro x hx y hy hne hle
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
          have hij : i ≠ j := fun h => hne (by rw [h])
          obtain ⟨B, hBS', hBant, hBcard, hajB⟩ := (Finset.mem_filter.mp (ha_mem j)).2
          obtain ⟨bi, hbi⟩ := antichain_hits_chain hw_pos hBS' hBant hBcard
            (fun r => (hCs' r).2.2) hcov' i
          have hbi_good : bi ∈ good i := Finset.mem_filter.mpr
            ⟨(Finset.mem_inter.mp hbi).2, B, hBS', hBant, hBcard, (Finset.mem_inter.mp hbi).1⟩
          have hbi_le_aj : bi ≤ a j := (ha_max i bi hbi_good).trans hle
          have hbi_ne_aj : bi ≠ a j := fun heq =>
            Finset.disjoint_left.mp (hdisj' i j hij) (Finset.mem_inter.mp hbi).2 (heq ▸ ha_C j)
          exact hBant (Finset.mem_inter.mp hbi).1 hajB hbi_ne_aj hbi_le_aj
        by_cases hcmp : ∃ i : Fin w', a i ≤ m
        · obtain ⟨i₀, hi₀⟩ := hcmp
          let K : Finset α := insert m ((Cs' i₀).filter (fun x => x ≤ a i₀))
          have hK_sub : K ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hmS
            · exact Finset.mem_of_mem_erase ((hCs' i₀).1 (Finset.mem_filter.mp hx').1)
          have hK_ne : K.Nonempty := ⟨m, Finset.mem_insert_self _ _⟩
          have hK_ch : IsChain (· ≤ ·) (K : Set α) := by
            intro x hx y hy hne
            have hx' : x = m ∨ x ∈ Cs' i₀ ∧ x ≤ a i₀ := by
              simpa [K] using hx
            have hy' : y = m ∨ y ∈ Cs' i₀ ∧ y ≤ a i₀ := by
              simpa [K] using hy
            rcases hx' with rfl | ⟨hxC, hxle⟩ <;> rcases hy' with rfl | ⟨hyC, hyle⟩
            · exact absurd rfl hne
            · exact Or.inr (hyle.trans hi₀)
            · exact Or.inl (hxle.trans hi₀)
            · exact (hCs' i₀).2.2 hxC hyC hne
          let S'' : Finset α := S \ K
          have hS''card : S''.card ≤ k := by
            have hlt : S''.card < S.card := Finset.card_lt_card (Finset.sdiff_ssubset hK_sub hK_ne)
            omega
          obtain ⟨w'', A'', Cs'', hA''S, hA''ant, hA''card, hCs'', hdisj'', hcov''⟩ := ih S'' hS''card
          have hno_w' : w'' < w' := by
            by_contra hge
            push_neg at hge
            obtain ⟨B, hBA'', hBcard⟩ := Finset.exists_subset_card_eq (hge.trans_eq hA''card.symm)
            have hBS' : B ⊆ S' := fun x hx => by
              have hxS'' := hA''S (hBA'' hx)
              have hxS := (Finset.mem_sdiff.mp hxS'').1
              have hxnK := (Finset.mem_sdiff.mp hxS'').2
              have hxm : x ≠ m := fun h => hxnK (h ▸ Finset.mem_insert_self _ _)
              exact Finset.mem_erase.mpr ⟨hxm, hxS⟩
            have hBant : IsAntichain (· ≤ ·) (B : Set α) :=
              hA''ant.subset (Finset.coe_subset.mpr hBA'')
            obtain ⟨b, hb⟩ := antichain_hits_chain hw_pos hBS' hBant hBcard
              (fun r => (hCs' r).2.2) hcov' i₀
            have hb_good : b ∈ good i₀ := Finset.mem_filter.mpr
              ⟨(Finset.mem_inter.mp hb).2, B, hBS', hBant, hBcard, (Finset.mem_inter.mp hb).1⟩
            have hbK : b ∈ K := Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hb).2, ha_max i₀ b hb_good⟩)
            exact (Finset.mem_sdiff.mp (hA''S (hBA'' (Finset.mem_inter.mp hb).1))).2 hbK
          have hge_pred : w' - 1 ≤ w'' := by
            let Arem := Atop.erase (a i₀)
            have hArem_S'' : Arem ⊆ S'' := by
              intro x hx
              have hx_ne : x ≠ a i₀ := (Finset.mem_erase.mp hx).1
              have hxA : x ∈ Atop := (Finset.mem_erase.mp hx).2
              rcases Finset.mem_image.mp hxA with ⟨j, _, rfl⟩
              have hji : j ≠ i₀ := fun h => hx_ne (by rw [h])
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase ((hCs' j).1 (ha_C j)), ?_⟩
              intro hmemK
              rcases Finset.mem_insert.mp hmemK with heq | hx'
              · exact (Finset.mem_erase.mp ((hCs' j).1 (ha_C j))).1 heq
              · exact Finset.disjoint_left.mp (hdisj' j i₀ hji) (ha_C j)
                  (Finset.mem_filter.mp hx').1
            have hArem_ant : IsAntichain (· ≤ ·) (Arem : Set α) :=
              hAtop_ant.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
            have hle := antichain_le_chain_cover (Finset.Subset.refl Arem) hArem_ant (Cs := Cs'')
              (fun r => (hCs'' r).2.2) (fun z hz => hcov'' z (hArem_S'' hz))
            have hcard : Arem.card = w' - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i₀)),
                hAtop_card]
            omega
          have hw_eq : w'' + 1 = w' := by omega
          let Cs : Fin (w'' + 1) → Finset α := Fin.snoc Cs'' K
          refine ⟨w'' + 1, Atop, Cs,
            hAtop_S'.trans (Finset.erase_subset _ _), hAtop_ant, hAtop_card.trans hw_eq.symm,
            ?_, ?_, ?_⟩
          · intro r
            refine Fin.lastCases ?_ ?_ r
            · simp only [Cs, Fin.snoc_last]; exact ⟨hK_sub, hK_ne, hK_ch⟩
            · intro j; simp only [Cs, Fin.snoc_castSucc]
              exact ⟨(hCs'' j).1.trans Finset.sdiff_subset, (hCs'' j).2.1, (hCs'' j).2.2⟩
          · intro r₁ r₂
            refine Fin.lastCases ?_ ?_ r₁
            · refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) r₂
              simp only [Cs, Fin.snoc_last, Fin.snoc_castSucc]
              rw [Finset.disjoint_left]
              intro x hxK hxC
              exact (Finset.mem_sdiff.mp ((hCs'' j).1 hxC)).2 hxK
            · intro j₁
              refine Fin.lastCases ?_ ?_ r₂
              · intro _
                simp only [Cs, Fin.snoc_castSucc, Fin.snoc_last]
                rw [Finset.disjoint_left]
                intro x hxC hxK
                exact (Finset.mem_sdiff.mp ((hCs'' j₁).1 hxC)).2 hxK
              · intro j₂ hne'
                simp only [Cs, Fin.snoc_castSucc]
                exact hdisj'' j₁ j₂ (fun h => hne' (by rw [h]))
          · intro x hx
            by_cases hxK : x ∈ K
            · exact ⟨Fin.last w'', by simp [Cs, hxK]⟩
            · obtain ⟨j, hj⟩ := hcov'' x (Finset.mem_sdiff.mpr ⟨hx, hxK⟩)
              exact ⟨j.castSucc, by simp [Cs, hj]⟩
        · push_neg at hcmp
          have hm_notA : m ∉ Atop := fun hmA =>
            (Finset.mem_erase.mp (hAtop_S' hmA)).1 rfl
          let A := insert m Atop
          let Cs : Fin (w' + 1) → Finset α := Fin.snoc Cs' {m}
          refine ⟨w' + 1, A, Cs,
            Finset.insert_subset_iff.mpr ⟨hmS, hAtop_S'.trans (Finset.erase_subset _ _)⟩,
            ?_, by rw [Finset.card_insert_of_notMem hm_notA, hAtop_card],
            ?_, ?_, ?_⟩
          · intro x hx y hy hne hle
            have hx' : x = m ∨ x ∈ Atop := by simpa [A] using hx
            have hy' : y = m ∨ y ∈ Atop := by simpa [A] using hy
            rcases hx' with rfl | hxA <;> rcases hy' with rfl | hyA
            · exact absurd rfl hne
            · have hmy : x = y := hm_max y (Finset.mem_of_mem_erase (hAtop_S' hyA)) hle
              exact hne hmy
            · rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
              exact hcmp i hle
            · exact hAtop_ant hxA hyA hne hle
          · intro r
            refine Fin.lastCases ?_ ?_ r
            · simp only [Cs, Fin.snoc_last]
              exact ⟨Finset.singleton_subset_iff.mpr hmS,
                Finset.singleton_nonempty m, by simp [isChain_singleton']⟩
            · intro j; simp only [Cs, Fin.snoc_castSucc]
              exact ⟨(hCs' j).1.trans (Finset.erase_subset _ _), (hCs' j).2.1, (hCs' j).2.2⟩
          · intro r₁ r₂
            refine Fin.lastCases ?_ ?_ r₁
            · refine Fin.lastCases (fun h => absurd rfl h) (fun j _ => ?_) r₂
              simp only [Cs, Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_singleton_left]
              intro hmC
              exact (Finset.mem_erase.mp ((hCs' j).1 hmC)).1 rfl
            · intro j₁
              refine Fin.lastCases ?_ ?_ r₂
              · intro _
                simp only [Cs, Fin.snoc_castSucc, Fin.snoc_last, Finset.disjoint_singleton_right]
                intro hmC
                exact (Finset.mem_erase.mp ((hCs' j₁).1 hmC)).1 rfl
              · intro j₂ hne'
                simp only [Cs, Fin.snoc_castSucc]
                exact hdisj' j₁ j₂ (fun h => hne' (by rw [h]))
          · intro x hx
            by_cases hxm : x = m
            · exact ⟨Fin.last w', by simp [Cs, hxm]⟩
            · obtain ⟨j, hj⟩ := hcov' x (Finset.mem_erase.mpr ⟨hxm, hx⟩)
              exact ⟨j.castSucc, by simp [Cs, hj]⟩

/-- **Theorem 2 (`max_flow_min_cut_and_dilworth_mirsky`)**:
1. Weak duality for arbitrary real-valued skew-symmetric flows across all `(s, t)`-cuts.
2. Exact Ford–Fulkerson Max-Flow Min-Cut & integrality on ANY finite network `(Fin n, cap : ℕ)`,
   including the equivalent nonnegative integer flow `fPos : Fin n → Fin n → ℕ`.
3. Mirsky's theorem (min antichain cover = max chain) on ANY finite partial order.
4. Dilworth's theorem (min chain cover = max antichain, Galvin 1994) on ANY finite partial order,
   plus weak duality `|A| ≤ |chain cover|`. -/
theorem max_flow_min_cut_and_dilworth_mirsky :
    -- (1) Weak duality for all real flows
    (∀ (n : ℕ) (cap : Fin n → Fin n → ℝ) (s t : Fin n) (f : Fin n → Fin n → ℝ)
       (S : Finset (Fin n)),
      IsSkewFlow cap s t f → IsCut s t S → flowVal s f ≤ cutCap cap S) ∧
    -- (2) Ford–Fulkerson Max-Flow Min-Cut + integrality + nonnegative flow conversion
    (∀ (n : ℕ) (cap : Fin n → Fin n → ℕ) (s t : Fin n), s ≠ t →
      ∃ (f : Fin n → Fin n → ℤ) (fPos : Fin n → Fin n → ℕ) (S : Finset (Fin n)),
        IsSkewFlow (fun u v => (cap u v : ℤ)) s t f ∧
        IsCut s t S ∧
        flowVal s f = cutCap (fun u v => (cap u v : ℤ)) S ∧
        (∀ u v, fPos u v ≤ cap u v) ∧
        (∀ v, v ≠ s → v ≠ t → ∑ u, (fPos u v : ℤ) = ∑ w, (fPos v w : ℤ)) ∧
        (∑ w, (fPos s w : ℤ) - ∑ u, (fPos u s : ℤ) = flowVal s f) ∧
        (∀ g : Fin n → Fin n → ℝ, IsSkewFlow (fun u v => (cap u v : ℝ)) s t g →
          flowVal s g ≤ ((flowVal s f : ℤ) : ℝ))) ∧
    -- (3) Mirsky's theorem
    (∀ {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
       [DecidableRel (· ≤ · : α → α → Prop)],
      ∃ (H : ℕ) (As : Fin H → Finset α) (C : Finset α),
        (∀ i, IsAntichain (· ≤ ·) (As i : Set α)) ∧
        (∀ x : α, ∃ i, x ∈ As i) ∧
        IsChain (· ≤ ·) (C : Set α) ∧ C.card = H) ∧
    -- (4) Dilworth's theorem + weak duality
    (∀ {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]
       [DecidableRel (· ≤ · : α → α → Prop)],
      ∃ (w : ℕ) (A : Finset α) (Cs : Fin w → Finset α),
        IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = w ∧
        (∀ i, (Cs i).Nonempty ∧ IsChain (· ≤ ·) (Cs i : Set α)) ∧
        (∀ i j, i ≠ j → Disjoint (Cs i) (Cs j)) ∧
        (∀ x : α, ∃ i, x ∈ Cs i) ∧
        (∀ (B : Finset α), IsAntichain (· ≤ ·) (B : Set α) → B.card ≤ w) ∧
        (∀ (k : ℕ) (Ds : Fin k → Finset α),
          (∀ i, IsChain (· ≤ ·) (Ds i : Set α)) → (∀ x : α, ∃ i, x ∈ Ds i) → w ≤ k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n cap s t f S hf hS
    exact weak_duality_skew hf hS
  · intro n cap s t hst
    obtain ⟨f, S, hf, hS, heq⟩ := ford_fulkerson_nat cap s t hst
    let fPos : Fin n → Fin n → ℕ := fun u v => (f u v).toNat
    have hdiff : ∀ u v, (fPos u v : ℤ) - (fPos v u : ℤ) = f u v := by
      intro u v
      have hskew := hf.1 u v
      dsimp only [fPos]; omega
    refine ⟨f, fPos, S, hf, hS, heq, ?_, ?_, ?_, ?_⟩
    · intro u v
      exact Int.toNat_le.mpr (hf.2.1 u v)
    · intro v hvs hvt
      have hcons := hf.2.2 v hvs hvt
      have hsub : (∑ w, (fPos v w : ℤ)) - (∑ u, (fPos u v : ℤ)) = ∑ w, f v w := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => hdiff v w
      omega
    · rw [← Finset.sum_sub_distrib, flowVal]
      exact Finset.sum_congr rfl fun w _ => hdiff s w
    · intro g hg
      have hwd : flowVal s g ≤ cutCap (fun u v => (cap u v : ℝ)) S := weak_duality_skew hg hS
      have hcast : cutCap (fun u v => (cap u v : ℝ)) S =
          (cutCap (fun u v => (cap u v : ℤ)) S : ℝ) := by
        simp [cutCap]
      have hval : ((flowVal s f : ℤ) : ℝ) = (cutCap (fun u v => (cap u v : ℤ)) S : ℝ) :=
        congrArg Int.cast heq
      linarith
  · intro α _ _ _ _
    obtain ⟨H, As, C, hAs, hcov, _, hCch, hCcard⟩ :=
      mirsky_aux (Finset.univ : Finset α).card Finset.univ le_rfl
    exact ⟨H, As, C, fun i => (hAs i).2, fun x => hcov x (Finset.mem_univ x), hCch, hCcard⟩
  · intro α _ _ _ _
    obtain ⟨w, A, Cs, _, hAant, hAcard, hCs, hdisj, hcov⟩ :=
      dilworth_aux (Finset.univ : Finset α).card Finset.univ le_rfl
    refine ⟨w, A, Cs, hAant, hAcard, fun i => ⟨(hCs i).2.1, (hCs i).2.2⟩, hdisj,
      fun x => hcov x (Finset.mem_univ x), ?_, ?_⟩
    · intro B hB
      exact antichain_le_chain_cover (Finset.subset_univ B) hB (fun i => (hCs i).2.2)
        (fun x _ => hcov x (Finset.mem_univ x))
    · intro k Ds hDs hcovD
      rw [← hAcard]
      exact antichain_le_chain_cover (Finset.subset_univ A) hAant hDs
        (fun x _ => hcovD x)

/-! ### Section 3: Berlekamp–Welch Decoding & Shamir `(t, n)` Secret Sharing -/

private lemma poly_eq_zero_of_natDegree_lt_card_roots {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} {α : Fin n → K} (hα : Function.Injective α)
    {H : K[X]} {S : Finset (Fin n)} (hdeg : H = 0 ∨ H.natDegree < S.card)
    (hroots : ∀ i ∈ S, H.eval (α i) = 0) :
    H = 0 := by
  by_contra hne
  have hd : H.natDegree < S.card := hdeg.resolve_left hne
  have hsub : S.image α ⊆ H.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hroots i hi
  have hle : S.card ≤ H.natDegree :=
    calc S.card = (S.image α).card := (Finset.card_image_of_injective S hα).symm
      _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ H.roots.card := Multiset.toFinset_card_le _
      _ ≤ H.natDegree := Polynomial.card_roots' H
  omega

/-- Shamir secret-sharing polynomial `s + ∑_{j=0}^{t-2} r_j X^{j+1}`. -/
noncomputable def shamirPoly {K : Type*} [CommSemiring K] {t : ℕ}
    (s : K) (r : Fin (t - 1) → K) : K[X] :=
  Polynomial.C s + ∑ j : Fin (t - 1), Polynomial.C (r j) * Polynomial.X ^ ((j : ℕ) + 1)

/-- Lagrange interpolation coefficient at `0` for share `i ∈ S`. -/
noncomputable def lagrangeZeroCoeff {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → K) (S : Finset (Fin n)) (i : Fin n) : K :=
  ∏ j ∈ S.erase i, (-α j) / (α i - α j)

private lemma shamirPoly_eval_zero {K : Type*} [CommSemiring K] {t : ℕ}
    (s : K) (r : Fin (t - 1) → K) :
    (shamirPoly s r).eval 0 = s := by
  simp [shamirPoly, Polynomial.eval_finset_sum]

private lemma shamirPoly_deg {K : Type*} [CommSemiring K] {t : ℕ} (ht : 1 ≤ t)
    (s : K) (r : Fin (t - 1) → K) :
    shamirPoly s r = 0 ∨ (shamirPoly s r).natDegree < t := by
  right
  refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
  rw [Polynomial.natDegree_C, max_lt_iff]
  refine ⟨by omega, ?_⟩
  refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  refine ⟨by omega, fun j _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_X_pow_le (r j) ((j : ℕ) + 1)).trans_lt (by omega)

private lemma lagrange_recon_zero {K : Type*} [Field K] [DecidableEq K] {n t : ℕ}
    (α : Fin n → K) (hα : Function.Injective α)
    (S : Finset (Fin n)) (hS : S.card = t)
    (p : K[X]) (hp : p = 0 ∨ p.natDegree < t) :
    ∑ i ∈ S, p.eval (α i) * lagrangeZeroCoeff α S i = p.eval 0 := by
  let q : K[X] := ∑ i ∈ S,
    Polynomial.C (p.eval (α i)) *
      ∏ j ∈ S.erase i, Polynomial.C (α i - α j)⁻¹ * (Polynomial.X - Polynomial.C (α j))
  have hq_deg : q = 0 ∨ q.natDegree < t := by
    by_cases ht0 : t = 0
    · left; subst ht0; simp [q, Finset.card_eq_zero.mp hS]
    · right
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi => ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
      have hterm : ∀ j ∈ S.erase i,
          (Polynomial.C (α i - α j)⁻¹ * (Polynomial.X - Polynomial.C (α j))).natDegree ≤ 1 := by
        intro j _
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      calc ∑ j ∈ S.erase i,
              (Polynomial.C (α i - α j)⁻¹ * (Polynomial.X - Polynomial.C (α j))).natDegree
          ≤ ∑ _j ∈ S.erase i, 1 := Finset.sum_le_sum
              (f := fun j =>
                (Polynomial.C (α i - α j)⁻¹ * (Polynomial.X - Polynomial.C (α j))).natDegree) hterm
        _ = (S.erase i).card := by simp
        _ = t - 1 := by rw [Finset.card_erase_of_mem hi, hS]
        _ < t := by omega
  have hdiff_deg : q - p = 0 ∨ (q - p).natDegree < S.card := by
    rw [hS]
    rcases hq_deg with hq0 | hqd <;> rcases hp with rfl | hpd
    · left; simp [hq0]
    · right; rw [hq0, zero_sub, Polynomial.natDegree_neg]; exact hpd
    · right; rw [sub_zero]; exact hqd
    · right; exact (Polynomial.natDegree_sub_le q p).trans_lt (max_lt hqd hpd)
  have hroots : ∀ k ∈ S, (q - p).eval (α k) = 0 := by
    intro k hk
    rw [Polynomial.eval_sub, sub_eq_zero]
    simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [Finset.sum_eq_single k]
    · have hprod1 : ∏ j ∈ S.erase k, (α k - α j)⁻¹ * (α k - α j) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hne : α k - α j ≠ 0 := sub_ne_zero.mpr fun h =>
            (Finset.mem_erase.mp hj).1 (hα h).symm
          exact inv_mul_cancel₀ hne
      rw [hprod1, mul_one]
    · intro i hi hne
      have hk' : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hk⟩
      have h0 : ∏ j ∈ S.erase i, (α i - α j)⁻¹ * (α k - α j) = 0 :=
        Finset.prod_eq_zero hk' (by simp)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hk hnot
  have hqp : q = p := sub_eq_zero.mp (poly_eq_zero_of_natDegree_lt_card_roots hα hdiff_deg hroots)
  conv_rhs => rw [← hqp]
  simp only [q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, zero_sub, lagrangeZeroCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [div_eq_inv_mul]

/-- **Theorem 3 (`berlekamp_welch_and_shamir_secret_sharing`)**:
1. Berlekamp–Welch (1986) exact unique decoding over ANY field `K` (`1 ≤ k`, `k + 2t ≤ n`):
   key-equation existence (`E.Monic`), uniqueness (`Q' = E' * P` and `Q' / E' = P`), unique
   message-polynomial recovery, and direct bridge to `M51`'s RS encoder.
2. Shamir `(t, n)` threshold secret sharing over ANY finite field `K` (`1 ≤ t ≤ n`, `α i ≠ 0`):
   exact Lagrange reconstruction from ANY `t` shares, exact `(t - 1)`-share bijection, and exact
   uniform fiber count `|K|^(t - 1 - |T|)` (perfect secrecy) for ALL `|T| ≤ t - 1`. -/
theorem berlekamp_welch_and_shamir_secret_sharing :
    -- (1) Berlekamp–Welch existence, uniqueness & M51 RS bridge over ANY field K
    (∀ {K : Type*} [Field K] [DecidableEq K] (n k t : ℕ)
       (α : Fin n → K) (P : K[X]) (r : Fin n → K),
      Function.Injective α → 1 ≤ k → k + 2 * t ≤ n →
      (P = 0 ∨ P.natDegree < k) →
      (Finset.univ.filter fun i : Fin n => r i ≠ P.eval (α i)).card ≤ t →
      (∃ (Q E : K[X]), E.Monic ∧ E.natDegree ≤ t ∧
        (Q = 0 ∨ Q.natDegree < k + t) ∧
        (∀ i : Fin n, Q.eval (α i) = r i * E.eval (α i)) ∧ Q = E * P) ∧
      (∀ (Q' E' : K[X]), E' ≠ 0 → E'.natDegree ≤ t →
        (Q' = 0 ∨ Q'.natDegree < k + t) →
        (∀ i : Fin n, Q'.eval (α i) = r i * E'.eval (α i)) →
        Q' = E' * P ∧ Q' / E' = P) ∧
      (∀ P₂ : K[X], (P₂ = 0 ∨ P₂.natDegree < k) →
        (Finset.univ.filter fun i : Fin n => r i ≠ P₂.eval (α i)).card ≤ t →
        P₂ = P) ∧
      (∀ c : Fin k → K, ∀ i : Fin n,
        (∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).eval (α i) =
          ∑ j : Fin k, c j * (α i) ^ (j : ℕ))) ∧
    -- (2) Shamir (t, n) threshold secret sharing over ANY finite field K
    (∀ {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n t : ℕ)
       (α : Fin n → K),
      Function.Injective α → (∀ i : Fin n, α i ≠ 0) → 1 ≤ t → t ≤ n →
      (∀ (s : K) (r : Fin (t - 1) → K) (S : Finset (Fin n)), S.card = t →
        ∑ i ∈ S, (shamirPoly s r).eval (α i) * lagrangeZeroCoeff α S i = s) ∧
      (∀ (s : K) (T : Finset (Fin n)), T.card = t - 1 →
        Function.Bijective (fun (r : Fin (t - 1) → K) (i : T) =>
          (shamirPoly s r).eval (α i))) ∧
      (∀ (s : K) (T : Finset (Fin n)) (y : T → K), T.card ≤ t - 1 →
        (Finset.univ.filter fun r : Fin (t - 1) → K =>
          ∀ i : T, (shamirPoly s r).eval (α i) = y i).card =
          Fintype.card K ^ (t - 1 - T.card))) := by
  refine ⟨?_, ?_⟩
  · intro K _ _ n k t α P r hα hk1 hkt hPdeg herr
    let errSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n => r i ≠ P.eval (α i)
    have herr_card : errSet.card ≤ t := herr
    let E : K[X] := ∏ i ∈ errSet, (Polynomial.X - Polynomial.C (α i))
    let Q : K[X] := E * P
    refine ⟨⟨Q, E, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_⟩
    · exact Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    · calc E.natDegree
          ≤ ∑ i ∈ errSet, (Polynomial.X - Polynomial.C (α i)).natDegree :=
              Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i ∈ errSet, 1 := Finset.sum_le_sum
              (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree) fun _ _ =>
                (Polynomial.natDegree_sub_le _ _).trans (by simp)
        _ = errSet.card := by simp
        _ ≤ t := herr_card
    · rcases hPdeg with rfl | hPd
      · left; simp [Q]
      · right
        have hEd : E.natDegree ≤ t :=
          calc E.natDegree ≤ ∑ i ∈ errSet, (Polynomial.X - Polynomial.C (α i)).natDegree :=
                  Polynomial.natDegree_prod_le _ _
            _ ≤ ∑ _i ∈ errSet, 1 := Finset.sum_le_sum
                  (f := fun i => (Polynomial.X - Polynomial.C (α i)).natDegree) fun _ _ =>
                    (Polynomial.natDegree_sub_le _ _).trans (by simp)
            _ = errSet.card := by simp
            _ ≤ t := herr_card
        exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
    · intro i
      simp only [Q, Polynomial.eval_mul]
      by_cases hi : i ∈ errSet
      · have hE0 : E.eval (α i) = 0 := by
          simp only [E, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hi (by simp)
        rw [hE0, zero_mul, mul_zero]
      · have heq : r i = P.eval (α i) := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [heq, mul_comm]
    · intro Q' E' hE'ne hE'deg hQ'deg hkey
      let H : K[X] := Q' - E' * P
      have hgood_card : k + t ≤ errSetᶜ.card := by
        have := Finset.card_compl errSet
        rw [Fintype.card_fin] at this
        omega
      have hH_deg : H = 0 ∨ H.natDegree < errSetᶜ.card := by
        have hEP_deg : E' * P = 0 ∨ (E' * P).natDegree < k + t := by
          rcases hPdeg with rfl | hPd
          · left; simp
          · right; exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
        rcases hQ'deg with rfl | hQd <;> rcases hEP_deg with hEP0 | hEPd
        · left; simp [H, hEP0]
        · right; rw [show H = -(E' * P) by simp [H], Polynomial.natDegree_neg]; omega
        · right; rw [show H = Q' by simp [H, hEP0]]; omega
        · right
          exact (Polynomial.natDegree_sub_le Q' (E' * P)).trans_lt (by
            have := max_lt hQd hEPd; omega)
      have hroots : ∀ i ∈ errSetᶜ, H.eval (α i) = 0 := by
        intro i hi
        have heq : r i = P.eval (α i) := by
          by_contra hne
          exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, hkey i, heq]
        ring
      have hH0 : H = 0 := poly_eq_zero_of_natDegree_lt_card_roots hα hH_deg hroots
      have hQE : Q' = E' * P := sub_eq_zero.mp hH0
      exact ⟨hQE, by rw [hQE, mul_div_cancel_left₀ P hE'ne]⟩
    · intro P₂ hP₂deg herr₂
      let err1 := Finset.univ.filter fun i : Fin n => r i ≠ P.eval (α i)
      let err2 := Finset.univ.filter fun i : Fin n => r i ≠ P₂.eval (α i)
      let good : Finset (Fin n) := (err1 ∪ err2)ᶜ
      have hgood_card : k ≤ good.card := by
        have h1 : err1.card ≤ t := herr
        have h2 : err2.card ≤ t := herr₂
        have hc := Finset.card_compl (err1 ∪ err2)
        have hu := Finset.card_union_le err1 err2
        rw [Fintype.card_fin] at hc
        change k ≤ (err1 ∪ err2)ᶜ.card
        omega
      have hdeg : P₂ - P = 0 ∨ (P₂ - P).natDegree < good.card := by
        rcases hP₂deg with rfl | h2 <;> rcases hPdeg with rfl | h1
        · left; simp
        · right; rw [zero_sub, Polynomial.natDegree_neg]; omega
        · right; rw [sub_zero]; omega
        · right; exact (Polynomial.natDegree_sub_le _ _).trans_lt (by
            have := max_lt h2 h1; omega)
      have hroots : ∀ i ∈ good, (P₂ - P).eval (α i) = 0 := by
        intro i hi
        have hnot := Finset.mem_compl.mp hi
        have h1 : r i = P.eval (α i) := by
          by_contra hne
          exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        have h2 : r i = P₂.eval (α i) := by
          by_contra hne
          exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
        simp [Polynomial.eval_sub, ← h1, ← h2]
      exact sub_eq_zero.mp (poly_eq_zero_of_natDegree_lt_card_roots hα hdeg hroots)
    · intro c i
      simp [Polynomial.eval_finset_sum]
  · intro K _ _ _ n t α hα hα_ne ht1 htn
    have hbij : ∀ (s : K) (T : Finset (Fin n)), T.card = t - 1 →
        Function.Bijective (fun (r : Fin (t - 1) → K) (i : T) =>
          (shamirPoly s r).eval (α i)) := by
      intro s T hT
      have hcard_eq : Fintype.card (Fin (t - 1) → K) = Fintype.card (T → K) := by
        simp [hT]
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_eq⟩
      intro r₁ r₂ heq
      let H : K[X] := shamirPoly s r₁ - shamirPoly s r₂
      have hH_eq : H = ∑ j : Fin (t - 1),
          Polynomial.C (r₁ j - r₂ j) * Polynomial.X ^ ((j : ℕ) + 1) := by
        simp only [H, shamirPoly, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
          ← sub_mul, map_sub]
      -- Factor out X: H = X * G where G has deg < t - 1 and t - 1 roots on T
      let G : K[X] := ∑ j : Fin (t - 1), Polynomial.C (r₁ j - r₂ j) * Polynomial.X ^ (j : ℕ)
      have hHG : H = Polynomial.X * G := by
        rw [hH_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]; ring
      have hG_deg : G = 0 ∨ G.natDegree < T.card := by
        by_cases ht1' : t - 1 = 0
        · left
          exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
        · right
          rw [hT]
          refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]
          refine ⟨by omega, fun j _ => ?_⟩
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt
      have hG_roots : ∀ i ∈ T, G.eval (α i) = 0 := by
        intro i hi
        have hHi : H.eval (α i) = 0 := by
          have := congrFun heq ⟨i, hi⟩
          simp [H, this]
        rw [hHG, Polynomial.eval_mul, Polynomial.eval_X] at hHi
        exact (mul_eq_zero.mp hHi).resolve_left (hα_ne i)
      have hG0 : G = 0 := poly_eq_zero_of_natDegree_lt_card_roots hα hG_deg hG_roots
      funext j
      have hcoeff : G.coeff (j : ℕ) = r₁ j - r₂ j := by
        simp only [G, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [show (j : ℕ) ≠ b.val from fun h => hb (Fin.ext h.symm)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hG0, Polynomial.coeff_zero] at hcoeff
      exact sub_eq_zero.mp hcoeff.symm
    refine ⟨?_, hbij, ?_⟩
    · intro s r S hS
      rw [lagrange_recon_zero α hα S hS (shamirPoly s r) (shamirPoly_deg ht1 s r),
        shamirPoly_eval_zero]
    · intro s T y hTle
      have hrem : t - 1 - T.card ≤ Tᶜ.card := by
        have := Finset.card_compl T
        rw [Fintype.card_fin] at this
        omega
      obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint T V := Finset.disjoint_left.mpr fun x hxT hxV =>
        (Finset.mem_compl.mp (hVsub hxV)) hxT
      let T' : Finset (Fin n) := T ∪ V
      have hT'card : T'.card = t - 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hVcard]; omega
      let e := Equiv.ofBijective _ (hbij s T' hT'card)
      let fiber := Finset.univ.filter fun r : Fin (t - 1) → K =>
        ∀ i : T, (shamirPoly s r).eval (α i) = y i
      let ext := Finset.univ.filter fun z : T' → K =>
        ∀ i : T, z ⟨i.val, Finset.mem_union_left V i.property⟩ = y i
      have hcard1 : fiber.card = ext.card := by
        refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
        · intro r₁ _ r₂ _ h; exact e.injective h
        · intro z hz
          refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          have happ := congrFun (e.apply_symm_apply z) ⟨i.val, Finset.mem_union_left V i.property⟩
          exact happ.trans ((Finset.mem_filter.mp hz).2 i)
      have hcard2 : ext.card = Fintype.card (V → K) := by
        refine Finset.card_bij (fun z _ (j : V) => z ⟨j.val, Finset.mem_union_right T j.property⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro z₁ hz₁ z₂ hz₂ hEq
          funext ⟨x, hx⟩
          rcases Finset.mem_union.mp hx with hxT | hxV
          · rw [(Finset.mem_filter.mp hz₁).2 ⟨x, hxT⟩, (Finset.mem_filter.mp hz₂).2 ⟨x, hxT⟩]
          · exact congrFun hEq ⟨x, hxV⟩
        · intro w _
          let z : T' → K := fun ⟨x, hx⟩ =>
            if hxT : x ∈ T then y ⟨x, hxT⟩
            else w ⟨x, (Finset.mem_union.mp hx).resolve_left hxT⟩
          refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [z, i.property]⟩,
            ?_⟩
          funext ⟨x, hxV⟩
          have hxnT : x ∉ T := Finset.disjoint_right.mp hdisj hxV
          simp [z, hxnT]
      rw [hcard1, hcard2, Fintype.card_fun, Fintype.card_coe, hVcard]

/-! ### Section 4: 1D Gaussian EPI / De Bruijn / Stam & Concrete Witnesses -/

/-- 1D Gaussian differential entropy `½ log(2π e v)`. -/
noncomputable def gaussEntropy (v : ℝ) : ℝ :=
  (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)

/-- 1D Gaussian Fisher information `1 / v`. -/
noncomputable def gaussFisher (v : ℝ) : ℝ := 1 / v

/-- 1D Gaussian density `(2π v)^{-1/2} exp(-x² / (2v))`. -/
noncomputable def gaussPdf (v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))

private lemma gauss_second_moment {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) / (2 * b) := by
  let F : ℝ → ℝ := fun x => -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  let g : ℝ → ℝ := fun x => (x ^ 2 - (2 * b)⁻¹) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (g x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t / (2 * b))) (-(1 / (2 * b))) x :=
      ((hasDerivAt_id x).div_const (2 * b)).neg
    have h2 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x :=
      ((hasDerivAt_pow 2 x).const_mul (-b)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := (Real.hasDerivAt_exp _).comp x h2
    refine (h1.mul h3).congr_deriv ?_
    dsimp only [g]; field_simp; ring
  have hbound_x2 : ∀ x : ℝ, ‖x ^ 2 * Real.exp (-b * x ^ 2)‖ ≤
      (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
    have hmul : x ^ 2 * Real.exp (-b * x ^ 2) =
        (2 / b) * ((b / 2) * x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) *
          Real.exp (-(b / 2) * x ^ 2) := by
      have : Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) =
          Real.exp (-b * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, mul_assoc, this]
      field_simp
    rw [hmul]
    have hle1 : (b / 2) * x ^ 2 * Real.exp (-(b / 2) * x ^ 2) ≤ 1 := by
      rw [show -(b / 2) * x ^ 2 = -((b / 2) * x ^ 2) by ring, Real.exp_neg]
      calc (b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹
          ≤ Real.exp ((b / 2) * x ^ 2) * (Real.exp ((b / 2) * x ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr (Real.exp_pos _).le)
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc (2 / b) * ((b / 2) * x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) *
            Real.exp (-(b / 2) * x ^ 2)
        ≤ (2 / b) * 1 * Real.exp (-(b / 2) * x ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle1 (by positivity)) (Real.exp_pos _).le
      _ = (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by ring
  have hint_x2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b)).mono'
      (by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)).aestronglyMeasurable
      (Eventually.of_forall hbound_x2)
  have hint_e : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  have hint_g : Integrable g := by
    have : g = fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (2 * b)⁻¹ * Real.exp (-b * x ^ 2) := by
      ext x; dsimp only [g]; ring
    rw [this]
    exact hint_x2.sub (hint_e.const_mul (2 * b)⁻¹)
  have hF_norm : ∀ x : ℝ, ‖F x‖ ≤ (1 / (2 * b ^ 2)) * |x|⁻¹ := by
    intro x
    by_cases hx : x = 0
    · simp [F, hx]
    · have hax : 0 < |x| := abs_pos.mpr hx
      have hexp : b * x ^ 2 ≤ Real.exp (b * x ^ 2) := by
        linarith [Real.add_one_le_exp (b * x ^ 2)]
      simp only [F, norm_mul, norm_neg, norm_div, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
      rw [show -b * x ^ 2 = -(b * x ^ 2) by ring, Real.exp_neg]
      calc |x| / (2 * b) * (Real.exp (b * x ^ 2))⁻¹
          ≤ |x| / (2 * b) * (b * x ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp) (by positivity)
        _ = (1 / (2 * b ^ 2)) * |x|⁻¹ := by
              rw [show x ^ 2 = |x| ^ 2 by exact (sq_abs x).symm]
              field_simp
  have htop : Tendsto F atTop (𝓝 0) :=
    squeeze_zero_norm hF_norm (by
      have h := (tendsto_inv_atTop_zero.comp tendsto_abs_atTop_atTop).const_mul (1 / (2 * b ^ 2))
      simpa only [mul_zero] using h)
  have hbot : Tendsto F atBot (𝓝 0) :=
    squeeze_zero_norm hF_norm (by
      have h := (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop).const_mul (1 / (2 * b ^ 2))
      simpa only [mul_zero] using h)
  have h0 : ∫ x : ℝ, g x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint_g hbot htop
  have hsplit : ∫ x : ℝ, g x =
      (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) -
        (2 * b)⁻¹ * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    have : g = fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (2 * b)⁻¹ * Real.exp (-b * x ^ 2) := by
      ext x; dsimp only [g]; ring
    rw [this, integral_sub hint_x2 (hint_e.const_mul _), integral_const_mul]
  rw [hsplit, sub_eq_zero, integral_gaussian b] at h0
  rw [h0]; ring

local instance (priority := low) : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance (priority := low) : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Theorem 4 (`gaussian_epi_debruijn_stam_and_m54_witness`)**:
1. Exact 1D Gaussian Entropy Power Inequality (sum & linear combination).
2. Exact De Bruijn identity, 1D Gaussian heat equation `∂_v g = ½ ∂_x² g`, unit density
   `∫ g = 1`, and exact Fisher information integral `∫ (-x / v)² g(v, x) dx = 1 / v`.
3. Exact Gaussian Stam equality & general Cauchy–Schwarz variational Stam inequality.
4. Concrete witnesses covering all 4 sections (`B₂²`, `4`-node flow=cut=`3`, `[5, 2, 4]_7` RS,
   `(2, 3)` Shamir over `ZMod 5`, Gumbel–Max `softmax(0, log 3) = (1/4, 3/4)`, and `(3, 1)`
   Gaussian EPI & Stam). -/
theorem gaussian_epi_debruijn_stam_and_m54_witness :
    -- (1) Exact 1D Gaussian Entropy Power Inequality
    (∀ v₁ v₂ a b : ℝ, 0 < v₁ → 0 < v₂ →
      Real.exp (2 * gaussEntropy (v₁ + v₂)) =
        Real.exp (2 * gaussEntropy v₁) + Real.exp (2 * gaussEntropy v₂) ∧
      (0 < a ^ 2 * v₁ + b ^ 2 * v₂ →
        Real.exp (2 * gaussEntropy (a ^ 2 * v₁ + b ^ 2 * v₂)) =
          a ^ 2 * Real.exp (2 * gaussEntropy v₁) + b ^ 2 * Real.exp (2 * gaussEntropy v₂))) ∧
    -- (2) De Bruijn identity, heat equation, unit density & Fisher integral
    (∀ v x : ℝ, 0 < v →
      (∀ t : ℝ, 0 < v + t →
        HasDerivAt (fun s => gaussEntropy (v + s)) ((1 / 2) * gaussFisher (v + t)) t) ∧
      HasDerivAt (fun s => gaussPdf s x) ((1 / 2) * ((x ^ 2 / v ^ 2 - 1 / v) * gaussPdf v x)) v ∧
      HasDerivAt (fun y => deriv (gaussPdf v) y)
        ((x ^ 2 / v ^ 2 - 1 / v) * gaussPdf v x) x ∧
      (∫ y : ℝ, gaussPdf v y = 1) ∧
      (∫ y : ℝ, (-y / v) ^ 2 * gaussPdf v y = gaussFisher v)) ∧
    -- (3) Exact Gaussian Stam equality & general variational Stam bound
    (∀ v₁ v₂ : ℝ, 0 < v₁ → 0 < v₂ →
      1 / gaussFisher (v₁ + v₂) = 1 / gaussFisher v₁ + 1 / gaussFisher v₂) ∧
    (∀ I₁ I₂ a b : ℝ, 0 < I₁ → 0 < I₂ → a + b = 1 →
      I₁ * I₂ / (I₁ + I₂) ≤ a ^ 2 * I₁ + b ^ 2 * I₂) ∧
    -- (4) Concrete witnesses across all 4 sections
    (4 ≤ (covNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) : ℝ) ∧
     (intCovNum (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (1 / 2) : ℝ) ≤ 25 ∧
     (let cap4 : Fin 4 → Fin 4 → ℕ :=
        ![![0, 2, 1, 0], ![0, 0, 1, 1], ![0, 0, 0, 2], ![0, 0, 0, 0]]
      ∃ (f : Fin 4 → Fin 4 → ℤ) (S : Finset (Fin 4)),
        IsSkewFlow (fun u v => (cap4 u v : ℤ)) 0 3 f ∧ IsCut 0 3 S ∧
        flowVal 0 f = 3 ∧ cutCap (fun u v => (cap4 u v : ℤ)) S = 3) ∧
     (let α5 : Fin 5 → ZMod 7 := ![0, 1, 2, 3, 4]
      let P : (ZMod 7)[X] := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
      let r5 : Fin 5 → ZMod 7 := ![3, 5, 6, 2, 4]
      ∀ Q' E' : (ZMod 7)[X], E' ≠ 0 → E'.natDegree ≤ 1 →
        (Q' = 0 ∨ Q'.natDegree < 3) →
        (∀ i : Fin 5, Q'.eval (α5 i) = r5 i * E'.eval (α5 i)) → Q' / E' = P) ∧
     (let α3 : Fin 3 → ZMod 5 := ![1, 2, 3]
      let shares := fun i : Fin 3 => (shamirPoly (t := 2) (4 : ZMod 5) ![2]).eval (α3 i)
      ∑ i ∈ ({0, 2} : Finset (Fin 3)), shares i * lagrangeZeroCoeff α3 {0, 2} i = (4 : ZMod 5) ∧
      ∀ s : ZMod 5, ∀ y : ({1} : Finset (Fin 3)) → ZMod 5,
        (Finset.univ.filter fun r : Fin 1 → ZMod 5 =>
          ∀ i : ({1} : Finset (Fin 3)), (shamirPoly (t := 2) s r).eval (α3 i) = y i).card = 1) ∧
     (let z2 : Fin 2 → ℝ := ![0, Real.log 3]
      (∫ x : ℝ, gumbelPdf x * ∏ j ∈ Finset.univ.erase (0 : Fin 2),
        gumbelCdf (x + z2 0 - z2 j)) = 1 / 4 ∧
      (∫ x : ℝ, gumbelPdf x * ∏ j ∈ Finset.univ.erase (1 : Fin 2),
        gumbelCdf (x + z2 1 - z2 j)) = 3 / 4) ∧
     (Real.exp (2 * gaussEntropy (3 + 1)) =
        Real.exp (2 * gaussEntropy 3) + Real.exp (2 * gaussEntropy 1) ∧
      1 / gaussFisher (3 + 1) = 1 / gaussFisher 3 + 1 / gaussFisher 1)) := by
  have hepi : ∀ v : ℝ, 0 < v →
      Real.exp (2 * gaussEntropy v) = 2 * Real.pi * Real.exp 1 * v := by
    intro v hv
    simp only [gaussEntropy]
    rw [show 2 * ((1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * v)) =
        Real.log (2 * Real.pi * Real.exp 1 * v) by ring,
      Real.exp_log (by positivity)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v₁ v₂ a b hv₁ hv₂
    exact ⟨by rw [hepi _ (add_pos hv₁ hv₂), hepi v₁ hv₁, hepi v₂ hv₂]; ring,
      fun hlin => by rw [hepi _ hlin, hepi v₁ hv₁, hepi v₂ hv₂]; ring⟩
  · intro v x hv
    have hpdf_dx : ∀ y : ℝ, HasDerivAt (gaussPdf v) (-(y / v) * gaussPdf v y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / (2 * v)) (-(2 * y) / (2 * v)) y :=
        (((hasDerivAt_pow 2 y).neg).div_const (2 * v)).congr_deriv (by ring)
      have h2 := ((Real.hasDerivAt_exp _).comp y h1).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
      refine h2.congr_deriv ?_
      dsimp only [gaussPdf]; field_simp
    have hderiv_eq : deriv (gaussPdf v) = fun y => -(y / v) * gaussPdf v y :=
      funext fun y => (hpdf_dx y).deriv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro t hvt
      have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Real.exp 1 * (v + s))
          (2 * Real.pi * Real.exp 1) t := by
        simpa using ((hasDerivAt_id t).const_add v).const_mul (2 * Real.pi * Real.exp 1)
      have h2 := (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
      refine h2.congr_deriv ?_
      dsimp only [gaussFisher]; field_simp
    · have hpv : 0 < 2 * Real.pi * v := by positivity
      have hspos : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.mpr hpv
      have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) v := by
        simpa using (hasDerivAt_id v).const_mul (2 * Real.pi)
      have h2 : HasDerivAt (fun s : ℝ => Real.sqrt (2 * Real.pi * s))
          ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) v := h1.sqrt hpv.ne'
      have h3 : HasDerivAt (fun s : ℝ => (Real.sqrt (2 * Real.pi * s))⁻¹)
          (-((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) /
            (Real.sqrt (2 * Real.pi * v)) ^ 2) v := h2.inv hspos.ne'
      have h4 : HasDerivAt (fun s : ℝ => -x ^ 2 / (2 * s))
          (x ^ 2 / (2 * v ^ 2)) v := by
        have hd : HasDerivAt (fun s : ℝ => 2 * s) 2 v := by
          simpa using (hasDerivAt_id v).const_mul 2
        refine ((hasDerivAt_const v (-x ^ 2)).div hd (by linarith)).congr_deriv ?_
        field_simp; ring
      have h5 : HasDerivAt (fun s : ℝ => Real.exp (-x ^ 2 / (2 * s)))
          (Real.exp (-x ^ 2 / (2 * v)) * (x ^ 2 / (2 * v ^ 2))) v :=
        (Real.hasDerivAt_exp _).comp v h4
      refine (h3.mul h5).congr_deriv ?_
      dsimp only [gaussPdf]
      have hsq : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt hpv.le
      field_simp
      rw [hsq]; ring
    · rw [hderiv_eq]
      have h1 : HasDerivAt (fun y : ℝ => -(y / v)) (-(1 / v)) x :=
        ((hasDerivAt_id x).div_const v).neg
      refine (h1.mul (hpdf_dx x)).congr_deriv ?_
      field_simp; ring
    · have hb : 0 < (2 * v)⁻¹ := by positivity
      have hcongr : (fun y : ℝ => gaussPdf v y) =
          fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(2 * v)⁻¹ * y ^ 2) := by
        ext y; simp only [gaussPdf]; congr 2; ring
      rw [hcongr, integral_const_mul, integral_gaussian (2 * v)⁻¹]
      have : Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v := by field_simp
      rw [this, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
    · have hb : 0 < (2 * v)⁻¹ := by positivity
      have hcongr : (fun y : ℝ => (-y / v) ^ 2 * gaussPdf v y) =
          fun y => ((v ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi * v))⁻¹) *
            (y ^ 2 * Real.exp (-(2 * v)⁻¹ * y ^ 2)) := by
        ext y; simp only [gaussPdf]
        have : -y ^ 2 / (2 * v) = -(2 * v)⁻¹ * y ^ 2 := by ring
        rw [this]; field_simp
      rw [hcongr, integral_const_mul, gauss_second_moment hb]
      have h1 : Real.pi / (2 * v)⁻¹ = 2 * Real.pi * v := by field_simp
      have h2 : 2 * (2 * v)⁻¹ = v⁻¹ := by field_simp
      rw [h1, h2]
      dsimp only [gaussFisher]
      field_simp
  · intro v₁ v₂ _ _; simp only [gaussFisher]; field_simp
  · intro I₁ I₂ a b hI₁ hI₂ hab
    have hsum : 0 < I₁ + I₂ := add_pos hI₁ hI₂
    have hid : (a ^ 2 * I₁ + b ^ 2 * I₂) * (I₁ + I₂) - I₁ * I₂ =
        (a * I₁ - b * I₂) ^ 2 + (a + b - 1) * (a + b + 1) * I₁ * I₂ := by ring
    rw [hab, sub_self, zero_mul, add_zero] at hid
    exact (div_le_iff₀ hsum).mpr (by nlinarith [sq_nonneg (a * I₁ - b * I₂)])
  · -- Concrete witnesses
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := (euclid_unit_ball_vol_bounds 2 (by norm_num : (0 : ℝ) < 1 / 2)).1
      norm_num at h ⊢; exact h
    · have h := (euclid_unit_ball_vol_bounds 2 (by norm_num : (0 : ℝ) < 1 / 2)).2
      norm_num at h ⊢; exact h
    · dsimp only
      let cap4 : Fin 4 → Fin 4 → ℕ :=
        ![![0, 2, 1, 0], ![0, 0, 1, 1], ![0, 0, 0, 2], ![0, 0, 0, 0]]
      let f4 : Fin 4 → Fin 4 → ℤ :=
        ![![0, 2, 1, 0], ![-2, 0, 1, 1], ![-1, -1, 0, 2], ![0, -1, -2, 0]]
      let S4 : Finset (Fin 4) := {0, 1}
      refine ⟨f4, S4, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun u v => ?_, fun u v => ?_, fun v hv0 hv3 => ?_⟩
        · fin_cases u <;> fin_cases v <;> decide
        · fin_cases u <;> fin_cases v <;> decide
        · fin_cases v
          · exact absurd rfl hv0
          · decide
          · decide
          · exact absurd rfl hv3
      · constructor <;> decide
      · decide
      · decide
    · dsimp only
      let α5 : Fin 5 → ZMod 7 := ![0, 1, 2, 3, 4]
      let P : (ZMod 7)[X] := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
      let r5 : Fin 5 → ZMod 7 := ![3, 5, 6, 2, 4]
      intro Q' E' hE'ne hE'deg hQ'deg hkey
      have hinj : Function.Injective α5 := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first | rfl | (change (_ : ZMod 7) = _ at hij; exfalso; revert hij; decide)
      have hPdeg : P = 0 ∨ P.natDegree < 2 := by
        right
        refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
        simp only [Polynomial.natDegree_C]
        have : (Polynomial.C (2 : ZMod 7) * Polynomial.X).natDegree ≤ 1 := by
          simpa using Polynomial.natDegree_C_mul_X_pow_le (2 : ZMod 7) 1
        omega
      have herr : (Finset.univ.filter fun i : Fin 5 => r5 i ≠ P.eval (α5 i)).card ≤ 1 := by
        have hsub : (Finset.univ.filter fun i : Fin 5 => r5 i ≠ P.eval (α5 i)) ⊆ {2} := by
          intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          fin_cases i
          · exact absurd (show r5 0 = P.eval (α5 0) by
              simp [r5, P, α5]) hne
          · exact absurd (show r5 1 = P.eval (α5 1) by
              simp [r5, P, α5]; decide) hne
          · exact Finset.mem_singleton_self 2
          · exact absurd (show r5 3 = P.eval (α5 3) by
              simp [r5, P, α5]; decide) hne
          · exact absurd (show r5 4 = P.eval (α5 4) by
              simp [r5, P, α5]; decide) hne
        exact (Finset.card_le_card hsub).trans (by simp)
      have hbw := (berlekamp_welch_and_shamir_secret_sharing.{0, 0}.1 5 2 1 α5 P r5
        hinj (by norm_num) (by norm_num) hPdeg herr).2.1
      exact (hbw Q' E' hE'ne hE'deg hQ'deg hkey).2
    · dsimp only
      let α3 : Fin 3 → ZMod 5 := ![1, 2, 3]
      have hinj : Function.Injective α3 := by
        intro i j hij
        fin_cases i <;> fin_cases j
        all_goals first | rfl | (change (_ : ZMod 5) = _ at hij; exfalso; revert hij; decide)
      have hne0 : ∀ i : Fin 3, α3 i ≠ 0 := by intro i; fin_cases i <;> decide
      have hsh := berlekamp_welch_and_shamir_secret_sharing.{0, 0}.2 3 2 α3
        hinj hne0 (by norm_num) (by norm_num)
      refine ⟨hsh.1 4 ![2] {0, 2} (by decide), fun s y => ?_⟩
      simpa using hsh.2.2 s {1} y (by decide)
    · dsimp only
      let z2 : Fin 2 → ℝ := ![0, Real.log 3]
      have hsum : ∑ j : Fin 2, Real.exp (z2 j) = 4 := by
        rw [Fin.sum_univ_two]; simp [z2, Real.exp_log (by norm_num : (0 : ℝ) < 3)]; norm_num
      have h0 := (covering_packing_dudley_and_gumbel_max.{0, 0, 0, 0, 0}.2.2.2.2.2 2 z2 0).2.2.1
      have h1 := (covering_packing_dudley_and_gumbel_max.{0, 0, 0, 0, 0}.2.2.2.2.2 2 z2 1).2.2.1
      rw [hsum] at h0 h1
      simp only [z2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at h0 h1
      exact ⟨h0, h1⟩
    · exact ⟨by rw [hepi _ (by norm_num), hepi 3 (by norm_num), hepi 1 (by norm_num)]; ring,
        by simp only [gaussFisher]; norm_num⟩

end TheoryLab.NNSubRiemannian.M54
