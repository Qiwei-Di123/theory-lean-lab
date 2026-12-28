import Mathlib

/-!
# O50 (`O-14` | NEW Level-2 Frontier: Conic/LP Duality, Zero-Sum Minimax, Submodular `(1 - 1/e)` & Adversarial `ℓ_p`–`ℓ_q` Duality)

Opens brand-new Level-2 frontier **`O-14`**: conic/linear duality, exact zero-sum game minimax,
submodular greedy maximization with curvature, and exact adversarial robustness duality
(**226th Lean file**):

1. **Compact Convex-Hull Separation, Farkas' Lemma, Gordan/Ville Alternatives, Von Neumann Minimax,
   LP Duality & Tucker's Self-Dual Theorem (`minimax_and_lp_duality`)**:
   - Self-contained compact convex-hull separation (`strict_sep_zero_convexHull`) in ANY real inner
     product space `E` (zero completeness / finite-dim needed!).
   - Self-contained Carathéodory conic decomposition (`conic_caratheodory`), closedness of finitely
     generated cones (`cone_isClosed`), and full Farkas' Lemma (`farkas_cone`) in any finite-dim
     real inner product space `E`.
   - Mutually exclusive **Gordan's Alternative** (`gordan_alternative`) and **Ville's Alternative**
     (`ville_alternative`).
   - Exact **Tucker's Theorem** (`tucker_skew_symmetric`) for arbitrary skew-symmetric matrices
     `Kᵀ = -K` (`w ≥ 0, K w ≥ 0, ∀ i, w_i + (K w)_i > 0`).
   - Exact **Von Neumann Minimax** for all `m, n ≥ 1` and all `A : Fin m → Fin n → ℝ`, with
     optimal strategies `(x*, y*)`, saddle inequalities, `max-min = min-max`, and uniqueness of `v`.
   - Exact **LP Weak Duality, Gap Identity, Complementary Slackness `iff`**, **Tucker Self-Dual
     `t > 0` Optimality**, AND **Full LP Strong Duality + Strict Complementarity** for any
     primal-dual feasible LP!

2. **Submodular Greedy Maximization (`submodular_greedy_and_curvature_bound`)**:
   - Exact **Nemhauser–Wolsey–Fisher (1978)** bound `(1 - (1 - 1/k)^k) f(S*) ≤ f(S_k)` and
     `(1 - e⁻¹) f(S*) ≤ f(S_k)`.
   - Exact **Conforti–Cornuéjols (1984)** curvature improvement
     `(1/c)(1 - (1 - c/k)^k) f(S*) ≤ f(S_k)` and `(1/c)(1 - e^{-c}) f(S*) ≤ f(S_k)` for any
     curvature `c ∈ (0, 1]` and disjoint comparator `Disjoint (S k) S*`.
   - Exact **modular optimality** `f(S*) ≤ f(S_k)` (NO disjointness needed!).

3. **Adversarial `ℓ_p`–`ℓ_q` Dual-Norm & Regularization Equivalence (`adversarial_lp_lq_duality`)**:
   - Exact dual-norm upper bounds AND attainment for all three classic pairs:
     `ℓ_∞ ↔ ℓ_1`, `ℓ_2 ↔ ℓ_2`, and `ℓ_1 ↔ ℓ_∞` (`n ≥ 1`).
   - Exact `IsGreatest` equivalence between worst-case adversarial loss over the `ε`-ball and
     regularized margin loss `ℓ(y (wᵀ x + b) - ε ‖w‖_q)` for ANY antitone loss `ℓ : ℝ → ℝ` and
     ANY label `y ∈ {-1, 1}`!

4. **Concrete Witnesses (`duality_submodular_adv_o50_witness`)**:
   - Matching Pennies (`v* = 0`, unique saddle value).
   - Sharp `k = 2` submodular set-cover witness (`f({0, 1}) = 3/4 = (1 - (1 - 1/2)^2) * f({1, 2})`).
   - `d`-dim (`d ≥ 1`) `ℓ_∞` vs. `ℓ_2` vs. `ℓ_1` adversarial penalty gap (`√d` separation).
-/

namespace TheoryLab.NNSubRiemannian.O50

open scoped BigOperators

/-! ### Common simplex and cone definitions -/

/-- Standard probability simplex on `ι`. -/
def inSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Finitely generated convex cone of `v : ι → E`. -/
def inCone {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (v : ι → E) (y : E) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i • v i = y

lemma simplex_isCompact (ι : Type*) [Fintype ι] :
    IsCompact {p : ι → ℝ | inSimplex p} := by
  have hclosed : IsClosed {p : ι → ℝ | inSimplex p} := by
    have heq : {p : ι → ℝ | inSimplex p} =
        (⋂ i : ι, {p : ι → ℝ | 0 ≤ p i}) ∩ {p : ι → ℝ | ∑ i, p i = 1} := by
      ext p; simp [inSimplex]
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finset_sum Finset.univ fun i _ => continuous_apply i)
        continuous_const)
  have hsub : {p : ι → ℝ | inSimplex p} ⊆ Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    calc p i ≤ ∑ j : ι, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ = 1 := hp.2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

lemma simplex_nonempty (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    {p : ι → ℝ | inSimplex p}.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i₀ 1, ?_, ?_⟩
  · intro i
    by_cases h : i = i₀
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

lemma mem_convexHull_range_iff_simplex {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) (y : E) :
    y ∈ convexHull ℝ (Set.range v) ↔ ∃ p : ι → ℝ, inSimplex p ∧ ∑ i, p i • v i = y := by
  let S : Set E := (fun p : ι → ℝ => ∑ i, p i • v i) '' {p | inSimplex p}
  have hconv : Convex ℝ S := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * p i + b * q i, ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i))
      (mul_nonneg hb (hq.1 i)), ?_⟩, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hsub1 : convexHull ℝ (Set.range v) ⊆ S := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ⟨fun j => ?_, by simp [Finset.sum_pi_single]⟩, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp [Pi.single_apply]
  have hsub2 : S ⊆ convexHull ℝ (Set.range v) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun i _ => hp.1 i) hp.2 (fun i _ => subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)
  exact ⟨fun h => hsub1 h, fun h => hsub2 h⟩

/-! ### Section 1: Separation, Farkas, Gordan, Ville, Tucker, Minimax & LP Duality -/

/-- Self-contained strict separation of `0` from the convex hull of a finite nonempty family
in ANY real inner product space `E` (no completeness or finite-dimensionality needed!). -/
lemma strict_sep_zero_convexHull {ι E : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ι → E) :
    (0 ∈ convexHull ℝ (Set.range v)) ∨ (∃ w : E, ∀ i, 0 < inner ℝ w (v i)) := by
  by_cases h0 : (0 : E) ∈ convexHull ℝ (Set.range v)
  · exact Or.inl h0
  · right
    let f : (ι → ℝ) → E := fun p => ∑ i, p i • v i
    let K : Set E := f '' {p | inSimplex p}
    have hKeq : K = convexHull ℝ (Set.range v) := by
      ext y; exact (mem_convexHull_range_iff_simplex v y).symm
    have hcont : Continuous f :=
      continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
    have hKcomp : IsCompact K := (simplex_isCompact ι).image hcont
    have hKne : K.Nonempty := (simplex_nonempty ι).image f
    obtain ⟨w, hwK, hwmin⟩ := hKcomp.exists_isMinOn hKne continuous_norm.continuousOn
    have hw_ne : w ≠ 0 := by
      intro heq; apply h0; rw [← hKeq, ← heq]; exact hwK
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    refine ⟨w, fun i => ?_⟩
    have hviK : v i ∈ K := by
      rw [hKeq]; exact subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩
    have hconvK : Convex ℝ K := by
      rw [hKeq]; exact convex_convexHull ℝ (Set.range v)
    have hge : ∀ t : ℝ, 0 < t → t ≤ 1 →
        0 ≤ 2 * inner ℝ w (v i - w) + t * ‖v i - w‖ ^ 2 := by
      intro t ht ht1
      have hmem : (1 - t) • w + t • v i ∈ K :=
        hconvK hwK hviK (by linarith) ht.le (by ring)
      have hle : ‖w‖ ≤ ‖(1 - t) • w + t • v i‖ := hwmin hmem
      have hsq : ‖w‖ ^ 2 ≤ ‖w + t • (v i - w)‖ ^ 2 := by
        have heq : (1 - t) • w + t • v i = w + t • (v i - w) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [← heq]
        nlinarith [norm_nonneg w, norm_nonneg ((1 - t) • w + t • v i)]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        inner_smul_right, mul_pow] at hsq
      nlinarith
    have hinner_nn : 0 ≤ inner ℝ w (v i - w) := by
      by_contra hneg
      push_neg at hneg
      let t := min (1 : ℝ) (-inner ℝ w (v i - w) / (‖v i - w‖ ^ 2 + 1))
      have hden : 0 < ‖v i - w‖ ^ 2 + 1 := by positivity
      have ht_pos : 0 < t := lt_min one_pos (div_pos (by linarith) hden)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_bound : t * ‖v i - w‖ ^ 2 ≤ -inner ℝ w (v i - w) := by
        have h1 : t ≤ -inner ℝ w (v i - w) / (‖v i - w‖ ^ 2 + 1) := min_le_right _ _
        calc t * ‖v i - w‖ ^ 2
            ≤ (-inner ℝ w (v i - w) / (‖v i - w‖ ^ 2 + 1)) * ‖v i - w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ (-inner ℝ w (v i - w) / (‖v i - w‖ ^ 2 + 1)) * (‖v i - w‖ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hden.le)
          _ = -inner ℝ w (v i - w) := div_mul_cancel₀ _ hden.ne'
      have := hge t ht_pos ht_le1
      linarith
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hinner_nn
    linarith

/-- Conic Carathéodory decomposition: every vector in a finitely generated cone is a
nonnegative combination of a linearly independent subset of generators. -/
lemma conic_caratheodory {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) (y : E) (hy : inCone v y) :
    ∃ S : Finset ι, LinearIndependent ℝ (fun i : S => v i.1) ∧
      ∃ c : S → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : S, c i • v i.1 = y := by
  have aux : ∀ n : ℕ, ∀ S : Finset ι, S.card ≤ n →
      ∀ c : ι → ℝ, (∀ i ∈ S, 0 ≤ c i) → (∑ i ∈ S, c i • v i = y) →
      ∃ T : Finset ι, LinearIndependent ℝ (fun i : T => v i.1) ∧
        ∃ d : T → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i : T, d i • v i.1 = y := by
    intro n
    induction n with
    | zero =>
      intro S hSc c _ hsum
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSc)
      subst hSempty
      refine ⟨∅, linearIndependent_empty_type, fun i => (Finset.notMem_empty i.1 i.2).elim, fun i => (Finset.notMem_empty i.1 i.2).elim, ?_⟩
      simpa using hsum
    | succ n ih =>
      intro S hSc c hc hsum
      by_cases hli : LinearIndependent ℝ (fun i : S => v i.1)
      · refine ⟨S, hli, fun i => c i.1, fun i => hc i.1 i.2, ?_⟩
        rw [Finset.sum_coe_sort S (fun i => c i • v i)]
        exact hsum
      · rw [Fintype.linearIndependent_iff] at hli
        push_neg at hli
        obtain ⟨g₀, hg₀_sum, i₀, hg₀_ne⟩ := hli
        have ⟨g, hg_sum, ipos, hg_pos⟩ :
            ∃ g : S → ℝ, (∑ i : S, g i • v i.1 = 0) ∧ ∃ ip : S, 0 < g ip := by
          rcases lt_or_gt_of_ne hg₀_ne with hlt | hgt
          · refine ⟨-g₀, ?_, i₀, by simpa using hlt⟩
            simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg₀_sum, neg_zero]
          · exact ⟨g₀, hg₀_sum, i₀, hgt⟩
        let P : Finset S := Finset.univ.filter (fun i => 0 < g i)
        have hPne : P.Nonempty := ⟨ipos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos⟩⟩
        obtain ⟨imin, himinP, himin⟩ :=
          P.exists_min_image (fun i : S => c i.1 / g i) hPne
        have hgmin_pos : 0 < g imin := (Finset.mem_filter.mp himinP).2
        let t : ℝ := c imin.1 / g imin
        have ht_nn : 0 ≤ t := div_nonneg (hc imin.1 imin.2) hgmin_pos.le
        let c' : ι → ℝ := fun j => if hj : j ∈ S then c j - t * g ⟨j, hj⟩ else 0
        have hc'_nn : ∀ j ∈ S.erase imin.1, 0 ≤ c' j := by
          intro j hj
          have hjS : j ∈ S := Finset.mem_of_mem_erase hj
          simp only [c', dif_pos hjS]
          by_cases hgp : 0 < g ⟨j, hjS⟩
          · have hle : t ≤ c j / g ⟨j, hjS⟩ :=
              himin ⟨j, hjS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp⟩)
            have hmul : t * g ⟨j, hjS⟩ ≤ c j :=
              (le_div_iff₀ hgp).mp hle
            linarith
          · push_neg at hgp
            nlinarith [hc j hjS]
        have hc'_zero : c' imin.1 = 0 := by
          simp only [c', dif_pos imin.2, t]
          rw [div_mul_cancel₀ _ hgmin_pos.ne', sub_self]
        have hsum' : ∑ j ∈ S.erase imin.1, c' j • v j = y := by
          calc ∑ j ∈ S.erase imin.1, c' j • v j
              = ∑ j ∈ S, c' j • v j := by
                rw [← Finset.add_sum_erase S _ imin.2, hc'_zero, zero_smul, zero_add]
            _ = ∑ i : S, (c i.1 - t * g i) • v i.1 := by
                rw [← Finset.sum_coe_sort S (fun j => c' j • v j)]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [c', dif_pos i.2]
            _ = ∑ i : S, c i.1 • v i.1 - t • ∑ i : S, g i • v i.1 := by
                simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
            _ = ∑ j ∈ S, c j • v j - t • 0 := by
                rw [Finset.sum_coe_sort S (fun j => c j • v j), hg_sum]
            _ = y := by simp [hsum]
        have hcard : (S.erase imin.1).card ≤ n := by
          have := Finset.card_erase_lt_of_mem imin.2
          omega
        exact ih (S.erase imin.1) hcard c' hc'_nn hsum'
  obtain ⟨c, hc, hsum⟩ := hy
  exact aux (Finset.univ : Finset ι).card Finset.univ le_rfl c (fun i _ => hc i) hsum

/-- Every finitely generated convex cone in a real normed space is closed. -/
lemma cone_isClosed {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    IsClosed {y : E | inCone v y} := by
  let subCone : {S : Finset ι // LinearIndependent ℝ (fun i : S => v i.1)} → Set E :=
    fun S => {y : E | ∃ c : S.1 → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : S.1, c i • v i.1 = y}
  have heq : {y : E | inCone v y} = ⋃ S, subCone S := by
    ext y
    constructor
    · intro hy
      obtain ⟨S, hli, c, hc, hsum⟩ := conic_caratheodory v y hy
      exact Set.mem_iUnion.mpr ⟨⟨S, hli⟩, c, hc, hsum⟩
    · intro hy
      obtain ⟨⟨S, _⟩, c, hc, hsum⟩ := Set.mem_iUnion.mp hy
      refine ⟨fun i => if hi : i ∈ S then c ⟨i, hi⟩ else 0, fun i => ?_, ?_⟩
      · by_cases hi : i ∈ S
        · simp [dif_pos hi, hc ⟨i, hi⟩]
        · simp [dif_neg hi]
      · rw [← hsum]
        symm
        calc ∑ i : S, c i • v i.1
            = ∑ i ∈ S, (if hi : i ∈ S then c ⟨i, hi⟩ else 0) • v i := by
              rw [← Finset.sum_coe_sort S]
              refine Finset.sum_congr rfl fun i _ => by simp [i.2]
          _ = ∑ i : ι, (if hi : i ∈ S then c ⟨i, hi⟩ else 0) • v i := by
              refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [dif_neg hi]
  rw [heq]
  refine isClosed_iUnion_of_finite fun ⟨S, hli⟩ => ?_
  by_cases hSne : S.Nonempty
  · let L : (S → ℝ) → E := fun c => ∑ i : S, c i • v i.1
    let norm1 : (S → ℝ) → ℝ := fun c => ∑ i : S, |c i|
    have hLcont : Continuous L :=
      continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
    have hNcont : Continuous norm1 :=
      continuous_finset_sum Finset.univ fun i _ => (continuous_apply i).abs
    let U : Set (S → ℝ) := {c | norm1 c = 1}
    have hUcomp : IsCompact U := by
      have hUcl : IsClosed U := isClosed_eq hNcont continuous_const
      have hUsub : U ⊆ Set.univ.pi (fun _ : S => Set.Icc (-1 : ℝ) 1) := by
        intro c hc i _
        have habs : |c i| ≤ 1 := by
          calc |c i| ≤ ∑ j : S, |c j| :=
                Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
            _ = 1 := hc
        exact abs_le.mp habs
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hUcl hUsub
    have hUne : U.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hSne
      refine ⟨Pi.single ⟨i₀, hi₀⟩ 1, ?_⟩
      change ∑ j : S, |(Pi.single ⟨i₀, hi₀⟩ (1 : ℝ) : S → ℝ) j| = 1
      have : ∀ j : S, |(Pi.single ⟨i₀, hi₀⟩ (1 : ℝ) : S → ℝ) j| =
          (Pi.single ⟨i₀, hi₀⟩ (1 : ℝ) : S → ℝ) j := by
        intro j
        by_cases h : j = ⟨i₀, hi₀⟩
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      simp_rw [this]
      simp [Finset.sum_pi_single]
    obtain ⟨c₀, hc₀U, hc₀min⟩ := hUcomp.exists_isMinOn hUne hLcont.norm.continuousOn
    have hδ_pos : 0 < ‖L c₀‖ := by
      rw [norm_pos_iff]
      intro h0
      have hz : ∀ i : S, c₀ i = 0 := (Fintype.linearIndependent_iff.mp hli) c₀ h0
      have : norm1 c₀ = 0 := by simp [norm1, hz]
      have : (0 : ℝ) = 1 := this.symm.trans hc₀U
      norm_num at this
    have hcoerc : ∀ c : S → ℝ, ‖L c₀‖ * norm1 c ≤ ‖L c‖ := by
      intro c
      by_cases hcn : norm1 c = 0
      · rw [hcn, mul_zero]; exact norm_nonneg _
      · have hcn_pos : 0 < norm1 c :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => abs_nonneg (c i)) (Ne.symm hcn)
        have hmemU : (norm1 c)⁻¹ • c ∈ U := by
          change ∑ i : S, |(norm1 c)⁻¹ * c i| = 1
          simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hcn_pos), ← Finset.mul_sum]
          exact inv_mul_cancel₀ hcn_pos.ne'
        have hmin : ‖L c₀‖ ≤ ‖L ((norm1 c)⁻¹ • c)‖ := hc₀min hmemU
        have hscale : L ((norm1 c)⁻¹ • c) = (norm1 c)⁻¹ • L c := by
          simp [L, mul_smul, Finset.smul_sum]
        rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcn_pos)] at hmin
        calc ‖L c₀‖ * norm1 c
            ≤ ((norm1 c)⁻¹ * ‖L c‖) * norm1 c :=
              mul_le_mul_of_nonneg_right hmin hcn_pos.le
          _ = ‖L c‖ := by field_simp [hcn_pos.ne']
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose c hc_nn hc_eq using hu
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim.norm 1 one_pos
    let M : ℝ := max (‖y‖ + 1) ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k => ‖u k‖))
    have hM_bound : ∀ n, ‖u n‖ ≤ M := by
      intro n
      by_cases hn : n ≤ N
      · exact le_trans
          (Finset.le_sup' (fun k => ‖u k‖) (Finset.mem_range.mpr (by omega)))
          (le_max_right _ _)
      · have hd := hN n (by omega)
        rw [Real.dist_eq] at hd
        have : ‖u n‖ ≤ ‖y‖ + 1 := by linarith [(abs_lt.mp hd).2]
        exact le_trans this (le_max_left _ _)
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg (u 0)) (hM_bound 0)
    let B : Set (S → ℝ) := Set.univ.pi (fun _ : S => Set.Icc (0 : ℝ) (M / ‖L c₀‖))
    have hBcomp : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hc_in_B : ∀ n, c n ∈ B := by
      intro n i _
      refine ⟨hc_nn n i, ?_⟩
      have h1 : |c n i| ≤ norm1 (c n) :=
        Finset.single_le_sum (fun j _ => abs_nonneg (c n j)) (Finset.mem_univ i)
      rw [abs_of_nonneg (hc_nn n i)] at h1
      have h2 : ‖L c₀‖ * c n i ≤ M := by
        calc ‖L c₀‖ * c n i ≤ ‖L c₀‖ * norm1 (c n) :=
              mul_le_mul_of_nonneg_left h1 hδ_pos.le
          _ ≤ ‖L (c n)‖ := hcoerc (c n)
          _ = ‖u n‖ := by rw [hc_eq n]
          _ ≤ M := hM_bound n
      exact (le_div_iff₀ hδ_pos).mpr (by linarith)
    obtain ⟨cstar, _, φ, hφmono, hcφ⟩ := hBcomp.tendsto_subseq hc_in_B
    have hcstar_nn : ∀ i : S, 0 ≤ cstar i := fun i =>
      ge_of_tendsto ((continuous_apply i).tendsto cstar |>.comp hcφ)
        (Filter.Eventually.of_forall fun n => hc_nn (φ n) i)
    have hLφ : Filter.Tendsto (fun n => L (c (φ n))) Filter.atTop (nhds (L cstar)) :=
      (hLcont.tendsto cstar).comp hcφ
    have hLφ' : Filter.Tendsto (fun n => L (c (φ n))) Filter.atTop (nhds y) := by
      have hfun : (fun n => L (c (φ n))) = fun n => u (φ n) := funext fun n => hc_eq (φ n)
      rw [hfun]
      exact hlim.comp hφmono.tendsto_atTop
    exact ⟨cstar, hcstar_nn, tendsto_nhds_unique hLφ hLφ'⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have : subCone ⟨S, hli⟩ = {0} := by
      ext y; simp [subCone, hSne, eq_comm]
    rw [this]; exact isClosed_singleton

/-- Full Farkas' Lemma for a finitely generated cone in any finite-dimensional real inner
product space `E`. -/
lemma farkas_cone {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : ι → E) (y : E) :
    inCone v y ↔ ∀ w : E, (∀ i, 0 ≤ inner ℝ w (v i)) → 0 ≤ inner ℝ w y := by
  constructor
  · rintro ⟨c, hc, rfl⟩ w hw
    rw [inner_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [inner_smul_right]
    exact mul_nonneg (hc i) (hw i)
  · intro h
    by_contra hy
    let K : Set E := {x : E | inCone v x} ∩ Metric.closedBall y ‖y‖
    have hKcomp : IsCompact K := (isCompact_closedBall y ‖y‖).inter_left (cone_isClosed v)
    have h0cone : inCone v (0 : E) := ⟨0, fun _ => le_rfl, by simp⟩
    have hKne : K.Nonempty := ⟨0, h0cone, by simp [Metric.mem_closedBall, dist_zero_left]⟩
    obtain ⟨p, hpK, hpmin⟩ :=
      hKcomp.exists_isMinOn hKne ((continuous_id.sub continuous_const).norm.continuousOn)
    have hp_cone : inCone v p := hpK.1
    have hp_all : ∀ x : E, inCone v x → ‖p - y‖ ≤ ‖x - y‖ := by
      intro x hx
      by_cases hxb : x ∈ Metric.closedBall y ‖y‖
      · exact hpmin ⟨hx, hxb⟩
      · simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hxb
        have h0le : ‖p - y‖ ≤ ‖(0 : E) - y‖ := hpmin ⟨h0cone, by simp [Metric.mem_closedBall]⟩
        simp only [zero_sub, norm_neg] at h0le
        linarith
    have hscale_cone : ∀ t : ℝ, 0 ≤ t → inCone v (t • p) := by
      intro t ht
      obtain ⟨c, hc, rfl⟩ := hp_cone
      exact ⟨fun i => t * c i, fun i => mul_nonneg ht (hc i), by
        simp only [mul_smul, ← Finset.smul_sum]⟩
    have hadd_cone : ∀ (i : ι) (t : ℝ), 0 ≤ t → inCone v (p + t • v i) := by
      intro i t ht
      obtain ⟨c, hc, rfl⟩ := hp_cone
      refine ⟨fun j => c j + if j = i then t else 0, fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · simp only [if_pos hji]; exact add_nonneg (hc j) ht
        · simp only [if_neg hji, add_zero]; exact hc j
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let w : E := p - y
    have hw_ne : w ≠ 0 := by
      intro heq; apply hy
      have : p = y := sub_eq_zero.mp heq
      rw [← this]; exact hp_cone
    have hpw_zero : inner ℝ p w = 0 := by
      have hquad : ∀ s : ℝ, -1 ≤ s → 0 ≤ 2 * s * inner ℝ p w + s ^ 2 * ‖p‖ ^ 2 := by
        intro s hs
        have hle := hp_all ((1 + s) • p) (hscale_cone (1 + s) (by linarith))
        have hsq : ‖w‖ ^ 2 ≤ ‖w + s • p‖ ^ 2 := by
          have heq : (1 + s) • p - y = w + s • p := by
            simp only [add_smul, one_smul, w]; abel
          rw [← heq]
          nlinarith [norm_nonneg w, norm_nonneg ((1 + s) • p - y)]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, real_inner_comm] at hsq
        nlinarith
      by_contra hne
      have hden : 0 < ‖p‖ ^ 2 + 1 := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let s := -inner ℝ p w / (‖p‖ ^ 2 + 1)
        have hs_pos : 0 < s := div_pos (by linarith) hden
        have hq := hquad s (by linarith)
        have hb : s * ‖p‖ ^ 2 ≤ -inner ℝ p w := by
          calc s * ‖p‖ ^ 2 ≤ s * (‖p‖ ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
            _ = -inner ℝ p w := div_mul_cancel₀ _ hden.ne'
        nlinarith
      · let s := -min (1 : ℝ) (inner ℝ p w / (‖p‖ ^ 2 + 1))
        have hm_pos : 0 < min (1 : ℝ) (inner ℝ p w / (‖p‖ ^ 2 + 1)) :=
          lt_min one_pos (div_pos hgt hden)
        have hs_ge : -1 ≤ s := by have := min_le_left (1 : ℝ) (inner ℝ p w / (‖p‖ ^ 2 + 1)); linarith
        have hq := hquad s hs_ge
        have hb : (-s) * ‖p‖ ^ 2 ≤ inner ℝ p w := by
          have h1 : -s ≤ inner ℝ p w / (‖p‖ ^ 2 + 1) := by simp [s]
          calc (-s) * ‖p‖ ^ 2
              ≤ (inner ℝ p w / (‖p‖ ^ 2 + 1)) * ‖p‖ ^ 2 :=
                mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ ≤ (inner ℝ p w / (‖p‖ ^ 2 + 1)) * (‖p‖ ^ 2 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hgt.le hden.le)
            _ = inner ℝ p w := div_mul_cancel₀ _ hden.ne'
        nlinarith
    have hw_y_neg : inner ℝ w y < 0 := by
      have hy_eq : y = p - w := by simp [w]
      rw [hy_eq, inner_sub_right, real_inner_comm p w, hpw_zero, zero_sub,
        real_inner_self_eq_norm_sq]
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hw_ne)]
    have hw_v_nn : ∀ i : ι, 0 ≤ inner ℝ w (v i) := by
      intro i
      by_contra hneg
      push_neg at hneg
      have hden : 0 < ‖v i‖ ^ 2 + 1 := by positivity
      let t := -inner ℝ w (v i) / (‖v i‖ ^ 2 + 1)
      have ht_pos : 0 < t := div_pos (by linarith) hden
      have hle := hp_all (p + t • v i) (hadd_cone i t ht_pos.le)
      have hsq : ‖w‖ ^ 2 ≤ ‖w + t • v i‖ ^ 2 := by
        have heq : p + t • v i - y = w + t • v i := by simp only [w]; abel
        rw [← heq]
        nlinarith [norm_nonneg w, norm_nonneg (p + t • v i - y)]
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow] at hsq
      have hb : t * ‖v i‖ ^ 2 ≤ -inner ℝ w (v i) := by
        calc t * ‖v i‖ ^ 2 ≤ t * (‖v i‖ ^ 2 + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
          _ = -inner ℝ w (v i) := div_mul_cancel₀ _ hden.ne'
      nlinarith
    linarith [h w hw_v_nn]

/-- Gordan's Theorem of the Alternative (exact mutual exclusion). -/
lemma gordan_alternative {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → ℝ) :
    ((∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < ∑ j : Fin n, A i j * x j) ∨
     (∃ y : Fin m → ℝ, inSimplex y ∧ ∀ j : Fin n, ∑ i : Fin m, y i * A i j = 0)) ∧
    ¬((∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < ∑ j : Fin n, A i j * x j) ∧
      (∃ y : Fin m → ℝ, inSimplex y ∧ ∀ j : Fin n, ∑ i : Fin m, y i * A i j = 0)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (A i)
  constructor
  · rcases strict_sep_zero_convexHull v with h0 | ⟨w, hw⟩
    · right
      obtain ⟨y, hy, hsum⟩ := (mem_convexHull_range_iff_simplex v 0).mp h0
      refine ⟨y, hy, fun j => ?_⟩
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin n) => z j) hsum
      simpa [v, Finset.sum_apply, smul_eq_mul] using this
    · left
      refine ⟨fun j => w j, fun i => ?_⟩
      have hi := hw i
      rw [PiLp.inner_apply] at hi
      simpa only [v, RCLike.inner_apply, conj_trivial] using hi
  · rintro ⟨⟨x, hx⟩, ⟨y, hy, hAy⟩⟩
    have hpos : 0 < ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j := by
      have hnn : ∀ i : Fin m, 0 ≤ y i * ∑ j : Fin n, A i j * x j :=
        fun i => mul_nonneg (hy.1 i) (hx i).le
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < y i₀ := by
        by_contra hall; push_neg at hall
        have hz : ∑ i : Fin m, y i = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hy.1 i)
        linarith [hy.2]
      exact lt_of_lt_of_le (mul_pos hi₀ (hx i₀))
        (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀))
    have hzero : ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j = 0 := by
      calc ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j
          = ∑ i : Fin m, ∑ j : Fin n, (y i * A i j) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = 0 := by simp [hAy]
    linarith

/-- Ville's Theorem of the Alternative (exact mutual exclusion; directly yields minimax!). -/
lemma ville_alternative {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → ℝ) :
    ((∃ x : Fin n → ℝ, inSimplex x ∧ ∀ i : Fin m, 0 < ∑ j : Fin n, A i j * x j) ∨
     (∃ y : Fin m → ℝ, inSimplex y ∧ ∀ j : Fin n, ∑ i : Fin m, y i * A i j ≤ 0)) ∧
    ¬((∃ x : Fin n → ℝ, inSimplex x ∧ ∀ i : Fin m, 0 < ∑ j : Fin n, A i j * x j) ∧
      (∃ y : Fin m → ℝ, inSimplex y ∧ ∀ j : Fin n, ∑ i : Fin m, y i * A i j ≤ 0)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let v : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i => WithLp.toLp 2 (A i)) (fun j => WithLp.toLp 2 (Pi.single j 1))
  constructor
  · rcases strict_sep_zero_convexHull v with h0 | ⟨w, hw⟩
    · right
      obtain ⟨p, hp, hsum⟩ := (mem_convexHull_range_iff_simplex v 0).mp h0
      let y₀ : Fin m → ℝ := fun i => p (Sum.inl i)
      let s₀ : Fin n → ℝ := fun j => p (Sum.inr j)
      have hy₀_nn : ∀ i, 0 ≤ y₀ i := fun i => hp.1 (Sum.inl i)
      have hs₀_nn : ∀ j, 0 ≤ s₀ j := fun j => hp.1 (Sum.inr j)
      have hcoord : ∀ j : Fin n, ∑ i : Fin m, y₀ i * A i j + s₀ j = 0 := by
        intro j
        let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
        have h := congr_arg (fun z : EuclideanSpace ℝ (Fin n) => inner ℝ ej z) hsum
        rw [inner_zero_right, inner_sum, Fintype.sum_sum_type] at h
        have hL : ∑ i : Fin m, inner ℝ ej (p (Sum.inl i) • v (Sum.inl i)) =
            ∑ i : Fin m, y₀ i * A i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_smul_right, PiLp.inner_apply]
          simp [ej, v, y₀, Pi.single_apply, RCLike.inner_apply, conj_trivial]
        have hR : ∑ k : Fin n, inner ℝ ej (p (Sum.inr k) • v (Sum.inr k)) = s₀ j := by
          have : ∀ k : Fin n, inner ℝ ej (p (Sum.inr k) • v (Sum.inr k)) =
              if k = j then s₀ j else 0 := by
            intro k
            rw [inner_smul_right, PiLp.inner_apply]
            simp only [ej, v, Sum.elim_inr, s₀, RCLike.inner_apply, conj_trivial,
              Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hk : k = j
            · subst hk; simp
            · simp [hk, Ne.symm hk]
          simp_rw [this]; simp
        rw [hL, hR] at h
        exact h
      have hSy_pos : 0 < ∑ i : Fin m, y₀ i := by
        by_contra hnp; push_neg at hnp
        have hy_zero : ∀ i, y₀ i = 0 := fun i =>
          le_antisymm (le_trans (Finset.single_le_sum (fun k _ => hy₀_nn k) (Finset.mem_univ i)) hnp)
            (hy₀_nn i)
        have hs_zero : ∀ j, s₀ j = 0 := fun j => by
          have := hcoord j; simp [hy_zero] at this; exact this
        have htot : ∑ a : Fin m ⊕ Fin n, p a = 0 := by
          rw [Fintype.sum_sum_type]; simp [y₀, s₀, hy_zero, hs_zero]
        linarith [hp.2]
      let Sy : ℝ := ∑ i : Fin m, y₀ i
      refine ⟨fun i => y₀ i / Sy, ⟨fun i => div_nonneg (hy₀_nn i) hSy_pos.le, ?_⟩, fun j => ?_⟩
      · rw [← Finset.sum_div]; exact div_self hSy_pos.ne'
      · have hle : ∑ i : Fin m, y₀ i * A i j ≤ 0 := by linarith [hcoord j, hs₀_nn j]
        calc ∑ i : Fin m, y₀ i / Sy * A i j
            = (∑ i : Fin m, y₀ i * A i j) / Sy := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hSy_pos.le
    · left
      have hw_pos : ∀ j : Fin n, 0 < w j := by
        intro j
        have hj := hw (Sum.inr j)
        rw [PiLp.inner_apply] at hj
        simp only [v, Sum.elim_inr, RCLike.inner_apply, conj_trivial,
          Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hj
        exact hj
      let Sw : ℝ := ∑ j : Fin n, w j
      have hSw_pos : 0 < Sw :=
        lt_of_lt_of_le (hw_pos ⟨0, hn⟩)
          (Finset.single_le_sum (f := fun j : Fin n => w j) (fun j _ => (hw_pos j).le) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
      refine ⟨fun j => w j / Sw, ⟨fun j => div_nonneg (hw_pos j).le hSw_pos.le, ?_⟩, fun i => ?_⟩
      · rw [← Finset.sum_div]; exact div_self hSw_pos.ne'
      · have hi := hw (Sum.inl i)
        rw [PiLp.inner_apply] at hi
        simp only [v, Sum.elim_inl, RCLike.inner_apply, conj_trivial] at hi
        calc 0 < (∑ j : Fin n, A i j * w j) / Sw := div_pos hi hSw_pos
          _ = ∑ j : Fin n, A i j * (w j / Sw) := by
              rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨⟨x, hx, hAx⟩, ⟨y, hy, hAy⟩⟩
    have hpos : 0 < ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j := by
      have hnn : ∀ i : Fin m, 0 ≤ y i * ∑ j : Fin n, A i j * x j :=
        fun i => mul_nonneg (hy.1 i) (hAx i).le
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, 0 < y i₀ := by
        by_contra hall; push_neg at hall
        have hz : ∑ i : Fin m, y i = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hy.1 i)
        linarith [hy.2]
      exact lt_of_lt_of_le (mul_pos hi₀ (hAx i₀))
        (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i₀))
    have hnp : ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j ≤ 0 := by
      calc ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j
          = ∑ i : Fin m, ∑ j : Fin n, (y i * A i j) * x j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hAy j) (hx.1 j)
    linarith

/-- **Tucker's Theorem (1956)** for arbitrary finite skew-symmetric matrices `Kᵀ = -K`:
there exists `w ≥ 0` with `K w ≥ 0` and strict complementarity `∀ i, w_i + (K w)_i > 0`. -/
lemma tucker_skew_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (hskew : ∀ i j, K i j = -K j i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ ∑ j, K i j * w j) ∧
      (∀ i, 0 < w i + ∑ j, K i j * w j) := by
  have single : ∀ k : ι, ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ ∑ j, K i j * w j) ∧
      0 < w k + ∑ j, K k j * w j := by
    intro k
    let E := EuclideanSpace ℝ (ι ⊕ Unit)
    let v : ι ⊕ ι → E := Sum.elim
      (fun j => WithLp.toLp 2 (Sum.elim (fun i => K i j) (fun _ => if j = k then 1 else 0)))
      (fun j => WithLp.toLp 2 (Sum.elim (fun i => if i = j then -1 else 0)
        (fun _ => if j = k then 1 else 0)))
    let d : E := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun _ => 1))
    by_cases hmem : inCone v d
    · obtain ⟨c, hc, hsum⟩ := hmem
      let w : ι → ℝ := fun j => c (Sum.inl j)
      let s : ι → ℝ := fun j => c (Sum.inr j)
      have hw_nn : ∀ j, 0 ≤ w j := fun j => hc (Sum.inl j)
      have hs_nn : ∀ j, 0 ≤ s j := fun j => hc (Sum.inr j)
      have hKw : ∀ i, ∑ j, K i j * w j = s i := by
        intro i
        let ei : E := WithLp.toLp 2 (Sum.elim (fun a => if a = i then 1 else 0) (fun _ => 0))
        have h := congr_arg (fun z : E => inner ℝ ei z) hsum
        rw [inner_sum, Fintype.sum_sum_type] at h
        have hL : ∑ j : ι, inner ℝ ei (c (Sum.inl j) • v (Sum.inl j)) = ∑ j : ι, K i j * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type]
          simp [ei, v, w, RCLike.inner_apply, conj_trivial, mul_comm]
        have hR : ∑ j : ι, inner ℝ ei (c (Sum.inr j) • v (Sum.inr j)) = -s i := by
          have : ∀ j : ι, inner ℝ ei (c (Sum.inr j) • v (Sum.inr j)) =
              if j = i then -s i else 0 := by
            intro j
            rw [inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type]
            simp only [ei, v, Sum.elim_inl, Sum.elim_inr, s, RCLike.inner_apply, conj_trivial,
              mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_neg, mul_one,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji, Ne.symm hji]
          simp_rw [this]; simp
        have hRHS : inner ℝ ei d = 0 := by
          rw [PiLp.inner_apply, Fintype.sum_sum_type]
          simp [ei, d, RCLike.inner_apply, conj_trivial]
        rw [hL, hR, hRHS] at h
        linarith
      have hlast : w k + s k = 1 := by
        let el : E := WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun _ => 1))
        have h := congr_arg (fun z : E => inner ℝ el z) hsum
        rw [inner_sum, Fintype.sum_sum_type] at h
        have hL : ∑ j : ι, inner ℝ el (c (Sum.inl j) • v (Sum.inl j)) = w k := by
          have : ∀ j : ι, inner ℝ el (c (Sum.inl j) • v (Sum.inl j)) =
              if j = k then w k else 0 := by
            intro j
            rw [inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type]
            simp only [el, v, Sum.elim_inl, Sum.elim_inr, w, RCLike.inner_apply, conj_trivial,
              mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique, one_mul,
              mul_ite, mul_one]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          simp_rw [this]; simp
        have hR : ∑ j : ι, inner ℝ el (c (Sum.inr j) • v (Sum.inr j)) = s k := by
          have : ∀ j : ι, inner ℝ el (c (Sum.inr j) • v (Sum.inr j)) =
              if j = k then s k else 0 := by
            intro j
            rw [inner_smul_right, PiLp.inner_apply, Fintype.sum_sum_type]
            simp only [el, v, Sum.elim_inl, Sum.elim_inr, s, RCLike.inner_apply, conj_trivial,
              mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique, one_mul,
              mul_ite, mul_one]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk]
          simp_rw [this]; simp
        have hRHS : inner ℝ el d = 1 := by
          rw [PiLp.inner_apply, Fintype.sum_sum_type]
          simp [el, d, RCLike.inner_apply, conj_trivial]
        rw [hL, hR, hRHS] at h
        exact h
      exact ⟨w, hw_nn, fun i => by rw [hKw i]; exact hs_nn i, by rw [hKw k, hlast]; norm_num⟩
    · rw [farkas_cone] at hmem
      push_neg at hmem
      obtain ⟨z, hz_v, hz_d⟩ := hmem
      let u : ι → ℝ := fun i => z (Sum.inl i)
      let α : ℝ := z (Sum.inr ())
      have hα_neg : α < 0 := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type] at hz_d
        simp only [d, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial,
          zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_unique, one_mul] at hz_d
        exact hz_d
      let w : ι → ℝ := fun i => -u i
      have h1 : ∀ j : ι, (if j = k then -α else 0) ≤ ∑ i : ι, K j i * w i := by
        intro j
        have hj := hz_v (Sum.inl j)
        rw [PiLp.inner_apply, Fintype.sum_sum_type] at hj
        simp only [v, Sum.elim_inl, RCLike.inner_apply, conj_trivial, Fintype.sum_unique,
          ite_mul, one_mul, zero_mul] at hj
        have hEq : ∑ i : ι, K i j * z (Sum.inl i) = ∑ i : ι, K j i * w i :=
          Finset.sum_congr rfl fun i _ => by rw [hskew i j]; simp [w, u]
        have hα_eq : (if j = k then z (Sum.inr ()) else 0) = (if j = k then α else 0) := rfl
        rw [hEq, hα_eq] at hj
        by_cases hjk : j = k
        · rw [if_pos hjk] at hj ⊢; linarith
        · rw [if_neg hjk] at hj ⊢; linarith
      have h2 : ∀ j : ι, (if j = k then -α else 0) ≤ w j := by
        intro j
        have hj := hz_v (Sum.inr j)
        rw [PiLp.inner_apply, Fintype.sum_sum_type] at hj
        simp only [v, Sum.elim_inr, RCLike.inner_apply, conj_trivial, Fintype.sum_unique,
          ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hj
        have hα_eq : (if j = k then z (Sum.inr ()) else 0) = (if j = k then α else 0) := rfl
        change 0 ≤ -u j + (if j = k then z (Sum.inr ()) else 0) at hj
        rw [hα_eq] at hj
        by_cases hjk : j = k
        · rw [if_pos hjk] at hj ⊢; simp only [w]; linarith
        · rw [if_neg hjk] at hj ⊢; simp only [w]; linarith
      refine ⟨w, fun j => ?_, fun j => ?_, ?_⟩
      · have hj := h2 j
        by_cases hjk : j = k
        · rw [if_pos hjk] at hj; linarith
        · rw [if_neg hjk] at hj; exact hj
      · have hj := h1 j
        by_cases hjk : j = k
        · rw [if_pos hjk] at hj; linarith
        · rw [if_neg hjk] at hj; exact hj
      · have hk1 := h1 k; have hk2 := h2 k
        rw [if_pos rfl] at hk1 hk2; linarith
  choose ws hws_nn hws_K hws_pos using single
  refine ⟨fun i => ∑ k : ι, ws k i, fun i => Finset.sum_nonneg fun k _ => hws_nn k i,
    fun i => ?_, fun i => ?_⟩
  · calc 0 ≤ ∑ k : ι, ∑ j : ι, K i j * ws k j := Finset.sum_nonneg fun k _ => hws_K k i
      _ = ∑ j : ι, K i j * ∑ k : ι, ws k j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  · have hswap : ∑ j : ι, K i j * ∑ k : ι, ws k j = ∑ k : ι, ∑ j : ι, K i j * ws k j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    rw [hswap, ← Finset.sum_add_distrib]
    exact lt_of_lt_of_le (hws_pos i)
      (Finset.single_le_sum (fun k _ => add_nonneg (hws_nn k i) (hws_K k i)) (Finset.mem_univ i))

/-- **Main Theorem 1 (`minimax_and_lp_duality`)**:
1. Exact **Von Neumann Zero-Sum Minimax** for all `m, n ≥ 1` and `A : Fin m → Fin n → ℝ`,
   with saddle inequalities, `max-min = min-max`, and uniqueness of game value `v`.
2. Exact **LP Weak Duality, Gap Identity & Complementary Slackness `iff`**.
3. Exact **Tucker Self-Dual Homogenized Skew-Symmetric LP Optimality (`t > 0`)**.
4. **Full LP Strong Duality & Strict Complementarity** for any primal-dual feasible LP! -/
theorem minimax_and_lp_duality :
    (∀ {m n : ℕ}, 0 < m → 0 < n → ∀ (A : Fin m → Fin n → ℝ),
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ) (v : ℝ),
        inSimplex xstar ∧ inSimplex ystar ∧
        (∀ i : Fin m, v ≤ ∑ j : Fin n, A i j * xstar j) ∧
        (∀ j : Fin n, ∑ i : Fin m, ystar i * A i j ≤ v) ∧
        (∀ x : Fin n → ℝ, inSimplex x → ∃ i : Fin m, ∑ j : Fin n, A i j * x j ≤ v) ∧
        (∀ y : Fin m → ℝ, inSimplex y → ∃ j : Fin n, v ≤ ∑ i : Fin m, y i * A i j) ∧
        (∀ (x' : Fin n → ℝ) (y' : Fin m → ℝ) (v' : ℝ),
          inSimplex x' → inSimplex y' →
          (∀ i, v' ≤ ∑ j, A i j * x' j) →
          (∀ j, ∑ i, y' i * A i j ≤ v') → v' = v)) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
        (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ j, 0 ≤ x j) → (∀ i, b i ≤ ∑ j, A i j * x j) →
      (∀ i, 0 ≤ y i) → (∀ j, ∑ i, A i j * y i ≤ c j) →
      (∑ j, c j * x j - ∑ i, b i * y i =
        ∑ i, y i * (∑ j, A i j * x j - b i) +
        ∑ j, x j * (c j - ∑ i, A i j * y i)) ∧
      (∑ i, b i * y i ≤ ∑ j, c j * x j) ∧
      (∑ j, c j * x j = ∑ i, b i * y i ↔
        (∀ i, y i * (∑ j, A i j * x j - b i) = 0) ∧
        (∀ j, x j * (c j - ∑ i, A i j * y i) = 0))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      let K : (Fin n ⊕ Fin m ⊕ Unit) → (Fin n ⊕ Fin m ⊕ Unit) → ℝ := fun p q =>
        match p, q with
        | Sum.inl j, Sum.inr (Sum.inl i) => -A i j
        | Sum.inl j, Sum.inr (Sum.inr ()) => c j
        | Sum.inr (Sum.inl i), Sum.inl j => A i j
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => -b i
        | Sum.inr (Sum.inr ()), Sum.inl j => -c j
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl i) => b i
        | _, _ => 0
      (∀ p q, K p q = -K q p) ∧
      (∀ w : Fin n ⊕ Fin m ⊕ Unit → ℝ,
        (∀ p, 0 ≤ w p) → (∀ p, 0 ≤ ∑ q, K p q * w q) →
        (∀ p, 0 < w p + ∑ q, K p q * w q) →
        0 < w (Sum.inr (Sum.inr ())) →
        let t := w (Sum.inr (Sum.inr ()))
        let xstar : Fin n → ℝ := fun j => w (Sum.inl j) / t
        let ystar : Fin m → ℝ := fun i => w (Sum.inr (Sum.inl i)) / t
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i)))) ∧
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      (∃ x₀ : Fin n → ℝ, (∀ j, 0 ≤ x₀ j) ∧ ∀ i, b i ≤ ∑ j, A i j * x₀ j) →
      (∃ y₀ : Fin m → ℝ, (∀ i, 0 ≤ y₀ i) ∧ ∀ j, ∑ i, A i j * y₀ i ≤ c j) →
      ∃ (xstar : Fin n → ℝ) (ystar : Fin m → ℝ),
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i))) := by
  have hweak : ∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
      (x : Fin n → ℝ) (y : Fin m → ℝ),
      (∀ j, 0 ≤ x j) → (∀ i, b i ≤ ∑ j, A i j * x j) →
      (∀ i, 0 ≤ y i) → (∀ j, ∑ i, A i j * y i ≤ c j) →
      (∑ j, c j * x j - ∑ i, b i * y i =
        ∑ i, y i * (∑ j, A i j * x j - b i) +
        ∑ j, x j * (c j - ∑ i, A i j * y i)) ∧
      (∑ i, b i * y i ≤ ∑ j, c j * x j) ∧
      (∑ j, c j * x j = ∑ i, b i * y i ↔
        (∀ i, y i * (∑ j, A i j * x j - b i) = 0) ∧
        (∀ j, x j * (c j - ∑ i, A i j * y i) = 0)) := by
    intro m n A b c x y hx hAx hy hAy
    have hgap : ∑ j, c j * x j - ∑ i, b i * y i =
        ∑ i, y i * (∑ j, A i j * x j - b i) +
        ∑ j, x j * (c j - ∑ i, A i j * y i) := by
      have hswap : ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j =
          ∑ j : Fin n, x j * ∑ i : Fin m, A i j * y i := by
        calc ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j
            = ∑ i : Fin m, ∑ j : Fin n, y i * A i j * x j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, ∑ i : Fin m, x j * (A i j * y i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ j : Fin n, x j * ∑ i : Fin m, A i j * y i := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have hrhs1 : ∑ i : Fin m, y i * (∑ j : Fin n, A i j * x j - b i) =
          ∑ i : Fin m, y i * ∑ j : Fin n, A i j * x j - ∑ i : Fin m, b i * y i := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hrhs2 : ∑ j : Fin n, x j * (c j - ∑ i : Fin m, A i j * y i) =
          ∑ j : Fin n, c j * x j - ∑ j : Fin n, x j * ∑ i : Fin m, A i j * y i := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hrhs1, hrhs2, hswap]; ring
    have ht1 : ∀ i, 0 ≤ y i * (∑ j, A i j * x j - b i) :=
      fun i => mul_nonneg (hy i) (sub_nonneg.mpr (hAx i))
    have ht2 : ∀ j, 0 ≤ x j * (c j - ∑ i, A i j * y i) :=
      fun j => mul_nonneg (hx j) (sub_nonneg.mpr (hAy j))
    have hs1 : 0 ≤ ∑ i, y i * (∑ j, A i j * x j - b i) := Finset.sum_nonneg fun i _ => ht1 i
    have hs2 : 0 ≤ ∑ j, x j * (c j - ∑ i, A i j * y i) := Finset.sum_nonneg fun j _ => ht2 j
    refine ⟨hgap, by linarith, ?_⟩
    constructor
    · intro heq
      have hz1 : ∑ i, y i * (∑ j, A i j * x j - b i) = 0 := by linarith
      have hz2 : ∑ j, x j * (c j - ∑ i, A i j * y i) = 0 := by linarith
      exact ⟨fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ht1 k)).mp hz1 i (Finset.mem_univ i),
             fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ht2 k)).mp hz2 j (Finset.mem_univ j)⟩
    · rintro ⟨hz1, hz2⟩
      have : ∑ j, c j * x j - ∑ i, b i * y i = 0 := by rw [hgap]; simp [hz1, hz2]
      linarith
  have htucker : ∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ),
      let K : (Fin n ⊕ Fin m ⊕ Unit) → (Fin n ⊕ Fin m ⊕ Unit) → ℝ := fun p q =>
        match p, q with
        | Sum.inl j, Sum.inr (Sum.inl i) => -A i j
        | Sum.inl j, Sum.inr (Sum.inr ()) => c j
        | Sum.inr (Sum.inl i), Sum.inl j => A i j
        | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => -b i
        | Sum.inr (Sum.inr ()), Sum.inl j => -c j
        | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl i) => b i
        | _, _ => 0
      (∀ p q, K p q = -K q p) ∧
      (∀ w : Fin n ⊕ Fin m ⊕ Unit → ℝ,
        (∀ p, 0 ≤ w p) → (∀ p, 0 ≤ ∑ q, K p q * w q) →
        (∀ p, 0 < w p + ∑ q, K p q * w q) →
        0 < w (Sum.inr (Sum.inr ())) →
        let t := w (Sum.inr (Sum.inr ()))
        let xstar : Fin n → ℝ := fun j => w (Sum.inl j) / t
        let ystar : Fin m → ℝ := fun i => w (Sum.inr (Sum.inl i)) / t
        (∀ j, 0 ≤ xstar j) ∧ (∀ i, b i ≤ ∑ j, A i j * xstar j) ∧
        (∀ i, 0 ≤ ystar i) ∧ (∀ j, ∑ i, A i j * ystar i ≤ c j) ∧
        (∑ j, c j * xstar j = ∑ i, b i * ystar i) ∧
        (∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i)) ∧
        (∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i))) := by
    intro m n A b c K
    refine ⟨?_, ?_⟩
    · intro p q
      rcases p with j | (i | ⟨⟩) <;> rcases q with j' | (i' | ⟨⟩) <;> simp [K]
    · intro w hw hKw hsc ht_pos t xstar ystar
      have hx_nn : ∀ j, 0 ≤ xstar j := fun j => div_nonneg (hw (Sum.inl j)) ht_pos.le
      have hy_nn : ∀ i, 0 ≤ ystar i := fun i => div_nonneg (hw (Sum.inr (Sum.inl i))) ht_pos.le
      have hrow_j : ∀ j : Fin n,
          ∑ q, K (Sum.inl j) q * w q = t * (c j - ∑ i : Fin m, A i j * ystar i) := by
        intro j
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, mul_sub, t, ystar]
        have h1 : ∑ i : Fin m, A i j * w (Sum.inr (Sum.inl i)) =
            w (Sum.inr (Sum.inr ())) * ∑ i : Fin m, A i j * (w (Sum.inr (Sum.inl i)) / w (Sum.inr (Sum.inr ()))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp [ht_pos.ne']
        linarith
      have hrow_i : ∀ i : Fin m,
          ∑ q, K (Sum.inr (Sum.inl i)) q * w q = t * (∑ j : Fin n, A i j * xstar j - b i) := by
        intro i
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, add_zero, neg_mul, mul_sub, t, xstar]
        have h1 : ∑ j : Fin n, A i j * w (Sum.inl j) =
            w (Sum.inr (Sum.inr ())) * ∑ j : Fin n, A i j * (w (Sum.inl j) / w (Sum.inr (Sum.inr ()))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp [ht_pos.ne']
        linarith
      have hrow_t : ∑ q, K (Sum.inr (Sum.inr ())) q * w q =
          t * (∑ i : Fin m, b i * ystar i - ∑ j : Fin n, c j * xstar j) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, add_zero, mul_sub, t, xstar, ystar]
        have h1 : ∑ j : Fin n, c j * w (Sum.inl j) =
            w (Sum.inr (Sum.inr ())) * ∑ j : Fin n, c j * (w (Sum.inl j) / w (Sum.inr (Sum.inr ()))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; field_simp [ht_pos.ne']
        have h2 : ∑ i : Fin m, b i * w (Sum.inr (Sum.inl i)) =
            w (Sum.inr (Sum.inr ())) * ∑ i : Fin m, b i * (w (Sum.inr (Sum.inl i)) / w (Sum.inr (Sum.inr ()))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; field_simp [ht_pos.ne']
        linarith
      have hAx : ∀ i, b i ≤ ∑ j, A i j * xstar j := by
        intro i
        have h := hKw (Sum.inr (Sum.inl i)); rw [hrow_i i] at h
        nlinarith
      have hAy : ∀ j, ∑ i, A i j * ystar i ≤ c j := by
        intro j
        have h := hKw (Sum.inl j); rw [hrow_j j] at h
        nlinarith
      have hobj_ge : ∑ j, c j * xstar j ≤ ∑ i, b i * ystar i := by
        have h := hKw (Sum.inr (Sum.inr ())); rw [hrow_t] at h
        nlinarith
      have hobj_le : ∑ i, b i * ystar i ≤ ∑ j, c j * xstar j :=
        (hweak A b c xstar ystar hx_nn hAx hy_nn hAy).2.1
      have hsc_i : ∀ i, 0 < ystar i + (∑ j, A i j * xstar j - b i) := by
        intro i
        have h := hsc (Sum.inr (Sum.inl i)); rw [hrow_i i] at h
        have hmul : t * (ystar i + (∑ j, A i j * xstar j - b i)) =
            w (Sum.inr (Sum.inl i)) + t * (∑ j, A i j * xstar j - b i) := by
          simp only [t, ystar]; field_simp [ht_pos.ne']
        nlinarith
      have hsc_j : ∀ j, 0 < xstar j + (c j - ∑ i, A i j * ystar i) := by
        intro j
        have h := hsc (Sum.inl j); rw [hrow_j j] at h
        have hmul : t * (xstar j + (c j - ∑ i, A i j * ystar i)) =
            w (Sum.inl j) + t * (c j - ∑ i, A i j * ystar i) := by
          simp only [t, xstar]; field_simp [ht_pos.ne']
        nlinarith
      exact ⟨hx_nn, hAx, hy_nn, hAy, le_antisymm hobj_ge hobj_le, hsc_i, hsc_j⟩
  refine ⟨?_, @hweak, @htucker, ?_⟩
  · -- Part 1: Von Neumann Minimax from Ville's Alternative
    intro m n hm hn A
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let minPayoff : (Fin n → ℝ) → ℝ :=
      fun x => Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m => ∑ j : Fin n, A i j * x j)
    have hcont_row : ∀ i : Fin m, Continuous (fun x : Fin n → ℝ => ∑ j : Fin n, A i j * x j) :=
      fun i => continuous_finset_sum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
    have hcont_min : Continuous minPayoff := by
      have haux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
          Continuous (fun x : Fin n → ℝ => s.inf' hs (fun i : Fin m => ∑ j : Fin n, A i j * x j)) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact (Finset.not_nonempty_empty hs).elim
        | cons a t hat ih =>
          by_cases ht : t.Nonempty
          · have heq : (fun x : Fin n → ℝ =>
                (Finset.cons a t hat).inf' hs (fun i => ∑ j, A i j * x j)) =
                (fun x => (∑ j, A a j * x j) ⊓ t.inf' ht (fun i => ∑ j, A i j * x j)) := by
              ext x; exact Finset.inf'_cons ht _
            rw [heq]; exact (hcont_row a).min (ih ht)
          · rw [Finset.not_nonempty_iff_eq_empty] at ht
            subst ht
            simpa using hcont_row a
      exact haux Finset.univ Finset.univ_nonempty
    obtain ⟨xstar, hxstar, hxmax⟩ :=
      (simplex_isCompact (Fin n)).exists_isMaxOn (simplex_nonempty (Fin n)) hcont_min.continuousOn
    let v : ℝ := minPayoff xstar
    have hx_ge : ∀ i : Fin m, v ≤ ∑ j : Fin n, A i j * xstar j :=
      fun i => Finset.inf'_le (fun i => ∑ j, A i j * xstar j) (Finset.mem_univ i)
    let B : Fin m → Fin n → ℝ := fun i j => A i j - v
    have hno_pos : ¬∃ x : Fin n → ℝ, inSimplex x ∧ ∀ i : Fin m, 0 < ∑ j : Fin n, B i j * x j := by
      rintro ⟨x, hx, hpos⟩
      have hgt : ∀ i : Fin m, v < ∑ j : Fin n, A i j * x j := by
        intro i
        have hi := hpos i
        have hrew : ∑ j : Fin n, B i j * x j = ∑ j : Fin n, A i j * x j - v := by
          simp only [B, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2, mul_one]
        linarith
      have hmin_gt : v < minPayoff x := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin m => ∑ j : Fin n, A i j * x j)
        change v < Finset.univ.inf' _ _
        rw [hi₀]; exact hgt i₀
      have hle : minPayoff x ≤ v := hxmax hx
      linarith
    have hville := (ville_alternative hm hn B).1
    obtain ⟨ystar, hystar, hyB⟩ := hville.resolve_left hno_pos
    have hy_le : ∀ j : Fin n, ∑ i : Fin m, ystar i * A i j ≤ v := by
      intro j
      have hj := hyB j
      have hrew : ∑ i : Fin m, ystar i * B i j = ∑ i : Fin m, ystar i * A i j - v := by
        simp only [B, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hystar.2, one_mul]
      linarith
    have hx_best : ∀ x : Fin n → ℝ, inSimplex x → ∃ i : Fin m, ∑ j : Fin n, A i j * x j ≤ v := by
      intro x hx
      have hle : minPayoff x ≤ v := hxmax hx
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : Fin m => ∑ j : Fin n, A i j * x j)
      exact ⟨i₀, by change Finset.univ.inf' _ _ ≤ v at hle; linarith⟩
    have hy_best : ∀ y : Fin m → ℝ, inSimplex y → ∃ j : Fin n, v ≤ ∑ i : Fin m, y i * A i j := by
      intro y hy
      by_contra hall; push_neg at hall
      have hsum_lt : ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * xstar j < v := by
        have hlt_each : ∀ j : Fin n, (∑ i : Fin m, y i * A i j) * xstar j ≤ v * xstar j :=
          fun j => mul_le_mul_of_nonneg_right (hall j).le (hxstar.1 j)
        have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < xstar j₀ := by
          by_contra hnp; push_neg at hnp
          have hz : ∑ j : Fin n, xstar j = 0 :=
            Finset.sum_eq_zero fun j _ => le_antisymm (hnp j) (hxstar.1 j)
          linarith [hxstar.2]
        have hstrict : (∑ i : Fin m, y i * A i j₀) * xstar j₀ < v * xstar j₀ :=
          mul_lt_mul_of_pos_right (hall j₀) hj₀
        calc ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * xstar j
            < ∑ j : Fin n, v * xstar j :=
              Finset.sum_lt_sum (fun j _ => hlt_each j) ⟨j₀, Finset.mem_univ j₀, hstrict⟩
          _ = v := by rw [← Finset.mul_sum, hxstar.2, mul_one]
      have hsum_ge : v ≤ ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * xstar j := by
        calc v = ∑ i : Fin m, y i * v := by rw [← Finset.sum_mul, hy.2, one_mul]
          _ ≤ ∑ i : Fin m, y i * ∑ j : Fin n, A i j * xstar j :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx_ge i) (hy.1 i)
          _ = ∑ j : Fin n, (∑ i : Fin m, y i * A i j) * xstar j := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    refine ⟨xstar, ystar, v, hxstar, hystar, hx_ge, hy_le, hx_best, hy_best, ?_⟩
    intro x' y' v' hx' hy' hx'ge hy'le
    have h1 : v' ≤ v := by
      calc v' = ∑ i, ystar i * v' := by rw [← Finset.sum_mul, hystar.2, one_mul]
        _ ≤ ∑ i, ystar i * ∑ j, A i j * x' j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx'ge i) (hystar.1 i)
        _ = ∑ j, (∑ i, ystar i * A i j) * x' j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j, v * x' j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy_le j) (hx'.1 j)
        _ = v := by rw [← Finset.mul_sum, hx'.2, mul_one]
    have h2 : v ≤ v' := by
      calc v = ∑ i, y' i * v := by rw [← Finset.sum_mul, hy'.2, one_mul]
        _ ≤ ∑ i, y' i * ∑ j, A i j * xstar j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx_ge i) (hy'.1 i)
        _ = ∑ j, (∑ i, y' i * A i j) * xstar j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j, v' * xstar j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy'le j) (hxstar.1 j)
        _ = v' := by rw [← Finset.mul_sum, hxstar.2, mul_one]
    linarith
  · -- Part 4: Full LP Strong Duality + Strict Complementarity via Tucker's Theorem
    intro m n A b c ⟨x₀, hx₀, hAx₀⟩ ⟨y₀, hy₀, hAy₀⟩
    obtain ⟨hskew, htuck⟩ := htucker A b c
    let K : (Fin n ⊕ Fin m ⊕ Unit) → (Fin n ⊕ Fin m ⊕ Unit) → ℝ := fun p q =>
      match p, q with
      | Sum.inl j, Sum.inr (Sum.inl i) => -A i j
      | Sum.inl j, Sum.inr (Sum.inr ()) => c j
      | Sum.inr (Sum.inl i), Sum.inl j => A i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr ()) => -b i
      | Sum.inr (Sum.inr ()), Sum.inl j => -c j
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl i) => b i
      | _, _ => 0
    obtain ⟨w, hw, hKw, hsc⟩ := tucker_skew_symmetric K hskew
    have ht_pos : 0 < w (Sum.inr (Sum.inr ())) := by
      by_contra hnp; push_neg at hnp
      have ht0 : w (Sum.inr (Sum.inr ())) = 0 := le_antisymm hnp (hw _)
      let x := fun j : Fin n => w (Sum.inl j)
      let y := fun i : Fin m => w (Sum.inr (Sum.inl i))
      have hAx : ∀ i, 0 ≤ ∑ j, A i j * x j := by
        intro i
        have h := hKw (Sum.inr (Sum.inl i))
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, add_zero, neg_mul, ht0, mul_zero] at h
        exact h
      have hAy : ∀ j, ∑ i, A i j * y i ≤ 0 := by
        intro j
        have h := hKw (Sum.inl j)
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
          ht0, mul_zero, add_zero] at h
        linarith
      have hlast : 0 < ∑ i, b i * y i - ∑ j, c j * x j := by
        have h := hsc (Sum.inr (Sum.inr ()))
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, K, zero_mul,
          Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, ht0, add_zero, zero_add] at h
        linarith
      have hby_le : ∑ i, b i * y i ≤ 0 := by
        calc ∑ i, b i * y i
            ≤ ∑ i, (∑ j, A i j * x₀ j) * y i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx₀ i) (hw (Sum.inr (Sum.inl i)))
          _ = ∑ j, x₀ j * ∑ i, A i j * y i := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ 0 := Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hx₀ j) (hAy j)
      have hcx_ge : 0 ≤ ∑ j, c j * x j := by
        calc 0 ≤ ∑ i, y₀ i * ∑ j, A i j * x j :=
              Finset.sum_nonneg fun i _ => mul_nonneg (hy₀ i) (hAx i)
          _ = ∑ j, (∑ i, A i j * y₀ i) * x j := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ j, c j * x j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAy₀ j) (hw (Sum.inl j))
      linarith
    exact ⟨fun j => w (Sum.inl j) / w (Sum.inr (Sum.inr ())),
           fun i => w (Sum.inr (Sum.inl i)) / w (Sum.inr (Sum.inr ())),
           htuck w hw hKw hsc ht_pos⟩

/-! ### Section 2: Submodular Greedy Maximization & Curvature -/

/-- Normalized, monotone, diminishing-returns submodular set function. -/
def IsNormMonoSubmod {Ω : Type*} [DecidableEq Ω] (f : Finset Ω → ℝ) : Prop :=
  f ∅ = 0 ∧
  (∀ S T : Finset Ω, S ⊆ T → f S ≤ f T) ∧
  (∀ (S T : Finset Ω) (e : Ω), S ⊆ T → e ∉ T →
    f (insert e T) - f T ≤ f (insert e S) - f S)

lemma submod_telescope_bound {Ω : Type*} [DecidableEq Ω] {f : Finset Ω → ℝ}
    (hf : IsNormMonoSubmod f) (A B : Finset Ω) :
    f (A ∪ B) - f A ≤ ∑ e ∈ B, (f (insert e A) - f A) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    have hsplit : ∑ x ∈ insert e B, (f (insert x A) - f A) =
        (f (insert e A) - f A) + ∑ x ∈ B, (f (insert x A) - f A) :=
      Finset.sum_insert he
    rw [hsplit, Finset.union_insert]
    by_cases heU : e ∈ A ∪ B
    · rw [Finset.insert_eq_of_mem heU]
      have hgain_nn : 0 ≤ f (insert e A) - f A :=
        sub_nonneg.mpr (hf.2.1 A (insert e A) (Finset.subset_insert e A))
      linarith
    · have hdr : f (insert e (A ∪ B)) - f (A ∪ B) ≤ f (insert e A) - f A :=
        hf.2.2 A (A ∪ B) e Finset.subset_union_left heU
      linarith

lemma submod_curvature_lower {Ω : Type*} [DecidableEq Ω] {f : Finset Ω → ℝ}
    (hf : IsNormMonoSubmod f) {c : ℝ} (hc1 : c ≤ 1)
    (hcurv : ∀ (S : Finset Ω) (e : Ω), e ∉ S → (1 - c) * f {e} ≤ f (insert e S) - f S)
    (S : ℕ → Finset Ω) (e : ℕ → Ω) (hS0 : S 0 = ∅)
    (hSstep : ∀ j, S (j + 1) = insert (e j) (S j))
    (he_fresh : ∀ j, e j ∉ S j) (Sstar : Finset Ω) :
    ∀ t : ℕ, Disjoint (S t) Sstar → (1 - c) * f (S t) ≤ f (Sstar ∪ S t) - f Sstar := by
  intro t
  induction t with
  | zero => intro _; simp [hS0, hf.1]
  | succ t ih =>
    intro hdisj
    have hSt_sub : S t ⊆ S (t + 1) := by rw [hSstep t]; exact Finset.subset_insert _ _
    have hdisj_t : Disjoint (S t) Sstar := Disjoint.mono_left hSt_sub hdisj
    have het_mem : e t ∈ S (t + 1) := by rw [hSstep t]; exact Finset.mem_insert_self _ _
    have het_not_star : e t ∉ Sstar := Finset.disjoint_left.mp hdisj het_mem
    have het_not_union : e t ∉ Sstar ∪ S t := by
      simp [Finset.mem_union, het_not_star, he_fresh t]
    have h1 : (1 - c) * f {e t} ≤ f (insert (e t) (Sstar ∪ S t)) - f (Sstar ∪ S t) :=
      hcurv (Sstar ∪ S t) (e t) het_not_union
    have h2 : f (insert (e t) (S t)) - f (S t) ≤ f {e t} := by
      have := hf.2.2 ∅ (S t) (e t) (Finset.empty_subset _) (he_fresh t)
      simpa [hf.1] using this
    have h3 : (1 - c) * (f (S (t + 1)) - f (S t)) ≤ f (Sstar ∪ S (t + 1)) - f (Sstar ∪ S t) := by
      rw [hSstep t, Finset.union_insert]
      exact le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) h1
    linarith [ih hdisj_t]

/-- **Main Theorem 2 (`submodular_greedy_and_curvature_bound`)**:
1. **Nemhauser–Wolsey–Fisher (1978)**: `(1 - (1 - 1/k)^k) f(S*) ≤ f(S_k)` and `(1 - e⁻¹) f(S*) ≤ f(S_k)`.
2. **Conforti–Cornuéjols (1984)** curvature bound for `c ∈ (0, 1]` and disjoint `S_k, S*`:
   `(1/c)(1 - (1 - c/k)^k) f(S*) ≤ f(S_k)` and `(1/c)(1 - e^{-c}) f(S*) ≤ f(S_k)`.
3. **Exact Modular Optimality**: `f(S*) ≤ f(S_k)` (NO disjointness required!). -/
theorem submodular_greedy_and_curvature_bound {Ω : Type*} [DecidableEq Ω]
    (f : Finset Ω → ℝ) (hf : IsNormMonoSubmod f) {k : ℕ} (hk : 0 < k)
    (Sstar : Finset Ω) (hcard : Sstar.card ≤ k) :
    (∀ (S : ℕ → Finset Ω), S 0 = ∅ → (∀ t, S t ⊆ S (t + 1)) →
      (∀ t < k, ∀ e : Ω, f (insert e (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
      (1 - (1 - 1 / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
      (1 - Real.exp (-1)) * f Sstar ≤ f (S k)) ∧
    (∀ {c : ℝ}, 0 < c → c ≤ 1 →
      (∀ (S : Finset Ω) (e : Ω), e ∉ S → (1 - c) * f {e} ≤ f (insert e S) - f S) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        Disjoint (S k) Sstar →
        (1 / c) * (1 - (1 - c / (k : ℝ)) ^ k) * f Sstar ≤ f (S k) ∧
        (1 / c) * (1 - Real.exp (-c)) * f Sstar ≤ f (S k)) ∧
    ((∀ (S : Finset Ω) (x : Ω), x ∉ S → f (insert x S) - f S = f {x}) →
      ∀ (S : ℕ → Finset Ω) (e : ℕ → Ω), S 0 = ∅ →
        (∀ j, S (j + 1) = insert (e j) (S j)) → (∀ j, e j ∉ S j) →
        (∀ t < k, ∀ x : Ω, f (insert x (S t)) - f (S t) ≤ f (S (t + 1)) - f (S t)) →
        f Sstar ≤ f (S k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hSstar_nn : 0 ≤ f Sstar := by
    rw [← hf.1]; exact hf.2.1 ∅ Sstar (Finset.empty_subset _)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Nemhauser–Wolsey–Fisher (1 - 1/e)
    intro S hS0 hSsub hgreedy
    have hstep : ∀ t < k,
        f Sstar - f (S (t + 1)) ≤ (1 - 1 / (k : ℝ)) * (f Sstar - f (S t)) := by
      intro t ht
      have hgain_nn : 0 ≤ f (S (t + 1)) - f (S t) :=
        sub_nonneg.mpr (hf.2.1 (S t) (S (t + 1)) (hSsub t))
      have hupp : f Sstar - f (S t) ≤ (k : ℝ) * (f (S (t + 1)) - f (S t)) := by
        calc f Sstar - f (S t)
            ≤ f (S t ∪ Sstar) - f (S t) :=
              sub_le_sub_right (hf.2.1 Sstar (S t ∪ Sstar) Finset.subset_union_right) _
          _ ≤ ∑ e ∈ Sstar, (f (insert e (S t)) - f (S t)) :=
              submod_telescope_bound hf (S t) Sstar
          _ ≤ ∑ _e ∈ Sstar, (f (S (t + 1)) - f (S t)) :=
              Finset.sum_le_sum fun e _ => hgreedy t ht e
          _ = (Sstar.card : ℝ) * (f (S (t + 1)) - f (S t)) := by simp; ring
          _ ≤ (k : ℝ) * (f (S (t + 1)) - f (S t)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hgain_nn
      have hdiv := mul_le_mul_of_nonneg_left hupp (div_nonneg zero_le_one hk_pos.le)
      have hsimp : (1 / (k : ℝ)) * ((k : ℝ) * (f (S (t + 1)) - f (S t))) =
          f (S (t + 1)) - f (S t) := by field_simp [hk_pos.ne']
      linarith
    have : ∀ t ≤ k, f Sstar - f (S t) ≤ (1 - 1 / (k : ℝ)) ^ t * f Sstar := by
      intro t ht
      induction t with
      | zero => simp [hS0, hf.1]
      | succ t ih =>
        have hbase := hstep t (Nat.lt_of_succ_le ht)
        have hfac : 0 ≤ 1 - 1 / (k : ℝ) := by
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge1 hk_pos.le
          linarith
        calc f Sstar - f (S (t + 1))
            ≤ (1 - 1 / (k : ℝ)) * (f Sstar - f (S t)) := hbase
          _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ t * f Sstar) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hfac
          _ = (1 - 1 / (k : ℝ)) ^ (t + 1) * f Sstar := by ring
    have hpow := this k le_rfl
    have hexp : (1 - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) := by
      have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
        linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
      have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge1 hk_pos.le
        linarith
      calc (1 - 1 / (k : ℝ)) ^ k
          ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k := pow_le_pow_left₀ hnn h1 k
        _ = Real.exp ((k : ℝ) * (-(1 / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-1) := by congr 1; field_simp [hk_pos.ne']
    exact ⟨by linarith, by nlinarith⟩
  · -- Part 2: Conforti–Cornuéjols curvature
    intro c hc0 hc1 hcurv S e hS0 hSstep he_fresh hgreedy hdisj
    have hstep : ∀ t ≤ k, f Sstar - c * f (S t) ≤ (1 - c / (k : ℝ)) ^ t * f Sstar := by
      intro t ht
      induction t with
      | zero => simp [hS0, hf.1]
      | succ t ih =>
        have ht_lt : t < k := Nat.lt_of_succ_le ht
        have hSt_sub_Sk : S t ⊆ S k := by
          have : ∀ a b, a ≤ b → S a ⊆ S b := fun a b hab => by
            induction hab with
            | refl => exact Finset.Subset.refl _
            | step _ ihab =>
              exact Finset.Subset.trans ihab (by rw [hSstep _]; exact Finset.subset_insert _ _)
          exact this t k (Nat.le_of_lt ht_lt)
        have hdisj_t : Disjoint (S t) Sstar := Disjoint.mono_left hSt_sub_Sk hdisj
        have hlow := submod_curvature_lower hf hc1 hcurv S e hS0 hSstep he_fresh Sstar t hdisj_t
        have hupp : f (Sstar ∪ S t) - f (S t) ≤ (k : ℝ) * (f (S (t + 1)) - f (S t)) := by
          rw [Finset.union_comm]
          calc f (S t ∪ Sstar) - f (S t)
              ≤ ∑ x ∈ Sstar, (f (insert x (S t)) - f (S t)) :=
                submod_telescope_bound hf (S t) Sstar
            _ ≤ ∑ _x ∈ Sstar, (f (S (t + 1)) - f (S t)) :=
                Finset.sum_le_sum fun x _ => hgreedy t ht_lt x
            _ = (Sstar.card : ℝ) * (f (S (t + 1)) - f (S t)) := by simp; ring
            _ ≤ (k : ℝ) * (f (S (t + 1)) - f (S t)) := by
                have hgain_nn : 0 ≤ f (S (t + 1)) - f (S t) := by
                  rw [hSstep t]
                  exact sub_nonneg.mpr (hf.2.1 (S t) (insert (e t) (S t)) (Finset.subset_insert _ _))
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hgain_nn
        have hrec : f Sstar - c * f (S (t + 1)) ≤ (1 - c / (k : ℝ)) * (f Sstar - c * f (S t)) := by
          have hk_rec : (k : ℝ) * (f (S (t + 1)) - f (S t)) ≥ f Sstar - c * f (S t) := by linarith
          have := mul_le_mul_of_nonneg_left hk_rec (div_nonneg hc0.le hk_pos.le)
          have hsimp : (c / (k : ℝ)) * ((k : ℝ) * (f (S (t + 1)) - f (S t))) =
              c * (f (S (t + 1)) - f (S t)) := by field_simp [hk_pos.ne']
          linarith
        have hfac_nn : 0 ≤ 1 - c / (k : ℝ) := by
          have : c / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (le_trans hc1 hk_ge1) hk_pos.le
          linarith
        calc f Sstar - c * f (S (t + 1))
            ≤ (1 - c / (k : ℝ)) * (f Sstar - c * f (S t)) := hrec
          _ ≤ (1 - c / (k : ℝ)) * ((1 - c / (k : ℝ)) ^ t * f Sstar) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hfac_nn
          _ = (1 - c / (k : ℝ)) ^ (t + 1) * f Sstar := by ring
    have hpow := hstep k le_rfl
    have hexp : (1 - c / (k : ℝ)) ^ k ≤ Real.exp (-c) := by
      have h1 : 1 - c / (k : ℝ) ≤ Real.exp (-(c / (k : ℝ))) := by
        linarith [Real.add_one_le_exp (-(c / (k : ℝ)))]
      have hnn : 0 ≤ 1 - c / (k : ℝ) := by
        have : c / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (le_trans hc1 hk_ge1) hk_pos.le
        linarith
      calc (1 - c / (k : ℝ)) ^ k
          ≤ (Real.exp (-(c / (k : ℝ)))) ^ k := pow_le_pow_left₀ hnn h1 k
        _ = Real.exp ((k : ℝ) * (-(c / (k : ℝ)))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-c) := by congr 1; field_simp [hk_pos.ne']
    have h1 : (1 - (1 - c / (k : ℝ)) ^ k) * f Sstar ≤ c * f (S k) := by linarith
    have h2 : (1 - Real.exp (-c)) * f Sstar ≤ c * f (S k) := by nlinarith
    constructor
    · rw [show (1 / c) * (1 - (1 - c / (k : ℝ)) ^ k) * f Sstar =
          ((1 - (1 - c / (k : ℝ)) ^ k) * f Sstar) / c by ring]
      exact (div_le_iff₀ hc0).mpr (by linarith)
    · rw [show (1 / c) * (1 - Real.exp (-c)) * f Sstar =
          ((1 - Real.exp (-c)) * f Sstar) / c by ring]
      exact (div_le_iff₀ hc0).mpr (by linarith)
  · -- Part 3: Exact modular optimality (no disjointness needed!)
    intro hmod S e hS0 hSstep he_fresh hgreedy
    have hf_sum : ∀ A : Finset Ω, f A = ∑ x ∈ A, f {x} := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [hf.1]
      | @insert x A hx ih =>
        have := hmod A x hx
        rw [Finset.sum_insert hx]; linarith
    have hS_card : ∀ t, (S t).card = t := by
      intro t
      induction t with
      | zero => simp [hS0]
      | succ t ih => rw [hSstep t, Finset.card_insert_of_notMem (he_fresh t), ih]
    have hS_mem : ∀ t x, x ∈ S t ↔ ∃ j < t, x = e j := by
      intro t
      induction t with
      | zero => intro x; simp [hS0]
      | succ t ih =>
        intro x
        rw [hSstep t, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨t, Nat.lt_succ_self t, rfl⟩
          · exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self t), rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨j, hlt, rfl⟩
    have hstep_val : ∀ t, f (S (t + 1)) - f (S t) = f {e t} := by
      intro t; rw [hSstep t]; exact hmod (S t) (e t) (he_fresh t)
    have hmono_e : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < k → f {e j₂} ≤ f {e j₁} := by
      intro j₁ j₂ hle hlt
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact le_rfl
      · have hnot : e j₂ ∉ S j₁ := by
          intro hmem
          obtain ⟨j, hj, heq⟩ := (hS_mem j₁ (e j₂)).mp hmem
          have : e j₂ ∉ S j₂ := he_fresh j₂
          apply this
          rw [heq]
          exact (hS_mem j₂ (e j)).mpr ⟨j, Nat.lt_trans hj hlt', rfl⟩
        have hg := hgreedy j₁ (Nat.lt_trans hlt' hlt) (e j₂)
        rw [hmod (S j₁) (e j₂) hnot, hstep_val j₁] at hg
        exact hg
    let m : ℝ := f {e (k - 1)}
    have hge_m : ∀ x ∈ S k, m ≤ f {x} := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := (hS_mem k x).mp hx
      exact hmono_e j (k - 1) (by omega) (by omega)
    have hle_m : ∀ x, x ∉ S k → f {x} ≤ m := by
      intro x hx
      have hnot : x ∉ S (k - 1) := by
        intro hmem
        apply hx
        obtain ⟨j, hj, rfl⟩ := (hS_mem (k - 1) x).mp hmem
        exact (hS_mem k (e j)).mpr ⟨j, by omega, rfl⟩
      have hg := hgreedy (k - 1) (by omega) x
      rw [hmod (S (k - 1)) x hnot, hstep_val (k - 1)] at hg
      exact hg
    have hcard_diff : (Sstar \ S k).card ≤ (S k \ Sstar).card := by
      have h1 := Finset.card_sdiff_add_card_inter Sstar (S k)
      have h2 := Finset.card_sdiff_add_card_inter (S k) Sstar
      rw [Finset.inter_comm] at h2
      have h3 := hS_card k
      omega
    have hm_nn : 0 ≤ m := by rw [← hf.1]; exact hf.2.1 ∅ {e (k - 1)} (Finset.empty_subset _)
    have hdiff_le : ∑ x ∈ Sstar \ S k, f {x} ≤ ∑ x ∈ S k \ Sstar, f {x} := by
      calc ∑ x ∈ Sstar \ S k, f {x}
          ≤ ∑ _x ∈ Sstar \ S k, m :=
            Finset.sum_le_sum fun x hx => hle_m x (Finset.mem_sdiff.mp hx).2
        _ = ((Sstar \ S k).card : ℝ) * m := by simp
        _ ≤ ((S k \ Sstar).card : ℝ) * m :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) hm_nn
        _ = ∑ _x ∈ S k \ Sstar, m := by simp
        _ ≤ ∑ x ∈ S k \ Sstar, f {x} :=
            Finset.sum_le_sum fun x hx => hge_m x (Finset.mem_sdiff.mp hx).1
    have hsp1 := Finset.sum_sdiff (s₁ := Sstar ∩ S k) (s₂ := Sstar) Finset.inter_subset_left
      (f := fun x => f {x})
    have hsp2 := Finset.sum_sdiff (s₁ := Sstar ∩ S k) (s₂ := S k) Finset.inter_subset_right
      (f := fun x => f {x})
    rw [show Sstar \ (Sstar ∩ S k) = Sstar \ S k by ext x; simp] at hsp1
    rw [show S k \ (Sstar ∩ S k) = S k \ Sstar by ext x; simp [and_comm]] at hsp2
    rw [hf_sum Sstar, hf_sum (S k)]
    linarith

/-! ### Section 3: Adversarial `ℓ_p`–`ℓ_q` Dual-Norm & Regularization Equivalence -/

/-- `ℓ_1` norm on `Fin n → ℝ`. -/
def l1Norm {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ j : Fin n, |w j|

/-- `ℓ_2` norm on `Fin n → ℝ`. -/
noncomputable def l2Norm {n : ℕ} (w : Fin n → ℝ) : ℝ := Real.sqrt (∑ j : Fin n, (w j) ^ 2)

/-- `ℓ_∞` norm on `Fin n → ℝ` (`0` when `n = 0`). -/
noncomputable def linfNorm {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun j => |w j|)
  else 0

lemma l1Norm_smul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : l1Norm (c • w) = |c| * l1Norm w := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

lemma l2Norm_smul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : l2Norm (c • w) = |c| * l2Norm w := by
  simp only [l2Norm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma linfNorm_smul {n : ℕ} (c : ℝ) (w : Fin n → ℝ) : linfNorm (c • w) = |c| * linfNorm w := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [linfNorm, dif_pos h, Pi.smul_apply, smul_eq_mul, abs_mul]
    apply le_antisymm
    · refine Finset.sup'_le h _ fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k => |w k|) (Finset.mem_univ j))
        (abs_nonneg c)
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' h (fun k : Fin n => |w k|)
      rw [hj₀]
      exact Finset.le_sup' (fun k => |c| * |w k|) (Finset.mem_univ j₀)
  · simp [linfNorm, dif_neg h]

lemma linfNorm_le_iff {n : ℕ} (w : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    linfNorm w ≤ ε ↔ ∀ j : Fin n, |w j| ≤ ε := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [linfNorm, dif_pos h, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  · simp only [linfNorm, dif_neg h, hε, true_iff]
    intro j; exact False.elim (h ⟨j, Finset.mem_univ j⟩)

/-- **Main Theorem 3 (`adversarial_lp_lq_duality`)**:
1. Exact dual-norm upper bounds AND attainment for `(ℓ_∞, ℓ_1)`, `(ℓ_2, ℓ_2)`, and `(ℓ_1, ℓ_∞)`.
2. Exact `IsGreatest` equivalence between worst-case adversarial loss and regularized margin loss
   `ℓ(y (wᵀ x + b) - ε ‖w‖_q)` for ANY antitone loss `ℓ : ℝ → ℝ` and ANY label `y ∈ {-1, 1}`! -/
theorem adversarial_lp_lq_duality :
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, linfNorm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l1Norm w) ∧
      (∃ δ : Fin n → ℝ, linfNorm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l1Norm w)) ∧
    (∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l2Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l2Norm w) ∧
      (∃ δ : Fin n → ℝ, l2Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l2Norm w)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l1Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * linfNorm w) ∧
      (∃ δ : Fin n → ℝ, l1Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * linfNorm w)) ∧
    (∀ {n : ℕ} (ℓ : ℝ → ℝ), Antitone ℓ → ∀ (w x : Fin n → ℝ) (b y ε : ℝ),
      (y = 1 ∨ y = -1) → 0 ≤ ε →
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | linfNorm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l1Norm w)) ∧
      IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
          {δ | l2Norm δ ≤ ε})
        (ℓ (y * (∑ j, w j * x j + b) - ε * l2Norm w)) ∧
      (0 < n →
        IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
            {δ | l1Norm δ ≤ ε})
          (ℓ (y * (∑ j, w j * x j + b) - ε * linfNorm w)))) := by
  have h1 : ∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, linfNorm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l1Norm w) ∧
      (∃ δ : Fin n → ℝ, linfNorm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l1Norm w) := by
    intro n w ε hε
    refine ⟨fun δ hδ => ?_, ?_⟩
    · have hbd := (linfNorm_le_iff δ hε).mp hδ
      calc ∑ j, w j * δ j ≤ ∑ j, |w j * δ j| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ = ∑ j, |w j| * |δ j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j, |w j| * ε :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbd j) (abs_nonneg _)
        _ = ε * l1Norm w := by rw [← Finset.sum_mul, mul_comm]; rfl
    · refine ⟨fun j => if 0 ≤ w j then ε else -ε, ?_, ?_⟩
      · rw [linfNorm_le_iff _ hε]
        intro j; split_ifs <;> simp [abs_of_nonneg hε]
      · calc ∑ j, w j * (if 0 ≤ w j then ε else -ε)
            = ∑ j, ε * |w j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : 0 ≤ w j
              · simp [hj, abs_of_nonneg hj, mul_comm]
              · push_neg at hj; simp [not_le.mpr hj, abs_of_neg hj]; ring
          _ = ε * l1Norm w := by rw [← Finset.mul_sum]; rfl
  have h2 : ∀ {n : ℕ} (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l2Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * l2Norm w) ∧
      (∃ δ : Fin n → ℝ, l2Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * l2Norm w) := by
    intro n w ε hε
    refine ⟨fun δ hδ => ?_, ?_⟩
    · have hcs : (∑ j, w j * δ j) ^ 2 ≤ (∑ j, (w j) ^ 2) * (∑ j, (δ j) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w δ
      have hsq : ∑ j, w j * δ j ≤ l2Norm w * l2Norm δ := by
        rw [l2Norm, l2Norm, ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hcs
      calc ∑ j, w j * δ j ≤ l2Norm w * l2Norm δ := hsq
        _ ≤ l2Norm w * ε := mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)
        _ = ε * l2Norm w := mul_comm _ _
    · by_cases hw0 : l2Norm w = 0
      · have hsq0 : ∑ j : Fin n, (w j) ^ 2 = 0 := by
          have := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j))
          rw [show Real.sqrt (∑ j, (w j) ^ 2) = l2Norm w from rfl, hw0] at this; linarith
        have hwz : ∀ j, w j = 0 := fun j => by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (w k))).mp hsq0
            j (Finset.mem_univ j)
          exact sq_eq_zero_iff.mp this
        exact ⟨0, by simp [l2Norm, hε], by simp [hwz, hw0]⟩
      · have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
        refine ⟨(ε / l2Norm w) • w, ?_, ?_⟩
        · rw [l2Norm_smul, abs_of_nonneg (div_nonneg hε hw_pos.le),
            div_mul_cancel₀ _ hw_pos.ne']
        · simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j, w j * (ε / l2Norm w * w j)
              = (ε / l2Norm w) * ∑ j, (w j) ^ 2 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            _ = (ε / l2Norm w) * (l2Norm w) ^ 2 := by
                rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
            _ = ε * l2Norm w := by field_simp [hw_pos.ne']
  have h3 : ∀ {n : ℕ}, 0 < n → ∀ (w : Fin n → ℝ) {ε : ℝ}, 0 ≤ ε →
      (∀ δ : Fin n → ℝ, l1Norm δ ≤ ε → ∑ j, w j * δ j ≤ ε * linfNorm w) ∧
      (∃ δ : Fin n → ℝ, l1Norm δ ≤ ε ∧ ∑ j, w j * δ j = ε * linfNorm w) := by
    intro n hn w ε hε
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    refine ⟨fun δ hδ => ?_, ?_⟩
    · calc ∑ j, w j * δ j ≤ ∑ j, |w j * δ j| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ = ∑ j, |w j| * |δ j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j, linfNorm w * |δ j| := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right
              (by simp only [linfNorm, dif_pos hne]; exact Finset.le_sup' (fun k => |w k|) (Finset.mem_univ j))
              (abs_nonneg _)
        _ = linfNorm w * l1Norm δ := by rw [← Finset.mul_sum]; rfl
        _ ≤ linfNorm w * ε :=
            mul_le_mul_of_nonneg_left hδ (by
              simp only [linfNorm, dif_pos hne]
              exact le_trans (abs_nonneg (w ⟨0, hn⟩))
                (Finset.le_sup' (fun k => |w k|) (Finset.mem_univ ⟨0, hn⟩)))
        _ = ε * linfNorm w := mul_comm _ _
    · obtain ⟨jstar, _, hjstar⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin n => |w k|)
      let sgn : ℝ := if 0 ≤ w jstar then ε else -ε
      refine ⟨Pi.single jstar sgn, ?_, ?_⟩
      · have hsgn_abs : |sgn| = ε := by dsimp [sgn]; split_ifs <;> simp [abs_of_nonneg hε]
        rw [l1Norm]
        calc ∑ j : Fin n, |Pi.single jstar sgn j|
            = ∑ j : Fin n, if j = jstar then |sgn| else 0 :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = jstar
                · subst hj; simp
                · simp [hj]
          _ = |sgn| := by simp
          _ = ε := hsgn_abs
      · have hval : w jstar * sgn = ε * |w jstar| := by
          dsimp [sgn]
          by_cases hj : 0 ≤ w jstar
          · simp [hj, abs_of_nonneg hj, mul_comm]
          · push_neg at hj; simp [not_le.mpr hj, abs_of_neg hj]; ring
        calc ∑ j : Fin n, w j * Pi.single jstar sgn j
            = ∑ j : Fin n, if j = jstar then w jstar * sgn else 0 :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : j = jstar
                · subst hj; simp
                · simp [hj]
          _ = w jstar * sgn := by simp
          _ = ε * |w jstar| := hval
          _ = ε * linfNorm w := by simp only [linfNorm, dif_pos hne, hjstar]
  have hgen : ∀ {n : ℕ} (ℓ : ℝ → ℝ), Antitone ℓ → ∀ (w x : Fin n → ℝ) (b y ε : ℝ),
      (y = 1 ∨ y = -1) → 0 ≤ ε →
      ∀ (pNorm dNorm : (Fin n → ℝ) → ℝ),
        (∀ δ, pNorm (-δ) = pNorm δ) →
        (∀ u, dNorm ((-y) • u) = dNorm u) →
        (∀ u, (∀ δ, pNorm δ ≤ ε → ∑ j, u j * δ j ≤ ε * dNorm u) ∧
              (∃ δ, pNorm δ ≤ ε ∧ ∑ j, u j * δ j = ε * dNorm u)) →
        IsGreatest ((fun δ : Fin n → ℝ => ℓ (y * (∑ j, w j * (x j + δ j) + b))) ''
            {δ | pNorm δ ≤ ε})
          (ℓ (y * (∑ j, w j * x j + b) - ε * dNorm w)) := by
    intro n ℓ hℓ w x b y ε hy _ pNorm dNorm hpsymm hdsymm hdual
    have hsplit : ∀ δ : Fin n → ℝ,
        y * (∑ j, w j * (x j + δ j) + b) =
        y * (∑ j, w j * x j + b) - ∑ j, ((-y) • w) j * δ j := by
      intro δ
      have : ∑ j, w j * (x j + δ j) = ∑ j, w j * x j + ∑ j, w j * δ j := by
        simp only [mul_add, Finset.sum_add_distrib]
      rw [this]
      have h2 : ∑ j, ((-y) • w) j * δ j = -y * ∑ j, w j * δ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h2]; ring
    obtain ⟨hup, δstar, hδp, hδeq⟩ := hdual ((-y) • w)
    constructor
    · refine ⟨δstar, hδp, ?_⟩
      dsimp only
      rw [hsplit δstar, hδeq, hdsymm w]
    · rintro _ ⟨δ, hδ, rfl⟩
      dsimp only
      rw [hsplit δ]
      refine hℓ ?_
      have := hup δ hδ
      rw [hdsymm w] at this
      linarith
  refine ⟨@h1, @h2, @h3, ?_⟩
  intro n ℓ hℓ w x b y ε hy hε
  have hyabs : |-y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact hgen ℓ hℓ w x b y ε hy hε linfNorm l1Norm
      (fun δ => by rw [show -δ = (-1 : ℝ) • δ by ext j; simp, linfNorm_smul]; norm_num)
      (fun u => by rw [l1Norm_smul, hyabs, one_mul])
      (fun u => h1 u hε)
  · exact hgen ℓ hℓ w x b y ε hy hε l2Norm l2Norm
      (fun δ => by rw [show -δ = (-1 : ℝ) • δ by ext j; simp, l2Norm_smul]; norm_num)
      (fun u => by rw [l2Norm_smul, hyabs, one_mul])
      (fun u => h2 u hε)
  · intro hn
    exact hgen ℓ hℓ w x b y ε hy hε l1Norm linfNorm
      (fun δ => by rw [show -δ = (-1 : ℝ) • δ by ext j; simp, l1Norm_smul]; norm_num)
      (fun u => by rw [linfNorm_smul, hyabs, one_mul])
      (fun u => h3 hn u hε)

/-! ### Section 4: Concrete Witnesses -/

/-- **Witness (`duality_submodular_adv_o50_witness`)**:
1. Matching Pennies `![![1, -1], ![-1, 1]]`: exact saddle point `(![1/2, 1/2], ![1/2, 1/2], 0)`
   and uniqueness of game value `v* = 0`.
2. Sharp `k = 2` submodular set-cover witness on `Ω = Fin 3, U = Fin 4`:
   `f({0, 1}) = 3/4 = (1 - (1 - 1/2)^2) * f({1, 2})` with `f({1, 2}) = 1`.
3. `d`-dim (`d ≥ 1`) `ℓ_∞` vs. `ℓ_2` vs. `ℓ_1` adversarial penalty gap at `w = 1`:
   `l1Norm = d`, `l2Norm = √d`, `linfNorm = 1`, `l1Norm = √d * l2Norm`, strict for `d ≥ 2`. -/
theorem duality_submodular_adv_o50_witness :
    (let A : Fin 2 → Fin 2 → ℝ := ![![1, -1], ![-1, 1]]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     inSimplex p ∧
     (∀ i : Fin 2, (0 : ℝ) ≤ ∑ j : Fin 2, A i j * p j) ∧
     (∀ j : Fin 2, ∑ i : Fin 2, p i * A i j ≤ 0) ∧
     (∀ (x' y' : Fin 2 → ℝ) (v' : ℝ), inSimplex x' → inSimplex y' →
       (∀ i, v' ≤ ∑ j, A i j * x' j) → (∀ j, ∑ i, y' i * A i j ≤ v') → v' = 0)) ∧
    (let cov : Fin 3 → Finset (Fin 4) := ![{0, 2}, {0, 1}, {2, 3}]
     let f : Finset (Fin 3) → ℝ := fun S => ((S.biUnion cov).card : ℝ) / 4
     IsNormMonoSubmod f ∧
     f ({0, 1} : Finset (Fin 3)) = 3 / 4 ∧
     f ({1, 2} : Finset (Fin 3)) = 1 ∧
     f ({0, 1} : Finset (Fin 3)) = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * f ({1, 2} : Finset (Fin 3))) ∧
    (∀ d : ℕ, 0 < d →
      let w : Fin d → ℝ := fun _ => 1
      l1Norm w = (d : ℝ) ∧ l2Norm w = Real.sqrt (d : ℝ) ∧ linfNorm w = 1 ∧
      l1Norm w = Real.sqrt (d : ℝ) * l2Norm w ∧
      (2 ≤ d → l2Norm w < l1Norm w)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Matching Pennies
    intro A p
    have hp : inSimplex p := by
      refine ⟨fun i => by fin_cases i <;> norm_num [p], ?_⟩
      simp [p, Fin.sum_univ_two]; norm_num
    have hrow : ∀ i : Fin 2, (0 : ℝ) ≤ ∑ j : Fin 2, A i j * p j := by
      intro i; fin_cases i <;> simp [A, p, Fin.sum_univ_two] <;> norm_num
    have hcol : ∀ j : Fin 2, ∑ i : Fin 2, p i * A i j ≤ 0 := by
      intro j; fin_cases j <;> simp [A, p, Fin.sum_univ_two] <;> norm_num
    refine ⟨hp, hrow, hcol, ?_⟩
    intro x' y' v' hx' hy' hx'ge hy'le
    have h1 : v' ≤ 0 := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hx'ge i) (hp.1 i)
      simp only [Fin.sum_univ_two, A, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at hsum
      linarith
    have h2 : 0 ≤ v' := by
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_right (hy'le j) (hp.1 j)
      simp only [Fin.sum_univ_two, A, p, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at hsum
      linarith
    linarith
  · -- Sharp k = 2 submodular set-cover witness
    intro cov f
    have hsub : IsNormMonoSubmod f := by
      refine ⟨by simp [f], ?_, ?_⟩
      · intro S T hST
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact_mod_cast Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left cov hST)
      · intro S T e hST _
        have hdiff : ∀ U : Finset (Fin 3),
            ((insert e U).biUnion cov).card - (U.biUnion cov).card = (cov e \ U.biUnion cov).card := by
          intro U
          rw [Finset.biUnion_insert, Finset.union_comm]
          have h := Finset.card_union_add_card_inter (U.biUnion cov) (cov e)
          have h2 := Finset.card_sdiff_add_card_inter (cov e) (U.biUnion cov)
          rw [Finset.inter_comm] at h2
          omega
        have hcast : ∀ U : Finset (Fin 3),
            f (insert e U) - f U = ((cov e \ U.biUnion cov).card : ℝ) / 4 := by
          intro U
          simp only [f]
          have hle : (U.biUnion cov).card ≤ ((insert e U).biUnion cov).card :=
            Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left cov
              (Finset.subset_insert e U))
          have hd := hdiff U
          have hnat : ((insert e U).biUnion cov).card =
              (U.biUnion cov).card + (cov e \ U.biUnion cov).card := by omega
          have hdR : (((insert e U).biUnion cov).card : ℝ) =
              ((U.biUnion cov).card : ℝ) + ((cov e \ U.biUnion cov).card : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [hcast T, hcast S]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact_mod_cast Finset.card_le_card
          (Finset.sdiff_subset_sdiff (Finset.Subset.refl (cov e))
            (Finset.biUnion_subset_biUnion_of_subset_left cov hST))
    have hf01 : f ({0, 1} : Finset (Fin 3)) = 3 / 4 := by
      have : ({0, 1} : Finset (Fin 3)).biUnion cov = {0, 1, 2} := by
        ext x; fin_cases x <;> simp [cov]
      simp [f, this]
    have hf12 : f ({1, 2} : Finset (Fin 3)) = 1 := by
      have : ({1, 2} : Finset (Fin 3)).biUnion cov = {0, 1, 2, 3} := by
        ext x; fin_cases x <;> simp [cov]
      simp [f, this]
    exact ⟨hsub, hf01, hf12, by rw [hf01, hf12]; norm_num⟩
  · -- d-dim adversarial penalty gap
    intro d hd w
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hl1 : l1Norm w = (d : ℝ) := by simp [l1Norm, w]
    have hl2 : l2Norm w = Real.sqrt (d : ℝ) := by simp [l2Norm, w]
    have hli : linfNorm w = 1 := by simp [linfNorm, dif_pos hne, w]
    refine ⟨hl1, hl2, hli, ?_, ?_⟩
    · rw [hl1, hl2, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    · intro hd2
      rw [hl1, hl2]
      have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
      have hsq : Real.sqrt (d : ℝ) < (d : ℝ) := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg d), Real.sqrt_nonneg (d : ℝ)]
      exact hsq

end TheoryLab.NNSubRiemannian.O50
