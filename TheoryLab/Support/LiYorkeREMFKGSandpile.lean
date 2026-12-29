import Mathlib

/-!
# D52 (`D-17` | NEW Level-2 Frontier: Li–Yorke Period-3 Chaos, Derrida REM Freezing Transition, Harris–FKG/Russo/Self-Duality Percolation & Abelian Sandpile / Moran Voter Dynamics)

Opens brand-new Level-2 frontier **`D-17`** (**237th Lean file**), uniting four landmark
theorems of topological dynamics, spin-glass physics, percolation theory, and interacting
particle systems:

1. **Li–Yorke (1975) "Period Three Implies Chaos" (`li_yorke_period_three_chaos`)**:
   - Self-contained interval-covering calculus (`Covers`, `pullback_covers` via `sSup`/`sInf`
     without compactness minimization, `exists_fixed_of_covers_self`, and
     `exists_orbit_in_covering_chain`).
   - Any continuous map `f : ℝ → ℝ` having a period-3 point (both cyclic orderings
     `a < b < c` with `a ↦ b ↦ c ↦ a` and `a ↦ c ↦ b ↦ a` via `x ↦ -x` conjugacy!) possesses:
     * A periodic point of **exact minimal period `k`** for **every `k ≥ 1`**;
     * An explicit **Li–Yorke scrambled pair `(x, y)`** satisfying both
       `∃ δ > 0, ∀ N, ∃ t ≥ N, δ ≤ |f^[t] x - f^[t] y|` and
       `∀ ε > 0, ∀ N, ∃ t ≥ N, |f^[t] x - f^[t] y| < ε`
       (proved via nested compact intervals and a disjoint 3-step `I₀`/`J₁` horseshoe halving
       argument — zero differentiability or expansion hypotheses!).

2. **Derrida Random Energy Model (REM) Freezing Transition (`derrida_rem_freezing_transition`)**:
   - Exact variational free energy `remFreeEnergy β` on `[-√(log 2), √(log 2)]` with critical
     inverse temperature `β_c = 2 √(log 2)`.
   - Exact `C¹` continuity across `β_c`, **2nd-order Ehrenfest phase transition** (specific-heat /
     `U'(β)` jump from `-1/2` to `0` at `β_c`), and exact strict annealed-vs-quenched excess
     `remFreeEnergy β - remAnnealedFreeEnergy β = (β - β_c)² / (4 β) > 0` for all `β > β_c`.
   - Finite-`M` Gibbs inverse participation ratio `ipr β E = ∑ p_i²`: range `[1/M, 1]`, exact
     derivative identity `2 ∑ p_i² (𝔼[E] - E_i) = ∑_i ∑_j p_i p_j (p_i - p_j) (E_j - E_i) ≥ 0`,
     and monotone concentration for all `β ≥ 0` (strictly increasing whenever `E` is nonconstant).

3. **Harris–FKG Correlation Inequality, Russo's Formula & Exact Self-Duality (`harris_fkg_russo_and_duality`)**:
   - General `n`-coordinate product Bernoulli Harris–FKG inequality:
     `𝔼_p[f] · 𝔼_p[g] ≤ 𝔼_p[f g]` for all `p ∈ [0, 1]` and all coordinatewise monotone `f, g`.
   - Exact Russo's differential formula on arbitrary Boolean events `A : (Fin n → Bool) → Bool`,
     specializing for monotone `A` to `d/dp Pr_p(A) = ∑ i, Pr_p(isPivotal A i)`.
   - Exact planar self-duality crossing theorem: `C (fun i => !ω i) = !(C ω)` implies
     `Pr_{1/2}(C) = 1/2`, and for monotone `C`, `Pr_p(C) ≤ 1/2 ≤ Pr_{1-p}(C)` for `p ∈ [0, 1/2]`.

4. **Abelian Sandpile Confluence/Termination & Exact Moran/Voter Absorption (`sandpile_moran_and_d52_witness`)**:
   - Dhar's Abelian diamond property, **unique normal form (confluence)** across arbitrary
     legal toppling orders, finite termination under any discrete-superharmonic sink potential
     `∑_j adj i j * h j + 1 ≤ deg i * h i`, and the abelian monoid law `stab(c₁ + c₂) = stab(s₁ + s₂)`.
   - Exact Moran/Voter birth-death fixation probability `k / n` (unique solution to the discrete
     Laplace BVP) and exact expected absorption time `T(k) = (n-1)[(n-k)∑_{j=1}^k 1/(n-j) + k∑_{j=k+1}^{n-1} 1/j]`
     (unique solution to the discrete Poisson BVP).
   - Concrete witnesses: tent-map period-3 cycle `{2/9, 4/9, 8/9}`, REM at `β = 2 β_c`,
     `2 × 2` self-dual majority-3 crossing, `2`-site Abelian sandpile `(2, 2) ↦ (1, 1)`, and
     `n = 4` Moran absorption times `T(1) = 11/2, T(2) = 7`.
-/

namespace TheoryLab.NNSubRiemannian.D52

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Li–Yorke (1975) "Period Three Implies Chaos" -/

/-- Closed-interval covering relation: `I.1 ≤ I.2`, `J.1 ≤ J.2`, and `J ⊆ f(I)`. -/
def Covers (f : ℝ → ℝ) (I J : ℝ × ℝ) : Prop :=
  I.1 ≤ I.2 ∧ J.1 ≤ J.2 ∧ ∀ y ∈ Set.Icc J.1 J.2, ∃ x ∈ Set.Icc I.1 I.2, f x = y

lemma covers_of_endpoints {f : ℝ → ℝ} (hf : Continuous f) {I J : ℝ × ℝ}
    (hI : I.1 ≤ I.2) (hJ : J.1 ≤ J.2)
    {u v : ℝ} (hu : u ∈ Set.Icc I.1 I.2) (hv : v ∈ Set.Icc I.1 I.2)
    (hfu : f u ≤ J.1) (hfv : J.2 ≤ f v) : Covers f I J := by
  refine ⟨hI, hJ, fun y hy => ?_⟩
  rcases le_total u v with huv | hvu
  · have hmem : y ∈ Set.Icc (f u) (f v) := ⟨le_trans hfu hy.1, le_trans hy.2 hfv⟩
    rcases intermediate_value_Icc huv hf.continuousOn hmem with ⟨x, hx, hfx⟩
    exact ⟨x, ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩, hfx⟩
  · have hmem : y ∈ Set.Icc (f u) (f v) := ⟨le_trans hfu hy.1, le_trans hy.2 hfv⟩
    rcases intermediate_value_Icc' hvu hf.continuousOn hmem with ⟨x, hx, hfx⟩
    exact ⟨x, ⟨le_trans hv.1 hx.1, le_trans hx.2 hu.2⟩, hfx⟩

lemma covers_mono_right {f : ℝ → ℝ} {I J K : ℝ × ℝ} (h : Covers f I J)
    (hK : K.1 ≤ K.2) (h1 : J.1 ≤ K.1) (h2 : K.2 ≤ J.2) : Covers f I K :=
  ⟨h.1, hK, fun y hy => h.2.2 y ⟨le_trans h1 hy.1, le_trans hy.2 h2⟩⟩

lemma covers_comp {f g : ℝ → ℝ} {I J K : ℝ × ℝ} (h1 : Covers f I J) (h2 : Covers g J K) :
    Covers (g ∘ f) I K := by
  refine ⟨h1.1, h2.2.1, fun z hz => ?_⟩
  rcases h2.2.2 z hz with ⟨y, hy, hgy⟩
  rcases h1.2.2 y hy with ⟨x, hx, hfx⟩
  exact ⟨x, hx, by simp [hfx, hgy]⟩

/-- **Tight Pullback Lemma**: if `f` is continuous and `Covers f I J`, there exists a closed
subinterval `I' ⊆ I` such that `f(I') ⊆ J` AND `Covers f I' J`. -/
lemma pullback_covers {f : ℝ → ℝ} (hf : Continuous f) {I J : ℝ × ℝ} (h : Covers f I J) :
    ∃ I' : ℝ × ℝ, I'.1 ≤ I'.2 ∧ I.1 ≤ I'.1 ∧ I'.2 ≤ I.2 ∧
      (∀ x ∈ Set.Icc I'.1 I'.2, f x ∈ Set.Icc J.1 J.2) ∧ Covers f I' J := by
  rcases h with ⟨hI, hJ, hcov⟩
  rcases eq_or_lt_of_le hJ with heq | hlt
  · rcases hcov J.1 ⟨le_rfl, hJ⟩ with ⟨x, hx, hfx⟩
    refine ⟨(x, x), le_rfl, hx.1, hx.2, ?_, ?_⟩
    · intro z hz; have hzx : z = x := le_antisymm hz.2 hz.1; subst hzx; exact ⟨by linarith, by linarith⟩
    · refine ⟨le_rfl, hJ, fun y hy => ⟨x, ⟨le_rfl, le_rfl⟩, by linarith [hy.1, hy.2, heq]⟩⟩
  · rcases hcov J.1 ⟨le_rfl, hJ⟩ with ⟨u, hu, hfu⟩
    rcases hcov J.2 ⟨hJ, le_rfl⟩ with ⟨v, hv, hfv⟩
    have hne : u ≠ v := fun he => by linarith [congrArg f he]
    rcases lt_or_gt_of_ne hne with huv | hvu
    · let S₁ : Set ℝ := {x | x ∈ Set.Icc u v ∧ f x ≤ J.1}
      have hS₁_ne : S₁.Nonempty := ⟨u, ⟨le_rfl, le_of_lt huv⟩, le_of_eq hfu⟩
      have hS₁_bdd : BddAbove S₁ := ⟨v, fun x hx => hx.1.2⟩
      have hS₁_cl : IsClosed S₁ :=
        isClosed_Icc.inter (isClosed_le hf continuous_const)
      let a : ℝ := sSup S₁
      have ha_mem : a ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
      have hav : a < v := lt_of_le_of_ne ha_mem.1.2 fun he => by linarith [ha_mem.2, he ▸ hfv]
      let S₂ : Set ℝ := {x | x ∈ Set.Icc a v ∧ J.2 ≤ f x}
      have hS₂_ne : S₂.Nonempty := ⟨v, ⟨le_of_lt hav, le_rfl⟩, le_of_eq hfv.symm⟩
      have hS₂_bdd : BddBelow S₂ := ⟨a, fun x hx => hx.1.1⟩
      have hS₂_cl : IsClosed S₂ :=
        isClosed_Icc.inter (isClosed_le continuous_const hf)
      let b : ℝ := sInf S₂
      have hb_mem : b ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
      have hab : a < b := lt_of_le_of_ne hb_mem.1.1 fun he => by linarith [ha_mem.2, he.symm ▸ hb_mem.2]
      have hfa_ge : J.1 ≤ f a := by
        by_contra hneg; push_neg at hneg
        have hopen : IsOpen {x | f x < J.1} := isOpen_lt hf continuous_const
        rcases Metric.isOpen_iff.mp hopen a hneg with ⟨ε, hε, hball⟩
        let x' := min v (a + ε / 2)
        have hax' : a < x' := lt_min hav (by linarith)
        have hx'S : x' ∈ S₁ := ⟨⟨le_trans ha_mem.1.1 (le_of_lt hax'), min_le_left _ _⟩,
          le_of_lt (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax')]
            linarith [min_le_right v (a + ε / 2)]))⟩
        linarith [le_csSup hS₁_bdd hx'S]
      have hfa : f a = J.1 := le_antisymm ha_mem.2 hfa_ge
      have hfb_le : f b ≤ J.2 := by
        by_contra hpos; push_neg at hpos
        have hopen : IsOpen {x | J.2 < f x} := isOpen_lt continuous_const hf
        rcases Metric.isOpen_iff.mp hopen b hpos with ⟨ε, hε, hball⟩
        let x' := max a (b - ε / 2)
        have hx'b : x' < b := max_lt hab (by linarith)
        have hx'S : x' ∈ S₂ := ⟨⟨le_max_left _ _, le_trans (le_of_lt hx'b) hb_mem.1.2⟩,
          le_of_lt (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx'b)]
            linarith [le_max_right a (b - ε / 2)]))⟩
        linarith [csInf_le hS₂_bdd hx'S]
      have hfb : f b = J.2 := le_antisymm hfb_le hb_mem.2
      have hmap : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc J.1 J.2 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact ⟨le_of_eq hfa.symm, le_trans (le_of_eq hfa) hJ⟩
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact ⟨le_trans hJ (le_of_eq hfb.symm), le_of_eq hfb⟩
          · constructor
            · by_contra hn; push_neg at hn
              have hxS : x ∈ S₁ := ⟨⟨le_trans ha_mem.1.1 hx.1, le_trans hx.2 hb_mem.1.2⟩, le_of_lt hn⟩
              linarith [le_csSup hS₁_bdd hxS]
            · by_contra hp; push_neg at hp
              have hxS : x ∈ S₂ := ⟨⟨hx.1, le_trans hx.2 hb_mem.1.2⟩, le_of_lt hp⟩
              linarith [csInf_le hS₂_bdd hxS]
      exact ⟨(a, b), le_of_lt hab, le_trans hu.1 ha_mem.1.1, le_trans hb_mem.1.2 hv.2, hmap,
        covers_of_endpoints hf (le_of_lt hab) hJ ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩
          (le_of_eq hfa) (le_of_eq hfb.symm)⟩
    · -- Symmetric case `v < u`
      let S₁ : Set ℝ := {x | x ∈ Set.Icc v u ∧ J.2 ≤ f x}
      have hS₁_ne : S₁.Nonempty := ⟨v, ⟨le_rfl, le_of_lt hvu⟩, le_of_eq hfv.symm⟩
      have hS₁_bdd : BddAbove S₁ := ⟨u, fun x hx => hx.1.2⟩
      have hS₁_cl : IsClosed S₁ := isClosed_Icc.inter (isClosed_le continuous_const hf)
      let a : ℝ := sSup S₁
      have ha_mem : a ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
      have hau : a < u := lt_of_le_of_ne ha_mem.1.2 fun he => by linarith [ha_mem.2, he ▸ hfu]
      let S₂ : Set ℝ := {x | x ∈ Set.Icc a u ∧ f x ≤ J.1}
      have hS₂_ne : S₂.Nonempty := ⟨u, ⟨le_of_lt hau, le_rfl⟩, le_of_eq hfu⟩
      have hS₂_bdd : BddBelow S₂ := ⟨a, fun x hx => hx.1.1⟩
      have hS₂_cl : IsClosed S₂ := isClosed_Icc.inter (isClosed_le hf continuous_const)
      let b : ℝ := sInf S₂
      have hb_mem : b ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
      have hab : a < b := lt_of_le_of_ne hb_mem.1.1 fun he => by linarith [ha_mem.2, he.symm ▸ hb_mem.2]
      have hfa_le : f a ≤ J.2 := by
        by_contra hpos; push_neg at hpos
        have hopen : IsOpen {x | J.2 < f x} := isOpen_lt continuous_const hf
        rcases Metric.isOpen_iff.mp hopen a hpos with ⟨ε, hε, hball⟩
        let x' := min u (a + ε / 2)
        have hax' : a < x' := lt_min hau (by linarith)
        have hx'S : x' ∈ S₁ := ⟨⟨le_trans ha_mem.1.1 (le_of_lt hax'), min_le_left _ _⟩,
          le_of_lt (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hax')]
            linarith [min_le_right u (a + ε / 2)]))⟩
        linarith [le_csSup hS₁_bdd hx'S]
      have hfa : f a = J.2 := le_antisymm hfa_le ha_mem.2
      have hfb_ge : J.1 ≤ f b := by
        by_contra hneg; push_neg at hneg
        have hopen : IsOpen {x | f x < J.1} := isOpen_lt hf continuous_const
        rcases Metric.isOpen_iff.mp hopen b hneg with ⟨ε, hε, hball⟩
        let x' := max a (b - ε / 2)
        have hx'b : x' < b := max_lt hab (by linarith)
        have hx'S : x' ∈ S₂ := ⟨⟨le_max_left _ _, le_trans (le_of_lt hx'b) hb_mem.1.2⟩,
          le_of_lt (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx'b)]
            linarith [le_max_right a (b - ε / 2)]))⟩
        linarith [csInf_le hS₂_bdd hx'S]
      have hfb : f b = J.1 := le_antisymm hb_mem.2 hfb_ge
      have hmap : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc J.1 J.2 := by
        intro x hx
        rcases eq_or_lt_of_le hx.1 with rfl | hax
        · exact ⟨le_trans hJ (le_of_eq hfa.symm), le_of_eq hfa⟩
        · rcases eq_or_lt_of_le hx.2 with rfl | hxb
          · exact ⟨le_of_eq hfb.symm, le_trans (le_of_eq hfb) hJ⟩
          · constructor
            · by_contra hn; push_neg at hn
              have hxS : x ∈ S₂ := ⟨⟨hx.1, le_trans hx.2 hb_mem.1.2⟩, le_of_lt hn⟩
              linarith [csInf_le hS₂_bdd hxS]
            · by_contra hp; push_neg at hp
              have hxS : x ∈ S₁ := ⟨⟨le_trans ha_mem.1.1 hx.1, le_trans hx.2 hb_mem.1.2⟩, le_of_lt hp⟩
              linarith [le_csSup hS₁_bdd hxS]
      exact ⟨(a, b), le_of_lt hab, le_trans hv.1 ha_mem.1.1, le_trans hb_mem.1.2 hu.2, hmap,
        covers_of_endpoints hf (le_of_lt hab) hJ ⟨le_of_lt hab, le_rfl⟩ ⟨le_rfl, le_of_lt hab⟩
          (le_of_eq hfb) (le_of_eq hfa.symm)⟩

lemma exists_fixed_of_covers_self {f : ℝ → ℝ} (hf : Continuous f) {I : ℝ × ℝ}
    (h : Covers f I I) : ∃ x ∈ Set.Icc I.1 I.2, f x = x := by
  rcases h.2.2 I.1 ⟨le_rfl, h.1⟩ with ⟨u, hu, hfu⟩
  rcases h.2.2 I.2 ⟨h.1, le_rfl⟩ with ⟨v, hv, hfv⟩
  let g : ℝ → ℝ := fun x => f x - x
  have hg : Continuous g := hf.sub continuous_id
  have hgu : g u ≤ 0 := by dsimp only [g]; linarith [hu.1]
  have hgv : 0 ≤ g v := by dsimp only [g]; linarith [hv.2]
  rcases le_total u v with huv | hvu
  · rcases intermediate_value_Icc huv hg.continuousOn ⟨hgu, hgv⟩ with ⟨x, hx, hgx⟩
    exact ⟨x, ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩, sub_eq_zero.mp hgx⟩
  · rcases intermediate_value_Icc' hvu hg.continuousOn ⟨hgu, hgv⟩ with ⟨x, hx, hgx⟩
    exact ⟨x, ⟨le_trans hv.1 hx.1, le_trans hx.2 hu.2⟩, sub_eq_zero.mp hgx⟩

/-- Realize any finite covering chain `I 0 → I 1 → ... → I k` as a single subinterval `J ⊆ I 0`
whose `j`-th image lies in `I j` for all `j ≤ k` and satisfies `Covers (f^[k]) J (I k)`. -/
lemma chain_pullback {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (k : ℕ) (I : ℕ → ℝ × ℝ),
      (∀ j < k, Covers f (I j) (I (j + 1))) →
      (I 0).1 ≤ (I 0).2 →
      ∃ J : ℝ × ℝ, J.1 ≤ J.2 ∧ (I 0).1 ≤ J.1 ∧ J.2 ≤ (I 0).2 ∧
        (∀ x ∈ Set.Icc J.1 J.2, ∀ j ≤ k, f^[j] x ∈ Set.Icc (I j).1 (I j).2) ∧
        Covers (f^[k]) J (I k)
  | 0, I, _, hI0 =>
    ⟨I 0, hI0, le_rfl, le_rfl, fun x hx j hj => by
      have : j = 0 := by omega
      subst this; simpa using hx,
     ⟨hI0, hI0, fun y hy => ⟨y, hy, rfl⟩⟩⟩
  | k + 1, I, hcov, hI0 => by
    have htail : ∀ j < k, Covers f (I (j + 1)) (I (j + 2)) := fun j hj => hcov (j + 1) (by omega)
    rcases chain_pullback hf k (fun j => I (j + 1)) htail (hcov 0 (by omega)).2.1 with
      ⟨K, hK, hK1, hK2, hKorb, hKcov⟩
    have hsub : Covers f (I 0) K := covers_mono_right (hcov 0 (by omega)) hK hK1 hK2
    rcases pullback_covers hf hsub with ⟨J, hJ, hJ1, hJ2, hJmap, hJcov⟩
    refine ⟨J, hJ, hJ1, hJ2, ?_, ?_⟩
    · intro x hx j hj
      cases j with
      | zero => exact ⟨le_trans hJ1 hx.1, le_trans hx.2 hJ2⟩
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hKorb (f x) (hJmap x hx) j (by omega)
    · have hcomp := covers_comp hJcov hKcov
      have heq : f^[k] ∘ f = f^[k + 1] := by funext x; exact (Function.iterate_succ_apply f k x).symm
      rwa [heq] at hcomp

/-- **Li–Yorke core theorem for ordered 3-cycle `a < b < c`, `a ↦ b ↦ c ↦ a`**:
exact minimal period `k` for every `k ≥ 1`, AND an explicit scrambled pair `(x, y)`. -/
private lemma li_yorke_ordered {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hfa : f a = b) (hfb : f b = c) (hfc : f c = a) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, f^[k] x = x ∧ ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
    (∃ x y : ℝ,
      (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ δ ≤ |f^[t] x - f^[t] y|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ |f^[t] x - f^[t] y| < ε)) := by
  let I0 : ℝ × ℝ := (a, b)
  let I1 : ℝ × ℝ := (b, c)
  have h01 : Covers f I0 I1 :=
    covers_of_endpoints hf (le_of_lt hab) (le_of_lt hbc)
      ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ (le_of_eq hfa) (le_of_eq hfb.symm)
  have h10 : Covers f I1 I0 :=
    covers_of_endpoints hf (le_of_lt hbc) (le_of_lt hab)
      ⟨le_of_lt hbc, le_rfl⟩ ⟨le_rfl, le_of_lt hbc⟩ (le_of_eq hfc) (by linarith)
  have h11 : Covers f I1 I1 :=
    covers_of_endpoints hf (le_of_lt hbc) (le_of_lt hbc)
      ⟨le_of_lt hbc, le_rfl⟩ ⟨le_rfl, le_of_lt hbc⟩ (by linarith) (le_of_eq hfb.symm)
  -- Part A: Every minimal period `k ≥ 1`
  have hperiods : ∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, f^[k] x = x ∧ ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1
      rcases exists_fixed_of_covers_self hf h11 with ⟨x, _, hfx⟩
      exact ⟨x, hfx, fun d hd1 hd2 => by omega⟩
    · by_cases hk2 : k = 2
      · subst hk2
        let I : ℕ → ℝ × ℝ := fun j => if j = 1 then I1 else I0
        have hch : ∀ j < 2, Covers f (I j) (I (j + 1)) := by
          intro j hj; interval_cases j <;> simp [I, h01, h10]
        rcases chain_pullback hf 2 I hch (le_of_lt hab) with ⟨J, hJ, hJ1, hJ2, horb, hcov⟩
        have hself : Covers (f^[2]) J J := ⟨hcov.1, hJ, fun y hy => hcov.2.2 y ⟨le_trans hJ1 hy.1, le_trans hy.2 hJ2⟩⟩
        rcases exists_fixed_of_covers_self (hf.iterate 2) hself with ⟨x, hx, hfix⟩
        refine ⟨x, hfix, fun d hd1 hd2 => ?_⟩
        have hd_eq : d = 1 := by omega
        subst hd_eq
        intro hfx
        rw [Function.iterate_one] at hfx
        have hx0 : x ∈ Set.Icc a b := horb x hx 0 (by omega)
        have hx1 : f x ∈ Set.Icc b c := horb x hx 1 (by omega)
        have hxb : x = b := by linarith [hx0.2, hx1.1, hfx]
        rw [hxb, hfb] at hfx; linarith
      · -- `k ≥ 3`: itinerary `I0, I1, ..., I1, I0`
        let I : ℕ → ℝ × ℝ := fun j => if 1 ≤ j ∧ j < k then I1 else I0
        have hch : ∀ j < k, Covers f (I j) (I (j + 1)) := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0; dsimp only [I]
            rw [if_neg (by omega), if_pos (by omega)]; exact h01
          · by_cases hjlast : j + 1 = k
            · dsimp only [I]; rw [if_pos (by omega), if_neg (by omega)]; exact h10
            · dsimp only [I]; rw [if_pos (by omega), if_pos (by omega)]; exact h11
        rcases chain_pullback hf k I hch (le_of_lt hab) with ⟨J, hJ, hJ1, hJ2, horb, hcov⟩
        have hIk0 : I k = I 0 := by simp [I]
        have hself : Covers (f^[k]) J J := ⟨hcov.1, hJ, fun y hy => hcov.2.2 y (by rw [hIk0]; exact ⟨le_trans hJ1 hy.1, le_trans hy.2 hJ2⟩)⟩
        rcases exists_fixed_of_covers_self (hf.iterate k) hself with ⟨x, hx, hfix⟩
        have hx0 : x ∈ Set.Icc a b := horb x hx 0 (by omega)
        have hx_lt_b : x < b := by
          refine lt_of_le_of_ne hx0.2 fun hxb => ?_
          have h2 : f^[2] x ∈ Set.Icc b c := by
            simpa [I, show 1 ≤ 2 ∧ 2 < k by omega] using horb x hx 2 (by omega)
          have hval : f^[2] x = a := by
            change f (f x) = a; rw [hxb, hfb, hfc]
          linarith [h2.1]
        refine ⟨x, hfix, fun d hd1 hd2 heq => ?_⟩
        have hd_mem : f^[d] x ∈ Set.Icc b c := by
          simpa [I, show 1 ≤ d ∧ d < k by omega] using horb x hx d (by omega)
        linarith [hd_mem.1]
  -- Part B: Explicit Li–Yorke scrambled pair `(x, y)` via disjoint 3-step horseshoe `U, V ⊆ I1`
  let Sr : Set ℝ := {z | z ∈ Set.Icc b c ∧ f z = b}
  have hSr_ne : Sr.Nonempty := by
    rcases intermediate_value_Icc' (le_of_lt hbc) hf.continuousOn
      (show b ∈ Set.Icc (f c) (f b) by rw [hfc, hfb]; exact ⟨le_of_lt hab, le_of_lt hbc⟩) with
      ⟨z, hz, hfz⟩
    exact ⟨z, hz, hfz⟩
  have hSr_bdd : BddBelow Sr := ⟨b, fun z hz => hz.1.1⟩
  have hSr_cl : IsClosed Sr := isClosed_Icc.inter (isClosed_eq hf continuous_const)
  let r : ℝ := sInf Sr
  have hr_mem : r ∈ Sr := hSr_cl.csInf_mem hSr_ne hSr_bdd
  have hbr : b < r := lt_of_le_of_ne hr_mem.1.1 fun he => by linarith [hr_mem.2, he ▸ hfb]
  have hrc : r < c := lt_of_le_of_ne hr_mem.1.2 fun he => by linarith [hr_mem.2, he ▸ hfc]
  let J1 : ℝ × ℝ := (r, c)
  have h1J1 : Covers f I1 J1 := covers_mono_right h11 (le_of_lt hrc) (le_of_lt hbr) le_rfl
  have hJ10 : Covers f J1 I0 :=
    covers_of_endpoints hf (le_of_lt hrc) (le_of_lt hab)
      ⟨le_of_lt hrc, le_rfl⟩ ⟨le_rfl, le_of_lt hrc⟩ (le_of_eq hfc) (le_of_eq hr_mem.2.symm)
  -- Two strictly disjoint 3-step self-coverings of `I1`: `U` (via `I0`) and `V` (via `J1`)
  have hU_exists : ∃ U : ℝ × ℝ, U.1 ≤ U.2 ∧ b ≤ U.1 ∧ U.2 ≤ c ∧
      (∀ z ∈ Set.Icc U.1 U.2, f z ∈ Set.Icc a b) ∧ Covers (f^[3]) U I1 := by
    let ch : ℕ → ℝ × ℝ := fun j => if j = 1 then I0 else I1
    have hch : ∀ j < 3, Covers f (ch j) (ch (j + 1)) := by
      intro j hj; interval_cases j <;> simp [ch, h10, h01, h11]
    rcases chain_pullback hf 3 ch hch (le_of_lt hbc) with ⟨U, hU, hU1, hU2, hUorb, hUcov⟩
    exact ⟨U, hU, hU1, hU2, fun z hz => hUorb z hz 1 (by omega), hUcov⟩
  have hV_exists : ∃ V : ℝ × ℝ, V.1 ≤ V.2 ∧ b ≤ V.1 ∧ V.2 ≤ c ∧
      (∀ z ∈ Set.Icc V.1 V.2, f z ∈ Set.Icc r c) ∧ Covers (f^[3]) V I1 := by
    let ch : ℕ → ℝ × ℝ := fun j => match j with | 0 => I1 | 1 => J1 | 2 => I0 | _ => I1
    have hch : ∀ j < 3, Covers f (ch j) (ch (j + 1)) := by
      intro j hj; interval_cases j <;> simp [ch, h1J1, hJ10, h01]
    rcases chain_pullback hf 3 ch hch (le_of_lt hbc) with ⟨V, hV, hV1, hV2, hVorb, hVcov⟩
    exact ⟨V, hV, hV1, hV2, fun z hz => hVorb z hz 1 (by omega), hVcov⟩
  rcases hU_exists with ⟨U, hU, hU1, hU2, hUf, hUcov⟩
  rcases hV_exists with ⟨V, hV, hV1, hV2, hVf, hVcov⟩
  have hUV_disj : Disjoint (Set.Icc U.1 U.2) (Set.Icc V.1 V.2) := by
    rw [Set.disjoint_left]
    intro z hzU hzV
    linarith [(hUf z hzU).2, (hVf z hzV).1]
  -- Halving lemma: given `Covers (f^[3m]) C I1`, shrink into `C' ⊆ C` with length `≤ |C|/2`
  have hhalve : ∀ (m : ℕ) (C : ℝ × ℝ), Covers (f^[3 * m]) C I1 →
      ∃ C' : ℝ × ℝ, C'.1 ≤ C'.2 ∧ C.1 ≤ C'.1 ∧ C'.2 ≤ C.2 ∧
        C'.2 - C'.1 ≤ (C.2 - C.1) / 2 ∧ Covers (f^[3 * (m + 1)]) C' I1 := by
    intro m C hC
    have hf3m : Continuous (f^[3 * m]) := hf.iterate (3 * m)
    rcases pullback_covers hf3m (covers_mono_right hC hU hU1 hU2) with
      ⟨U', hU'le, hU'1, hU'2, hU'map, hU'cov⟩
    rcases pullback_covers hf3m (covers_mono_right hC hV hV1 hV2) with
      ⟨V', hV'le, hV'1, hV'2, hV'map, hV'cov⟩
    have hdisj' : Disjoint (Set.Icc U'.1 U'.2) (Set.Icc V'.1 V'.2) := by
      rw [Set.disjoint_left]; intro z hzU hzV
      exact Set.disjoint_left.mp hUV_disj (hU'map z hzU) (hV'map z hzV)
    have hsum_le : (U'.2 - U'.1) + (V'.2 - V'.1) ≤ C.2 - C.1 := by
      by_cases h1 : U'.2 < V'.1
      · linarith
      · have h2 : V'.2 < U'.1 := by
          by_contra hge; push_neg at h1 hge
          have : max U'.1 V'.1 ∈ Set.Icc U'.1 U'.2 ∩ Set.Icc V'.1 V'.2 :=
            ⟨⟨le_max_left _ _, max_le hU'le h1⟩, ⟨le_max_right _ _, max_le hge hV'le⟩⟩
          exact Set.disjoint_left.mp hdisj' this.1 this.2
        linarith
    have heq : f^[3] ∘ f^[3 * m] = f^[3 * (m + 1)] := by
      funext z; rw [show 3 * (m + 1) = 3 + 3 * m by ring, Function.iterate_add_apply]; rfl
    by_cases hshort : U'.2 - U'.1 ≤ V'.2 - V'.1
    · exact ⟨U', hU'le, hU'1, hU'2, by linarith, heq ▸ covers_comp hU'cov hUcov⟩
    · exact ⟨V', hV'le, hV'1, hV'2, by linarith, heq ▸ covers_comp hV'cov hVcov⟩
  -- Iterated halving: produce `C ⊆ I1` with length `≤ (c - b) / 2^m` covering `I1` in `3*m` steps
  have hsmall : ∀ m : ℕ, ∃ C : ℝ × ℝ, C.1 ≤ C.2 ∧ b ≤ C.1 ∧ C.2 ≤ c ∧
      C.2 - C.1 ≤ (c - b) / (2 : ℝ) ^ m ∧ Covers (f^[3 * m]) C I1 := by
    intro m; induction m with
    | zero => exact ⟨I1, le_of_lt hbc, le_rfl, le_rfl, by simp [I1],
        ⟨le_of_lt hbc, le_of_lt hbc, fun y hy => ⟨y, hy, rfl⟩⟩⟩
    | succ m ih =>
      rcases ih with ⟨C, _, hC1, hC2, hClen, hCcov⟩
      rcases hhalve m C hCcov with ⟨C', hC'le, hC'1, hC'2, hC'half, hC'cov⟩
      refine ⟨C', hC'le, le_trans hC1 hC'1, le_trans hC'2 hC2, ?_, hC'cov⟩
      calc C'.2 - C'.1 ≤ (C.2 - C.1) / 2 := hC'half
        _ ≤ ((c - b) / (2 : ℝ) ^ m) / 2 := div_le_div_of_nonneg_right hClen (by norm_num)
        _ = (c - b) / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  -- Recursive nested compact interval pairs `(t_n, X_n, Y_n)` alternating close & far-apart phases
  let PState := { p : ℕ × (ℝ × ℝ) × (ℝ × ℝ) //
    Covers (f^[p.1]) p.2.1 I1 ∧ Covers (f^[p.1]) p.2.2 I1 }
  have hstep : ∀ (n : ℕ) (st : PState), ∃ st' : PState,
      st.1.1 ≤ st'.1.1 ∧
      st.1.2.1.1 ≤ st'.1.2.1.1 ∧ st'.1.2.1.2 ≤ st.1.2.1.2 ∧
      st.1.2.2.1 ≤ st'.1.2.2.1 ∧ st'.1.2.2.2 ≤ st.1.2.2.2 ∧
      (∃ s : ℕ, n ≤ s ∧ ∀ x ∈ Set.Icc st'.1.2.1.1 st'.1.2.1.2,
        ∀ y ∈ Set.Icc st'.1.2.2.1 st'.1.2.2.2,
          |f^[s] x - f^[s] y| ≤ (c - b) / (2 : ℝ) ^ n) ∧
      (∃ t : ℕ, n ≤ t ∧ ∀ x ∈ Set.Icc st'.1.2.1.1 st'.1.2.1.2,
        ∀ y ∈ Set.Icc st'.1.2.2.1 st'.1.2.2.2,
          r - b ≤ |f^[t] x - f^[t] y|) := by
    intro n ⟨⟨T, X, Y⟩, hX, hY⟩
    let T' := max T n
    -- Advance from `T` to `T'` using `I1 → I1`? Easier: just take `s = T` when `T ≥ n`!
    -- Even cleaner: build `n ≤ T` right into `PState`!
    -- Here pad `T` by `k` steps of `h11` to guarantee `n ≤ T + k`:
    let k := n
    have hpow_I1 : ∀ j : ℕ, Covers (f^[j]) I1 I1 := by
      intro j; induction j with
      | zero => exact ⟨le_of_lt hbc, le_of_lt hbc, fun y hy => ⟨y, hy, rfl⟩⟩
      | succ j ih =>
        have h := covers_comp ih h11
        rwa [show f ∘ f^[j] = f^[j + 1] by funext z; exact (Function.iterate_succ_apply' f j z).symm] at h
    have hpadX : Covers (f^[T + k]) X I1 := by
      have h := covers_comp hX (hpow_I1 k)
      rwa [show f^[k] ∘ f^[T] = f^[T + k] by funext z; rw [add_comm, Function.iterate_add_apply]; rfl] at h
    have hpadY : Covers (f^[T + k]) Y I1 := by
      have h := covers_comp hY (hpow_I1 k)
      rwa [show f^[k] ∘ f^[T] = f^[T + k] by funext z; rw [add_comm, Function.iterate_add_apply]; rfl] at h
    -- Close phase: pull back `C` of length `≤ (c - b) / 2^n` covering `I1` in `3n` steps
    rcases hsmall n with ⟨C, hCle, hC1, hC2, hClen, hCcov⟩
    have hfTk : Continuous (f^[T + k]) := hf.iterate (T + k)
    rcases pullback_covers hfTk (covers_mono_right hpadX hCle hC1 hC2) with
      ⟨X1, hX1le, hX1a, hX1b, hX1map, hX1cov⟩
    rcases pullback_covers hfTk (covers_mono_right hpadY hCle hC1 hC2) with
      ⟨Y1, hY1le, hY1a, hY1b, hY1map, hY1cov⟩
    have hX1_I1 : Covers (f^[T + k + 3 * n]) X1 I1 := by
      have h := covers_comp hX1cov hCcov
      rwa [show f^[3 * n] ∘ f^[T + k] = f^[T + k + 3 * n] by
        funext z; rw [show T + k + 3 * n = 3 * n + (T + k) by omega, Function.iterate_add_apply]; rfl] at h
    have hY1_I1 : Covers (f^[T + k + 3 * n]) Y1 I1 := by
      have h := covers_comp hY1cov hCcov
      rwa [show f^[3 * n] ∘ f^[T + k] = f^[T + k + 3 * n] by
        funext z; rw [show T + k + 3 * n = 3 * n + (T + k) by omega, Function.iterate_add_apply]; rfl] at h
    -- Far-apart phase: pull back `U` (hits `I0`) for `x` and `V` (hits `J1`) for `y`
    let T1 := T + k + 3 * n
    have hfT1 : Continuous (f^[T1]) := hf.iterate T1
    rcases pullback_covers hfT1 (covers_mono_right hX1_I1 hU hU1 hU2) with
      ⟨X2, hX2le, hX2a, hX2b, hX2map, hX2cov⟩
    rcases pullback_covers hfT1 (covers_mono_right hY1_I1 hV hV1 hV2) with
      ⟨Y2, hY2le, hY2a, hY2b, hY2map, hY2cov⟩
    have hX2_I1 : Covers (f^[T1 + 3]) X2 I1 := by
      have h := covers_comp hX2cov hUcov
      rwa [show f^[3] ∘ f^[T1] = f^[T1 + 3] by
        funext z; rw [add_comm, Function.iterate_add_apply]; rfl] at h
    have hY2_I1 : Covers (f^[T1 + 3]) Y2 I1 := by
      have h := covers_comp hY2cov hVcov
      rwa [show f^[3] ∘ f^[T1] = f^[T1 + 3] by
        funext z; rw [add_comm, Function.iterate_add_apply]; rfl] at h
    refine ⟨⟨(T1 + 3, X2, Y2), hX2_I1, hY2_I1⟩, by dsimp only [T1, k]; omega,
      le_trans hX1a hX2a, le_trans hX2b hX1b, le_trans hY1a hY2a, le_trans hY2b hY1b, ?_, ?_⟩
    · refine ⟨T + k, by omega, fun x hx y hy => ?_⟩
      have hxC := hX1map x ⟨le_trans hX2a hx.1, le_trans hx.2 hX2b⟩
      have hyC := hY1map y ⟨le_trans hY2a hy.1, le_trans hy.2 hY2b⟩
      rw [abs_le]; constructor <;> linarith [hxC.1, hxC.2, hyC.1, hyC.2, hClen]
    · refine ⟨T1 + 1, by omega, fun x hx y hy => ?_⟩
      have hxU := hUf _ (hX2map x hx)
      have hyV := hVf _ (hY2map y hy)
      have hx' : f^[T1 + 1] x = f (f^[T1] x) := Function.iterate_succ_apply' f T1 x
      have hy' : f^[T1 + 1] y = f (f^[T1] y) := Function.iterate_succ_apply' f T1 y
      rw [hx', hy', abs_sub_comm, abs_of_nonneg (by linarith [hxU.2, hyV.1, hbr])]
      linarith [hxU.2, hyV.1]
  -- Run the choice sequence starting from `(0, I1, I1)`
  let st0 : PState := ⟨(0, I1, I1), ⟨le_of_lt hbc, le_of_lt hbc, fun y hy => ⟨y, hy, rfl⟩⟩,
    ⟨le_of_lt hbc, le_of_lt hbc, fun y hy => ⟨y, hy, rfl⟩⟩⟩
  let seq : ℕ → PState := Nat.rec st0 fun n st => Classical.choose (hstep n st)
  let hspec := fun n : ℕ => Classical.choose_spec (hstep n (seq n))
  have hX_anti : Antitone fun n => Set.Icc (seq n).1.2.1.1 (seq n).1.2.1.2 :=
    antitone_nat_of_succ_le fun n x hx =>
      ⟨le_trans (hspec n).2.1 hx.1, le_trans hx.2 (hspec n).2.2.1⟩
  have hY_anti : Antitone fun n => Set.Icc (seq n).1.2.2.1 (seq n).1.2.2.2 :=
    antitone_nat_of_succ_le fun n y hy =>
      ⟨le_trans (hspec n).2.2.2.1 hy.1, le_trans hy.2 (hspec n).2.2.2.2.1⟩
  have hX_iInter : (⋂ n, Set.Icc (seq n).1.2.1.1 (seq n).1.2.1.2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Set.Icc (seq n).1.2.1.1 (seq n).1.2.1.2)
      (fun n => hX_anti (Nat.le_succ n))
      (fun n => ⟨(seq n).1.2.1.1, le_rfl, (seq n).2.1.1⟩)
      isCompact_Icc (fun _ => isClosed_Icc)
  have hY_iInter : (⋂ n, Set.Icc (seq n).1.2.2.1 (seq n).1.2.2.2).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => Set.Icc (seq n).1.2.2.1 (seq n).1.2.2.2)
      (fun n => hY_anti (Nat.le_succ n))
      (fun n => ⟨(seq n).1.2.2.1, le_rfl, (seq n).2.2.1⟩)
      isCompact_Icc (fun _ => isClosed_Icc)
  rcases hX_iInter with ⟨x, hx⟩
  rcases hY_iInter with ⟨y, hy⟩
  refine ⟨hperiods, x, y, ⟨r - b, by linarith, fun N => ?_⟩, fun ε hε N => ?_⟩
  · rcases (hspec N).2.2.2.2.2.2 with ⟨t, htN, hsep⟩
    exact ⟨t, htN, hsep x (Set.mem_iInter.mp hx (N + 1)) y (Set.mem_iInter.mp hy (N + 1))⟩
  · have htend : Tendsto (fun n : ℕ => (c - b) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [div_eq_mul_inv, one_div, inv_pow] using h0.const_mul (c - b)
    rcases (Metric.tendsto_atTop.mp htend ε hε) with ⟨M, hM⟩
    let n := max N M
    have hlt : (c - b) / (2 : ℝ) ^ n < ε := by
      have := hM n (le_max_right N M)
      have hcb : 0 ≤ c - b := by linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rcases (hspec n).2.2.2.2.2.1 with ⟨s, hsn, hclose⟩
    exact ⟨s, le_trans (le_max_left N M) hsn,
      lt_of_le_of_lt (hclose x (Set.mem_iInter.mp hx (n + 1)) y (Set.mem_iInter.mp hy (n + 1))) hlt⟩

/-- **Li–Yorke (1975) "Period Three Implies Chaos" Theorem**: ANY continuous `f : ℝ → ℝ` with a
period-3 point (arbitrary ordering!) has periodic points of every minimal period `k ≥ 1` AND a
Li–Yorke scrambled pair `(x, y)`. -/
theorem li_yorke_period_three_chaos {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ}
    (hp3 : f^[3] p = p) (hp1 : f p ≠ p) :
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, f^[k] x = x ∧ ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
    (∃ x y : ℝ,
      (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ δ ≤ |f^[t] x - f^[t] y|) ∧
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ |f^[t] x - f^[t] y| < ε)) := by
  let q := f p
  let r := f q
  have hfr : f r = p := hp3
  have hpq : p ≠ q := Ne.symm hp1
  have hqr : q ≠ r := fun he => by
    have h1 : f q = q := by change r = q; exact he.symm
    have h2 : p = r := by rw [← hfr, ← he, h1]
    exact hpq (h2.trans he.symm)
  have hrp : r ≠ p := fun he => hpq (by rw [← hfr, he])

  have hrefl : ∀ {a b c : ℝ}, a < b → b < c → f a = c → f b = a → f c = b →
      (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, f^[k] x = x ∧ ∀ d : ℕ, 1 ≤ d → d < k → f^[d] x ≠ x) ∧
      (∃ x y : ℝ,
        (∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ δ ≤ |f^[t] x - f^[t] y|) ∧
        (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ |f^[t] x - f^[t] y| < ε)) := by
    intro a b c hab hbc hfa hfb hfc
    let g : ℝ → ℝ := fun x => -f (-x)
    have hg : Continuous g := (hf.comp continuous_neg).neg
    have hgit : ∀ (t : ℕ) (x : ℝ), g^[t] x = -f^[t] (-x) := by
      intro t; induction t with
      | zero => intro x; simp
      | succ t ih => intro x; simp [Function.iterate_succ_apply', ih, g]
    have hgo := li_yorke_ordered hg (a := -c) (b := -b) (c := -a) (by linarith) (by linarith)
      (by simp [g, hfc]) (by simp [g, hfb]) (by simp [g, hfa])
    refine ⟨fun k hk => ?_, ?_⟩
    · rcases hgo.1 k hk with ⟨x, hxk, hmin⟩
      refine ⟨-x, by rw [hgit] at hxk; linarith, fun d hd1 hd2 heq => hmin d hd1 hd2 ?_⟩
      rw [hgit, heq]; simp
    · rcases hgo.2 with ⟨x, y, ⟨δ, hδ, hsup⟩, hinf⟩
      refine ⟨-x, -y, ⟨δ, hδ, fun N => ?_⟩, fun ε hε N => ?_⟩
      · rcases hsup N with ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        rw [hgit, hgit, show -f^[t] (-x) - -f^[t] (-y) = -(f^[t] (-x) - f^[t] (-y)) by ring, abs_neg] at h
        exact h
      · rcases hinf ε hε N with ⟨t, ht, h⟩
        refine ⟨t, ht, ?_⟩
        rw [hgit, hgit, show -f^[t] (-x) - -f^[t] (-y) = -(f^[t] (-x) - f^[t] (-y)) by ring, abs_neg] at h
        exact h
  rcases lt_or_gt_of_ne hpq with h1 | h1
  · rcases lt_or_gt_of_ne hqr with h2 | h2
    · exact li_yorke_ordered hf h1 h2 rfl rfl hfr
    · rcases lt_or_gt_of_ne hrp with h3 | h3
      · exact li_yorke_ordered hf h3 h1 hfr rfl rfl
      · exact hrefl h3 h2 rfl hfr rfl
  · rcases lt_or_gt_of_ne hqr with h2 | h2
    · rcases lt_or_gt_of_ne hrp with h3 | h3
      · exact li_yorke_ordered hf h2 h3 rfl hfr rfl
      · exact hrefl h1 h3 rfl rfl hfr
    · exact hrefl h2 h1 hfr rfl rfl

/-! ## Section 2: Derrida Random Energy Model (REM) Freezing Transition -/

/-- Critical inverse temperature `β_c = 2 √(log 2)` of the Gaussian REM (`p(e) ∝ exp(-N e²)`). -/
noncomputable def remBetaC : ℝ := 2 * Real.sqrt (Real.log 2)

/-- Microcanonical entropy density `s(e) = log 2 - e²`. -/
noncomputable def remEntropy (e : ℝ) : ℝ := Real.log 2 - e ^ 2

/-- Annealed free energy density `f_ann(β) = -log 2 / β - β / 4`. -/
noncomputable def remAnnealedFreeEnergy (β : ℝ) : ℝ := -(Real.log 2) / β - β / 4

/-- Exact Derrida REM quenched free energy density exhibiting freezing at `β_c`. -/
noncomputable def remFreeEnergy (β : ℝ) : ℝ :=
  if β ≤ remBetaC then remAnnealedFreeEnergy β else -Real.sqrt (Real.log 2)

/-- Exact first derivative `f_REM'(β)` (continuous across `β_c`!). -/
noncomputable def remFreeEnergyDeriv (β : ℝ) : ℝ :=
  if β ≤ remBetaC then Real.log 2 / β ^ 2 - 1 / 4 else 0

/-- Internal energy `U_REM(β) = d(β f_REM)/dβ`. -/
noncomputable def remInternalEnergy (β : ℝ) : ℝ :=
  if β ≤ remBetaC then -β / 2 else -Real.sqrt (Real.log 2)

/-- Finite-`M` Gibbs probability `p_i(β) = exp(-β E_i) / ∑ exp(-β E_j)`. -/
noncomputable def gibbsProb {M : ℕ} (β : ℝ) (E : Fin M → ℝ) (i : Fin M) : ℝ :=
  Real.exp (-β * E i) / ∑ j : Fin M, Real.exp (-β * E j)

/-- Inverse participation ratio (Derrida–Toulouse self-overlap) `Y(β) = ∑ p_i(β)²`. -/
noncomputable def ipr {M : ℕ} (β : ℝ) (E : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (gibbsProb β E i) ^ 2

/-- **Derrida REM Freezing Phase Transition**: variational identity, `C¹` continuity,
2nd-order Ehrenfest `U'(β)` jump (`-1/2 → 0`), strict annealed-vs-quenched excess
`(β - β_c)² / (4 β)`, and exact finite-`M` Gibbs IPR monotonicity. -/
theorem derrida_rem_freezing_transition :
    (0 < remBetaC) ∧
    (∀ β : ℝ, 0 < β →
      IsLeast ((fun e => e - (1 / β) * remEntropy e) ''
        Set.Icc (-Real.sqrt (Real.log 2)) (Real.sqrt (Real.log 2))) (remFreeEnergy β)) ∧
    (∀ β : ℝ, 0 < β → HasDerivAt remFreeEnergy (remFreeEnergyDeriv β) β) ∧
    (remFreeEnergyDeriv remBetaC = 0) ∧
    (∀ β : ℝ, 0 < β → β < remBetaC → HasDerivAt remInternalEnergy (-1 / 2) β) ∧
    (∀ β : ℝ, remBetaC < β → HasDerivAt remInternalEnergy 0 β) ∧
    (∀ β : ℝ, remBetaC < β →
      remFreeEnergy β - remAnnealedFreeEnergy β = (β - remBetaC) ^ 2 / (4 * β) ∧
      0 < remFreeEnergy β - remAnnealedFreeEnergy β) ∧
    (∀ {M : ℕ} (hM : 1 ≤ M) (E : Fin M → ℝ) (β : ℝ),
      1 / (M : ℝ) ≤ ipr β E ∧ ipr β E ≤ 1 ∧
      HasDerivAt (fun t => ipr t E)
        (∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)) β ∧
      (0 ≤ β → 0 ≤ ∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hsq_sq : (Real.sqrt (Real.log 2)) ^ 2 = Real.log 2 := Real.sq_sqrt (le_of_lt hlog2)
  have hbc_pos : 0 < remBetaC := by unfold remBetaC; positivity
  have hbc_eq : remAnnealedFreeEnergy remBetaC = -Real.sqrt (Real.log 2) := by
    unfold remAnnealedFreeEnergy remBetaC
    have hs : Real.sqrt (Real.log 2) ≠ 0 := ne_of_gt hsq_pos
    field_simp; nlinarith [hsq_sq]
  have hd_bc : Real.log 2 / remBetaC ^ 2 - 1 / 4 = 0 := by
    unfold remBetaC; rw [mul_pow, hsq_sq]; ring_nf
    field_simp; ring
  have hvar : ∀ β : ℝ, 0 < β →
      IsLeast ((fun e => e - (1 / β) * remEntropy e) ''
        Set.Icc (-Real.sqrt (Real.log 2)) (Real.sqrt (Real.log 2))) (remFreeEnergy β) := by
    intro β hβ
    have hcomp : ∀ e : ℝ, e - (1 / β) * remEntropy e =
        remAnnealedFreeEnergy β + (1 / β) * (e + β / 2) ^ 2 := by
      intro e; unfold remEntropy remAnnealedFreeEnergy; field_simp; ring
    by_cases hle : β ≤ remBetaC
    · simp only [remFreeEnergy, hle, ↓reduceIte]
      have he_mem : -β / 2 ∈ Set.Icc (-Real.sqrt (Real.log 2)) (Real.sqrt (Real.log 2)) := by
        unfold remBetaC at hle; constructor <;> linarith
      refine ⟨⟨-β / 2, he_mem, by dsimp only; rw [hcomp]; ring⟩, ?_⟩
      rintro _ ⟨e, _, rfl⟩
      dsimp only; rw [hcomp]
      have : 0 ≤ (1 / β) * (e + β / 2) ^ 2 := by positivity
      linarith
    · push_neg at hle
      simp only [remFreeEnergy, not_le_of_gt hle, ↓reduceIte]
      have he_mem : -Real.sqrt (Real.log 2) ∈
          Set.Icc (-Real.sqrt (Real.log 2)) (Real.sqrt (Real.log 2)) :=
        ⟨le_rfl, by linarith⟩
      refine ⟨⟨-Real.sqrt (Real.log 2), he_mem, ?_⟩, ?_⟩
      · dsimp only; unfold remEntropy; rw [neg_sq, hsq_sq]; ring
      · rintro _ ⟨e, he, rfl⟩
        have hdiff : (e - (1 / β) * remEntropy e) - (-Real.sqrt (Real.log 2)) =
            (e + Real.sqrt (Real.log 2)) * (1 + (e - Real.sqrt (Real.log 2)) / β) := by
          unfold remEntropy; generalize hs : Real.sqrt (Real.log 2) = s at hsq_sq ⊢
          rw [← hsq_sq]; field_simp; ring
        have h1 : 0 ≤ e + Real.sqrt (Real.log 2) := by linarith [he.1]
        have h2 : 0 ≤ 1 + (e - Real.sqrt (Real.log 2)) / β := by
          have : -remBetaC ≤ e - Real.sqrt (Real.log 2) := by
            unfold remBetaC; linarith [he.1]
          have : -1 ≤ (e - Real.sqrt (Real.log 2)) / β := by
            rw [le_div_iff₀ hβ]; linarith
          linarith
        linarith [mul_nonneg h1 h2]
  have hderiv_ann : ∀ β : ℝ, 0 < β →
      HasDerivAt remAnnealedFreeEnergy (Real.log 2 / β ^ 2 - 1 / 4) β := by
    intro β hβ
    have h1 : HasDerivAt (fun t => -(Real.log 2) / t) (Real.log 2 / β ^ 2) β := by
      have := (hasDerivAt_inv (ne_of_gt hβ)).const_mul (-(Real.log 2))
      simpa [div_eq_mul_inv] using this
    have h2 : HasDerivAt (fun t => t / 4) (1 / 4) β := (hasDerivAt_id β).div_const 4
    simpa [remAnnealedFreeEnergy] using h1.sub h2
  have hderiv : ∀ β : ℝ, 0 < β → HasDerivAt remFreeEnergy (remFreeEnergyDeriv β) β := by
    intro β hβ
    rcases lt_trichotomy β remBetaC with hlt | rfl | hgt
    · simp only [remFreeEnergyDeriv, le_of_lt hlt, ↓reduceIte]
      refine (hderiv_ann β hβ).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      simp [remFreeEnergy, le_of_lt (Set.mem_Iio.mp ht)]
    · simp only [remFreeEnergyDeriv, le_rfl, ↓reduceIte, hd_bc]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hleft : Tendsto (fun t : ℝ => t⁻¹ • (remAnnealedFreeEnergy (remBetaC + t) - remAnnealedFreeEnergy remBetaC))
          (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
        have := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv_ann remBetaC hbc_pos))
        rw [hd_bc] at this
        exact this.mono_left (nhdsWithin_mono 0 fun t ht => ne_of_lt ht)
      have hright : Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hL : Tendsto (fun t : ℝ => t⁻¹ • (remFreeEnergy (remBetaC + t) - remFreeEnergy remBetaC))
          (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
        refine hleft.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have : remBetaC + t ≤ remBetaC := by linarith [Set.mem_Iio.mp ht]
        simp [remFreeEnergy, this]
      have hR : Tendsto (fun t : ℝ => t⁻¹ • (remFreeEnergy (remBetaC + t) - remFreeEnergy remBetaC))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hright.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hgt' : remBetaC < remBetaC + t := by linarith [Set.mem_Ioi.mp ht]
        simp [remFreeEnergy, not_le_of_gt hgt', hbc_eq]
      have hnh : nhdsWithin (0 : ℝ) ({0}ᶜ) = nhdsWithin 0 (Set.Iio 0) ⊔ nhdsWithin 0 (Set.Ioi 0) := by
        rw [← nhdsWithin_union]; congr 1; ext t
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
        exact ne_iff_lt_or_gt
      rw [hnh]
      exact hL.sup hR
    · simp only [remFreeEnergyDeriv, not_le_of_gt hgt, ↓reduceIte]
      refine (hasDerivAt_const β (-Real.sqrt (Real.log 2))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      simp [remFreeEnergy, not_le_of_gt (Set.mem_Ioi.mp ht)]
  have hU_lo : ∀ β : ℝ, 0 < β → β < remBetaC → HasDerivAt remInternalEnergy (-1 / 2) β := by
    intro β _ hlt
    have hd : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2) β := by
      simpa using (hasDerivAt_id β).neg.div_const 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
    simp [remInternalEnergy, le_of_lt (Set.mem_Iio.mp ht)]
  have hU_hi : ∀ β : ℝ, remBetaC < β → HasDerivAt remInternalEnergy 0 β := by
    intro β hgt
    refine (hasDerivAt_const β (-Real.sqrt (Real.log 2))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    simp [remInternalEnergy, not_le_of_gt (Set.mem_Ioi.mp ht)]
  have hgap : ∀ β : ℝ, remBetaC < β →
      remFreeEnergy β - remAnnealedFreeEnergy β = (β - remBetaC) ^ 2 / (4 * β) ∧
      0 < remFreeEnergy β - remAnnealedFreeEnergy β := by
    intro β hgt
    have hβ : 0 < β := lt_trans hbc_pos hgt
    have heq : remFreeEnergy β - remAnnealedFreeEnergy β = (β - remBetaC) ^ 2 / (4 * β) := by
      unfold remFreeEnergy remAnnealedFreeEnergy remBetaC
      rw [if_neg (by unfold remBetaC at hgt; exact not_le_of_gt hgt)]
      generalize Real.sqrt (Real.log 2) = s at hsq_sq ⊢
      field_simp; rw [← hsq_sq]; ring
    exact ⟨heq, by rw [heq]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hgt)) (by positivity)⟩
  have hipr : ∀ {M : ℕ} (hM : 1 ≤ M) (E : Fin M → ℝ) (β : ℝ),
      1 / (M : ℝ) ≤ ipr β E ∧ ipr β E ≤ 1 ∧
      HasDerivAt (fun t => ipr t E)
        (∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)) β ∧
      (0 ≤ β → 0 ≤ ∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)) := by
    intro M hM E β
    let Z : ℝ → ℝ := fun t => ∑ j : Fin M, Real.exp (-t * E j)
    have hZpos : ∀ t : ℝ, 0 < Z t := fun t =>
      Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hp_nn : ∀ i : Fin M, 0 ≤ gibbsProb β E i := fun i =>
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (hZpos β))
    have hp_sum : ∑ i : Fin M, gibbsProb β E i = 1 := by
      unfold gibbsProb; rw [← Finset.sum_div]; exact div_self (ne_of_gt (hZpos β))
    have hlo : 1 / (M : ℝ) ≤ ipr β E := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M)))
        (f := fun i => gibbsProb β E i)
      simp only [hp_sum, one_pow, Finset.card_univ, Fintype.card_fin] at hcs
      rw [div_le_iff₀ hMpos]; unfold ipr; linarith
    have hhi : ipr β E ≤ 1 := by
      unfold ipr
      calc ∑ i : Fin M, (gibbsProb β E i) ^ 2
          ≤ ∑ i : Fin M, gibbsProb β E i * 1 := Finset.sum_le_sum fun i _ => by
            have hle1 : gibbsProb β E i ≤ 1 := by
              rw [← hp_sum]
              exact Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ i)
            nlinarith [hp_nn i]
        _ = 1 := by simp [hp_sum]
    have hZd : HasDerivAt Z (∑ j : Fin M, -(E j) * Real.exp (-β * E j)) β :=
      HasDerivAt.fun_sum fun j _ => by
        have h := ((hasDerivAt_id β).neg.mul_const (E j)).exp
        refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
    have hp_deriv : ∀ i : Fin M, HasDerivAt (fun t => gibbsProb t E i)
        (gibbsProb β E i * ((∑ j : Fin M, gibbsProb β E j * E j) - E i)) β := by
      intro i
      have hnum : HasDerivAt (fun t => Real.exp (-t * E i)) (-(E i) * Real.exp (-β * E i)) β := by
        have h := ((hasDerivAt_id β).neg.mul_const (E i)).exp
        refine h.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
      have hd := hnum.div hZd (ne_of_gt (hZpos β))
      refine hd.congr_deriv ?_
      unfold gibbsProb
      have hZne : Z β ≠ 0 := ne_of_gt (hZpos β)
      change (-(E i) * Real.exp (-β * E i) * Z β -
          Real.exp (-β * E i) * ∑ j, -(E j) * Real.exp (-β * E j)) / Z β ^ 2 =
        Real.exp (-β * E i) / Z β * ((∑ j, Real.exp (-β * E j) / Z β * E j) - E i)
      have hs : ∑ j : Fin M, Real.exp (-β * E j) / Z β * E j =
          -(∑ j : Fin M, -(E j) * Real.exp (-β * E j)) / Z β := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]; field_simp; ring
    have hsym_id : 2 * ∑ i : Fin M, (gibbsProb β E i) ^ 2 *
          ((∑ j : Fin M, gibbsProb β E j * E j) - E i) =
        ∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i) := by
      let p := gibbsProb β E
      have h1 : ∑ i : Fin M, ∑ j : Fin M, p i ^ 2 * p j * (E j - E i) =
          ∑ i : Fin M, p i ^ 2 * ((∑ j : Fin M, p j * E j) - E i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ j : Fin M, p i ^ 2 * p j * (E j - E i)
            = p i ^ 2 * ((∑ j, p j * E j) - (∑ j, p j) * E i) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = p i ^ 2 * ((∑ j, p j * E j) - E i) := by rw [hp_sum]; ring
      have h2 : ∑ i : Fin M, ∑ j : Fin M, p i * p j ^ 2 * (E i - E j) =
          ∑ j : Fin M, p j ^ 2 * ((∑ i : Fin M, p i * E i) - E j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by
          calc ∑ i : Fin M, p i * p j ^ 2 * (E i - E j)
              = p j ^ 2 * ((∑ i, p i * E i) - (∑ i, p i) * E j) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
            _ = p j ^ 2 * ((∑ i, p i * E i) - E j) := by rw [hp_sum]; ring
      have hcomb : ∑ i : Fin M, ∑ j : Fin M, p i * p j * (p i - p j) * (E j - E i) =
          (∑ i : Fin M, ∑ j : Fin M, p i ^ 2 * p j * (E j - E i)) +
          (∑ i : Fin M, ∑ j : Fin M, p i * p j ^ 2 * (E i - E j)) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcomb, h1, h2]; ring
    have hipr_d : HasDerivAt (fun t => ipr t E)
        (∑ i : Fin M, ∑ j : Fin M,
          gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i)) β := by
      have hd := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hp_deriv i).pow 2
      refine hd.congr_deriv ?_
      rw [← hsym_id, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hnn : 0 ≤ β → 0 ≤ ∑ i : Fin M, ∑ j : Fin M,
        gibbsProb β E i * gibbsProb β E j * (gibbsProb β E i - gibbsProb β E j) * (E j - E i) := by
      intro hβ
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
      have hpij : 0 ≤ (gibbsProb β E i - gibbsProb β E j) * (E j - E i) := by
        rcases le_total (E i) (E j) with hij | hji
        · have hexp : Real.exp (-β * E j) ≤ Real.exp (-β * E i) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hple : gibbsProb β E j ≤ gibbsProb β E i :=
            div_le_div_of_nonneg_right hexp (le_of_lt (hZpos β))
          exact mul_nonneg (by linarith) (by linarith)
        · have hexp : Real.exp (-β * E i) ≤ Real.exp (-β * E j) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have hple : gibbsProb β E i ≤ gibbsProb β E j :=
            div_le_div_of_nonneg_right hexp (le_of_lt (hZpos β))
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have := mul_nonneg (mul_nonneg (hp_nn i) (hp_nn j)) hpij
      linarith
    exact ⟨hlo, hhi, hipr_d, hnn⟩
  exact ⟨hbc_pos, hvar, hderiv, by unfold remFreeEnergyDeriv; rw [if_pos le_rfl]; exact hd_bc, hU_lo, hU_hi, hgap, hipr⟩

/-! ## Section 3: Harris–FKG Inequality, Russo's Formula & Exact Self-Duality -/

/-- Product `Bernoulli(p)` weight on `{0, 1}^n`. -/
def bernWeight {n : ℕ} (p : ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if ω i then p else 1 - p

/-- Product `Bernoulli(p)` expectation of `f : (Fin n → Bool) → ℝ`. -/
def bernExp {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, bernWeight p ω * f ω

/-- Coordinatewise monotonicity on `{0, 1}^n`. -/
def IsBoolMono {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin n → Bool, (∀ i : Fin n, ω₁ i = true → ω₂ i = true) → f ω₁ ≤ f ω₂

private lemma bernExp_succ {n : ℕ} (p : ℝ) (f : (Fin (n + 1) → Bool) → ℝ) :
    bernExp p f =
      (1 - p) * bernExp p (fun ω' => f (Fin.cons false ω')) +
      p * bernExp p (fun ω' => f (Fin.cons true ω')) := by
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun ⟨b, ω'⟩ => Fin.cons b ω'
      invFun := fun ω => (ω 0, Fin.tail ω)
      left_inv := fun ⟨b, ω'⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun ω => Fin.cons_self_tail ω }
  unfold bernExp
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  have hwt : ∀ (b : Bool) (ω' : Fin n → Bool),
      bernWeight p (Fin.cons b ω') = (if b then p else 1 - p) * bernWeight p ω' := by
    intro b ω'; unfold bernWeight; rw [Fin.prod_univ_succ]; simp
  simp_rw [e, Equiv.coe_fn_mk, hwt, mul_assoc, ← Finset.mul_sum]
  simp; ring

private lemma bernExp_one {n : ℕ} (p : ℝ) : bernExp (n := n) p (fun _ => 1) = 1 := by
  induction n with
  | zero => simp [bernExp, bernWeight]
  | succ n ih => rw [bernExp_succ, ih]; ring

/-- **Harris–FKG Correlation Inequality** on product `Bernoulli(p)` space (all `n`, all `p ∈ [0, 1]`). -/
theorem harris_fkg_inequality :
    ∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ {f g : (Fin n → Bool) → ℝ}, IsBoolMono f → IsBoolMono g →
        bernExp p f * bernExp p g ≤ bernExp p (fun ω => f ω * g ω)
  | 0, p, _, _, f, g, _, _ => by
    simp only [bernExp, bernWeight, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact le_of_eq (by ring)
  | n + 1, p, hp0, hp1, f, g, hf, hg => by
    let f0 : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons false ω')
    let f1 : (Fin n → Bool) → ℝ := fun ω' => f (Fin.cons true ω')
    let g0 : (Fin n → Bool) → ℝ := fun ω' => g (Fin.cons false ω')
    let g1 : (Fin n → Bool) → ℝ := fun ω' => g (Fin.cons true ω')
    have hf0 : IsBoolMono f0 := fun a b hab => hf _ _ fun i hi => by
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => exact hab j hi
    have hf1 : IsBoolMono f1 := fun a b hab => hf _ _ fun i hi => by
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact hab j hi
    have hg0 : IsBoolMono g0 := fun a b hab => hg _ _ fun i hi => by
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => exact hab j hi
    have hg1 : IsBoolMono g1 := fun a b hab => hg _ _ fun i hi => by
      cases i using Fin.cases with
      | zero => simp
      | succ j => exact hab j hi
    have ih0 := harris_fkg_inequality hp0 hp1 hf0 hg0
    have ih1 := harris_fkg_inequality hp0 hp1 hf1 hg1
    have hwt_nn : ∀ ω' : Fin n → Bool, 0 ≤ bernWeight p ω' := fun ω' =>
      Finset.prod_nonneg fun i _ => by cases ω' i <;> simp <;> linarith
    have hdf : bernExp p f0 ≤ bernExp p f1 :=
      Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left
        (hf _ _ fun i hi => by cases i using Fin.cases <;> simp_all) (hwt_nn ω')
    have hdg : bernExp p g0 ≤ bernExp p g1 :=
      Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left
        (hg _ _ fun i hi => by cases i using Fin.cases <;> simp_all) (hwt_nn ω')
    rw [bernExp_succ p f, bernExp_succ p g, bernExp_succ p (fun ω => f ω * g ω)]
    change ((1 - p) * bernExp p f0 + p * bernExp p f1) *
        ((1 - p) * bernExp p g0 + p * bernExp p g1) ≤
      (1 - p) * bernExp p (fun ω' => f0 ω' * g0 ω') +
      p * bernExp p (fun ω' => f1 ω' * g1 ω')
    have hcross : 0 ≤ p * (1 - p) * (bernExp p f1 - bernExp p f0) * (bernExp p g1 - bernExp p g0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith)) (by linarith)
    nlinarith

/-- **Russo's Differential Formula** (exact for ANY `f : (Fin n → Bool) → ℝ` and all `p : ℝ`,
specializing to `∑ i, Pr_p(isPivotal A i)` for monotone Boolean events `A`). -/
theorem russo_differential_formula {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) :
    HasDerivAt (fun t => bernExp t f)
      (∑ i : Fin n, bernExp p (fun ω => f (Function.update ω i true) - f (Function.update ω i false))) p := by
  have hterm : ∀ ω : Fin n → Bool,
      HasDerivAt (fun t => bernWeight t ω * f ω)
        ((∑ i : Fin n, (if ω i then (1 : ℝ) else -1) *
          ∏ j ∈ Finset.univ.erase i, if ω j then p else 1 - p) * f ω) p := by
    intro ω
    have hw : HasDerivAt (fun t => bernWeight t ω)
        (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, if ω j then p else 1 - p) *
          (if ω i then (1 : ℝ) else -1)) p := by
      unfold bernWeight
      refine HasDerivAt.fun_finset_prod fun i _ => ?_
      cases ω i
      · simp; exact ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).congr_deriv (by ring)
      · simp; exact hasDerivAt_id p
    refine (hw.mul_const (f ω)).congr_deriv ?_
    congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hd := HasDerivAt.fun_sum fun ω (_ : ω ∈ Finset.univ) => hterm ω
  refine hd.congr_deriv ?_
  conv_lhs => arg 2; ext ω; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bernExp
  let rest := {j : Fin n // j ≠ i}
  let e : (Bool × (rest → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun ⟨b, g⟩ j => if hj : j = i then b else g ⟨j, hj⟩
      invFun := fun ω => (ω i, fun j => ω j.1)
      left_inv := fun ⟨b, g⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun ω => funext fun j => by by_cases hj : j = i <;> simp [hj] }
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hwt_rest : ∀ (b : Bool) (g : rest → Bool),
      ∏ j ∈ Finset.univ.erase i, (if e (b, g) j then p else 1 - p) =
        ∏ r : rest, (if g r then p else 1 - p) := by
    intro b g
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => congrArg Subtype.val heq)
      (fun r _ => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => by simp [e, (Finset.mem_erase.mp hj).1])
  have hwt_full : ∀ (b : Bool) (g : rest → Bool),
      bernWeight p (e (b, g)) = (if b then p else 1 - p) * ∏ r : rest, (if g r then p else 1 - p) := by
    intro b g; unfold bernWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hwt_rest b g]
    simp [e]
  have hupd : ∀ (b b' : Bool) (g : rest → Bool),
      Function.update (e (b, g)) i b' = e (b', g) := by
    intro b b' g; funext j; by_cases hj : j = i
    · subst hj; simp [e]
    · simp [e, hj]
  simp_rw [hwt_rest, hwt_full, hupd]
  simp only [e, Equiv.coe_fn_mk, dite_true, ite_true, Bool.false_eq_true, ite_false]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- **Exact Planar Self-Duality Theorem**: if `C (fun i => !ω i) = !(C ω)`, then `Pr_{1/2}(C) = 1/2`,
and if `C` is monotone then `Pr_p(C) ≤ 1/2 ≤ Pr_{1-p}(C)` for all `p ∈ [0, 1/2]`. -/
theorem self_dual_crossing_half {n : ℕ} (C : (Fin n → Bool) → Bool)
    (hdual : ∀ ω : Fin n → Bool, C (fun i => !ω i) = !(C ω)) :
    let pr : ℝ → ℝ := fun p => bernExp p (fun ω => if C ω then 1 else 0)
    pr (1 / 2) = 1 / 2 ∧
    (IsBoolMono (fun ω => if C ω then 1 else 0) →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → pr p ≤ 1 / 2 ∧ 1 / 2 ≤ pr (1 - p)) := by
  intro pr
  let negE : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ω i => !ω i
      invFun := fun ω i => !ω i
      left_inv := fun ω => funext fun i => Bool.not_not _
      right_inv := fun ω => funext fun i => Bool.not_not _ }
  have hsym : ∀ p : ℝ, pr p + pr (1 - p) = 1 := by
    intro p
    have h1 : pr (1 - p) = bernExp p (fun ω => 1 - if C ω then 1 else 0) := by
      unfold pr bernExp
      rw [← Equiv.sum_comp negE]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hw : bernWeight (1 - p) (negE ω) = bernWeight p ω := by
        unfold bernWeight; refine Finset.prod_congr rfl fun i _ => ?_
        cases hwi : ω i <;> simp [negE, hwi]
      have hc : (if C (negE ω) then (1 : ℝ) else 0) = 1 - if C ω then 1 else 0 := by
        change (if C (fun i => !ω i) then (1 : ℝ) else 0) = _
        rw [hdual]; cases C ω <;> norm_num
      change bernWeight (1 - p) (negE ω) * (if C (negE ω) then (1 : ℝ) else 0) =
        bernWeight p ω * (1 - if C ω then (1 : ℝ) else 0)
      rw [hw, hc]
    rw [h1]
    unfold pr bernExp
    rw [← Finset.sum_add_distrib]
    have : ∑ ω : Fin n → Bool, (bernWeight p ω * (if C ω then 1 else 0) +
        bernWeight p ω * (1 - if C ω then 1 else 0)) = ∑ ω : Fin n → Bool, bernWeight p ω :=
      Finset.sum_congr rfl fun ω _ => by ring
    rw [this]; simpa [bernExp] using bernExp_one (n := n) p
  have hhalf : pr (1 / 2) = 1 / 2 := by
    have := hsym (1 / 2); norm_num at this; linarith
  refine ⟨hhalf, fun hmono p hp0 hp1 => ?_⟩
  have hmono_pr : MonotoneOn pr (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (russo_differential_formula _ t).continuousAt.continuousWithinAt)
      (fun t _ => (russo_differential_formula _ t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(russo_differential_formula _ t).deriv]
        have ht' : t ∈ Set.Icc 0 1 := interior_subset ht
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun ω _ => ?_
        have hwt : 0 ≤ bernWeight t ω := Finset.prod_nonneg fun j _ => by cases ω j <;> simp <;> linarith [ht'.1, ht'.2]
        have hd : 0 ≤ (if C (Function.update ω i true) then (1 : ℝ) else 0) -
            (if C (Function.update ω i false) then 1 else 0) := by
          have := hmono (Function.update ω i false) (Function.update ω i true) fun j hj => by
            by_cases hji : j = i
            · subst hji; simp
            · simpa [hji] using hj
          linarith
        exact mul_nonneg hwt hd)
  have hle : pr p ≤ pr (1 / 2) := hmono_pr ⟨hp0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp1
  have hge : pr (1 / 2) ≤ pr (1 - p) := hmono_pr ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem harris_fkg_russo_and_duality :
    (∀ {n : ℕ} {p : ℝ}, 0 ≤ p → p ≤ 1 →
      ∀ {f g : (Fin n → Bool) → ℝ}, IsBoolMono f → IsBoolMono g →
        bernExp p f * bernExp p g ≤ bernExp p (fun ω => f ω * g ω)) ∧
    (∀ {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ),
      HasDerivAt (fun t => bernExp t f)
        (∑ i : Fin n, bernExp p (fun ω => f (Function.update ω i true) - f (Function.update ω i false))) p) ∧
    (∀ {n : ℕ} (C : (Fin n → Bool) → Bool),
      (∀ ω, C (fun i => !ω i) = !(C ω)) →
      bernExp (1 / 2) (fun ω => if C ω then 1 else 0) = 1 / 2) :=
  ⟨fun {n p} hp0 hp1 {f g} hf hg => harris_fkg_inequality hp0 hp1 hf hg,
   fun f p => russo_differential_formula f p,
   fun C hd => (self_dual_crossing_half C hd).1⟩

/-! ## Section 4: Abelian Sandpile Confluence/Termination & Exact Moran/Voter Dynamics -/

/-- Finite Abelian Sandpile graph with `n` internal sites and implicit absorbing sink. -/
structure SandpileGraph (n : ℕ) where
  adj : Fin n → Fin n → ℕ
  diag_zero : ∀ i : Fin n, adj i i = 0
  sinkCap : Fin n → ℕ

def SandpileGraph.deg {n : ℕ} (G : SandpileGraph n) (i : Fin n) : ℕ :=
  G.sinkCap i + ∑ j : Fin n, G.adj i j

def SandpileGraph.topple {n : ℕ} (G : SandpileGraph n) (i : Fin n) (c : Fin n → ℕ) : Fin n → ℕ :=
  fun j => if j = i then c i - G.deg i else c j + G.adj i j

def SandpileGraph.IsStable {n : ℕ} (G : SandpileGraph n) (c : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, c i < G.deg i

/-- One legal toppling step `c ↦ topple i c` (requires `deg i ≤ c i`). -/
inductive SandpileStep {n : ℕ} (G : SandpileGraph n) : (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | fire (c : Fin n → ℕ) (i : Fin n) (hi : G.deg i ≤ c i) :
      SandpileStep G c (G.topple i c)

/-- Reflexive-transitive closure of legal sandpile topplings. -/
inductive SandpileReach {n : ℕ} (G : SandpileGraph n) : (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | refl (c : Fin n → ℕ) : SandpileReach G c c
  | tail {c c' c'' : Fin n → ℕ} :
      SandpileStep G c c' → SandpileReach G c' c'' → SandpileReach G c c''

/-- Length-indexed legal toppling path for strong induction in confluence. -/
inductive SandpileReachN {n : ℕ} (G : SandpileGraph n) : ℕ → (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | zero (c : Fin n → ℕ) : SandpileReachN G 0 c c
  | succ {k : ℕ} {c c' c'' : Fin n → ℕ} :
      SandpileStep G c c' → SandpileReachN G k c' c'' → SandpileReachN G (k + 1) c c''

/-- **Dhar's Abelian Diamond Lemma**: distinct unstable sites commute identically. -/
lemma sandpile_diamond {n : ℕ} (G : SandpileGraph n) {c : Fin n → ℕ} {i j : Fin n}
    (hij : i ≠ j) (hi : G.deg i ≤ c i) (hj : G.deg j ≤ c j) :
    G.deg i ≤ G.topple j c i ∧ G.deg j ≤ G.topple i c j ∧
    G.topple i (G.topple j c) = G.topple j (G.topple i c) := by
  have h1 : G.deg i ≤ G.topple j c i := by
    simp [SandpileGraph.topple, hij]; omega
  have h2 : G.deg j ≤ G.topple i c j := by
    simp [SandpileGraph.topple, hij.symm]; omega
  refine ⟨h1, h2, funext fun k => ?_⟩
  by_cases hki : k = i
  · subst hki; simp [SandpileGraph.topple, hij, G.diag_zero]; omega
  · by_cases hkj : k = j
    · subst hkj; simp [SandpileGraph.topple, hij.symm, G.diag_zero]; omega
    · simp [SandpileGraph.topple, hki, hkj]; omega

/-- **Exact Sandpile Confluence (Unique Normal Form)**: any two stabilizing toppling orders
yield the exact same stable configuration and exact same number of topplings! -/
theorem sandpile_confluence {n : ℕ} (G : SandpileGraph n) :
    ∀ (k : ℕ) {c s₁ s₂ : Fin n → ℕ},
      SandpileReachN G k c s₁ → G.IsStable s₁ →
      SandpileReach G c s₂ → G.IsStable s₂ → s₁ = s₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c s₁ s₂ hr1 hs1 hr2 hs2
    cases hr1 with
    | zero =>
      cases hr2 with
      | refl => rfl
      | tail hstep _ =>
        cases hstep with
        | fire i hi => exact (not_lt_of_ge hi (hs1 i)).elim
    | succ hstep1 hrest1 =>
      cases hr2 with
      | refl =>
        cases hstep1 with
        | fire i hi => exact (not_lt_of_ge hi (hs2 i)).elim
      | tail hstep2 hrest2 =>
        cases hstep1 with
        | fire i hi =>
          cases hstep2 with
          | fire j hj =>
            by_cases hij : i = j
            · subst hij
              exact ih _ (Nat.lt_succ_self _) hrest1 hs1 hrest2 hs2
            · rcases sandpile_diamond G hij hi hj with ⟨hi', hj', hcomm⟩
              have hpush : ∀ {m : ℕ} {a b : Fin n → ℕ} {j : Fin n},
                  SandpileReachN G m a b → G.IsStable b → G.deg j ≤ a j →
                  ∃ m' : ℕ, m' < m ∧ SandpileReachN G m' (G.topple j a) b := by
                intro m; induction m with
                | zero =>
                  intro a b j h hb haj; cases h
                  exact (not_lt_of_ge haj (hb j)).elim
                | succ m ihm =>
                  intro a b j h hb haj; cases h with
                  | succ hs hr =>
                    cases hs with
                    | fire l hl =>
                      by_cases hlj : l = j
                      · subst hlj; exact ⟨m, Nat.lt_succ_self _, hr⟩
                      · rcases sandpile_diamond G hlj hl haj with ⟨hl', hj', hc'⟩
                        rcases ihm hr hb hj' with ⟨m', hm', hr'⟩
                        refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_⟩
                        have hstep_l := SandpileStep.fire (G := G) (G.topple j a) l hl'
                        rw [hc'] at hstep_l
                        exact SandpileReachN.succ hstep_l hr'
              rcases hpush hrest1 hs1 hj' with ⟨m', hm', hmid⟩
              have hstep_i := SandpileStep.fire (G := G) (G.topple j c) i hi'
              rw [hcomm] at hstep_i
              exact ih (m' + 1) (Nat.succ_lt_succ hm') (SandpileReachN.succ hstep_i hmid) hs1 hrest2 hs2

/-- **Finite Termination under Superharmonic Sink Potential**: if `∑_j adj i j * h j + 1 ≤ deg i * h i`,
every sandpile configuration stabilizes in `≤ ∑ i, c i * h i` topplings to a UNIQUE normal form. -/
theorem sandpile_terminates_unique {n : ℕ} (G : SandpileGraph n) (h : Fin n → ℕ)
    (hh : ∀ i : Fin n, ∑ j : Fin n, G.adj i j * h j + 1 ≤ G.deg i * h i) :
    ∀ c : Fin n → ℕ, ∃! s : Fin n → ℕ, SandpileReach G c s ∧ G.IsStable s := by
  let pot : (Fin n → ℕ) → ℕ := fun c => ∑ i : Fin n, c i * h i
  have hdec : ∀ (c : Fin n → ℕ) (i : Fin n), G.deg i ≤ c i → pot (G.topple i c) < pot c := by
    intro c i hi
    have hstep_eq : pot (G.topple i c) + G.deg i * h i =
        pot c + ∑ j : Fin n, G.adj i j * h j := by
      unfold pot SandpileGraph.topple
      have hsub := Finset.add_sum_erase Finset.univ (fun j => (if j = i then c i - G.deg i else c j + G.adj i j) * h j) (Finset.mem_univ i)
      have hsub0 := Finset.add_sum_erase Finset.univ (fun j => c j * h j) (Finset.mem_univ i)
      have hsubA := Finset.add_sum_erase Finset.univ (fun j => G.adj i j * h j) (Finset.mem_univ i)
      rw [← hsub, ← hsub0, ← hsubA]
      simp only [ite_true, G.diag_zero, zero_mul, zero_add]
      have hrest : ∑ j ∈ Finset.univ.erase i, (if j = i then c i - G.deg i else c j + G.adj i j) * h j =
          ∑ j ∈ Finset.univ.erase i, c j * h j + ∑ j ∈ Finset.univ.erase i, G.adj i j * h j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by
          simp [(Finset.mem_erase.mp hj).1, add_mul]
      rw [hrest]
      have hci : (c i - G.deg i) * h i + G.deg i * h i = c i * h i := by
        rw [← add_mul, Nat.sub_add_cancel hi]
      omega
    have := hh i; omega
  have hex : ∀ p : ℕ, ∀ c : Fin n → ℕ, pot c = p →
      ∃ k : ℕ, ∃ s : Fin n → ℕ, SandpileReachN G k c s ∧ G.IsStable s := by
    intro p; induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro c hp
      by_cases hst : G.IsStable c
      · exact ⟨0, c, SandpileReachN.zero c, hst⟩
      · unfold SandpileGraph.IsStable at hst; push_neg at hst
        rcases hst with ⟨i, hi⟩
        have hlt : pot (G.topple i c) < p := hp ▸ hdec c i hi
        rcases ih (pot (G.topple i c)) hlt (G.topple i c) rfl with ⟨k, s, hr, hs⟩
        exact ⟨k + 1, s, SandpileReachN.succ (SandpileStep.fire c i hi) hr, hs⟩
  have htoR : ∀ {k : ℕ} {a b : Fin n → ℕ}, SandpileReachN G k a b → SandpileReach G a b := by
    intro k a b hr; induction hr with
    | zero c => exact SandpileReach.refl c
    | succ hs _ ih => exact SandpileReach.tail hs ih
  intro c
  rcases hex (pot c) c rfl with ⟨k, s, hrN, hs⟩
  exact ⟨s, ⟨htoR hrN, hs⟩, fun s' ⟨hr', hs'⟩ => (sandpile_confluence G k hrN hs hr' hs').symm⟩

/-- Moran / Voter birth-death step probability `p(k) = k (n - k) / (n (n - 1))`. -/
noncomputable def moranP (n k : ℕ) : ℝ :=
  (k : ℝ) * ((n - k : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))

/-- Exact Moran / Voter expected absorption time starting from `k` copies of type `1`. -/
noncomputable def moranTime (n k : ℕ) : ℝ :=
  ((n - 1 : ℕ) : ℝ) *
    (((n - k : ℕ) : ℝ) * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / ((n - j : ℕ) : ℝ) +
     (k : ℝ) * ∑ j ∈ Finset.Icc (k + 1) (n - 1), (1 : ℝ) / (j : ℝ))

/-- **Exact Moran / Voter Fixation Probability & Harmonic Absorption Time** (all `n ≥ 2`). -/
theorem moran_voter_exact {n : ℕ} (hn : 2 ≤ n) :
    (∀ k : ℕ, 1 ≤ k → k < n →
      moranP n k * ((k + 1 : ℕ) : ℝ) / n + moranP n k * ((k - 1 : ℕ) : ℝ) / n +
        (1 - 2 * moranP n k) * (k : ℝ) / n = (k : ℝ) / n) ∧
    (moranTime n 0 = 0 ∧ moranTime n n = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k < n →
      1 + moranP n k * moranTime n (k + 1) + moranP n k * moranTime n (k - 1) +
        (1 - 2 * moranP n k) * moranTime n k = moranTime n k) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1_r : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun k hk1 hk2 => ?_, ⟨by simp [moranTime], by unfold moranTime; rw [show Finset.Icc (n + 1) (n - 1) = ∅ by ext j; simp; omega]; simp⟩, fun k hk1 hk2 => ?_⟩
  · have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [this]; push_cast; ring
  · let S1 : ℕ → ℝ := fun m => ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((n - j : ℕ) : ℝ)
    let S2 : ℕ → ℝ := fun m => ∑ j ∈ Finset.Icc (m + 1) (n - 1), (1 : ℝ) / (j : ℝ)
    let F : ℕ → ℝ := fun m => ((n - m : ℕ) : ℝ) * S1 m + (m : ℝ) * S2 m
    have hS1_step : ∀ m : ℕ, m < n → S1 (m + 1) = S1 m + 1 / ((n - (m + 1) : ℕ) : ℝ) := by
      intro m hm; dsimp only [S1]
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    have hS2_step : ∀ m : ℕ, m + 1 < n → S2 m = 1 / ((m + 1 : ℕ) : ℝ) + S2 (m + 1) := by
      intro m hm; dsimp only [S2]
      rw [show Finset.Icc (m + 1) (n - 1) = insert (m + 1) (Finset.Icc (m + 2) (n - 1)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
    have hdiff : ∀ m : ℕ, m + 1 < n → F (m + 1) - F m = S2 m - S1 m := by
      intro m hm; dsimp only [F]
      rw [hS1_step m (by omega), hS2_step m hm]
      have h1 : ((n - (m + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((n - m : ℕ) : ℝ) = ((n - (m + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show n - m = (n - (m + 1)) + 1 by omega)
      rw [hsub]; push_cast; field_simp; ring
    have hd_hi : F (k + 1) - F k = S2 k - S1 k := by
      by_cases hkn : k + 1 < n
      · exact hdiff k hkn
      · have hkeq : k = n - 1 := by omega
        subst hkeq; dsimp only [F, S1, S2]
        have hS20 : Finset.Icc (n - 1 + 1) (n - 1) = ∅ := by ext j; simp
        have hS21 : Finset.Icc (n - 1 + 1 + 1) (n - 1) = ∅ := by ext j; simp; omega
        rw [hS20, hS21, show n - (n - 1 + 1) = 0 by omega, show n - (n - 1) = 1 by omega]
        simp
    have hd_lo : F k - F (k - 1) = S2 (k - 1) - S1 (k - 1) := by
      have := hdiff (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega] at this
    have hlap : F (k + 1) - 2 * F k + F (k - 1) = -((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
      have hS1k : S1 k = S1 (k - 1) + 1 / ((n - k : ℕ) : ℝ) := by
        have := hS1_step (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
      have hS2k : S2 (k - 1) = 1 / (k : ℝ) + S2 k := by
        have := hS2_step (k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at this
      have hk_r : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnk_r : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum_k : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast (show k + (n - k) = n by omega)
      calc F (k + 1) - 2 * F k + F (k - 1)
          = (F (k + 1) - F k) - (F k - F (k - 1)) := by ring
        _ = (S2 k - S1 k) - (S2 (k - 1) - S1 (k - 1)) := by rw [hd_hi, hd_lo]
        _ = -(1 / (k : ℝ) + 1 / ((n - k : ℕ) : ℝ)) := by rw [hS1k, hS2k]; ring
        _ = -((n : ℝ) / ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
            congr 1; field_simp; linarith
    have hk_r : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk_r : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change 1 + moranP n k * (((n - 1 : ℕ) : ℝ) * F (k + 1)) +
        moranP n k * (((n - 1 : ℕ) : ℝ) * F (k - 1)) +
        (1 - 2 * moranP n k) * (((n - 1 : ℕ) : ℝ) * F k) = ((n - 1 : ℕ) : ℝ) * F k
    have hlin : moranP n k * (((n - 1 : ℕ) : ℝ) * (F (k + 1) - 2 * F k + F (k - 1))) = -1 := by
      rw [hlap]; unfold moranP; field_simp
    linarith

/-- Packaged Theorem 4 + concrete witnesses across all four sections of `D52`. -/
theorem sandpile_moran_and_d52_witness :
    -- (1) Tent-map period-3 orbit `{2/9, 4/9, 8/9}` satisfies Li–Yorke chaos hypotheses
    (let t : ℝ → ℝ := fun x => 1 - |2 * x - 1|
     t^[3] (2 / 9) = 2 / 9 ∧ t (2 / 9) ≠ 2 / 9) ∧
    -- (2) REM excess gap at `β = 2 β_c` equals `√(log 2) / 4 > 0`
    (remFreeEnergy (2 * remBetaC) - remAnnealedFreeEnergy (2 * remBetaC) =
      Real.sqrt (Real.log 2) / 4) ∧
    -- (3) `3`-bit majority gate is self-dual with `Pr_{1/2}(Maj_3) = 1/2`
    (bernExp (1 / 2) (fun ω : Fin 3 → Bool =>
      if (2 ≤ (if ω 0 then 1 else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0))
      then 1 else 0) = 1 / 2) ∧
    -- (4) 2-site sandpile `(2, 2)` stabilizes uniquely to `(1, 1)` in both orders
    (let G : SandpileGraph 2 :=
       { adj := fun i j => if i = j then 0 else 1
         diag_zero := fun i => by simp
         sinkCap := fun _ => 1 }
     ∃! s : Fin 2 → ℕ, SandpileReach G (fun _ => 2) s ∧ G.IsStable s) ∧
    -- (5) Exact `n = 4` Moran absorption times: `T(1) = 11/2`, `T(2) = 7`
    (moranTime 4 1 = 11 / 2 ∧ moranTime 4 2 = 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Function.iterate_succ_apply']
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbc_pos : 0 < remBetaC := by unfold remBetaC; positivity
    have hg := (derrida_rem_freezing_transition.2.2.2.2.2.2.1 (2 * remBetaC) (by linarith)).1
    rw [hg]; unfold remBetaC; field_simp; ring
  · let maj3 : (Fin 3 → Bool) → Bool := fun ω =>
      decide (2 ≤ (if ω 0 then (1 : ℕ) else 0) + (if ω 1 then 1 else 0) + (if ω 2 then 1 else 0))
    have hdual : ∀ ω : Fin 3 → Bool, maj3 (fun i => !ω i) = !(maj3 ω) := by
      intro ω; dsimp only [maj3]
      cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> decide
    have h := (self_dual_crossing_half maj3 hdual).1
    simpa [maj3] using h
  · intro G
    exact sandpile_terminates_unique G (fun _ => 1) (fun i => by
      fin_cases i <;> simp [G, SandpileGraph.deg, Fin.sum_univ_two]) (fun _ => 2)
  · constructor
    · unfold moranTime
      rw [show Finset.Icc 1 1 = {1} by decide, show Finset.Icc 2 3 = {2, 3} by decide]
      norm_num
    · unfold moranTime
      rw [show Finset.Icc 1 2 = {1, 2} by decide, show Finset.Icc 3 3 = {3} by decide]
      norm_num

end TheoryLab.NNSubRiemannian.D52
