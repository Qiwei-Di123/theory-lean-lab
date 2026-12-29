import Mathlib

/-!
# M52 (`M-17` | NEW Level-2 Frontier: Extremal Combinatorics, Probabilistic Method & Polynomial Method)

Opens brand-new Level-2 frontier **`M-17`** (**235th Lean file** — opening Tier-17!), formalizing
seven pillars of extremal combinatorics, the probabilistic method, and the algebraic/polynomial
method over finite graphs, set systems, probability spaces, and multivariate polynomial rings:

1. **Turán's Theorem, Mantel's Theorem, LYM Inequality & Sperner's Theorem
   (`turan_mantel_and_sperner_lym`)**:
   - **Turán's Theorem** (all `n`, all `r ≥ 1`): every `K_{r+1}`-free simple graph on `Fin n`
     satisfies `e(G) ≤ e(T(n, r))`, where `T(n, r)` is the complete balanced `r`-partite Turán
     graph (`u.val % r ≠ v.val % r`), which is itself `K_{r+1}`-free (exact tightness!).
     Also proves the exact quadratic variance law `2 e(T(n, r)) + ∑_i a_i² = n²` and the classical
     real bound `e(G) ≤ (1 - 1/r) n² / 2`.
   - **Mantel's Theorem** (`r = 2`): every triangle-free graph on `Fin n` satisfies
     `e(G) ≤ n² / 4` (floor division), attained tightly by `T(n, 2) = K_{⌊n/2⌋, ⌈n/2⌉}`.
   - **LYM Inequality** & **Sperner's Theorem**: every antichain `ℱ ⊆ 2^{Fin n}` satisfies
     `∑_{A ∈ ℱ} 1 / C(n, |A|) ≤ 1` (via maximal-chain permutation counting) and
     `|ℱ| ≤ C(n, ⌊n/2⌋)`, attained tightly by the middle layer `{A | |A| = n / 2}`.

2. **Erdős–Ko–Rado Theorem, Ramsey `R(3, 3) = 6` & Erdős (1947) Probabilistic Lower Bound
   (`erdos_ko_rado_and_ramsey_bounds`)**:
   - **Erdős–Ko–Rado Theorem** (all `k ≥ 1`, `n ≥ 2k`): every `k`-uniform intersecting family
     `ℱ ⊆ 2^{Fin n}` satisfies `|ℱ| ≤ C(n - 1, k - 1)` via Katona's cyclic permutation
     double-counting proof, attained tightly by the star family `{A | |A| = k ∧ 0 ∈ A}`.
   - **Ramsey `R(3, 3) = 6`**: every simple graph on `Fin n` (`n ≥ 6`) contains either a `3`-clique
     or a `3`-independent set, whereas `C₅` on `Fin 5` contains neither (`IsRamsey33 n ↔ 6 ≤ n`).
   - **Erdős (1947) Probabilistic Lower Bound**: exact finite-graph union bound
     `C(n, k) · 2 < 2^{C(k, 2)} → ∃ G` with no `k`-clique and no `k`-independent set, yielding
     `R(k, k) > ⌊2^{(k - 1) / 2}⌋` (and hence `> 2^{k / 2 - 1}`) for ALL `k ≥ 3`.

3. **Lopsided Asymmetric & Symmetric Lovász Local Lemma + Schwartz–Zippel Lemma
   (`lovasz_local_lemma_and_schwartz_zippel`)**:
   - **Asymmetric (Lopsided) Lovász Local Lemma**: on any finite probability space `(Ω, p)`, if
     each bad event `A_i` has `Pr[A_i ∩ ⋂_{j ∈ S} A_jᶜ] ≤ Pr[A_i] Pr[⋂_{j ∈ S} A_jᶜ]` for all `S`
     disjoint from `{i} ∪ Γ(i)` and `Pr[A_i] ≤ x_i ∏_{j ∈ Γ(i)} (1 - x_j)` (`0 ≤ x_i < 1`), then
     `Pr[⋂_i A_iᶜ] ≥ ∏_i (1 - x_i) > 0`.
   - **Symmetric LLL**: if `|Γ(i)| ≤ d`, `Pr[A_i] ≤ p_max`, and `e · p_max · (d + 1) ≤ 1`, then
     `Pr[⋂_i A_iᶜ] > 0`.
   - **Schwartz–Zippel Lemma** (over ANY integral domain `K` and ANY `n : ℕ`): every nonzero
     `p : MvPolynomial (Fin n) K` of total degree `≤ d` vanishes on at most `d · |S|^{n - 1}`
     points of `S^n` (proved cleanly via variable-peeling `peelVar` + `Polynomial.card_roots'`),
     with the Polynomial Identity Testing (PIT) probability & nonvanishing corollary.

4. **Concrete Witnesses (`extremal_prob_poly_m52_witness`)**:
   - Turán `T(6, 2) = 9` (`K₃`-free) and `T(6, 3) = 12` (`K₄`-free).
   - Sperner `n = 4` middle-layer antichain of size `6 = C(4, 2)`.
   - EKR `n = 5, k = 2` star family of size `4 = C(4, 1)`.
   - `C₅` witness for `R(3, 3) > 5` paired with `R(3, 3) ≤ 6`.
   - Erdős probabilistic witness `k = 4, n = 6` (`C(6, 4) · 2 = 30 < 64 = 2⁶`, proving `R(4, 4) ≥ 7`).
   - Schwartz–Zippel check for `p = X₀ X₁ - 1 ∈ (ZMod 5)[X₀, X₁]`: exact zero count `4 ≤ 2 · 5 = 10`.
-/

namespace TheoryLab.NNSubRiemannian.M52

open scoped BigOperators

/-! ## Section 1: Graphs, Turán's Theorem, Mantel's Theorem, LYM & Sperner -/

/-- A `k`-clique in a simple graph on `Fin n`. -/
def IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (s : Finset (Fin n)) : Prop :=
  s.card = k ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v

/-- `G` contains no `k`-clique. -/
def IsCliqueFree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), ¬ IsClique G k s

/-- A `k`-independent set in a simple graph on `Fin n`. -/
def IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (s : Finset (Fin n)) : Prop :=
  s.card = k ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ G.Adj u v

/-- `G` contains no `k`-independent set. -/
def IsIndepFree {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ s : Finset (Fin n), ¬ IsIndepSet G k s

/-- Number of undirected edges of a simple graph on `Fin n`, counted via `u < v`. -/
def numEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

/-- Number of undirected edges of `G` with both endpoints in `S`. -/
def numEdgesOn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card

/-- Number of unordered pairs of distinct vertices in `Fin n` (equals `n * (n - 1) / 2`). -/
private lemma card_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n * (n - 1) / 2 := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2)
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hswap :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hunion :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2) ∪
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim ne_of_lt (fun h' => (ne_of_lt h').symm), ne_iff_lt_or_gt.mp⟩
  have hdiag :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).card +
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n * n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1 = p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    simpa [add_comm] using this
  have heq : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
    have : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro u _; exact ⟨(u, u), by simp, rfl⟩
    simpa using this
  have h2 : 2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card =
      n * (n - 1) := by
    have hsum :
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).card =
        2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]
    rw [hsum, heq] at hdiag
    cases n with
    | zero =>
      simp only [Nat.zero_eq, zero_mul, add_zero] at hdiag ⊢
      have h0 : ((Finset.univ : Finset (Fin 0 × Fin 0)).filter fun p => p.1 < p.2).card = 0 := by
        simp
      simp [h0]
    | succ m =>
      have hm : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      rw [Nat.add_sub_cancel]
      omega
  omega

/-- Number of ordered `<`-pairs inside a subset `S` equals `|S| * (|S| - 1) / 2`. -/
private lemma card_lt_pairs_on {n : ℕ} (S : Finset (Fin n)) :
    ((S ×ˢ S).filter fun p => p.1 < p.2).card = S.card * (S.card - 1) / 2 := by
  -- Order-preserving bijection via `S.orderIsoOfFin rfl`
  let o : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  have hcard :
      ((S ×ˢ S).filter fun p => p.1 < p.2).card =
      ((Finset.univ : Finset (Fin S.card × Fin S.card)).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p hp => (o.symm ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
        o.symm ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact o.symm.lt_iff_lt.mpr hp.2
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Prod.mk.injEq] at h
      have h1 := congrArg (fun x => (o x).1) h.1
      have h2 := congrArg (fun x => (o x).1) h.2
      simp only [OrderIso.apply_symm_apply] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨((o q.1).1, (o q.2).1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(o q.1).2, (o q.2).2⟩, o.lt_iff_lt.mpr hq⟩
      · ext <;> simp
  rw [hcard, card_lt_pairs]

lemma numEdges_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    numEdges G ≤ n * (n - 1) / 2 := by
  rw [← card_lt_pairs n]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

/-- Partition of edges across any vertex subset `K` and its complement `Kᶜ`. -/
lemma numEdges_split {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (K : Finset (Fin n)) :
    numEdges G =
      numEdgesOn G K +
      ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card +
      numEdgesOn G Kᶜ := by
  let allE := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let EKK := (K ×ˢ K).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let ECC := (Kᶜ ×ˢ Kᶜ).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let EKC1 := (K ×ˢ Kᶜ).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  let EKC2 := (Kᶜ ×ˢ K).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2
  have hcross : EKC1.card + EKC2.card = ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card := by
    let EKC2' := (K ×ˢ Kᶜ).filter fun p => p.2 < p.1 ∧ G.Adj p.1 p.2
    have hsw : EKC2.card = EKC2'.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [EKC2, EKC2', Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, G.symm hp.2.2⟩
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [EKC2, EKC2', Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, G.symm hp.2.2⟩
    have hd : Disjoint EKC1 EKC2' := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1.1 h2.1
    have hu : EKC1 ∪ EKC2' = (K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2 := by
      ext p
      simp only [EKC1, EKC2', Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _, ha⟩ | ⟨h, _, ha⟩) <;> exact ⟨h, ha⟩
      · rintro ⟨h, ha⟩
        rcases lt_or_gt_of_ne (G.ne_of_adj ha) with hlt | hgt
        · exact Or.inl ⟨h, hlt, ha⟩
        · exact Or.inr ⟨h, hgt, ha⟩
    rw [hsw, ← Finset.card_union_of_disjoint hd, hu]
  have huAll : allE = (EKK ∪ ECC) ∪ (EKC1 ∪ EKC2) := by
    ext p
    simp only [allE, EKK, ECC, EKC1, EKC2, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_compl]
    by_cases h1 : p.1 ∈ K <;> by_cases h2 : p.2 ∈ K <;> simp [h1, h2]
  have hd12 : Disjoint EKK ECC := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [EKK, ECC, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp1 hp2
    exact hp2.1.1 hp1.1.1
  have hd34 : Disjoint EKC1 EKC2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [EKC1, EKC2, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp1 hp2
    exact hp2.1.1 hp1.1.1
  have hd_all : Disjoint (EKK ∪ ECC) (EKC1 ∪ EKC2) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [EKK, ECC, EKC1, EKC2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl] at hp1 hp2
    rcases hp1 with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;>
    rcases hp2 with ⟨⟨h3, h4⟩, _⟩ | ⟨⟨h3, h4⟩, _⟩ <;> tauto
  show allE.card = EKK.card + ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card + ECC.card
  rw [huAll, Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd12,
    Finset.card_union_of_disjoint hd34, hcross]
  omega

/-- The balanced complete `r`-partite Turán graph `T(n, r)` on `Fin n`. -/
def turanGraph (n r : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val % r ≠ v.val % r
  symm _ _ h := h.symm
  loopless _ h := h rfl

instance (n r : ℕ) : DecidableRel (turanGraph n r).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val % r ≠ v.val % r))

/-- Edge count of the Turán graph `T(n, r)`. -/
def turanEdges (n r : ℕ) : ℕ := numEdges (turanGraph n r)

/-- Size of the `i`-th color class of `T(n, r)`. -/
def turanPart (n r : ℕ) (i : Fin r) : ℕ :=
  (Finset.univ.filter fun u : Fin n => u.val % r = i.val).card

/-- `T(n, r)` is `K_{r+1}`-free for every `r ≥ 1` (by pigeonhole on `u.val % r`). -/
lemma turanGraph_cliqueFree {n r : ℕ} (hr : 1 ≤ r) : IsCliqueFree (turanGraph n r) (r + 1) := by
  intro s ⟨hcard, hadj⟩
  let f : Fin n → Fin r := fun u => ⟨u.val % r, Nat.mod_lt _ hr⟩
  have hinj : Set.InjOn f s := by
    intro u hu v hv hfv
    by_contra hne
    have hval := congrArg Fin.val hfv
    exact hadj u hu v hv hne hval
  have hle : s.card ≤ (Finset.univ : Finset (Fin r)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Exact Turán quadratic identity: `2 e(T(n, r)) + ∑_i a_i² = n²`. -/
lemma turanEdges_quad_identity {n r : ℕ} (hr : 1 ≤ r) :
    2 * turanEdges n r + ∑ i : Fin r, (turanPart n r i) ^ 2 = n ^ 2 := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ (turanGraph n r).Adj p.1 p.2)
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1 ∧ (turanGraph n r).Adj p.1 p.2) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1.1 h2.1
  have hswap :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ (turanGraph n r).Adj p.1 p.2).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1 ∧ (turanGraph n r).Adj p.1 p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, hp.2.symm⟩
  have hunion :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ (turanGraph n r).Adj p.1 p.2) ∪
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.2 < p.1 ∧ (turanGraph n r).Adj p.1 p.2) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val % r ≠ p.2.val % r) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, turanGraph]
    constructor
    · rintro (⟨_, ha⟩ | ⟨_, ha⟩) <;> exact ha
    · intro ha
      have hne : p.1 ≠ p.2 := fun h => ha (by rw [h])
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, ha⟩
      · exact Or.inr ⟨hgt, ha⟩
  have hsumE : 2 * turanEdges n r =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val % r ≠ p.2.val % r).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]; rfl
  have hsame :
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val % r = p.2.val % r).card =
      ∑ i : Fin r, (turanPart n r i) ^ 2 := by
    have hbij :
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1.val % r = p.2.val % r) =
        Finset.univ.biUnion fun i : Fin r =>
          (Finset.univ.filter fun u : Fin n => u.val % r = i.val) ×ˢ
          (Finset.univ.filter fun v : Fin n => v.val % r = i.val) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
      constructor
      · intro h; exact ⟨⟨p.1.val % r, Nat.mod_lt _ hr⟩, rfl, h.symm⟩
      · rintro ⟨i, h1, h2⟩; exact h1.trans h2.symm
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_product, sq]; rfl
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hij (Fin.ext (hp1.1.symm.trans hp2.1))
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun p => p.1.val % r = p.2.val % r)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at htot
  have htot' :
      ∑ i : Fin r, (turanPart n r i) ^ 2 + 2 * turanEdges n r = n ^ 2 := by
    rw [← hsame, hsumE]
    convert htot using 2
  omega

/-- Each Turán color class has size `n / r` or `n / r + 1`. -/
private lemma turanPart_eq_div_or_succ {n r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    turanPart n r i = n / r ∨ turanPart n r i = n / r + 1 := by
  by_cases hi : i.val < n % r
  · right
    have : turanPart n r i = (Finset.range (n / r + 1)).card := by
      refine Finset.card_bij (fun u _ => u.val / r) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_range]
        have h1 : u.val = r * (u.val / r) + i.val := by rw [← hu]; exact (Nat.div_add_mod u.val r).symm
        have h2 : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
        have hu_lt := u.isLt
        by_contra hge
        push_neg at hge
        have : r * (n / r + 1) ≤ r * (u.val / r) := Nat.mul_le_mul_left r hge
        have : r * (n / r + 1) = r * (n / r) + r := by ring
        have := Nat.mod_lt n hr
        omega
      · intro u₁ hu₁ u₂ hu₂ h
        dsimp only at h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        apply Fin.ext
        have h1 := (Nat.div_add_mod u₁.val r).symm
        have h2 := (Nat.div_add_mod u₂.val r).symm
        rw [h, hu₁, ← hu₂] at h1
        omega
      · intro q hq
        simp only [Finset.mem_range] at hq
        have hlt : r * q + i.val < n := by
          have h2 : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
          have hmul : r * q ≤ r * (n / r) := Nat.mul_le_mul_left r (Nat.lt_succ_iff.mp hq)
          omega
        refine ⟨⟨r * q + i.val, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        · dsimp only
          rw [Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, add_zero]
    simpa using this
  · left
    have : turanPart n r i = (Finset.range (n / r)).card := by
      refine Finset.card_bij (fun u _ => u.val / r) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.mem_range]
        have h1 : u.val = r * (u.val / r) + i.val := by rw [← hu]; exact (Nat.div_add_mod u.val r).symm
        have h2 : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
        have hu_lt := u.isLt
        by_contra hge
        push_neg at hge
        have : r * (n / r) ≤ r * (u.val / r) := Nat.mul_le_mul_left r hge
        omega
      · intro u₁ hu₁ u₂ hu₂ h
        dsimp only at h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        apply Fin.ext
        have h1 := (Nat.div_add_mod u₁.val r).symm
        have h2 := (Nat.div_add_mod u₂.val r).symm
        rw [h, hu₁, ← hu₂] at h1
        omega
      · intro q hq
        simp only [Finset.mem_range] at hq
        have hlt : r * q + i.val < n := by
          have h2 : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
          have hmul : r * (q + 1) ≤ r * (n / r) := Nat.mul_le_mul_left r hq
          have hmul' : r * (q + 1) = r * q + r := by ring
          have := i.isLt
          omega
        refine ⟨⟨r * q + i.val, hlt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        · dsimp only
          rw [Nat.mul_add_div hr, Nat.div_eq_of_lt i.isLt, add_zero]
    simpa using this

private lemma sum_turanPart (n r : ℕ) (hr : 1 ≤ r) :
    ∑ i : Fin r, turanPart n r i = n := by
  have := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin r)))
    (f := fun u => ⟨u.val % r, Nat.mod_lt _ hr⟩) (fun _ _ => by simp)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have hcongr : ∑ i : Fin r, turanPart n r i =
      ∑ i : Fin r, (Finset.univ.filter fun u : Fin n =>
        (⟨u.val % r, Nat.mod_lt _ hr⟩ : Fin r) = i).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold turanPart
    refine Finset.card_bij (fun u _ => u) ?_ (fun _ _ _ _ h => h) ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact Fin.ext hu
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg (Fin.val : Fin r → ℕ) hu⟩, rfl⟩
  rw [hcongr]
  exact this.symm

/-- The balanced Turán partition uniquely minimizes `∑ a_i²` among all `r`-partitions of `n`. -/
private lemma sum_turanPart_sq_le {n r : ℕ} (hr : 1 ≤ r) (a : Fin r → ℕ)
    (hsum : ∑ i : Fin r, a i = n) :
    ∑ i : Fin r, (turanPart n r i) ^ 2 ≤ ∑ i : Fin r, (a i) ^ 2 := by
  let q : ℤ := (n / r : ℕ)
  have hbound : ∀ t : ℤ, (2 * q + 1) * t - q * (q + 1) ≤ t ^ 2 := by
    intro t
    have hprod : 0 ≤ (t - q) * (t - (q + 1)) := by
      by_cases h : t ≤ q
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    linarith
  have heq : ∀ i : Fin r,
      (turanPart n r i : ℤ) ^ 2 = (2 * q + 1) * (turanPart n r i : ℤ) - q * (q + 1) := by
    intro i
    rcases turanPart_eq_div_or_succ hr i with h | h <;> rw [h] <;> push_cast [q] <;> ring
  have hz : (∑ i : Fin r, (turanPart n r i : ℤ) ^ 2) ≤ ∑ i : Fin r, (a i : ℤ) ^ 2 := by
    calc ∑ i : Fin r, (turanPart n r i : ℤ) ^ 2
        = ∑ i : Fin r, ((2 * q + 1) * (turanPart n r i : ℤ) - q * (q + 1)) :=
          Finset.sum_congr rfl fun i _ => heq i
      _ = (2 * q + 1) * (∑ i : Fin r, (turanPart n r i : ℤ)) - (r : ℤ) * (q * (q + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = (2 * q + 1) * (∑ i : Fin r, (a i : ℤ)) - (r : ℤ) * (q * (q + 1)) := by
          have hs1 : ∑ i : Fin r, (turanPart n r i : ℤ) = n := by exact_mod_cast sum_turanPart n r hr
          have hs2 : ∑ i : Fin r, (a i : ℤ) = n := by exact_mod_cast hsum
          rw [hs1, hs2]
      _ = ∑ i : Fin r, ((2 * q + 1) * (a i : ℤ) - q * (q + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, (a i : ℤ) ^ 2 := Finset.sum_le_sum fun i _ => hbound (a i)
  exact_mod_cast hz

/-- Monotonicity of Turán edge count in the number of parts `r`. -/
lemma turanEdges_mono_r {n r : ℕ} (hr : 2 ≤ r) : turanEdges n (r - 1) ≤ turanEdges n r := by
  have hr1 : 1 ≤ r - 1 := by omega
  have hr0 : 1 ≤ r := by omega
  let a : Fin r → ℕ := fun i =>
    if hi : i.val < r - 1 then turanPart n (r - 1) ⟨i.val, hi⟩ else 0
  have hsum : ∑ i : Fin r, a i = n := by
    have : ∀ (m : ℕ) (hr_eq : r = m + 1),
        ∑ i : Fin r, (if hi : i.val < r - 1 then turanPart n (r - 1) ⟨i.val, hi⟩ else 0) =
        ∑ i : Fin (r - 1), turanPart n (r - 1) i := by
      intro m hr_eq
      subst hr_eq
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    change ∑ i : Fin r, (if hi : i.val < r - 1 then turanPart n (r - 1) ⟨i.val, hi⟩ else 0) = n
    rw [this (r - 1) (by omega), sum_turanPart n (r - 1) hr1]
  have hsq : ∑ i : Fin r, (a i) ^ 2 = ∑ i : Fin (r - 1), (turanPart n (r - 1) i) ^ 2 := by
    have : ∀ (m : ℕ) (hr_eq : r = m + 1),
        ∑ i : Fin r, (if hi : i.val < r - 1 then turanPart n (r - 1) ⟨i.val, hi⟩ else 0) ^ 2 =
        ∑ i : Fin (r - 1), (turanPart n (r - 1) i) ^ 2 := by
      intro m hr_eq
      subst hr_eq
      simp only [Nat.add_sub_cancel]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    exact this (r - 1) (by omega)
  have hle := sum_turanPart_sq_le hr0 a hsum
  rw [hsq] at hle
  have hq1 := turanEdges_quad_identity (n := n) hr1
  have hq2 := turanEdges_quad_identity (n := n) hr0
  omega

/-- Turán edge count equals `n (n - 1) / 2` when `n ≤ r`. -/
lemma turanEdges_eq_complete {n r : ℕ} (h : n ≤ r) :
    turanEdges n r = n * (n - 1) / 2 := by
  rw [← card_lt_pairs n]
  unfold turanEdges numEdges
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, turanGraph]
  constructor
  · exact fun hp => hp.1
  · intro hlt
    refine ⟨hlt, ?_⟩
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le p.1.isLt h), Nat.mod_eq_of_lt (lt_of_lt_of_le p.2.isLt h)]
    exact ne_of_lt (by exact hlt : p.1.val < p.2.val)

/-- Turán recurrence: removing one vertex from each color class gives
`e(T(n, r)) = r(r - 1)/2 + (n - r)(r - 1) + e(T(n - r, r))` for `1 ≤ r ≤ n`. -/
lemma turanEdges_rec {n r : ℕ} (hr : 1 ≤ r) (h : r ≤ n) :
    turanEdges n r = r * (r - 1) / 2 + (n - r) * (r - 1) + turanEdges (n - r) r := by
  let K₀ : Finset (Fin n) := Finset.univ.filter fun u => u.val < r
  have hKcard : K₀.card = r := by
    have : K₀.card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq)
      · intro i _; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, by simp [K₀, i.isLt], rfl⟩
    simpa using this
  have h1 : numEdgesOn (turanGraph n r) K₀ = r * (r - 1) / 2 := by
    have hKpairs : ((K₀ ×ˢ K₀).filter fun p => p.1 < p.2).card = r * (r - 1) / 2 := by
      rw [card_lt_pairs_on K₀, hKcard]
    rw [← hKpairs]
    unfold numEdgesOn; congr 1; ext p
    simp only [K₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, turanGraph]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.1⟩
    · rintro ⟨⟨hu, hv⟩, hlt⟩
      refine ⟨⟨hu, hv⟩, hlt, ?_⟩
      rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
      exact ne_of_lt hlt
  have h2 : ((K₀ ×ˢ K₀ᶜ).filter fun p => (turanGraph n r).Adj p.1 p.2).card = (n - r) * (r - 1) := by
    have hKc : K₀ᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
    have hsum :
        ((K₀ ×ˢ K₀ᶜ).filter fun p => (turanGraph n r).Adj p.1 p.2).card =
        ∑ v ∈ K₀ᶜ, (K₀.filter fun u => (turanGraph n r).Adj u v).card := by
      have hbij :
          ((K₀ ×ˢ K₀ᶜ).filter fun p => (turanGraph n r).Adj p.1 p.2) =
          K₀ᶜ.biUnion fun v => (K₀.filter fun u => (turanGraph n r).Adj u v).map
            ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨h1, h2⟩, ha⟩; exact ⟨p.2, h2, p.1, ⟨h1, ha⟩, rfl⟩
        · rintro ⟨v, hv, u, ⟨hu, ha⟩, rfl⟩; exact ⟨⟨hu, hv⟩, ha⟩
      rw [hbij, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_map]
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩
        rcases hp2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).2.symm
    rw [hsum]
    have heach : ∀ v ∈ K₀ᶜ, (K₀.filter fun u => (turanGraph n r).Adj u v).card = r - 1 := by
      intro v _
      let vm : Fin n := ⟨v.val % r, lt_of_lt_of_le (Nat.mod_lt _ hr) h⟩
      have hvm : vm ∈ K₀ := by simp [K₀, vm, Nat.mod_lt _ hr]
      have : (K₀.filter fun u => (turanGraph n r).Adj u v) = K₀.erase vm := by
        ext u
        simp only [K₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, turanGraph]
        constructor
        · rintro ⟨hu, ha⟩
          refine ⟨?_, hu⟩
          intro heq
          apply ha
          have : u.val = v.val % r := congrArg Fin.val heq
          rw [this, Nat.mod_eq_of_lt (Nat.mod_lt _ hr)]
        · rintro ⟨hne, hu⟩
          refine ⟨hu, ?_⟩
          rw [Nat.mod_eq_of_lt hu]
          intro heq
          exact hne (Fin.ext heq)
      rw [this, Finset.card_erase_of_mem hvm, hKcard]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hKc, smul_eq_mul]
  have h3 : numEdgesOn (turanGraph n r) K₀ᶜ = turanEdges (n - r) r := by
    unfold numEdgesOn turanEdges numEdges
    refine Finset.card_bij (fun p hp =>
        (⟨p.1.val - r, by
            have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
            simp only [K₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_lt] at h1
            omega⟩,
         ⟨p.2.val - r, by
            have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
            simp only [K₀, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
              not_lt] at h2
            omega⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [K₀, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
        true_and, not_lt, turanGraph] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, hlt, hadj⟩
      refine ⟨by change p.1.val - r < p.2.val - r; have : p.1.val < p.2.val := hlt; omega, ?_⟩
      intro heq
      apply hadj
      have h1' : (p.1.val - r) % r = p.1.val % r := by
        conv_rhs => rw [show p.1.val = (p.1.val - r) + r by omega, Nat.add_mod_right]
      have h2' : (p.2.val - r) % r = p.2.val % r := by
        conv_rhs => rw [show p.2.val = (p.2.val - r) + r by omega, Nat.add_mod_right]
      exact h1'.symm.trans (heq.trans h2')
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [K₀, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
        true_and, not_lt] at hp₁ hp₂
      have ha := congrArg (fun q => q.1.val) heq
      have hb := congrArg (fun q => q.2.val) heq
      dsimp only at ha hb
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, turanGraph] at hq
      refine ⟨(⟨q.1.val + r, by omega⟩, ⟨q.2.val + r, by omega⟩), ?_, ?_⟩
      · simp only [K₀, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ,
          true_and, not_lt, turanGraph]
        refine ⟨⟨by omega, by omega⟩, by show q.1.val + r < q.2.val + r; have : q.1.val < q.2.val := hq.1; omega, ?_⟩
        rw [Nat.add_mod_right, Nat.add_mod_right]
        exact hq.2
      · ext <;> simp
  have hs := numEdges_split (turanGraph n r) K₀
  rw [h1, h2, h3] at hs
  exact hs

/-- **Turán's Theorem** (all `n`, all `r ≥ 1`): every `K_{r+1}`-free simple graph on `Fin n` has at
most `e(T(n, r))` edges, via Turán's `K_r`-removal induction. -/
theorem turan_theorem : ∀ (r : ℕ), 1 ≤ r → ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsCliqueFree G (r + 1) → numEdges G ≤ turanEdges n r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r' ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | h n ihn =>
      intro G _ hcf
      by_cases hn : n ≤ r' + 1
      · rw [turanEdges_eq_complete hn]
        exact numEdges_le_choose_two G
      · push_neg at hn
        by_cases hKr : ∃ K : Finset (Fin n), IsClique G (r' + 1) K
        · rcases hKr with ⟨K, hKcard, hKadj⟩
          have h1 : numEdgesOn G K ≤ (r' + 1) * r' / 2 := by
            rw [show (r' + 1) * r' / 2 = K.card * (K.card - 1) / 2 by rw [hKcard]; simp,
              ← card_lt_pairs_on K]
            exact Finset.card_le_card fun p hp => by
              simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
          have h2 : ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card ≤ (n - (r' + 1)) * r' := by
            have hKc : Kᶜ.card = n - (r' + 1) := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
            have hsum :
                ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2).card =
                ∑ v ∈ Kᶜ, (K.filter fun u => G.Adj u v).card := by
              have hbij :
                  ((K ×ˢ Kᶜ).filter fun p => G.Adj p.1 p.2) =
                  Kᶜ.biUnion fun v => (K.filter fun u => G.Adj u v).map
                    ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩ := by
                ext p
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨p.2, hb, p.1, ⟨ha, hc⟩, rfl⟩
                · rintro ⟨v, hv, u, ⟨hu, hc⟩, rfl⟩; exact ⟨⟨hu, hv⟩, hc⟩
              rw [hbij, Finset.card_biUnion]
              · refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_map]
              · intro v₁ _ v₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro p hp1 hp2
                simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
                rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
                exact hne (Prod.mk.inj h).2.symm
            rw [hsum]
            calc ∑ v ∈ Kᶜ, (K.filter fun u => G.Adj u v).card
                ≤ ∑ _v ∈ Kᶜ, r' := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvK : v ∉ K := Finset.mem_compl.mp hv
                  by_contra hgt
                  push_neg at hgt
                  have hsub : K.filter (fun u => G.Adj u v) = K :=
                    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
                  apply hcf (insert v K)
                  refine ⟨by rw [Finset.card_insert_of_notMem hvK, hKcard], ?_⟩
                  have hadj_v : ∀ u ∈ K, G.Adj u v := fun u hu => by
                    have hu' : u ∈ K.filter (fun u => G.Adj u v) := by rwa [hsub]
                    exact (Finset.mem_filter.mp hu').2
                  intro a ha b hb hab
                  simp only [Finset.mem_insert] at ha hb
                  rcases ha with rfl | ha <;> rcases hb with rfl | hb
                  · exact (hab rfl).elim
                  · exact G.symm (hadj_v b hb)
                  · exact hadj_v a ha
                  · exact hKadj a ha b hb hab
              _ = (n - (r' + 1)) * r' := by rw [Finset.sum_const, hKc, smul_eq_mul]
          have h3 : numEdgesOn G Kᶜ ≤ turanEdges (n - (r' + 1)) (r' + 1) := by
            have hKc : Kᶜ.card = n - (r' + 1) := by rw [Finset.card_compl, Fintype.card_fin, hKcard]
            let o : Fin (n - (r' + 1)) ≃o ↥Kᶜ := Kᶜ.orderIsoOfFin hKc
            let H : SimpleGraph (Fin (n - (r' + 1))) :=
              { Adj := fun i j => G.Adj (o i).1 (o j).1
                symm := fun _ _ h => G.symm h
                loopless := fun _ h => G.loopless _ h }
            letI : DecidableRel H.Adj := fun i j => inferInstanceAs (Decidable (G.Adj (o i).1 (o j).1))
            have hHcf : IsCliqueFree H (r' + 2) := by
              intro s ⟨hsc, hsadj⟩
              let s' : Finset (Fin n) := s.image fun i => (o i).1
              have hinj : Function.Injective (fun i : Fin (n - (r' + 1)) => (o i).1) :=
                fun _ _ h => o.injective (Subtype.ext h)
              apply hcf s'
              refine ⟨by rw [Finset.card_image_of_injective _ hinj, hsc], ?_⟩
              intro a ha b hb hab
              rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
              rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
              exact hsadj i hi j hj fun hij => hab (by rw [hij])
            have hHeq : numEdgesOn G Kᶜ = numEdges H := by
              unfold numEdgesOn numEdges
              refine Finset.card_bij (fun p hp =>
                (o.symm ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
                 o.symm ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, H] at hp ⊢
                refine ⟨o.symm.lt_iff_lt.mpr hp.2.1, ?_⟩
                simpa using hp.2.2
              · intro p₁ _ p₂ _ h
                simp only [Prod.mk.injEq] at h
                have ha := congrArg (fun x => (o x).1) h.1
                have hb := congrArg (fun x => (o x).1) h.2
                simp only [OrderIso.apply_symm_apply] at ha hb
                exact Prod.ext ha hb
              · intro q hq
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, H] at hq
                refine ⟨((o q.1).1, (o q.2).1), ?_, by ext <;> simp⟩
                simp only [Finset.mem_filter, Finset.mem_product]
                exact ⟨⟨(o q.1).2, (o q.2).2⟩, o.lt_iff_lt.mpr hq.1, hq.2⟩
            rw [hHeq]
            exact ihn (n - (r' + 1)) (by omega) H hHcf
          rw [numEdges_split G K, turanEdges_rec (by omega) (by omega)]
          simp only [Nat.add_sub_cancel] at *
          omega
        · -- `G` is already `K_{r'+1}`-free
          have hcf' : IsCliqueFree G (r' + 1) := fun s hs => hKr ⟨s, hs⟩
          by_cases hr'0 : r' = 0
          · subst hr'0
            have hzero : numEdges G = 0 := by
              rw [numEdges, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro p _ ⟨_, hadj⟩
              exact hcf' {p.1} ⟨by simp, by intro u hu v hv huv; simp at hu hv; exact (huv (hu.trans hv.symm)).elim⟩
            omega
          · have hr'pos : 1 ≤ r' := by omega
            have hstep1 : numEdges G ≤ turanEdges n r' := ih hr'pos n G hcf'
            have hstep2 : turanEdges n r' ≤ turanEdges n (r' + 1) := by
              have hmono := turanEdges_mono_r (n := n) (r := r' + 1) (by omega)
              rwa [Nat.add_sub_cancel] at hmono
            exact le_trans hstep1 hstep2

/-- Classical real Turán upper bound: `e(G) ≤ (1 - 1 / r) n² / 2` for every `K_{r+1}`-free graph. -/
lemma turan_real_bound {n r : ℕ} (hr : 1 ≤ r) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hcf : IsCliqueFree G (r + 1)) :
    (numEdges G : ℝ) ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hle : (numEdges G : ℝ) ≤ (turanEdges n r : ℝ) :=
    Nat.cast_le.mpr (turan_theorem r hr n G hcf)
  have hq : 2 * (turanEdges n r : ℝ) + ∑ i : Fin r, (turanPart n r i : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    exact_mod_cast turanEdges_quad_identity (n := n) hr
  have hcs : (∑ i : Fin r, (turanPart n r i : ℝ)) ^ 2 ≤
      (r : ℝ) * ∑ i : Fin r, (turanPart n r i : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r,
        ((turanPart n r i : ℝ) - (turanPart n r j : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin r, ∑ j : Fin r,
        ((turanPart n r i : ℝ) - (turanPart n r j : ℝ)) ^ 2 =
        2 * (r : ℝ) * ∑ i : Fin r, (turanPart n r i : ℝ) ^ 2 -
        2 * (∑ i : Fin r, (turanPart n r i : ℝ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring
    linarith
  have hsum : ∑ i : Fin r, (turanPart n r i : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_turanPart n r hr
  rw [hsum] at hcs
  have hvar : (n : ℝ) ^ 2 / (r : ℝ) ≤ ∑ i : Fin r, (turanPart n r i : ℝ) ^ 2 := by
    rw [div_le_iff₀ hrpos]; linarith
  have hrw : (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2 = ((n : ℝ) ^ 2 - (n : ℝ) ^ 2 / (r : ℝ)) / 2 := by ring
  linarith

/-- **Mantel's Theorem**: every triangle-free graph on `Fin n` has at most `n² / 4` edges. -/
theorem mantel_theorem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htf : IsCliqueFree G 3) :
    numEdges G ≤ n ^ 2 / 4 := by
  have hle := turan_theorem 2 (by omega) n G htf
  have hq := turanEdges_quad_identity (n := n) (r := 2) (by omega)
  have hsum := sum_turanPart n 2 (by omega)
  rw [Fin.sum_univ_two] at hq hsum
  have hdiff : turanPart n 2 0 = n / 2 ∨ turanPart n 2 0 = n / 2 + 1 :=
    turanPart_eq_div_or_succ (by omega) 0
  have hdiff1 : turanPart n 2 1 = n / 2 ∨ turanPart n 2 1 = n / 2 + 1 :=
    turanPart_eq_div_or_succ (by omega) 1
  have hsq : turanEdges n 2 = n ^ 2 / 4 := by
    set q := n / 2
    rcases hdiff with h0 | h0 <;> rcases hdiff1 with h1 | h1 <;> rw [h0, h1] at hq hsum
    · have hn : n = 2 * q := by omega
      have hsq' : n ^ 2 = 4 * q ^ 2 := by rw [hn]; ring
      rw [hsq'] at hq ⊢; omega
    · have hn : n = 2 * q + 1 := by omega
      have hsq' : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn]; ring
      have hdiv : (4 * (q * (q + 1)) + 1) / 4 = q * (q + 1) := by omega
      have hlin : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      rw [hsq'] at hq ⊢; rw [hdiv]; nlinarith
    · have hn : n = 2 * q + 1 := by omega
      have hsq' : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn]; ring
      have hdiv : (4 * (q * (q + 1)) + 1) / 4 = q * (q + 1) := by omega
      have hlin : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
      rw [hsq'] at hq ⊢; rw [hdiv]; nlinarith
    · omega
  omega

/-- A set family `ℱ ⊆ 2^{Fin n}` is an antichain if no two distinct members satisfy `A ⊆ B`. -/
def IsAntichain {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ⊆ B → A = B

/-- First `k` elements visited by permutation `σ : Equiv.Perm (Fin n)`. -/
def prefixSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n => j.val < k).image σ

/-- Exactly `|A|! · (n - |A|)!` permutations send the first `|A|` positions onto `A`. -/
lemma card_perms_prefixSet_eq {n : ℕ} (A : Finset (Fin n)) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => prefixSet σ A.card = A).card =
      A.card.factorial * (n - A.card).factorial := by
  let k := A.card
  let L : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < k
  have hk : k ≤ n := by simpa using Finset.card_le_univ A
  have hLcard : L.card = k := by
    have : L.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq)
      · intro i _; exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by simp [L, i.isLt], rfl⟩
    simpa using this
  have hLccard : Lᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hLcard]
  have hAccard : Aᶜ.card = n - k := by rw [Finset.card_compl, Fintype.card_fin]
  have hmem_iff : ∀ σ : Equiv.Perm (Fin n),
      prefixSet σ k = A ↔ (∀ j : Fin n, j ∈ L ↔ σ j ∈ A) := by
    intro σ
    constructor
    · intro hp j
      constructor
      · intro hj; rw [← hp]; exact Finset.mem_image_of_mem σ hj
      · intro hσ
        rw [← hp] at hσ
        rcases Finset.mem_image.mp hσ with ⟨j', hj', heq⟩
        rw [← σ.injective heq]; exact hj'
    · intro hall
      ext x
      simp only [prefixSet, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact (hall j).mp hj
      · intro hx; exact ⟨σ.symm x, (hall (σ.symm x)).mpr (by simpa using hx), by simp⟩
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => prefixSet σ k = A
  let e : {σ : Equiv.Perm (Fin n) // σ ∈ S} ≃ ({j // j ∈ L} ≃ {x // x ∈ A}) × ({j // j ∈ Lᶜ} ≃ {x // x ∈ Aᶜ}) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hall := (hmem_iff σ).mp (Finset.mem_filter.mp hσ).2
        ({ toFun := fun j => ⟨σ j.1, (hall j.1).mp j.2⟩
           invFun := fun x => ⟨σ.symm x.1, (hall (σ.symm x.1)).mpr (by simpa using x.2)⟩
           left_inv := fun j => Subtype.ext (by simp)
           right_inv := fun x => Subtype.ext (by simp) },
         { toFun := fun j => ⟨σ j.1, Finset.mem_compl.mpr fun h =>
             (Finset.mem_compl.mp j.2) ((hall j.1).mpr h)⟩
           invFun := fun x => ⟨σ.symm x.1, Finset.mem_compl.mpr fun h =>
             (Finset.mem_compl.mp x.2) (by simpa using (hall (σ.symm x.1)).mp h)⟩
           left_inv := fun j => Subtype.ext (by simp)
           right_inv := fun x => Subtype.ext (by simp) })
      invFun := fun ⟨e₁, e₂⟩ =>
        ⟨{ toFun := fun j => if hj : j ∈ L then (e₁ ⟨j, hj⟩).1 else (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1
           invFun := fun x => if hx : x ∈ A then (e₁.symm ⟨x, hx⟩).1 else (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).1
           left_inv := fun j => by
             by_cases hj : j ∈ L
             · simp [hj, (e₁ ⟨j, hj⟩).2]
             · have hx : (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ A :=
                 Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
               simp [hj, hx]
           right_inv := fun x => by
             by_cases hx : x ∈ A
             · simp [hx, (e₁.symm ⟨x, hx⟩).2]
             · have hj : (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ L :=
                 Finset.mem_compl.mp (e₂.symm ⟨x, Finset.mem_compl.mpr hx⟩).2
               simp [hx, hj] },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff _).mpr fun j => by
           by_cases hj : j ∈ L
           · simp [hj, (e₁ ⟨j, hj⟩).2]
           · have hx : (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).1 ∉ A :=
               Finset.mem_compl.mp (e₂ ⟨j, Finset.mem_compl.mpr hj⟩).2
             simp [hj, hx]⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext j
        by_cases hj : j ∈ L <;> simp [hj]
      right_inv := fun ⟨e₁, e₂⟩ => by
        apply Prod.ext
        · ext j; simp [j.2]
        · ext j; simp [Finset.mem_compl.mp j.2] }
  have h1 : Fintype.card ({j // j ∈ L} ≃ {x // x ∈ A}) = k.factorial := by
    have hLA : Fintype.card {j // j ∈ L} = Fintype.card {x // x ∈ A} := by
      simp [Fintype.card_coe, hLcard, k]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hLA.symm)),
      Fintype.card_perm, Fintype.card_coe, hLcard]
  have h2 : Fintype.card ({j // j ∈ Lᶜ} ≃ {x // x ∈ Aᶜ}) = (n - k).factorial := by
    have hLA : Fintype.card {j // j ∈ Lᶜ} = Fintype.card {x // x ∈ Aᶜ} := by
      rw [Fintype.card_coe, Fintype.card_coe, hLccard, hAccard]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hLA.symm)),
      Fintype.card_perm, Fintype.card_coe, hLccard]
  calc S.card
      = Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ S} := (Fintype.card_coe S).symm
    _ = Fintype.card (({j // j ∈ L} ≃ {x // x ∈ A}) × ({j // j ∈ Lᶜ} ≃ {x // x ∈ Aᶜ})) :=
        Fintype.card_congr e
    _ = k.factorial * (n - k).factorial := by rw [Fintype.card_prod, h1, h2]

/-- **LYM Inequality**: for every antichain `ℱ ⊆ 2^{Fin n}`, `∑_{A ∈ ℱ} 1 / C(n, |A|) ≤ 1`. -/
theorem lym_inequality {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hanti : IsAntichain ℱ) :
    ∑ A ∈ ℱ, (1 : ℝ) / (Nat.choose n A.card : ℝ) ≤ 1 := by
  let chains (A : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => prefixSet σ A.card = A
  have hpw : (ℱ : Set (Finset (Fin n))).PairwiseDisjoint chains := by
    intro A hA B hB hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ hσA hσB
    have h1 : prefixSet σ A.card = A := (Finset.mem_filter.mp hσA).2
    have h2 : prefixSet σ B.card = B := (Finset.mem_filter.mp hσB).2
    rcases le_total A.card B.card with hle | hle
    · apply hne; apply hanti A hA B hB
      rw [← h1, ← h2]
      refine Finset.image_subset_image fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    · apply hne; symm; apply hanti B hB A hA
      rw [← h1, ← h2]
      refine Finset.image_subset_image fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
  have hcount : ∑ A ∈ ℱ, A.card.factorial * (n - A.card).factorial ≤ n.factorial := by
    calc ∑ A ∈ ℱ, A.card.factorial * (n - A.card).factorial
        = ∑ A ∈ ℱ, (chains A).card :=
          Finset.sum_congr rfl fun A _ => (card_perms_prefixSet_eq A).symm
      _ = (ℱ.biUnion chains).card := (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
      _ = n.factorial := by simp [Fintype.card_perm]
  have hnfact : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hdiv : ∑ A ∈ ℱ, (A.card.factorial * (n - A.card).factorial : ℝ) / (n.factorial : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hnfact]
    exact_mod_cast hcount
  refine le_trans (le_of_eq ?_) hdiv
  refine Finset.sum_congr rfl fun A _ => ?_
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hch : (Nat.choose n A.card : ℝ) * (A.card.factorial * (n - A.card).factorial : ℝ) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hchpos : (0 : ℝ) < (Nat.choose n A.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
  field_simp
  linarith

/-- **Sperner's Theorem**: every antichain in `2^{Fin n}` has size at most `C(n, ⌊n/2⌋)`,
attained tightly by the middle layer. -/
theorem sperner_theorem {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hanti : IsAntichain ℱ) :
    ℱ.card ≤ Nat.choose n (n / 2) := by
  have hmid_pos : (0 : ℝ) < (Nat.choose n (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hlym := lym_inequality ℱ hanti
  have hlo : (ℱ.card : ℝ) / (Nat.choose n (n / 2) : ℝ) ≤
      ∑ A ∈ ℱ, (1 : ℝ) / (Nat.choose n A.card : ℝ) := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun A _ => ?_
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hpos : (0 : ℝ) < (Nat.choose n A.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
    exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (Nat.choose_le_middle A.card n))
  have : (ℱ.card : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) := by
    have := le_trans hlo hlym
    rwa [div_le_one hmid_pos] at this
  exact_mod_cast this

/-- Packaged Theorem 1: Turán's theorem, Mantel's theorem, LYM inequality, Sperner's theorem,
and exact tightness of both `T(n, r)` and the Sperner middle layer. -/
theorem turan_mantel_and_sperner_lym (n r : ℕ) (hr : 1 ≤ r) :
    (IsCliqueFree (turanGraph n r) (r + 1) ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsCliqueFree G (r + 1) →
          numEdges G ≤ turanEdges n r ∧
          (numEdges G : ℝ) ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 / 2) ∧
    (IsCliqueFree (turanGraph n 2) 3 ∧ turanEdges n 2 = n ^ 2 / 4 ∧
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        IsCliqueFree G 3 → numEdges G ≤ n ^ 2 / 4) ∧
    (∀ (ℱ : Finset (Finset (Fin n))), IsAntichain ℱ →
      (∑ A ∈ ℱ, (1 : ℝ) / (Nat.choose n A.card : ℝ) ≤ 1) ∧
      ℱ.card ≤ Nat.choose n (n / 2)) ∧
    let mid : Finset (Finset (Fin n)) := Finset.univ.powersetCard (n / 2)
    IsAntichain mid ∧ mid.card = Nat.choose n (n / 2) := by
  refine ⟨⟨turanGraph_cliqueFree hr, fun G _ hcf =>
    ⟨turan_theorem r hr n G hcf, turan_real_bound hr G hcf⟩⟩, ?_, ?_, ?_⟩
  · have htf : IsCliqueFree (turanGraph n 2) 3 := turanGraph_cliqueFree (by omega)
    have hte : turanEdges n 2 = n ^ 2 / 4 := by
      have hq := turanEdges_quad_identity (n := n) (r := 2) (by omega)
      have hsum := sum_turanPart n 2 (by omega)
      rw [Fin.sum_univ_two] at hq hsum
      have h0 := turanPart_eq_div_or_succ (n := n) (r := 2) (by omega) 0
      have h1 := turanPart_eq_div_or_succ (n := n) (r := 2) (by omega) 1
      set q := n / 2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hq hsum
      · have hn : n = 2 * q := by omega
        have hsq' : n ^ 2 = 4 * q ^ 2 := by rw [hn]; ring
        rw [hsq'] at hq ⊢; omega
      · have hn : n = 2 * q + 1 := by omega
        have hsq' : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn]; ring
        have hdiv : (4 * (q * (q + 1)) + 1) / 4 = q * (q + 1) := by omega
        have hlin : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
        rw [hsq'] at hq ⊢; rw [hdiv]; nlinarith
      · have hn : n = 2 * q + 1 := by omega
        have hsq' : n ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hn]; ring
        have hdiv : (4 * (q * (q + 1)) + 1) / 4 = q * (q + 1) := by omega
        have hlin : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
        rw [hsq'] at hq ⊢; rw [hdiv]; nlinarith
      · omega
    exact ⟨htf, hte, fun G _ h => mantel_theorem G h⟩
  · intro ℱ hanti
    exact ⟨lym_inequality ℱ hanti, sperner_theorem ℱ hanti⟩
  · refine ⟨fun A hA B hB hsub => Finset.eq_of_subset_of_card_le hsub ?_, ?_⟩
    · rw [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hB).2]
    · simp [Finset.card_powersetCard]

/-! ## Section 2: Erdős–Ko–Rado, Ramsey `R(3, 3) = 6` & Erdős (1947) Probabilistic Bound -/

/-- A set family is `k`-uniform if every member has cardinality `k`. -/
def IsUniform {n : ℕ} (k : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, A.card = k

/-- A set family is intersecting if every two members share at least one element. -/
def IsIntersecting {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ ℱ, ∀ B ∈ ℱ, (A ∩ B).Nonempty

/-- Cyclic shift permutation `j ↦ i + j (mod n)` on `Fin n`. -/
def rotPerm {n : ℕ} (hn : 0 < n) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun j := ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩
  invFun j := ⟨(j.val + n - i.val) % n, Nat.mod_lt _ hn⟩
  left_inv j := by
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    change ((i.val + j.val) % n + n - i.val) % n = j.val
    by_cases h : i.val + j.val < n
    · rw [Nat.mod_eq_of_lt h, show i.val + j.val + n - i.val = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hmod : (i.val + j.val) % n = i.val + j.val - n := by
        conv_lhs => arg 1; rw [show i.val + j.val = (i.val + j.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val + j.val - n + n - i.val = j.val by omega, Nat.mod_eq_of_lt hj]
  right_inv j := by
    apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    change (i.val + (j.val + n - i.val) % n) % n = j.val
    by_cases h : j.val < i.val
    · have hmod : (j.val + n - i.val) % n = j.val + n - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show i.val + (j.val + n - i.val) = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hmod : (j.val + n - i.val) % n = j.val - i.val := by
        conv_lhs => arg 1; rw [show j.val + n - i.val = (j.val - i.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]

/-- Contiguous cyclic arc of length `k` starting at position `i` along permutation `σ`. -/
def cyclicArc {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : ℕ) : Finset (Fin n) :=
  prefixSet ((rotPerm hn i).trans σ) k

/-- For fixed `i` and `|A| = k`, exactly `k! · (n - k)!` permutations place `A` at cyclic arc `i`. -/
private lemma card_perms_cyclicArc_eq {n k : ℕ} (hn : 0 < n) (i : Fin n)
    (A : Finset (Fin n)) (hA : A.card = k) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => cyclicArc hn σ i k = A).card =
      k.factorial * (n - k).factorial := by
  have hbij :
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => cyclicArc hn σ i k = A).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun τ => prefixSet τ A.card = A).card := by
    refine Finset.card_bij (fun σ _ => (rotPerm hn i).trans σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicArc] at hσ ⊢
      rwa [hA]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext; intro x
      have := Equiv.ext_iff.mp h ((rotPerm hn i).symm x)
      simpa using this
    · intro τ hτ
      refine ⟨(rotPerm hn i).symm.trans τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cyclicArc] at hτ ⊢
        rwa [show ((rotPerm hn i).trans ((rotPerm hn i).symm.trans τ)) = τ by ext x; simp, ← hA]
      · ext x; simp
  rw [hbij, card_perms_prefixSet_eq, hA]

/-- Katona's cyclic lemma: at most `k` length-`k` arcs of any cycle belong to an intersecting
family when `n ≥ 2k`. -/
private lemma katona_cycle_bound {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k ≤ n)
    (ℱ : Finset (Finset (Fin n))) (hint : IsIntersecting ℱ) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n => cyclicArc (by omega) σ i k ∈ ℱ).card ≤ k := by
  have hn : 0 < n := by omega
  let I : Finset (Fin n) := Finset.univ.filter fun i => cyclicArc hn σ i k ∈ ℱ
  by_cases hI : I.Nonempty
  · rcases hI with ⟨i₀, hi₀⟩
    let J : Finset (Fin n) := Finset.univ.filter fun j =>
      cyclicArc hn σ (rotPerm hn i₀ j) k ∈ ℱ
    have hIJ : I.card = J.card := by
      refine Finset.card_bij (fun i _ => (rotPerm hn i₀).symm i) ?_ ?_ ?_
      · intro i hi
        simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa using hi
      · intro _ _ _ _ h; exact (rotPerm hn i₀).symm.injective h
      · intro j hj
        refine ⟨rotPerm hn i₀ j, ?_, by simp⟩
        simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj
    have h0J : (⟨0, hn⟩ : Fin n) ∈ J := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
      have : rotPerm hn i₀ ⟨0, hn⟩ = i₀ := by
        apply Fin.ext; change (i₀.val + 0) % n = i₀.val; simp [Nat.mod_eq_of_lt i₀.isLt]
      rw [this]
      exact (Finset.mem_filter.mp hi₀).2
    -- Helper: membership in `cyclicArc hn σ (rotPerm hn i₀ j) k`
    have hmem_arc : ∀ (j : Fin n) (x : Fin n),
        x ∈ cyclicArc hn σ (rotPerm hn i₀ j) k →
        ∃ t : ℕ, t < k ∧ x = σ (rotPerm hn i₀ ⟨(j.val + t) % n, Nat.mod_lt _ hn⟩) := by
      intro j x hx
      simp only [cyclicArc, prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨t, ht, rfl⟩
      refine ⟨t.val, ht, ?_⟩
      show σ (rotPerm hn (rotPerm hn i₀ j) t) = σ (rotPerm hn i₀ ⟨(j.val + t.val) % n, Nat.mod_lt _ hn⟩)
      congr 1; apply Fin.ext
      change ((i₀.val + j.val) % n + t.val) % n = (i₀.val + (j.val + t.val) % n) % n
      simp [Nat.add_assoc]
    -- Every `j ∈ J.erase 0` lies in `{1, ..., k-1} ∪ {n-k+1, ..., n-1}`
    have hj_range : ∀ j ∈ J.erase ⟨0, hn⟩, j.val < k ∨ n - k < j.val := by
      intro j hj
      have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
      have hjne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rcases hint _ (Finset.mem_filter.mp h0J).2 _ (Finset.mem_filter.mp hjJ).2 with ⟨x, hx⟩
      rcases hmem_arc ⟨0, hn⟩ x (Finset.mem_inter.mp hx).1 with ⟨t₁, ht₁, hx₁⟩
      rcases hmem_arc j x (Finset.mem_inter.mp hx).2 with ⟨t₂, ht₂, hx₂⟩
      have hidx : (0 + t₁) % n = (j.val + t₂) % n :=
        congrArg Fin.val ((rotPerm hn i₀).injective (σ.injective (hx₁.symm.trans hx₂)))
      by_contra hmid
      push_neg at hmid
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
      omega
    -- Map `J.erase 0` injectively into `Fin (k - 1)` pairing `t ↔ n - k + t`
    have hmap : ∀ j ∈ J.erase ⟨0, hn⟩,
        (if j.val < k then j.val - 1 else j.val - (n - k) - 1) < k - 1 := by
      intro j hj
      have hjne : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rcases hj_range j hj with h | h
      · simp [h]; omega
      · have hnot : ¬ j.val < k := by omega
        simp [hnot]; have := j.isLt; omega
    let g : Fin n → ℕ := fun j => if j.val < k then j.val - 1 else j.val - (n - k) - 1
    have hginj : Set.InjOn g (J.erase ⟨0, hn⟩) := by
      intro j₁ hj₁ j₂ hj₂ hg
      have h1ne : j₁.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp hj₁)).1 (show j₁ = ⟨0, hn⟩ from Fin.ext h)
      have h2ne : j₂.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_coe.mp hj₂)).1 (show j₂ = ⟨0, hn⟩ from Fin.ext h)
      have h1r := hj_range j₁ hj₁
      have h2r := hj_range j₂ hj₂
      have hpair_disj : ∀ a b : Fin n, a ∈ J → b ∈ J → a.val < k → b.val = a.val + (n - k) → False := by
        intro a b ha hb ha_lt hb_eq
        rcases hint _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 with ⟨x, hx⟩
        rcases hmem_arc a x (Finset.mem_inter.mp hx).1 with ⟨t₁, ht₁, hx₁⟩
        rcases hmem_arc b x (Finset.mem_inter.mp hx).2 with ⟨t₂, ht₂, hx₂⟩
        have hidx : (a.val + t₁) % n = (b.val + t₂) % n :=
          congrArg Fin.val ((rotPerm hn i₀).injective (σ.injective (hx₁.symm.trans hx₂)))
        rw [hb_eq] at hidx
        by_cases hwrap : a.val + (n - k) + t₂ < n
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hwrap] at hidx; omega
        · have hmod2 : (a.val + (n - k) + t₂) % n = a.val + t₂ - k := by
            rw [show a.val + (n - k) + t₂ = (a.val + t₂ - k) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [Nat.mod_eq_of_lt (by omega), hmod2] at hidx; omega
      by_cases c1 : j₁.val < k <;> by_cases c2 : j₂.val < k
      · simp only [g, c1, c2, ↓reduceIte] at hg; exact Fin.ext (by omega)
      · simp only [g, c1, c2, ↓reduceIte] at hg
        exact (hpair_disj j₁ j₂ (Finset.mem_of_mem_erase hj₁) (Finset.mem_of_mem_erase hj₂)
          c1 (by omega)).elim
      · simp only [g, c1, c2, ↓reduceIte] at hg
        exact (hpair_disj j₂ j₁ (Finset.mem_of_mem_erase hj₂) (Finset.mem_of_mem_erase hj₁)
          c2 (by omega)).elim
      · simp only [g, c1, c2, ↓reduceIte] at hg; exact Fin.ext (by omega)
    have hcard_er : (J.erase ⟨0, hn⟩).card ≤ k - 1 := by
      calc (J.erase ⟨0, hn⟩).card
          = ((J.erase ⟨0, hn⟩).image g).card := (Finset.card_image_of_injOn hginj).symm
        _ ≤ (Finset.range (k - 1)).card := by
            refine Finset.card_le_card fun y hy => ?_
            rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
            exact Finset.mem_range.mpr (hmap j hj)
        _ = k - 1 := Finset.card_range _
    rw [hIJ, ← Finset.card_erase_add_one h0J]
    omega
  · show I.card ≤ k
    rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.card_empty]
    omega

/-- **Erdős–Ko–Rado Theorem**: for `1 ≤ k` and `2 * k ≤ n`, every `k`-uniform intersecting family
in `2^{Fin n}` has size at most `C(n - 1, k - 1)`. -/
theorem erdos_ko_rado {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k ≤ n)
    (ℱ : Finset (Finset (Fin n))) (huni : IsUniform k ℱ) (hint : IsIntersecting ℱ) :
    ℱ.card ≤ Nat.choose (n - 1) (k - 1) := by
  have hn : 0 < n := by omega
  let P : Finset (Equiv.Perm (Fin n) × Fin n) :=
    Finset.univ.filter fun p => cyclicArc hn p.1 p.2 k ∈ ℱ
  -- Upper bound by summing over permutations `σ`
  have hup : P.card ≤ n.factorial * k := by
    have hsum : P.card = ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter fun i : Fin n => cyclicArc hn σ i k ∈ ℱ).card := by
      have := Finset.card_eq_sum_card_fiberwise
        (s := P) (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
      rw [this]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]; exact hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      · intro i hi
        refine ⟨(σ, i), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨hi, trivial⟩
    rw [hsum]
    calc ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter fun i => cyclicArc hn σ i k ∈ ℱ).card
        ≤ ∑ _σ : Equiv.Perm (Fin n), k := Finset.sum_le_sum fun σ _ => katona_cycle_bound hk hnk ℱ hint σ
      _ = n.factorial * k := by simp [Fintype.card_perm]
  -- Exact count by summing over `(i, A)`
  have hlo : P.card = n * ℱ.card * (k.factorial * (n - k).factorial) := by
    have hsum : P.card = ∑ i : Fin n, ∑ A ∈ ℱ,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => cyclicArc hn σ i k = A).card := by
      have h1 : P.card = ∑ i : Fin n,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cyclicArc hn σ i k ∈ ℱ).card := by
        have := Finset.card_eq_sum_card_fiberwise
          (s := P) (t := (Finset.univ : Finset (Fin n))) (f := Prod.snd) (fun _ _ => by simp)
        rw [this]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [← hp.2]; exact hp.1
        · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
        · intro σ hσ; refine ⟨(σ, i), ?_, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact ⟨hσ, trivial⟩
      rw [h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cyclicArc hn σ i k ∈ ℱ)
        (t := ℱ) (f := fun σ => cyclicArc hn σ i k)
        (fun σ hσ => (Finset.mem_filter.mp hσ).2)
      rw [this]
      refine Finset.sum_congr rfl fun A hA => ?_
      congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by rwa [h], h⟩⟩
    rw [hsum]
    calc ∑ i : Fin n, ∑ A ∈ ℱ, ((Finset.univ.filter fun σ => cyclicArc hn σ i k = A).card)
        = ∑ _i : Fin n, ∑ _A ∈ ℱ, k.factorial * (n - k).factorial :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun A hA =>
            card_perms_cyclicArc_eq hn i A (huni A hA)
      _ = n * ℱ.card * (k.factorial * (n - k).factorial) := by
          simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  rw [hlo] at hup
  have hch := Nat.choose_mul_factorial_mul_factorial (n := n - 1) (k := k - 1) (by omega)
  rw [show n - 1 - (k - 1) = n - k by omega] at hch
  have hnf : n.factorial = n * (n - 1).factorial := by
    have := Nat.mul_factorial_pred (by omega : n ≠ 0); simpa using this.symm
  have hkf : k.factorial = k * (k - 1).factorial := by
    have := Nat.mul_factorial_pred (by omega : k ≠ 0); simpa using this.symm
  have hpos : 0 < n * (k.factorial * (n - k).factorial) :=
    Nat.mul_pos hn (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc ℱ.card * (n * (k.factorial * (n - k).factorial))
      = n * ℱ.card * (k.factorial * (n - k).factorial) := by ring
    _ ≤ n.factorial * k := hup
    _ = n * (n - 1).factorial * k := by rw [hnf]
    _ = n * (Nat.choose (n - 1) (k - 1) * (k - 1).factorial * (n - k).factorial) * k := by rw [← hch]
    _ = Nat.choose (n - 1) (k - 1) * (n * (k * (k - 1).factorial * (n - k).factorial)) := by ring
    _ = Nat.choose (n - 1) (k - 1) * (n * (k.factorial * (n - k).factorial)) := by rw [← hkf]

/-- The 5-cycle `C₅` on `Fin 5` (witness for `R(3, 3) > 5`). -/
def cycle5 : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm _ _ h := h.symm
  loopless u h := by rcases h with h | h <;> omega

instance : DecidableRel cycle5.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val))

lemma cycle5_ramsey33_free : IsCliqueFree cycle5 3 ∧ IsIndepFree cycle5 3 := by
  have hc : ∀ a b c : Fin 5,
      ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ cycle5.Adj a b ∧ cycle5.Adj b c ∧ cycle5.Adj a c) := by decide
  have hi : ∀ a b c : Fin 5,
      ¬ (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ cycle5.Adj a b ∧ ¬ cycle5.Adj b c ∧ ¬ cycle5.Adj a c) := by decide
  constructor
  · intro s ⟨hs, ha⟩
    rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact hc a b c ⟨hab, hbc, hac, ha a (by simp) b (by simp) hab,
      ha b (by simp) c (by simp) hbc, ha a (by simp) c (by simp) hac⟩
  · intro s ⟨hs, ha⟩
    rcases Finset.card_eq_three.mp hs with ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact hi a b c ⟨hab, hbc, hac, ha a (by simp) b (by simp) hab,
      ha b (by simp) c (by simp) hbc, ha a (by simp) c (by simp) hac⟩

/-- Ramsey `R(3, 3) ≤ 6`: every simple graph on `n ≥ 6` vertices has a `3`-clique or `3`-indep set. -/
lemma ramsey_33_upper {n : ℕ} (hn : 6 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∃ s, IsClique G 3 s) ∨ (∃ s, IsIndepSet G 3 s) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let rest := (Finset.univ : Finset (Fin n)).erase v₀
  let N := rest.filter fun u => G.Adj v₀ u
  let M := rest.filter fun u => ¬ G.Adj v₀ u
  have hsum : N.card + M.card = n - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := rest) (p := fun u => G.Adj v₀ u)
    simpa [rest, Finset.card_erase_of_mem] using this
  rcases (show 3 ≤ N.card ∨ 3 ≤ M.card by omega) with hN | hM
  · rcases Finset.exists_subset_card_eq hN with ⟨T, hTN, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have ha : G.Adj v₀ a := (Finset.mem_filter.mp (hTN (by simp))).2
    have hb : G.Adj v₀ b := (Finset.mem_filter.mp (hTN (by simp))).2
    have hc : G.Adj v₀ c := (Finset.mem_filter.mp (hTN (by simp))).2
    by_cases eab : G.Adj a b
    · left; refine ⟨{v₀, a, b}, Finset.card_eq_three.mpr
        ⟨v₀, a, b, G.ne_of_adj ha, G.ne_of_adj hb, hab, rfl⟩, ?_⟩
      intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact ha
      · exact hb
      · exact G.symm ha
      · exact (huv rfl).elim
      · exact eab
      · exact G.symm hb
      · exact G.symm eab
      · exact (huv rfl).elim
    · by_cases eac : G.Adj a c
      · left; refine ⟨{v₀, a, c}, Finset.card_eq_three.mpr
          ⟨v₀, a, c, G.ne_of_adj ha, G.ne_of_adj hc, hac, rfl⟩, ?_⟩
        intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact ha
        · exact hc
        · exact G.symm ha
        · exact (huv rfl).elim
        · exact eac
        · exact G.symm hc
        · exact G.symm eac
        · exact (huv rfl).elim
      · by_cases ebc : G.Adj b c
        · left; refine ⟨{v₀, b, c}, Finset.card_eq_three.mpr
            ⟨v₀, b, c, G.ne_of_adj hb, G.ne_of_adj hc, hbc, rfl⟩, ?_⟩
          intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact hb
          · exact hc
          · exact G.symm hb
          · exact (huv rfl).elim
          · exact ebc
          · exact G.symm hc
          · exact G.symm ebc
          · exact (huv rfl).elim
        · right; refine ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
          intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact eab
          · exact eac
          · exact fun h => eab (G.symm h)
          · exact (huv rfl).elim
          · exact ebc
          · exact fun h => eac (G.symm h)
          · exact fun h => ebc (G.symm h)
          · exact (huv rfl).elim
  · rcases Finset.exists_subset_card_eq hM with ⟨T, hTM, hTcard⟩
    rcases Finset.card_eq_three.mp hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have haM := Finset.mem_filter.mp (hTM (show a ∈ ({a, b, c} : Finset (Fin n)) by simp))
    have hbM := Finset.mem_filter.mp (hTM (show b ∈ ({a, b, c} : Finset (Fin n)) by simp))
    have hcM := Finset.mem_filter.mp (hTM (show c ∈ ({a, b, c} : Finset (Fin n)) by simp))
    have hva : v₀ ≠ a := (Finset.mem_erase.mp haM.1).1.symm
    have hvb : v₀ ≠ b := (Finset.mem_erase.mp hbM.1).1.symm
    have hvc : v₀ ≠ c := (Finset.mem_erase.mp hcM.1).1.symm
    by_cases eab : ¬ G.Adj a b
    · right; refine ⟨{v₀, a, b}, Finset.card_eq_three.mpr ⟨v₀, a, b, hva, hvb, hab, rfl⟩, ?_⟩
      intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact haM.2
      · exact hbM.2
      · exact fun h => haM.2 (G.symm h)
      · exact (huv rfl).elim
      · exact eab
      · exact fun h => hbM.2 (G.symm h)
      · exact fun h => eab (G.symm h)
      · exact (huv rfl).elim
    · by_cases eac : ¬ G.Adj a c
      · right; refine ⟨{v₀, a, c}, Finset.card_eq_three.mpr ⟨v₀, a, c, hva, hvc, hac, rfl⟩, ?_⟩
        intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact haM.2
        · exact hcM.2
        · exact fun h => haM.2 (G.symm h)
        · exact (huv rfl).elim
        · exact eac
        · exact fun h => hcM.2 (G.symm h)
        · exact fun h => eac (G.symm h)
        · exact (huv rfl).elim
      · by_cases ebc : ¬ G.Adj b c
        · right; refine ⟨{v₀, b, c}, Finset.card_eq_three.mpr ⟨v₀, b, c, hvb, hvc, hbc, rfl⟩, ?_⟩
          intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact hbM.2
          · exact hcM.2
          · exact fun h => hbM.2 (G.symm h)
          · exact (huv rfl).elim
          · exact ebc
          · exact fun h => hcM.2 (G.symm h)
          · exact fun h => ebc (G.symm h)
          · exact (huv rfl).elim
        · push_neg at eab eac ebc
          left; refine ⟨{a, b, c}, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩, ?_⟩
          intro u hu v hv huv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact eab
          · exact eac
          · exact G.symm eab
          · exact (huv rfl).elim
          · exact ebc
          · exact G.symm eac
          · exact G.symm ebc
          · exact (huv rfl).elim

/-- Upper-triangular vertex pairs representing potential undirected edges on `Fin n`. -/
abbrev EdgeSlot (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private lemma card_edgeSlot (n : ℕ) : Fintype.card (EdgeSlot n) = n.choose 2 := by
  have h1 : Fintype.card (EdgeSlot n) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  rw [h1, card_lt_pairs, Nat.choose_two_right]

private lemma card_edgeSlots_in {n : ℕ} (S : Finset (Fin n)) :
    ((Finset.univ : Finset (EdgeSlot n)).filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S).card =
      S.card.choose 2 := by
  have hbij :
      ((Finset.univ : Finset (EdgeSlot n)).filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S).card =
      ((S ×ˢ S).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at he ⊢
      exact ⟨he, e.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨p, hp.2⟩, by simp [hp.1], rfl⟩
  rw [hbij, card_lt_pairs_on, Nat.choose_two_right]

/-- Simple graph determined by a Boolean coloring of `EdgeSlot n`. -/
def graphOfColoring {n : ℕ} (c : EdgeSlot n → Bool) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then c ⟨(u, v), h⟩ = true
             else if h' : v < u then c ⟨(v, u), h'⟩ = true
             else False
  symm u v h := by
    by_cases h1 : u < v
    · simp only [h1, ↓reduceDIte] at h
      simp [not_lt_of_gt h1, h1, h]
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at h
        simp [h2, h]
      · simp [h1, h2] at h
  loopless u h := by simp at h

/-- **Erdős (1947) Probabilistic Method Theorem**: whenever `C(n, k) · 2 < 2^{C(k, 2)}`, there
exists a simple graph on `Fin n` with no `k`-clique and no `k`-independent set. -/
theorem erdos_ramsey_prob_bound {n k : ℕ} (hcond : n.choose k * 2 < 2 ^ k.choose 2) :
    ∃ G : SimpleGraph (Fin n), IsCliqueFree G k ∧ IsIndepFree G k := by
  classical
  let Ω := EdgeSlot n → Bool
  let badSet (S : Finset (Fin n)) (b : Bool) : Finset Ω :=
    Finset.univ.filter fun c =>
      ∀ e : EdgeSlot n, e.1.1 ∈ S → e.1.2 ∈ S → c e = b
  let allBad : Finset Ω :=
    (Finset.univ.powersetCard k).biUnion fun S => badSet S true ∪ badSet S false
  have hcard_badSet : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∀ b : Bool,
      (badSet S b).card = 2 ^ (n.choose 2 - k.choose 2) := by
    intro S hS b
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let E_S : Finset (EdgeSlot n) := Finset.univ.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S
    have hEScard : E_S.card = k.choose 2 := by rw [card_edgeSlots_in S, hSk]
    have hbij : (badSet S b).card = Fintype.card ({e : EdgeSlot n // e ∉ E_S} → Bool) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨c, _⟩ ⟨e, _⟩ => c e
          invFun := fun f =>
            ⟨fun e => if he : e ∈ E_S then b else f ⟨e, he⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => by
               have he : e ∈ E_S := by simp [E_S, h1, h2]
               simp [he]⟩⟩
          left_inv := fun ⟨c, hc⟩ => by
            apply Subtype.ext; funext e
            by_cases he : e ∈ E_S
            · simp only [he, ↓reduceDIte]
              have h12 := (Finset.mem_filter.mp he).2
              exact ((Finset.mem_filter.mp hc).2 e h12.1 h12.2).symm
            · simp [he]
          right_inv := fun f => by
            funext ⟨e, he⟩; simp [he] }
    rw [hbij, Fintype.card_fun, Fintype.card_bool]
    congr 1
    rw [Fintype.card_subtype_compl, card_edgeSlot, Fintype.card_coe, hEScard]
  have hbad_le : allBad.card ≤ n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2) := by
    calc allBad.card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (badSet S true ∪ badSet S false).card := Finset.card_biUnion_le
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ((badSet S true).card + (badSet S false).card) :=
          Finset.sum_le_sum fun S _ => Finset.card_union_le _ _
      _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            2 * 2 ^ (n.choose 2 - k.choose 2) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hcard_badSet S hS true, hcard_badSet S hS false, two_mul]
      _ = n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  have hlt_tot : allBad.card < (Finset.univ : Finset Ω).card := by
    have htot : (Finset.univ : Finset Ω).card = 2 ^ n.choose 2 := by
      simp [Ω, Fintype.card_fun, card_edgeSlot]
    rw [htot]
    by_cases hkn : k ≤ n
    · have hch_le : k.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hkn
      calc allBad.card
          ≤ n.choose k * 2 * 2 ^ (n.choose 2 - k.choose 2) := hbad_le
        _ < 2 ^ k.choose 2 * 2 ^ (n.choose 2 - k.choose 2) :=
            Nat.mul_lt_mul_of_pos_right hcond (Nat.pow_pos (by omega))
        _ = 2 ^ n.choose 2 := by rw [← pow_add, Nat.add_sub_cancel' hch_le]
    · have h0 : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, zero_mul, zero_mul] at hbad_le
      have : allBad.card = 0 := by omega
      rw [this]
      exact Nat.pow_pos (by omega)
  have hex : ∃ c : Ω, c ∉ allBad := by
    by_contra hall
    push_neg at hall
    have : (Finset.univ : Finset Ω) ⊆ allBad := fun c _ => hall c
    have := Finset.card_le_card this
    omega
  rcases hex with ⟨c, hc⟩
  refine ⟨graphOfColoring c, ?_, ?_⟩
  · intro S ⟨hSk, hadj⟩
    apply hc
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩, ?_⟩
    apply Finset.mem_union_left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => ?_⟩
    have := hadj e.1.1 h1 e.1.2 h2 (ne_of_lt e.2)
    simpa [graphOfColoring, e.2] using this
  · intro S ⟨hSk, hadj⟩
    apply hc
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩, ?_⟩
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => ?_⟩
    have := hadj e.1.1 h1 e.1.2 h2 (ne_of_lt e.2)
    simp only [graphOfColoring, e.2, ↓reduceDIte, Bool.not_eq_true] at this
    exact this

/-- Closed-form Erdős (1947) lower bound: for ALL `k ≥ 3` and `n ≤ 2^{(k-1)/2}` (hence also
`n ≤ 2^{k/2 - 1}`), there exists a graph on `Fin n` with no `k`-clique and no `k`-indep set. -/
theorem erdos_ramsey_exp_lower {k n : ℕ} (hk : 3 ≤ k)
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) - 1) / 2)) :
    ∃ G : SimpleGraph (Fin n), IsCliqueFree G k ∧ IsIndepFree G k := by
  apply erdos_ramsey_prob_bound
  have hkf : 2 < k.factorial := by
    have h3 : Nat.factorial 3 ≤ k.factorial := Nat.factorial_le hk
    norm_num [Nat.factorial] at h3 ⊢
    omega
  have hdesc : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hpow : (n : ℝ) ^ k ≤ (2 : ℝ) ^ (k.choose 2) := by
    calc (n : ℝ) ^ k
        ≤ ((2 : ℝ) ^ (((k : ℝ) - 1) / 2)) ^ k := by
          exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn k
      _ = (2 : ℝ) ^ ((((k : ℝ) - 1) / 2) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (k.choose 2 : ℝ) := by
          congr 1
          have h2 : 2 * k.choose 2 = k * (k - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
          have h2r : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
            have := congrArg (fun m : ℕ => (m : ℝ)) h2
            push_cast at this
            rw [Nat.cast_sub (by omega : 1 ≤ k)] at this
            simpa using this
          linarith
      _ = (2 : ℝ) ^ (k.choose 2) := Real.rpow_natCast 2 _
  have hpow_nat : n ^ k ≤ 2 ^ k.choose 2 := by exact_mod_cast hpow
  have hmul : n.choose k * 2 * k.factorial < 2 ^ k.choose 2 * k.factorial := by
    calc n.choose k * 2 * k.factorial
        = 2 * (n.choose k * k.factorial) := by ring
      _ ≤ 2 * n ^ k := Nat.mul_le_mul_left 2 hdesc
      _ ≤ 2 * 2 ^ k.choose 2 := Nat.mul_le_mul_left 2 hpow_nat
      _ < k.factorial * 2 ^ k.choose 2 :=
          Nat.mul_lt_mul_of_pos_right hkf (Nat.pow_pos (by omega))
      _ = 2 ^ k.choose 2 * k.factorial := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- Packaged Theorem 2: Erdős–Ko–Rado with star attainment, exact Ramsey `R(3, 3) = 6`, and
Erdős (1947) probabilistic exponential lower bound. -/
theorem erdos_ko_rado_and_ramsey_bounds :
    (∀ {n k : ℕ}, 1 ≤ k → 2 * k ≤ n →
      (∀ (ℱ : Finset (Finset (Fin n))), IsUniform k ℱ → IsIntersecting ℱ →
        ℱ.card ≤ Nat.choose (n - 1) (k - 1)) ∧
      ∃ 𝒮 : Finset (Finset (Fin n)),
        IsUniform k 𝒮 ∧ IsIntersecting 𝒮 ∧ 𝒮.card = Nat.choose (n - 1) (k - 1)) ∧
    (∀ n : ℕ,
      (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (∃ s, IsClique G 3 s) ∨ (∃ s, IsIndepSet G 3 s)) ↔ 6 ≤ n) ∧
    (∀ {k n : ℕ}, 3 ≤ k → (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2 - 1) →
      ∃ G : SimpleGraph (Fin n), IsCliqueFree G k ∧ IsIndepFree G k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n k hk hnk
    have hn : 0 < n := by omega
    refine ⟨fun ℱ hu hi => erdos_ko_rado hk hnk ℱ hu hi, ?_⟩
    let v0 : Fin n := ⟨0, hn⟩
    let 𝒮 : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).erase v0).powersetCard (k - 1) |>.image (insert v0)
    refine ⟨𝒮, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      have hv0 : v0 ∉ B := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 h)).1 rfl
      rw [Finset.card_insert_of_notMem hv0, (Finset.mem_powersetCard.mp hB).2]; omega
    · intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨A', _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B', _, rfl⟩
      exact ⟨v0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
    · rw [Finset.card_image_of_injOn]
      · simp [Finset.card_powersetCard, Finset.card_erase_of_mem]
      · intro B₁ hB₁ B₂ hB₂ heq
        have h1 : v0 ∉ B₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB₁)).1 h)).1 rfl
        have h2 : v0 ∉ B₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB₂)).1 h)).1 rfl
        have := congrArg (fun S => S.erase v0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · intro n
    constructor
    · intro hall
      by_contra hlt
      push_neg at hlt
      let emb : Fin n → Fin 5 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
      let G : SimpleGraph (Fin n) :=
        { Adj := fun u v => cycle5.Adj (emb u) (emb v)
          symm := fun _ _ h => cycle5.symm h
          loopless := fun _ h => cycle5.loopless _ h }
      letI : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (cycle5.Adj (emb u) (emb v)))
      have hinj : Function.Injective emb := fun x₁ x₂ h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
      rcases hall G with ⟨s, hsc, hsa⟩ | ⟨s, hsc, hsa⟩
      · refine cycle5_ramsey33_free.1 (s.image emb) ⟨by rw [Finset.card_image_of_injective _ hinj, hsc], ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        exact hsa u hu v hv fun huv => hab (by rw [huv])
      · refine cycle5_ramsey33_free.2 (s.image emb) ⟨by rw [Finset.card_image_of_injective _ hinj, hsc], ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        exact hsa u hu v hv fun huv => hab (by rw [huv])
    · intro hn6 G _
      exact ramsey_33_upper hn6 G
  · intro k n hk hn
    exact erdos_ramsey_exp_lower hk (le_trans hn (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))

/-! ## Section 3: Lopsided Asymmetric & Symmetric LLL and Schwartz–Zippel Lemma -/

/-- Finite probability of event `E` under probability mass function `p`. -/
def finProb {Ω : Type*} (p : Ω → ℝ) (E : Finset Ω) : ℝ := ∑ ω ∈ E, p ω

/-- Event that none of the bad events indexed by `S` occur. -/
def avoidSet {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (A : Fin m → Finset Ω) (S : Finset (Fin m)) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

private lemma finProb_nonneg {Ω : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (E : Finset Ω) :
    0 ≤ finProb p E := Finset.sum_nonneg fun ω _ => hp ω

private lemma finProb_mono {Ω : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {E₁ E₂ : Finset Ω}
    (h : E₁ ⊆ E₂) : finProb p E₁ ≤ finProb p E₂ := Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hp ω

private lemma finProb_avoid_insert {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (p : Ω → ℝ) (A : Fin m → Finset Ω) (k : Fin m) (S : Finset (Fin m)) :
    finProb p (avoidSet A (insert k S)) =
      finProb p (avoidSet A S) - finProb p (A k ∩ avoidSet A S) := by
  have hpart : avoidSet A S = avoidSet A (insert k S) ∪ (A k ∩ avoidSet A S) := by
    ext ω
    simp only [avoidSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_inter]
    by_cases hω : ω ∈ A k
    · constructor
      · intro h; exact Or.inr ⟨hω, h⟩
      · rintro (h | ⟨_, h⟩)
        · exact fun j hj => h j (Or.inr hj)
        · exact h
    · constructor
      · intro h; exact Or.inl fun j hj => hj.elim (fun hjk => hjk ▸ hω) (h j)
      · rintro (h | ⟨h1, _⟩)
        · exact fun j hj => h j (Or.inr hj)
        · exact (hω h1).elim
  have hdisj : Disjoint (avoidSet A (insert k S)) (A k ∩ avoidSet A S) := by
    rw [Finset.disjoint_left]; intro ω h1 h2
    simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_inter] at h1 h2
    exact h1 k (Or.inl rfl) h2.1
  have hsu : ∑ ω ∈ avoidSet A S, p ω =
      ∑ ω ∈ avoidSet A (insert k S), p ω + ∑ ω ∈ A k ∩ avoidSet A S, p ω := by
    conv_lhs => rw [hpart]
    exact Finset.sum_union hdisj
  unfold finProb
  linarith

/-- **Asymmetric (Lopsided) Lovász Local Lemma** on any finite probability space. -/
theorem asymmetric_lll {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ}
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (A : Fin m → Finset Ω) (Γ : Fin m → Finset (Fin m)) (x : Fin m → ℝ)
    (hx_nn : ∀ i, 0 ≤ x i) (hx_lt : ∀ i, x i < 1)
    (hindep : ∀ i : Fin m, ∀ S : Finset (Fin m),
      Disjoint S (insert i (Γ i)) → 0 < finProb p (avoidSet A S) →
        finProb p (A i ∩ avoidSet A S) ≤ finProb p (A i) * finProb p (avoidSet A S))
    (hbound : ∀ i : Fin m, finProb p (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    (∏ i : Fin m, (1 - x i)) ≤ finProb p (avoidSet A Finset.univ) ∧
    0 < finProb p (avoidSet A Finset.univ) := by
  classical
  have hprod_pos : ∀ T : Finset (Fin m), 0 < ∏ j ∈ T, (1 - x j) := fun T =>
    Finset.prod_pos fun j _ => by linarith [hx_lt j]
  have hprod_le_one : ∀ T : Finset (Fin m), ∏ j ∈ T, (1 - x j) ≤ 1 := fun T =>
    Finset.prod_le_one (fun j _ => by linarith [hx_lt j]) (fun j _ => by linarith [hx_nn j])
  have hprod_anti : ∀ {T₁ T₂ : Finset (Fin m)}, T₁ ⊆ T₂ →
      ∏ j ∈ T₂, (1 - x j) ≤ ∏ j ∈ T₁, (1 - x j) := by
    intro T₁ T₂ hsub
    have : ∏ j ∈ T₂, (1 - x j) = (∏ j ∈ T₂ \ T₁, (1 - x j)) * ∏ j ∈ T₁, (1 - x j) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    rw [this]
    exact mul_le_of_le_one_left (le_of_lt (hprod_pos T₁)) (hprod_le_one _)
  have hind : ∀ c : ℕ, ∀ S : Finset (Fin m), S.card = c →
      (∏ j ∈ S, (1 - x j)) ≤ finProb p (avoidSet A S) ∧
      ∀ i : Fin m, i ∉ S → finProb p (A i ∩ avoidSet A S) ≤ x i * finProb p (avoidSet A S) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro S hSc
      by_cases hSe : S = ∅
      · subst hSe
        have hav : avoidSet A (∅ : Finset (Fin m)) = Finset.univ := by
          ext ω; simp [avoidSet]
        have hpav : finProb p Finset.univ = 1 := hp_sum
        refine ⟨by simp [hav, hpav], fun i _ => ?_⟩
        rw [hav, Finset.inter_univ, hpav, mul_one]
        calc finProb p (A i)
            ≤ x i * ∏ j ∈ Γ i, (1 - x j) := hbound i
          _ ≤ x i * 1 := mul_le_mul_of_nonneg_left (hprod_le_one _) (hx_nn i)
          _ = x i := mul_one _
      · rcases Finset.nonempty_iff_ne_empty.mpr hSe with ⟨k, hk⟩
        have hpart1 : (∏ j ∈ S, (1 - x j)) ≤ finProb p (avoidSet A S) := by
          let S' := S.erase k
          have hS'card : S'.card < c := by rw [← hSc]; exact Finset.card_erase_lt_of_mem hk
          have hIH := ih S'.card hS'card S' rfl
          have hrec := finProb_avoid_insert p A k S'
          rw [Finset.insert_erase hk] at hrec
          rw [hrec]
          have h1 := hIH.2 k (Finset.notMem_erase k S)
          calc ∏ j ∈ S, (1 - x j)
              = (1 - x k) * ∏ j ∈ S', (1 - x j) := (Finset.mul_prod_erase S _ hk).symm
            _ ≤ (1 - x k) * finProb p (avoidSet A S') :=
                mul_le_mul_of_nonneg_left hIH.1 (by linarith [hx_lt k])
            _ = finProb p (avoidSet A S') - x k * finProb p (avoidSet A S') := by ring
            _ ≤ finProb p (avoidSet A S') - finProb p (A k ∩ avoidSet A S') := by linarith
        refine ⟨hpart1, fun i hi => ?_⟩
        let S₁ := S ∩ Γ i
        let S₂ := S \ Γ i
        have hdisj2 : Disjoint S₂ (insert i (Γ i)) := by
          rw [Finset.disjoint_left]; intro j hj hji
          simp only [S₂, Finset.mem_sdiff, Finset.mem_insert] at hj hji
          rcases hji with rfl | hΓ
          · exact hi hj.1
          · exact hj.2 hΓ
        have hSsub : avoidSet A S ⊆ avoidSet A S₂ := by
          intro ω hω; simp only [avoidSet, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          exact fun j hj => hω j (Finset.mem_sdiff.mp hj).1
        have hS2pos : 0 < finProb p (avoidSet A S₂) :=
          lt_of_lt_of_le (hprod_pos S) (le_trans hpart1 (finProb_mono hp_nn hSsub))
        have hpeel : ∀ D : Finset (Fin m), D ⊆ S₁ →
            (∏ j ∈ D, (1 - x j)) * finProb p (avoidSet A S₂) ≤ finProb p (avoidSet A (S₂ ∪ D)) := by
          intro D
          induction D using Finset.induction_on with
          | empty => intro _; simp
          | @insert j D' hjD' ihD' =>
            intro hsubD
            have hD'sub : D' ⊆ S₁ := subset_trans (Finset.subset_insert _ _) hsubD
            have hjS₁ : j ∈ S₁ := hsubD (Finset.mem_insert_self _ _)
            have hjS2 : j ∉ S₂ := by
              intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hjS₁).2
            have hjT : j ∉ S₂ ∪ D' := by simp [hjS2, hjD']
            have hTsub : S₂ ∪ D' ⊆ S := Finset.union_subset Finset.sdiff_subset
              (subset_trans hD'sub Finset.inter_subset_left)
            have hTlt : (S₂ ∪ D').card < c := by
              rw [← hSc]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hTsub, fun h => hjT (h ▸ (Finset.mem_inter.mp hjS₁).1)⟩)
            have hIHT := (ih (S₂ ∪ D').card hTlt (S₂ ∪ D') rfl).2 j hjT
            have hrec := finProb_avoid_insert p A j (S₂ ∪ D')
            rw [show insert j (S₂ ∪ D') = S₂ ∪ insert j D' by ext; simp] at hrec
            rw [Finset.prod_insert hjD', mul_assoc, hrec]
            calc (1 - x j) * ((∏ t ∈ D', (1 - x t)) * finProb p (avoidSet A S₂))
                ≤ (1 - x j) * finProb p (avoidSet A (S₂ ∪ D')) :=
                  mul_le_mul_of_nonneg_left (ihD' hD'sub) (by linarith [hx_lt j])
              _ = finProb p (avoidSet A (S₂ ∪ D')) - x j * finProb p (avoidSet A (S₂ ∪ D')) := by ring
              _ ≤ finProb p (avoidSet A (S₂ ∪ D')) - finProb p (A j ∩ avoidSet A (S₂ ∪ D')) := by
                  linarith
        have hS1S2 : S₂ ∪ S₁ = S := by
          ext j; simp only [S₁, S₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        have hpeel_full : (∏ j ∈ S₁, (1 - x j)) * finProb p (avoidSet A S₂) ≤ finProb p (avoidSet A S) := by
          have := hpeel S₁ Finset.Subset.rfl
          rwa [hS1S2] at this
        calc finProb p (A i ∩ avoidSet A S)
            ≤ finProb p (A i ∩ avoidSet A S₂) :=
              finProb_mono hp_nn (Finset.inter_subset_inter_left hSsub)
          _ ≤ finProb p (A i) * finProb p (avoidSet A S₂) := hindep i S₂ hdisj2 hS2pos
          _ ≤ (x i * ∏ j ∈ Γ i, (1 - x j)) * finProb p (avoidSet A S₂) :=
              mul_le_mul_of_nonneg_right (hbound i) (le_of_lt hS2pos)
          _ ≤ (x i * ∏ j ∈ S₁, (1 - x j)) * finProb p (avoidSet A S₂) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hprod_anti Finset.inter_subset_right) (hx_nn i))
                (le_of_lt hS2pos)
          _ = x i * ((∏ j ∈ S₁, (1 - x j)) * finProb p (avoidSet A S₂)) := by ring
          _ ≤ x i * finProb p (avoidSet A S) := mul_le_mul_of_nonneg_left hpeel_full (hx_nn i)
  have hfinal := (hind Finset.univ.card Finset.univ rfl).1
  exact ⟨hfinal, lt_of_lt_of_le (hprod_pos _) hfinal⟩

/-- **Symmetric Lovász Local Lemma**: `e · p_max · (d + 1) ≤ 1 ⇒ Pr[⋂ A_iᶜ] > 0`. -/
theorem symmetric_lll {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m d : ℕ}
    (p : Ω → ℝ) (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω : Ω, p ω = 1)
    (A : Fin m → Finset Ω) (Γ : Fin m → Finset (Fin m)) (pmax : ℝ)
    (hdeg : ∀ i, (Γ i).card ≤ d) (hpmax : ∀ i, finProb p (A i) ≤ pmax)
    (hcond : Real.exp 1 * pmax * ((d : ℝ) + 1) ≤ 1)
    (hindep : ∀ i : Fin m, ∀ S : Finset (Fin m),
      Disjoint S (insert i (Γ i)) → 0 < finProb p (avoidSet A S) →
        finProb p (A i ∩ avoidSet A S) ≤ finProb p (A i) * finProb p (avoidSet A S)) :
    0 < finProb p (avoidSet A Finset.univ) := by
  by_cases hd0 : d = 0
  · subst hd0
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hp_lt : pmax < 1 := by
      simp only [Nat.cast_zero, zero_add, mul_one] at hcond
      by_contra hge; push_neg at hge; nlinarith
    -- Simply handle m = 0 directly
    by_cases hm0 : m = 0
    · subst hm0
      have : avoidSet A (Finset.univ : Finset (Fin 0)) = Finset.univ := by ext ω; simp [avoidSet]
      rw [this, show finProb p Finset.univ = 1 from hp_sum]; norm_num
    · have hp_nonneg : 0 ≤ pmax :=
        le_trans (finProb_nonneg hp_nn (A ⟨0, Nat.pos_of_ne_zero hm0⟩)) (hpmax _)
      refine (asymmetric_lll p hp_nn hp_sum A Γ (fun _ => pmax) (fun _ => hp_nonneg)
        (fun _ => hp_lt) hindep ?_).2
      intro i
      have hG0 : Γ i = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hdeg i))
      simp [hG0, hpmax i]
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have hx_eq : ∀ _ : Fin m, (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := fun _ => by positivity
    have hx_lt : ∀ _ : Fin m, 1 / ((d : ℝ) + 1) < 1 := fun _ => by
      rw [div_lt_one hd1pos]; linarith
    have hpow_le : (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ Real.exp 1 := by
      calc (((d : ℝ) + 1) / (d : ℝ)) ^ d
          = (1 / (d : ℝ) + 1) ^ d := by congr 1; field_simp; ring
        _ ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d
        _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
        _ = Real.exp 1 := by congr 1; field_simp
    refine (asymmetric_lll p hp_nn hp_sum A Γ (fun _ => 1 / ((d : ℝ) + 1)) hx_eq hx_lt hindep ?_).2
    intro i
    calc finProb p (A i)
        ≤ pmax := hpmax i
      _ ≤ (1 / ((d : ℝ) + 1)) * ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
          have hrat_pos : 0 < (((d : ℝ) + 1) / (d : ℝ)) ^ d := by positivity
          have hinv : ((d : ℝ) / ((d : ℝ) + 1)) ^ d = ((((d : ℝ) + 1) / (d : ℝ)) ^ d)⁻¹ := by
            rw [← inv_pow, inv_div]
          rw [hinv]
          have : pmax * (((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d) ≤ 1 := by
            calc pmax * (((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d)
                = (((d : ℝ) + 1) / (d : ℝ)) ^ d * (pmax * ((d : ℝ) + 1)) := by ring
              _ ≤ Real.exp 1 * (pmax * ((d : ℝ) + 1)) := by
                  have hpm : 0 ≤ pmax := by
                    have : 0 ≤ finProb p (A i) := finProb_nonneg hp_nn _
                    exact le_trans this (hpmax i)
                  exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
              _ = Real.exp 1 * pmax * ((d : ℝ) + 1) := by ring
              _ ≤ 1 := hcond
          have hden : 0 < ((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d := mul_pos hd1pos hrat_pos
          calc pmax ≤ 1 / (((d : ℝ) + 1) * (((d : ℝ) + 1) / (d : ℝ)) ^ d) :=
                (le_div_iff₀ hden).mpr this
            _ = (1 / ((d : ℝ) + 1)) * ((((d : ℝ) + 1) / (d : ℝ)) ^ d)⁻¹ := by field_simp
      _ = (1 / ((d : ℝ) + 1)) * ∏ _j ∈ Finset.range d, (1 - 1 / ((d : ℝ) + 1)) := by
          congr 1; rw [Finset.prod_const, Finset.card_range]; congr 1; field_simp; ring
      _ ≤ (1 / ((d : ℝ) + 1)) * ∏ j ∈ Γ i, (1 - 1 / ((d : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Finset.prod_const, Finset.prod_const, Finset.card_range]
          exact pow_le_pow_of_le_one (by linarith [hx_lt i]) (by linarith [hx_eq i]) (hdeg i)

/-- Self-contained variable-peeling homomorphism `K[X₀, ..., Xₙ] →+* (K[X₁, ..., Xₙ])[T]`. -/
private noncomputable def peelVar {K : Type*} [CommRing K] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) K →+* Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.cases Polynomial.X (fun j => Polynomial.C (MvPolynomial.X j)))

/-- Inverse homomorphism `(K[X₁, ..., Xₙ])[T] →+* K[X₀, ..., Xₙ]`. -/
private noncomputable def unpeelVar {K : Type*} [CommRing K] {n : ℕ} :
    Polynomial (MvPolynomial (Fin n) K) →+* MvPolynomial (Fin (n + 1)) K :=
  Polynomial.eval₂RingHom (MvPolynomial.rename Fin.succ).toRingHom (MvPolynomial.X 0)

private lemma unpeelVar_peelVar {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) : unpeelVar (peelVar p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [peelVar, unpeelVar]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    cases i using Fin.cases <;> simp [peelVar, unpeelVar]

private lemma peelVar_ne_zero {K : Type*} [CommRing K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) : peelVar p ≠ 0 := fun h =>
  hp (by rw [← unpeelVar_peelVar p, h, map_zero])

private lemma eval_peelVar {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) K) (a : K) (y : Fin n → K) :
    MvPolynomial.eval (Fin.cons a y) p =
      Polynomial.eval a ((peelVar p).map (MvPolynomial.eval y)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [peelVar]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    cases i using Fin.cases <;> simp [peelVar]

private noncomputable def tailFinsupp {n : ℕ} (s : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => s j.succ)

private lemma tailFinsupp_apply {n : ℕ} (s : Fin (n + 1) →₀ ℕ) (j : Fin n) :
    tailFinsupp s j = s j.succ := by simp [tailFinsupp]

private lemma sum_eq_head_add_tail {n : ℕ} (s : Fin (n + 1) →₀ ℕ) :
    s.sum (fun _ e => e) = s 0 + (tailFinsupp s).sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_succ]
  congr 1

private lemma peelVar_monomial {K : Type*} [CommRing K] {n : ℕ}
    (s : Fin (n + 1) →₀ ℕ) (c : K) :
    peelVar (MvPolynomial.monomial s c) =
      Polynomial.monomial (s 0) (MvPolynomial.monomial (tailFinsupp s) c) := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_succ]
  simp only [map_mul, map_pow, map_prod, peelVar, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
    RingHom.comp_apply, Fin.cases_zero, Fin.cases_succ, tailFinsupp_apply]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp_rw [map_pow]
  ring

private lemma totalDegree_finset_sum_le {K : Type*} [CommRing K] {ι : Type*} {σ : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.totalDegree_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hf a (Finset.mem_insert_self _ _)) ?_)
    exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma peelVar_deg_le {K : Type*} [CommRing K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    (peelVar p).natDegree + (peelVar p).leadingCoeff.totalDegree ≤ p.totalDegree := by
  classical
  let q := peelVar p
  have hq : q ≠ 0 := peelVar_ne_zero hp
  let k := q.natDegree
  have hcoeff : ∀ r : ℕ, q.coeff r =
      ∑ s ∈ p.support.filter (fun s => s 0 = r), MvPolynomial.monomial (tailFinsupp s) (MvPolynomial.coeff s p) := by
    intro r
    have has : p = ∑ s ∈ p.support, MvPolynomial.monomial s (MvPolynomial.coeff s p) := p.as_sum
    have hqp : q = ∑ s ∈ p.support, Polynomial.monomial (s 0) (MvPolynomial.monomial (tailFinsupp s) (MvPolynomial.coeff s p)) := by
      show peelVar p = _
      conv_lhs => rw [has]
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => peelVar_monomial s _
    rw [hqp, Polynomial.finset_sum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.coeff_monomial]
  have hne : (p.support.filter fun s => s 0 = k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : q.coeff k = 0 := by rw [hcoeff k, hemp, Finset.sum_empty]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq this
  rcases hne with ⟨s₀, hs₀⟩
  have hk_le : k ≤ p.totalDegree := by
    have hs₀_mem := (Finset.mem_filter.mp hs₀).1
    have hs₀_0 := (Finset.mem_filter.mp hs₀).2
    calc k = s₀ 0 := hs₀_0.symm
      _ ≤ s₀.sum (fun _ e => e) := by rw [sum_eq_head_add_tail]; omega
      _ ≤ p.totalDegree := Finset.le_sup (f := fun s => s.sum fun _ e => e) hs₀_mem
  have hlead_le : q.leadingCoeff.totalDegree ≤ p.totalDegree - k := by
    change (q.coeff k).totalDegree ≤ p.totalDegree - k
    rw [hcoeff k]
    refine totalDegree_finset_sum_le _ _ _ fun s hs => ?_
    have hs_mem := (Finset.mem_filter.mp hs).1
    have hs_0 := (Finset.mem_filter.mp hs).2
    have htot : s.sum (fun _ e => e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s => s.sum fun _ e => e) hs_mem
    have htail := sum_eq_head_add_tail s
    rw [hs_0] at htail
    refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
    change (tailFinsupp s).sum (fun _ e => e) ≤ p.totalDegree - k
    omega
  change k + q.leadingCoeff.totalDegree ≤ p.totalDegree
  have h1 : k + q.leadingCoeff.totalDegree ≤ k + (p.totalDegree - k) :=
    Nat.add_le_add_left hlead_le k
  omega

/-- **Schwartz–Zippel Lemma** over any integral domain `K` and any number of variables `n : ℕ`. -/
theorem schwartz_zippel {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) K) (S : Finset K) (d : ℕ),
      p ≠ 0 → p.totalDegree ≤ d →
      ((Fintype.piFinset fun _ : Fin n => S).filter (fun x => MvPolynomial.eval x p = 0)).card ≤
        d * S.card ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro p S d hp _
    have hconst : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
      conv_lhs => rw [p.as_sum]
      have hsub : p.support ⊆ {0} := fun s _ => by simp [Subsingleton.elim s 0]
      by_cases h0 : (0 : Fin 0 →₀ ℕ) ∈ p.support
      · rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0),
          Finset.sum_singleton, MvPolynomial.monomial_zero']
      · have hemp : p.support = ∅ := Finset.subset_empty.mp fun s hs => by
          have hs0 := Finset.mem_singleton.mp (hsub hs); subst hs0; exact (h0 hs).elim
        have hc0 : MvPolynomial.coeff 0 p = 0 := by
          by_contra hne; exact h0 (MvPolynomial.mem_support_iff.mpr hne)
        rw [hemp, Finset.sum_empty, hc0, map_zero]
    have hc_ne : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp (by rw [hconst, h, map_zero])
    have hemp : ((Fintype.piFinset fun _ : Fin 0 => S).filter
        (fun x => MvPolynomial.eval x p = 0)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      rw [hconst, MvPolynomial.eval_C]
      exact hc_ne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  | succ n ih =>
    intro p S d hp hd
    classical
    let q := peelVar p
    have hq_ne : q ≠ 0 := peelVar_ne_zero hp
    let k := q.natDegree
    let lead := q.leadingCoeff
    have hlead_ne : lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hdeg_sum : k + lead.totalDegree ≤ d := le_trans (peelVar_deg_le hp) hd
    let Sn : Finset (Fin n → K) := Fintype.piFinset fun _ : Fin n => S
    let Z : Finset (Fin (n + 1) → K) :=
      (Fintype.piFinset fun _ : Fin (n + 1) => S).filter (fun x => MvPolynomial.eval x p = 0)
    have hsplit : Z.card =
        ∑ y ∈ Sn, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Z) (t := Sn) (f := Fin.tail)
        (fun x hx => by
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          have := Fintype.mem_piFinset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          exact fun j => this j.succ)
      rw [hfib]
      refine Finset.sum_congr rfl fun y hy => ?_
      refine Finset.card_bij (fun x _ => x 0) ?_ ?_ ?_
      · intro x hx
        simp only [Z, Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
        refine ⟨hx.1.1 0, ?_⟩
        rw [show Fin.cons (x 0) y = x by rw [← hx.2]; exact Fin.cons_self_tail x]
        exact hx.1.2
      · intro x₁ hx₁ x₂ hx₂ h0
        dsimp only at h0
        simp only [Finset.mem_filter] at hx₁ hx₂
        rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, hx₁.2, hx₂.2]
      · intro a ha
        have hy' : ∀ j : Fin n, y j ∈ S := Fintype.mem_piFinset.mp hy
        simp only [Z, Finset.mem_filter, Fintype.mem_piFinset] at ha ⊢
        refine ⟨Fin.cons a y, ⟨⟨fun i => by cases i using Fin.cases with
          | zero => simpa using ha.1
          | succ j => simpa using hy' j, ha.2⟩, by ext j; simp [Fin.tail]⟩, by simp⟩
    let Zlead := Sn.filter fun y => MvPolynomial.eval y lead = 0
    let Zgood := Sn.filter fun y => MvPolynomial.eval y lead ≠ 0
    have hsum_split :
        ∑ y ∈ Sn, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card =
        (∑ y ∈ Zlead, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card) +
        (∑ y ∈ Zgood, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card) := by
      have := Finset.sum_filter_add_sum_filter_not Sn
        (fun y => MvPolynomial.eval y lead = 0)
        (fun y => (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card)
      exact this.symm
    have hpart1 :
        ∑ y ∈ Zlead, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card ≤
          lead.totalDegree * S.card ^ n := by
      have hcard_lead : Zlead.card ≤ lead.totalDegree * S.card ^ (n - 1) :=
        ih lead S lead.totalDegree hlead_ne le_rfl
      calc ∑ y ∈ Zlead, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card
          ≤ ∑ _y ∈ Zlead, S.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = Zlead.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ lead.totalDegree * S.card ^ n := by
            cases n with
            | zero =>
              have hld0 : lead.totalDegree = 0 := by
                apply Nat.eq_zero_of_le_zero
                exact Finset.sup_le fun s _ => by
                  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
              have h0 : Zlead.card = 0 := by
                have := hcard_lead; rw [hld0, zero_mul] at this; exact Nat.eq_zero_of_le_zero this
              simp [h0]
            | succ m =>
              calc Zlead.card * S.card
                  ≤ (lead.totalDegree * S.card ^ m) * S.card := by
                    exact Nat.mul_le_mul_right S.card (by simpa using hcard_lead)
                _ = lead.totalDegree * S.card ^ (m + 1) := by ring
    have hpart2 :
        ∑ y ∈ Zgood, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card ≤
          k * S.card ^ n := by
      have hSn_card : Sn.card = S.card ^ n := by simp [Sn, Fintype.card_piFinset]
      calc ∑ y ∈ Zgood, (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card
          ≤ ∑ _y ∈ Zgood, k := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy_ne : MvPolynomial.eval y lead ≠ 0 := (Finset.mem_filter.mp hy).2
            let qy : Polynomial K := q.map (MvPolynomial.eval y)
            have hqy_ne : qy ≠ 0 := fun h => by
              apply hy_ne
              have h0 : qy.coeff k = 0 := by rw [h]; simp
              rw [show qy = q.map (MvPolynomial.eval y) from rfl, Polynomial.coeff_map] at h0
              exact h0
            have hsub : (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0) ⊆
                qy.roots.toFinset := by
              intro a ha
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne, Polynomial.IsRoot.def]
              have ha0 := (Finset.mem_filter.mp ha).2
              rwa [eval_peelVar] at ha0
            calc (S.filter fun a => MvPolynomial.eval (Fin.cons a y) p = 0).card
                ≤ qy.roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ qy.roots.card := Multiset.toFinset_card_le _
              _ ≤ qy.natDegree := Polynomial.card_roots' qy
              _ ≤ k := Polynomial.natDegree_map_le
        _ = Zgood.card * k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Sn.card * k := Nat.mul_le_mul_right k (Finset.card_filter_le _ _)
        _ = k * S.card ^ n := by rw [hSn_card, mul_comm]
    change Z.card ≤ d * S.card ^ n
    rw [hsplit, hsum_split]
    calc (∑ y ∈ Zlead, _) + (∑ y ∈ Zgood, _)
        ≤ lead.totalDegree * S.card ^ n + k * S.card ^ n := Nat.add_le_add hpart1 hpart2
      _ = (k + lead.totalDegree) * S.card ^ n := by ring
      _ ≤ d * S.card ^ n := Nat.mul_le_mul_right _ hdeg_sum

/-- Packaged Theorem 3: Asymmetric/Symmetric LLL + Schwartz–Zippel & PIT corollary. -/
theorem lovasz_local_lemma_and_schwartz_zippel :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m : ℕ} (p : Ω → ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 →
      ∀ (A : Fin m → Finset Ω) (Γ : Fin m → Finset (Fin m)) (x : Fin m → ℝ),
        (∀ i, 0 ≤ x i) → (∀ i, x i < 1) →
        (∀ i S, Disjoint S (insert i (Γ i)) → 0 < finProb p (avoidSet A S) →
          finProb p (A i ∩ avoidSet A S) ≤ finProb p (A i) * finProb p (avoidSet A S)) →
        (∀ i, finProb p (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) →
        (∏ i : Fin m, (1 - x i)) ≤ finProb p (avoidSet A Finset.univ) ∧
          0 < finProb p (avoidSet A Finset.univ)) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {m d : ℕ} (p : Ω → ℝ),
      (∀ ω, 0 ≤ p ω) → ∑ ω : Ω, p ω = 1 →
      ∀ (A : Fin m → Finset Ω) (Γ : Fin m → Finset (Fin m)) (pmax : ℝ),
        (∀ i, (Γ i).card ≤ d) → (∀ i, finProb p (A i) ≤ pmax) →
        Real.exp 1 * pmax * ((d : ℝ) + 1) ≤ 1 →
        (∀ i S, Disjoint S (insert i (Γ i)) → 0 < finProb p (avoidSet A S) →
          finProb p (A i ∩ avoidSet A S) ≤ finProb p (A i) * finProb p (avoidSet A S)) →
        0 < finProb p (avoidSet A Finset.univ)) ∧
    (∀ {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] (n : ℕ)
      (p : MvPolynomial (Fin n) K) (S : Finset K) (d : ℕ),
      p ≠ 0 → p.totalDegree ≤ d →
      (((Fintype.piFinset fun _ : Fin n => S).filter (fun x => MvPolynomial.eval x p = 0)).card ≤
          d * S.card ^ (n - 1)) ∧
      (1 ≤ n → 0 < S.card →
        (((Fintype.piFinset fun _ : Fin n => S).filter (fun x => MvPolynomial.eval x p = 0)).card : ℝ) /
          (S.card : ℝ) ^ n ≤ (d : ℝ) / (S.card : ℝ)) ∧
      (d < S.card → ∃ x ∈ (Fintype.piFinset fun _ : Fin n => S), MvPolynomial.eval x p ≠ 0)) := by
  refine ⟨fun p h1 h2 A Γ x h3 h4 h5 h6 => asymmetric_lll p h1 h2 A Γ x h3 h4 h5 h6,
    fun p h1 h2 A Γ pm h3 h4 h5 h6 => symmetric_lll p h1 h2 A Γ pm h3 h4 h5 h6, ?_⟩
  intro K _ _ _ n p S d hp hd
  have hsz := schwartz_zippel n p S d hp hd
  refine ⟨hsz, ?_, ?_⟩
  · intro hn hS
    have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
    rw [div_le_div_iff₀ (pow_pos hSpos n) hSpos]
    have hcast : (((Fintype.piFinset fun _ : Fin n => S).filter
        (fun x => MvPolynomial.eval x p = 0)).card : ℝ) ≤ (d : ℝ) * (S.card : ℝ) ^ (n - 1) := by
      exact_mod_cast hsz
    calc _ ≤ ((d : ℝ) * (S.card : ℝ) ^ (n - 1)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hSpos)
      _ = (d : ℝ) * (S.card : ℝ) ^ n := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  · intro hlt
    have hSpos : 0 < S.card := by omega
    have htot : (Fintype.piFinset fun _ : Fin n => S).card = S.card ^ n := by
      simp [Fintype.card_piFinset]
    have hlt_card :
        ((Fintype.piFinset fun _ : Fin n => S).filter (fun x => MvPolynomial.eval x p = 0)).card <
        (Fintype.piFinset fun _ : Fin n => S).card := by
      rw [htot]
      cases n with
      | zero =>
        have h0 := hsz
        simp only [Nat.zero_sub, pow_zero, mul_one] at h0 ⊢
        -- For n = 0, p is a nonzero constant so zero count is 0 < 1
        have hconst : p = MvPolynomial.C (MvPolynomial.coeff 0 p) := by
          conv_lhs => rw [p.as_sum]
          have hsub : p.support ⊆ {0} := fun s _ => by simp [Subsingleton.elim s 0]
          by_cases hm : (0 : Fin 0 →₀ ℕ) ∈ p.support
          · rw [Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hm),
              Finset.sum_singleton, MvPolynomial.monomial_zero']
          · have hemp : p.support = ∅ := Finset.subset_empty.mp fun s hs => by
              have hs0 := Finset.mem_singleton.mp (hsub hs); subst hs0; exact (hm hs).elim
            have hc0 : MvPolynomial.coeff 0 p = 0 := by
              by_contra hne; exact hm (MvPolynomial.mem_support_iff.mpr hne)
            rw [hemp, Finset.sum_empty, hc0, map_zero]
        have hc : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp (by rw [hconst, h, map_zero])
        have hemp : ((Fintype.piFinset fun _ : Fin 0 => S).filter
            (fun x => MvPolynomial.eval x p = 0)) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          rw [hconst, MvPolynomial.eval_C]
          exact hc
        rw [hemp]; simp
      | succ m =>
        calc _ ≤ d * S.card ^ m := by simpa using hsz
          _ < S.card * S.card ^ m := Nat.mul_lt_mul_of_pos_right hlt (pow_pos hSpos m)
          _ = S.card ^ (m + 1) := by ring
    by_contra hall
    push_neg at hall
    have : (Fintype.piFinset fun _ : Fin n => S) ⊆
        (Fintype.piFinset fun _ : Fin n => S).filter (fun x => MvPolynomial.eval x p = 0) :=
      fun x hx => Finset.mem_filter.mpr ⟨hx, hall x hx⟩
    exact not_lt_of_ge (Finset.card_le_card this) hlt_card

/-! ## Section 4: Concrete Witnesses -/

/-- Concrete witnesses across all three pillars of `M52`. -/
theorem extremal_prob_poly_m52_witness :
    (turanEdges 6 2 = 9 ∧ IsCliqueFree (turanGraph 6 2) 3) ∧
    (turanEdges 6 3 = 12 ∧ IsCliqueFree (turanGraph 6 3) 4) ∧
    (let mid4 : Finset (Finset (Fin 4)) := Finset.univ.powersetCard 2
     IsAntichain mid4 ∧ mid4.card = 6) ∧
    (let star5 : Finset (Finset (Fin 5)) :=
       ((Finset.univ : Finset (Fin 5)).erase 0).powersetCard 1 |>.image (insert 0)
     IsUniform 2 star5 ∧ IsIntersecting star5 ∧ star5.card = 4) ∧
    (IsCliqueFree cycle5 3 ∧ IsIndepFree cycle5 3) ∧
    (Nat.choose 6 4 * 2 = 30 ∧ 30 < 2 ^ Nat.choose 4 2 ∧
      ∃ G : SimpleGraph (Fin 6), IsCliqueFree G 4 ∧ IsIndepFree G 4) ∧
    (let p : MvPolynomial (Fin 2) (ZMod 5) := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
     p ≠ 0 ∧ p.totalDegree ≤ 2 ∧
       ((Fintype.piFinset fun _ : Fin 2 => (Finset.univ : Finset (ZMod 5))).filter
         (fun x => MvPolynomial.eval x p = 0)).card = 4 ∧ 4 ≤ 2 * 5) := by
  refine ⟨⟨?_, turanGraph_cliqueFree (by omega)⟩,
          ⟨?_, turanGraph_cliqueFree (by omega)⟩,
          ?_, ?_, cycle5_ramsey33_free, ?_, ?_⟩
  · -- `T(6, 2) = 9`
    have hq := turanEdges_quad_identity (n := 6) (r := 2) (by omega)
    have h0 := turanPart_eq_div_or_succ (n := 6) (r := 2) (by omega) 0
    have h1 := turanPart_eq_div_or_succ (n := 6) (r := 2) (by omega) 1
    have hs := sum_turanPart 6 2 (by omega)
    rw [Fin.sum_univ_two] at hq hs
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at hq hs <;> norm_num at hq hs <;> omega
  · -- `T(6, 3) = 12`
    have hq := turanEdges_quad_identity (n := 6) (r := 3) (by omega)
    have hs := sum_turanPart 6 3 (by omega)
    have h0 := turanPart_eq_div_or_succ (n := 6) (r := 3) (by omega) 0
    have h1 := turanPart_eq_div_or_succ (n := 6) (r := 3) (by omega) 1
    have h2 := turanPart_eq_div_or_succ (n := 6) (r := 3) (by omega) 2
    rw [Fin.sum_univ_three] at hq hs
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rw [h0, h1, h2] at hq hs <;> norm_num at hq hs <;> omega
  · -- Sperner `n = 4`
    refine ⟨fun A hA B hB hsub => Finset.eq_of_subset_of_card_le hsub ?_, ?_⟩
    · rw [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hB).2]
    · simp [Finset.card_powersetCard]; decide
  · -- EKR `n = 5, k = 2` star
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      have h0 : (0 : Fin 5) ∉ B := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 h)).1 rfl
      rw [Finset.card_insert_of_notMem h0, (Finset.mem_powersetCard.mp hB).2]
    · intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨_, _, rfl⟩
      exact ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
    · rw [Finset.card_image_of_injOn]
      · simp [Finset.card_powersetCard, Finset.card_erase_of_mem]
      · intro B₁ hB₁ B₂ hB₂ heq
        have h1 : (0 : Fin 5) ∉ B₁ := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB₁)).1 h)).1 rfl
        have h2 : (0 : Fin 5) ∉ B₂ := fun h =>
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hB₂)).1 h)).1 rfl
        have := congrArg (fun S => S.erase 0) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · -- Erdős `R(4, 4) ≥ 7`
    refine ⟨by decide, by decide, erdos_ramsey_prob_bound (n := 6) (k := 4) (by decide)⟩
  · -- Schwartz–Zippel witness `X₀ X₁ - 1` over `ZMod 5`
    let p : MvPolynomial (Fin 2) (ZMod 5) := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    have hp_ne : p ≠ 0 := by
      intro h
      have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ZMod 5))) h
      simp [p] at hev
      exact absurd hev (by decide)
    have hdeg : p.totalDegree ≤ 2 := by
      have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 5)).totalDegree ≤ 1 :=
        fun i => by
          rw [show (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 5)) =
            MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl]
          refine le_trans (MvPolynomial.totalDegree_monomial_le _ _) ?_
          simp
      calc (MvPolynomial.X 0 * MvPolynomial.X 1 - (1 : MvPolynomial (Fin 2) (ZMod 5))).totalDegree
          ≤ max (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree
                (1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree := MvPolynomial.totalDegree_sub _ _
        _ ≤ max ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree +
                 (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree) 0 := by
            exact max_le_max (MvPolynomial.totalDegree_mul _ _) (by simp [MvPolynomial.totalDegree_one])
        _ ≤ 2 := max_le (by linarith [hX 0, hX 1]) (by omega)
    have hcnt :
        ((Fintype.piFinset fun _ : Fin 2 => (Finset.univ : Finset (ZMod 5))).filter
          (fun x => MvPolynomial.eval x p = 0)).card = 4 := by
      have heq :
          ((Fintype.piFinset fun _ : Fin 2 => (Finset.univ : Finset (ZMod 5))).filter
            (fun x => MvPolynomial.eval x p = 0)).card =
          ((Finset.univ : Finset (ZMod 5 × ZMod 5)).filter fun q => q.1 * q.2 - 1 = 0).card := by
        refine Finset.card_bij (fun x _ => (x 0, x 1)) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and, p,
            map_sub, map_mul, MvPolynomial.eval_X, map_one] at hx ⊢
          exact hx.2
        · intro x₁ _ x₂ _ h
          ext i; fin_cases i
          · exact (Prod.mk.inj h).1
          · exact (Prod.mk.inj h).2
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨![q.1, q.2], ?_, by simp⟩
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, p,
            map_sub, map_mul, MvPolynomial.eval_X, map_one]
          simpa using hq
      rw [heq]
      decide
    exact ⟨hp_ne, hdeg, hcnt, by omega⟩

end TheoryLab.NNSubRiemannian.M52
