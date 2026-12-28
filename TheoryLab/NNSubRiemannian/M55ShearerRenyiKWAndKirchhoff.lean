import Mathlib
import TheoryLab.NNSubRiemannian.O55SMWBFGSSinkhornCubicEllipsoid

/-!
# M55 (`M-20` | NEW Level-2 Frontier: Shearer–Han / Loomis–Whitney Entropy Bounds, Complete Rényi Divergence Theory & DPI, Kiefer–Wolfowitz D/G-Optimality Equivalence [Cross-Pillar `M55 × O55`!], and Kirchhoff Matrix-Tree & Cayley's `n^{n-2}` Formula — 247th Lean File, Opening Tier-20!)

Opens brand-new Level-2 frontier **`M-20`** and launches **Tier-20**!

1. **Shearer's Entropy Lemma, Han's Inequality, Subadditivity & Loomis–Whitney (`shearer_han_and_loomis_whitney`)**:
   - Arbitrary finite joint distribution `p : (Fin n → α) → ℝ` and arbitrary subset cover
     `S : Fin m → Finset (Fin n)` covering every coordinate `i` at least `k` times:
     `k * H(X) ≤ ∑_j H(X_{S_j})` (proved via 10-line `log u ≤ u - 1` submodularity & telescoping).
   - Corollaries: Han's inequality `(n - 1) H(X) ≤ ∑_i H(X_{-i})`, entropy subadditivity
     `H(X) ≤ ∑_i H(X_i)` with exact independence `iff` (handling zero-probability entries cleanly!),
     generalized Box Theorem `|A|^k ≤ ∏_j |π_{S_j}(A)|`, and Loomis–Whitney
     `|A|^{n-1} ≤ ∏_i |π_{-i}(A)|`.

2. **Complete Rényi Divergence Theory (`renyi_divergence_complete_theory`)**:
   - Closes `M45`'s RDP Data-Processing & `α ∈ (0, 1)` gaps!
   - Nonnegativity & `D_α(p ‖ q) = 0 ↔ p = q` for ALL `α > 0, α ≠ 1` (via weighted AM–GM).
   - Full monotonicity in `α` across ALL of `(0, 1) ∪ {1} ∪ (1, ∞)` (with `D_1 = KL`).
   - Exact limit `Tendsto (D_α) (𝓝[≠] 1) (𝓝 KL)` and `Tendsto (D_α) atTop (𝓝 D_∞)`.
   - Exact special cases: `α = 1/2` Bhattacharyya (`-2 log ∑ √(p_i q_i)`), `α = 2` `χ²`
     (`exp(D_2) = 1 + ∑ (p_i - q_i)²/q_i`), and exact additivity on product distributions.
   - Full Data-Processing Inequality `D_α(p K ‖ q K) ≤ D_α(p ‖ q)` for ANY finite Markov kernel `K`
     and ALL `α > 0, α ≠ 1`!

3. **Kiefer–Wolfowitz Equivalence Theorem (1960) & Minimum-Volume Ellipsoid (`kiefer_wolfowitz_equivalence`, Cross-Pillar `M55 × O55`!)**:
   - Directly reuses BOTH `O55`'s Byrd–Nocedal potential (`tr(B) - log det(B) ≥ d, = d ↔ B = 1`)
     AND `O55`'s Matrix Determinant Lemma!
   - Existence of a D-optimal design `w* ∈ Δ_m` on any spanning set `x : Fin m → Fin d → ℝ`.
   - Exact 3-way equivalence: **(D)** `∀ w ∈ Δ_m, det M(w) ≤ det M(w*)` ↔ **(G)** `w*` minimizes
     `max_i x_iᵀ M(w)⁻¹ x_i` ↔ **(L)** `∀ i, x_iᵀ M(w*)⁻¹ x_i ≤ d`.
   - Complementary slackness `w*_i > 0 → x_iᵀ M(w*)⁻¹ x_i = d`, strict uniqueness of `M(w*)`,
     universal lower bound `∃ j, d ≤ x_jᵀ M(w)⁻¹ x_j`, and minimum-volume origin-centered ellipsoid
     optimality `∀ E PD, (∀ i, x_iᵀ E x_i ≤ 1) → det E ≤ det(d⁻¹ • M(w*)⁻¹)`.

4. **Kirchhoff's Matrix-Tree Theorem & Cayley's `n^{n-2}` Formula (`kirchhoff_matrix_tree_and_cayley`, Cross-Pillar `M55 × O55`!)**:
   - Self-contained rectangular Cauchy–Binet formula over `Fin k × Fin M`.
   - Exact unimodularity of the reduced incidence matrix: `det(B_{0,S}) ∈ {-1, 1}` iff `S` is a
     spanning tree, `0` otherwise (via 6-line leaf-projection connectivity proof!).
   - Weighted Kirchhoff Matrix-Tree Theorem `det(L_{0,0}(w)) = ∑_{T ∈ spanningTrees} ∏_{e ∈ T} w(e)`
     for ALL `k : ℕ` and ALL real weights `w`.
   - Cayley's formula `#(spanning trees on Fin n) = n^{n-2}` for ALL `n ≥ 2` (reusing `O55`'s
     Matrix Determinant Lemma on `n I_{n-1} - J_{n-1}`!).

5. **Concrete Witnesses (`shearer_renyi_kw_kirchhoff_m55_witness`)**.
-/

namespace TheoryLab.NNSubRiemannian.M55

open scoped BigOperators Matrix
open Finset

/-! ## Section 1: Shearer's Entropy Lemma, Han's Inequality & Loomis–Whitney -/

section Shearer

/-- Coordinate restriction of `x : Fin n → α` to a subset `S : Finset (Fin n)`. -/
def restrict {n : ℕ} {α : Type*} (S : Finset (Fin n)) (x : Fin n → α) : S → α :=
  fun i => x i.1

/-- Marginal distribution of `p` on the subset of coordinates `S`. -/
noncomputable def marg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (S : Finset (Fin n)) (y : S → α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => restrict S x = y), p x

/-- Single-coordinate marginal probability `Pr[X_i = a]`. -/
noncomputable def marg1 {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (i : Fin n) (a : α) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x i = a), p x

/-- Shannon entropy `- ∑ q(y) log q(y)` (in nats; `0 * log 0 = 0`). -/
noncomputable def shannonEnt {β : Type*} [Fintype β] (q : β → ℝ) : ℝ :=
  - ∑ y : β, q y * Real.log (q y)

private lemma marg_singleton_eq_marg1 {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (i : Fin n) (y : ({i} : Finset (Fin n)) → α) :
    marg p {i} y = marg1 p i (y ⟨i, Finset.mem_singleton_self i⟩) := by
  unfold marg marg1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact congrFun h ⟨i, Finset.mem_singleton_self i⟩
  · intro h; funext j
    have hj : j.1 = i := Finset.mem_singleton.mp j.2
    have hsub : j = ⟨i, Finset.mem_singleton_self i⟩ := Subtype.ext hj
    rw [hsub]; exact h

private lemma marg_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Finset (Fin n)) (y : S → α) :
    0 ≤ marg p S y :=
  Finset.sum_nonneg fun x _ => hp x

private lemma sum_marg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (S : Finset (Fin n)) :
    ∑ y : S → α, marg p S y = ∑ x : Fin n → α, p x := by
  unfold marg
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

private lemma sum_marg1 {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (i : Fin n) :
    ∑ a : α, marg1 p i a = ∑ x : Fin n → α, p x := by
  unfold marg1
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

private lemma marg_pos_of_pos {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hp : ∀ x, 0 ≤ p x) (S : Finset (Fin n)) {x : Fin n → α}
    (hx : 0 < p x) : 0 < marg p S (restrict S x) := by
  unfold marg
  exact lt_of_lt_of_le hx (Finset.single_le_sum (fun z _ => hp z)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))

private lemma marg_pos_of_subset {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hp : ∀ x, 0 ≤ p x) {S T : Finset (Fin n)} (hST : S ⊆ T)
    (z : T → α) (hz : 0 < marg p T z) :
    0 < marg p S (fun i => z ⟨i.1, hST i.2⟩) := by
  unfold marg at hz ⊢
  refine lt_of_lt_of_le hz (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hp x))
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, funext fun i => congrFun hx.2 ⟨i.1, hST i.2⟩⟩

private lemma shannonEnt_marg_eq_sum {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) (S : Finset (Fin n)) :
    shannonEnt (marg p S) = - ∑ x : Fin n → α, p x * Real.log (marg p S (restrict S x)) := by
  unfold shannonEnt
  congr 1
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → α))) (t := (Finset.univ : Finset (S → α)))
    (g := restrict S) (fun _ _ => Finset.mem_univ _)
    (fun x => p x * Real.log (marg p S (restrict S x)))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc marg p S y * Real.log (marg p S y)
      = ∑ x ∈ Finset.univ.filter (fun x => restrict S x = y), p x * Real.log (marg p S y) :=
        Finset.sum_mul ..
    _ = ∑ x ∈ Finset.univ.filter (fun x => restrict S x = y),
          p x * Real.log (marg p S (restrict S x)) :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

private lemma marg_insert_sum {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fin n → α) → ℝ) {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (t : S → α) :
    ∑ a : α, marg p (insert i S) (fun j => if h : j.1 = i then a else t ⟨j.1,
      (Finset.mem_insert.mp j.2).resolve_left h⟩) = marg p S t := by
  unfold marg
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨a, ha⟩
      funext j
      have hne : j.1 ≠ i := fun h => hi (h ▸ j.2)
      simpa [restrict, hne] using congrFun ha ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    · intro hx
      refine ⟨x i, funext fun j => ?_⟩
      by_cases hji : j.1 = i
      · simp [restrict, hji]
      · simp only [restrict, dif_neg hji]
        exact congrFun hx ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hji⟩
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.mem_filter] at hxa hxb
    have h1 := congrFun hxa.2 ⟨i, Finset.mem_insert_self i S⟩
    have h2 := congrFun hxb.2 ⟨i, Finset.mem_insert_self i S⟩
    simp only [restrict, ↓reduceDIte] at h1 h2
    exact hab (h1.symm.trans h2)

/-- Split `z : (insert i T) → α` into `(t : T → α, a : α)` when `i ∉ T`. -/
private def insertCoordEquiv {n : ℕ} {α : Type*} {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    (↥(insert i T) → α) ≃ (↥T → α) × α where
  toFun z := (fun j => z ⟨j.1, Finset.mem_insert_of_mem j.2⟩, z ⟨i, Finset.mem_insert_self i T⟩)
  invFun p j := if h : j.1 = i then p.2 else p.1 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left h⟩
  left_inv z := funext fun j => by
    by_cases hji : j.1 = i
    · have hj : j = ⟨i, Finset.mem_insert_self i T⟩ := Subtype.ext hji
      rw [hj]; simp
    · simp [hji]
  right_inv p := by
    rcases p with ⟨t, a⟩
    apply Prod.ext
    · funext j; have hne : j.1 ≠ i := fun h => hi (h ▸ j.2); simp [hne]
    · simp

/-- Submodularity of Shannon entropy (conditioning reduces entropy), plus exact equality `iff`. -/
private lemma entropy_submodular {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1)
    {S T : Finset (Fin n)} (hST : S ⊆ T) {i : Fin n} (hiT : i ∉ T) :
    shannonEnt (marg p (insert i T)) - shannonEnt (marg p T) ≤
      shannonEnt (marg p (insert i S)) - shannonEnt (marg p S) ∧
    (shannonEnt (marg p (insert i T)) - shannonEnt (marg p T) =
      shannonEnt (marg p (insert i S)) - shannonEnt (marg p S) ↔
      ∀ z : ↥(insert i T) → α,
        marg p (insert i T) z * marg p S (fun j => z ⟨j.1, Finset.mem_insert_of_mem (hST j.2)⟩) =
        marg p T (fun j => z ⟨j.1, Finset.mem_insert_of_mem j.2⟩) *
        marg p (insert i S) (fun j => z ⟨j.1, by
          rcases Finset.mem_insert.mp j.2 with h | h
          · rw [h]; exact Finset.mem_insert_self i T
          · exact Finset.mem_insert_of_mem (hST h)⟩)) := by
  have hiS : i ∉ S := fun h => hiT (hST h)
  let rST : (↥T → α) → (↥S → α) := fun t j => t ⟨j.1, hST j.2⟩
  let rIT : (↥(insert i T) → α) → (↥T → α) := fun z j => z ⟨j.1, Finset.mem_insert_of_mem j.2⟩
  let rIS : (↥(insert i T) → α) → (↥(insert i S) → α) := fun z j => z ⟨j.1, by
    rcases Finset.mem_insert.mp j.2 with h | h
    · rw [h]; exact Finset.mem_insert_self i T
    · exact Finset.mem_insert_of_mem (hST h)⟩
  let ratio : (↥(insert i T) → α) → ℝ := fun z =>
    (marg p T (rIT z) * marg p (insert i S) (rIS z)) /
      (marg p (insert i T) z * marg p S (rST (rIT z)))
  have hdiff :
      (shannonEnt (marg p (insert i T)) - shannonEnt (marg p T)) -
      (shannonEnt (marg p (insert i S)) - shannonEnt (marg p S)) =
      ∑ z : ↥(insert i T) → α, marg p (insert i T) z * Real.log (ratio z) := by
    rw [shannonEnt_marg_eq_sum p (insert i T), shannonEnt_marg_eq_sum p T,
        shannonEnt_marg_eq_sum p (insert i S), shannonEnt_marg_eq_sum p S]
    have hlhs :
        (- ∑ x, p x * Real.log (marg p (insert i T) (restrict (insert i T) x)) -
          - ∑ x, p x * Real.log (marg p T (restrict T x))) -
        (- ∑ x, p x * Real.log (marg p (insert i S) (restrict (insert i S) x)) -
          - ∑ x, p x * Real.log (marg p S (restrict S x))) =
        ∑ x, p x * Real.log (ratio (restrict (insert i T) x)) := by
      rw [show (- ∑ x, p x * Real.log (marg p (insert i T) (restrict (insert i T) x)) -
              - ∑ x, p x * Real.log (marg p T (restrict T x))) -
            (- ∑ x, p x * Real.log (marg p (insert i S) (restrict (insert i S) x)) -
              - ∑ x, p x * Real.log (marg p S (restrict S x))) =
            ∑ x, p x * (Real.log (marg p T (restrict T x)) +
              Real.log (marg p (insert i S) (restrict (insert i S) x)) -
              Real.log (marg p (insert i T) (restrict (insert i T) x)) -
              Real.log (marg p S (restrict S x))) by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_neg_eq_add,
              mul_add, mul_sub]; ring]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
        have h1 : 0 < marg p T (restrict T x) := marg_pos_of_pos hp T hpos
        have h2 : 0 < marg p (insert i S) (restrict (insert i S) x) := marg_pos_of_pos hp _ hpos
        have h3 : 0 < marg p (insert i T) (restrict (insert i T) x) := marg_pos_of_pos hp _ hpos
        have h4 : 0 < marg p S (restrict S x) := marg_pos_of_pos hp S hpos
        congr 1
        have heq_r : ratio (restrict (insert i T) x) =
            (marg p T (restrict T x) * marg p (insert i S) (restrict (insert i S) x)) /
              (marg p (insert i T) (restrict (insert i T) x) * marg p S (restrict S x)) := rfl
        rw [heq_r, Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
            Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
        ring
    rw [hlhs]
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → α))) (t := (Finset.univ : Finset (↥(insert i T) → α)))
      (g := restrict (insert i T)) (fun _ _ => Finset.mem_univ _)
      (fun x => p x * Real.log (ratio (restrict (insert i T) x)))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun z _ => ?_
    calc ∑ x ∈ Finset.univ.filter (fun x => restrict (insert i T) x = z),
            p x * Real.log (ratio (restrict (insert i T) x))
        = ∑ x ∈ Finset.univ.filter (fun x => restrict (insert i T) x = z),
            p x * Real.log (ratio z) :=
          Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      _ = marg p (insert i T) z * Real.log (ratio z) := (Finset.sum_mul ..).symm
  let g : (↥(insert i T) → α) → ℝ := fun z =>
    if 0 < marg p S (rST (rIT z)) then
      marg p T (rIT z) * marg p (insert i S) (rIS z) / marg p S (rST (rIT z))
    else 0
  have hsum_num : ∑ z : ↥(insert i T) → α, g z = 1 := by
    rw [← (insertCoordEquiv hiT).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ t : T → α, ∑ a : α, g ((insertCoordEquiv hiT).symm (t, a)) = marg p T t := by
      intro t
      have hrIT_eq : ∀ a : α, rIT ((insertCoordEquiv hiT).symm (t, a)) = t := fun a =>
        funext fun j => by
          have hne : j.1 ≠ i := fun h => hiT (h ▸ j.2)
          simp [rIT, insertCoordEquiv, hne]
      by_cases hSpos : 0 < marg p S (rST t)
      · calc ∑ a : α, g ((insertCoordEquiv hiT).symm (t, a))
            = ∑ a : α, marg p T t * marg p (insert i S) (rIS ((insertCoordEquiv hiT).symm (t, a))) /
                marg p S (rST t) := Finset.sum_congr rfl fun a _ => by
                  dsimp only [g]; rw [hrIT_eq a, if_pos hSpos]
          _ = marg p T t * (∑ a : α, marg p (insert i S) (rIS ((insertCoordEquiv hiT).symm (t, a)))) /
                marg p S (rST t) := by rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = marg p T t * marg p S (rST t) / marg p S (rST t) := by
                congr 2; convert marg_insert_sum p hiS (rST t) using 1
          _ = marg p T t := mul_div_cancel_right₀ _ hSpos.ne'
      · calc ∑ a : α, g ((insertCoordEquiv hiT).symm (t, a))
            = 0 := Finset.sum_eq_zero fun a _ => by dsimp only [g]; rw [hrIT_eq a, if_neg hSpos]
          _ = marg p T t := by
                symm; by_contra hne
                exact hSpos (marg_pos_of_subset hp hST t
                  (lt_of_le_of_ne (marg_nonneg hp T t) (Ne.symm hne)))
    calc ∑ t : T → α, ∑ a : α, g ((insertCoordEquiv hiT).symm (t, a))
        = ∑ t : T → α, marg p T t := Finset.sum_congr rfl fun t _ => hinner t
      _ = 1 := by rw [sum_marg, hsum]
  have hg_nn : ∀ z, 0 ≤ g z := fun z => by
    dsimp only [g]; split_ifs with h
    · exact div_nonneg (mul_nonneg (marg_nonneg hp T _) (marg_nonneg hp _ _)) h.le
    · exact le_rfl
  have hterm_le : ∀ z : ↥(insert i T) → α,
      marg p (insert i T) z * Real.log (ratio z) ≤ g z - marg p (insert i T) z := fun z => by
    by_cases hz : marg p (insert i T) z = 0
    · simp only [hz, zero_mul, sub_zero]; exact hg_nn z
    · have hzpos : 0 < marg p (insert i T) z := lt_of_le_of_ne (marg_nonneg hp _ z) (Ne.symm hz)
      have hTpos : 0 < marg p T (rIT z) := marg_pos_of_subset hp (Finset.subset_insert i T) z hzpos
      have hISpos : 0 < marg p (insert i S) (rIS z) :=
        marg_pos_of_subset hp (Finset.insert_subset_insert i hST) z hzpos
      have hSpos : 0 < marg p S (rST (rIT z)) := marg_pos_of_subset hp hST (rIT z) hTpos
      have hrpos : 0 < ratio z := div_pos (mul_pos hTpos hISpos) (mul_pos hzpos hSpos)
      have hmul : marg p (insert i T) z * ratio z = g z := by
        dsimp only [ratio, g]; rw [if_pos hSpos]; field_simp [hzpos.ne', hSpos.ne']
      calc marg p (insert i T) z * Real.log (ratio z)
          ≤ marg p (insert i T) z * (ratio z - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hrpos) hzpos.le
        _ = g z - marg p (insert i T) z := by rw [mul_sub, hmul, mul_one]
  have hle_sum : ∑ z, marg p (insert i T) z * Real.log (ratio z) ≤ 0 := by
    calc ∑ z, marg p (insert i T) z * Real.log (ratio z)
        ≤ ∑ z, (g z - marg p (insert i T) z) := Finset.sum_le_sum fun z _ => hterm_le z
      _ = (∑ z, g z) - ∑ z, marg p (insert i T) z := Finset.sum_sub_distrib ..
      _ = 1 - 1 := by rw [hsum_num, sum_marg, hsum]
      _ = 0 := sub_self 1
  refine ⟨by linarith [hdiff, hle_sum], ?_⟩
  constructor
  · intro heq z
    have hsum0 : ∑ w, ((g w - marg p (insert i T) w) -
        marg p (insert i T) w * Real.log (ratio w)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_num, sum_marg, hsum, sub_self,
          zero_sub, neg_eq_zero, ← hdiff, heq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun w _ => sub_nonneg.mpr (hterm_le w))).mp hsum0 z (Finset.mem_univ z)
    by_cases hz : marg p (insert i T) z = 0
    · rw [hz, zero_mul]
      have hgz : g z = 0 := by simp [hz] at hzero; exact hzero
      dsimp only [g] at hgz
      split_ifs at hgz with hSpos
      · exact ((div_eq_zero_iff.mp hgz).resolve_right hSpos.ne').symm
      · have hT0 : marg p T (rIT z) = 0 := by
          by_contra hne
          exact hSpos (marg_pos_of_subset hp hST (rIT z)
            (lt_of_le_of_ne (marg_nonneg hp T _) (Ne.symm hne)))
        rw [hT0, zero_mul]
    · have hzpos : 0 < marg p (insert i T) z := lt_of_le_of_ne (marg_nonneg hp _ z) (Ne.symm hz)
      have hTpos : 0 < marg p T (rIT z) := marg_pos_of_subset hp (Finset.subset_insert i T) z hzpos
      have hISpos : 0 < marg p (insert i S) (rIS z) :=
        marg_pos_of_subset hp (Finset.insert_subset_insert i hST) z hzpos
      have hSpos : 0 < marg p S (rST (rIT z)) := marg_pos_of_subset hp hST (rIT z) hTpos
      have hrpos : 0 < ratio z := div_pos (mul_pos hTpos hISpos) (mul_pos hzpos hSpos)
      have hlogeq : Real.log (ratio z) = ratio z - 1 := by
        have hmul : marg p (insert i T) z * ratio z = g z := by
          dsimp only [ratio, g]; rw [if_pos hSpos]; field_simp [hzpos.ne', hSpos.ne']
        have : marg p (insert i T) z * (ratio z - 1 - Real.log (ratio z)) = 0 := by
          rw [mul_sub, mul_sub, hmul, mul_one]; exact hzero
        linarith [(mul_eq_zero.mp this).resolve_left hzpos.ne']
      have hr1 : ratio z = 1 := by
        by_contra hne; exact (Real.log_lt_sub_one_of_pos hrpos hne).ne hlogeq
      exact ((div_eq_one_iff_eq (mul_pos hzpos hSpos).ne').mp hr1).symm
  · intro hprod
    have hsum0 : ∑ z, marg p (insert i T) z * Real.log (ratio z) = 0 :=
      Finset.sum_eq_zero fun z _ => by
        by_cases hz : marg p (insert i T) z = 0
        · simp [hz]
        · have hzpos : 0 < marg p (insert i T) z := lt_of_le_of_ne (marg_nonneg hp _ z) (Ne.symm hz)
          have hTpos : 0 < marg p T (rIT z) := marg_pos_of_subset hp (Finset.subset_insert i T) z hzpos
          have hSpos : 0 < marg p S (rST (rIT z)) := marg_pos_of_subset hp hST (rIT z) hTpos
          have hr1 : ratio z = 1 := by
            dsimp only [ratio]; rw [div_eq_one_iff_eq (mul_pos hzpos hSpos).ne']
            exact (hprod z).symm
          simp [hr1]
    linarith [hdiff, hsum0]

private lemma entropy_empty {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hsum : ∑ x, p x = 1) :
    shannonEnt (marg p (∅ : Finset (Fin n))) = 0 := by
  rw [shannonEnt_marg_eq_sum]
  have h1 : ∀ x : Fin n → α, marg p ∅ (restrict ∅ x) = 1 := fun x => by
    unfold marg
    have : Finset.univ.filter (fun z : Fin n → α => restrict ∅ z = restrict ∅ x) = Finset.univ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      funext i; exact (Finset.notMem_empty i.1 i.2).elim
    rw [this, hsum]
  simp [h1]

private lemma condEnt_nonneg {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hp : ∀ x, 0 ≤ p x) (T : Finset (Fin n)) {i : Fin n} :
    0 ≤ shannonEnt (marg p (insert i T)) - shannonEnt (marg p T) := by
  rw [shannonEnt_marg_eq_sum p (insert i T), shannonEnt_marg_eq_sum p T]
  rw [show - ∑ x, p x * Real.log (marg p (insert i T) (restrict (insert i T) x)) -
        - ∑ x, p x * Real.log (marg p T (restrict T x)) =
        ∑ x, p x * (Real.log (marg p T (restrict T x)) -
          Real.log (marg p (insert i T) (restrict (insert i T) x))) by
        simp only [Finset.sum_sub_distrib, mul_sub]; ring]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx : p x = 0
  · simp [hx]
  · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
    have h1 : 0 < marg p (insert i T) (restrict (insert i T) x) := marg_pos_of_pos hp _ hpos
    have hle : marg p (insert i T) (restrict (insert i T) x) ≤ marg p T (restrict T x) := by
      unfold marg
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hp z)
      intro z hz; rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, funext fun j => congrFun hz.2 ⟨j.1, Finset.mem_insert_of_mem j.2⟩⟩
    exact mul_nonneg hpos.le (sub_nonneg.mpr (Real.log_le_log h1 hle))

/-- Prefix set `{j : Fin n | j.val < m}`. -/
private def pref (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j.val < m)

private lemma pref_zero (n : ℕ) : pref n 0 = ∅ := by ext j; simp [pref]
private lemma pref_self (n : ℕ) : pref n n = Finset.univ := by ext j; simp [pref]
private lemma not_mem_pref {n : ℕ} (i : Fin n) : i ∉ pref n i.val := by simp [pref]

private lemma pref_succ {n : ℕ} (i : Fin n) :
    pref n (i.val + 1) = insert i (pref n i.val) := by
  ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h; by_cases hj : j.val = i.val
    · left; exact Fin.ext hj
    · right; omega
  · rintro (rfl | h); exact Nat.lt_succ_self _; omega

/-- Chain rule telescoping `H(S) = ∑_{i ∈ S} (H(insert i (S ∩ pref i)) - H(S ∩ pref i))`. -/
private lemma entropy_chain_rule {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {p : (Fin n → α) → ℝ} (hsum : ∑ x, p x = 1) (S : Finset (Fin n)) :
    shannonEnt (marg p S) =
      ∑ i ∈ S, (shannonEnt (marg p (insert i (S ∩ pref n i.val))) -
        shannonEnt (marg p (S ∩ pref n i.val))) := by
  have ht : ∀ m : ℕ, m ≤ n →
      shannonEnt (marg p (S ∩ pref n m)) =
        ∑ i ∈ S.filter (fun i => i.val < m),
          (shannonEnt (marg p (insert i (S ∩ pref n i.val))) -
            shannonEnt (marg p (S ∩ pref n i.val))) := by
    intro m hm
    induction m with
    | zero =>
      rw [pref_zero, Finset.inter_empty, entropy_empty hsum]
      exact (Finset.sum_eq_zero fun i hi => by simp at hi).symm
    | succ m ih =>
      let i : Fin n := ⟨m, hm⟩
      by_cases hi : i ∈ S
      · have hfilt1 : S.filter (fun j => j.val < m + 1) =
            insert i (S.filter (fun j => j.val < m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hjS, hjm⟩
            by_cases he : j.val = m
            · left; exact Fin.ext he
            · right; exact ⟨hjS, by omega⟩
          · rintro (rfl | ⟨hjS, hjm⟩); exact ⟨hi, Nat.lt_succ_self m⟩; exact ⟨hjS, by omega⟩
        have hset1 : S ∩ pref n (m + 1) = insert i (S ∩ pref n m) := by
          rw [pref_succ i]; ext j; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hjS, rfl | hj⟩; exact Or.inl rfl; exact Or.inr ⟨hjS, hj⟩
          · rintro (rfl | ⟨hjS, hj⟩); exact ⟨hi, Or.inl rfl⟩; exact ⟨hjS, Or.inr hj⟩
        rw [hset1, hfilt1,
            Finset.sum_insert (by simp [i] : i ∉ S.filter (fun j => j.val < m)),
            ← ih (Nat.le_of_lt hm)]
        change shannonEnt (marg p (insert i (S ∩ pref n m))) =
          (shannonEnt (marg p (insert i (S ∩ pref n m))) - shannonEnt (marg p (S ∩ pref n m))) +
            shannonEnt (marg p (S ∩ pref n m))
        ring
      · have hfilt0 : S.filter (fun j => j.val < m + 1) = S.filter (fun j => j.val < m) := by
          ext j; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjS, hjm⟩; refine ⟨hjS, ?_⟩
            by_contra hge; have heq : j = i := Fin.ext (show j.val = m by omega); exact hi (heq ▸ hjS)
          · rintro ⟨hjS, hjm⟩; exact ⟨hjS, by omega⟩
        have hset0 : S ∩ pref n (m + 1) = S ∩ pref n m := by
          rw [pref_succ i]; ext j; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hjS, rfl | hj⟩; exact (hi hjS).elim; exact ⟨hjS, hj⟩
          · rintro ⟨hjS, hj⟩; exact ⟨hjS, Or.inr hj⟩
        rw [hset0, hfilt0]
        exact ih (Nat.le_of_lt hm)
  have := ht n le_rfl
  rw [pref_self, Finset.inter_univ] at this
  convert this using 2; ext i; simp [i.isLt]

/-- Upper bound `shannonEnt q ≤ Real.log B.card` for any distribution supported on `B`. -/
private lemma shannonEnt_le_log_card {β : Type*} [Fintype β] [DecidableEq β]
    {q : β → ℝ} (hq : ∀ y, 0 ≤ q y) (hsum : ∑ y, q y = 1)
    {B : Finset β} (hB : ∀ y, y ∉ B → q y = 0) (hne : B.Nonempty) :
    shannonEnt q ≤ Real.log (B.card : ℝ) := by
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  have hqB : ∑ y ∈ B, q y = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ B) fun y _ hy => hB y hy
  have hgap : shannonEnt q - Real.log (B.card : ℝ) =
      ∑ y ∈ B, q y * Real.log (1 / ((B.card : ℝ) * q y)) := by
    have hEntB : shannonEnt q = - ∑ y ∈ B, q y * Real.log (q y) := by
      unfold shannonEnt; congr 1; symm
      exact Finset.sum_subset (Finset.subset_univ B) fun y _ hy => by simp [hB y hy]
    rw [hEntB, show Real.log (B.card : ℝ) = ∑ y ∈ B, q y * Real.log (B.card : ℝ) by
        rw [← Finset.sum_mul, hqB, one_mul]]
    rw [show - ∑ y ∈ B, q y * Real.log (q y) - ∑ y ∈ B, q y * Real.log (B.card : ℝ) =
        ∑ y ∈ B, -(q y * (Real.log (q y) + Real.log (B.card : ℝ))) by
        simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_add]; ring]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : q y = 0
    · simp [hy]
    · have hypos : 0 < q y := lt_of_le_of_ne (hq y) (Ne.symm hy)
      rw [one_div, Real.log_inv, Real.log_mul hBpos.ne' hypos.ne']; ring
  have hle : ∑ y ∈ B, q y * Real.log (1 / ((B.card : ℝ) * q y)) ≤ 0 := by
    calc ∑ y ∈ B, q y * Real.log (1 / ((B.card : ℝ) * q y))
        ≤ ∑ y ∈ B, (1 / (B.card : ℝ) - q y) := Finset.sum_le_sum fun y _ => by
            by_cases hy : q y = 0
            · simp [hy]
            · have hypos : 0 < q y := lt_of_le_of_ne (hq y) (Ne.symm hy)
              calc q y * Real.log (1 / ((B.card : ℝ) * q y))
                  ≤ q y * (1 / ((B.card : ℝ) * q y) - 1) :=
                    mul_le_mul_of_nonneg_left
                      (Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hBpos hypos))) hypos.le
                _ = 1 / (B.card : ℝ) - q y := by field_simp [hypos.ne', hBpos.ne']
      _ = 1 - ∑ y ∈ B, q y := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div,
              div_self hBpos.ne']
      _ = 0 := by linarith [hqB]
  linarith [hgap, hle]

/-- **Theorem 1 (`M55` / `M-20`): Shearer's Entropy Lemma, Han's Inequality, Subadditivity with
Exact Independence `iff`, Generalized Box Theorem & Loomis–Whitney Inequality**. -/
theorem shearer_han_and_loomis_whitney {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] :
    -- (1) Shearer's Entropy Lemma for any subset cover covering every coordinate ≥ k times
    (∀ {m k : ℕ} (p : (Fin n → α) → ℝ) (S : Fin m → Finset (Fin n)),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      (k : ℝ) * shannonEnt p ≤ ∑ j : Fin m, shannonEnt (marg p (S j))) ∧
    -- (2) Han's Inequality: (n - 1) H(X) ≤ ∑_i H(X_{-i})
    (∀ (p : (Fin n → α) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ((n - 1 : ℕ) : ℝ) * shannonEnt p ≤
        ∑ i : Fin n, shannonEnt (marg p (Finset.univ.erase i))) ∧
    -- (3) Entropy subadditivity & exact independence iff (handling zero-prob entries!)
    (∀ (p : (Fin n → α) → ℝ),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      shannonEnt p ≤ ∑ i : Fin n, shannonEnt (marg p {i}) ∧
      (shannonEnt p = ∑ i : Fin n, shannonEnt (marg p {i}) ↔
        ∀ x : Fin n → α, p x = ∏ i : Fin n, marg1 p i (x i))) ∧
    -- (4) Generalized Box Theorem & Loomis–Whitney for any finite nonempty A ⊆ α^n
    (∀ {m k : ℕ} (A : Finset (Fin n → α)) (S : Fin m → Finset (Fin n)),
      A.Nonempty →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      A.card ^ k ≤ ∏ j : Fin m, (A.image (restrict (S j))).card) ∧
    (∀ (A : Finset (Fin n → α)),
      A.Nonempty →
      A.card ^ (n - 1) ≤ ∏ i : Fin n, (A.image (restrict (Finset.univ.erase i))).card) := by
  have hUnivEnt : ∀ (p : (Fin n → α) → ℝ), shannonEnt (marg p Finset.univ) = shannonEnt p := by
    intro p; rw [shannonEnt_marg_eq_sum]; unfold shannonEnt; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have : marg p Finset.univ (restrict Finset.univ x) = p x := by
      unfold marg
      have hf : Finset.univ.filter (fun z : Fin n → α =>
          restrict Finset.univ z = restrict Finset.univ x) = {x} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => funext fun i => congrFun h ⟨i, Finset.mem_univ i⟩, fun h => h ▸ rfl⟩
      rw [hf, Finset.sum_singleton]
    rw [this]
  have hShearer : ∀ {m k : ℕ} (p : (Fin n → α) → ℝ) (S : Fin m → Finset (Fin n)),
      (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      (k : ℝ) * shannonEnt p ≤ ∑ j : Fin m, shannonEnt (marg p (S j)) := by
    intro m k p S hp hsum hcov
    let Δ : Fin n → ℝ := fun i =>
      shannonEnt (marg p (insert i (pref n i.val))) - shannonEnt (marg p (pref n i.val))
    have hΔ_nn : ∀ i : Fin n, 0 ≤ Δ i := fun i => condEnt_nonneg hp (pref n i.val)
    have hΔ_sum : ∑ i : Fin n, Δ i = shannonEnt p := by
      have := entropy_chain_rule hsum (Finset.univ : Finset (Fin n))
      rw [hUnivEnt] at this; rw [this]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [Δ]; rw [Finset.univ_inter]
    have hlow : ∀ j : Fin m, ∑ i ∈ S j, Δ i ≤ shannonEnt (marg p (S j)) := fun j => by
      rw [entropy_chain_rule hsum (S j)]
      exact Finset.sum_le_sum fun i _ =>
        (entropy_submodular hp hsum Finset.inter_subset_right (not_mem_pref i)).1
    calc (k : ℝ) * shannonEnt p
        = ∑ i : Fin n, (k : ℝ) * Δ i := by rw [← Finset.mul_sum, hΔ_sum]
      _ ≤ ∑ i : Fin n, ((Finset.univ.filter (fun j : Fin m => i ∈ S j)).card : ℝ) * Δ i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hcov i) (hΔ_nn i)
      _ = ∑ i : Fin n, ∑ j : Fin m, (if i ∈ S j then Δ i else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j : Fin m, ∑ i : Fin n, (if i ∈ S j then Δ i else 0) := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i ∈ S j, Δ i :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]; congr 1; ext i; simp
      _ ≤ ∑ j : Fin m, shannonEnt (marg p (S j)) := Finset.sum_le_sum fun j _ => hlow j
  have hHan : ∀ (p : (Fin n → α) → ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ((n - 1 : ℕ) : ℝ) * shannonEnt p ≤
        ∑ i : Fin n, shannonEnt (marg p (Finset.univ.erase i)) := fun p hp hsum =>
    hShearer p (fun i => Finset.univ.erase i) hp hsum fun i => by
      have : Finset.univ.filter (fun j : Fin n => i ∈ Finset.univ.erase j) = Finset.univ.erase i := by
        ext j; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hSub : ∀ (p : (Fin n → α) → ℝ), (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      shannonEnt p ≤ ∑ i : Fin n, shannonEnt (marg p {i}) ∧
      (shannonEnt p = ∑ i : Fin n, shannonEnt (marg p {i}) ↔
        ∀ x : Fin n → α, p x = ∏ i : Fin n, marg1 p i (x i)) := by
    intro p hp hsum
    let Δ : Fin n → ℝ := fun i =>
      shannonEnt (marg p (insert i (pref n i.val))) - shannonEnt (marg p (pref n i.val))
    have hΔ_le : ∀ i : Fin n, Δ i ≤ shannonEnt (marg p {i}) := fun i => by
      simpa [Δ, entropy_empty hsum] using
        (entropy_submodular hp hsum (Finset.empty_subset (pref n i.val)) (not_mem_pref i)).1
    have hΔ_sum : ∑ i : Fin n, Δ i = shannonEnt p := by
      have := entropy_chain_rule hsum (Finset.univ : Finset (Fin n))
      rw [hUnivEnt] at this; rw [this]
      exact Finset.sum_congr rfl fun i _ => by dsimp only [Δ]; rw [Finset.univ_inter]
    have hmarg_empty : ∀ (y : (∅ : Finset (Fin n)) → α), marg p ∅ y = 1 := fun y => by
      unfold marg
      have hf : Finset.univ.filter (fun x : Fin n → α => restrict ∅ x = y) = Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext j; exact (Finset.notMem_empty j.1 j.2).elim
      rw [hf, hsum]
    refine ⟨by rw [← hΔ_sum]; exact Finset.sum_le_sum fun i _ => hΔ_le i, ?_⟩
    constructor
    · intro heq
      have hstep_eq : ∀ i : Fin n, Δ i = shannonEnt (marg p {i}) := fun i => by
        have h0 : ∑ j : Fin n, (shannonEnt (marg p {j}) - Δ j) = 0 := by
          rw [Finset.sum_sub_distrib, hΔ_sum, heq, sub_self]
        linarith [(Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sub_nonneg.mpr (hΔ_le j))).mp h0 i (Finset.mem_univ i)]
      have hfact : ∀ (m : ℕ) (hm : m ≤ n) (x : Fin n → α),
          marg p (pref n m) (restrict (pref n m) x) = ∏ i ∈ pref n m, marg1 p i (x i) := by
        intro m hm x
        induction m with
        | zero =>
          rw [pref_zero, Finset.prod_empty]
          exact hmarg_empty (restrict ∅ x)
        | succ m ih =>
          let i : Fin n := ⟨m, hm⟩
          have hsub_eq : shannonEnt (marg p (insert i (pref n i.val))) -
              shannonEnt (marg p (pref n i.val)) =
              shannonEnt (marg p (insert i ∅)) - shannonEnt (marg p ∅) := by
            simpa [Δ, entropy_empty hsum] using hstep_eq i
          have hcond := (entropy_submodular hp hsum (Finset.empty_subset (pref n i.val))
            (not_mem_pref i)).2.mp hsub_eq
          have hmz := hcond (restrict (insert i (pref n m)) x)
          rw [hmarg_empty, mul_one] at hmz
          have hl : marg p (pref n (m + 1)) (restrict (pref n (m + 1)) x) =
              marg p (insert i (pref n m)) (restrict (insert i (pref n m)) x) := by
            unfold marg; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hz; funext j; exact congrFun hz ⟨j.1, by rw [pref_succ i]; exact j.2⟩
            · intro hz; funext j; exact congrFun hz ⟨j.1, by rw [← pref_succ i]; exact j.2⟩
          rw [hl, hmz]
          have hih := ih (Nat.le_of_lt hm)
          rw [show (marg p (pref n i.val) fun j => restrict (insert i (pref n m)) x
                ⟨j.1, Finset.mem_insert_of_mem j.2⟩) =
              marg p (pref n m) (restrict (pref n m) x) from rfl, hih]
          have hsing : marg p (insert i ∅) (fun j => restrict (insert i (pref n m)) x ⟨j.1, by
              rcases Finset.mem_insert.mp j.2 with h | h
              · rw [h]; exact Finset.mem_insert_self i _
              · exact (Finset.notMem_empty j.1 h).elim⟩) = marg1 p i (x i) := by
            change marg p {i} _ = _
            rw [marg_singleton_eq_marg1]; rfl
          rw [hsing, mul_comm, pref_succ i, Finset.prod_insert (not_mem_pref i)]
      intro x
      have hx := hfact n le_rfl x
      have hl : marg p (pref n n) (restrict (pref n n) x) = p x := by
        unfold marg
        have hf : Finset.univ.filter (fun z : Fin n → α =>
            restrict (pref n n) z = restrict (pref n n) x) = {x} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => funext fun i => congrFun h ⟨i, by simp [pref, i.isLt]⟩, fun h => h ▸ rfl⟩
        rw [hf, Finset.sum_singleton]
      rw [hl] at hx; rw [hx, pref_self]
    · intro hprod
      have hm_prod : ∀ (S : Finset (Fin n)) (x : Fin n → α),
          marg p S (restrict S x) = ∏ i ∈ S, marg1 p i (x i) := fun S x => by
        let e : (Fin n → α) ≃ (S → α) × (↑(Sᶜ) → α) :=
          { toFun := fun z => (fun i => z i.1, fun i => z i.1)
            invFun := fun q i => if h : i ∈ S then q.1 ⟨i, h⟩ else q.2 ⟨i, Finset.mem_compl.mpr h⟩
            left_inv := fun z => funext fun i => by by_cases h : i ∈ S <;> simp [h]
            right_inv := fun ⟨q1, q2⟩ => Prod.ext
              (funext fun i => by simp [i.2])
              (funext fun i => by simp [Finset.mem_compl.mp i.2]) }
        have hfib : Finset.univ.filter (fun z : Fin n → α => restrict S z = restrict S x) =
            Finset.univ.image (fun w : ↑(Sᶜ) → α => e.symm (restrict S x, w)) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hz; refine ⟨fun i => z i.1, funext fun i => ?_⟩
            dsimp only [e, Equiv.coe_fn_symm_mk]
            by_cases h : i ∈ S
            · simp only [dif_pos h]; exact (congrFun hz ⟨i, h⟩).symm
            · simp [h]
          · rintro ⟨w, rfl⟩; funext i; simp [restrict, e, i.2]
        unfold marg
        rw [hfib, Finset.sum_image (fun w1 _ w2 _ heq => by
          have := congrArg e heq; simp only [Equiv.apply_symm_apply] at this
          exact congrArg Prod.snd this)]
        have hsum_compl : ∑ w : ↑(Sᶜ) → α, ∏ i : ↑(Sᶜ), marg1 p i.1 (w i) = 1 := by
          rw [← Fintype.prod_sum (fun (i : ↑(Sᶜ)) (a : α) => marg1 p i.1 a)]
          exact Finset.prod_eq_one fun i _ => by rw [sum_marg1, hsum]
        calc ∑ w : ↑(Sᶜ) → α, p (e.symm (restrict S x, w))
            = ∑ w : ↑(Sᶜ) → α, (∏ i ∈ S, marg1 p i (x i)) * (∏ i : ↑(Sᶜ), marg1 p i.1 (w i)) :=
              Finset.sum_congr rfl fun w _ => by
                rw [hprod (e.symm (restrict S x, w)),
                    ← Fintype.prod_subtype_mul_prod_subtype (p := fun i : Fin n => i ∈ S)]
                congr 1
                · rw [← Finset.prod_coe_sort S (fun i => marg1 p i (x i))]
                  exact Fintype.prod_equiv (Equiv.refl {i : Fin n // i ∈ S})
                    (fun i => marg1 p i.1 (e.symm (restrict S x, w) i.1))
                    (fun i => marg1 p i.1 (x i.1)) fun i =>
                    congrArg (marg1 p i.1)
                      (congrFun (congrArg Prod.fst (e.apply_symm_apply (restrict S x, w))) i)
                · refine Fintype.prod_equiv
                    (Equiv.subtypeEquivRight fun i : Fin n => (Finset.mem_compl (s := S) (a := i)).symm)
                    (fun i : {i : Fin n // i ∉ S} => marg1 p i.1 (e.symm (restrict S x, w) i.1))
                    (fun i : {i : Fin n // i ∈ Sᶜ} => marg1 p i.1 (w i)) fun i => ?_
                  exact congrArg (marg1 p i.1)
                    (congrFun (congrArg Prod.snd (e.apply_symm_apply (restrict S x, w)))
                      ⟨i.1, Finset.mem_compl.mpr i.2⟩)
          _ = (∏ i ∈ S, marg1 p i (x i)) * ∑ w : ↑(Sᶜ) → α, _ := (Finset.mul_sum ..).symm
          _ = ∏ i ∈ S, marg1 p i (x i) := by rw [hsum_compl, mul_one]
      have hm_prod_fn : ∀ (S : Finset (Fin n)) (y : S → α),
          marg p S y = ∏ i : S, marg1 p i.1 (y i) := fun S y => by
        by_cases hSempty : S = ∅
        · subst hSempty; simp [hmarg_empty]
        · obtain ⟨⟨i0, hi0⟩⟩ : Nonempty S := Finset.nonempty_iff_ne_empty.mpr hSempty |>.to_subtype
          let x : Fin n → α := fun i => if h : i ∈ S then y ⟨i, h⟩ else y ⟨i0, hi0⟩
          have hrx : restrict S x = y := funext fun i => by simp [restrict, x, i.2]
          rw [← hrx, hm_prod S x, ← Finset.prod_coe_sort S]
          exact Finset.prod_congr rfl fun i _ => by simp [restrict, x, i.2]
      rw [← hΔ_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcond := (entropy_submodular hp hsum (Finset.empty_subset (pref n i.val))
        (not_mem_pref i)).2.mpr (fun z => by
        rw [hmarg_empty, mul_one, hm_prod_fn, hm_prod_fn, hm_prod_fn]
        have hsplit := Fintype.prod_subtype_mul_prod_subtype
          (p := fun j : ↑(insert i (pref n i.val)) => j.1 = i)
          (f := fun j => marg1 p j.1 (z j))
        let e1 : {x : Fin n // x ∈ insert i (∅ : Finset (Fin n))} ≃
            {x : {y : Fin n // y ∈ insert i (pref n i.val)} // x.1 = i} :=
          { toFun := fun j =>
              ⟨⟨j.1, by
                have hji : j.1 = i := (Finset.mem_insert.mp j.2).resolve_right (Finset.notMem_empty j.1)
                rw [hji]; exact Finset.mem_insert_self i _⟩,
               (Finset.mem_insert.mp j.2).resolve_right (Finset.notMem_empty j.1)⟩
            invFun := fun j => ⟨j.1.1, Finset.mem_insert.mpr (Or.inl j.2)⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
        let e2 : {x : Fin n // x ∈ pref n i.val} ≃
            {x : {y : Fin n // y ∈ insert i (pref n i.val)} // ¬x.1 = i} :=
          { toFun := fun j =>
              ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
               fun h => by
                 have hm : j.1 ∈ pref n i.val := j.2
                 change j.1 = i at h
                 rw [h] at hm
                 exact not_mem_pref i hm⟩
            invFun := fun j => ⟨j.1.1, (Finset.mem_insert.mp j.1.2).resolve_left j.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
        rw [← hsplit, mul_comm]; congr 1
        · exact (Fintype.prod_equiv e2 _ _ fun _ => rfl).symm
        · exact (Fintype.prod_equiv e1 _ _ fun _ => rfl).symm)
      simpa [Δ, entropy_empty hsum] using hcond
  have hBox : ∀ {m k : ℕ} (A : Finset (Fin n → α)) (S : Fin m → Finset (Fin n)),
      A.Nonempty →
      (∀ i : Fin n, k ≤ (Finset.univ.filter (fun j : Fin m => i ∈ S j)).card) →
      A.card ^ k ≤ ∏ j : Fin m, (A.image (restrict (S j))).card := by
    intro m k A S hAne hcov
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
    let p : (Fin n → α) → ℝ := fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0
    have hp : ∀ x, 0 ≤ p x := fun x => by dsimp only [p]; split_ifs <;> positivity
    have hsum : ∑ x, p x = 1 := by
      dsimp only [p]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hApos.ne']
    have hentA : shannonEnt p = Real.log (A.card : ℝ) := by
      unfold shannonEnt; dsimp only [p]
      calc - ∑ x : Fin n → α, (if x ∈ A then (A.card : ℝ)⁻¹ else 0) *
              Real.log (if x ∈ A then (A.card : ℝ)⁻¹ else 0)
          = - ∑ x ∈ A, (A.card : ℝ)⁻¹ * Real.log ((A.card : ℝ)⁻¹) := by
              congr 1
              rw [show ∑ x : Fin n → α, (if x ∈ A then (A.card : ℝ)⁻¹ else 0) *
                    Real.log (if x ∈ A then (A.card : ℝ)⁻¹ else 0) =
                  ∑ x : Fin n → α, if x ∈ A then (A.card : ℝ)⁻¹ * Real.log (A.card : ℝ)⁻¹ else 0 from
                Finset.sum_congr rfl fun x _ => by split_ifs <;> simp,
                ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = - ((A.card : ℝ) * ((A.card : ℝ)⁻¹ * (- Real.log (A.card : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Real.log_inv]
        _ = Real.log (A.card : ℝ) := by field_simp [hApos.ne']
    have hlog_ineq : Real.log ((A.card : ℝ) ^ k) ≤
        Real.log (∏ j : Fin m, ((A.image (restrict (S j))).card : ℝ)) := by
      rw [Real.log_pow, Real.log_prod fun j _ => by
        exact_mod_cast (hAne.image (restrict (S j))).card_pos.ne']
      calc (k : ℝ) * Real.log (A.card : ℝ)
          = (k : ℝ) * shannonEnt p := by rw [hentA]
        _ ≤ ∑ j : Fin m, shannonEnt (marg p (S j)) := hShearer p S hp hsum hcov
        _ ≤ ∑ j : Fin m, Real.log ((A.image (restrict (S j))).card : ℝ) :=
            Finset.sum_le_sum fun j _ =>
              shannonEnt_le_log_card (marg_nonneg hp (S j)) (by rw [sum_marg, hsum])
                (fun y hy => Finset.sum_eq_zero fun x hx => by
                  have hxA : x ∉ A := fun h =>
                    hy (Finset.mem_image.mpr ⟨x, h, (Finset.mem_filter.mp hx).2⟩)
                  simp [p, hxA])
                (hAne.image (restrict (S j)))
    have hprod_pos : (0 : ℝ) < ∏ j : Fin m, ((A.image (restrict (S j))).card : ℝ) :=
      Finset.prod_pos fun j _ => by exact_mod_cast (hAne.image (restrict (S j))).card_pos
    exact_mod_cast (Real.log_le_log_iff (pow_pos hApos k) hprod_pos).mp hlog_ineq
  refine ⟨hShearer, hHan, hSub, hBox, fun A hAne =>
    hBox A (fun i => Finset.univ.erase i) hAne fun i => by
      have : Finset.univ.filter (fun j : Fin n => i ∈ Finset.univ.erase j) = Finset.univ.erase i := by
        ext j; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]⟩

end Shearer

/-! ## Section 2: Complete Rényi Divergence Theory & Data-Processing Inequality -/

section RenyiDivergence

/-- The Rényi sum `∑_i p_i^α q_i^{1 - α}`. -/
noncomputable def renyiSum {ι : Type*} [Fintype ι] (α : ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, (p i) ^ α * (q i) ^ (1 - α)

/-- Rényi divergence of order `α` (in nats): `(α - 1)⁻¹ log (∑_i p_i^α q_i^{1 - α})`. -/
noncomputable def renyiDiv {ι : Type*} [Fintype ι] (α : ℝ) (p q : ι → ℝ) : ℝ :=
  (α - 1)⁻¹ * Real.log (renyiSum α p q)

/-- Kullback–Leibler divergence `∑_i p_i log(p_i / q_i)`. -/
noncomputable def klDivM55 {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

private lemma renyiSum_eq_weighted {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsupp : ∀ i, 0 < p i → 0 < q i) :
    renyiSum α p q = ∑ i : ι, p i * (p i / q i) ^ (α - 1) := by
  unfold renyiSum; refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hpi : p i = 0
  · rw [hpi, Real.zero_rpow hα.ne', zero_mul, zero_mul]
  · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
    have hqpos : 0 < q i := hsupp i hpos
    rw [Real.div_rpow hpos.le hqpos.le,
        show (p i) ^ α = p i * (p i) ^ (α - 1) by
          rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring,
        show (q i) ^ (1 - α) = ((q i) ^ (α - 1))⁻¹ by
          rw [← Real.rpow_neg hqpos.le]; congr 1; ring]
    ring

private lemma geom_mean_eq_arith_mean2_eq {w₁ w₂ a b : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w₁ + w₂ = 1)
    (heq : a ^ w₁ * b ^ w₂ = w₁ * a + w₂ * b) : a = b := by
  by_cases ha0 : a = 0
  · subst ha0; rw [Real.zero_rpow hw₁.ne', zero_mul, mul_zero, zero_add] at heq
    have hb0 : b = 0 := (mul_eq_zero.mp heq.symm).resolve_left hw₂.ne'; exact hb0.symm
  · by_cases hb0 : b = 0
    · subst hb0; rw [Real.zero_rpow hw₂.ne', mul_zero, mul_zero, add_zero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_left hw₁.ne'
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      set m := w₁ * a + w₂ * b
      have hm : 0 < m := by positivity
      have hsum : w₁ * (Real.log (a / m) - (a / m - 1)) + w₂ * (Real.log (b / m) - (b / m - 1)) = 0 := by
        have hlin : w₁ * (a / m - 1) + w₂ * (b / m - 1) = 0 := by
          have h1 : w₁ * a + w₂ * b = m := rfl
          field_simp [hm.ne']; linear_combination h1 - m * hw
        have hlog : w₁ * Real.log (a / m) + w₂ * Real.log (b / m) = 0 := by
          have := congrArg Real.log heq
          rw [Real.log_mul (Real.rpow_pos_of_pos hap w₁).ne' (Real.rpow_pos_of_pos hbp w₂).ne',
              Real.log_rpow hap, Real.log_rpow hbp] at this
          rw [Real.log_div hap.ne' hm.ne', Real.log_div hbp.ne' hm.ne']
          linear_combination this - Real.log m * hw
        linarith
      have h1_le : Real.log (a / m) - (a / m - 1) ≤ 0 := by linarith [Real.log_le_sub_one_of_pos (div_pos hap hm)]
      have h2_le : Real.log (b / m) - (b / m - 1) ≤ 0 := by linarith [Real.log_le_sub_one_of_pos (div_pos hbp hm)]
      have h1_eq : Real.log (a / m) = a / m - 1 := by nlinarith
      have ham : a / m = 1 := by
        by_contra hne; exact (Real.log_lt_sub_one_of_pos (div_pos hap hm) hne).ne h1_eq
      have ha_eq : a = m := (div_eq_one_iff_eq hm.ne').mp ham
      dsimp [m] at ha_eq; nlinarith

private lemma renyiSum_pos {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 < α)
    {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsp : ∑ i, p i = 1)
    (hsupp : ∀ i, 0 < p i → 0 < q i) : 0 < renyiSum α p q := by
  obtain ⟨i0, hi0⟩ : ∃ i, 0 < p i := by
    by_contra hall; push_neg at hall
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ => le_antisymm (hall i) (hp i)]
  unfold renyiSum
  exact lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos hi0 α) (Real.rpow_pos_of_pos (hsupp i0 hi0) (1 - α)))
    (Finset.single_le_sum (f := fun i => p i ^ α * q i ^ (1 - α)) (fun i _ => by
      dsimp only
      by_cases h : p i = 0
      · rw [h, Real.zero_rpow hα.ne', zero_mul]
      · exact (mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp i) (Ne.symm h)) α)
          (Real.rpow_pos_of_pos (hsupp i (lt_of_le_of_ne (hp i) (Ne.symm h))) (1 - α))).le)
      (Finset.mem_univ i0))

private lemma weighted_log_le_power_mean_div {ι : Type*} [Fintype ι]
    {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i = 1)
    (hr : ∀ i, 0 < w i → 0 < r i) {s : ℝ} :
    (0 < s → ∑ i, w i * Real.log (r i) ≤ s⁻¹ * Real.log (∑ i, w i * (r i) ^ s)) ∧
    (s < 0 → s⁻¹ * Real.log (∑ i, w i * (r i) ^ s) ≤ ∑ i, w i * Real.log (r i)) := by
  have hZpos : 0 < ∑ i, w i * (r i) ^ s := by
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < w i := by
      by_contra h; push_neg at h
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ => le_antisymm (h i) (hw i)]
    exact lt_of_lt_of_le (mul_pos hi0 (Real.rpow_pos_of_pos (hr i0 hi0) s))
      (Finset.single_le_sum (f := fun i => w i * (r i) ^ s) (fun i _ => by
        dsimp only
        by_cases hi : w i = 0; · rw [hi, zero_mul]
        · exact (mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi))
            (Real.rpow_pos_of_pos (hr i (lt_of_le_of_ne (hw i) (Ne.symm hi))) s)).le)
        (Finset.mem_univ i0))
  have hmain : s * ∑ i, w i * Real.log (r i) ≤ Real.log (∑ i, w i * (r i) ^ s) := by
    set Z := ∑ i, w i * (r i) ^ s
    have hdiff : s * ∑ i, w i * Real.log (r i) - Real.log Z =
        ∑ i, w i * Real.log ((r i) ^ s / Z) := by
      rw [Finset.mul_sum, show Real.log Z = ∑ i, w i * Real.log Z by
          rw [← Finset.sum_mul, hsw, one_mul], ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : w i = 0; · simp [hi]
      · have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
        rw [Real.log_div (Real.rpow_pos_of_pos (hr i hwi) s).ne' hZpos.ne',
            Real.log_rpow (hr i hwi)]; ring
    have hle : ∑ i, w i * Real.log ((r i) ^ s / Z) ≤ 0 := by
      calc ∑ i, w i * Real.log ((r i) ^ s / Z)
          ≤ ∑ i, w i * ((r i) ^ s / Z - 1) := Finset.sum_le_sum fun i _ => by
            by_cases hi : w i = 0; · simp [hi]
            · have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos (hr i hwi) s) hZpos)) hwi.le
        _ = (∑ i, w i * (r i) ^ s) / Z - ∑ i, w i := by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; congr 1
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc ..).symm
        _ = 0 := by rw [div_self hZpos.ne', hsw, sub_self]
    linarith [hdiff, hle]
  refine ⟨fun hsp => ?_, fun hsn => ?_⟩
  · have := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hsp.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsp.ne', one_mul] at this
  · have := mul_le_mul_of_nonpos_left hmain (inv_nonpos.mpr hsn.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hsn.ne, one_mul] at this

private lemma weighted_power_mean_mono_pos {ι : Type*} [Fintype ι]
    {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsw : ∑ i, w i = 1)
    (hr : ∀ i, 0 < w i → 0 < r i) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s⁻¹ * Real.log (∑ i, w i * (r i) ^ s) ≤ t⁻¹ * Real.log (∑ i, w i * (r i) ^ t) := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hZpos_any : ∀ u : ℝ, 0 < ∑ i, w i * (r i) ^ u := fun u => by
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < w i := by
      by_contra h; push_neg at h
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ => le_antisymm (h i) (hw i)]
    exact lt_of_lt_of_le (mul_pos hi0 (Real.rpow_pos_of_pos (hr i0 hi0) u))
      (Finset.single_le_sum (f := fun i => w i * (r i) ^ u) (fun i _ => by
        dsimp only
        by_cases hi : w i = 0; · rw [hi, zero_mul]
        · exact (mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi))
            (Real.rpow_pos_of_pos (hr i (lt_of_le_of_ne (hw i) (Ne.symm hi))) u)).le)
        (Finset.mem_univ i0))
  have hZt := hZpos_any t
  set Zt := ∑ i, w i * (r i) ^ t
  set θ := s / t
  have hθ0 : 0 ≤ θ := div_nonneg hs.le ht.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one ht).mpr hst)
  have hbound : ∑ i, w i * ((r i) ^ s / Zt ^ θ) ≤ 1 := by
    calc ∑ i, w i * ((r i) ^ s / Zt ^ θ)
        ≤ ∑ i, w i * (θ * ((r i) ^ t / Zt) + (1 - θ) * 1) := Finset.sum_le_sum fun i _ => by
            by_cases hi : w i = 0; · simp [hi]
            · have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
              have hri : 0 < r i := hr i hwi
              refine mul_le_mul_of_nonneg_left ?_ hwi.le
              have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 hθ1
                (div_nonneg (Real.rpow_pos_of_pos hri t).le hZt.le) zero_le_one (by ring)
              have hl : ((r i) ^ t / Zt) ^ θ * (1 : ℝ) ^ (1 - θ) = (r i) ^ s / Zt ^ θ := by
                rw [Real.one_rpow, mul_one,
                    Real.div_rpow (Real.rpow_pos_of_pos hri t).le hZt.le,
                    ← Real.rpow_mul hri.le, show t * θ = s by dsimp [θ]; field_simp [ht.ne']]
              rwa [hl] at hgm
      _ = θ * ((∑ i, w i * (r i) ^ t) / Zt) + (1 - θ) * ∑ i, w i := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib]; congr 1
          · rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 1 := by rw [div_self hZt.ne', hsw]; ring
  have hZs_le : ∑ i, w i * (r i) ^ s ≤ Zt ^ θ := by
    have heq : ∑ i, w i * ((r i) ^ s / Zt ^ θ) = (∑ i, w i * (r i) ^ s) / Zt ^ θ := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc ..).symm
    rw [heq] at hbound
    exact (div_le_one (Real.rpow_pos_of_pos hZt θ)).mp hbound
  have hlog := Real.log_le_log (hZpos_any s) hZs_le
  rw [Real.log_rpow hZt] at hlog
  have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hs.le)
  have hsimp : s⁻¹ * (θ * Real.log Zt) = t⁻¹ * Real.log Zt := by
    dsimp [θ]; field_simp [hs.ne', ht.ne']
  rwa [hsimp] at this

/-- **Theorem 2 (`M55` / `M-20`): Complete Rényi Divergence Theory** — nonnegativity & zero-iff,
full monotonicity across `(0, 1) ∪ {1} ∪ (1, ∞)`, exact `α → 1` KL limit and `α → +∞` max-div
limit, `α = 1/2` Bhattacharyya and `α = 2` `χ²` bridges, exact product additivity, and full
Data-Processing Inequality for ANY finite Markov kernel and ALL `α > 0, α ≠ 1`! -/
theorem renyi_divergence_complete_theory {n : ℕ}
    (p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) (hsupp : ∀ i, 0 < p i → 0 < q i) :
    -- (1) Nonnegativity and D_α(p ‖ q) = 0 ↔ p = q for ALL α > 0, α ≠ 1
    (∀ α : ℝ, 0 < α → α ≠ 1 → 0 ≤ renyiDiv α p q ∧ (renyiDiv α p q = 0 ↔ p = q)) ∧
    -- (2) Monotonicity across ALL of (0, 1) ∪ {1} ∪ (1, ∞)
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₁ ≠ 1 → α₂ ≠ 1 →
      renyiDiv α₁ p q ≤ renyiDiv α₂ p q) ∧
    (∀ α : ℝ, 0 < α → α < 1 → renyiDiv α p q ≤ klDivM55 p q) ∧
    (∀ α : ℝ, 1 < α → klDivM55 p q ≤ renyiDiv α p q) ∧
    -- (3) Exact limit α → 1 yields KL divergence
    Filter.Tendsto (fun α => renyiDiv α p q) (nhdsWithin 1 {1}ᶜ) (nhds (klDivM55 p q)) ∧
    -- (4) Exact limit α → +∞ yields max-divergence log(max_{p_i > 0} p_i / q_i)
    (∃ (hS : (Finset.univ.filter (fun i : Fin n => 0 < p i)).Nonempty),
      let M := (Finset.univ.filter (fun i : Fin n => 0 < p i)).sup' hS (fun i => p i / q i)
      Filter.Tendsto (fun α => renyiDiv α p q) Filter.atTop (nhds (Real.log M))) ∧
    -- (5) Special cases: α = 1/2 (Bhattacharyya) and α = 2 (χ²)
    renyiDiv (1 / 2) p q = -2 * Real.log (∑ i : Fin n, Real.sqrt (p i * q i)) ∧
    ((∀ i, 0 < q i) → Real.exp (renyiDiv 2 p q) = 1 + ∑ i : Fin n, (p i - q i) ^ 2 / q i) ∧
    -- (6) Exact product additivity for all α ≠ 1
    (∀ {k : ℕ} (α : ℝ) (p₂ q₂ : Fin k → ℝ), α ≠ 1 →
      (∀ j, 0 ≤ p₂ j) → (∀ j, 0 ≤ q₂ j) →
      0 < renyiSum α p q → 0 < renyiSum α p₂ q₂ →
      renyiDiv α (fun x : Fin n × Fin k => p x.1 * p₂ x.2)
                 (fun x : Fin n × Fin k => q x.1 * q₂ x.2) =
        renyiDiv α p q + renyiDiv α p₂ q₂) ∧
    -- (7) Full Data-Processing Inequality for ANY finite Markov kernel K and ALL α > 0, α ≠ 1
    (∀ {k : ℕ} (α : ℝ) (K : Fin n → Fin k → ℝ), 0 < α → α ≠ 1 →
      (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
      renyiDiv α (fun j => ∑ i, p i * K i j) (fun j => ∑ i, q i * K i j) ≤ renyiDiv α p q) := by
  have hS_ne : (Finset.univ.filter (fun i : Fin n => 0 < p i)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => by
      have hi : ¬ 0 < p i := fun hp' => by
        have : i ∈ Finset.univ.filter (fun i : Fin n => 0 < p i) := by simp [hp']
        simp [h] at this
      exact le_antisymm (not_lt.mp hi) (hp i)
    linarith
  have hsum_eq_supp : ∀ α : ℝ, 0 < α →
      renyiSum α p q = ∑ i : Fin n, p i * (p i / q i) ^ (α - 1) :=
    fun α hα => renyiSum_eq_weighted hα hp hsupp
  have h1 : ∀ α : ℝ, 0 < α → α ≠ 1 → 0 ≤ renyiDiv α p q ∧ (renyiDiv α p q = 0 ↔ p = q) := by
    intro α hα hne1
    have hZpos := renyiSum_pos hα hp hsp hsupp
    have hself : renyiSum α p p = 1 := by
      unfold renyiSum
      calc ∑ i, (p i) ^ α * (p i) ^ (1 - α)
          = ∑ i, p i := Finset.sum_congr rfl fun i _ => by
              by_cases hi : p i = 0
              · rw [hi, Real.zero_rpow hα.ne', zero_mul]
              · rw [← Real.rpow_add (lt_of_le_of_ne (hp i) (Ne.symm hi)),
                    show α + (1 - α) = 1 by ring, Real.rpow_one]
        _ = 1 := hsp
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hle : renyiSum α p q ≤ 1 := by
        unfold renyiSum
        calc ∑ i, (p i) ^ α * (q i) ^ (1 - α)
            ≤ ∑ i, (α * p i + (1 - α) * q i) := Finset.sum_le_sum fun i _ =>
                Real.geom_mean_le_arith_mean2_weighted hα.le (by linarith) (hp i) (hq i) (by ring)
          _ = α * ∑ i, p i + (1 - α) * ∑ i, q i := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = 1 := by rw [hsp, hsq]; ring
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith))
        (Real.log_nonpos hZpos.le hle),
        ⟨fun h0 => ?_, fun heq => by subst heq; unfold renyiDiv; simp [hself]⟩⟩
      have hlog0 : Real.log (renyiSum α p q) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (by linarith))
      have hZ1 : renyiSum α p q = 1 := by
        have := congrArg Real.exp hlog0; rwa [Real.exp_log hZpos, Real.exp_zero] at this
      have hsum0 : ∑ i, ((α * p i + (1 - α) * q i) - (p i) ^ α * (q i) ^ (1 - α)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsp, hsq, show ∑ i, (p i) ^ α * (q i) ^ (1 - α) = renyiSum α p q from rfl, hZ1]; ring
      funext i
      have hterm0 : (p i) ^ α * (q i) ^ (1 - α) = α * p i + (1 - α) * q i := by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr
          (Real.geom_mean_le_arith_mean2_weighted hα.le (by linarith) (hp j) (hq j) (by ring)))).mp
          hsum0 i (Finset.mem_univ i)]
      exact geom_mean_eq_arith_mean2_eq hα (by linarith) (hp i) (hq i) (by ring) hterm0
    · set w1 : ℝ := α⁻¹
      set w2 : ℝ := 1 - α⁻¹
      have hw1p : 0 < w1 := inv_pos.mpr hα
      have hw2p : 0 < w2 := sub_pos.mpr (inv_lt_one_of_one_lt₀ hgt1)
      have hpt : ∀ i, p i ≤ w1 * ((p i) ^ α * (q i) ^ (1 - α)) + w2 * q i := fun i => by
        by_cases hpi : p i = 0; · rw [hpi]; exact add_nonneg (mul_nonneg hw1p.le (mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (hq i) _))) (mul_nonneg hw2p.le (hq i))
        · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hpi)
          have hqpos : 0 < q i := hsupp i hpos
          have hgm := Real.geom_mean_le_arith_mean2_weighted hw1p.le hw2p.le
            (mul_pos (Real.rpow_pos_of_pos hpos α) (Real.rpow_pos_of_pos hqpos (1 - α))).le
            hqpos.le (by ring)
          have hl : ((p i) ^ α * (q i) ^ (1 - α)) ^ w1 * (q i) ^ w2 = p i := by
            rw [Real.mul_rpow (Real.rpow_pos_of_pos hpos α).le (Real.rpow_pos_of_pos hqpos (1 - α)).le,
                ← Real.rpow_mul hpos.le, ← Real.rpow_mul hqpos.le, mul_assoc,
                ← Real.rpow_add hqpos,
                show α * w1 = 1 by dsimp [w1]; field_simp [hα.ne'],
                show (1 - α) * w1 + w2 = 0 by dsimp [w1, w2]; field_simp [hα.ne']; ring,
                Real.rpow_one, Real.rpow_zero, mul_one]
          rwa [hl] at hgm
      have hge : 1 ≤ renyiSum α p q := by
        have hstep : 1 ≤ w1 * renyiSum α p q + w2 * 1 := by
          calc (1 : ℝ) = ∑ i, p i := hsp.symm
            _ ≤ ∑ i, (w1 * ((p i) ^ α * (q i) ^ (1 - α)) + w2 * q i) := Finset.sum_le_sum fun i _ => hpt i
            _ = w1 * renyiSum α p q + w2 * 1 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsq]; rfl
        have : w1 * 1 ≤ w1 * renyiSum α p q := by dsimp [w2] at hstep; linarith
        exact le_of_mul_le_mul_left this hw1p
      refine ⟨mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hge),
        ⟨fun h0 => ?_, fun heq => by subst heq; unfold renyiDiv; simp [hself]⟩⟩
      have hlog0 : Real.log (renyiSum α p q) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (by linarith))
      have hZ1 : renyiSum α p q = 1 := by
        have := congrArg Real.exp hlog0; rwa [Real.exp_log hZpos, Real.exp_zero] at this
      have hsum0 : ∑ i, (w1 * ((p i) ^ α * (q i) ^ (1 - α)) + w2 * q i - p i) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsq, hsp, show ∑ i, (p i) ^ α * (q i) ^ (1 - α) = renyiSum α p q from rfl, hZ1]
        dsimp [w2]; ring
      have hpeq_supp : ∀ i, 0 < p i → p i = q i := fun i hpos => by
        have hqpos := hsupp i hpos
        have h0i := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hpt j))).mp
          hsum0 i (Finset.mem_univ i)
        have hgm_eq : ((p i) ^ α * (q i) ^ (1 - α)) ^ w1 * (q i) ^ w2 =
            w1 * ((p i) ^ α * (q i) ^ (1 - α)) + w2 * q i := by
          have hl : ((p i) ^ α * (q i) ^ (1 - α)) ^ w1 * (q i) ^ w2 = p i := by
            rw [Real.mul_rpow (Real.rpow_pos_of_pos hpos α).le (Real.rpow_pos_of_pos hqpos (1 - α)).le,
                ← Real.rpow_mul hpos.le, ← Real.rpow_mul hqpos.le, mul_assoc,
                ← Real.rpow_add hqpos,
                show α * w1 = 1 by dsimp [w1]; field_simp [hα.ne'],
                show (1 - α) * w1 + w2 = 0 by dsimp [w1, w2]; field_simp [hα.ne']; ring,
                Real.rpow_one, Real.rpow_zero, mul_one]
          linarith [hl, h0i]
        have hteq := geom_mean_eq_arith_mean2_eq hw1p hw2p
          (mul_pos (Real.rpow_pos_of_pos hpos α) (Real.rpow_pos_of_pos hqpos (1 - α))).le
          hqpos.le (by ring) hgm_eq
        have hdiv : (p i / q i) ^ α = 1 := by
          rw [Real.div_rpow hpos.le hqpos.le]
          have hmul := congrArg (fun z => z * (q i) ^ (α - 1)) hteq
          dsimp only at hmul
          rw [mul_assoc, ← Real.rpow_add hqpos, show (1 - α) + (α - 1) = 0 by ring,
              Real.rpow_zero, mul_one, ← Real.rpow_one_add' hqpos.le (by linarith),
              show 1 + (α - 1) = α by ring] at hmul
          rw [hmul, div_self (Real.rpow_pos_of_pos hqpos α).ne']
        have := congrArg (fun z : ℝ => z ^ α⁻¹) hdiv
        dsimp only at this
        rw [← Real.rpow_mul (div_pos hpos hqpos).le, mul_inv_cancel₀ hα.ne', Real.rpow_one,
            Real.one_rpow] at this
        exact (div_eq_one_iff_eq hqpos.ne').mp this
      have hq_zero_off : ∀ i, p i = 0 → q i = 0 := by
        have hsum_q_supp : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), q i = 1 := by
          calc ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), q i
              = ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), p i :=
                Finset.sum_congr rfl fun i hi => (hpeq_supp i (Finset.mem_filter.mp hi).2).symm
            _ = ∑ i, p i := Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                exact le_antisymm hi (hp i)
            _ = 1 := hsp
        have hsum_off : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 < p i), q i = 0 := by
          linarith [Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < p i) q,
            hsum_q_supp, hsq]
        intro i hpi
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hq j)).mp hsum_off i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [hpi]⟩)
      funext i
      by_cases hpi : p i = 0
      · rw [hpi, hq_zero_off i hpi]
      · exact hpeq_supp i (lt_of_le_of_ne (hp i) (Ne.symm hpi))
  have hKL_lo : ∀ α : ℝ, 0 < α → α < 1 → renyiDiv α p q ≤ klDivM55 p q := fun α hα hlt1 => by
    unfold renyiDiv klDivM55; rw [hsum_eq_supp α hα]
    exact (weighted_log_le_power_mean_div hp hsp (fun i hi => div_pos hi (hsupp i hi))).2 (by linarith)
  have hKL_hi : ∀ α : ℝ, 1 < α → klDivM55 p q ≤ renyiDiv α p q := fun α hgt1 => by
    unfold renyiDiv klDivM55; rw [hsum_eq_supp α (by linarith)]
    exact (weighted_log_le_power_mean_div hp hsp (fun i hi => div_pos hi (hsupp i hi))).1 (by linarith)
  have hmono : ∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → α₁ ≠ 1 → α₂ ≠ 1 →
      renyiDiv α₁ p q ≤ renyiDiv α₂ p q := by
    intro α₁ α₂ hα₁ hle hne1 hne2
    rcases lt_or_gt_of_ne hne1 with h1l | h1g
    · rcases lt_or_gt_of_ne hne2 with h2l | h2g
      · unfold renyiDiv; rw [hsum_eq_supp α₁ hα₁, hsum_eq_supp α₂ (by linarith)]
        have hp_pos := weighted_power_mean_mono_pos (w := p) (r := fun i => (p i / q i)⁻¹)
          hp hsp (fun i hi => inv_pos.mpr (div_pos hi (hsupp i hi)))
          (s := 1 - α₂) (t := 1 - α₁) (by linarith) (by linarith)
        have heq_r : ∀ α : ℝ, ∑ i, p i * ((p i / q i)⁻¹) ^ (1 - α) =
            ∑ i, p i * (p i / q i) ^ (α - 1) := fun α =>
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : p i = 0; · simp [hi]
            · have hr := div_pos (lt_of_le_of_ne (hp i) (Ne.symm hi))
                (hsupp i (lt_of_le_of_ne (hp i) (Ne.symm hi)))
              rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, show -(1 - α) = α - 1 by ring]
        rw [heq_r α₂, heq_r α₁] at hp_pos
        rw [show (α₁ - 1)⁻¹ = -(1 - α₁)⁻¹ by field_simp [show α₁ - 1 ≠ 0 by linarith, show 1 - α₁ ≠ 0 by linarith]; ring,
            show (α₂ - 1)⁻¹ = -(1 - α₂)⁻¹ by field_simp [show α₂ - 1 ≠ 0 by linarith, show 1 - α₂ ≠ 0 by linarith]; ring]
        linarith
      · exact (hKL_lo α₁ hα₁ h1l).trans (hKL_hi α₂ h2g)
    · unfold renyiDiv; rw [hsum_eq_supp α₁ hα₁, hsum_eq_supp α₂ (by linarith)]
      exact weighted_power_mean_mono_pos hp hsp (fun i hi => div_pos hi (hsupp i hi))
        (by linarith) (by linarith)
  have hlim1 : Filter.Tendsto (fun α => renyiDiv α p q) (nhdsWithin 1 {1}ᶜ) (nhds (klDivM55 p q)) := by
    let f : ℝ → ℝ := fun α => ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < p i),
      p i * Real.exp ((α - 1) * Real.log (p i / q i))
    have hf1 : f 1 = 1 := by
      dsimp only [f]; simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
      rw [← hsp]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hp i)
    have hfd : HasDerivAt f (klDivM55 p q) 1 := by
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => 0 < p i),
          HasDerivAt (fun α => p i * Real.exp ((α - 1) * Real.log (p i / q i)))
            (p i * Real.log (p i / q i)) 1 := fun i _ => by
        have hlin : HasDerivAt (fun α => (α - 1) * Real.log (p i / q i)) (Real.log (p i / q i)) 1 := by
          simpa using ((hasDerivAt_id 1).sub_const 1).mul_const (Real.log (p i / q i))
        exact (by simpa using hlin.exp :
          HasDerivAt (fun α => Real.exp ((α - 1) * Real.log (p i / q i))) _ 1).const_mul (p i)
      convert HasDerivAt.fun_sum hterm using 1
      unfold klDivM55; symm
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        simp [le_antisymm hi (hp i)]
    have hlogd : HasDerivAt (fun α => Real.log (f α)) (klDivM55 p q) 1 := by
      simpa [hf1] using hfd.log (by rw [hf1]; exact one_ne_zero)
    have hev : (fun α => renyiDiv α p q) =ᶠ[nhdsWithin 1 {1}ᶜ]
        (fun α => (α - 1)⁻¹ * (Real.log (f α) - Real.log (f 1))) := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with α hα
      unfold renyiDiv; rw [hf1, Real.log_one, sub_zero, hsum_eq_supp α hα]
      congr 2; dsimp only [f]
      calc ∑ i : Fin n, p i * (p i / q i) ^ (α - 1)
          = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < p i), p i * (p i / q i) ^ (α - 1) := by
              symm; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
                simp [le_antisymm hi (hp i)]
        _ = _ := Finset.sum_congr rfl fun i hi => by
              have hpos := (Finset.mem_filter.mp hi).2
              rw [Real.rpow_def_of_pos (div_pos hpos (hsupp i hpos))]
              congr 1; ring
    refine (hasDerivAt_iff_tendsto_slope.mp hlogd).congr' ?_
    filter_upwards [hev] with α hα; rw [hα, slope_def_field, div_eq_inv_mul]
  have hlimInf : ∃ (hS : (Finset.univ.filter (fun i : Fin n => 0 < p i)).Nonempty),
      let M := (Finset.univ.filter (fun i : Fin n => 0 < p i)).sup' hS (fun i => p i / q i)
      Filter.Tendsto (fun α => renyiDiv α p q) Filter.atTop (nhds (Real.log M)) := by
    refine ⟨hS_ne, ?_⟩
    set S := Finset.univ.filter (fun i : Fin n => 0 < p i)
    set M := S.sup' hS_ne (fun i => p i / q i)
    obtain ⟨i0, hi0S, hi0eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun i => p i / q i)
    have hpi0 : 0 < p i0 := (Finset.mem_filter.mp hi0S).2
    have hMpos : 0 < M := by dsimp only [M]; rw [hi0eq]; exact div_pos hpi0 (hsupp i0 hpi0)
    have hlo_ev : ∀ᶠ α : ℝ in Filter.atTop,
        Real.log M + Real.log (p i0) / (α - 1) ≤ renyiDiv α p q := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
      unfold renyiDiv; rw [hsum_eq_supp α (by linarith)]
      have hge : p i0 * M ^ (α - 1) ≤ ∑ i : Fin n, p i * (p i / q i) ^ (α - 1) := by
        dsimp only [M]; rw [hi0eq]
        exact Finset.single_le_sum (f := fun i => p i * (p i / q i) ^ (α - 1)) (fun i _ => by
          dsimp only
          by_cases hi : p i = 0; · rw [hi, zero_mul]
          · exact (mul_pos (lt_of_le_of_ne (hp i) (Ne.symm hi))
              (Real.rpow_pos_of_pos (div_pos (lt_of_le_of_ne (hp i) (Ne.symm hi))
                (hsupp i (lt_of_le_of_ne (hp i) (Ne.symm hi)))) _)).le)
          (Finset.mem_univ i0)
      have hlog := Real.log_le_log (mul_pos hpi0 (Real.rpow_pos_of_pos hMpos _)) hge
      rw [Real.log_mul hpi0.ne' (Real.rpow_pos_of_pos hMpos _).ne', Real.log_rpow hMpos] at hlog
      have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ α - 1))
      calc Real.log M + Real.log (p i0) / (α - 1)
          = (α - 1)⁻¹ * (Real.log (p i0) + (α - 1) * Real.log M) := by
              field_simp [show α - 1 ≠ 0 by linarith]; ring
        _ ≤ _ := this
    have hhi_ev : ∀ᶠ α : ℝ in Filter.atTop, renyiDiv α p q ≤ Real.log M := by
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with α hα
      unfold renyiDiv; rw [hsum_eq_supp α (by linarith)]
      have hle : ∑ i : Fin n, p i * (p i / q i) ^ (α - 1) ≤ M ^ (α - 1) := by
        calc ∑ i : Fin n, p i * (p i / q i) ^ (α - 1)
            ≤ ∑ i : Fin n, p i * M ^ (α - 1) := Finset.sum_le_sum fun i _ => by
                by_cases hi : p i = 0; · simp [hi]
                · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hi)
                  exact mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (div_pos hpos (hsupp i hpos)).le
                      (Finset.le_sup' (fun j => p j / q j)
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)) (by linarith)) hpos.le
          _ = M ^ (α - 1) := by rw [← Finset.sum_mul, hsp, one_mul]
      have hZpos : 0 < ∑ i : Fin n, p i * (p i / q i) ^ (α - 1) := by
        rw [← hsum_eq_supp α (by linarith)]; exact renyiSum_pos (by linarith) hp hsp hsupp
      have hlog := Real.log_le_log hZpos hle
      rw [Real.log_rpow hMpos] at hlog
      have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ α - 1))
      rwa [← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul] at this
    have htend_lo : Filter.Tendsto (fun α : ℝ => Real.log M + Real.log (p i0) / (α - 1))
        Filter.atTop (nhds (Real.log M)) := by
      have hsub : Filter.Tendsto (fun α : ℝ => α - 1) Filter.atTop Filter.atTop := by
        simpa [sub_eq_add_neg] using
          Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) (Filter.tendsto_id : Filter.Tendsto (fun x : ℝ => x) _ _)
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsub)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds hlo_ev hhi_ev
  have hhalf : renyiDiv (1 / 2) p q = -2 * Real.log (∑ i : Fin n, Real.sqrt (p i * q i)) := by
    unfold renyiDiv renyiSum
    rw [show ((1 / 2 : ℝ) - 1)⁻¹ = -2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    congr 2; exact Finset.sum_congr rfl fun i _ => by
      rw [← Real.mul_rpow (hp i) (hq i), Real.sqrt_eq_rpow]
  have htwo : (∀ i, 0 < q i) →
      Real.exp (renyiDiv 2 p q) = 1 + ∑ i : Fin n, (p i - q i) ^ 2 / q i := by
    intro hqpos; unfold renyiDiv
    rw [show ((2 : ℝ) - 1)⁻¹ = 1 by norm_num, one_mul,
        Real.exp_log (renyiSum_pos (by norm_num) hp hsp (fun i _ => hqpos i))]
    unfold renyiSum
    have hsimp : ∑ i : Fin n, (p i) ^ (2 : ℝ) * (q i) ^ (1 - (2 : ℝ)) =
        ∑ i : Fin n, (p i) ^ 2 / q i := Finset.sum_congr rfl fun i _ => by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
    rw [hsimp]
    have hchi : ∑ i : Fin n, (p i - q i) ^ 2 / q i =
        (∑ i : Fin n, (p i) ^ 2 / q i) - 2 * ∑ i, p i + ∑ i, q i := by
      calc ∑ i : Fin n, (p i - q i) ^ 2 / q i
          = ∑ i : Fin n, ((p i) ^ 2 / q i - 2 * p i + q i) :=
            Finset.sum_congr rfl fun i _ => by field_simp [(hqpos i).ne']; ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hchi, hsp, hsq]; ring
  have hprod : ∀ {k : ℕ} (α : ℝ) (p₂ q₂ : Fin k → ℝ), α ≠ 1 →
      (∀ j, 0 ≤ p₂ j) → (∀ j, 0 ≤ q₂ j) →
      0 < renyiSum α p q → 0 < renyiSum α p₂ q₂ →
      renyiDiv α (fun x : Fin n × Fin k => p x.1 * p₂ x.2)
                 (fun x : Fin n × Fin k => q x.1 * q₂ x.2) =
        renyiDiv α p q + renyiDiv α p₂ q₂ := by
    intro k α p₂ q₂ _ hp₂ hq₂ h1p h2p
    unfold renyiDiv; rw [← mul_add, ← Real.log_mul h1p.ne' h2p.ne']; congr 2
    unfold renyiSum; rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [Real.mul_rpow (hp i) (hp₂ j), Real.mul_rpow (hq i) (hq₂ j)]; ring
  have hDPI : ∀ {k : ℕ} (α : ℝ) (K : Fin n → Fin k → ℝ), 0 < α → α ≠ 1 →
      (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j, K i j = 1) →
      renyiDiv α (fun j => ∑ i, p i * K i j) (fun j => ∑ i, q i * K i j) ≤ renyiDiv α p q := by
    intro k α K hα hne1 hKnn hKsum
    let p' : Fin k → ℝ := fun j => ∑ i, p i * K i j
    let q' : Fin k → ℝ := fun j => ∑ i, q i * K i j
    have hp'_nn : ∀ j, 0 ≤ p' j := fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hKnn i j)
    have hsp' : ∑ j, p' j = 1 := by
      calc ∑ j, ∑ i, p i * K i j = ∑ i, ∑ j, p i * K i j := Finset.sum_comm
        _ = ∑ i, p i * ∑ j, K i j := Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = 1 := by simp [hKsum, hsp]
    have hsupp' : ∀ j, 0 < p' j → 0 < q' j := fun j hj => by
      obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, 0 < p i * K i j := by
        by_contra h; push_neg at h; linarith [Finset.sum_nonpos h]
      exact lt_of_lt_of_le
        (mul_pos (hsupp i (pos_of_mul_pos_left hi (hKnn i j))) (pos_of_mul_pos_right hi (hp i)))
        (Finset.single_le_sum (fun r _ => mul_nonneg (hq r) (hKnn r j)) (Finset.mem_univ i))
    have hZ'_pos := renyiSum_pos hα hp'_nn hsp' hsupp'
    have hZ_pos := renyiSum_pos hα hp hsp hsupp
    have hsplit_sum : ∑ j : Fin k, ∑ i : Fin n,
        (p i * K i j) ^ α * (q i * K i j) ^ (1 - α) = renyiSum α p q := by
      rw [Finset.sum_comm]; unfold renyiSum
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j : Fin k, (p i * K i j) ^ α * (q i * K i j) ^ (1 - α)
          = ∑ j : Fin k, ((p i) ^ α * (q i) ^ (1 - α)) * K i j :=
            Finset.sum_congr rfl fun j _ => by
              rw [Real.mul_rpow (hp i) (hKnn i j), Real.mul_rpow (hq i) (hKnn i j)]
              by_cases hK0 : K i j = 0
              · rw [hK0, Real.zero_rpow hα.ne', mul_zero, zero_mul, mul_zero]
              · have hKp : 0 < K i j := lt_of_le_of_ne (hKnn i j) (Ne.symm hK0)
                have hk1 : (K i j) ^ α * (K i j) ^ (1 - α) = K i j := by
                  rw [← Real.rpow_add hKp, show α + (1 - α) = 1 by ring, Real.rpow_one]
                calc ((p i) ^ α * (K i j) ^ α) * ((q i) ^ (1 - α) * (K i j) ^ (1 - α))
                    = ((p i) ^ α * (q i) ^ (1 - α)) * ((K i j) ^ α * (K i j) ^ (1 - α)) := by ring
                  _ = ((p i) ^ α * (q i) ^ (1 - α)) * K i j := by rw [hk1]
        _ = ((p i) ^ α * (q i) ^ (1 - α)) * ∑ j, K i j := (Finset.mul_sum ..).symm
        _ = (p i) ^ α * (q i) ^ (1 - α) := by rw [hKsum i, mul_one]
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have hS_le : renyiSum α p q ≤ renyiSum α p' q' := by
        rw [← hsplit_sum]; unfold renyiSum
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hpj : p' j = 0
        · rw [hpj, Real.zero_rpow hα.ne', zero_mul]
          exact le_of_eq (Finset.sum_eq_zero fun i _ => by
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => mul_nonneg (hp r) (hKnn r j))).mp
              hpj i (Finset.mem_univ i)
            rw [h0, Real.zero_rpow hα.ne', zero_mul])
        · have hpjp : 0 < p' j := lt_of_le_of_ne (hp'_nn j) (Ne.symm hpj)
          have hqjp : 0 < q' j := hsupp' j hpjp
          calc ∑ i, (p i * K i j) ^ α * (q i * K i j) ^ (1 - α)
              ≤ ∑ i, (α * (p i * K i j / p' j) + (1 - α) * (q i * K i j / q' j)) *
                  ((p' j) ^ α * (q' j) ^ (1 - α)) := Finset.sum_le_sum fun i _ => by
                    have hgm := Real.geom_mean_le_arith_mean2_weighted hα.le (sub_nonneg.mpr hlt1.le)
                      (div_nonneg (mul_nonneg (hp i) (hKnn i j)) hpjp.le)
                      (div_nonneg (mul_nonneg (hq i) (hKnn i j)) hqjp.le) (add_sub_cancel α 1)
                    have hmul_c : 0 ≤ (p' j) ^ α * (q' j) ^ (1 - α) :=
                      (mul_pos (Real.rpow_pos_of_pos hpjp α) (Real.rpow_pos_of_pos hqjp (1 - α))).le
                    have hm := mul_le_mul_of_nonneg_right hgm hmul_c
                    have hl : ((p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) *
                        ((p' j) ^ α * (q' j) ^ (1 - α)) =
                        (p i * K i j) ^ α * (q i * K i j) ^ (1 - α) := by
                      rw [Real.div_rpow (mul_nonneg (hp i) (hKnn i j)) hpjp.le,
                          Real.div_rpow (mul_nonneg (hq i) (hKnn i j)) hqjp.le]
                      field_simp [(Real.rpow_pos_of_pos hpjp α).ne',
                        (Real.rpow_pos_of_pos hqjp (1 - α)).ne']
                    rwa [hl] at hm
            _ = (α * (p' j / p' j) + (1 - α) * (q' j / q' j)) *
                  ((p' j) ^ α * (q' j) ^ (1 - α)) := by
                  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                      ← Finset.sum_div, ← Finset.sum_div]
            _ = (p' j) ^ α * (q' j) ^ (1 - α) := by rw [div_self hpjp.ne', div_self hqjp.ne']; ring
      exact mul_le_mul_of_nonpos_left (Real.log_le_log hZ_pos hS_le) (inv_nonpos.mpr (by linarith))
    · have hS_le : renyiSum α p' q' ≤ renyiSum α p q := by
        rw [← hsplit_sum]; unfold renyiSum
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hpj : p' j = 0
        · rw [hpj, Real.zero_rpow hα.ne', zero_mul]
          exact Finset.sum_nonneg fun i _ =>
            mul_nonneg (Real.rpow_nonneg (mul_nonneg (hp i) (hKnn i j)) α)
              (Real.rpow_nonneg (mul_nonneg (hq i) (hKnn i j)) (1 - α))
        · have hpjp : 0 < p' j := lt_of_le_of_ne (hp'_nn j) (Ne.symm hpj)
          have hqjp : 0 < q' j := hsupp' j hpjp
          set w1 : ℝ := α⁻¹
          set w2 : ℝ := 1 - α⁻¹
          have hw1 : 0 ≤ w1 := inv_nonneg.mpr hα.le
          have hw2 : 0 ≤ w2 := sub_nonneg.mpr (inv_le_one_of_one_le₀ hgt1.le)
          have hpt : ∀ i, p i * K i j / p' j ≤
              w1 * ((p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) +
              w2 * (q i * K i j / q' j) := fun i => by
            by_cases hai : p i * K i j = 0
            · rw [hai, zero_div]
              exact add_nonneg (mul_nonneg hw1 (mul_nonneg (Real.rpow_nonneg le_rfl _)
                (Real.rpow_nonneg (div_nonneg (mul_nonneg (hq i) (hKnn i j)) hqjp.le) _)))
                (mul_nonneg hw2 (div_nonneg (mul_nonneg (hq i) (hKnn i j)) hqjp.le))
            · have haip : 0 < p i * K i j := lt_of_le_of_ne (mul_nonneg (hp i) (hKnn i j)) (Ne.symm hai)
              have hbip : 0 < q i * K i j :=
                mul_pos (hsupp i (pos_of_mul_pos_left haip (hKnn i j))) (pos_of_mul_pos_right haip (hp i))
              have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
                (mul_pos (Real.rpow_pos_of_pos (div_pos haip hpjp) α)
                  (Real.rpow_pos_of_pos (div_pos hbip hqjp) (1 - α))).le
                (div_pos hbip hqjp).le (by ring)
              have hl : ((p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) ^ w1 *
                  (q i * K i j / q' j) ^ w2 = p i * K i j / p' j := by
                rw [Real.mul_rpow (Real.rpow_pos_of_pos (div_pos haip hpjp) α).le
                      (Real.rpow_pos_of_pos (div_pos hbip hqjp) (1 - α)).le,
                    ← Real.rpow_mul (div_pos haip hpjp).le, ← Real.rpow_mul (div_pos hbip hqjp).le,
                    mul_assoc, ← Real.rpow_add (div_pos hbip hqjp),
                    show α * w1 = 1 by dsimp [w1]; field_simp [hα.ne'],
                    show (1 - α) * w1 + w2 = 0 by dsimp [w1, w2]; field_simp [hα.ne']; ring,
                    Real.rpow_one, Real.rpow_zero, mul_one]
              rwa [hl] at hgm
          have hsum_ineq : 1 ≤ w1 * (∑ i, (p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) +
              w2 * 1 := by
            calc (1 : ℝ) = p' j / p' j := (div_self hpjp.ne').symm
              _ = ∑ i, p i * K i j / p' j := Finset.sum_div ..
              _ ≤ ∑ i, (w1 * ((p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) +
                    w2 * (q i * K i j / q' j)) := Finset.sum_le_sum fun i _ => hpt i
              _ = w1 * (∑ i, (p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) +
                    w2 * (q' j / q' j) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
              _ = _ := by rw [div_self hqjp.ne']
          have h1le : 1 ≤ ∑ i, (p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α) :=
            le_of_mul_le_mul_left (by dsimp [w2] at hsum_ineq; linarith) (inv_pos.mpr hα)
          have hmul := mul_le_mul_of_nonneg_right h1le
            (mul_pos (Real.rpow_pos_of_pos hpjp α) (Real.rpow_pos_of_pos hqjp (1 - α))).le
          rw [one_mul, Finset.sum_mul] at hmul
          calc (p' j) ^ α * (q' j) ^ (1 - α)
              ≤ ∑ i, ((p i * K i j / p' j) ^ α * (q i * K i j / q' j) ^ (1 - α)) *
                  ((p' j) ^ α * (q' j) ^ (1 - α)) := hmul
            _ = _ := Finset.sum_congr rfl fun i _ => by
                  rw [Real.div_rpow (mul_nonneg (hp i) (hKnn i j)) hpjp.le,
                      Real.div_rpow (mul_nonneg (hq i) (hKnn i j)) hqjp.le]
                  field_simp [(Real.rpow_pos_of_pos hpjp α).ne',
                    (Real.rpow_pos_of_pos hqjp (1 - α)).ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hZ'_pos hS_le) (inv_nonneg.mpr (by linarith))
  exact ⟨h1, hmono, hKL_lo, hKL_hi, hlim1, hlimInf, hhalf, htwo, hprod, hDPI⟩

end RenyiDivergence

/-! ## Section 3: Kiefer–Wolfowitz Equivalence Theorem (1960) [Cross-Pillar `M55 × O55`!] -/

section KieferWolfowitz

/-- Probability simplex in `ℝ^m`. -/
def IsSimplex (m : ℕ) (w : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ w i) ∧ ∑ i : Fin m, w i = 1

/-- Information matrix `M(w) = ∑_i w_i x_i x_iᵀ`. -/
noncomputable def infoMat {d m : ℕ} (x : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin m, w i • Matrix.vecMulVec (x i) (x i)

/-- Leverage score / prediction variance `g(w, i) = x_iᵀ M(w)⁻¹ x_i`. -/
noncomputable def levScore {d m : ℕ} (x : Fin m → Fin d → ℝ) (w : Fin m → ℝ) (i : Fin m) : ℝ :=
  x i ⬝ᵥ (infoMat x w)⁻¹.mulVec (x i)

/-- Strict positive definiteness predicate on real `d × d` matrices. -/
def IsSPD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.IsHermitian ∧ ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M.mulVec v

private lemma det_eq_zero_of_mulVec_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} (hMv : M.mulVec v = 0) (hv : v ≠ 0) : M.det = 0 := by
  by_contra hne
  have h1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hne)
  have := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A.mulVec v) h1
  dsimp only at this
  rw [← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero, Matrix.one_mulVec] at this
  exact hv this.symm

private lemma isSPD_eigenvectors_pos {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSPD M) :
    ∀ i : Fin d, 0 < hM.1.eigenvalues i := by
  intro i
  have hMv : M.mulVec (hM.1.eigenvectorBasis i) = hM.1.eigenvalues i • (hM.1.eigenvectorBasis i) :=
    hM.1.mulVec_eigenvectorBasis i
  have hvne : (hM.1.eigenvectorBasis i : Fin d → ℝ) ≠ 0 := fun h0 => by
    have hnorm := hM.1.eigenvectorBasis.orthonormal.1 i
    have h0' : hM.1.eigenvectorBasis i = 0 := by ext j; exact congrFun h0 j
    rw [h0', norm_zero] at hnorm; norm_num at hnorm
  have hpos := hM.2 (hM.1.eigenvectorBasis i) hvne
  rw [hMv, dotProduct_smul, smul_eq_mul] at hpos
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
  have hvsq : 0 < (hM.1.eigenvectorBasis i : Fin d → ℝ) ⬝ᵥ (hM.1.eigenvectorBasis i : Fin d → ℝ) :=
    lt_of_lt_of_le (mul_self_pos.mpr hj)
      (Finset.single_le_sum (fun r _ => mul_self_nonneg _) (Finset.mem_univ j))
  exact pos_of_mul_pos_left hpos hvsq.le

private lemma isSPD_inv_and_det {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : IsSPD M) :
    IsUnit M ∧ 0 < M.det ∧ IsSPD M⁻¹ ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 := by
  have heig := isSPD_eigenvectors_pos hM
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hM.1.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : M = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
    simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hM.1.spectral_theorem
  have hdet : M.det = ∏ i : Fin d, hM.1.eigenvalues i := by
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
        ← Matrix.det_mul, hUtU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hdet_pos : 0 < M.det := by rw [hdet]; exact Finset.prod_pos fun i _ => heig i
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hinv_symm : M⁻¹.IsHermitian := by
    have hMsym : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.1.eq
    have ht := congrArg Matrix.transpose hMinv
    rw [Matrix.transpose_mul, Matrix.transpose_one, hMsym] at ht
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    calc M⁻¹ᵀ = M⁻¹ᵀ * (M * M⁻¹) := by rw [hMinv, Matrix.mul_one]
      _ = (M⁻¹ᵀ * M) * M⁻¹ := (Matrix.mul_assoc ..).symm
      _ = M⁻¹ := by rw [ht, Matrix.one_mul]
  have hinv_pd : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M⁻¹.mulVec v := fun v hv => by
    let u := M⁻¹.mulVec v
    have hMu : M.mulVec u = v := by rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]
    have hu_ne : u ≠ 0 := fun h0 => hv (by rw [← hMu, h0, Matrix.mulVec_zero])
    have := hM.2 u hu_ne; rwa [hMu, dotProduct_comm u v] at this
  exact ⟨hunit, hdet_pos, ⟨hinv_symm, hinv_pd⟩, hMinv, hinvM⟩

/-- **Cross-Pillar Lemma (`M55 × O55`)**: strict `log det` concavity via `O55`'s Byrd–Nocedal
potential `d ≤ tr(B) - log det(B)` (`= d ↔ B = 1`)! -/
private lemma log_det_concavity_via_o55 {d : ℕ} {M₀ M₁ : Matrix (Fin d) (Fin d) ℝ}
    (h0 : IsSPD M₀) (h1 : IsSPD M₁) :
    Real.log M₁.det - Real.log M₀.det ≤ (M₀⁻¹ * M₁).trace - (d : ℝ) ∧
    (Real.log M₁.det - Real.log M₀.det = (M₀⁻¹ * M₁).trace - (d : ℝ) ↔ M₁ = M₀) := by
  obtain ⟨_, hdet0, h0inv_spd, hM0inv, hinv0M⟩ := isSPD_inv_and_det h0
  obtain ⟨_, hdet1, _, _, _⟩ := isSPD_inv_and_det h1
  let hH := h0inv_spd.1
  let heig := isSPD_eigenvectors_pos h0inv_spd
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : M₀⁻¹ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id] using hH.spectral_theorem
  let Dsqrt : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  let S : Matrix (Fin d) (Fin d) ℝ := U * Dsqrt * Uᵀ
  have hS_symm : Sᵀ = S := by simp [S, Dsqrt, Matrix.transpose_mul, Matrix.mul_assoc]
  have hSS : S * S = M₀⁻¹ := by
    calc S * S = U * (Dsqrt * ((Uᵀ * U) * Dsqrt)) * Uᵀ := by simp [S, Matrix.mul_assoc]
      _ = U * (Dsqrt * Dsqrt) * Uᵀ := by rw [hUtU, Matrix.one_mul]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
          congr 2; ext i j
          simp only [Dsqrt, Matrix.mul_diagonal, Matrix.diagonal_apply]
          split_ifs with hij
          · subst hij; exact Real.mul_self_sqrt (heig i).le
          · simp
      _ = M₀⁻¹ := hspec.symm
  have hSdet_sq : S.det ^ 2 = M₀.det⁻¹ := by
    rw [sq, ← Matrix.det_mul, hSS, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hS_inj : ∀ v : Fin d → ℝ, S.mulVec v = 0 → v = 0 := fun v hv => by
    have h0' : M₀⁻¹.mulVec v = 0 := by rw [← hSS, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have := congrArg M₀.mulVec h0'
    rwa [Matrix.mulVec_mulVec, hM0inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  let B : Matrix (Fin d) (Fin d) ℝ := S * M₁ * S
  have hB_symm : B.IsHermitian := by
    have h1sym : M₁ᵀ = M₁ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h1.1.eq
    simp [B, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, hS_symm, h1sym, Matrix.mul_assoc]
  have hB_pd : IsSPD B := ⟨hB_symm, fun v hv => by
    have := h1.2 (S.mulVec v) (fun h0' => hv (hS_inj v h0'))
    rwa [show v ⬝ᵥ B.mulVec v = (S.mulVec v) ⬝ᵥ M₁.mulVec (S.mulVec v) by
      simp only [B, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hS_symm]]⟩
  have hBN := TheoryLab.NNSubRiemannian.O55.sherman_morrison_woodbury_and_bfgs.{0, 0}.2.2.2.2
    B hB_symm (isSPD_eigenvectors_pos hB_pd)
  have htr : B.trace = (M₀⁻¹ * M₁).trace := by dsimp only [B]; rw [Matrix.trace_mul_cycle, hSS]
  have hlogdet : Real.log B.det = Real.log M₁.det - Real.log M₀.det := by
    have hdetB : B.det = M₁.det / M₀.det := by
      dsimp only [B]
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (S.det * M₁.det), ← mul_assoc,
          ← sq, hSdet_sq, div_eq_inv_mul]
    rw [hdetB, Real.log_div hdet1.ne' hdet0.ne']
  have hB_one_iff : B = 1 ↔ M₁ = M₀ := by
    constructor
    · intro hB1
      have h1' : M₀⁻¹ * M₁ * M₀⁻¹ = M₀⁻¹ := by
        calc M₀⁻¹ * M₁ * M₀⁻¹ = S * (S * M₁ * S) * S := by rw [← hSS]; simp [Matrix.mul_assoc]
          _ = S * (1 : Matrix (Fin d) (Fin d) ℝ) * S := by rw [show S * M₁ * S = 1 from hB1]
          _ = S * S := by rw [Matrix.mul_one]
          _ = M₀⁻¹ := hSS
      calc M₁ = (M₀ * M₀⁻¹) * M₁ * (M₀⁻¹ * M₀) := by rw [hM0inv, hinv0M, Matrix.one_mul, Matrix.mul_one]
        _ = M₀ * (M₀⁻¹ * M₁ * M₀⁻¹) * M₀ := by simp [Matrix.mul_assoc]
        _ = M₀ * (M₀⁻¹ * M₀) := by rw [h1', Matrix.mul_assoc]
        _ = M₀ := by rw [hinv0M, Matrix.mul_one]
    · intro hM1; dsimp only [B]; rw [hM1]
      have hS_inv : S * (S * M₀) = 1 := by rw [← Matrix.mul_assoc, hSS, hinv0M]
      calc S * M₀ * S = (S * M₀ * S) * (S * (S * M₀)) := by rw [hS_inv, Matrix.mul_one]
        _ = S * (M₀ * (S * S)) * (S * M₀) := by simp [Matrix.mul_assoc]
        _ = S * (M₀ * M₀⁻¹) * (S * M₀) := by rw [hSS]
        _ = S * (S * M₀) := by rw [hM0inv, Matrix.mul_one]
        _ = 1 := hS_inv
  rw [htr, hlogdet] at hBN
  exact ⟨by linarith [hBN.1], by rw [← hB_one_iff, ← hBN.2]; constructor <;> intro h <;> linarith⟩

/-- **Theorem 3 (`M55` / `M-20` — Cross-Pillar `M55 × O55`!): Kiefer–Wolfowitz Equivalence Theorem
(1960) & Minimum-Volume Origin-Centered Ellipsoid Theorem**. -/
theorem kiefer_wolfowitz_equivalence {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (x : Fin m → Fin d → ℝ)
    (hspan : ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i : Fin m, x i ⬝ᵥ v ≠ 0) :
    -- (1) Existence of a D-optimal design w* ∈ Δ_m with SPD information matrix
    (∃ wStar : Fin m → ℝ, IsSimplex m wStar ∧ IsSPD (infoMat x wStar) ∧
      ∀ w : Fin m → ℝ, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det) ∧
    -- (2) Exact 3-way equivalence (D-opt ↔ G-opt ↔ max leverage ≤ d) + complementary slackness
    (∀ wStar : Fin m → ℝ, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      let isDOpt := ∀ w : Fin m → ℝ, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det
      let isLevBound := ∀ i : Fin m, levScore x wStar i ≤ (d : ℝ)
      let isGOpt := ∀ w : Fin m → ℝ, IsSimplex m w → IsSPD (infoMat x w) →
        ∀ i : Fin m, ∃ j : Fin m, levScore x wStar i ≤ levScore x w j
      (isDOpt ↔ isLevBound) ∧ (isLevBound ↔ isGOpt) ∧
      (isLevBound → ∀ i : Fin m, 0 < wStar i → levScore x wStar i = (d : ℝ))) ∧
    -- (3) Strict uniqueness of the D-optimal information matrix M(w*)
    (∀ w₁ w₂ : Fin m → ℝ, IsSimplex m w₁ → IsSimplex m w₂ →
      IsSPD (infoMat x w₁) → IsSPD (infoMat x w₂) →
      (∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x w₁).det) →
      (∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x w₂).det) →
      infoMat x w₁ = infoMat x w₂) ∧
    -- (4) Universal leverage trace identity ∑ w_i g(w, i) = d & lower bound ∃ j, d ≤ g(w, j)
    (∀ w : Fin m → ℝ, IsSimplex m w → IsSPD (infoMat x w) →
      ∑ i : Fin m, w i * levScore x w i = (d : ℝ) ∧
      ∃ j : Fin m, (d : ℝ) ≤ levScore x w j) ∧
    -- (5) Minimum-volume centered ellipsoid containment: E_opt = d⁻¹ • M(w*)⁻¹
    (∀ wStar : Fin m → ℝ, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      (∀ i : Fin m, levScore x wStar i ≤ (d : ℝ)) →
      let Eopt := (d : ℝ)⁻¹ • (infoMat x wStar)⁻¹
      (∀ i : Fin m, x i ⬝ᵥ Eopt.mulVec (x i) ≤ 1) ∧
      (∀ E : Matrix (Fin d) (Fin d) ℝ, IsSPD E →
        (∀ i : Fin m, x i ⬝ᵥ E.mulVec (x i) ≤ 1) → E.det ≤ Eopt.det)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hquad_vec : ∀ (u v : Fin d → ℝ), v ⬝ᵥ (Matrix.vecMulVec u u).mulVec v = (u ⬝ᵥ v) ^ 2 :=
    fun u v => by
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have htrace_lev : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin m → ℝ),
      (M * infoMat x w).trace = ∑ i : Fin m, w i * (x i ⬝ᵥ M.mulVec (x i)) := fun M w => by
    unfold infoMat; rw [Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hinfo_symm : ∀ w, (infoMat x w).IsHermitian := fun w => by
    ext r c; simp only [infoMat, Matrix.conjTranspose_apply, star_trivial, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hinfo_psd : ∀ w, (∀ i, 0 ≤ w i) → ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ (infoMat x w).mulVec v :=
    fun w hw v => by
      unfold infoMat; rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec]
      exact mul_nonneg (hw i) (sq_nonneg _)
  have hinfo_spd_of_det_pos : ∀ w, (∀ i, 0 ≤ w i) → 0 < (infoMat x w).det →
      IsSPD (infoMat x w) := fun w hw hdet =>
    ⟨hinfo_symm w, fun v hv => by
      by_contra hle; push_neg at hle
      have h0 : v ⬝ᵥ (infoMat x w).mulVec v = 0 := le_antisymm hle (hinfo_psd w hw v)
      have hMv0 : (infoMat x w).mulVec v = 0 := by
        unfold infoMat at h0 ⊢; rw [Matrix.sum_mulVec, dotProduct_sum] at h0
        rw [Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Matrix.smul_mulVec]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec]
          exact mul_nonneg (hw j) (sq_nonneg _))).mp h0 i (Finset.mem_univ i)
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec] at hi0
        rcases mul_eq_zero.mp hi0 with hw0 | hx0
        · simp [hw0]
        · have hx0' : x i ⬝ᵥ v = 0 := sq_eq_zero_iff.mp hx0
          have hv0 : (Matrix.vecMulVec (x i) (x i)).mulVec v = 0 :=
            funext fun r => by
              simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_assoc,
                ← Finset.mul_sum, Pi.zero_apply]
              have : ∑ c : Fin d, x i c * v c = 0 := hx0'
              rw [this, mul_zero]
          rw [hv0, smul_zero]
      linarith [det_eq_zero_of_mulVec_zero hMv0 hv]⟩
  have htrace_id : ∀ w : Fin m → ℝ, IsSPD (infoMat x w) →
      ∑ i : Fin m, w i * levScore x w i = (d : ℝ) := fun w hw => by
    obtain ⟨_, _, _, _, hinvM⟩ := isSPD_inv_and_det hw
    rw [show ∑ i, w i * levScore x w i = ((infoMat x w)⁻¹ * infoMat x w).trace from
      (htrace_lev (infoMat x w)⁻¹ w).symm, hinvM, Matrix.trace_one, Fintype.card_fin]
  have hlb : ∀ w : Fin m → ℝ, IsSimplex m w → IsSPD (infoMat x w) →
      ∃ j : Fin m, (d : ℝ) ≤ levScore x w j := fun w hw hpd => by
    by_contra h; push_neg at h
    obtain ⟨i0, hi0⟩ : ∃ i, 0 < w i := by
      by_contra h0; push_neg at h0
      linarith [Finset.sum_eq_zero (s := Finset.univ) fun i _ => le_antisymm (h0 i) (hw.1 i), hw.2]
    have hlt : ∑ i, w i * levScore x w i < (d : ℝ) :=
      calc ∑ i, w i * levScore x w i
          < ∑ i, w i * (d : ℝ) :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hw.1 i))
              ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (h i0) hi0⟩
        _ = (d : ℝ) := by rw [← Finset.sum_mul, hw.2, one_mul]
    linarith [htrace_id w hpd, hlt]
  have hexist : ∃ wStar : Fin m → ℝ, IsSimplex m wStar ∧ IsSPD (infoMat x wStar) ∧
      ∀ w : Fin m → ℝ, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det := by
    let Δ : Set (Fin m → ℝ) := {w | IsSimplex m w}
    have hcomp : IsCompact Δ := by
      have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1 := fun w hw i _ =>
        ⟨hw.1 i, (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
      have hcl : IsClosed Δ := by
        have hEq : Δ = (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩
            {w : Fin m → ℝ | ∑ i : Fin m, w i = 1} := by
          ext w; simp [Δ, IsSimplex]
        rw [hEq]
        exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const)
      exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
    let wUnif : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
    have hwUnif_mem : wUnif ∈ Δ := ⟨fun _ => by positivity, by
      simp [wUnif, show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega)]⟩
    have hcont : Continuous (fun w : Fin m → ℝ => (infoMat x w).det) :=
      Continuous.matrix_det (continuous_matrix fun r c => by
        simp only [infoMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
    obtain ⟨wStar, hwStar, hmax⟩ := hcomp.exists_isMaxOn ⟨wUnif, hwUnif_mem⟩ hcont.continuousOn
    have hUnif_spd : IsSPD (infoMat x wUnif) := ⟨hinfo_symm wUnif, fun v hv => by
      obtain ⟨i0, hi0⟩ := hspan v hv
      unfold infoMat; rw [Matrix.sum_mulVec, dotProduct_sum]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec]
        exact mul_nonneg (by positivity) (sq_nonneg _)) (Finset.mem_univ i0))
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_vec]
      exact mul_pos (by positivity) (sq_pos_of_ne_zero hi0)⟩
    have hdet_pos : 0 < (infoMat x wStar).det :=
      lt_of_lt_of_le (isSPD_inv_and_det hUnif_spd).2.1 (hmax hwUnif_mem)
    exact ⟨wStar, hwStar, hinfo_spd_of_det_pos wStar hwStar.1 hdet_pos, fun w hw => hmax hw⟩
  have hD_imp_L : ∀ wStar, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      (∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det) →
      ∀ i : Fin m, levScore x wStar i ≤ (d : ℝ) := by
    intro wStar hwStar hspd hD i
    obtain ⟨_, hdet_pos, hinv_spd, hMinv, _⟩ := isSPD_inv_and_det hspd
    let f : ℝ → ℝ := fun t => (1 - t) ^ d * (infoMat x wStar).det *
      (1 + (t / (1 - t)) * levScore x wStar i)
    have hf_eq : ∀ t : ℝ, 0 ≤ t → t < 1 →
        f t = (infoMat x (fun j => (1 - t) * wStar j + t * (if j = i then 1 else 0))).det := by
      intro t ht0 ht1
      have h1mt : 0 < 1 - t := by linarith
      have hM : infoMat x (fun j => (1 - t) * wStar j + t * (if j = i then 1 else 0)) =
          (1 - t) • infoMat x wStar + Matrix.vecMulVec (t • x i) (x i) := by
        unfold infoMat
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
        congr 1
        calc t • ∑ j : Fin m, (if j = i then (1 : ℝ) else 0) • Matrix.vecMulVec (x j) (x j)
            = t • Matrix.vecMulVec (x i) (x i) := by simp
          _ = Matrix.vecMulVec (t • x i) (x i) := by ext r c; simp [Matrix.vecMulVec_apply]; ring
      rw [hM]
      have hunit_sc : IsUnit ((1 - t) • infoMat x wStar) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (by
          rw [Matrix.det_smul, Fintype.card_fin]
          exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h1mt.ne') hdet_pos.ne'))
      have hinv_sc : ((1 - t) • infoMat x wStar)⁻¹ = (1 - t)⁻¹ • (infoMat x wStar)⁻¹ := by
        have hmul : ((1 - t) • infoMat x wStar) * ((1 - t)⁻¹ • (infoMat x wStar)⁻¹) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1mt.ne', one_smul, hMinv]
        have hu := (Matrix.isUnit_iff_isUnit_det _).mp hunit_sc
        calc _ = ((1 - t) • infoMat x wStar)⁻¹ *
                  (((1 - t) • infoMat x wStar) * ((1 - t)⁻¹ • (infoMat x wStar)⁻¹)) := by
                rw [hmul, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      have hlev_nn : 0 ≤ levScore x wStar i := by
        by_cases hxi : x i = 0; · simp [levScore, hxi]
        · exact (hinv_spd.2 (x i) hxi).le
      have hden_pos : 0 < 1 + x i ⬝ᵥ ((1 - t) • infoMat x wStar)⁻¹.mulVec (t • x i) := by
        rw [hinv_sc, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul]
        have hnn : 0 ≤ (1 - t)⁻¹ * (t * levScore x wStar i) :=
          mul_nonneg (inv_nonneg.mpr h1mt.le) (mul_nonneg ht0 hlev_nn)
        change 0 < 1 + (1 - t)⁻¹ * (t * levScore x wStar i)
        linarith
      -- Direct call to O55's Matrix Determinant Lemma!
      have hsmw := (TheoryLab.NNSubRiemannian.O55.sherman_morrison_woodbury_and_bfgs.{0, 0}.2.1
        ((1 - t) • infoMat x wStar) (t • x i) (x i) hunit_sc hden_pos.ne').2.2
      rw [hsmw, Matrix.det_smul, Fintype.card_fin, hinv_sc, Matrix.smul_mulVec, Matrix.mulVec_smul,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [f, levScore]; field_simp [h1mt.ne']
    have hf_le : ∀ t : ℝ, 0 < t → t < 1 → f t ≤ f 0 := fun t ht0 ht1 => by
      rw [hf_eq t ht0.le ht1, hf_eq 0 le_rfl (by norm_num)]
      have hsim : IsSimplex m (fun j => (1 - t) * wStar j + t * (if j = i then 1 else 0)) :=
        ⟨fun j => add_nonneg (mul_nonneg (by linarith) (hwStar.1 j))
          (mul_nonneg ht0.le (by split_ifs <;> norm_num)), by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwStar.2]; simp⟩
      simpa using hD _ hsim
    have hfd : HasDerivAt f ((infoMat x wStar).det * (levScore x wStar i - (d : ℝ))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 - t) ^ d) (-(d : ℝ)) 0 := by
        simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).pow d
      have h2 : HasDerivAt (fun t : ℝ => 1 + (t / (1 - t)) * levScore x wStar i)
          (levScore x wStar i) 0 := by
        have hq : HasDerivAt (fun t : ℝ => t / (1 - t)) 1 0 := by
          simpa using (hasDerivAt_id 0).div
            ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)) (by norm_num)
        convert (hasDerivAt_const 0 (1 : ℝ)).add (hq.mul_const (levScore x wStar i)) using 1
        simp
      convert (h1.mul_const (infoMat x wStar).det).mul h2 using 1; ring
    have hnonpos : (infoMat x wStar).det * (levScore x wStar i - (d : ℝ)) ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hfd).mono_left
        (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht)) ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with t ht1 ht0
      rw [slope_def_field, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf_le t ht0 ht1)) ht0.le
    linarith [nonpos_of_mul_nonpos_right hnonpos hdet_pos]
  have hL_imp_D : ∀ wStar, IsSimplex m wStar → IsSPD (infoMat x wStar) →
      (∀ i : Fin m, levScore x wStar i ≤ (d : ℝ)) →
      ∀ w, IsSimplex m w → (infoMat x w).det ≤ (infoMat x wStar).det := by
    intro wStar _ hspdStar hL w hw
    obtain ⟨_, hdetStar, _, _, _⟩ := isSPD_inv_and_det hspdStar
    by_cases hdet_w : (infoMat x w).det ≤ 0
    · linarith
    · have hdet_wpos : 0 < (infoMat x w).det := lt_of_not_ge hdet_w
      have hconc := (log_det_concavity_via_o55 hspdStar (hinfo_spd_of_det_pos w hw.1 hdet_wpos)).1
      have htr_le : ((infoMat x wStar)⁻¹ * infoMat x w).trace ≤ (d : ℝ) := by
        rw [htrace_lev]
        calc ∑ i, w i * levScore x wStar i
            ≤ ∑ i, w i * (d : ℝ) := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hL i) (hw.1 i)
          _ = (d : ℝ) := by rw [← Finset.sum_mul, hw.2, one_mul]
      exact (Real.log_le_log_iff hdet_wpos hdetStar).mp (by linarith)
  refine ⟨hexist, ?_, ?_, ?_, ?_⟩
  · intro wStar hwStar hspd isDOpt isLevBound isGOpt
    refine ⟨⟨hD_imp_L wStar hwStar hspd, hL_imp_D wStar hwStar hspd⟩, ⟨?_, ?_⟩, ?_⟩
    · intro hL w hw hpd i; obtain ⟨j, hj⟩ := hlb w hw hpd; exact ⟨j, (hL i).trans hj⟩
    · intro hG i
      obtain ⟨w0, hw0, hspd0, hD0⟩ := hexist
      obtain ⟨j, hj⟩ := hG w0 hw0 hspd0 i
      exact hj.trans (hD_imp_L w0 hw0 hspd0 hD0 j)
    · intro hL i hwi
      have hsum0 : ∑ j : Fin m, wStar j * ((d : ℝ) - levScore x wStar j) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwStar.2, one_mul,
          htrace_id wStar hspd, sub_self]
      linarith [(mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hwStar.1 j) (sub_nonneg.mpr (hL j)))).mp hsum0 i
        (Finset.mem_univ i))).resolve_left hwi.ne']
  · intro w₁ w₂ hw₁ hw₂ hspd₁ hspd₂ hD₁ hD₂
    have hdet_eq : (infoMat x w₁).det = (infoMat x w₂).det := le_antisymm (hD₂ w₁ hw₁) (hD₁ w₂ hw₂)
    have hL₁ := hD_imp_L w₁ hw₁ hspd₁ hD₁
    have htr_le : ((infoMat x w₁)⁻¹ * infoMat x w₂).trace ≤ (d : ℝ) := by
      rw [htrace_lev]
      calc ∑ i, w₂ i * levScore x w₁ i
          ≤ ∑ i, w₂ i * (d : ℝ) := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hL₁ i) (hw₂.1 i)
        _ = (d : ℝ) := by rw [← Finset.sum_mul, hw₂.2, one_mul]
    have hconc := log_det_concavity_via_o55 hspd₁ hspd₂
    exact (hconc.2.mp (by rw [hdet_eq, sub_self] at hconc ⊢; linarith [hconc.1, htr_le])).symm
  · intro w hw hpd; exact ⟨htrace_id w hpd, hlb w hw hpd⟩
  · intro wStar hwStar hspdStar hL Eopt
    refine ⟨fun i => ?_, fun E hEspd hEcont => ?_⟩
    · dsimp only [Eopt]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hd_pos, mul_one]
      exact hL i
    · obtain ⟨_, hdetStar, _, _, _⟩ := isSPD_inv_and_det hspdStar
      obtain ⟨_, hdetE, hEinv_spd, _, hinvEE⟩ := isSPD_inv_and_det hEspd
      have htr_le : (E * infoMat x wStar).trace ≤ (d : ℝ)⁻¹ * (d : ℝ) := by
        rw [htrace_lev]
        calc ∑ i, wStar i * (x i ⬝ᵥ E.mulVec (x i))
            ≤ ∑ i, wStar i * 1 := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hEcont i) (hwStar.1 i)
          _ = 1 := by simp [hwStar.2]
          _ = (d : ℝ)⁻¹ * (d : ℝ) := (inv_mul_cancel₀ hd_pos.ne').symm
      have hdEinv_spd : IsSPD ((d : ℝ)⁻¹ • E⁻¹) :=
        ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hEinv_spd.1.eq], fun v hv => by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          exact mul_pos (inv_pos.mpr hd_pos) (hEinv_spd.2 v hv)⟩
      have hdEinv_inv : ((d : ℝ)⁻¹ • E⁻¹)⁻¹ = (d : ℝ) • E := by
        have hu := (isSPD_inv_and_det hdEinv_spd).1
        have hmul : ((d : ℝ)⁻¹ • E⁻¹) * ((d : ℝ) • E) = 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul, hinvEE]
        calc _ = ((d : ℝ)⁻¹ • E⁻¹)⁻¹ * (((d : ℝ)⁻¹ • E⁻¹) * ((d : ℝ) • E)) := by
              rw [hmul, Matrix.mul_one]
          _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]
      have hconc := (log_det_concavity_via_o55 hdEinv_spd hspdStar).1
      rw [hdEinv_inv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hconc
      have htr_d : (d : ℝ) * (E * infoMat x wStar).trace ≤ (d : ℝ) := by
        have := mul_le_mul_of_nonneg_left htr_le hd_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at this
      have hdet_ineq : (infoMat x wStar).det ≤ ((d : ℝ)⁻¹) ^ d * E.det⁻¹ := by
        have h := (Real.log_le_log_iff hdetStar (isSPD_inv_and_det hdEinv_spd).2.1).mp (by linarith)
        rwa [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h
      have hEopt_det : Eopt.det = ((d : ℝ)⁻¹) ^ d * (infoMat x wStar).det⁻¹ := by
        dsimp only [Eopt]
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      rw [hEopt_det]
      have : E.det * (infoMat x wStar).det ≤ ((d : ℝ)⁻¹) ^ d := by
        have := mul_le_mul_of_nonneg_left hdet_ineq hdetE.le
        calc E.det * (infoMat x wStar).det
            ≤ E.det * ((d : ℝ)⁻¹ ^ d * E.det⁻¹) := by linarith
          _ = (d : ℝ)⁻¹ ^ d := by field_simp [hdetE.ne']
      exact (le_mul_inv_iff₀ hdetStar).mpr this

end KieferWolfowitz

/-! ## Section 4: Kirchhoff's Matrix-Tree Theorem & Cayley's `n^{n-2}` Formula -/

section KirchhoffMatrixTree

open scoped Classical

/-- Canonical undirected edges on `Fin n`: pairs `(u, v)` with `u < v`. -/
abbrev GraphEdge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Reduced incidence matrix `B₀ ∈ ℝ^{k × E(k+1)}` (row `0` deleted, row `i` corresponds to `i.succ`). -/
def redInc (k : ℕ) : Matrix (Fin k) (GraphEdge (k + 1)) ℝ :=
  fun i e => if i.succ = e.1.1 then 1 else if i.succ = e.1.2 then -1 else 0

/-- Reduced weighted graph Laplacian `L_{0,0}(w) = B₀ * diag(w) * B₀ᵀ`. -/
def redLap (k : ℕ) (w : GraphEdge (k + 1) → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  redInc k * Matrix.diagonal w * (redInc k)ᵀ

/-- Symmetric adjacency relation induced by an edge subset `S`. -/
def edgeRel {n : ℕ} (S : Finset (GraphEdge n)) (u v : Fin n) : Prop :=
  ∃ e ∈ S, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)

/-- A spanning tree on `Fin (k + 1)` is a connected subgraph with exactly `k` edges. -/
def IsSpanningTree (k : ℕ) (S : Finset (GraphEdge (k + 1))) : Prop :=
  S.card = k ∧ ∀ u v : Fin (k + 1), Relation.ReflTransGen (edgeRel S) u v

/-- Self-contained rectangular Cauchy–Binet formula for `A : k × M`, `C : M × k`. -/
private lemma rect_cauchy_binet {k M : ℕ} (hkM : k ≤ M)
    (A : Matrix (Fin k) (Fin M) ℝ) (C : Matrix (Fin M) (Fin k) ℝ) :
    (A * C).det = ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      let f : Fin k → Fin M := fun i =>
        if h : S.card = k then S.orderEmbOfFin h i else i.castLE hkM
      (A.submatrix id f).det * (C.submatrix f id).det := by
  have hexp : (A * C).det = ∑ g : Fin k → Fin M,
      (∏ i : Fin k, A i (g i)) * (C.submatrix g id).det := by
    calc (A * C).det
        = ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin k, ∑ j : Fin M, A i j * C j (σ i) := by
          rw [← Matrix.det_transpose, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]; congr 1
      _ = ∑ σ : Equiv.Perm (Fin k), ∑ g : Fin k → Fin M,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, (A i (g i) * C (g i) (σ i)) :=
          Finset.sum_congr rfl fun σ _ => by rw [Fintype.prod_sum, Finset.mul_sum]
      _ = ∑ g : Fin k → Fin M, ∑ σ : Equiv.Perm (Fin k),
            (∏ i : Fin k, A i (g i)) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, C (g i) (σ i)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun σ _ => by
            rw [Finset.prod_mul_distrib]; ring
      _ = ∑ g : Fin k → Fin M, (∏ i : Fin k, A i (g i)) * (C.submatrix g id).det :=
          Finset.sum_congr rfl fun g _ => by
            rw [← Finset.mul_sum]; congr 1
            rw [← Matrix.det_transpose, Matrix.det_apply]
            exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hexp]
  have hdrop : ∑ g : Fin k → Fin M, (∏ i, A i (g i)) * (C.submatrix g id).det =
      ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin M => Function.Injective g),
        (∏ i, A i (g i)) * (C.submatrix g id).det := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hg
    rw [Matrix.det_zero_of_row_eq hne (funext fun c => by simp [hij]), mul_zero]
  rw [hdrop]
  let P := (Finset.univ : Finset (Fin M)).powersetCard k
  let pack : (Σ S : {S // S ∈ P}, Equiv.Perm (Fin k)) → (Fin k → Fin M) :=
    fun ⟨S, τ⟩ => (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) ∘ τ
  have hsum_eq : ∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin M => Function.Injective g),
        (∏ i, A i (g i)) * (C.submatrix g id).det =
      ∑ S : {S // S ∈ P}, ∑ τ : Equiv.Perm (Fin k),
        (∏ i, A i (pack ⟨S, τ⟩ i)) * (C.submatrix (pack ⟨S, τ⟩) id).det := by
    symm
    let term : (Σ S : {S // S ∈ P}, Equiv.Perm (Fin k)) → ℝ :=
      fun p => (∏ i, A i (pack p i)) * (C.submatrix (pack p) id).det
    change ∑ S : {S // S ∈ P}, ∑ τ : Equiv.Perm (Fin k), term ⟨S, τ⟩ = _
    rw [← Fintype.sum_sigma term]
    refine Finset.sum_bij (fun p _ => pack p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨S, τ⟩ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2).injective.comp τ.injective⟩
    · intro ⟨S₁, τ₁⟩ _ ⟨S₂, τ₂⟩ _ heq
      have hS1 := (Finset.mem_powersetCard.mp S₁.2).2
      have hS2 := (Finset.mem_powersetCard.mp S₂.2).2
      have himg : S₁.1 = S₂.1 := by
        ext x; constructor
        · intro hx
          obtain ⟨i, hi⟩ : x ∈ Set.range (S₁.1.orderEmbOfFin hS1) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          have := congrFun heq (τ₁.symm i)
          simp only [pack, Function.comp_apply, Equiv.apply_symm_apply, hi] at this
          rw [this]; exact Finset.orderEmbOfFin_mem S₂.1 hS2 _
        · intro hx
          obtain ⟨i, hi⟩ : x ∈ Set.range (S₂.1.orderEmbOfFin hS2) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          have := congrFun heq (τ₂.symm i)
          simp only [pack, Function.comp_apply, Equiv.apply_symm_apply, hi] at this
          rw [← this]; exact Finset.orderEmbOfFin_mem S₁.1 hS1 _
      have hSe : S₁ = S₂ := Subtype.ext himg; subst hSe
      have hτ : τ₁ = τ₂ := Equiv.ext fun i =>
        (S₁.1.orderEmbOfFin hS1).injective (congrFun heq i)
      subst hτ; rfl
    · intro g hg
      have hinj := (Finset.mem_filter.mp hg).2
      let S : Finset (Fin M) := Finset.univ.image g
      have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      let e := S.orderEmbOfFin hcard
      have hex : ∀ i : Fin k, ∃ j : Fin k, e j = g i := fun i => by
        change g i ∈ Set.range e
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)
      let τfun : Fin k → Fin k := fun i => (hex i).choose
      have hτ_spec : ∀ i, e (τfun i) = g i := fun i => (hex i).choose_spec
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun
        (Finite.injective_iff_bijective.mp fun i j h => hinj (by rw [← hτ_spec i, ← hτ_spec j, h]))
      exact ⟨⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩, τ⟩,
        Finset.mem_univ _, funext hτ_spec⟩
  rw [hsum_eq, ← Finset.sum_attach P]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hcard := (Finset.mem_powersetCard.mp S.2).2
  let f : Fin k → Fin M := S.1.orderEmbOfFin hcard
  have hif : (fun i : Fin k => if h : S.1.card = k then S.1.orderEmbOfFin h i
      else i.castLE hkM) = f := funext fun i => by simp [f, hcard]
  dsimp only; rw [hif]
  calc ∑ τ : Equiv.Perm (Fin k), (∏ i, A i (f (τ i))) * (C.submatrix (f ∘ τ) id).det
      = ∑ τ : Equiv.Perm (Fin k),
          (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, A i (f (τ i))) * (C.submatrix f id).det :=
        Finset.sum_congr rfl fun τ _ => by
          rw [show C.submatrix (f ∘ τ) id = (C.submatrix f id).submatrix τ id from rfl,
              Matrix.det_permute τ (C.submatrix f id)]; ring
    _ = (∑ τ : Equiv.Perm (Fin k), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, A i (f (τ i))) *
          (C.submatrix f id).det := (Finset.sum_mul ..).symm
    _ = (A.submatrix id f).det * (C.submatrix f id).det := by
        congr 1; rw [← Matrix.det_transpose, Matrix.det_apply]
        exact Finset.sum_congr rfl fun τ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl

private def edgeDeg {n : ℕ} (S : Finset (GraphEdge n)) (u : Fin n) : ℕ :=
  (S.filter (fun e => e.1.1 = u ∨ e.1.2 = u)).card

private lemma sum_edgeDeg {n : ℕ} (S : Finset (GraphEdge n)) :
    ∑ u : Fin n, edgeDeg S u = 2 * S.card := by
  calc ∑ u : Fin n, edgeDeg S u
      = ∑ u : Fin n, ∑ e ∈ S, (if e.1.1 = u ∨ e.1.2 = u then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => by simp [edgeDeg, Finset.sum_boole]
    _ = ∑ e ∈ S, ∑ u : Fin n, (if e.1.1 = u ∨ e.1.2 = u then 1 else 0) := Finset.sum_comm
    _ = ∑ e ∈ S, 2 := Finset.sum_congr rfl fun e _ => by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
            show Finset.univ.filter (fun u : Fin n => e.1.1 = u ∨ e.1.2 = u) = {e.1.1, e.1.2} by
              ext u; simp [eq_comm], Finset.card_pair (ne_of_lt e.2)]
    _ = 2 * S.card := by simp [mul_comm]

/-- **Theorem 4 (`M55` / `M-20` — Cross-Pillar `M55 × O55`!): Kirchhoff's Matrix-Tree Theorem
& Cayley's `n^{n-2}` Formula**. -/
theorem kirchhoff_matrix_tree_and_cayley :
    -- (1) Weighted Kirchhoff Matrix-Tree Theorem for ALL k : ℕ and ALL real weights w
    (∀ (k : ℕ) (w : GraphEdge (k + 1) → ℝ),
      (redLap k w).det =
        ∑ T ∈ (Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter (IsSpanningTree k),
          ∏ e ∈ T, w e) ∧
    -- (2) Cayley's Formula: exactly n^{n-2} labeled spanning trees on Fin n for ALL n ≥ 2
    (∀ (k : ℕ), 1 ≤ k →
      ((Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter (IsSpanningTree k)).card =
        (k + 1) ^ (k - 1)) := by
  have hdet_sq : ∀ (k : ℕ) (S : Finset (GraphEdge (k + 1))) (hS : S.card = k) (e : Fin k ≃ S),
      ((redInc k).submatrix id (fun i => (e i).1)).det ^ 2 =
        if IsSpanningTree k S then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro S hS e
      have hT : IsSpanningTree 0 S := ⟨hS, fun u v => by
        rw [show u = v from Fin.ext (by omega)]⟩
      rw [if_pos hT, Matrix.det_isEmpty, one_pow]
    | succ k ih =>
      intro S hS e
      by_cases hconn : ∀ u v : Fin (k + 2), Relation.ReflTransGen (edgeRel S) u v
      · have hT : IsSpanningTree (k + 1) S := ⟨hS, hconn⟩
        rw [if_pos hT]
        have hdeg_pos : ∀ u : Fin (k + 2), 1 ≤ edgeDeg S u := fun u => by
          let v : Fin (k + 2) := if u = 0 then 1 else 0
          have huv : u ≠ v := by
            dsimp [v]; split_ifs with h
            · rw [h]; exact Fin.zero_ne_one
            · exact h
          rcases Relation.ReflTransGen.cases_head (hconn u v) with heq | ⟨_, ⟨ed, hedS, hinc⟩, _⟩
          · exact (huv heq).elim
          · exact Finset.card_pos.mpr ⟨ed, Finset.mem_filter.mpr ⟨hedS, hinc.imp And.left And.right⟩⟩
        obtain ⟨v, hv0, hvdeg⟩ : ∃ v : Fin (k + 2), v ≠ 0 ∧ edgeDeg S v = 1 := by
          by_contra hall; push_neg at hall
          have hrest : 2 * (k + 1) ≤ ∑ u ∈ Finset.univ.erase (0 : Fin (k + 2)), edgeDeg S u :=
            calc 2 * (k + 1) = ∑ _u ∈ Finset.univ.erase (0 : Fin (k + 2)), 2 := by
                  simp [Finset.card_erase_of_mem, mul_comm]
              _ ≤ _ := Finset.sum_le_sum fun u hu => by
                  have := hdeg_pos u; have := hall u (Finset.ne_of_mem_erase hu); omega
          have hsp := Finset.add_sum_erase Finset.univ (edgeDeg S) (Finset.mem_univ (0 : Fin (k + 2)))
          have hsd := sum_edgeDeg S; rw [hS] at hsd
          have htot : edgeDeg S 0 + ∑ u ∈ Finset.univ.erase (0 : Fin (k + 2)), edgeDeg S u = 2 * (k + 1) := by
            rw [hsp, hsd]
          have := hdeg_pos 0; omega
        obtain ⟨ed0, hed0_eq⟩ := Finset.card_eq_one.mp hvdeg
        have hed0_f : ed0 ∈ S.filter (fun ed => ed.1.1 = v ∨ ed.1.2 = v) := by
          rw [hed0_eq]; exact Finset.mem_singleton_self ed0
        have hed0_mem : ed0 ∈ S := (Finset.mem_filter.mp hed0_f).1
        have hed0_inc : ed0.1.1 = v ∨ ed0.1.2 = v := (Finset.mem_filter.mp hed0_f).2
        have huniq_inc : ∀ ed ∈ S, (ed.1.1 = v ∨ ed.1.2 = v) → ed = ed0 := fun ed h1 h2 => by
          have : ed ∈ S.filter (fun ed => ed.1.1 = v ∨ ed.1.2 = v) := Finset.mem_filter.mpr ⟨h1, h2⟩
          rwa [hed0_eq, Finset.mem_singleton] at this
        let a0 : Fin (k + 2) := if ed0.1.1 = v then ed0.1.2 else ed0.1.1
        let i0 : Fin (k + 1) := v.pred hv0
        let j0 : Fin (k + 1) := e.symm ⟨ed0, hed0_mem⟩
        let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (redInc (k + 1)).submatrix id (fun j => (e j).1)
        have hrow_zero : ∀ j : Fin (k + 1), j ≠ j0 → M i0 j = 0 := fun j hj => by
          dsimp only [M, redInc, Matrix.submatrix_apply, id_eq]
          rw [Fin.succ_pred v hv0]
          split_ifs with h1 h2
          · exact (hj (e.injective (Subtype.ext (by
              rw [show (e j0).1 = ed0 from congrArg Subtype.val (e.apply_symm_apply _)]
              exact huniq_inc (e j).1 (e j).2 (Or.inl h1.symm))))).elim
          · exact (hj (e.injective (Subtype.ext (by
              rw [show (e j0).1 = ed0 from congrArg Subtype.val (e.apply_symm_apply _)]
              exact huniq_inc (e j).1 (e j).2 (Or.inr h2.symm))))).elim
          · rfl
        have hrow_j0 : M i0 j0 ^ 2 = 1 := by
          dsimp only [M, redInc, Matrix.submatrix_apply, id_eq]
          rw [Fin.succ_pred v hv0, show (e j0).1 = ed0 from congrArg Subtype.val (e.apply_symm_apply _)]
          rcases hed0_inc with h1 | h2
          · simp [h1]
          · have hne : v ≠ ed0.1.1 := by rw [← h2]; exact ne_of_gt ed0.2
            simp [hne, h2]
        have hlap : M.det = (-1 : ℝ) ^ (i0.val + j0.val) * M i0 j0 *
            (M.submatrix i0.succAbove j0.succAbove).det := by
          rw [Matrix.det_succ_row M i0,
              Finset.sum_eq_single j0 (fun j _ hj => by simp [hrow_zero j hj])
                (fun h => (h (Finset.mem_univ j0)).elim)]
        have hvmap_succ : ∀ i : Fin k, v.succAbove i.succ = (i0.succAbove i).succ := fun i => by
          have hi0v : i0.val + 1 = v.val := by
            have h1 := congrArg Fin.val (Fin.succ_pred v hv0)
            rw [Fin.val_succ] at h1
            exact h1
          apply Fin.ext
          simp only [Fin.succAbove]
          by_cases h : i.castSucc < i0
          · have hv : i.succ.castSucc < v := by
              rw [Fin.lt_def] at h ⊢
              simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
            rw [if_pos hv, if_pos h]; rfl
          · have hv : ¬ i.succ.castSucc < v := by
              rw [Fin.lt_def] at h ⊢
              simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢; omega
            rw [if_neg hv, if_neg h]
        let mapEdge : {ed // ed ∈ S.erase ed0} → GraphEdge (k + 1) := fun ⟨ed, hed⟩ =>
          have hmemS := (Finset.mem_erase.mp hed).2
          have hne_ed0 := (Finset.mem_erase.mp hed).1
          have hne1 : ed.1.1 ≠ v := fun h => hne_ed0 (huniq_inc ed hmemS (Or.inl h))
          have hne2 : ed.1.2 ≠ v := fun h => hne_ed0 (huniq_inc ed hmemS (Or.inr h))
          let hex1 := Fin.exists_succAbove_eq hne1
          let hex2 := Fin.exists_succAbove_eq hne2
          ⟨(hex1.choose, hex2.choose),
            Fin.succAbove_lt_succAbove_iff.mp (by
              rw [hex1.choose_spec, hex2.choose_spec]; exact ed.2)⟩
        have hmap_spec : ∀ ed : {ed // ed ∈ S.erase ed0},
            v.succAbove (mapEdge ed).1.1 = ed.1.1.1 ∧ v.succAbove (mapEdge ed).1.2 = ed.1.1.2 :=
          fun ⟨ed, hed⟩ => by
            have hmemS := (Finset.mem_erase.mp hed).2
            have hne_ed0 := (Finset.mem_erase.mp hed).1
            exact ⟨(Fin.exists_succAbove_eq (fun h => hne_ed0 (huniq_inc ed hmemS (Or.inl h)))).choose_spec,
                   (Fin.exists_succAbove_eq (fun h => hne_ed0 (huniq_inc ed hmemS (Or.inr h)))).choose_spec⟩
        have hmap_inj : Function.Injective mapEdge := fun a b hab =>
          Subtype.ext (Subtype.ext (Prod.ext
            (by rw [← (hmap_spec a).1, ← (hmap_spec b).1, hab])
            (by rw [← (hmap_spec a).2, ← (hmap_spec b).2, hab])))
        let S' : Finset (GraphEdge (k + 1)) := (S.erase ed0).attach.image mapEdge
        have hS'_card : S'.card = k := by
          rw [Finset.card_image_of_injective _ hmap_inj, Finset.card_attach,
              Finset.card_erase_of_mem hed0_mem, hS]; omega
        -- 6-line leaf-projection proof that S' is connected!
        have hS'_conn : ∀ u w : Fin (k + 1), Relation.ReflTransGen (edgeRel S') u w := by
          let proj : Fin (k + 2) → Fin (k + 2) := fun z => if z = v then a0 else z
          let avoidRel : Fin (k + 2) → Fin (k + 2) → Prop :=
            fun x y => ∃ ed ∈ S.erase ed0, (ed.1.1 = x ∧ ed.1.2 = y) ∨ (ed.1.1 = y ∧ ed.1.2 = x)
          have hstep_proj : ∀ x y, edgeRel S x y → Relation.ReflTransGen avoidRel (proj x) (proj y) := by
            intro x y ⟨ed, hedS, hinc⟩
            by_cases he : ed = ed0
            · rw [he] at hinc
              have hp_eq : proj x = proj y := by
                rcases hed0_inc with hv1 | hv2
                · have hne : ed0.1.2 ≠ v := by rw [← hv1]; exact ne_of_gt ed0.2
                  rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;>
                    simp [proj, a0, hv1, hne]
                · have hne : ed0.1.1 ≠ v := by rw [← hv2]; exact ne_of_lt ed0.2
                  rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;>
                    simp [proj, a0, hv2, hne]
              rw [hp_eq]
            · have hne1 : ed.1.1 ≠ v := fun h => he (huniq_inc ed hedS (Or.inl h))
              have hne2 : ed.1.2 ≠ v := fun h => he (huniq_inc ed hedS (Or.inr h))
              have hx : proj x = x := by
                rcases hinc with ⟨h1, _⟩ | ⟨_, h2⟩
                · simp [proj, ← h1, hne1]
                · simp [proj, ← h2, hne2]
              have hy : proj y = y := by
                rcases hinc with ⟨_, h2⟩ | ⟨h1, _⟩
                · simp [proj, ← h2, hne2]
                · simp [proj, ← h1, hne1]
              rw [hx, hy]
              exact Relation.ReflTransGen.single ⟨ed, Finset.mem_erase.mpr ⟨he, hedS⟩, hinc⟩
          have hwalk_avoid : ∀ x y, Relation.ReflTransGen avoidRel x y →
              ∀ u w : Fin (k + 1), v.succAbove u = x → v.succAbove w = y →
              Relation.ReflTransGen (edgeRel S') u w := by
            intro x y hxy
            induction hxy with
            | refl =>
              intro u w hu hw; rw [Fin.succAbove_right_injective (hu.trans hw.symm)]
            | @tail b c _ hstep ihp =>
              intro u w hu hw
              obtain ⟨ed, hedE, hinc⟩ := hstep
              have hmemS := (Finset.mem_erase.mp hedE).2
              have hne_ed0 := (Finset.mem_erase.mp hedE).1
              have hbv : b ≠ v := by
                rcases hinc with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact fun h => hne_ed0 (huniq_inc ed hmemS (Or.inl (h1.trans h)))
                · exact fun h => hne_ed0 (huniq_inc ed hmemS (Or.inr (h2.trans h)))
              obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hbv
              let edSub : {ed // ed ∈ S.erase ed0} := ⟨ed, hedE⟩
              refine (ihp u u' hu hu').tail
                ⟨mapEdge edSub, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
              rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Fin.succAbove_right_injective ((hmap_spec edSub).1.trans (h1.trans hu'.symm)),
                              Fin.succAbove_right_injective ((hmap_spec edSub).2.trans (h2.trans hw.symm))⟩
              · exact Or.inr ⟨Fin.succAbove_right_injective ((hmap_spec edSub).1.trans (h1.trans hw.symm)),
                              Fin.succAbove_right_injective ((hmap_spec edSub).2.trans (h2.trans hu'.symm))⟩
          intro u w
          have hproj_walk : ∀ x y, Relation.ReflTransGen (edgeRel S) x y →
              Relation.ReflTransGen avoidRel (proj x) (proj y) := fun x y hxy => by
            induction hxy with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ihp => exact ihp.trans (hstep_proj _ _ hstep)
          have havoid := hproj_walk _ _ (hconn (v.succAbove u) (v.succAbove w))
          rw [show proj (v.succAbove u) = v.succAbove u by simp [proj, Fin.succAbove_ne],
              show proj (v.succAbove w) = v.succAbove w by simp [proj, Fin.succAbove_ne]] at havoid
          exact hwalk_avoid _ _ havoid u w rfl rfl
        let e'fun : Fin k → S' := fun j =>
          let ed := e (j0.succAbove j)
          have hne : ed.1 ≠ ed0 := fun h =>
            Fin.succAbove_ne j0 j (e.injective ((Subtype.ext h).trans (e.apply_symm_apply _).symm))
          ⟨mapEdge ⟨ed.1, Finset.mem_erase.mpr ⟨hne, ed.2⟩⟩,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
        have he'inj : Function.Injective e'fun := fun j₁ j₂ h => by
          have hne1 : (e (j0.succAbove j₁)).1 ≠ ed0 := fun heq =>
            Fin.succAbove_ne j0 j₁ (e.injective ((Subtype.ext heq).trans (e.apply_symm_apply _).symm))
          have hne2 : (e (j0.succAbove j₂)).1 ≠ ed0 := fun heq =>
            Fin.succAbove_ne j0 j₂ (e.injective ((Subtype.ext heq).trans (e.apply_symm_apply _).symm))
          let s1 : {ed // ed ∈ S.erase ed0} := ⟨(e (j0.succAbove j₁)).1, Finset.mem_erase.mpr ⟨hne1, (e (j0.succAbove j₁)).2⟩⟩
          let s2 : {ed // ed ∈ S.erase ed0} := ⟨(e (j0.succAbove j₂)).1, Finset.mem_erase.mpr ⟨hne2, (e (j0.succAbove j₂)).2⟩⟩
          have hval : mapEdge s1 = mapEdge s2 := congrArg Subtype.val h
          have h1 : s1 = s2 := @hmap_inj s1 s2 hval
          have h1val : (e (j0.succAbove j₁)).1 = (e (j0.succAbove j₂)).1 :=
            congrArg (fun z : {ed // ed ∈ S.erase ed0} => z.1) h1
          have hsucc : j0.succAbove j₁ = j0.succAbove j₂ := e.injective (Subtype.ext h1val)
          exact Fin.succAbove_right_injective hsucc
        have hcard_eq : Fintype.card (Fin k) = Fintype.card S' := by simp [hS'_card]
        let e' : Fin k ≃ S' := Equiv.ofBijective e'fun
          ((Fintype.bijective_iff_injective_and_card e'fun).mpr ⟨he'inj, hcard_eq⟩)
        have hsub_eq : M.submatrix i0.succAbove j0.succAbove =
            (redInc k).submatrix id (fun j => (e' j).1) := by
          ext i j
          dsimp only [M, redInc, Matrix.submatrix_apply, id_eq, e', Equiv.ofBijective_apply, e'fun]
          rw [← hvmap_succ i]
          have hs := hmap_spec ⟨(e (j0.succAbove j)).1, Finset.mem_erase.mpr ⟨fun h =>
            Fin.succAbove_ne j0 j (e.injective ((Subtype.ext h).trans (e.apply_symm_apply _).symm)),
            (e (j0.succAbove j)).2⟩⟩
          rw [← hs.1, ← hs.2]
          simp only [Fin.succAbove_right_injective.eq_iff]
        have hih := ih S' hS'_card e'
        rw [if_pos ⟨hS'_card, hS'_conn⟩] at hih
        rw [hlap, mul_pow, mul_pow,
            show ((-1 : ℝ) ^ (i0.val + j0.val)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
            one_mul, hrow_j0, one_mul, hsub_eq, hih]
      · have hnotT : ¬ IsSpanningTree (k + 1) S := fun h => hconn h.2
        rw [if_neg hnotT]
        obtain ⟨u0, hu0⟩ : ∃ u0 : Fin (k + 2), ¬ Relation.ReflTransGen (edgeRel S) 0 u0 := by
          by_contra hall; push_neg at hall
          apply hconn; intro u w
          have hsym : ∀ a b, Relation.ReflTransGen (edgeRel S) a b →
              Relation.ReflTransGen (edgeRel S) b a := fun a b h => by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ihp =>
              obtain ⟨ed, hedS, hinc⟩ := hstep
              exact Relation.ReflTransGen.head ⟨ed, hedS, hinc.symm⟩ ihp
          exact (hsym 0 u (hall u)).trans (hall w)
        have hu0_ne0 : u0 ≠ 0 := fun h => hu0 (h ▸ Relation.ReflTransGen.refl)
        let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (redInc (k + 1)).submatrix id (fun j => (e j).1)
        letI : DecidablePred (fun u : Fin (k + 2) => Relation.ReflTransGen (edgeRel S) 0 u) :=
          Classical.decPred _
        let x : Fin (k + 1) → ℝ := fun i =>
          if Relation.ReflTransGen (edgeRel S) 0 i.succ then 0 else 1
        have hx_ne : x ≠ 0 := fun h0 => by
          have := congrFun h0 (u0.pred hu0_ne0)
          simp [x, Fin.succ_pred u0 hu0_ne0, hu0] at this
        have hxM : Mᵀ.mulVec x = 0 := by
          funext j
          let ed := (e j).1
          have hsame : Relation.ReflTransGen (edgeRel S) 0 ed.1.1 ↔
              Relation.ReflTransGen (edgeRel S) 0 ed.1.2 :=
            ⟨fun h => h.tail ⟨ed, (e j).2, Or.inl ⟨rfl, rfl⟩⟩,
             fun h => h.tail ⟨ed, (e j).2, Or.inr ⟨rfl, rfl⟩⟩⟩
          simp only [Matrix.mulVec, Matrix.transpose_apply, M, redInc, Matrix.submatrix_apply,
            id_eq, dotProduct, Pi.zero_apply]
          have hsum_val : ∀ (a : Fin (k + 2)),
              (∑ i : Fin (k + 1), (if i.succ = a then (1 : ℝ) else 0) * x i) =
              if Relation.ReflTransGen (edgeRel S) 0 a then 0 else 1 := fun a => by
            by_cases ha0 : a = 0
            · subst ha0; simp [Relation.ReflTransGen.refl, Fin.succ_ne_zero]
            · rw [Finset.sum_eq_single (a.pred ha0)
                (fun i _ hi => by
                  have hne : i.succ ≠ a := fun h => hi (by subst h; exact (Fin.pred_succ i).symm)
                  simp [hne])
                (fun h => (h (Finset.mem_univ _)).elim)]
              simp [x, Fin.succ_pred a ha0]
          have hsplit : ∀ i : Fin (k + 1),
              (if i.succ = ed.1.1 then (1 : ℝ) else if i.succ = ed.1.2 then -1 else 0) * x i =
              (if i.succ = ed.1.1 then (1 : ℝ) else 0) * x i -
              (if i.succ = ed.1.2 then (1 : ℝ) else 0) * x i := fun i => by
            split_ifs with h1 h2
            · exact (ne_of_lt ed.2 (h1.symm.trans h2)).elim
            · ring
            · ring
            · ring
          rw [show (∑ i : Fin (k + 1),
                (if i.succ = ed.1.1 then (1 : ℝ) else if i.succ = ed.1.2 then -1 else 0) * x i) =
              ∑ i : Fin (k + 1), ((if i.succ = ed.1.1 then (1 : ℝ) else 0) * x i -
                (if i.succ = ed.1.2 then (1 : ℝ) else 0) * x i) from
              Finset.sum_congr rfl fun i _ => hsplit i,
              Finset.sum_sub_distrib, hsum_val ed.1.1, hsum_val ed.1.2]
          by_cases h1 : Relation.ReflTransGen (edgeRel S) 0 ed.1.1
          · simp [h1, hsame.mp h1]
          · simp [h1, mt hsame.mpr h1]
        have hdet0 : M.det = 0 := by rw [← Matrix.det_transpose]; exact det_eq_zero_of_mulVec_zero hxM hx_ne
        exact sq_eq_zero_iff.mpr hdet0
  have hKMT : ∀ (k : ℕ) (w : GraphEdge (k + 1) → ℝ),
      (redLap k w).det =
        ∑ T ∈ (Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter (IsSpanningTree k),
          ∏ e ∈ T, w e := by
    intro k w
    let M := Fintype.card (GraphEdge (k + 1))
    let eqE : Fin M ≃ GraphEdge (k + 1) := (Fintype.equivFin (GraphEdge (k + 1))).symm
    let A : Matrix (Fin k) (Fin M) ℝ := fun i j => redInc k i (eqE j) * w (eqE j)
    let C : Matrix (Fin M) (Fin k) ℝ := fun j i => redInc k i (eqE j)
    have hkM : k ≤ M := by
      let emb : Fin k ↪ GraphEdge (k + 1) :=
        ⟨fun i => ⟨(0, i.succ), Fin.succ_pos i⟩, fun i j h =>
          Fin.succ_injective k (congrArg (fun p : GraphEdge (k + 1) => p.1.2) h)⟩
      calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
        _ ≤ Fintype.card (GraphEdge (k + 1)) := Fintype.card_le_of_embedding emb
    have hmul : redLap k w = A * C := by
      ext i r
      simp only [redLap, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, A, C,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← eqE.sum_comp (fun e : GraphEdge (k + 1) =>
        redInc k i e * w e * redInc k r e)]
    rw [hmul, rect_cauchy_binet hkM A C]
    have hsub : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        (let f : Fin k → Fin M := fun i =>
          if h : S.card = k then S.orderEmbOfFin h i else i.castLE hkM
         (A.submatrix id f).det * (C.submatrix f id).det) =
          let SE := S.image eqE
          if IsSpanningTree k SE then ∏ e ∈ SE, w e else 0 := by
      intro S hS
      dsimp only
      set f : Fin k → Fin M := fun i =>
        if h : S.card = k then S.orderEmbOfFin h i else i.castLE hkM
      set SE := S.image eqE
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hf : f = S.orderEmbOfFin hcard := funext fun i => by simp [f, hcard]
      have hSE_card : SE.card = k := by rw [Finset.card_image_of_injective _ eqE.injective, hcard]
      let eFun : Fin k → SE := fun i => ⟨eqE (f i), Finset.mem_image_of_mem eqE (by
        rw [hf]; exact Finset.orderEmbOfFin_mem S hcard i)⟩
      have heInj : Function.Injective eFun := fun i j h => by
        have := eqE.injective (congrArg Subtype.val h)
        rw [hf] at this; exact (S.orderEmbOfFin hcard).injective this
      let eBij : Fin k ≃ SE := Equiv.ofBijective eFun
        ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heInj, by simp [hSE_card]⟩)
      have hA_eq : A.submatrix id f =
          ((redInc k).submatrix id (fun i => (eBij i).1)) * Matrix.diagonal (fun i => w (eBij i).1) := by
        ext i j; simp [A, Matrix.mul_diagonal, eBij, eFun]
      have hC_eq : C.submatrix f id = ((redInc k).submatrix id (fun i => (eBij i).1))ᵀ := by
        ext i j; simp [C, eBij, eFun]
      rw [hA_eq, hC_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
      have hprod_eq : ∏ i : Fin k, w (eBij i).1 = ∏ e ∈ SE, w e :=
        (eBij.prod_comp (fun ed => w ed.1)).trans (Finset.prod_coe_sort SE w)
      have hdet_r := hdet_sq k SE hSE_card eBij
      calc (((redInc k).submatrix id (fun i => (eBij i).1)).det * ∏ i : Fin k, w (eBij i).1) *
              ((redInc k).submatrix id (fun i => (eBij i).1)).det
          = (∏ i : Fin k, w (eBij i).1) * ((redInc k).submatrix id (fun i => (eBij i).1)).det ^ 2 := by ring
        _ = (∏ e ∈ SE, w e) * (if IsSpanningTree k SE then 1 else 0) := by rw [hprod_eq, hdet_r]
        _ = if IsSpanningTree k SE then ∏ e ∈ SE, w e else 0 := by split_ifs <;> ring
    calc ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k, _
        = ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
            (if IsSpanningTree k (S.image eqE) then ∏ e ∈ S.image eqE, w e else 0) :=
          Finset.sum_congr rfl hsub
      _ = ∑ T ∈ (Finset.univ : Finset (GraphEdge (k + 1))).powersetCard k,
            (if IsSpanningTree k T then ∏ e ∈ T, w e else 0) :=
          Finset.sum_bij (fun S _ => S.image eqE)
            (fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_image_of_injective _ eqE.injective, (Finset.mem_powersetCard.mp hS).2]⟩)
            (fun S₁ _ S₂ _ h => by
              dsimp only at h
              ext j; constructor
              · intro hj
                have hm : eqE j ∈ S₂.image eqE := by rw [← h]; exact Finset.mem_image_of_mem eqE hj
                obtain ⟨j', hj', hje⟩ := Finset.mem_image.mp hm
                have : j' = j := eqE.injective hje
                rwa [← this]
              · intro hj
                have hm : eqE j ∈ S₁.image eqE := by rw [h]; exact Finset.mem_image_of_mem eqE hj
                obtain ⟨j', hj', hje⟩ := Finset.mem_image.mp hm
                have : j' = j := eqE.injective hje
                rwa [← this])
            (fun T hT => ⟨T.image eqE.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
              rw [Finset.card_image_of_injective _ eqE.symm.injective, (Finset.mem_powersetCard.mp hT).2]⟩,
              by
                dsimp only
                rw [Finset.image_image]
                ext ed; simp⟩)
            (fun _ _ => rfl)
      _ = _ := by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset,
            Finset.subset_univ, true_and]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.1, h⟩⟩
  refine ⟨hKMT, ?_⟩
  intro k hk
  have hL_eq : redLap k (fun _ => 1) =
      ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) +
        Matrix.vecMulVec (fun _ : Fin k => (-1 : ℝ)) (fun _ : Fin k => (1 : ℝ)) := by
    ext i j
    simp only [redLap, Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_apply, redInc,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have : ∑ e : GraphEdge (k + 1),
          (if i.succ = e.1.1 then (1 : ℝ) else if i.succ = e.1.2 then -1 else 0) *
          (if i.succ = e.1.1 then 1 else if i.succ = e.1.2 then -1 else 0) =
          ((Finset.univ.filter (fun u : Fin (k + 1) => u ≠ i.succ)).card : ℝ) := by
        calc _ = ∑ e : GraphEdge (k + 1), if e.1.1 = i.succ ∨ e.1.2 = i.succ then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun e _ => by
                by_cases h1 : i.succ = e.1.1
                · simp [h1]
                · by_cases h2 : i.succ = e.1.2
                  · rw [if_neg h1, if_pos h2, if_pos (Or.inr h2.symm)]; norm_num
                  · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          _ = ((Finset.univ.filter (fun e : GraphEdge (k + 1) => e.1.1 = i.succ ∨ e.1.2 = i.succ)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = _ := by
              congr 1
              refine Finset.card_bij (fun e _ => if e.1.1 = i.succ then e.1.2 else e.1.1)
                (fun e he => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                  split_ifs with h1; exact (h1 ▸ ne_of_lt e.2).symm; exact h1)
                (fun e1 he1 e2 he2 heq => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
                  apply Subtype.ext; apply Prod.ext
                  · by_cases h1 : e1.1.1 = i.succ <;> by_cases h2 : e2.1.1 = i.succ <;>
                      simp only [h1, h2, ↓reduceIte] at heq
                    · rw [h1, h2]
                    · have h2' := he2.resolve_left h2
                      exact (lt_asymm (h1 ▸ e1.2) (heq ▸ h2' ▸ e2.2)).elim
                    · have h1' := he1.resolve_left h1
                      exact (lt_asymm (h2 ▸ e2.2) (heq.symm ▸ h1' ▸ e1.2)).elim
                    · exact heq
                  · by_cases h1 : e1.1.1 = i.succ <;> by_cases h2 : e2.1.1 = i.succ <;>
                      simp only [h1, h2, ↓reduceIte] at heq
                    · exact heq
                    · have h2' := he2.resolve_left h2
                      exact (lt_asymm (h1 ▸ e1.2) (heq ▸ h2' ▸ e2.2)).elim
                    · have h1' := he1.resolve_left h1
                      exact (lt_asymm (h2 ▸ e2.2) (heq.symm ▸ h1' ▸ e1.2)).elim
                    · rw [he1.resolve_left h1, he2.resolve_left h2])
                (fun u hu => by
                  have hne := (Finset.mem_filter.mp hu).2
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · exact ⟨⟨(u, i.succ), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, by simp [hne]⟩
                  · exact ⟨⟨(i.succ, u), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, by simp⟩)
      rw [this, show (Finset.univ.filter (fun u : Fin (k + 1) => u ≠ i.succ)).card = k by
        rw [show Finset.univ.filter (fun u : Fin (k + 1) => u ≠ i.succ) = Finset.univ.erase i.succ by
          ext u; simp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega]; ring
    · simp only [if_neg hij, mul_zero, zero_add]
      have hne_s : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
      rcases lt_or_gt_of_ne hne_s with hlt | hgt
      · let ed : GraphEdge (k + 1) := ⟨(i.succ, j.succ), hlt⟩
        rw [Finset.sum_eq_single ed (fun e _ he => by
            by_cases h1 : i.succ = e.1.1
            · by_cases h2 : j.succ = e.1.2
              · exact (he (Subtype.ext (Prod.ext h1.symm h2.symm))).elim
              · simp [h1, h2, show j.succ ≠ e.1.1 from fun h => hne_s (h1.trans h.symm)]
            · by_cases h2 : i.succ = e.1.2
              · by_cases h3 : j.succ = e.1.1
                · exact (lt_asymm hlt (by rw [h2, h3]; exact e.2)).elim
                · simp [h1, h2, h3, show j.succ ≠ e.1.2 from fun h => hne_s (h2.trans h.symm)]
              · simp [h1, h2]) (fun h => (h (Finset.mem_univ ed)).elim)]
        simp [ed, hne_s, hne_s.symm]
      · let ed : GraphEdge (k + 1) := ⟨(j.succ, i.succ), hgt⟩
        rw [Finset.sum_eq_single ed (fun e _ he => by
            by_cases h1 : i.succ = e.1.1
            · by_cases h2 : j.succ = e.1.2
              · exact (lt_asymm hgt (by rw [h1, h2]; exact e.2)).elim
              · simp [h1, h2, show j.succ ≠ e.1.1 from fun h => hne_s (h1.trans h.symm)]
            · by_cases h2 : i.succ = e.1.2
              · by_cases h3 : j.succ = e.1.1
                · exact (he (Subtype.ext (Prod.ext h3.symm h2.symm))).elim
                · simp [h1, h2, h3, show j.succ ≠ e.1.2 from fun h => hne_s (h2.trans h.symm)]
              · simp [h1, h2]) (fun h => (h (Finset.mem_univ ed)).elim)]
        simp [ed, hne_s, hne_s.symm]
  -- Evaluate det((k+1) I_k + (-1)(1)ᵀ) via O55 Matrix Determinant Lemma!
  have hn_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hunit_sc : IsUnit ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero k hn_pos.ne'))
  have hinv_sc : ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
      ((k + 1 : ℝ)⁻¹) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have hmul : ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) *
        ((k + 1 : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp hunit_sc
    calc _ = ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ *
              (((k + 1 : ℝ) • 1) * ((k + 1 : ℝ)⁻¹ • 1)) := by rw [hmul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hden_val : 1 + (fun _ : Fin k => (1 : ℝ)) ⬝ᵥ
      ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹.mulVec (fun _ : Fin k => (-1 : ℝ)) =
      (k + 1 : ℝ)⁻¹ := by
    rw [hinv_sc, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp [dotProduct]; field_simp [hn_pos.ne']; ring
  have hsmw := (TheoryLab.NNSubRiemannian.O55.sherman_morrison_woodbury_and_bfgs.{0, 0}.2.1
    ((k + 1 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ))
    (fun _ : Fin k => (-1 : ℝ)) (fun _ : Fin k => (1 : ℝ))
    hunit_sc (by rw [hden_val]; exact inv_ne_zero hn_pos.ne')).2.2
  have hdet_val : (redLap k (fun _ => 1)).det = (k + 1 : ℝ) ^ (k - 1) := by
    rw [hL_eq, hsmw, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, hden_val]
    rw [show (k + 1 : ℝ) ^ k = (k + 1 : ℝ) ^ (k - 1) * (k + 1 : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk], mul_assoc, mul_inv_cancel₀ hn_pos.ne', mul_one]
  have hkmt := hKMT k (fun _ => 1)
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hkmt
  have hreal : (((Finset.univ : Finset (GraphEdge (k + 1))).powerset.filter
      (IsSpanningTree k)).card : ℝ) = ((k + 1 : ℕ) ^ (k - 1) : ℕ) := by
    rw [← hkmt, hdet_val]; push_cast; rfl
  exact_mod_cast hreal

end KirchhoffMatrixTree

/-! ## Section 5: Concrete Witnesses (`shearer_renyi_kw_kirchhoff_m55_witness`) -/

section Witnesses

open scoped Classical

/-- **Concrete Witnesses for `M55` (`M-20`)**:
1. Loomis–Whitney tightness on `{0, 1}³` (`8² = 4 · 4 · 4 = 64`) vs strict gap on diagonal
   `{(0,0,0), (1,1,1)}` (`2² = 4 < 8 = 2 · 2 · 2`).
2. Rényi divergence `p = (1/4, 3/4), q = (1/2, 1/2)`: `D_{1/2} ≤ KL ≤ D_2 = log(5/4) < log(3/2) = D_∞`.
3. Kiefer–Wolfowitz exact `d = 2, m = 3` equilateral triangle design:
   `w* = (1/3, 1/3, 1/3)`, `M(w*) = ½ I₂`, exact leverage ceiling `g(w*, i) = 2 = d` at all 3
   vertices, and D-optimality!
4. Cayley's formula: `#(spanning trees on K₄) = 4² = 16`, plus weighted `K₃` Kirchhoff determinant
   `redLap 2 w` = `a b + b c + a c`! -/
theorem shearer_renyi_kw_kirchhoff_m55_witness :
    (let cube : Finset (Fin 3 → Bool) := Finset.univ
     let diag : Finset (Fin 3 → Bool) := {fun _ => false, fun _ => true}
     cube.card ^ 2 = ∏ i : Fin 3, (cube.image (restrict (Finset.univ.erase i))).card ∧
     diag.card ^ 2 < ∏ i : Fin 3, (diag.image (restrict (Finset.univ.erase i))).card) ∧
    (let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
     let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     renyiDiv (1 / 2) p q ≤ klDivM55 p q ∧
     klDivM55 p q ≤ renyiDiv 2 p q ∧
     renyiDiv 2 p q = Real.log (5 / 4) ∧
     Real.log (5 / 4) < Real.log (3 / 2)) ∧
    (let x : Fin 3 → Fin 2 → ℝ :=
       ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -Real.sqrt 3 / 2]]
     let wStar : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     infoMat x wStar = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
     (∀ i : Fin 3, levScore x wStar i = 2) ∧
     (∀ w : Fin 3 → ℝ, IsSimplex 3 w → (infoMat x w).det ≤ (infoMat x wStar).det)) ∧
    (((Finset.univ : Finset (GraphEdge 4)).powerset.filter (IsSpanningTree 3)).card = 16 ∧
     ∀ a b c : ℝ,
       Matrix.det ![![a + b, -b], ![-b, b + c]] = a * b + b * c + a * c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcube_proj : ∀ i : Fin 3,
        ((Finset.univ : Finset (Fin 3 → Bool)).image (restrict (Finset.univ.erase i))).card = 4 := by
      intro i
      have hsurj : (Finset.univ : Finset (Fin 3 → Bool)).image (restrict (Finset.univ.erase i)) =
          Finset.univ := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        refine ⟨fun j => if h : j = i then false else y ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩⟩,
          funext fun j => by simp [restrict, Finset.ne_of_mem_erase j.2]⟩
      rw [hsurj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; norm_num
    have hdiag_card : ({fun _ : Fin 3 => false, fun _ : Fin 3 => true} : Finset (Fin 3 → Bool)).card = 2 :=
      Finset.card_pair (fun h => by have := congrFun h 0; cases this)
    have hdiag_proj : ∀ i : Fin 3,
        (({fun _ : Fin 3 => false, fun _ : Fin 3 => true} : Finset (Fin 3 → Bool)).image
          (restrict (Finset.univ.erase i))).card = 2 := fun i => by
      rw [Finset.image_insert, Finset.image_singleton]
      refine Finset.card_pair fun h => ?_
      have hj : (⟨i + 1, Finset.mem_erase.mpr ⟨by fin_cases i <;> decide, Finset.mem_univ _⟩⟩ :
          ↑(Finset.univ.erase i)) = _ := rfl
      have := congrFun h ⟨i + 1, Finset.mem_erase.mpr ⟨by fin_cases i <;> decide, Finset.mem_univ _⟩⟩
      cases this
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      hcube_proj, hdiag_card, hdiag_proj, Finset.prod_const, Finset.card_fin]; norm_num
  · let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hp : ∀ i, 0 ≤ p i := fun i => by fin_cases i <;> norm_num [p]
    have hq : ∀ i, 0 ≤ q i := fun i => by fin_cases i <;> norm_num [q]
    have hsp : ∑ i, p i = 1 := by norm_num [Fin.sum_univ_two, p]
    have hsq : ∑ i, q i = 1 := by norm_num [Fin.sum_univ_two, q]
    have hsupp : ∀ i, 0 < p i → 0 < q i := fun i _ => by fin_cases i <;> norm_num [q]
    have hR := renyi_divergence_complete_theory p q hp hq hsp hsq hsupp
    refine ⟨hR.2.2.1 (1 / 2) (by norm_num) (by norm_num),
            hR.2.2.2.1 2 (by norm_num), ?_,
            Real.log_lt_log (by norm_num) (by norm_num)⟩
    have heq : Real.exp (renyiDiv 2 p q) = 5 / 4 := by
      rw [hR.2.2.2.2.2.2.2.1 (fun i => by fin_cases i <;> norm_num [q])]
      norm_num [Fin.sum_univ_two, p, q]
    have := congrArg Real.log heq; rwa [Real.log_exp] at this
  · let x : Fin 3 → Fin 2 → ℝ :=
      ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -Real.sqrt 3 / 2]]
    let wStar : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    have hM : infoMat x wStar = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [infoMat, Fin.sum_univ_three, Matrix.vecMulVec_apply, x, wStar] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hMinv : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hmul : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
      have hu : IsUnit ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]; norm_num
      calc _ = ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
                (((1 / 2 : ℝ) • 1) * ((2 : ℝ) • 1)) := by rw [hmul, Matrix.mul_one]
        _ = _ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    have hlev : ∀ i : Fin 3, levScore x wStar i = 2 := fun i => by
      unfold levScore; rw [hM, hMinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_two, x] <;>
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hspan : ∀ v : Fin 2 → ℝ, v ≠ 0 → ∃ i : Fin 3, x i ⬝ᵥ v ≠ 0 := fun v hv => by
      by_contra h; push_neg at h
      have h0 : v 0 = 0 := by have := h 0; norm_num [dotProduct, Fin.sum_univ_two, x] at this; exact this
      have h1 : v 1 = 0 := by
        have hv1 := h 1
        simp only [dotProduct, Fin.sum_univ_two, x, h0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, mul_zero, zero_add] at hv1
        have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        exact (mul_eq_zero.mp hv1).resolve_left (div_ne_zero hs (by norm_num))
      exact hv (funext fun i => by fin_cases i <;> assumption)
    have hkw := kiefer_wolfowitz_equivalence (by norm_num) (by norm_num) x hspan
    have hspd : IsSPD (infoMat x wStar) := by
      rw [hM]; refine ⟨by simp [Matrix.IsHermitian], fun v hv => ?_⟩
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_self_pos.mpr hj)
        (Finset.single_le_sum (fun r _ => mul_self_nonneg _) (Finset.mem_univ j)))
    have hsim : IsSimplex 3 wStar := ⟨fun i => by fin_cases i <;> norm_num [wStar],
      by simp [Fin.sum_univ_three, wStar]; norm_num⟩
    have hDopt := (hkw.2.1 wStar hsim hspd).1.mpr (fun i => by rw [hlev i]; norm_num)
    exact ⟨hM, hlev, hDopt⟩
  · refine ⟨?_, fun a b c => by
      simp only [Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      ring⟩
    exact kirchhoff_matrix_tree_and_cayley.2 3 (by norm_num)

end Witnesses

end TheoryLab.NNSubRiemannian.M55
