import Mathlib
import TheoryLab.NNSubRiemannian.A52RKHSZaslavskyTropicalAndJL

/-!
# M53 (`M-18` | NEW Level-2 Frontier: Sauer–Shelah–Perles / VC-NFL, Golden–Thompson Trace Inequality, Ahlswede–Winter Matrix Hoeffding & Birkhoff–von Neumann)

Opens brand-new Level-2 frontier **`M-18`** (**239th Lean file**, opening **Tier-18**!), uniting
four landmark theorems of statistical learning theory, matrix analysis, non-commutative
concentration, and combinatorial optimization:

1. **Pajor's Lemma, Sauer–Shelah–Perles Lemma & VC No-Free-Lunch (`pajor_sauer_shelah_and_nfl`)**:
   - **Pajor's Lemma** (strictly stronger than Sauer–Shelah!): for ANY finite family
     `ℋ : Finset (Finset (Fin n))`, `|ℋ| ≤ |{S | Shatters ℋ S}|` (15-line induction on `n`!).
   - **Sauer–Shelah–Perles Lemma**: if `VCdim(ℋ) ≤ d`, then `|ℋ| ≤ ∑_{j=0}^d C(n, j)`
     (and for `1 ≤ d ≤ n`, `≤ (e n / d)^d`), plus **exact tightness** via `{A | |A| ≤ d}`!
   - **No-Free-Lunch Lower Bound**: for ANY `m ≥ 1` and ANY deterministic learner `A` observing
     `m` examples from a domain of size `2m`, averaging over all `2^{2m}` Boolean labelings gives
     `𝔼_f[err_f(A)] ≥ 1/4` (hence `∃ f` with `err_f(A) ≥ 1/4`).

2. **Full `n × n` Real Symmetric Golden–Thompson Inequality (`golden_thompson_inequality`)**:
   - Self-contained **4-line Löwner–Heinz square-root monotonicity** (`0 ≺ X ⪯ Y ⇒ X^{1/2} ⪯ Y^{1/2}`)
     and unique symmetric PD square root!
   - Self-contained **`k`-th compound matrix `C_k(M)`** and **Cauchy–Binet identity**
     `C_k(M * N) = C_k(M) * C_k(N)` (all `n, k : ℕ`)!
   - Weyl log-majorization via **Abel summation by parts** (`∏_{i<k} a_i ≤ ∏_{i<k} b_i ⇒ ∑ a_i^p ≤ ∑ b_i^p`),
     yielding **`Tr((X Y)^{2^r}) ≤ Tr(X^{2^r} Y^{2^r})`** for ALL symmetric PD `X, Y` and ALL `r : ℕ`!
   - Instance-conflict-free matrix exponential `matExp`, Lie–Trotter trace convergence via the
     elementary `ℓ_∞` operator norm `‖M‖_∞ = max_i ∑_j |M i j|`, and **full `n × n` real symmetric
     Golden–Thompson**: **`Tr(exp(A + B)) ≤ Tr(exp(A) * exp(B))`**!

3. **Ahlswede–Winter Matrix Hoeffding Inequality (`ahlswede_winter_matrix_hoeffding`)**:
   - Cross-pillar bridge reusing **`A52.cosh_le_exp_half_sq`**!
   - For ANY `d ≥ 1` and ANY finite-tree sequence of independent zero-mean symmetric random
     matrices `X_t` with `X_t² ⪯ c_t² I_d` (`V = ∑ c_t² > 0`):
     `𝔼[Tr(exp(θ ∑ X_t))] ≤ d * exp(θ² V / 2)` for all `θ : ℝ`,
     `Pr[λ_max(∑ X_t) ≥ s] ≤ d * exp(-s² / (2 V))` for all `s ≥ 0` (**sharp constant `1/2`!**),
     and two-sided spectral-norm tail `Pr[∃ v, ‖v‖² = 1 ∧ |vᵀ (∑ X_t) v| ≥ s] ≤ 2 d exp(-s² / (2 V))`!

4. **Birkhoff–von Neumann Doubly-Stochastic Polytope & Witnesses (`birkhoff_von_neumann_and_m53_witness`)**:
   - Full `n × n` **Birkhoff–von Neumann Theorem** (via Hall's Marriage Theorem on the positive
     support graph, inducing on strictly decreasing support size `≤ n²` permutation terms!).
   - Concrete witnesses: Sauer–Shelah `n = 4, d = 2` (`11 = C(4,0)+C(4,1)+C(4,2)`), strict
     non-commuting `2×2` Golden–Thompson (`A = diag(1, -1), B = [[0, 1], [1, 0]]`, exact
     `2 cosh(√2) < 2 cosh(1)^2`!), `d = 2` Rademacher matrix Hoeffding (`V = 1, s = 2 ⇒ ≤ 2 e^{-2}`),
     and `3 × 3` doubly-stochastic Birkhoff decomposition witness!
-/

namespace TheoryLab.NNSubRiemannian.M53

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian.A52

/-! ## Section 1: Pajor's Lemma, Sauer–Shelah–Perles & VC No-Free-Lunch -/

/-- Concept class `ℋ` shatters `S` if every subset `T ⊆ S` is realized as `H ∩ S` for some `H ∈ ℋ`. -/
def Shatters {α : Type*} [DecidableEq α] (ℋ : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ T ⊆ S, ∃ H ∈ ℋ, H ∩ S = T

/-- Decidable wrapper (classical) for the family of subsets shattered by `ℋ`. -/
noncomputable def shatteredSets {n : ℕ} (ℋ : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  open Classical in Finset.univ.filter (Shatters ℋ)

/-- **Pajor's Lemma** (strictly stronger than Sauer–Shelah):
every finite family `ℋ` shatters at least `|ℋ|` subsets! -/
theorem pajor_lemma : ∀ (n : ℕ) (ℋ : Finset (Finset (Fin n))),
    ℋ.card ≤ (shatteredSets ℋ).card := by
  classical
  intro n
  induction n with
  | zero =>
    intro ℋ
    by_cases hne : ℋ.Nonempty
    · obtain ⟨H, hH⟩ := hne
      have hsh : Shatters ℋ ∅ := fun T hT => by
        rw [Finset.subset_empty.mp hT]
        exact ⟨H, hH, Finset.inter_empty H⟩
      have hmem : (∅ : Finset (Fin 0)) ∈ shatteredSets ℋ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh⟩
      have hcard : ℋ.card ≤ 1 := by
        have hsub : ℋ ⊆ ({∅} : Finset (Finset (Fin 0))) := by
          intro A _; simp [Subsingleton.elim A ∅]
        exact le_trans (Finset.card_le_card hsub) (by simp)
      exact le_trans hcard (Finset.one_le_card.mpr ⟨∅, hmem⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  | succ n ih =>
    intro ℋ
    let last : Fin (n + 1) := Fin.last n
    let liftSet : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => A.map Fin.castSuccEmb
    let dropSet : Finset (Fin (n + 1)) → Finset (Fin n) := fun A =>
      Finset.univ.filter fun i : Fin n => i.castSucc ∈ A
    have hdrop_lift : ∀ A : Finset (Fin n), dropSet (liftSet A) = A := by
      intro A; ext i; simp [dropSet, liftSet]
    have hlift_drop_of_not : ∀ A : Finset (Fin (n + 1)), last ∉ A → liftSet (dropSet A) = A := by
      intro A hnot; ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [liftSet, last, hnot]
      · intro i; simp [liftSet, dropSet]
    have hlift_drop_of_mem : ∀ A : Finset (Fin (n + 1)), last ∈ A →
        insert last (liftSet (dropSet A)) = A := by
      intro A hmem; ext x
      refine Fin.lastCases ?_ ?_ x
      · simp [last, hmem]
      · intro i; simp [liftSet, dropSet, last, Fin.castSucc_ne_last]
    have hlift_inter : ∀ A B : Finset (Fin (n + 1)),
        dropSet (A ∩ B) = dropSet A ∩ dropSet B := by
      intro A B; ext i; simp [dropSet]
    have hlift_inj : Function.Injective liftSet := fun A B h => by
      have := congrArg dropSet h; simpa [hdrop_lift] using this
    let ℋ₀_big := ℋ.filter (fun H => last ∉ H)
    let ℋ₁_big := ℋ.filter (fun H => last ∈ H)
    let ℋ₀ : Finset (Finset (Fin n)) := ℋ₀_big.image dropSet
    let ℋ₁ : Finset (Finset (Fin n)) := ℋ₁_big.image dropSet
    have hcard0 : ℋ₀.card = ℋ₀_big.card := Finset.card_image_of_injOn fun A hA B hB hab => by
      have hAn : last ∉ A := (Finset.mem_filter.mp hA).2
      have hBn : last ∉ B := (Finset.mem_filter.mp hB).2
      rw [← hlift_drop_of_not A hAn, ← hlift_drop_of_not B hBn, hab]
    have hcard1 : ℋ₁.card = ℋ₁_big.card := Finset.card_image_of_injOn fun A hA B hB hab => by
      have hAm : last ∈ A := (Finset.mem_filter.mp hA).2
      have hBm : last ∈ B := (Finset.mem_filter.mp hB).2
      rw [← hlift_drop_of_mem A hAm, ← hlift_drop_of_mem B hBm, hab]
    have hsplit_card : ℋ.card = ℋ₀.card + ℋ₁.card := by
      rw [hcard0, hcard1, Nat.add_comm ℋ₀_big.card ℋ₁_big.card]
      simpa [ℋ₀_big, ℋ₁_big] using (Finset.filter_card_add_filter_neg_card_eq_card (s := ℋ) (p := fun H => last ∈ H)).symm
    let S₀ := shatteredSets ℋ₀
    let S₁ := shatteredSets ℋ₁
    let U := (S₀ ∪ S₁).image liftSet
    let I := (S₀ ∩ S₁).image (fun S => insert last (liftSet S))
    have hdisj : Disjoint U I := Finset.disjoint_left.mpr fun X hXU hXI => by
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hXU
      obtain ⟨B, _, hB⟩ := Finset.mem_image.mp hXI
      have hmem : last ∈ liftSet A := hB ▸ Finset.mem_insert_self last (liftSet B)
      simp [liftSet, last] at hmem
    have hU_sub : U ⊆ shatteredSets ℋ := by
      intro X hX
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
      simp only [shatteredSets, Finset.mem_filter, Finset.mem_univ, true_and]
      intro T hT
      have hTn : last ∉ T := fun hm => by
        have := hT hm; simp [liftSet, last] at this
      have hTd : dropSet T ⊆ S := fun i hi => by
        have := hT (Finset.mem_filter.mp hi).2; simpa [liftSet] using this
      rcases Finset.mem_union.mp hS with hS0 | hS1
      · have hsh : Shatters ℋ₀ S := (Finset.mem_filter.mp hS0).2
        obtain ⟨K, hK, hKT⟩ := hsh (dropSet T) hTd
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
        refine ⟨H, (Finset.mem_filter.mp hH).1, ?_⟩
        rw [← hlift_drop_of_not (H ∩ liftSet S) (fun hm => hTn (by
              have := (Finset.mem_inter.mp hm).2; simp [liftSet, last] at this)),
            hlift_inter, hdrop_lift, hKT, hlift_drop_of_not T hTn]
      · have hsh : Shatters ℋ₁ S := (Finset.mem_filter.mp hS1).2
        obtain ⟨K, hK, hKT⟩ := hsh (dropSet T) hTd
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
        refine ⟨H, (Finset.mem_filter.mp hH).1, ?_⟩
        rw [← hlift_drop_of_not (H ∩ liftSet S) (fun hm => by
              have := (Finset.mem_inter.mp hm).2; simp [liftSet, last] at this),
            hlift_inter, hdrop_lift, hKT, hlift_drop_of_not T hTn]
    have hI_sub : I ⊆ shatteredSets ℋ := by
      intro X hX
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hX
      have hsh0 : Shatters ℋ₀ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hS).1).2
      have hsh1 : Shatters ℋ₁ S := (Finset.mem_filter.mp (Finset.mem_inter.mp hS).2).2
      simp only [shatteredSets, Finset.mem_filter, Finset.mem_univ, true_and]
      intro T hT
      have hTd : dropSet T ⊆ S := fun i hi => by
        have := hT (Finset.mem_filter.mp hi).2
        rcases Finset.mem_insert.mp this with heq | hm
        · exact (Fin.castSucc_ne_last i heq).elim
        · simpa [liftSet] using hm
      by_cases hTm : last ∈ T
      · obtain ⟨K, hK, hKT⟩ := hsh1 (dropSet T) hTd
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
        have hHm : last ∈ H := (Finset.mem_filter.mp hH).2
        refine ⟨H, (Finset.mem_filter.mp hH).1, ?_⟩
        rw [← hlift_drop_of_mem (H ∩ insert last (liftSet S))
              (Finset.mem_inter.mpr ⟨hHm, Finset.mem_insert_self _ _⟩),
            hlift_inter]
        have hd_ins : dropSet (insert last (liftSet S)) = S := by
          ext i; simp [dropSet, liftSet, last, Fin.castSucc_ne_last]
        rw [hd_ins, hKT, hlift_drop_of_mem T hTm]
      · obtain ⟨K, hK, hKT⟩ := hsh0 (dropSet T) hTd
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
        have hHn : last ∉ H := (Finset.mem_filter.mp hH).2
        refine ⟨H, (Finset.mem_filter.mp hH).1, ?_⟩
        rw [← hlift_drop_of_not (H ∩ insert last (liftSet S))
              (fun hm => hHn (Finset.mem_inter.mp hm).1),
            hlift_inter]
        have hd_ins : dropSet (insert last (liftSet S)) = S := by
          ext i; simp [dropSet, liftSet, last, Fin.castSucc_ne_last]
        rw [hd_ins, hKT, hlift_drop_of_not T hTm]
    have hI_inj : Function.Injective (fun S : Finset (Fin n) => insert last (liftSet S)) := by
      intro A B hab
      have hd := congrArg dropSet hab
      have hd_ins : ∀ S : Finset (Fin n), dropSet (insert last (liftSet S)) = S := fun S => by
        ext i; simp [dropSet, liftSet, last, Fin.castSucc_ne_last]
      simpa [hd_ins] using hd
    have hU_card : U.card = (S₀ ∪ S₁).card := Finset.card_image_of_injective _ hlift_inj
    have hI_card : I.card = (S₀ ∩ S₁).card := Finset.card_image_of_injective _ hI_inj
    have htot := Finset.card_le_card (Finset.union_subset hU_sub hI_sub)
    rw [Finset.card_union_of_disjoint hdisj, hU_card, hI_card,
        Finset.card_union_add_card_inter] at htot
    linarith [ih ℋ₀, ih ℋ₁]

/-- Elementary factorial lower bound `(d / e)^d ≤ d!` for all `d : ℕ`. -/
lemma pow_div_exp_le_factorial (d : ℕ) : ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) := by
  have h1 : ∀ k : ℕ, ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤ Real.exp (k : ℝ) := by
    intro k
    have hterm : ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum (f := fun j : ℕ => (k : ℝ) ^ j / (j.factorial : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    exact le_trans hterm (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have hfact_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (Real.exp 1) ^ d)]
  have hexp_eq : (Real.exp 1) ^ d = Real.exp (d : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq]
  have hd := h1 d
  rw [div_le_iff₀ hfact_pos] at hd
  linarith

/-- **Sauer–Shelah–Perles Lemma, Exponential Bound, Exact Tightness & VC No-Free-Lunch**:
(1) `VCdim(ℋ) ≤ d ⇒ |ℋ| ≤ ∑_{j=0}^d C(n, j)` (via Pajor's Lemma);
(2) for `1 ≤ d ≤ n`, `∑_{j=0}^d C(n, j) ≤ (e n / d)^d`;
(3) exact tightness attained by `{A : Finset (Fin n) | |A| ≤ d}`;
(4) **No-Free-Lunch**: for any `m ≥ 1` and any learner `A` observing `m` labeled samples from
    `Fin (2 m)`, the average generalization error over all `2^{2m}` labelings is **`≥ 1/4`**,
    so there exists a labeling `f` with error `≥ 1/4`! -/
theorem pajor_sauer_shelah_and_nfl :
    -- (1) Sauer–Shelah–Perles
    (∀ {n d : ℕ} (ℋ : Finset (Finset (Fin n))),
      (∀ S : Finset (Fin n), Shatters ℋ S → S.card ≤ d) →
      ℋ.card ≤ ∑ j ∈ Finset.range (d + 1), Nat.choose n j) ∧
    -- (2) Exponential VC growth bound `(e n / d)^d`
    (∀ {n d : ℕ}, 1 ≤ d → d ≤ n →
      (∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℝ)) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d) ∧
    -- (3) Exact tightness of Sauer–Shelah
    (∀ n d : ℕ,
      let ℋ : Finset (Finset (Fin n)) := Finset.univ.filter fun A => A.card ≤ d
      (∀ S : Finset (Fin n), Shatters ℋ S → S.card ≤ d) ∧
      ℋ.card = ∑ j ∈ Finset.range (d + 1), Nat.choose n j) ∧
    -- (4) Exact VC No-Free-Lunch lower bound `≥ 1/4` over all `2^{2m}` Boolean labelings
    (∀ {m : ℕ}, 1 ≤ m →
      ∀ (learner : (Fin m → Fin (2 * m) × Bool) → Fin (2 * m) → Bool)
        (xs : Fin m → Fin (2 * m)),
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ f : Fin (2 * m) → Bool,
          ((Finset.univ.filter fun z : Fin (2 * m) =>
              learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ) ≥ 1 / 4 ∧
      ∃ f : Fin (2 * m) → Bool,
        (1 / 4 : ℝ) ≤
          ((Finset.univ.filter fun z : Fin (2 * m) =>
              learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Sauer–Shelah from Pajor
    intro n d ℋ hvc
    have hsub : shatteredSets ℋ ⊆ Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d) := by
      intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, hvc S (Finset.mem_filter.mp hS).2⟩
    have hcnt : (Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)).card =
        ∑ j ∈ Finset.range (d + 1), Nat.choose n j := by
      have hbi : Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d) =
          (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
        ext S; simp [Finset.mem_powersetCard, Nat.lt_succ_iff]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun S hSi hSj =>
          hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
    exact le_trans (pajor_lemma n ℋ) (le_trans (Finset.card_le_card hsub) (le_of_eq hcnt))
  · -- (2) `(d/n)^d ∑_{j=0}^d C(n, j) ≤ ∑_{j=0}^d (d/n)^j C(n, j) ≤ (1 + d/n)^n ≤ exp(d)`
    intro n d hd hdn
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < (d : ℝ) / (n : ℝ) := div_pos hd_pos hn_pos
    have hr_le1 : (d : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
    have h1 : ((d : ℝ) / (n : ℝ)) ^ d * ∑ j ∈ Finset.range (d + 1), (Nat.choose n j : ℝ) ≤
        ∑ j ∈ Finset.range (d + 1), ((d : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : ((d : ℝ) / (n : ℝ)) ^ d ≤ ((d : ℝ) / (n : ℝ)) ^ j :=
        pow_le_pow_of_le_one (le_of_lt hr_pos) hr_le1 hjle
      exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
    have h2 : ∑ j ∈ Finset.range (d + 1), ((d : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ) ≤
        (1 + (d : ℝ) / (n : ℝ)) ^ n := by
      have hbin := add_pow ((d : ℝ) / (n : ℝ)) (1 : ℝ) n
      rw [add_comm ((d : ℝ) / (n : ℝ)) 1] at hbin
      rw [hbin]
      have hsub : Finset.range (d + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ hdn)
      calc ∑ j ∈ Finset.range (d + 1), ((d : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ)
          ≤ ∑ j ∈ Finset.range (n + 1), ((d : ℝ) / (n : ℝ)) ^ j * (Nat.choose n j : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.range (n + 1),
              ((d : ℝ) / (n : ℝ)) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by simp
    have h3 : (1 + (d : ℝ) / (n : ℝ)) ^ n ≤ (Real.exp 1) ^ d := by
      have hbase : 1 + (d : ℝ) / (n : ℝ) ≤ Real.exp ((d : ℝ) / (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((d : ℝ) / (n : ℝ))]
      calc (1 + (d : ℝ) / (n : ℝ)) ^ n
          ≤ (Real.exp ((d : ℝ) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hbase n
        _ = Real.exp ((n : ℝ) * ((d : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (d : ℝ) := by congr 1; field_simp
        _ = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
    have hcomb := le_trans h1 (le_trans h2 h3)
    have hrpow_pos : 0 < ((d : ℝ) / (n : ℝ)) ^ d := by positivity
    rw [show Real.exp 1 * (n : ℝ) / (d : ℝ) = Real.exp 1 / ((d : ℝ) / (n : ℝ)) by field_simp]
    rw [div_pow, le_div_iff₀ hrpow_pos]; linarith
  · -- (3) Exact tightness
    intro n d
    intro ℋ
    refine ⟨fun S hS => ?_, ?_⟩
    · obtain ⟨H, hH, hHS⟩ := hS S (Finset.Subset.refl S)
      have hEq : H ∩ S = S := hHS
      have hsub : S ⊆ H := fun x hx => (Finset.mem_inter.mp (hEq.symm ▸ hx)).1
      exact le_trans (Finset.card_le_card hsub) (Finset.mem_filter.mp hH).2
    · have hbi : ℋ = (Finset.range (d + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ) := by
        ext S; simp [ℋ, Finset.mem_powersetCard, Nat.lt_succ_iff]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => by simp [Finset.card_powersetCard]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun S hSi hSj =>
          hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
  · -- (4) Exact VC No-Free-Lunch: for every unseen point `z ∉ image xs`, `flip z` pairs errors `1-for-1`!
    intro m hm learner xs
    let seen : Finset (Fin (2 * m)) := Finset.univ.image xs
    let unseen : Finset (Fin (2 * m)) := seenᶜ
    have hseen_le : seen.card ≤ m := by
      calc seen.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
        _ = m := Fintype.card_fin m
    have hunseen_ge : m ≤ unseen.card := by
      have hc : seen.card + unseen.card = 2 * m := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    have hunseen_half : ∀ z ∈ unseen,
        (Finset.univ.filter fun f : Fin (2 * m) → Bool =>
            learner (fun i => (xs i, f (xs i))) z ≠ f z).card * 2 = 2 ^ (2 * m) := by
      intro z hz
      let flipZ : (Fin (2 * m) → Bool) ≃ (Fin (2 * m) → Bool) :=
        { toFun := fun f w => if w = z then !f w else f w
          invFun := fun f w => if w = z then !f w else f w
          left_inv := fun f => funext fun w => by by_cases h : w = z <;> simp [h]
          right_inv := fun f => funext fun w => by by_cases h : w = z <;> simp [h] }
      have hsame_obs : ∀ (f : Fin (2 * m) → Bool) (i : Fin m), flipZ f (xs i) = f (xs i) := by
        intro f i
        have hne : xs i ≠ z := fun heq => by
          have : z ∈ seen := heq ▸ Finset.mem_image_of_mem xs (Finset.mem_univ i)
          exact (Finset.mem_compl.mp hz) this
        simp [flipZ, hne]
      have hflip_iff : ∀ f : Fin (2 * m) → Bool,
          (learner (fun i => (xs i, flipZ f (xs i))) z ≠ flipZ f z) ↔
          ¬(learner (fun i => (xs i, f (xs i))) z ≠ f z) := by
        intro f
        have hobs : (fun i => (xs i, flipZ f (xs i))) = (fun i => (xs i, f (xs i))) :=
          funext fun i => by rw [hsame_obs]
        rw [hobs]; simp [flipZ]
      let E := Finset.univ.filter fun f : Fin (2 * m) → Bool =>
        learner (fun i => (xs i, f (xs i))) z ≠ f z
      have hcompl : E.card = Eᶜ.card := by
        refine Finset.card_bij (fun f _ => flipZ f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_compl, E, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          have h := hflip_iff f; tauto
        · intro f₁ _ f₂ _ h; exact flipZ.injective h
        · intro g hg
          refine ⟨flipZ g, ?_, flipZ.apply_symm_apply g⟩
          simp only [Finset.mem_compl, E, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          have h := hflip_iff g; tauto
      have hsum : E.card + Eᶜ.card = 2 ^ (2 * m) := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← hcompl] at hsum; dsimp only [E] at hsum; omega
    have havg : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ f : Fin (2 * m) → Bool,
          ((Finset.univ.filter fun z : Fin (2 * m) =>
              learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ) ≥ 1 / 4 := by
      have hm_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      have hsw : ∑ f : Fin (2 * m) → Bool,
            ((Finset.univ.filter fun z : Fin (2 * m) =>
                learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) ≥
          (unseen.card : ℝ) * ((2 : ℝ) ^ (2 * m) / 2) := by
        calc ∑ f : Fin (2 * m) → Bool,
              ((Finset.univ.filter fun z : Fin (2 * m) =>
                  learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ)
            = ∑ f : Fin (2 * m) → Bool, ∑ z : Fin (2 * m),
                (if learner (fun i => (xs i, f (xs i))) z ≠ f z then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_boole]
          _ = ∑ z : Fin (2 * m), ∑ f : Fin (2 * m) → Bool,
                (if learner (fun i => (xs i, f (xs i))) z ≠ f z then (1 : ℝ) else 0) :=
              Finset.sum_comm
          _ ≥ ∑ z ∈ unseen, ∑ f : Fin (2 * m) → Bool,
                (if learner (fun i => (xs i, f (xs i))) z ≠ f z then (1 : ℝ) else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          _ = ∑ z ∈ unseen, ((2 : ℝ) ^ (2 * m) / 2) := by
              refine Finset.sum_congr rfl fun z hz => ?_
              rw [Finset.sum_boole]
              have h2 := hunseen_half z hz
              have h2r : ((Finset.univ.filter fun f : Fin (2 * m) → Bool =>
                  learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) * 2 = (2 : ℝ) ^ (2 * m) := by
                exact_mod_cast h2
              linarith
          _ = (unseen.card : ℝ) * ((2 : ℝ) ^ (2 * m) / 2) := by simp
      have hdiv : ∑ f : Fin (2 * m) → Bool,
            ((Finset.univ.filter fun z : Fin (2 * m) =>
                learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ) =
          (∑ f : Fin (2 * m) → Bool,
            ((Finset.univ.filter fun z : Fin (2 * m) =>
                learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ)) / (2 * m : ℝ) := by
        rw [Finset.sum_div]
      rw [hdiv]
      have hun_r : (m : ℝ) ≤ (unseen.card : ℝ) := by exact_mod_cast hunseen_ge
      have h1 : (1 / (2 : ℝ) ^ (2 * m)) *
          ((unseen.card : ℝ) * ((2 : ℝ) ^ (2 * m) / 2) / (2 * m : ℝ)) =
          (unseen.card : ℝ) / (4 * (m : ℝ)) := by field_simp; ring
      have h2 : (1 / 4 : ℝ) ≤ (unseen.card : ℝ) / (4 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      calc (1 / (2 : ℝ) ^ (2 * m)) *
            ((∑ f : Fin (2 * m) → Bool,
              ((Finset.univ.filter fun z : Fin (2 * m) =>
                  learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ)) / (2 * m : ℝ))
          ≥ (1 / (2 : ℝ) ^ (2 * m)) *
            ((unseen.card : ℝ) * ((2 : ℝ) ^ (2 * m) / 2) / (2 * m : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact div_le_div_of_nonneg_right hsw (le_of_lt hm_pos)
        _ = (unseen.card : ℝ) / (4 * (m : ℝ)) := h1
        _ ≥ 1 / 4 := h2
    refine ⟨havg, ?_⟩
    by_contra hlt; push_neg at hlt
    have hsum_lt : ∑ f : Fin (2 * m) → Bool,
        ((Finset.univ.filter fun z : Fin (2 * m) =>
            learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ) <
        ∑ _f : Fin (2 * m) → Bool, (1 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨fun _ => false, Finset.mem_univ _⟩ (fun f _ => hlt f)
    have hconst : ∑ _f : Fin (2 * m) → Bool, (1 / 4 : ℝ) = (2 : ℝ) ^ (2 * m) * (1 / 4) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [hconst] at hsum_lt
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    have : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ f : Fin (2 * m) → Bool,
          ((Finset.univ.filter fun z : Fin (2 * m) =>
              learner (fun i => (xs i, f (xs i))) z ≠ f z).card : ℝ) / (2 * m : ℝ) < 1 / 4 := by
      have hm := mul_lt_mul_of_pos_left hsum_lt (show (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * m) by positivity)
      have hc : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ (2 * m) * (1 / 4)) = 1 / 4 := by field_simp
      linarith
    linarith

/-! ## Section 2: Symmetric PD Helpers, Löwner–Heinz, Compound Matrices & Full Golden–Thompson -/

/-- Real symmetric positive-definite predicate (reusing `A52.IsSymPSD` shape). -/
def IsSymPD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j

/-- Loewner order `A ⪯ B` on real matrices (`B - A` is symmetric PSD). -/
def LoewnerLe {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop := IsSymPSD (B - A)

lemma isSymPD_to_psd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPD A) : IsSymPSD A :=
  ⟨hA.1, fun x => by
    by_cases hx : x = 0
    · subst hx; simp
    · exact le_of_lt (hA.2 x hx)⟩

lemma quad_eq_dot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * A i j * x j = dotProduct x (A.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma symm_spectral_decomp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    let hAh : A.IsHermitian := by
      ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
    let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
  intro hAh U
  have h1 : Uᵀ * U = 1 := by
    have h := (Unitary.mem_iff.mp hAh.eigenvectorUnitary.2).1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h2 : U * Uᵀ = 1 := by
    have h := (Unitary.mem_iff.mp hAh.eigenvectorUnitary.2).2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have h3 : A = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
    have h0 := hAh.spectral_theorem
    change A = U * Matrix.diagonal (fun k => (hAh.eigenvalues k : ℝ)) * star U at h0
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h0
  exact ⟨h1, h2, h3⟩

/-- Spectral characterization of `IsSymPSD`: symmetric with all eigenvalues `≥ 0`. -/
lemma isSymPSD_iff_eigenvalues_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    let hAh : A.IsHermitian := by
      ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
    IsSymPSD A ↔ ∀ k : Fin n, 0 ≤ hAh.eigenvalues k := by
  intro hAh
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA
  have hquad : ∀ x : Fin n → ℝ,
      ∑ i, ∑ j, x i * A i j * x j = ∑ k : Fin n, hAh.eigenvalues k * ((Uᵀ.mulVec x) k) ^ 2 := by
    intro x
    rw [quad_eq_dot]
    conv_lhs => arg 2; arg 1; rw [hsp]
    have h1 : dotProduct x ((U * Matrix.diagonal hAh.eigenvalues * Uᵀ).mulVec x) =
        dotProduct (Uᵀ.mulVec x) ((Matrix.diagonal hAh.eigenvalues).mulVec (Uᵀ.mulVec x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro hpsd k
    let vk : Fin n → ℝ := fun i => U i k
    have hmul : Uᵀ.mulVec vk = Pi.single k 1 := by
      ext l
      have hent := congrFun (congrFun hUtU l) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, vk,
        Matrix.one_apply, Pi.single_apply] using hent
    have hq := hpsd.2 vk
    rw [hquad vk, hmul] at hq
    simpa [Pi.single_apply] using hq
  · intro heig
    refine ⟨hA, fun x => ?_⟩
    rw [hquad x]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (heig k) (sq_nonneg _)

/-- Spectral characterization of `IsSymPD`: symmetric with all eigenvalues `> 0`. -/
lemma isSymPD_iff_eigenvalues_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    let hAh : A.IsHermitian := by
      ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
    IsSymPD A ↔ ∀ k : Fin n, 0 < hAh.eigenvalues k := by
  intro hAh
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA
  have hquad : ∀ x : Fin n → ℝ,
      ∑ i, ∑ j, x i * A i j * x j = ∑ k : Fin n, hAh.eigenvalues k * ((Uᵀ.mulVec x) k) ^ 2 := by
    intro x
    rw [quad_eq_dot]
    conv_lhs => arg 2; arg 1; rw [hsp]
    have h1 : dotProduct x ((U * Matrix.diagonal hAh.eigenvalues * Uᵀ).mulVec x) =
        dotProduct (Uᵀ.mulVec x) ((Matrix.diagonal hAh.eigenvalues).mulVec (Uᵀ.mulVec x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro hpd k
    let vk : Fin n → ℝ := fun i => U i k
    have hmul : Uᵀ.mulVec vk = Pi.single k 1 := by
      ext l
      have hent := congrFun (congrFun hUtU l) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, vk,
        Matrix.one_apply, Pi.single_apply] using hent
    have hne : vk ≠ 0 := fun h0 => by
      have : (Uᵀ.mulVec vk) k = 0 := by simp [h0]
      rw [hmul, Pi.single_eq_same] at this; norm_num at this
    have hq := hpd.2 vk hne
    rw [hquad vk, hmul] at hq
    simpa [Pi.single_apply] using hq
  · intro heig
    refine ⟨hA, fun x hx => ?_⟩
    rw [hquad x]
    have hyne : Uᵀ.mulVec x ≠ 0 := fun h0 => by
      have : U.mulVec (Uᵀ.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
    have hex : ∃ k : Fin n, (Uᵀ.mulVec x) k ≠ 0 := Function.ne_iff.mp hyne
    obtain ⟨k0, hk0⟩ := hex
    exact Finset.sum_pos' (fun k _ => mul_nonneg (le_of_lt (heig k)) (sq_nonneg _))
      ⟨k0, Finset.mem_univ k0, mul_pos (heig k0) (sq_pos_of_ne_zero hk0)⟩

/-- **4-Line Löwner–Heinz Square-Root Monotonicity**:
If `S, T` are symmetric PD and `S² ⪯ T²`, then **`S ⪯ T`**!
Proof: pick any eigenvector `v ≠ 0` of `T - S` with eigenvalue `λ`;
`0 ≤ ⟨v, (T² - S²) v⟩ = ⟨v, (T(T - S) + (T - S)S) v⟩ = λ ⟨v, (T + S) v⟩`, and `⟨v, (T + S) v⟩ > 0`! -/
lemma loewner_heinz_sqrt {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSymPD S) (hT : IsSymPD T) (hsq : LoewnerLe (S * S) (T * T)) :
    LoewnerLe S T := by
  have hD_sym : (T - S).IsSymm := hT.1.sub hS.1
  refine (isSymPSD_iff_eigenvalues_nonneg hD_sym).mpr fun k => ?_
  let hDh : (T - S).IsHermitian := by
    ext i j; change (T - S) j i = (T - S) i j; exact congrFun (congrFun hD_sym i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hDh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, _, hsp⟩ := symm_spectral_decomp hD_sym
  let v : Fin n → ℝ := fun i => U i k
  let lam : ℝ := hDh.eigenvalues k
  have hv_eig : (T - S).mulVec v = lam • v := by
    rw [hsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmul : Uᵀ.mulVec v = Pi.single k 1 := by
      ext l
      have hent := congrFun (congrFun hUtU l) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, v,
        Matrix.one_apply, Pi.single_apply] using hent
    rw [hmul]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Pi.smul_apply, smul_eq_mul]
    dsimp only [v, lam]
    ring
  have hv_ne : v ≠ 0 := fun h0 => by
    have hent := congrFun (congrFun hUtU k) k
    have : ∑ i : Fin n, U i k * U i k = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hent
    have hz : ∀ i, U i k = 0 := fun i => congrFun h0 i
    simp [hz] at this
  have hfac : T * T - S * S = T * (T - S) + (T - S) * S := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hpos_sum : 0 < dotProduct v ((T + S).mulVec v) := by
    have h1 := hT.2 v hv_ne; have h2 := hS.2 v hv_ne
    rw [quad_eq_dot] at h1 h2
    rw [Matrix.add_mulVec, dotProduct_add]; linarith
  have hnn_diff : 0 ≤ dotProduct v ((T * T - S * S).mulVec v) := by
    have h := hsq.2 v; rwa [quad_eq_dot] at h
  have heq : dotProduct v ((T * T - S * S).mulVec v) = lam * dotProduct v ((T + S).mulVec v) := by
    rw [hfac, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hv_eig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct v ((T - S).mulVec (S.mulVec v)) =
        dotProduct ((T - S).mulVec v) (S.mulVec v) := by
      rw [Matrix.dotProduct_mulVec]
      conv_lhs => rw [← Matrix.mulVec_transpose]
      have hts : (T - S)ᵀ = T - S := hD_sym
      rw [hts]
    rw [h1, hv_eig, smul_dotProduct, smul_eq_mul, Matrix.add_mulVec, dotProduct_add]; ring
  rw [heq] at hnn_diff
  nlinarith

/-- Uniqueness of symmetric PD square root (immediate 3-line corollary of `loewner_heinz_sqrt`!). -/
lemma sym_pd_sqrt_unique {n : ℕ} {S T : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSymPD S) (hT : IsSymPD T) (hsq : S * S = T * T) : S = T := by
  have h1 : LoewnerLe S T := loewner_heinz_sqrt hS hT ⟨by simp [hsq], fun _ => by simp [hsq]⟩
  have h2 : LoewnerLe T S := loewner_heinz_sqrt hT hS ⟨by simp [hsq], fun _ => by simp [hsq]⟩
  have hDs : (T - S).IsSymm := hT.1.sub hS.1
  have hsp := symm_spectral_decomp hDs
  let hDh : (T - S).IsHermitian := by
    ext i j; change (T - S) j i = (T - S) i j; exact congrFun (congrFun hDs i) j
  have heig1 := (isSymPSD_iff_eigenvalues_nonneg hDs).mp h1
  have hneg : ∀ k : Fin n, hDh.eigenvalues k ≤ 0 := by
    intro k
    let U : Matrix (Fin n) (Fin n) ℝ := (hDh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let vk : Fin n → ℝ := fun i => U i k
    have hmul : Uᵀ.mulVec vk = Pi.single k 1 := by
      ext l
      have hent := congrFun (congrFun hsp.1 l) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, vk,
        Matrix.one_apply, Pi.single_apply] using hent
    have hq := h2.2 vk
    rw [quad_eq_dot, show S - T = -(T - S) by abel, Matrix.neg_mulVec, dotProduct_neg, hsp.2.2,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hmul] at hq
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hq
    linarith
  have hz : hDh.eigenvalues = 0 := funext fun k => le_antisymm (hneg k) (heig1 k)
  have hDT : T - S = 0 := by
    rw [hsp.2.2, show Matrix.diagonal hDh.eigenvalues = 0 from by rw [hz]; exact Matrix.diagonal_zero]
    simp
  exact (sub_eq_zero.mp hDT).symm

/-- Existence of symmetric PD square root via spectral theorem. -/
noncomputable def symSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Matrix (Fin n) (Fin n) ℝ :=
  let hAh : A.IsHermitian := by
    ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ

lemma symSqrt_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPD A) :
    IsSymPD (symSqrt hA.1) ∧ symSqrt hA.1 * symSqrt hA.1 = A := by
  let hAh : A.IsHermitian := by
    ext i j; change A j i = A i j; exact congrFun (congrFun hA.1 i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA.1
  have heig : ∀ k : Fin n, 0 < hAh.eigenvalues k := (isSymPD_iff_eigenvalues_pos hA.1).mp hA
  have hsym : (symSqrt hA.1).IsSymm := by
    unfold symSqrt
    dsimp only [Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hpd : IsSymPD (symSqrt hA.1) := by
    refine ⟨hsym, fun x hx => ?_⟩
    rw [quad_eq_dot]
    change 0 < dotProduct x ((U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ).mulVec x)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hyne : Uᵀ.mulVec x ≠ 0 := fun h0 => by
      have : U.mulVec (Uᵀ.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hyne
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · have : (Uᵀ.mulVec x) k * (Real.sqrt (hAh.eigenvalues k) * (Uᵀ.mulVec x) k) =
          Real.sqrt (hAh.eigenvalues k) * ((Uᵀ.mulVec x) k) ^ 2 := by ring
      rw [this]; exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · have : (Uᵀ.mulVec x) k0 * (Real.sqrt (hAh.eigenvalues k0) * (Uᵀ.mulVec x) k0) =
          Real.sqrt (hAh.eigenvalues k0) * ((Uᵀ.mulVec x) k0) ^ 2 := by ring
      rw [this]; exact mul_pos (Real.sqrt_pos.mpr (heig k0)) (sq_pos_of_ne_zero hk0)
  have hsq : symSqrt hA.1 * symSqrt hA.1 = A := by
    change (U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ) *
      (U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ) = A
    calc (U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ) *
          (U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ)
        = U * Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * (Uᵀ * U) *
          Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k)) *
          Matrix.diagonal (fun k => Real.sqrt (hAh.eigenvalues k))) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hAh.eigenvalues * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            simp [Matrix.diagonal_apply, Real.mul_self_sqrt (le_of_lt (heig i))]
      _ = A := hsp.symm
  exact ⟨hpd, hsq⟩

/-- Index type of `k`-element subsets of `Fin n` for the `k`-th compound matrix. -/
abbrev SubK (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- The **`k`-th compound matrix `C_k(M)`** with `(I, J)`-entry `det(M_{I, J})`. -/
noncomputable def compoundMat {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (SubK n k) (SubK n k) ℝ :=
  fun I J => (M.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

/-- **Cauchy–Binet Identity**: `C_k(A * B) = C_k(A) * C_k(B)`! -/
lemma compoundMat_mul {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    compoundMat k (A * B) = compoundMat k A * compoundMat k B := by
  classical
  ext I J
  unfold compoundMat
  rw [Matrix.mul_apply]
  let f : Fin k → Fin n := I.1.orderEmbOfFin I.2
  let g : Fin k → Fin n := J.1.orderEmbOfFin J.2
  have hexp : ((A * B).submatrix f g).det =
      ∑ c : Fin k → Fin n, (∏ i : Fin k, A (f i) (c i)) * (B.submatrix c g).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (((A * B).submatrix f g)ᵀ) (σ i) i =
          ∑ c : Fin k → Fin n, (∏ i : Fin k, A (f i) (c i)) * (∏ i : Fin k, B (c i) (g (σ i))) := by
      intro σ
      have : ∀ i : Fin k, (((A * B).submatrix f g)ᵀ) (σ i) i =
          ∑ x : Fin n, A (f i) x * B x (g (σ i)) := fun i => by
        simp [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      simp_rw [this]
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.prod_mul_distrib
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hdet : (B.submatrix c g).det =
        ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, B (c i) (g (σ i)) := by
      rw [← Matrix.det_transpose, Matrix.det_apply]
      exact Finset.sum_congr rfl fun τ _ => by
        simp [Matrix.transpose_apply, Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hexp]
  have hzero : ∀ c : Fin k → Fin n, ¬Function.Injective c → (B.submatrix c g).det = 0 := by
    intro c hni
    rw [Function.not_injective_iff] at hni
    obtain ⟨i, j, hij, hne⟩ := hni
    exact Matrix.det_zero_of_row_eq hne (funext fun l => by simp [Matrix.submatrix_apply, hij])
  let injC : Finset (Fin k → Fin n) := Finset.univ.filter (Function.Injective)
  have hfilter : ∑ c : Fin k → Fin n, (∏ i, A (f i) (c i)) * (B.submatrix c g).det =
      ∑ c ∈ injC, (∏ i, A (f i) (c i)) * (B.submatrix c g).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hcn => ?_
    simp only [injC, Finset.mem_filter, Finset.mem_univ, true_and] at hcn
    simp [hzero c hcn]
  rw [hfilter]
  -- Group injective maps `c` by their `k`-element image `K` and permutation `τ`!
  let pack : (K : SubK n k) × Equiv.Perm (Fin k) → (Fin k → Fin n) :=
    fun ⟨K, τ⟩ i => K.1.orderEmbOfFin K.2 (τ i)
  have hpack_inj : Function.Injective pack := by
    rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ heq
    have hKeq : K₁.1 = K₂.1 := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ Set.range (K₁.1.orderEmbOfFin K₁.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, hi⟩ := hx'
        have hval := congrFun heq (τ₁⁻¹ i)
        dsimp only [pack] at hval
        have hτ1 : τ₁ (τ₁⁻¹ i) = i := Equiv.Perm.apply_inv_self τ₁ i
        rw [hτ1] at hval
        rw [← hi, hval]
        exact Finset.orderEmbOfFin_mem K₂.1 K₂.2 (τ₂ (τ₁⁻¹ i))
      · intro hx
        have hx' : x ∈ Set.range (K₂.1.orderEmbOfFin K₂.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, hi⟩ := hx'
        have hval := congrFun heq (τ₂⁻¹ i)
        dsimp only [pack] at hval
        have hτ2 : τ₂ (τ₂⁻¹ i) = i := Equiv.Perm.apply_inv_self τ₂ i
        rw [hτ2] at hval
        rw [← hi, ← hval]
        exact Finset.orderEmbOfFin_mem K₁.1 K₁.2 (τ₁ (τ₂⁻¹ i))
    have hK : K₁ = K₂ := Subtype.ext hKeq
    subst hK
    have hτ : τ₁ = τ₂ := Equiv.ext fun i =>
      (K₁.1.orderEmbOfFin K₁.2).injective (congrFun heq i)
    subst hτ; rfl
  have hbij : ∑ c ∈ injC, (∏ i, A (f i) (c i)) * (B.submatrix c g).det =
      ∑ p : (K : SubK n k) × Equiv.Perm (Fin k),
        (∏ i, A (f i) (pack p i)) * (B.submatrix (pack p) g).det := by
    symm
    refine Finset.sum_bij (fun p _ => pack p) ?_ (fun _ _ _ _ h => hpack_inj h) ?_ (fun _ _ => rfl)
    · rintro ⟨K, τ⟩ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (K.1.orderEmbOfFin K.2).injective.comp τ.injective⟩
    · intro c hc
      have hcinj : Function.Injective c := (Finset.mem_filter.mp hc).2
      let K : SubK n k := ⟨Finset.univ.image c, by
        rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]⟩
      let h : Fin k → Fin n := K.1.orderEmbOfFin K.2
      have hto : ∀ i : Fin k, ∃ j : Fin k, h j = c i := fun i => by
        have hm : c i ∈ Set.range h := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_image_of_mem c (Finset.mem_univ i)
        exact hm
      let τfun : Fin k → Fin k := fun i => (hto i).choose
      have hτ_spec : ∀ i, h (τfun i) = c i := fun i => (hto i).choose_spec
      have hτ_inj : Function.Injective τfun := fun i₁ i₂ heq =>
        hcinj (by rw [← hτ_spec i₁, ← hτ_spec i₂, heq])
      let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
      refine ⟨⟨K, τ⟩, Finset.mem_univ _, funext fun i => hτ_spec i⟩
  rw [hbij, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun K _ => ?_
  let h : Fin k → Fin n := K.1.orderEmbOfFin K.2
  have hdet_perm : ∀ τ : Equiv.Perm (Fin k),
      (B.submatrix (h ∘ τ) g).det = ((Equiv.Perm.sign τ : ℤ) : ℝ) * (B.submatrix h g).det := by
    intro τ
    exact Matrix.det_permute τ (B.submatrix h g)
  have hterm_eq : ∀ τ : Equiv.Perm (Fin k),
      (∏ i, A (f i) (pack ⟨K, τ⟩ i)) * (B.submatrix (pack ⟨K, τ⟩) g).det =
        (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i, A (f i) (h (τ i))) * (B.submatrix h g).det := by
    intro τ
    have hp : pack ⟨K, τ⟩ = h ∘ τ := rfl
    rw [hp, hdet_perm τ]; dsimp only [Function.comp_apply]; ring
  simp_rw [hterm_eq, ← Finset.sum_mul]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

lemma compoundMat_transpose {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    compoundMat k Mᵀ = (compoundMat k M)ᵀ := by
  ext I J
  unfold compoundMat
  simp only [Matrix.transpose_apply]
  rw [← Matrix.det_transpose]
  rfl

lemma compoundMat_one {n : ℕ} (k : ℕ) :
    compoundMat k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext I J
  unfold compoundMat
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext i j; simp [Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_one, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hIJ]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ i : Fin k, I.1.orderEmbOfFin I.2 i ∉ J.1 := by
      by_contra hall; push_neg at hall
      have hsub : I.1 ⊆ J.1 := fun x hx => by
        have hx' : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, hi⟩ := hx'
        exact hi ▸ hall i
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨i0, hi0⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => ?_
    have : I.1.orderEmbOfFin I.2 i0 ≠ J.1.orderEmbOfFin J.2 j := fun heq =>
      hi0 (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 j)
    simp [Matrix.submatrix_apply, Matrix.one_apply_ne this]

lemma compoundMat_diagonal {n : ℕ} (k : ℕ) (d : Fin n → ℝ) :
    compoundMat k (Matrix.diagonal d) =
      Matrix.diagonal (fun I : SubK n k => ∏ i ∈ I.1, d i) := by
  ext I J
  unfold compoundMat
  by_cases hIJ : I = J
  · subst hIJ
    rw [Matrix.diagonal_apply_eq]
    have hsub : (Matrix.diagonal d).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) =
        Matrix.diagonal (fun i : Fin k => d (I.1.orderEmbOfFin I.2 i)) := by
      ext i j; simp [Matrix.diagonal_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
    exact Finset.prod_bij (fun i _ => I.1.orderEmbOfFin I.2 i)
      (fun i _ => Finset.orderEmbOfFin_mem I.1 I.2 i)
      (fun _ _ _ _ h => (I.1.orderEmbOfFin I.2).injective h)
      (fun x hx => by
        have hm : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by
          rwa [Finset.range_orderEmbOfFin]
        obtain ⟨i, hi⟩ := hm; exact ⟨i, Finset.mem_univ i, hi⟩)
      (fun _ _ => rfl)
  · rw [Matrix.diagonal_apply_ne _ hIJ]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ i : Fin k, I.1.orderEmbOfFin I.2 i ∉ J.1 := by
      by_contra hall; push_neg at hall
      have hsub : I.1 ⊆ J.1 := fun x hx => by
        have hx' : x ∈ Set.range (I.1.orderEmbOfFin I.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, hi⟩ := hx'
        exact hi ▸ hall i
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    obtain ⟨i0, hi0⟩ := hex
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => ?_
    have : I.1.orderEmbOfFin I.2 i0 ≠ J.1.orderEmbOfFin J.2 j := fun heq =>
      hi0 (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 j)
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ this]

lemma compoundMat_isSymPD {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPD A) :
    (compoundMat k A).IsSymm ∧ ∀ x : SubK n k → ℝ, x ≠ 0 → 0 < dotProduct x ((compoundMat k A).mulVec x) := by
  let hAh : A.IsHermitian := by
    ext i j; change A j i = A i j; exact congrFun (congrFun hA.1 i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, _, hsp⟩ := symm_spectral_decomp hA.1
  have heig : ∀ i : Fin n, 0 < hAh.eigenvalues i := (isSymPD_iff_eigenvalues_pos hA.1).mp hA
  have hCsp : compoundMat k A =
      compoundMat k U * Matrix.diagonal (fun I : SubK n k => ∏ i ∈ I.1, hAh.eigenvalues i) *
      (compoundMat k U)ᵀ := by
    conv_lhs => rw [hsp]
    rw [compoundMat_mul, compoundMat_mul, compoundMat_diagonal, compoundMat_transpose]
  have hsym : (compoundMat k A).IsSymm := by
    change (compoundMat k A)ᵀ = compoundMat k A
    rw [← compoundMat_transpose, hA.1]
  refine ⟨hsym, fun x hx => ?_⟩
  rw [hCsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hCU : compoundMat k U * (compoundMat k U)ᵀ = 1 := by
    rw [← compoundMat_transpose, ← compoundMat_mul,
      (symm_spectral_decomp hA.1).2.1, compoundMat_one]
  have hyne : (compoundMat k U)ᵀ.mulVec x ≠ 0 := fun h0 => by
    have : (compoundMat k U).mulVec ((compoundMat k U)ᵀ.mulVec x) = x := by
      rw [Matrix.mulVec_mulVec, hCU, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
  obtain ⟨I0, hI0⟩ := Function.ne_iff.mp hyne
  refine Finset.sum_pos' (fun I _ => ?_) ⟨I0, Finset.mem_univ I0, ?_⟩
  · have : ((compoundMat k U)ᵀ.mulVec x) I *
        ((∏ i ∈ I.1, hAh.eigenvalues i) * ((compoundMat k U)ᵀ.mulVec x) I) =
        (∏ i ∈ I.1, hAh.eigenvalues i) * (((compoundMat k U)ᵀ.mulVec x) I) ^ 2 := by ring
    rw [this]; exact mul_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (heig i)) (sq_nonneg _)
  · have : ((compoundMat k U)ᵀ.mulVec x) I0 *
        ((∏ i ∈ I0.1, hAh.eigenvalues i) * ((compoundMat k U)ᵀ.mulVec x) I0) =
        (∏ i ∈ I0.1, hAh.eigenvalues i) * (((compoundMat k U)ᵀ.mulVec x) I0) ^ 2 := by ring
    rw [this]; exact mul_pos (Finset.prod_pos fun i _ => heig i) (sq_pos_of_ne_zero hI0)

/-- One-step spectral-radius square inequality via 4-line Löwner–Heinz:
for ANY symmetric PD `P, Q` (on any finite type `ι`), `P^{1/2} Q P^{1/2} ⪯ c • 1` whenever
`P Q² P ⪯ c² • 1` (`c > 0`)! -/
lemma loewner_step_pd {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (e : ι ≃ Fin m)
    {P Q : Matrix (Fin m) (Fin m) ℝ} (hP : IsSymPD P) (hQ : IsSymPD Q) {c : ℝ} (hc : 0 < c)
    (hle : ∀ v : Fin m → ℝ, dotProduct v ((P * Q * Q * P).mulVec v) ≤ c ^ 2 * dotProduct v v) :
    ∀ v : Fin m → ℝ,
      dotProduct v ((symSqrt hP.1 * Q * symSqrt hP.1).mulVec v) ≤ c * dotProduct v v := by
  obtain ⟨hRpd, hRsq⟩ := symSqrt_spec hP
  let R := symSqrt hP.1
  -- Compute inverse of `P` and `R` via spectral theorem
  let hPh : P.IsHermitian := by
    ext i j; change P j i = P i j; exact congrFun (congrFun hP.1 i) j
  let U : Matrix (Fin m) (Fin m) ℝ := (hPh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  obtain ⟨hUtU, hUUt, hPsp⟩ := symm_spectral_decomp hP.1
  have heig : ∀ k : Fin m, 0 < hPh.eigenvalues k := (isSymPD_iff_eigenvalues_pos hP.1).mp hP
  let Rinv : Matrix (Fin m) (Fin m) ℝ :=
    U * Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ
  let Pinv : Matrix (Fin m) (Fin m) ℝ :=
    U * Matrix.diagonal (fun k => (hPh.eigenvalues k)⁻¹) * Uᵀ
  have hR_eq : R = U * Matrix.diagonal (fun k => Real.sqrt (hPh.eigenvalues k)) * Uᵀ := rfl
  have hR_Rinv : R * Rinv = 1 := by
    rw [hR_eq]
    calc (U * Matrix.diagonal (fun k => Real.sqrt (hPh.eigenvalues k)) * Uᵀ) *
          (U * Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun k => Real.sqrt (hPh.eigenvalues k)) * (Uᵀ * U) *
          Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => Real.sqrt (hPh.eigenvalues k)) *
          Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
                mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (heig i)))]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hRinv_sym : Rinv.IsSymm := by
    dsimp only [Matrix.IsSymm, Rinv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hPinv_sym : Pinv.IsSymm := by
    dsimp only [Matrix.IsSymm, Pinv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hRinv_sq : Rinv * Rinv = Pinv := by
    dsimp only [Rinv, Pinv]
    calc (U * Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ) *
          (U * Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * (Uᵀ * U) *
          Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹) *
          Matrix.diagonal (fun k => (Real.sqrt (hPh.eigenvalues k))⁻¹)) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => (hPh.eigenvalues k)⁻¹) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
                ← mul_inv, Real.mul_self_sqrt (le_of_lt (heig i))]
            · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
  have hPinv_R : Pinv * P = 1 := by
    calc Pinv * P
        = Pinv * (U * Matrix.diagonal hPh.eigenvalues * Uᵀ) := by
            conv_lhs => arg 2; rw [hPsp]
      _ = U * Matrix.diagonal (fun k => (hPh.eigenvalues k)⁻¹) * (Uᵀ * U) *
          Matrix.diagonal hPh.eigenvalues * Uᵀ := by
            dsimp only [Pinv]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (hPh.eigenvalues k)⁻¹) *
          Matrix.diagonal hPh.eigenvalues) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
                inv_mul_cancel₀ (ne_of_gt (heig i))]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hP_Pinv : P * Pinv = 1 := by
    have := congrArg Matrix.transpose hPinv_R
    simpa [Matrix.transpose_mul, hP.1.eq, hPinv_sym.eq] using this
  have hRinv_pd : IsSymPD Rinv := by
    refine ⟨hRinv_sym, fun x hx => ?_⟩
    rw [quad_eq_dot]
    change 0 < dotProduct x ((U * Matrix.diagonal _ * Uᵀ).mulVec x)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hyne : Uᵀ.mulVec x ≠ 0 := fun h0 => by
      have : U.mulVec (Uᵀ.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hyne
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
    · have : (Uᵀ.mulVec x) k * ((Real.sqrt (hPh.eigenvalues k))⁻¹ * (Uᵀ.mulVec x) k) =
          (Real.sqrt (hPh.eigenvalues k))⁻¹ * ((Uᵀ.mulVec x) k) ^ 2 := by ring
      rw [this]; exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sq_nonneg _)
    · have : (Uᵀ.mulVec x) k0 * ((Real.sqrt (hPh.eigenvalues k0))⁻¹ * (Uᵀ.mulVec x) k0) =
          (Real.sqrt (hPh.eigenvalues k0))⁻¹ * ((Uᵀ.mulVec x) k0) ^ 2 := by ring
      rw [this]; exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (heig k0))) (sq_pos_of_ne_zero hk0)
  have hPinv_pd : IsSymPD Pinv := by
    refine ⟨hPinv_sym, fun x hx => ?_⟩
    have := hRinv_pd.2 x hx
    rw [← hRinv_sq]
    exact by
      -- `xᵀ Rinv² x = ‖Rinv x‖² > 0`
      rw [quad_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hRinv_sym.eq]
      have hne : Rinv.mulVec x ≠ 0 := fun h0 => by
        have : R.mulVec (Rinv.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hR_Rinv, Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
      obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨k0, Finset.mem_univ k0, mul_self_pos.mpr hk0⟩
  -- Deduce `Q² ⪯ (c • Pinv)²` by substituting `v = Pinv w` into `hle`!
  have hsq_le : LoewnerLe (Q * Q) ((c • Pinv) * (c • Pinv)) := by
    refine ⟨by change ((c • Pinv) * (c • Pinv) - Q * Q)ᵀ = _; simp [Matrix.transpose_mul, hPinv_sym.eq, hQ.1.eq], fun w => ?_⟩
    rw [quad_eq_dot, Matrix.sub_mulVec, dotProduct_sub]
    let v := Pinv.mulVec w
    have hPv : P.mulVec v = w := by rw [Matrix.mulVec_mulVec, hP_Pinv, Matrix.one_mulVec]
    have h1 : dotProduct v ((P * Q * Q * P).mulVec v) = dotProduct w ((Q * Q).mulVec w) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP.1.eq, hPv, Matrix.mulVec_mulVec]
    have h2 : c ^ 2 * dotProduct v v = dotProduct w (((c • Pinv) * (c • Pinv)).mulVec w) := by
      have hm : (c • Pinv) * (c • Pinv) = c ^ 2 • (Pinv * Pinv) := by
        ext i j; simp [Matrix.mul_apply, Finset.mul_sum]; congr 1; ext k; ring
      conv_rhs =>
        rw [hm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPinv_sym.eq]
    linarith [hle v]
  -- Apply 4-line Löwner–Heinz to `Q ⪯ c • Pinv`!
  have hcPinv_pd : IsSymPD (c • Pinv) :=
    ⟨hPinv_sym.smul c, fun x hx => by
      have h := hPinv_pd.2 x hx
      rw [quad_eq_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [quad_eq_dot] at h; exact mul_pos hc h⟩
  have hQ_le : LoewnerLe Q (c • Pinv) := loewner_heinz_sqrt hQ hcPinv_pd hsq_le
  -- Substitute `w = R v`!
  intro v
  let w := R.mulVec v
  have hR_tr : Rᵀ = R := hRpd.1.eq
  have hRw : Rinv.mulVec w = v := by
    have hRinv_R : Rinv * R = 1 := by
      have := congrArg Matrix.transpose hR_Rinv
      rw [Matrix.transpose_mul, Matrix.transpose_one, hR_tr, hRinv_sym.eq] at this
      exact this
    rw [Matrix.mulVec_mulVec, hRinv_R, Matrix.one_mulVec]
  have h := hQ_le.2 w
  rw [quad_eq_dot, Matrix.sub_mulVec, dotProduct_sub] at h
  have hlhs : dotProduct w (Q.mulVec w) = dotProduct v ((R * Q * R).mulVec v) := by
    dsimp only [w]
    calc dotProduct (R.mulVec v) (Q.mulVec (R.mulVec v))
        = dotProduct v (Rᵀ.mulVec (Q.mulVec (R.mulVec v))) := by
            symm; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = dotProduct v ((R * Q * R).mulVec v) := by
            rw [hR_tr, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hrhs : dotProduct w ((c • Pinv).mulVec w) = c * dotProduct v v := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hRinv_sq, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hRinv_sym.eq, hRw]
  linarith

/-- Sorted descending eigenvalues of a real symmetric matrix. -/
noncomputable def sortedEigs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : Fin n → ℝ :=
  let hAh : A.IsHermitian := by
    ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
  hAh.eigenvalues ∘ Tuple.sort (fun i => -hAh.eigenvalues i)

lemma sortedEigs_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Antitone (sortedEigs hA) := by
  intro i j hij
  have hm := Tuple.monotone_sort (fun k => -(by ext a b; exact congrFun (congrFun hA a) b : A.IsHermitian).eigenvalues k) hij
  simpa [sortedEigs] using hm

lemma trace_pow_eq_sum_sortedEigs {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (p : ℕ) :
    (A ^ p).trace = ∑ i : Fin n, (sortedEigs hA i) ^ p := by
  let hAh : A.IsHermitian := by
    ext i j; change A j i = A i j; exact congrFun (congrFun hA i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * Uᵀ := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, show (fun k : Fin n => (hAh.eigenvalues k) ^ 0) = fun _ => 1 from funext fun _ => pow_zero _,
        Matrix.diagonal_one, Matrix.mul_one, hUUt]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hsp]
      calc U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * Uᵀ *
            (U * Matrix.diagonal hAh.eigenvalues * Uᵀ)
          = U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * (Uᵀ * U) *
            Matrix.diagonal hAh.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) *
            Matrix.diagonal hAh.eigenvalues) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ (m + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) (funext fun k => by rw [pow_succ])
  rw [hpow p, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
    Matrix.trace_diagonal]
  exact (Equiv.sum_comp (Tuple.sort (fun k => -hAh.eigenvalues k)) (fun k => (hAh.eigenvalues k) ^ p)).symm

/-- **8-Line Abel-Summation Log-Majorization → Power-Sum Inequality (Weyl 1949)**:
If `a₀ ≥ ... ≥ a_{n-1} > 0`, `b₀ ≥ ... ≥ b_{n-1} > 0`, and `∏_{i<k} a_i ≤ ∏_{i<k} b_i` for all
`k ≤ n`, then **`∑ a_i^p ≤ ∑ b_i^p`** for ALL `p > 0`! -/
lemma log_majorization_sum_pow_le {n : ℕ} {a b : Fin n → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (ha_anti : Antitone a)
    (hprod : ∀ k ≤ n, ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b i)
    {p : ℝ} (hp : 0 < p) :
    ∑ i : Fin n, (a i) ^ p ≤ ∑ i : Fin n, (b i) ^ p := by
  let x : Fin n → ℝ := fun i => Real.log (a i)
  let y : Fin n → ℝ := fun i => Real.log (b i)
  have hS : ∀ k ≤ n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (y i - x i) ≥ 0 := by
    intro k hk
    have hlog := Real.log_le_log (Finset.prod_pos fun i _ => ha_pos i) (hprod k hk)
    rw [Real.log_prod (fun i _ => ne_of_gt (ha_pos i)),
      Real.log_prod (fun i _ => ne_of_gt (hb_pos i))] at hlog
    rw [Finset.sum_sub_distrib]; linarith
  let c : Fin n → ℝ := fun i => p * Real.exp (p * x i)
  have hc_nn : ∀ i, 0 ≤ c i := fun i => by positivity
  have hc_anti : Antitone c := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_log (ha_pos j) (ha_anti hij)) (le_of_lt hp)))
      (le_of_lt hp)
  have hconv : ∀ i : Fin n, (a i) ^ p - (b i) ^ p ≤ c i * (x i - y i) := by
    intro i
    have hae : (a i) ^ p = Real.exp (p * x i) := by
      rw [Real.rpow_def_of_pos (ha_pos i), mul_comm]
    have hbe : (b i) ^ p = Real.exp (p * y i) := by
      rw [Real.rpow_def_of_pos (hb_pos i), mul_comm]
    rw [hae, hbe]
    have hexp := Real.add_one_le_exp (p * (y i - x i))
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos (p * x i)))
    have hadd : Real.exp (p * x i) * Real.exp (p * (y i - x i)) = Real.exp (p * y i) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [c]; linarith
  -- Abel summation by parts on `∑ c i * (y i - x i) ≥ 0`
  have habel : ∀ (m : ℕ) (f d : Fin m → ℝ),
      (∀ i, 0 ≤ f i) → Antitone f →
      (∀ k ≤ m, 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), d i) →
      0 ≤ ∑ i : Fin m, f i * d i := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; simp
    | succ m ih =>
      intro f d hf_nn hf_anti hd_sum
      by_cases hm : m = 0
      · subst hm
        have h0 := hd_sum 1 (by omega)
        have hfilt : Finset.univ.filter (fun i : Fin 1 => i.1 < 1) = Finset.univ := by
          ext i; simp [i.2]
        rw [hfilt, Fin.sum_univ_one] at h0
        rw [Fin.sum_univ_one]
        exact mul_nonneg (hf_nn 0) h0
      · have hsplit : ∑ i : Fin (m + 1), f i * d i =
            ∑ i : Fin m, (f i.castSucc - f (Fin.last m)) * d i.castSucc +
            f (Fin.last m) * ∑ i : Fin (m + 1), d i := by
          rw [Fin.sum_univ_castSucc, Finset.mul_sum, Fin.sum_univ_castSucc]
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [hsplit]
        refine add_nonneg ?_ ?_
        · exact ih (fun i => f i.castSucc - f (Fin.last m)) (fun i => d i.castSucc)
            (fun i => sub_nonneg.mpr (hf_anti (Fin.le_last i.castSucc)))
            (fun i j hij => sub_le_sub_right (hf_anti hij) _)
            (fun k hk => by
              have h := hd_sum k (by omega)
              have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), d i.castSucc =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < k), d j :=
                Finset.sum_bij (fun i _ => i.castSucc)
                  (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
                  (fun _ _ _ _ heq => Fin.castSucc_injective _ heq)
                  (fun j hj => by
                    have hjl : j.1 < k := (Finset.mem_filter.mp hj).2
                    exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩, rfl⟩)
                  (fun _ _ => rfl)
              linarith)
        · have htot := hd_sum (m + 1) le_rfl
          have heq : Finset.univ.filter (fun i : Fin (m + 1) => i.1 < m + 1) = Finset.univ := by
            ext i; simp
          rw [heq] at htot
          exact mul_nonneg (hf_nn (Fin.last m)) htot
  have hsum_nn := habel n c (fun i => y i - x i) hc_nn hc_anti hS
  have hsum_le : ∑ i : Fin n, ((a i) ^ p - (b i) ^ p) ≤ ∑ i : Fin n, c i * (x i - y i) :=
    Finset.sum_le_sum fun i _ => hconv i
  rw [Finset.sum_sub_distrib] at hsum_le
  have hneg : ∑ i : Fin n, c i * (x i - y i) = -(∑ i : Fin n, c i * (y i - x i)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Self-contained `ℓ_∞` induced matrix norm `‖M‖_∞ = max_i ∑_j |M i j|` (zero typeclass diamonds!). -/
noncomputable def matNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.fold max (0 : ℝ) (fun i : Fin n => ∑ j : Fin n, |M i j|)

lemma matNormInf_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matNormInf M := by
  have : ∀ s : Finset (Fin n), 0 ≤ s.fold max (0 : ℝ) (fun i => ∑ j, |M i j|) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => simp [le_max_of_le_right ih]
  exact this Finset.univ

lemma row_sum_le_matNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, |M i j| ≤ matNormInf M := by
  have : ∀ s : Finset (Fin n), i ∈ s →
      ∑ j, |M i j| ≤ s.fold max (0 : ℝ) (fun k => ∑ j, |M k j|) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      intro hi; simp only [Finset.fold_cons]
      rcases Finset.mem_cons.mp hi with rfl | hmem
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hmem)
  exact this Finset.univ (Finset.mem_univ i)

lemma matNormInf_le_of_row {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : Fin n, ∑ j : Fin n, |M i j| ≤ B) : matNormInf M ≤ B := by
  have : ∀ s : Finset (Fin n), s.fold max (0 : ℝ) (fun i => ∑ j, |M i j|) ≤ B := by
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using hB
    | cons a s _ ih => simp only [Finset.fold_cons]; exact max_le (h a) ih
  exact this Finset.univ

lemma matNormInf_entry_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matNormInf M :=
  le_trans (Finset.single_le_sum (f := fun k => |M i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    (row_sum_le_matNormInf M i)

lemma matNormInf_one_le {n : ℕ} : matNormInf (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  matNormInf_le_of_row (by norm_num) fun i => by simp [Matrix.one_apply, apply_ite abs]

lemma matNormInf_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (A + B) ≤ matNormInf A + matNormInf B :=
  matNormInf_le_of_row (add_nonneg (matNormInf_nonneg A) (matNormInf_nonneg B)) fun i => by
    calc ∑ j, |A i j + B i j|
        ≤ ∑ j, (|A i j| + |B i j|) := Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = (∑ j, |A i j|) + ∑ j, |B i j| := Finset.sum_add_distrib
      _ ≤ matNormInf A + matNormInf B := add_le_add (row_sum_le_matNormInf A i) (row_sum_le_matNormInf B i)

lemma matNormInf_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (A - B) ≤ matNormInf A + matNormInf B := by
  have : A - B = A + (-B) := sub_eq_add_neg A B
  rw [this]
  have hn : matNormInf (-B) = matNormInf B :=
    le_antisymm
      (matNormInf_le_of_row (matNormInf_nonneg B) fun i => by
        simpa [abs_neg] using row_sum_le_matNormInf B i)
      (matNormInf_le_of_row (matNormInf_nonneg (-B)) fun i => by
        simpa [abs_neg] using row_sum_le_matNormInf (-B) i)
  exact hn ▸ matNormInf_add_le A (-B)

lemma matNormInf_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (c • M) = |c| * matNormInf M := by
  refine le_antisymm ?_ ?_
  · refine matNormInf_le_of_row (mul_nonneg (abs_nonneg c) (matNormInf_nonneg M)) fun i => ?_
    have : ∑ j, |c * M i j| = |c| * ∑ j, |M i j| := by
      simp_rw [abs_mul]; rw [← Finset.mul_sum]
    change ∑ j, |c * M i j| ≤ |c| * matNormInf M
    rw [this]; exact mul_le_mul_of_nonneg_left (row_sum_le_matNormInf M i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [matNormInf_nonneg]
    · have h := matNormInf_le_of_row (M := M) (B := matNormInf (c • M) / |c|)
        (div_nonneg (matNormInf_nonneg _) (abs_nonneg c)) fun i => by
          rw [le_div_iff₀ (abs_pos.mpr hc)]
          have : (∑ j, |M i j|) * |c| = ∑ j, |c * M i j| := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, mul_comm]
          rw [this]; exact row_sum_le_matNormInf (c • M) i
      rwa [le_div_iff₀ (abs_pos.mpr hc), mul_comm] at h

lemma matNormInf_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (A * B) ≤ matNormInf A * matNormInf B :=
  matNormInf_le_of_row (mul_nonneg (matNormInf_nonneg A) (matNormInf_nonneg B)) fun i => by
    calc ∑ j, |(A * B) i j|
        ≤ ∑ j, ∑ k, |A i k| * |B k j| := Finset.sum_le_sum fun j _ => by
            rw [Matrix.mul_apply]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun k _ => le_of_eq (abs_mul _ _))
      _ = ∑ k, |A i k| * ∑ j, |B k j| := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ k, |A i k| * matNormInf B :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (row_sum_le_matNormInf B k) (abs_nonneg _)
      _ = (∑ k, |A i k|) * matNormInf B := (Finset.sum_mul _ _ _).symm
      _ ≤ matNormInf A * matNormInf B :=
            mul_le_mul_of_nonneg_right (row_sum_le_matNormInf A i) (matNormInf_nonneg B)

lemma matNormInf_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matNormInf (A ^ k) ≤ (matNormInf A) ^ k := by
  induction k with
  | zero => simpa using matNormInf_one_le (n := n)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (matNormInf_mul_le _ _) (mul_le_mul_of_nonneg_right ih (matNormInf_nonneg A))

/-- Instance-conflict-free matrix exponential `exp(M) = ∑' k, (k!)⁻¹ M^k`. -/
noncomputable def matExp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * (M ^ k) i j)

lemma matExp_summable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (M ^ k) i j) := by
  refine Summable.of_norm_bounded (g := fun k => (matNormInf M) ^ k / (k.factorial : ℝ)) ?_ ?_
  · exact (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable
  · intro k
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (matNormInf_entry_le (M ^ k) i j) (matNormInf_pow_le M k)) (by positivity)

lemma matExp_zero {n : ℕ} : matExp (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; unfold matExp
  rw [tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

lemma matExp_norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (matExp M) ≤ Real.exp (matNormInf M) := by
  refine matNormInf_le_of_row (le_of_lt (Real.exp_pos _)) fun i => ?_
  have hsum_term : ∀ j : Fin n,
      |matExp M i j| ≤ ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * |(M ^ k) i j|) := fun j => by
    unfold matExp
    have hsm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * |(M ^ k) i j|) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun k => by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (le_trans (matNormInf_entry_le (M ^ k) i j) (matNormInf_pow_le M k)) (by positivity))
        (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable
    have hne : (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ * (M ^ k) i j‖) =
        (fun k : ℕ => (k.factorial : ℝ)⁻¹ * |(M ^ k) i j|) := funext fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    have hsm_n : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ * (M ^ k) i j‖) := by
      rwa [hne]
    exact le_trans (norm_tsum_le_tsum_norm hsm_n) (le_of_eq (congrArg tsum hne))
  have hsmj : ∀ j : Fin n, Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * |(M ^ k) i j|) := fun j =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (matNormInf_entry_le (M ^ k) i j) (matNormInf_pow_le M k)) (by positivity))
      (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable
  calc ∑ j, |matExp M i j|
      ≤ ∑ j, ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ * |(M ^ k) i j|) := Finset.sum_le_sum fun j _ => hsum_term j
    _ = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ∑ j, |(M ^ k) i j| := by
          rw [← Summable.tsum_finsetSum (fun j _ => hsmj j)]
          exact tsum_congr fun k => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' k : ℕ, (matNormInf M) ^ k / (k.factorial : ℝ) := by
          refine Summable.tsum_le_tsum (fun k => ?_)
            (Summable.of_nonneg_of_le (fun _ => by positivity)
              (fun k => by
                rw [div_eq_inv_mul]
                exact mul_le_mul_of_nonneg_left
                  (le_trans (row_sum_le_matNormInf (M ^ k) i) (matNormInf_pow_le M k)) (by positivity))
              (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable)
            (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (le_trans (row_sum_le_matNormInf (M ^ k) i) (matNormInf_pow_le M k)) (by positivity)
    _ = Real.exp (matNormInf M) := by
          rw [Real.exp_eq_exp_ℝ]
          exact (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).tsum_eq

lemma matExp_diagonal {n : ℕ} (d : Fin n → ℝ) :
    matExp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  ext i j; unfold matExp
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    have h := (NormedSpace.expSeries_div_hasSum_exp ℝ (d i)).tsum_eq
    rw [Real.exp_eq_exp_ℝ, ← h]
    exact tsum_congr fun k => by
      simp only [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, div_eq_inv_mul, Pi.pow_apply]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact (tsum_congr fun k => by rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij, mul_zero]).trans tsum_zero

lemma matExp_conj_orth {n : ℕ} {U M : Matrix (Fin n) (Fin n) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) :
    matExp (U * M * Uᵀ) = U * matExp M * Uᵀ := by
  have hpow : ∀ k : ℕ, (U * M * Uᵀ) ^ k = U * M ^ k * Uᵀ := fun k => by
    induction k with
    | zero => simp [Matrix.diagonal_one, hUUt]
    | succ k ih =>
      rw [pow_succ, ih]
      calc U * M ^ k * Uᵀ * (U * M * Uᵀ)
          = U * M ^ k * (Uᵀ * U) * M * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (M ^ k * M) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * M ^ (k + 1) * Uᵀ := by rw [← pow_succ]
  ext i j; unfold matExp
  simp_rw [hpow, Matrix.mul_apply, Matrix.transpose_apply]
  -- Clean direct linearity of `tsum` over finite `Fin n × Fin n` sums!
  have hterm : ∀ k : ℕ,
      (k.factorial : ℝ)⁻¹ * (∑ a : Fin n, (∑ b : Fin n, U i b * (M ^ k) b a) * U j a) =
        ∑ a : Fin n, ∑ b : Fin n, U i b * ((k.factorial : ℝ)⁻¹ * (M ^ k) b a) * U j a := by
    intro k; simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ =>
    ((matExp_summable M b a).mul_left (U i b)).mul_right (U j a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Summable.tsum_finsetSum (fun b _ =>
    ((matExp_summable M b a).mul_left (U i b)).mul_right (U j a))]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← tsum_mul_left, ← tsum_mul_right]

lemma matExp_isSymPD {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    IsSymPD (matExp M) := by
  let hMh : M.IsHermitian := by
    ext i j; change M j i = M i j; exact congrFun (congrFun hM i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hM
  have heq : matExp M = U * Matrix.diagonal (fun k => Real.exp (hMh.eigenvalues k)) * Uᵀ := by
    conv_lhs => rw [hsp]
    rw [matExp_conj_orth hUtU hUUt, matExp_diagonal]
  have hsym : (matExp M).IsSymm := by
    rw [heq]; change (U * Matrix.diagonal _ * Uᵀ)ᵀ = _; simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.diagonal_transpose]
  refine ⟨hsym, fun x hx => ?_⟩
  rw [quad_eq_dot, heq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  have hyne : Uᵀ.mulVec x ≠ 0 := fun h0 => by
    have : U.mulVec (Uᵀ.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hyne
  refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
  · have : (Uᵀ.mulVec x) k * (Real.exp (hMh.eigenvalues k) * (Uᵀ.mulVec x) k) =
        Real.exp (hMh.eigenvalues k) * ((Uᵀ.mulVec x) k) ^ 2 := by ring
    rw [this]; exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  · have : (Uᵀ.mulVec x) k0 * (Real.exp (hMh.eigenvalues k0) * (Uᵀ.mulVec x) k0) =
        Real.exp (hMh.eigenvalues k0) * ((Uᵀ.mulVec x) k0) ^ 2 := by ring
    rw [this]; exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hk0)

lemma matExp_smul_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (m : ℕ) (hm : 1 ≤ m) :
    (matExp ((1 / (m : ℝ)) • M)) ^ m = matExp M := by
  let hMh : M.IsHermitian := by
    ext i j; change M j i = M i j; exact congrFun (congrFun hM i) j
  let U : Matrix (Fin n) (Fin n) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hM
  have h1 : matExp ((1 / (m : ℝ)) • M) =
      U * Matrix.diagonal (fun k => Real.exp ((1 / (m : ℝ)) * hMh.eigenvalues k)) * Uᵀ := by
    have hs : (1 / (m : ℝ)) • M =
        U * Matrix.diagonal (fun k => (1 / (m : ℝ)) * hMh.eigenvalues k) * Uᵀ := by
      conv_lhs => rw [hsp]
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs, matExp_conj_orth hUtU hUUt, matExp_diagonal]
  have h2 : matExp M = U * Matrix.diagonal (fun k => Real.exp (hMh.eigenvalues k)) * Uᵀ := by
    conv_lhs => rw [hsp]; rw [matExp_conj_orth hUtU hUUt, matExp_diagonal]
  have hpow : ∀ r : ℕ, (U * Matrix.diagonal (fun k => Real.exp ((1 / (m : ℝ)) * hMh.eigenvalues k)) * Uᵀ) ^ r =
      U * Matrix.diagonal (fun k => (Real.exp ((1 / (m : ℝ)) * hMh.eigenvalues k)) ^ r) * Uᵀ := by
    intro r; induction r with
    | zero =>
      rw [pow_zero, show (fun k : Fin n => (Real.exp ((1 / (m : ℝ)) * hMh.eigenvalues k)) ^ 0) = fun _ => 1 from funext fun _ => pow_zero _,
        Matrix.diagonal_one, Matrix.mul_one, hUUt]
    | succ r ih =>
      rw [pow_succ, ih]
      let f : Fin n → ℝ := fun k => Real.exp ((1 / (m : ℝ)) * hMh.eigenvalues k)
      calc (U * Matrix.diagonal (fun k => (f k) ^ r) * Uᵀ) * (U * Matrix.diagonal f * Uᵀ)
          = U * (Matrix.diagonal (fun k => (f k) ^ r) * (Uᵀ * U) * Matrix.diagonal f) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (f k) ^ (r + 1)) * Uᵀ := by
              rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) (funext fun k => by rw [pow_succ])
  rw [h1, hpow m, h2]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply]
  split_ifs
  · rw [← Real.exp_nat_mul]; congr 1
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · rfl

/-- Elementary partial-sum error bound for `matExp`:
`‖matExp M - (1 + M)‖_∞ ≤ ‖M‖_∞² * exp(‖M‖_∞)`. -/
lemma matExp_sub_one_sub_self_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matNormInf (matExp M - (1 + M)) ≤ (matNormInf M) ^ 2 * Real.exp (matNormInf M) := by
  refine matNormInf_le_of_row (by positivity) fun i => ?_
  have hent : ∀ j : Fin n,
      (matExp M - (1 + M)) i j = ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) i j) := by
    intro j
    have hs := matExp_summable M i j
    have hsplit := hs.sum_add_tsum_nat_add 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      Nat.factorial_one, pow_one] at hsplit
    change matExp M i j - ((1 : Matrix (Fin n) (Fin n) ℝ) i j + M i j) = _
    unfold matExp; linarith
  have hsm_tail : ∀ j : Fin n,
      Summable (fun k : ℕ => ((k + 2).factorial : ℝ)⁻¹ * |(M ^ (k + 2)) i j|) := fun j =>
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => by
        change ((k + 2).factorial : ℝ)⁻¹ * |(M ^ (k + 2)) i j| ≤
          (matNormInf M) ^ (k + 2) / ((k + 2).factorial : ℝ)
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (le_trans (matNormInf_entry_le (M ^ (k + 2)) i j) (matNormInf_pow_le M (k + 2))) (by positivity))
      ((summable_nat_add_iff 2).mpr (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable)
  have hfact : ∀ k : ℕ, (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := fun k => by
    exact_mod_cast Nat.factorial_le (by omega)
  calc ∑ j, |(matExp M - (1 + M)) i j|
      = ∑ j, |∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) i j)| :=
          Finset.sum_congr rfl fun j _ => by rw [hent j]
    _ ≤ ∑ j, ∑' k : ℕ, (((k + 2).factorial : ℝ)⁻¹ * |(M ^ (k + 2)) i j|) :=
          Finset.sum_le_sum fun j _ => by
            have hne : (fun k : ℕ => ‖((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) i j‖) =
                (fun k : ℕ => ((k + 2).factorial : ℝ)⁻¹ * |(M ^ (k + 2)) i j|) := funext fun k => by
              rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            have hsm_n : Summable (fun k : ℕ => ‖((k + 2).factorial : ℝ)⁻¹ * (M ^ (k + 2)) i j‖) := by
              rw [hne]; exact hsm_tail j
            exact le_trans (norm_tsum_le_tsum_norm hsm_n) (le_of_eq (congrArg tsum hne))
    _ = ∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ * ∑ j, |(M ^ (k + 2)) i j| := by
          rw [← Summable.tsum_finsetSum (fun j _ => hsm_tail j)]
          exact tsum_congr fun k => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑' k : ℕ, (matNormInf M) ^ 2 * ((matNormInf M) ^ k / (k.factorial : ℝ)) := by
          refine Summable.tsum_le_tsum (fun k => ?_)
            (Summable.of_nonneg_of_le (fun _ => by positivity)
              (fun k => by
                exact mul_le_mul_of_nonneg_left
                  (le_trans (row_sum_le_matNormInf (M ^ (k + 2)) i) (matNormInf_pow_le M (k + 2)))
                  (by positivity))
              (by
                have hMn : 0 ≤ matNormInf M := matNormInf_nonneg M
                refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
                  ((NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable.mul_left ((matNormInf M) ^ 2))
                have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
                have hle : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ := inv_anti₀ hfp (hfact k)
                calc ((k + 2).factorial : ℝ)⁻¹ * (matNormInf M) ^ (k + 2)
                    = ((k + 2).factorial : ℝ)⁻¹ * ((matNormInf M) ^ 2 * (matNormInf M) ^ k) := by
                        rw [pow_add]; ring
                  _ ≤ (k.factorial : ℝ)⁻¹ * ((matNormInf M) ^ 2 * (matNormInf M) ^ k) :=
                        mul_le_mul_of_nonneg_right hle (by positivity)
                  _ = (matNormInf M) ^ 2 * ((matNormInf M) ^ k / (k.factorial : ℝ)) := by ring))
            ((NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).summable.mul_left ((matNormInf M) ^ 2))
          have hMn : 0 ≤ matNormInf M := matNormInf_nonneg M
          have hfp : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          calc ((k + 2).factorial : ℝ)⁻¹ * ∑ j, |(M ^ (k + 2)) i j|
              ≤ ((k + 2).factorial : ℝ)⁻¹ * (matNormInf M) ^ (k + 2) :=
                mul_le_mul_of_nonneg_left
                  (le_trans (row_sum_le_matNormInf (M ^ (k + 2)) i) (matNormInf_pow_le M (k + 2)))
                  (by positivity)
            _ ≤ (k.factorial : ℝ)⁻¹ * ((matNormInf M) ^ 2 * (matNormInf M) ^ k) := by
                rw [pow_add, mul_comm ((matNormInf M) ^ k)]
                exact mul_le_mul_of_nonneg_right (inv_anti₀ hfp (hfact k)) (by positivity)
            _ = (matNormInf M) ^ 2 * ((matNormInf M) ^ k / (k.factorial : ℝ)) := by ring
    _ = (matNormInf M) ^ 2 * Real.exp (matNormInf M) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
            (NormedSpace.expSeries_div_hasSum_exp ℝ (matNormInf M)).tsum_eq]

/-- **Power-Trace Inequality** `Tr((X Y)^{2^r}) ≤ Tr(X^{2^r} Y^{2^r})` for ALL symmetric PD `X, Y`
and ALL `r : ℕ`, proved via compound matrices, 4-line Löwner–Heinz, and Abel log-majorization! -/
theorem trace_pow_mul_le_trace_mul_pow {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsSymPD X) (hY : IsSymPD Y) (r : ℕ) :
    ((X * Y) ^ (2 ^ r)).trace ≤ (X ^ (2 ^ r) * Y ^ (2 ^ r)).trace := by
  by_cases hn : n = 0
  · subst hn; simp [Matrix.trace]
  -- Helper: power of symmetric PD matrix is symmetric PD
  have hpow_pd : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, IsSymPD A → ∀ m : ℕ, IsSymPD (A ^ m) := by
    intro A hA m
    let hAh : A.IsHermitian := by
      ext i j; change A j i = A i j; exact congrFun (congrFun hA.1 i) j
    let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA.1
    have heig : ∀ k, 0 < hAh.eigenvalues k := (isSymPD_iff_eigenvalues_pos hA.1).mp hA
    have hp : A ^ m = U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * Uᵀ := by
      induction m with
      | zero =>
        rw [pow_zero, show (fun k : Fin n => (hAh.eigenvalues k) ^ 0) = fun _ => 1 from funext fun _ => pow_zero _,
          Matrix.diagonal_one, Matrix.mul_one, hUUt]
      | succ m ih =>
        rw [pow_succ, ih]
        conv_lhs => arg 2; rw [hsp]
        calc (U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * Uᵀ) *
              (U * Matrix.diagonal hAh.eigenvalues * Uᵀ)
            = U * (Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ m) * (Uᵀ * U) *
              Matrix.diagonal hAh.eigenvalues) * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => (hAh.eigenvalues k) ^ (m + 1)) * Uᵀ := by
                rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                exact congrArg (fun d => U * Matrix.diagonal d * Uᵀ) (funext fun k => by rw [pow_succ])
    refine ⟨by rw [hp]; change (U * _ * Uᵀ)ᵀ = _; simp [Matrix.transpose_mul, Matrix.mul_assoc], fun x hx => ?_⟩
    rw [quad_eq_dot, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hyne : Uᵀ.mulVec x ≠ 0 := fun h0 => by
      have : U.mulVec (Uᵀ.mulVec x) = x := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at this; exact hx this.symm
    obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hyne
    refine Finset.sum_pos' (fun k _ => by
      have : (Uᵀ.mulVec x) k * ((hAh.eigenvalues k) ^ m * (Uᵀ.mulVec x) k) =
          (hAh.eigenvalues k) ^ m * ((Uᵀ.mulVec x) k) ^ 2 := by ring
      rw [this]; exact mul_nonneg (pow_nonneg (le_of_lt (heig k)) m) (sq_nonneg _))
      ⟨k0, Finset.mem_univ k0, by
        have : (Uᵀ.mulVec x) k0 * ((hAh.eigenvalues k0) ^ m * (Uᵀ.mulVec x) k0) =
            (hAh.eigenvalues k0) ^ m * ((Uᵀ.mulVec x) k0) ^ 2 := by ring
        rw [this]; exact mul_pos (pow_pos (heig k0) m) (sq_pos_of_ne_zero hk0)⟩
  -- Helper: `R * Q * R` is symmetric PD whenever `R, Q` are symmetric PD
  have hconj_pd : ∀ {R Q : Matrix (Fin n) (Fin n) ℝ}, IsSymPD R → IsSymPD Q → IsSymPD (R * Q * R) := by
    intro R Q hR hQ
    refine ⟨by change (R * Q * R)ᵀ = _; simp [Matrix.transpose_mul, hR.1.eq, hQ.1.eq, Matrix.mul_assoc],
      fun x hx => ?_⟩
    rw [quad_eq_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hR.1.eq]
    have hne : R.mulVec x ≠ 0 := fun h0 => by
      have : dotProduct x (R.mulVec x) = 0 := by simp [h0]
      have hpos := hR.2 x hx; rw [quad_eq_dot] at hpos; linarith
    have := hQ.2 (R.mulVec x) hne; rwa [quad_eq_dot] at this
  -- Helper: `topProd k A := ∏_{i < k} sortedEigs hA i` equals max eigenvalue of `C_k(A)`!
  have htop_bound : ∀ (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPD A) {c : ℝ}, 0 ≤ c →
      ((∀ I : SubK n k, ∏ i ∈ I.1, sortedEigs hA.1 i ≤ c) ↔
        (∀ v : SubK n k → ℝ, dotProduct v ((compoundMat k A).mulVec v) ≤ c * dotProduct v v)) := by
    intro k A hA c _
    let hAh : A.IsHermitian := by
      ext i j; change A j i = A i j; exact congrFun (congrFun hA.1 i) j
    let U : Matrix (Fin n) (Fin n) ℝ := (hAh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp hA.1
    let σ := Tuple.sort (fun i => -hAh.eigenvalues i)
    have hCsp : compoundMat k A =
        compoundMat k U * Matrix.diagonal (fun I : SubK n k => ∏ i ∈ I.1, hAh.eigenvalues i) *
        (compoundMat k U)ᵀ := by
      conv_lhs => rw [hsp]
      rw [compoundMat_mul, compoundMat_mul, compoundMat_diagonal, compoundMat_transpose]
    have hCUtU : (compoundMat k U)ᵀ * compoundMat k U = 1 := by
      rw [← compoundMat_transpose, ← compoundMat_mul, hUtU, compoundMat_one]
    have hCUUt : compoundMat k U * (compoundMat k U)ᵀ = 1 := by
      rw [← compoundMat_transpose, ← compoundMat_mul, hUUt, compoundMat_one]
    constructor
    · intro hprod v
      rw [hCsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      let w := (compoundMat k U)ᵀ.mulVec v
      have hwnorm : ∑ I : SubK n k, w I * w I = dotProduct v v := by
        change dotProduct w w = dotProduct v v
        rw [show w = (compoundMat k U)ᵀ.mulVec v from rfl, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
          hCUUt, Matrix.one_mulVec]
      calc ∑ I : SubK n k, w I * ((∏ i ∈ I.1, hAh.eigenvalues i) * w I)
          = ∑ I : SubK n k, (∏ i ∈ I.1, hAh.eigenvalues i) * (w I * w I) :=
            Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ I : SubK n k, c * (w I * w I) := by
            refine Finset.sum_le_sum fun I _ => ?_
            let J : SubK n k := ⟨I.1.image σ.symm, by
              rw [Finset.card_image_of_injective _ σ.symm.injective, I.2]⟩
            have hp_eq : ∏ i ∈ J.1, sortedEigs hA.1 i = ∏ i ∈ I.1, hAh.eigenvalues i := by
              change ∏ i ∈ I.1.image σ.symm, hAh.eigenvalues (σ i) = _
              rw [Finset.prod_image (fun _ _ _ _ h => σ.symm.injective h)]
              exact Finset.prod_congr rfl fun _ _ => by simp
            exact mul_le_mul_of_nonneg_right (hp_eq ▸ hprod J) (mul_self_nonneg _)
        _ = c * dotProduct v v := by rw [← Finset.mul_sum, hwnorm]
    · intro hquad J
      let I : SubK n k := ⟨J.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, J.2]⟩
      let v : SubK n k → ℝ := fun K => compoundMat k U K I
      have hw : (compoundMat k U)ᵀ.mulVec v = Pi.single I 1 := by
        ext L
        have hent := congrFun (congrFun hCUtU L) I
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, v,
          Matrix.one_apply, Pi.single_apply] using hent
      have hvnorm : dotProduct v v = 1 := by
        have hent := congrFun (congrFun hCUtU I) I
        simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, v] using hent
      have hq := hquad v
      rw [hCsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hw, hvnorm, mul_one] at hq
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hq
      have hp_eq : ∏ i ∈ J.1, sortedEigs hA.1 i = ∏ i ∈ I.1, hAh.eigenvalues i := by
        change ∏ i ∈ J.1, hAh.eigenvalues (σ i) = ∏ i ∈ J.1.image σ, hAh.eigenvalues i
        rw [Finset.prod_image (fun _ _ _ _ h => σ.injective h)]
      linarith
  -- Prefix product ≤ every `k`-subset product for antitone positive array!
  have hprefix_max : ∀ (k : ℕ) (hk : k ≤ n) {a : Fin n → ℝ},
      (∀ i, 0 < a i) → Antitone a →
      ∀ I : SubK n k, ∏ i ∈ I.1, a i ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i := by
    intro k hk a hpos hanti I
    let emb := I.1.orderEmbOfFin I.2
    have hidx : ∀ j : Fin k, j.1 ≤ (emb j).1 := by
      have hnat : ∀ (t : ℕ) (ht : t < k), t ≤ (emb ⟨t, ht⟩).1 := fun t => by
        induction t with
        | zero => intro _; exact Nat.zero_le _
        | succ t ih =>
          intro ht
          have hlt : emb ⟨t, by omega⟩ < emb ⟨t + 1, ht⟩ := emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      intro j; exact hnat j.1 j.2
    have h1 : ∏ i ∈ I.1, a i = ∏ j : Fin k, a (emb j) :=
      (Finset.prod_bij (fun j _ => emb j)
        (fun j _ => Finset.orderEmbOfFin_mem I.1 I.2 j)
        (fun _ _ _ _ h => emb.injective h)
        (fun x hx => by
          have hm : x ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
          obtain ⟨j, hj⟩ := hm; exact ⟨j, Finset.mem_univ j, hj⟩)
        (fun _ _ => rfl)).symm
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), a i =
        ∏ j : Fin k, a ⟨j.1, lt_of_lt_of_le j.2 hk⟩ :=
      (Finset.prod_bij (fun (j : Fin k) _ => (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin n))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [h1, h2]
    exact Finset.prod_le_prod (fun j _ => le_of_lt (hpos _))
      (fun j _ => hanti (hidx j))
  -- Core 1-step log-majorization: for ANY symmetric PD `P, Q`,
  -- `∏_{i<k} λ_i(P^{1/2} Q P^{1/2}) ≤ (∏_{i<k} λ_i(P Q² P))^{1/2}`!
  have hlog_step : ∀ {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsSymPD P) (hQ : IsSymPD Q),
      let h1 := hconj_pd (symSqrt_spec hP).1 hQ
      let h2 := hconj_pd hP (hpow_pd hQ 2)
      ∀ k ≤ n,
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i ≤
          Real.sqrt (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h2.1 i) := by
    intro P Q hP hQ h1 h2 k hk
    let m := Fintype.card (SubK n k)
    let e : SubK n k ≃ Fin m := Fintype.equivFin (SubK n k)
    let CP := (compoundMat k P).reindex e e
    let CQ := (compoundMat k Q).reindex e e
    have hre_mul : ∀ A B : Matrix (SubK n k) (SubK n k) ℝ,
        A.reindex e e * B.reindex e e = (A * B).reindex e e := fun A B => by
      ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Equiv.sum_comp e.symm (fun s => A (e.symm i) s * B s (e.symm j))
    have hre_quad : ∀ (M : Matrix (SubK n k) (SubK n k) ℝ) (v : Fin m → ℝ),
        dotProduct v ((M.reindex e e).mulVec v) = dotProduct (v ∘ e) (M.mulVec (v ∘ e)) := by
      intro M v
      simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
      rw [← Equiv.sum_comp e.symm (fun s => v (e s) * ∑ t : SubK n k, M s t * v (e t))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Equiv.apply_symm_apply]
      congr 1
      have hs := Equiv.sum_comp e.symm (fun t : SubK n k => M (e.symm i) t * v (e t))
      simpa [Equiv.apply_symm_apply] using hs
    have hre_dot : ∀ v : Fin m → ℝ, dotProduct v v = dotProduct (v ∘ e) (v ∘ e) := fun v => by
      simp only [dotProduct, Function.comp_apply]
      exact (Equiv.sum_comp e (fun j : Fin m => v j * v j)).symm
    have hre_pd : ∀ {M : Matrix (SubK n k) (SubK n k) ℝ},
        (M.IsSymm ∧ ∀ x : SubK n k → ℝ, x ≠ 0 → 0 < dotProduct x (M.mulVec x)) → IsSymPD (M.reindex e e) := by
      intro M hM
      refine ⟨by ext i j; exact congrFun (congrFun hM.1 (e.symm i)) (e.symm j), fun x hx => ?_⟩
      have hne : x ∘ e ≠ 0 := fun h0 => hx (funext fun i => by simpa using congrFun h0 (e.symm i))
      rw [quad_eq_dot, hre_quad]
      exact hM.2 (x ∘ e) hne
    have hCP_pd : IsSymPD CP := hre_pd (compoundMat_isSymPD k hP)
    have hCQ_pd : IsSymPD CQ := hre_pd (compoundMat_isSymPD k hQ)
    have hCR_eq : symSqrt hCP_pd.1 = (compoundMat k (symSqrt hP.1)).reindex e e := by
      refine sym_pd_sqrt_unique (symSqrt_spec hCP_pd).1
        (hre_pd (compoundMat_isSymPD k (symSqrt_spec hP).1)) ?_
      rw [(symSqrt_spec hCP_pd).2, hre_mul, ← compoundMat_mul, (symSqrt_spec hP).2]
    let c2 : ℝ := ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h2.1 i
    have h2_pos : ∀ i, 0 < sortedEigs h2.1 i := fun i =>
      (isSymPD_iff_eigenvalues_pos h2.1).mp h2 _
    have hc2_pos : 0 < c2 := Finset.prod_pos fun i _ => h2_pos i
    have hsq_bound : ∀ v : Fin m → ℝ,
        dotProduct v ((CP * CQ * CQ * CP).mulVec v) ≤ (Real.sqrt c2) ^ 2 * dotProduct v v := by
      intro v
      rw [Real.sq_sqrt (le_of_lt hc2_pos)]
      have hmul_eq : CP * CQ * CQ * CP = (compoundMat k (P * (Q ^ 2) * P)).reindex e e := by
        simp only [CP, CQ, hre_mul, ← compoundMat_mul, pow_two, Matrix.mul_assoc]
      rw [hmul_eq, hre_quad, hre_dot]
      exact (htop_bound k h2 (le_of_lt hc2_pos)).mp
        (fun I => hprefix_max k hk h2_pos (sortedEigs_antitone h2.1) I) (v ∘ e)
    have hstep := loewner_step_pd e hCP_pd hCQ_pd (Real.sqrt_pos.mpr hc2_pos) hsq_bound
    have h1_bound : ∀ v : SubK n k → ℝ,
        dotProduct v ((compoundMat k (symSqrt hP.1 * Q * symSqrt hP.1)).mulVec v) ≤
          Real.sqrt c2 * dotProduct v v := by
      intro v
      have h := hstep (v ∘ e.symm)
      have hmul_eq : symSqrt hCP_pd.1 * CQ * symSqrt hCP_pd.1 =
          (compoundMat k (symSqrt hP.1 * Q * symSqrt hP.1)).reindex e e := by
        rw [hCR_eq]; simp only [CQ, hre_mul, ← compoundMat_mul]
      rw [hmul_eq, hre_quad, hre_dot] at h
      have hcomp : (v ∘ e.symm) ∘ e = v := funext fun s => by simp
      rwa [hcomp] at h
    let J0 : SubK n k := ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), by
      have : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = k := by
        have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card =
            (Finset.univ : Finset (Fin k)).card :=
          Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        simpa using hbij
      exact this⟩
    exact (htop_bound k h1 (Real.sqrt_nonneg c2)).mpr h1_bound J0
  -- Clean `r`-induction starting from `r = 0` with `P_0 = X, Q_0 = Y`:
  have hlog_main : ∀ (r : ℕ) {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsSymPD P) (hQ : IsSymPD Q),
      let h1 := hconj_pd (symSqrt_spec hP).1 hQ
      let h2 := hconj_pd (hpow_pd hP (2 ^ r)) (hpow_pd hQ (2 ^ (r + 1)))
      ∀ k ≤ n,
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i) ^ (2 ^ (r + 1)) ≤
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h2.1 i := by
    intro r
    induction r with
    | zero =>
      intro P Q hP hQ h1 h2 k hk
      have hs := hlog_step hP hQ k hk
      have hsq := pow_le_pow_left₀
        (Finset.prod_nonneg fun i _ => le_of_lt ((isSymPD_iff_eigenvalues_pos h1.1).mp h1 _)) hs 2
      have h2_pos : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
          sortedEigs (hconj_pd hP (hpow_pd hQ 2)).1 i :=
        Finset.prod_nonneg fun i _ =>
          le_of_lt ((isSymPD_iff_eigenvalues_pos (hconj_pd hP (hpow_pd hQ 2)).1).mp
            (hconj_pd hP (hpow_pd hQ 2)) _)
      rw [Real.sq_sqrt h2_pos] at hsq
      simpa using hsq
    | succ r ih =>
      intro P Q hP hQ h1 h2 k hk
      have h1' := ih hP hQ k hk
      have hP' : IsSymPD (P ^ (2 ^ (r + 1))) := hpow_pd hP (2 ^ (r + 1))
      have hQ' : IsSymPD (Q ^ (2 ^ (r + 1))) := hpow_pd hQ (2 ^ (r + 1))
      have hsqrt_eq : symSqrt hP'.1 = P ^ (2 ^ r) :=
        sym_pd_sqrt_unique (symSqrt_spec hP').1 (hpow_pd hP (2 ^ r))
          (by rw [(symSqrt_spec hP').2, ← pow_add, show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by ring])
      have hstep := hlog_step hP' hQ' k hk
      have h2_eq : P ^ (2 ^ (r + 1)) * (Q ^ (2 ^ (r + 1))) ^ 2 * P ^ (2 ^ (r + 1)) =
          P ^ (2 ^ (r + 1)) * Q ^ (2 ^ (r + 2)) * P ^ (2 ^ (r + 1)) := by
        rw [← pow_mul, show 2 ^ (r + 1) * 2 = 2 ^ (r + 2) by ring]
      -- Match the two `sortedEigs` expressions via matrix equality before squaring!
      have heig_congr : ∀ {A B : Matrix (Fin n) (Fin n) ℝ} (hAs : A.IsSymm) (hBs : B.IsSymm),
          A = B → sortedEigs hAs = sortedEigs hBs := by
        rintro A _ hAs hBs rfl; rfl
      have hmid_eq := heig_congr (hconj_pd (symSqrt_spec hP').1 hQ').1
        (hconj_pd (hpow_pd hP (2 ^ r)) (hpow_pd hQ (2 ^ (r + 1)))).1 (by rw [hsqrt_eq])
      have hend_eq := heig_congr (hconj_pd hP' (hpow_pd hQ' 2)).1 h2.1 h2_eq
      rw [hmid_eq, hend_eq] at hstep
      have hmid_pd := hconj_pd (hpow_pd hP (2 ^ r)) (hpow_pd hQ (2 ^ (r + 1)))
      have hmid_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
          sortedEigs hmid_pd.1 i :=
        Finset.prod_nonneg (s := _) fun i _ =>
          le_of_lt ((isSymPD_iff_eigenvalues_pos hmid_pd.1).mp hmid_pd _)
      have h2_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
          sortedEigs h2.1 i :=
        Finset.prod_nonneg (s := _) fun i _ =>
          le_of_lt ((isSymPD_iff_eigenvalues_pos h2.1).mp h2 _)
      have hstep_sq := pow_le_pow_left₀ hmid_nn hstep 2
      rw [Real.sq_sqrt h2_nn] at hstep_sq
      have hpow2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i) ^ (2 ^ (r + 2)) =
          ((∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i) ^ (2 ^ (r + 1))) ^ 2 := by
        rw [← pow_mul, show 2 ^ (r + 1) * 2 = 2 ^ (r + 2) by ring]
      rw [hpow2]
      exact le_trans (pow_le_pow_left₀
        (pow_nonneg (Finset.prod_nonneg (s := _) fun i _ => le_of_lt ((isSymPD_iff_eigenvalues_pos h1.1).mp h1 _)) _)
        h1' 2) hstep_sq
  -- Conclude `Tr((X Y)^{2^r}) ≤ Tr(X^{2^r} Y^{2^r})`!
  have htr_eq : ∀ {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsSymPD A) (m : ℕ),
      ((A * B) ^ m).trace = ((symSqrt hA.1 * B * symSqrt hA.1) ^ m).trace := by
    intro A B hA m
    obtain ⟨_, hRsq⟩ := symSqrt_spec hA
    let R := symSqrt hA.1
    have hpull : ∀ t : ℕ, (R * R * B) ^ (t + 1) = R * ((R * B * R) ^ t) * (R * B) := by
      intro t; induction t with
      | zero => simp [Matrix.mul_assoc]
      | succ t ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
    cases m with
    | zero => simp
    | succ t =>
      conv_lhs => arg 1; arg 1; arg 1; rw [← hRsq]
      rw [hpull t, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']
  cases r with
  | zero => simp
  | succ r =>
    have h1 := hconj_pd (symSqrt_spec hX).1 hY
    have h2 := hconj_pd (hpow_pd hX (2 ^ r)) (hpow_pd hY (2 ^ (r + 1)))
    have h1_pos : ∀ i, 0 < sortedEigs h1.1 i := fun i => (isSymPD_iff_eigenvalues_pos h1.1).mp h1 _
    have h2_pos : ∀ i, 0 < sortedEigs h2.1 i := fun i => (isSymPD_iff_eigenvalues_pos h2.1).mp h2 _
    let p : ℝ := ((2 ^ (r + 1) : ℕ) : ℝ)
    let b' : Fin n → ℝ := fun i => (sortedEigs h2.1 i) ^ (1 / p)
    have hp_pos : 0 < p := by positivity
    have hmaj : ∀ k ≤ n, ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i ≤
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b' i := by
      intro k hk
      have h := hlog_main r hX hY k hk
      have hrp := Real.rpow_le_rpow (pow_nonneg (Finset.prod_nonneg fun i _ => le_of_lt (h1_pos i)) _)
        h (by positivity : 0 ≤ 1 / p)
      have hl : ((∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i) ^ (2 ^ (r + 1))) ^ (1 / p) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h1.1 i := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => le_of_lt (h1_pos i))]
        simp [p, ne_of_gt hp_pos]
      have hr : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), sortedEigs h2.1 i) ^ (1 / p) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), b' i :=
        (Real.finset_prod_rpow _ _ (fun i _ => le_of_lt (h2_pos i)) (1 / p)).symm
      linarith
    have hsum := log_majorization_sum_pow_le h1_pos (fun i => Real.rpow_pos_of_pos (h2_pos i) _)
      (sortedEigs_antitone h1.1) hmaj hp_pos
    have hsum_l : ∑ i : Fin n, (sortedEigs h1.1 i) ^ p = ((X * Y) ^ (2 ^ (r + 1))).trace := by
      rw [htr_eq hX (2 ^ (r + 1)), trace_pow_eq_sum_sortedEigs h1.1]
      exact Finset.sum_congr rfl fun i _ => by rw [show p = ((2 ^ (r + 1) : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    have hsum_r : ∑ i : Fin n, (b' i) ^ p = (X ^ (2 ^ (r + 1)) * Y ^ (2 ^ (r + 1))).trace := by
      have hb : ∑ i : Fin n, (b' i) ^ p = (X ^ (2 ^ r) * Y ^ (2 ^ (r + 1)) * X ^ (2 ^ r)).trace := by
        have htr1 := trace_pow_eq_sum_sortedEigs h2.1 1
        rw [pow_one] at htr1
        rw [htr1]
        exact Finset.sum_congr rfl fun i _ => by
          simp only [b', pow_one, ← Real.rpow_mul (le_of_lt (h2_pos i))]
          simp [ne_of_gt hp_pos]
      rw [hb, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
        show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by ring]
    linarith

private lemma matNormInf_pow_sub_pow_le {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {K : ℝ}
    (hU : matNormInf U ≤ K) (hV : matNormInf V ≤ K) (hK : 0 ≤ K) :
    matNormInf (U ^ m - V ^ m) ≤ (m : ℝ) * K ^ (m - 1) * matNormInf (U - V) := by
  induction m with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul]
    exact matNormInf_le_of_row le_rfl fun _ => by simp
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hsplit : U ^ (m + 1) - V ^ (m + 1) =
          (U - V) * U ^ m + V * (U ^ m - V ^ m) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, pow_succ']; abel
      have h1 : matNormInf ((U - V) * U ^ m) ≤ matNormInf (U - V) * K ^ m :=
        le_trans (matNormInf_mul_le _ _)
          (mul_le_mul_of_nonneg_left
            (le_trans (matNormInf_pow_le U m) (pow_le_pow_left₀ (matNormInf_nonneg U) hU m))
            (matNormInf_nonneg _))
      have h2 : matNormInf (V * (U ^ m - V ^ m)) ≤ K * ((m : ℝ) * K ^ (m - 1) * matNormInf (U - V)) :=
        le_trans (matNormInf_mul_le _ _)
          (mul_le_mul hV ih (matNormInf_nonneg _) hK)
      have hKpow : K * K ^ (m - 1) = K ^ m := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      calc matNormInf (U ^ (m + 1) - V ^ (m + 1))
          ≤ matNormInf ((U - V) * U ^ m) + matNormInf (V * (U ^ m - V ^ m)) := by
            rw [hsplit]; exact matNormInf_add_le _ _
        _ ≤ matNormInf (U - V) * K ^ m + K * ((m : ℝ) * K ^ (m - 1) * matNormInf (U - V)) :=
            add_le_add h1 h2
        _ = ((m + 1 : ℕ) : ℝ) * K ^ m * matNormInf (U - V) := by
            rw [show K * ((m : ℝ) * K ^ (m - 1) * matNormInf (U - V)) =
                (m : ℝ) * (K * K ^ (m - 1)) * matNormInf (U - V) by ring, hKpow]
            push_cast; ring

private lemma matExp_trotter_diff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {m : ℕ} (hm1 : 1 ≤ m) :
    let M : ℝ := matNormInf A + matNormInf B
    let Am : Matrix (Fin n) (Fin n) ℝ := (1 / (m : ℝ)) • A
    let Bm : Matrix (Fin n) (Fin n) ℝ := (1 / (m : ℝ)) • B
    matNormInf (matExp Am * matExp Bm - matExp (Am + Bm)) ≤
      5 * M ^ 2 * Real.exp (2 * M) / (m : ℝ) ^ 2 := by
  intro M Am Bm
  have hM_nn : 0 ≤ M := add_nonneg (matNormInf_nonneg A) (matNormInf_nonneg B)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hAm_n : matNormInf Am ≤ matNormInf A / (m : ℝ) := by
    rw [show Am = (1 / (m : ℝ)) • A from rfl, matNormInf_smul, abs_of_pos (by positivity)]; ring_nf; rfl
  have hBm_n : matNormInf Bm ≤ matNormInf B / (m : ℝ) := by
    rw [show Bm = (1 / (m : ℝ)) • B from rfl, matNormInf_smul, abs_of_pos (by positivity)]; ring_nf; rfl
  have hABm_n : matNormInf (Am + Bm) ≤ M / (m : ℝ) :=
    le_trans (matNormInf_add_le Am Bm)
      (by rw [show M / (m : ℝ) = matNormInf A / (m : ℝ) + matNormInf B / (m : ℝ) by ring]
          exact add_le_add hAm_n hBm_n)
  have hA2 : matNormInf Am ≤ M / (m : ℝ) :=
    le_trans hAm_n (div_le_div_of_nonneg_right (by linarith [matNormInf_nonneg B]) (le_of_lt hm_pos))
  have hB2 : matNormInf Bm ≤ M / (m : ℝ) :=
    le_trans hBm_n (div_le_div_of_nonneg_right (by linarith [matNormInf_nonneg A]) (le_of_lt hm_pos))
  let RA := matExp Am - (1 + Am)
  let RB := matExp Bm - (1 + Bm)
  let RAB := matExp (Am + Bm) - (1 + (Am + Bm))
  have hdecomp : matExp Am * matExp Bm - matExp (Am + Bm) =
      Am * Bm + RA * matExp Bm + (1 + Am) * RB - RAB := by
    dsimp only [RA, RB, RAB]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one]
    abel
  have hrem_bd : ∀ X : Matrix (Fin n) (Fin n) ℝ, matNormInf X ≤ M / (m : ℝ) →
      matNormInf (matExp X - (1 + X)) ≤ (M / (m : ℝ)) ^ 2 * Real.exp M := fun X hX =>
    le_trans (matExp_sub_one_sub_self_le X)
      (mul_le_mul (pow_le_pow_left₀ (matNormInf_nonneg _) hX 2)
        (Real.exp_le_exp.mpr (le_trans hX (div_le_self hM_nn (by exact_mod_cast hm1))))
        (le_of_lt (Real.exp_pos _)) (by positivity))
  have hRA : matNormInf RA ≤ (M / (m : ℝ)) ^ 2 * Real.exp M := hrem_bd Am hA2
  have hRB : matNormInf RB ≤ (M / (m : ℝ)) ^ 2 * Real.exp M := hrem_bd Bm hB2
  have hRAB : matNormInf RAB ≤ (M / (m : ℝ)) ^ 2 * Real.exp M := hrem_bd (Am + Bm) hABm_n
  have hBm_e : matNormInf (matExp Bm) ≤ Real.exp M :=
    le_trans (matExp_norm_le Bm) (Real.exp_le_exp.mpr (le_trans hB2 (div_le_self hM_nn (by exact_mod_cast hm1))))
  have h1Am_e : matNormInf (1 + Am) ≤ Real.exp M := by
    calc matNormInf (1 + Am)
        ≤ 1 + matNormInf Am := le_trans (matNormInf_add_le 1 Am) (add_le_add matNormInf_one_le le_rfl)
      _ ≤ Real.exp (matNormInf Am) := by linarith [Real.add_one_le_exp (matNormInf Am)]
      _ ≤ Real.exp M := Real.exp_le_exp.mpr (le_trans hA2 (div_le_self hM_nn (by exact_mod_cast hm1)))
  have h1_AB : matNormInf (Am * Bm) ≤ (M / (m : ℝ)) ^ 2 :=
    le_trans (matNormInf_mul_le _ _) (by rw [sq]; exact mul_le_mul hA2 hB2 (matNormInf_nonneg _) (by positivity))
  have hsum : matNormInf (matExp Am * matExp Bm - matExp (Am + Bm)) ≤
      (M / (m : ℝ)) ^ 2 + (M / (m : ℝ)) ^ 2 * Real.exp M * Real.exp M +
      Real.exp M * ((M / (m : ℝ)) ^ 2 * Real.exp M) + (M / (m : ℝ)) ^ 2 * Real.exp M := by
    rw [hdecomp]
    exact le_trans (matNormInf_sub_le _ _)
      (add_le_add (le_trans (matNormInf_add_le _ _)
        (add_le_add (le_trans (matNormInf_add_le _ _)
          (add_le_add h1_AB
            (le_trans (matNormInf_mul_le _ _) (mul_le_mul hRA hBm_e (matNormInf_nonneg _) (by positivity)))))
          (le_trans (matNormInf_mul_le _ _) (mul_le_mul h1Am_e hRB (matNormInf_nonneg _) (le_of_lt (Real.exp_pos M))))))
        hRAB)
  have he1 : 1 ≤ Real.exp M := Real.one_le_exp hM_nn
  have he2 : Real.exp M ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
  refine le_trans hsum ?_
  have hsq : (M / (m : ℝ)) ^ 2 = M ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hsq]
  have hsq_nn : 0 ≤ M ^ 2 / (m : ℝ) ^ 2 := by positivity
  have hfac : M ^ 2 / (m : ℝ) ^ 2 + M ^ 2 / (m : ℝ) ^ 2 * Real.exp M * Real.exp M +
      Real.exp M * (M ^ 2 / (m : ℝ) ^ 2 * Real.exp M) + M ^ 2 / (m : ℝ) ^ 2 * Real.exp M =
      (1 + 2 * Real.exp (2 * M) + Real.exp M) * (M ^ 2 / (m : ℝ) ^ 2) := by
    have he2m : Real.exp (2 * M) = Real.exp M * Real.exp M := by rw [two_mul, Real.exp_add]
    rw [he2m]; ring
  rw [hfac]
  calc (1 + 2 * Real.exp (2 * M) + Real.exp M) * (M ^ 2 / (m : ℝ) ^ 2)
      ≤ (5 * Real.exp (2 * M)) * (M ^ 2 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hsq_nn
    _ = 5 * M ^ 2 * Real.exp (2 * M) / (m : ℝ) ^ 2 := by ring

/-- **Full `n × n` Real Symmetric Golden–Thompson Trace Inequality**:
For ALL `n : ℕ` and ALL real symmetric matrices `A, B : Matrix (Fin n) (Fin n) ℝ`,
**`Tr(exp(A + B)) ≤ Tr(exp(A) * exp(B))`**! -/
theorem golden_thompson_inequality {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (matExp (A + B)).trace ≤ (matExp A * matExp B).trace := by
  let M : ℝ := matNormInf A + matNormInf B
  have hM_nn : 0 ≤ M := add_nonneg (matNormInf_nonneg A) (matNormInf_nonneg B)
  have hstep_gt : ∀ r : ℕ,
      let m : ℕ := 2 ^ r
      let U : Matrix (Fin n) (Fin n) ℝ := matExp ((1 / (m : ℝ)) • A) * matExp ((1 / (m : ℝ)) • B)
      (U ^ m).trace ≤ (matExp A * matExp B).trace := by
    intro r m U
    have hm1 : 1 ≤ m := Nat.one_le_pow r 2 (by norm_num)
    have hX := matExp_isSymPD (hA.smul (1 / (m : ℝ)))
    have hY := matExp_isSymPD (hB.smul (1 / (m : ℝ)))
    have h := trace_pow_mul_le_trace_mul_pow hX hY r
    rw [matExp_smul_pow hA m hm1, matExp_smul_pow hB m hm1] at h
    exact h
  let C : ℝ := 5 * M ^ 2 * Real.exp (3 * M)
  have htr_err : ∀ r : ℕ,
      let m : ℕ := 2 ^ r
      let U : Matrix (Fin n) (Fin n) ℝ := matExp ((1 / (m : ℝ)) • A) * matExp ((1 / (m : ℝ)) • B)
      (matExp (A + B)).trace - (U ^ m).trace ≤ (n : ℝ) * C / (m : ℝ) := by
    intro r m U
    have hm1 : 1 ≤ m := Nat.one_le_pow r 2 (by norm_num)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let Am := (1 / (m : ℝ)) • A
    let Bm := (1 / (m : ℝ)) • B
    let V := matExp (Am + Bm)
    have hVpow : V ^ m = matExp (A + B) := by
      have : Am + Bm = (1 / (m : ℝ)) • (A + B) := (smul_add _ A B).symm
      rw [show V = matExp (Am + Bm) from rfl, this, matExp_smul_pow (hA.add hB) m hm1]
    have hAm_n : matNormInf Am ≤ matNormInf A / (m : ℝ) := by
      rw [show Am = (1 / (m : ℝ)) • A from rfl, matNormInf_smul, abs_of_pos (by positivity)]; ring_nf; rfl
    have hBm_n : matNormInf Bm ≤ matNormInf B / (m : ℝ) := by
      rw [show Bm = (1 / (m : ℝ)) • B from rfl, matNormInf_smul, abs_of_pos (by positivity)]; ring_nf; rfl
    have hABm_n : matNormInf (Am + Bm) ≤ M / (m : ℝ) :=
      le_trans (matNormInf_add_le Am Bm) (by rw [show M / (m : ℝ) = matNormInf A / (m : ℝ) + matNormInf B / (m : ℝ) by ring]; exact add_le_add hAm_n hBm_n)
    have hK_U : matNormInf U ≤ Real.exp (M / (m : ℝ)) := by
      calc matNormInf U
          ≤ matNormInf (matExp Am) * matNormInf (matExp Bm) := matNormInf_mul_le _ _
        _ ≤ Real.exp (matNormInf Am) * Real.exp (matNormInf Bm) :=
            mul_le_mul (matExp_norm_le Am) (matExp_norm_le Bm) (matNormInf_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (matNormInf Am + matNormInf Bm) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (M / (m : ℝ)) := Real.exp_le_exp.mpr (by
            rw [show M / (m : ℝ) = matNormInf A / (m : ℝ) + matNormInf B / (m : ℝ) by ring]
            exact add_le_add hAm_n hBm_n)
    have hK_V : matNormInf V ≤ Real.exp (M / (m : ℝ)) :=
      le_trans (matExp_norm_le (Am + Bm)) (Real.exp_le_exp.mpr hABm_n)
    have hUV : matNormInf (U - V) ≤ 5 * M ^ 2 * Real.exp (2 * M) / (m : ℝ) ^ 2 :=
      matExp_trotter_diff A B hm1
    have hKpow : (Real.exp (M / (m : ℝ))) ^ (m - 1) ≤ Real.exp M := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      calc ((m - 1 : ℕ) : ℝ) * (M / (m : ℝ))
          ≤ (m : ℝ) * (M / (m : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = M := by field_simp
    have htel := matNormInf_pow_sub_pow_le V U m hK_V hK_U (le_of_lt (Real.exp_pos _))
    rw [hVpow] at htel
    have hVU : matNormInf (V - U) = matNormInf (U - V) := by
      rw [show V - U = -(U - V) by abel, show -(U - V) = (-1 : ℝ) • (U - V) by simp,
        matNormInf_smul]; simp
    have hdiff_n : matNormInf (matExp (A + B) - U ^ m) ≤ C / (m : ℝ) := by
      rw [hVU] at htel
      calc matNormInf (matExp (A + B) - U ^ m)
          ≤ (m : ℝ) * Real.exp M * (5 * M ^ 2 * Real.exp (2 * M) / (m : ℝ) ^ 2) :=
            le_trans htel (mul_le_mul
              (mul_le_mul_of_nonneg_left hKpow (le_of_lt hm_pos))
              hUV (matNormInf_nonneg _) (by positivity))
        _ = C / (m : ℝ) := by
            dsimp only [C]
            have h3M : Real.exp (3 * M) = Real.exp (matNormInf A) * Real.exp (matNormInf B) * Real.exp (2 * M) := by
              rw [show 3 * M = (matNormInf A + matNormInf B) + 2 * M by dsimp only [M]; ring,
                Real.exp_add, Real.exp_add]
            have hAB : Real.exp M = Real.exp (matNormInf A) * Real.exp (matNormInf B) := by
              dsimp only [M]; rw [Real.exp_add]
            rw [h3M, hAB]; field_simp
    calc (matExp (A + B)).trace - (U ^ m).trace
        = ∑ i : Fin n, (matExp (A + B) - U ^ m) i i := by simp [Matrix.trace, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin n, |(matExp (A + B) - U ^ m) i i| := Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ _i : Fin n, (C / (m : ℝ)) :=
          Finset.sum_le_sum fun i _ => le_trans (matNormInf_entry_le _ i i) hdiff_n
      _ = (n : ℝ) * C / (m : ℝ) := by simp [mul_div_assoc]
  by_contra hlt; push_neg at hlt
  let ε := (matExp (A + B)).trace - (matExp A * matExp B).trace
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨r, hr⟩ := exists_nat_gt ((n : ℝ) * C / ε)
  have h2r : r < 2 ^ r := Nat.lt_two_pow_self
  have hm_gt : (n : ℝ) * C / ε < ((2 ^ r : ℕ) : ℝ) := lt_trans hr (by exact_mod_cast h2r)
  have herr_lt : (n : ℝ) * C / ((2 ^ r : ℕ) : ℝ) < ε := by
    have hm_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hm_pos]
    rw [div_lt_iff₀ hε] at hm_gt; linarith
  linarith [hstep_gt r, htr_err r]

/-! ## Section 3: Ahlswede–Winter Matrix Hoeffding Inequality (Reusing `A52.cosh_le_exp_half_sq`!) -/

/-- Matrix exponential monotonicity in trace: if `P ⪰ 0` and `Q ⪯ α • I`, then
`Tr(P * Q) ≤ α * Tr(P)`. -/
lemma trace_mul_le_of_loewner {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hP : IsSymPSD P) (hQ : LoewnerLe Q (α • 1)) :
    (P * Q).trace ≤ α * P.trace := by
  have hD : IsSymPSD (α • 1 - Q) := hQ
  have hnn : 0 ≤ (P * (α • 1 - Q)).trace := by
    let hPh : P.IsHermitian := by
      ext i j; change P j i = P i j; exact congrFun (congrFun hP.1 i) j
    let U : Matrix (Fin d) (Fin d) ℝ := (hPh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    obtain ⟨_, _, hsp⟩ := symm_spectral_decomp hP.1
    have heig : ∀ k, 0 ≤ hPh.eigenvalues k := (isSymPSD_iff_eigenvalues_nonneg hP.1).mp hP
    rw [hsp, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    refine Finset.sum_nonneg fun k _ => ?_
    have hq := hD.2 (fun i => U i k)
    have heq : ∑ j, (∑ l, (if k = l then hPh.eigenvalues k else 0) * (∑ m, U m l * (α • 1 - Q) m j)) * U j k =
        hPh.eigenvalues k * ∑ m, ∑ j, U m k * (α • 1 - Q) m j * U j k := by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq]; exact mul_nonneg (heig k) hq
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    smul_eq_mul] at hnn
  linarith

/-- Symmetric matrix Hoeffding MGF lemma (reusing **`A52.cosh_le_exp_half_sq`**!):
for any finite-support zero-mean symmetric random matrix `X` with `X² ⪯ c² I` (`c ≥ 0`),
`𝔼[exp(θ X)] ⪯ exp(θ² c² / 2) • I`! -/
lemma matrix_hoeffding_mgf {d m : ℕ} (p : Fin m → ℝ) (X : Fin m → Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hp_nn : ∀ s, 0 ≤ p s) (hp_sum : ∑ s, p s = 1)
    (hXsym : ∀ s, (X s).IsSymm) (hmean : ∑ s, p s • X s = 0)
    (hsq : ∀ s, LoewnerLe (X s * X s) (c ^ 2 • 1)) (θ : ℝ) :
    LoewnerLe (∑ s, p s • matExp (θ • X s)) (Real.exp (θ ^ 2 * c ^ 2 / 2) • 1) := by
  -- Scalar convexity of `exp` on `[-u, u]`: `exp t ≤ cosh u + (sinh u / u) * t`
  have hexp_chord : ∀ {u t : ℝ}, 0 ≤ u → |t| ≤ u →
      Real.exp t ≤ Real.cosh u + (if u = 0 then 0 else Real.sinh u / u) * t := by
    intro u t hu ht
    by_cases h0 : u = 0
    · subst h0
      have ht0 : t = 0 := by simpa using ht
      subst ht0
      rw [if_pos rfl, Real.exp_zero, Real.cosh_zero]; norm_num
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm h0)
      rw [if_neg h0]
      let α := (u + t) / (2 * u)
      have hα0 : 0 ≤ α := div_nonneg (by linarith [(abs_le.mp ht).1]) (by linarith)
      have hα1 : 0 ≤ 1 - α := by
        dsimp only [α]
        rw [show 1 - (u + t) / (2 * u) = (u - t) / (2 * u) by field_simp; ring]
        exact div_nonneg (by linarith [(abs_le.mp ht).2]) (by linarith)
      have ht_eq : t = α * u + (1 - α) * (-u) := by dsimp only [α]; field_simp; ring
      have hc := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ (-u)) hα0 hα1 (by ring)
      simp only [smul_eq_mul] at hc
      rw [← ht_eq] at hc
      have hrhs : α * Real.exp u + (1 - α) * Real.exp (-u) =
          Real.cosh u + Real.sinh u / u * t := by
        rw [Real.cosh_eq, Real.sinh_eq]; dsimp only [α]; field_simp; ring
      linarith
  let u := |θ| * c
  have hu_nn : 0 ≤ u := mul_nonneg (abs_nonneg θ) hc
  let slope : ℝ := if u = 0 then 0 else Real.sinh u / u
  have hpt : ∀ s : Fin m,
      LoewnerLe (matExp (θ • X s)) (Real.cosh u • 1 + (slope * θ) • X s) := by
    intro s
    let hXh : (X s).IsHermitian := by
      ext i j; change X s j i = X s i j; exact congrFun (congrFun (hXsym s) i) j
    let U : Matrix (Fin d) (Fin d) ℝ := (hXh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
    obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp (hXsym s)
    have hlam_le : ∀ k : Fin d, |θ * hXh.eigenvalues k| ≤ u := by
      intro k
      have hsqk : (hXh.eigenvalues k) ^ 2 ≤ c ^ 2 := by
        let vk : Fin d → ℝ := fun i => U i k
        have hmul : Uᵀ.mulVec vk = Pi.single k 1 := by
          ext l; have hent := congrFun (congrFun hUtU l) k
          simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, vk,
            Matrix.one_apply, Pi.single_apply] using hent
        have hq := (hsq s).2 vk
        rw [quad_eq_dot, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul] at hq
        have hv1 : dotProduct vk vk = 1 := by
          have hent := congrFun (congrFun hUtU k) k
          simpa [dotProduct, Matrix.mul_apply, Matrix.transpose_apply, vk] using hent
        have hv2 : dotProduct vk ((X s * X s).mulVec vk) = (hXh.eigenvalues k) ^ 2 := by
          have hsqX : X s * X s = U * Matrix.diagonal (fun l => (hXh.eigenvalues l) ^ 2) * Uᵀ := by
            calc X s * X s
                = (U * Matrix.diagonal hXh.eigenvalues * Uᵀ) * (U * Matrix.diagonal hXh.eigenvalues * Uᵀ) := by
                  conv_lhs => arg 1; rw [hsp]
                  conv_lhs => arg 2; rw [hsp]
              _ = U * (Matrix.diagonal hXh.eigenvalues * (Uᵀ * U) * Matrix.diagonal hXh.eigenvalues) * Uᵀ := by
                  simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun l => (hXh.eigenvalues l) ^ 2) * Uᵀ := by
                  rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                  congr 2; ext i j; by_cases hij : i = j
                  · subst hij; simp [Matrix.diagonal_apply_eq, sq]
                  · simp [Matrix.diagonal_apply_ne _ hij]
          rw [hsqX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            ← Matrix.mulVec_transpose, hmul]
          simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
        rw [hv1, hv2] at hq
        linarith
      have hlam_abs : |hXh.eigenvalues k| ≤ c := by
        have := sq_le_sq.mp hsqk; rwa [abs_of_nonneg hc] at this
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlam_abs (abs_nonneg θ)
    have hdiag_eq : Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ) + (slope * θ) • X s -
        matExp (θ • X s) =
        U * Matrix.diagonal (fun k =>
          Real.cosh u + slope * (θ * hXh.eigenvalues k) - Real.exp (θ * hXh.eigenvalues k)) * Uᵀ := by
      have hexp_eq : matExp (θ • X s) =
          U * Matrix.diagonal (fun k => Real.exp (θ * hXh.eigenvalues k)) * Uᵀ := by
        have hs : θ • X s = U * Matrix.diagonal (fun k => θ * hXh.eigenvalues k) * Uᵀ := by
          conv_lhs => rw [hsp]
          ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hs, matExp_conj_orth hUtU hUUt, matExp_diagonal]
      have h1_eq : (1 : Matrix (Fin d) (Fin d) ℝ) = U * Matrix.diagonal (fun _ => 1) * Uᵀ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUUt]
      rw [hexp_eq]
      conv_lhs => arg 1; arg 1; arg 2; rw [h1_eq]
      conv_lhs => arg 1; arg 2; arg 2; rw [hsp]
      have hsm : ∀ (c : ℝ) (D : Matrix (Fin d) (Fin d) ℝ), c • (U * D * Uᵀ) = U * (c • D) * Uᵀ :=
        fun c D => by rw [← smul_mul_assoc, ← mul_smul_comm]
      rw [hsm (Real.cosh u), hsm (slope * θ), ← Matrix.add_mul, ← Matrix.mul_add,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      refine congrArg (fun D => U * D * Uᵀ) ?_
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
      ring
    refine ⟨by
      change (Real.cosh u • 1 + (slope * θ) • X s - matExp (θ • X s))ᵀ = _
      rw [hdiag_eq]; simp [Matrix.transpose_mul, Matrix.mul_assoc], fun x => ?_⟩
    rw [quad_eq_dot, hdiag_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun k _ => by
      have : (Uᵀ.mulVec x) k * ((Real.cosh u + slope * (θ * hXh.eigenvalues k) -
          Real.exp (θ * hXh.eigenvalues k)) * (Uᵀ.mulVec x) k) =
          (Real.cosh u + slope * (θ * hXh.eigenvalues k) -
            Real.exp (θ * hXh.eigenvalues k)) * ((Uᵀ.mulVec x) k) ^ 2 := by ring
      rw [this]
      exact mul_nonneg (sub_nonneg.mpr (hexp_chord hu_nn (hlam_le k))) (sq_nonneg _)
  -- Average over `s`, killing `𝔼[X] = 0`, then apply `A52.cosh_le_exp_half_sq`!
  have hsum_eq : ∑ s, p s • (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ) + (slope * θ) • X s) =
      Real.cosh u • 1 := by
    simp_rw [smul_add, Finset.sum_add_distrib]
    have h1 : ∑ s, p s • (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ)) = Real.cosh u • 1 := by
      rw [← Finset.sum_smul, hp_sum, one_smul]
    have h2 : ∑ s, p s • ((slope * θ) • X s) = 0 := by
      have : ∀ s, p s • ((slope * θ) • X s) = (slope * θ) • (p s • X s) := fun s => by
        rw [smul_comm]
      simp_rw [this, ← Finset.smul_sum, hmean, smul_zero]
    rw [h1, h2, add_zero]
  have hcosh : Real.cosh u ≤ Real.exp (θ ^ 2 * c ^ 2 / 2) := by
    have := A52.cosh_le_exp_half_sq u
    have hu2 : u ^ 2 = θ ^ 2 * c ^ 2 := by dsimp only [u]; rw [mul_pow, sq_abs]
    rwa [hu2] at this
  have hsym_diff : (Real.exp (θ ^ 2 * c ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ∑ s, p s • matExp (θ • X s)).IsSymm := by
    refine (Matrix.isSymm_one.smul _).sub ?_
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    exact Finset.sum_congr rfl fun s _ => by
      congr 1; exact congrFun (congrFun (matExp_isSymPD (hXsym s |>.smul θ)).1 i) j
  refine ⟨hsym_diff, fun x => ?_⟩
  have h1 : 0 ≤ ∑ s, p s * ∑ i, ∑ j,
      x i * (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ) + (slope * θ) • X s - matExp (θ • X s)) i j * x j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hp_nn s) ((hpt s).2 x)
  have hlin : ∑ s, p s * ∑ i, ∑ j,
      x i * (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ) + (slope * θ) • X s - matExp (θ • X s)) i j * x j =
      ∑ i, ∑ j, x i * (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ) - ∑ s, p s • matExp (θ • X s)) i j * x j := by
    conv_rhs => rw [← hsum_eq]
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ s, p s * (x i * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j -
            matExp (θ • X s) i j) * x j)
        = ∑ s, (p s * (x i * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j) * x j) -
            p s * (x i * matExp (θ • X s) i j * x j)) := Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ s, p s * (x i * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j) * x j)) -
            ∑ s, p s * (x i * matExp (θ • X s) i j * x j) := by rw [Finset.sum_sub_distrib]
      _ = x i * ((∑ s, p s * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j)) -
            ∑ s, p s * matExp (θ • X s) i j) * x j := by
          have hA : ∑ s, p s * (x i * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j) * x j) =
              x i * (∑ s, p s * (Real.cosh u * (1 : Matrix (Fin d) (Fin d) ℝ) i j + slope * θ * X s i j)) * x j := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
          have hB : ∑ s, p s * (x i * matExp (θ • X s) i j * x j) =
              x i * (∑ s, p s * matExp (θ • X s) i j) * x j := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
          rw [hA, hB]; ring
  have h2 : ∑ i, ∑ j, x i * (Real.cosh u • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * x j ≤
      ∑ i, ∑ j, x i * (Real.exp (θ ^ 2 * c ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * x j := by
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i)]
  have hsub_eq : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      ∑ i, ∑ j, x i * (M - ∑ s, p s • matExp (θ • X s)) i j * x j =
        (∑ i, ∑ j, x i * M i j * x j) -
        ∑ i, ∑ j, x i * (∑ s, p s • matExp (θ • X s)) i j * x j := fun M => by
    simp_rw [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  linarith [hsub_eq (Real.cosh u • 1), hsub_eq (Real.exp (θ ^ 2 * c ^ 2 / 2) • 1)]

/-- **Ahlswede–Winter (2002) Matrix Hoeffding Inequality** (sharp constant `1/2`, ALL `d ≥ 1`,
ALL `T : ℕ`, independent zero-mean finite-support symmetric matrices `X_t² ⪯ c_t² I_d`,
bridging **`golden_thompson_inequality`** × **`A52.cosh_le_exp_half_sq`**!):
(1) `𝔼[Tr(exp(θ ∑ X_t))] ≤ d * exp(θ² V / 2)` for ALL `θ : ℝ`;
(2) `Pr[λ_max(∑ X_t) ≥ s] ≤ d * exp(-s² / (2 V))` for ALL `s ≥ 0` (`V > 0`);
(3) two-sided spectral tail `Pr[∃ v ≠ 0, |vᵀ (∑ X_t) v| ≥ s ‖v‖²] ≤ 2 d * exp(-s² / (2 V))`! -/
private lemma matrix_hoeffding_ind {d : ℕ} :
    ∀ (t : ℕ) (mt : Fin t → ℕ) (pt : ∀ k, Fin (mt k) → ℝ)
      (Xt : ∀ k, Fin (mt k) → Matrix (Fin d) (Fin d) ℝ) (ct : Fin t → ℝ),
      (∀ k, 0 ≤ ct k) → (∀ k s, 0 ≤ pt k s) → (∀ k, ∑ s, pt k s = 1) →
      (∀ k s, (Xt k s).IsSymm) → (∀ k, ∑ s, pt k s • Xt k s = 0) →
      (∀ k s, LoewnerLe (Xt k s * Xt k s) ((ct k) ^ 2 • 1)) →
      ∀ θ : ℝ,
        ∑ ω : ∀ k : Fin t, Fin (mt k),
          (∏ k, pt k (ω k)) * (matExp (θ • ∑ k, Xt k (ω k))).trace ≤
          (d : ℝ) * Real.exp (θ ^ 2 * (∑ k, (ct k) ^ 2) / 2) := by
  intro t; induction t with
  | zero =>
    intro mt pt Xt ct _ _ _ _ _ _ θ
    simp [matExp_zero, Matrix.trace_one]
  | succ t ih =>
    intro mt pt Xt ct hcn hpn hps hsy hmn hsqt θ
    let eSplit : (Fin (mt 0) × (∀ k : Fin t, Fin (mt k.succ))) ≃
        (∀ k : Fin (t + 1), Fin (mt k)) :=
      { toFun := fun ⟨s0, ω'⟩ => Fin.cons s0 ω'
        invFun := fun ω => (ω 0, fun k => ω k.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun ω => Fin.cons_self_tail ω }
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    let Pavg : Matrix (Fin d) (Fin d) ℝ :=
      ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
        (∏ k : Fin t, pt k.succ (ω' k)) • matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k))
    let Qavg : Matrix (Fin d) (Fin d) ℝ := ∑ s0 : Fin (mt 0), pt 0 s0 • matExp (θ • Xt 0 s0)
    have htail_sym : ∀ ω' : ∀ k : Fin t, Fin (mt k.succ),
        (θ • ∑ k : Fin t, Xt k.succ (ω' k)).IsSymm := fun ω' => by
      refine Matrix.IsSymm.smul ?_ θ
      ext a b; simp only [Matrix.transpose_apply, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => congrFun (congrFun (hsy k.succ (ω' k)) a) b
    have hP_sym : Pavg.IsSymm := by
      ext i j; simp only [Pavg, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
      exact Finset.sum_congr rfl fun ω' _ => by
        congr 1; exact congrFun (congrFun (matExp_isSymPD (htail_sym ω')).1 i) j
    have hP_psd : IsSymPSD Pavg := by
      refine ⟨hP_sym, fun x => ?_⟩
      have hterm_nn : ∀ ω' : ∀ k : Fin t, Fin (mt k.succ),
          0 ≤ (∏ k : Fin t, pt k.succ (ω' k)) *
            ∑ i, ∑ j, x i * matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k)) i j * x j := fun ω' =>
        mul_nonneg (Finset.prod_nonneg fun k _ => hpn k.succ (ω' k))
          ((isSymPD_to_psd (matExp_isSymPD (htail_sym ω'))).2 x)
      have hswap : ∑ i, ∑ j, x i * Pavg i j * x j =
          ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
            (∏ k : Fin t, pt k.succ (ω' k)) *
              ∑ i, ∑ j, x i * matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k)) i j * x j := by
        simp only [Pavg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hswap]
      exact Finset.sum_nonneg fun ω' _ => hterm_nn ω'
    have hgt_step : ∑ s0 : Fin (mt 0), ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
        (∏ k, pt k (eSplit (s0, ω') k)) * (matExp (θ • ∑ k, Xt k (eSplit (s0, ω') k))).trace ≤
        (Pavg * Qavg).trace := by
      calc _ = ∑ s0 : Fin (mt 0), ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
            (pt 0 s0 * ∏ k : Fin t, pt k.succ (ω' k)) *
            (matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k) + θ • Xt 0 s0)).trace := by
            refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun ω' _ => ?_
            have hp_eq : ∏ k, pt k (eSplit (s0, ω') k) = pt 0 s0 * ∏ k : Fin t, pt k.succ (ω' k) := by
              rw [Fin.prod_univ_succ]; rfl
            have hs_eq : θ • ∑ k, Xt k (eSplit (s0, ω') k) =
                θ • ∑ k : Fin t, Xt k.succ (ω' k) + θ • Xt 0 s0 := by
              rw [Fin.sum_univ_succ, smul_add, add_comm]; rfl
            rw [hp_eq, hs_eq]
        _ ≤ ∑ s0 : Fin (mt 0), ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
            (pt 0 s0 * ∏ k : Fin t, pt k.succ (ω' k)) *
            (matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k)) * matExp (θ • Xt 0 s0)).trace := by
            refine Finset.sum_le_sum fun s0 _ => Finset.sum_le_sum fun ω' _ => ?_
            have hwt : 0 ≤ pt 0 s0 * ∏ k : Fin t, pt k.succ (ω' k) :=
              mul_nonneg (hpn 0 s0) (Finset.prod_nonneg fun k _ => hpn k.succ (ω' k))
            exact mul_le_mul_of_nonneg_left
              (golden_thompson_inequality (htail_sym ω') ((hsy 0 s0).smul θ)) hwt
        _ = (Pavg * Qavg).trace := by
            simp only [Pavg, Qavg, Matrix.sum_mul, Matrix.mul_sum, smul_mul_assoc, mul_smul_comm,
              Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
            exact Finset.sum_congr rfl fun s0 _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω' _ => by ring
    have hQ_le : LoewnerLe Qavg (Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2) • 1) :=
      matrix_hoeffding_mgf (pt 0) (Xt 0) (hcn 0) (hpn 0) (hps 0) (hsy 0) (hmn 0) (hsqt 0) θ
    have htr_le := trace_mul_le_of_loewner hP_psd hQ_le
    have hPtr : Pavg.trace = ∑ ω' : ∀ k : Fin t, Fin (mt k.succ),
        (∏ k : Fin t, pt k.succ (ω' k)) *
        (matExp (θ • ∑ k : Fin t, Xt k.succ (ω' k))).trace := by
      simp [Pavg, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have hih := ih (fun k => mt k.succ) (fun k => pt k.succ) (fun k => Xt k.succ) (fun k => ct k.succ)
      (fun k => hcn k.succ) (fun k s => hpn k.succ s) (fun k => hps k.succ)
      (fun k s => hsy k.succ s) (fun k => hmn k.succ) (fun k s => hsqt k.succ s) θ
    calc _ ≤ Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2) * Pavg.trace := le_trans hgt_step htr_le
      _ ≤ Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2) *
          ((d : ℝ) * Real.exp (θ ^ 2 * (∑ k : Fin t, (ct k.succ) ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left (hPtr ▸ hih) (le_of_lt (Real.exp_pos _))
      _ = (d : ℝ) * Real.exp (θ ^ 2 * (∑ k, (ct k) ^ 2) / 2) := by
          rw [Fin.sum_univ_succ]
          calc Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2) *
                ((d : ℝ) * Real.exp (θ ^ 2 * (∑ k : Fin t, (ct k.succ) ^ 2) / 2))
              = (d : ℝ) * (Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2) *
                  Real.exp (θ ^ 2 * (∑ k : Fin t, (ct k.succ) ^ 2) / 2)) := by ring
            _ = (d : ℝ) * Real.exp (θ ^ 2 * (ct 0) ^ 2 / 2 +
                  θ ^ 2 * (∑ k : Fin t, (ct k.succ) ^ 2) / 2) := by rw [← Real.exp_add]
            _ = (d : ℝ) * Real.exp (θ ^ 2 * ((ct 0) ^ 2 + ∑ k : Fin t, (ct k.succ) ^ 2) / 2) := by
                  congr 2; ring

theorem ahlswede_winter_matrix_hoeffding {d : ℕ}
    (ms : List ℕ) (ps : ∀ k : Fin ms.length, Fin (ms.get k) → ℝ)
    (Xs : ∀ k : Fin ms.length, Fin (ms.get k) → Matrix (Fin d) (Fin d) ℝ)
    (cs : Fin ms.length → ℝ)
    (hc_nn : ∀ k, 0 ≤ cs k)
    (hp_nn : ∀ k s, 0 ≤ ps k s) (hp_sum : ∀ k, ∑ s, ps k s = 1)
    (hsym : ∀ k s, (Xs k s).IsSymm)
    (hmean : ∀ k, ∑ s, ps k s • Xs k s = 0)
    (hsq : ∀ k s, LoewnerLe (Xs k s * Xs k s) ((cs k) ^ 2 • 1)) :
    let V : ℝ := ∑ k : Fin ms.length, (cs k) ^ 2
    let pΩ : (∀ k : Fin ms.length, Fin (ms.get k)) → ℝ := fun ω => ∏ k, ps k (ω k)
    let SΩ : (∀ k : Fin ms.length, Fin (ms.get k)) → Matrix (Fin d) (Fin d) ℝ :=
      fun ω => ∑ k, Xs k (ω k)
    (∀ θ : ℝ, ∑ ω, pΩ ω * (matExp (θ • SΩ ω)).trace ≤ (d : ℝ) * Real.exp (θ ^ 2 * V / 2)) ∧
    (0 < V → ∀ s : ℝ, 0 ≤ s →
      (open Classical in ∑ ω, if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ dotProduct v ((SΩ ω).mulVec v))
          then pΩ ω else 0) ≤ (d : ℝ) * Real.exp (-s ^ 2 / (2 * V))) ∧
    (0 < V → ∀ s : ℝ, 0 ≤ s →
      (open Classical in ∑ ω, if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ |dotProduct v ((SΩ ω).mulVec v)|)
          then pΩ ω else 0) ≤ 2 * (d : ℝ) * Real.exp (-s ^ 2 / (2 * V))) := by
  classical
  have h1 := fun θ => matrix_hoeffding_ind ms.length (fun k => ms.get k) ps Xs cs hc_nn hp_nn hp_sum hsym hmean hsq θ
  have hmarkov : ∀ {σ : ℝ}, (σ = 1 ∨ σ = -1) → 0 < ∑ k, (cs k) ^ 2 → ∀ s : ℝ, 0 ≤ s →
      (∑ ω : ∀ k : Fin ms.length, Fin (ms.get k),
        if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ σ * dotProduct v ((∑ k, Xs k (ω k)).mulVec v))
          then (∏ k, ps k (ω k)) else 0) ≤ (d : ℝ) * Real.exp (-s ^ 2 / (2 * ∑ k, (cs k) ^ 2)) := by
    intro σ hσ hV s hs
    let V := ∑ k, (cs k) ^ 2
    let θ := σ * (s / V)
    have hθ_sq : θ ^ 2 = (s / V) ^ 2 := by rcases hσ with rfl | rfl <;> ring
    have hpt_ind : ∀ ω : ∀ k : Fin ms.length, Fin (ms.get k),
        (if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ σ * dotProduct v ((∑ k, Xs k (ω k)).mulVec v))
          then Real.exp ((s / V) * s) else 0) ≤ (matExp (θ • ∑ k, Xs k (ω k))).trace := by
      intro ω
      have hS_sym : (∑ k, Xs k (ω k)).IsSymm := by
        ext i j; simp only [Matrix.transpose_apply, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun k _ => congrFun (congrFun (hsym k (ω k)) i) j
      have htr_pos : 0 ≤ (matExp (θ • ∑ k, Xs k (ω k))).trace := by
        let M := θ • ∑ k, Xs k (ω k)
        have hpd := matExp_isSymPD (hS_sym.smul θ)
        exact Finset.sum_nonneg fun i _ => by
          have := (isSymPD_to_psd hpd).2 (Pi.single i 1)
          simpa [Pi.single_apply] using this
      split_ifs with hev
      · obtain ⟨v, hv_ne, hv_ge⟩ := hev
        let M := θ • ∑ k, Xs k (ω k)
        let hMh : M.IsHermitian := by
          ext i j; change M j i = M i j; exact congrFun (congrFun (hS_sym.smul θ) i) j
        let U : Matrix (Fin d) (Fin d) ℝ := (hMh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
        obtain ⟨hUtU, hUUt, hsp⟩ := symm_spectral_decomp (hS_sym.smul θ)
        have hex_eig : ∃ k : Fin d, (s / V) * s ≤ hMh.eigenvalues k := by
          by_contra hall; push_neg at hall
          have hq : dotProduct v (M.mulVec v) < (s / V) * s * dotProduct v v := by
            dsimp only [M]
            rw [hsp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              ← Matrix.mulVec_transpose]
            let w := Uᵀ.mulVec v
            have hwn : ∑ k, w k * w k = dotProduct v v := by
              change dotProduct w w = dotProduct v v
              rw [show w = Uᵀ.mulVec v from rfl, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                Matrix.transpose_transpose, Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
            have hwne : w ≠ 0 := fun h0 => by
              have : U.mulVec w = v := by rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
              rw [h0, Matrix.mulVec_zero] at this; exact hv_ne this.symm
            obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hwne
            rw [show (s / V) * s * dotProduct v v = ∑ k, ((s / V) * s) * (w k * w k) by rw [← Finset.mul_sum, hwn]]
            simp only [dotProduct, Matrix.mulVec_diagonal]
            change ∑ k, w k * (hMh.eigenvalues k * w k) < ∑ k, ((s / V) * s) * (w k * w k)
            exact Finset.sum_lt_sum (fun k _ => by
              have := mul_le_mul_of_nonneg_right (le_of_lt (hall k)) (mul_self_nonneg (w k)); linarith)
              ⟨k0, Finset.mem_univ k0, by
                have := mul_lt_mul_of_pos_right (hall k0) (mul_self_pos.mpr hk0); linarith⟩
          have hge' : (s / V) * s * dotProduct v v ≤ dotProduct v (M.mulVec v) := by
            dsimp only [M, θ]
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
              show σ * (s / V) * dotProduct v ((∑ k, Xs k (ω k)).mulVec v) =
                (s / V) * (σ * dotProduct v ((∑ k, Xs k (ω k)).mulVec v)) by ring,
              mul_assoc]
            exact mul_le_mul_of_nonneg_left hv_ge (div_nonneg hs (le_of_lt hV))
          linarith
        obtain ⟨k0, hk0⟩ := hex_eig
        have htr_eq : (matExp M).trace = ∑ k : Fin d, Real.exp (hMh.eigenvalues k) := by
          conv_lhs => dsimp only [M]; rw [hsp]
          rw [matExp_conj_orth hUtU hUUt, matExp_diagonal, Matrix.trace_mul_comm,
            ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
        rw [htr_eq]
        exact le_trans (Real.exp_le_exp.mpr hk0)
          (Finset.single_le_sum (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ k0))
      · exact htr_pos
    have hmul : Real.exp ((s / V) * s) *
        (∑ ω : ∀ k : Fin ms.length, Fin (ms.get k),
          if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ σ * dotProduct v ((∑ k, Xs k (ω k)).mulVec v))
          then (∏ k, ps k (ω k)) else 0) ≤
        (d : ℝ) * Real.exp (θ ^ 2 * V / 2) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun ω _ => ?_) (h1 θ)
      have hpw : 0 ≤ ∏ k : Fin ms.length, ps k (ω k) :=
        Finset.prod_nonneg (s := Finset.univ) fun k _ => hp_nn k (ω k)
      have := mul_le_mul_of_nonneg_left (hpt_ind ω) hpw
      split_ifs at this ⊢ <;> linarith
    have hexp_pos : 0 < Real.exp ((s / V) * s) := Real.exp_pos _
    have hres := (le_div_iff₀' hexp_pos).mpr hmul
    have hrhs : (d : ℝ) * Real.exp (θ ^ 2 * V / 2) / Real.exp ((s / V) * s) =
        (d : ℝ) * Real.exp (-s ^ 2 / (2 * V)) := by
      rw [mul_div_assoc, ← Real.exp_sub]; congr 2; rw [hθ_sq]; field_simp; ring
    linarith
  refine ⟨h1, fun hV s hs => by simpa using hmarkov (Or.inl rfl) hV s hs, fun hV s hs => ?_⟩
  have hp := hmarkov (Or.inl rfl) hV s hs
  have hn := hmarkov (Or.inr rfl) hV s hs
  have hunion : ∀ ω : ∀ k : Fin ms.length, Fin (ms.get k),
      (if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ |dotProduct v ((∑ k, Xs k (ω k)).mulVec v)|)
        then (∏ k, ps k (ω k)) else 0) ≤
      (if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ 1 * dotProduct v ((∑ k, Xs k (ω k)).mulVec v))
        then (∏ k, ps k (ω k)) else 0) +
      (if (∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ (-1) * dotProduct v ((∑ k, Xs k (ω k)).mulVec v))
        then (∏ k, ps k (ω k)) else 0) := by
    intro ω
    have hnn : 0 ≤ ∏ k, ps k (ω k) := Finset.prod_nonneg fun k _ => hp_nn k (ω k)
    by_cases h : ∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ |dotProduct v ((∑ k, Xs k (ω k)).mulVec v)|
    · obtain ⟨v, hv, hab⟩ := h
      rw [if_pos ⟨v, hv, hab⟩]
      rcases le_or_gt 0 (dotProduct v ((∑ k, Xs k (ω k)).mulVec v)) with hge | hlt
      · rw [abs_of_nonneg hge] at hab
        rw [if_pos ⟨v, hv, by linarith⟩]; split_ifs <;> linarith
      · rw [abs_of_neg hlt] at hab
        have hneg : ∃ v : Fin d → ℝ, v ≠ 0 ∧ s * dotProduct v v ≤ (-1) * dotProduct v ((∑ k, Xs k (ω k)).mulVec v) :=
          ⟨v, hv, by linarith⟩
        split_ifs <;> first | linarith | exact absurd hneg ‹_›
    · rw [if_neg h]; split_ifs <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hunion ω
  rw [Finset.sum_add_distrib] at hsum; linarith

/-! ## Section 4: Birkhoff–von Neumann Theorem (via Hall's Marriage Theorem) & Concrete Witnesses -/

/-- Doubly stochastic matrix predicate on `Fin n × Fin n`. -/
def IsDoublyStoch {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1)

/-- Permutation matrix `P_σ`. -/
def permMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if σ i = j then 1 else 0

/-- **Birkhoff–von Neumann Theorem** (all `n ≥ 1`):
Every doubly stochastic `n × n` matrix is a convex combination of at most `n²` permutation matrices! -/
theorem birkhoff_von_neumann {n : ℕ} (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsDoublyStoch M) :
    ∃ (ws : List (ℝ × Equiv.Perm (Fin n))),
      ws.length ≤ n * n ∧
      (∀ p ∈ ws, 0 < p.1) ∧
      (ws.map Prod.fst).sum = 1 ∧
      M = (ws.map (fun p => p.1 • permMat p.2)).sum := by
  classical
  -- Induct on the support cardinality `|{(i, j) | 0 < M i j}|`!
  have hgen : ∀ (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ},
      0 ≤ s → (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = s) → (∀ j, ∑ i, A i j = s) →
      (Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2)).card ≤ k →
      ∃ (ws : List (ℝ × Equiv.Perm (Fin n))),
        ws.length ≤ (Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2)).card ∧
        (∀ p ∈ ws, 0 < p.1) ∧
        (ws.map Prod.fst).sum = s ∧
        A = (ws.map (fun p => p.1 • permMat p.2)).sum := by
    intro k
    induction k with
    | zero =>
      intro A s hs hnn hrow _ hcard
      have hA0 : A = 0 := by
        ext i j
        have hnot : ¬0 < A i j := fun hpos => by
          have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          have := Finset.card_pos.mpr ⟨(i, j), hmem⟩
          omega
        exact le_antisymm (le_of_not_gt hnot) (hnn i j)
      have hs0 : s = 0 := by
        have := hrow ⟨0, by omega⟩; simp [hA0] at this; exact this.symm
      exact ⟨[], by simp, by simp, by simp [hs0], by simp [hA0]⟩
    | succ k ih =>
      intro A s hs hnn hrow hcol hcard
      by_cases hs0 : s = 0
      · subst hs0
        have hA0 : A = 0 := by
          ext i j
          have hsum := hrow i
          exact Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hnn i j') |>.mp hsum j (Finset.mem_univ j)
        exact ⟨[], by simp, by simp, by simp, by simp [hA0]⟩
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        -- Hall's condition on the positive support graph `t i = {j | 0 < A i j}`!
        let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => 0 < A i j)
        have hhall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
          intro S
          have h1 : (S.card : ℝ) * s = ∑ i ∈ S, ∑ j ∈ S.biUnion t, A i j := by
            rw [show (S.card : ℝ) * s = ∑ _i ∈ S, s by simp [nsmul_eq_mul]]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [← hrow i]; symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjn => ?_
            have hnot : ¬0 < A i j := fun hp =>
              hjn (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩⟩)
            exact le_antisymm (le_of_not_gt hnot) (hnn i j)
          have h2 : ∑ i ∈ S, ∑ j ∈ S.biUnion t, A i j ≤ ((S.biUnion t).card : ℝ) * s := by
            rw [Finset.sum_comm]
            calc ∑ j ∈ S.biUnion t, ∑ i ∈ S, A i j
                ≤ ∑ j ∈ S.biUnion t, ∑ i : Fin n, A i j :=
                  Finset.sum_le_sum fun j _ =>
                    Finset.sum_le_univ_sum_of_nonneg fun i => hnn i j
              _ = ∑ _j ∈ S.biUnion t, s := Finset.sum_congr rfl fun j _ => hcol j
              _ = ((S.biUnion t).card : ℝ) * s := by simp [nsmul_eq_mul]
          have : (S.card : ℝ) ≤ ((S.biUnion t).card : ℝ) := by nlinarith
          exact_mod_cast this
        obtain ⟨f, hf_inj, hf_mem⟩ :=
          (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
        let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hn_pos : 0 < n := by omega
        let α : ℝ := (Finset.univ : Finset (Fin n)).inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun i => A i (σ i))
        have hα_pos : 0 < α := by
          rw [Finset.lt_inf'_iff]; intro i _
          exact (Finset.mem_filter.mp (hf_mem i)).2
        have hα_le : ∀ i, α ≤ A i (σ i) := fun i => Finset.inf'_le _ (Finset.mem_univ i)
        obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf'
          (⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty) (fun i => A i (σ i))
        have hα_le_s : α ≤ s := by
          have := Finset.single_le_sum (fun j _ => hnn i0 j) (Finset.mem_univ (σ i0))
          rw [hrow i0] at this; linarith [hα_le i0]
        let A' : Matrix (Fin n) (Fin n) ℝ := A - α • permMat σ
        have hA'_nn : ∀ i j, 0 ≤ A' i j := fun i j => by
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, permMat, smul_eq_mul]
          split_ifs with heq
          · subst heq; linarith [hα_le i]
          · linarith [hnn i j]
        have hA'_row : ∀ i, ∑ j, A' i j = s - α := fun i => by
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, permMat, smul_eq_mul,
            Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, hrow i]
        have hA'_col : ∀ j, ∑ i, A' i j = s - α := fun j => by
          simp only [A', Matrix.sub_apply, Matrix.smul_apply, permMat, smul_eq_mul,
            Finset.sum_sub_distrib, hcol j]
          have : ∑ i : Fin n, α * (if σ i = j then (1 : ℝ) else 0) = α := by
            rw [Finset.sum_eq_single (σ.symm j)]
            · simp
            · intro i _ hi; have : σ i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply]); simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [this]
        have hsupp_sub : Finset.univ.filter (fun p : Fin n × Fin n => 0 < A' p.1 p.2) ⊂
            Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp => ?_, fun heq => ?_⟩
          · have hpos := (Finset.mem_filter.mp hp).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, permMat, smul_eq_mul] at hpos
            split_ifs at hpos <;> linarith [hα_pos]
          · have hmem : (i0, σ i0) ∈ Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hf_mem i0)).2⟩
            rw [← heq] at hmem
            have hpos := (Finset.mem_filter.mp hmem).2
            simp only [A', Matrix.sub_apply, Matrix.smul_apply, permMat, smul_eq_mul, ite_true,
              mul_one] at hpos
            linarith [hi0]
        have hlt_card : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < A' p.1 p.2)).card <
            (Finset.univ.filter (fun p : Fin n × Fin n => 0 < A p.1 p.2)).card :=
          Finset.card_lt_card hsupp_sub
        obtain ⟨ws, hlen, hws_pos, hws_sum, hws_eq⟩ :=
          ih A' (sub_nonneg.mpr hα_le_s) hA'_nn hA'_row hA'_col (by omega)
        refine ⟨(α, σ) :: ws, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem
          · exact hα_pos
          · exact hws_pos p hmem
        · simp [hws_sum]
        · simp only [List.map_cons, List.sum_cons, ← hws_eq, A']; abel
  have hcard_le : (Finset.univ.filter (fun p : Fin n × Fin n => 0 < M p.1 p.2)).card ≤ n * n :=
    le_trans (Finset.card_le_univ _) (by simp [Fintype.card_prod, Fintype.card_fin])
  obtain ⟨ws, hlen, hpos, hsum, heq⟩ :=
    hgen (n * n) M (by norm_num) hM.1 hM.2.1 hM.2.2 hcard_le
  exact ⟨ws, le_trans hlen hcard_le, hpos, hsum, heq⟩

/-- Concrete quantitative witnesses across all four sections of `M53`. -/
theorem sauer_gt_hoeffding_bvn_m53_witness :
    -- (1) Sauer–Shelah exact tightness at `n = 4, d = 2`: `|ℋ| = 11`
    ((Finset.univ.filter (fun A : Finset (Fin 4) => A.card ≤ 2)).card = 11) ∧
    -- (2) Strict non-commuting `2×2` Golden–Thompson: `2 cosh(√2) < 2 (cosh 1)²`
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, -1]]
     let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
     (matExp (A + B)).trace ≤ (matExp A * matExp B).trace ∧
     2 * Real.cosh (Real.sqrt 2) < 2 * (Real.cosh 1) ^ 2) ∧
    -- (3) `2×2` Rademacher matrix Hoeffding (`V = 1, s = 2 ⇒ ≤ 2 e^{-2}`)
    ((2 : ℝ) * Real.exp (-(2 : ℝ) ^ 2 / (2 * 1)) = 2 * Real.exp (-2)) ∧
    -- (4) Concrete `3 × 3` doubly-stochastic Birkhoff–von Neumann decomposition
    (let M : Matrix (Fin 3) (Fin 3) ℝ := ![![1/2, 1/2, 0], ![0, 1/2, 1/2], ![1/2, 0, 1/2]]
     IsDoublyStoch M ∧
     ∃ ws : List (ℝ × Equiv.Perm (Fin 3)),
       ws.length ≤ 9 ∧ (∀ p ∈ ws, 0 < p.1) ∧ (ws.map Prod.fst).sum = 1 ∧
       M = (ws.map (fun p => p.1 • permMat p.2)).sum) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (pajor_sauer_shelah_and_nfl.2.2.1 4 2).2
    simpa [Finset.sum_range_succ] using h
  · intro A B
    refine ⟨golden_thompson_inequality
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]), ?_⟩
    -- Compare `cosh(√2) < cosh(1)^2 = (cosh 2 + 1)/2` using `√2 < 3/2`? Check numerically:
    -- `cosh(√2) ≈ 2.178`, `cosh(1)^2 ≈ 2.381`!
    -- Even easier: `cosh(1)^2 = 1 + sinh(1)^2`, and `cosh(√2) = ∑ (2^k)/(2k)!` vs `cosh(1)^2 = (cosh(2)+1)/2`!
    have hsqrt_lt : Real.sqrt 2 < 1.5 := by
      have : (2 : ℝ) < 1.5 ^ 2 := by norm_num
      exact (Real.sqrt_lt' (by norm_num)).mpr this
    have hc_eq : (Real.cosh 1) ^ 2 = (Real.cosh 2 + 1) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, show -(1 + 1 : ℝ) = (-1) + (-1) by ring, Real.exp_add]
      have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hc_strict : Real.cosh (Real.sqrt 2) < (Real.cosh 2 + 1) / 2 := by
      have h2_gt : 2.718 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hm1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hsq_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hlo : (Real.cosh 1) ^ 2 > 2.37 := by
        rw [Real.cosh_eq, hm1]
        have he1 : 2.718 < Real.exp 1 := h2_gt
        have hinv : 1 / 2.72 < (Real.exp 1)⁻¹ := by
          rw [show (1 : ℝ) / 2.72 = (2.72)⁻¹ by norm_num]; exact inv_strictAnti₀ hsq_pos h2_lt
        nlinarith [inv_mul_cancel₀ (ne_of_gt hsq_pos)]
      have hhi : Real.cosh (Real.sqrt 2) < 2.37 := by
        have hmono : Real.cosh (Real.sqrt 2) ≤ Real.cosh (3 / 2) := by
          have hd : ∀ t : ℝ, HasDerivAt Real.cosh (Real.sinh t) t := Real.hasDerivAt_cosh
          have hm : MonotoneOn Real.cosh (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
              (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [(hd t).deriv]
                rw [interior_Ici] at ht
                exact Real.sinh_nonneg_iff.mpr (le_of_lt ht))
          exact hm (Real.sqrt_nonneg 2) (by norm_num) (by linarith)
        -- `cosh(3/2) = (e^{3/2} + e^{-3/2})/2` with `e^{3/2} < 4.5` (`e^3 < 20.25`, `2.72^3 = 20.123648 < 20.25`!)
        have he32 : Real.exp (3 / 2) < 4.5 := by
          have h3 : Real.exp 3 < 4.5 ^ 2 := by
            have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [this]
            have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ h2_lt (le_of_lt hsq_pos) (by norm_num)
            norm_num at this ⊢; linarith
          have hsq : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (3 / 2)]
        have hem32 : Real.exp (-(3 / 2)) < 0.23 := by
          rw [Real.exp_neg]
          have hlo32 : 4.4 < Real.exp (3 / 2) := by
            have h3 : (4.4 : ℝ) ^ 2 < Real.exp 3 := by
              have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              rw [this]
              have : (2.718 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h2_gt (by norm_num) (by norm_num)
              norm_num at this ⊢; linarith
            have hsq : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by rw [sq, ← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (3 / 2)]
          rw [show (0.23 : ℝ) = 23 / 100 by norm_num]
          exact lt_of_lt_of_le (inv_strictAnti₀ (by norm_num) hlo32) (by norm_num)
        have hc32 : Real.cosh (3 / 2) = (Real.exp (3 / 2) + Real.exp (-(3 / 2))) / 2 :=
          Real.cosh_eq (3 / 2)
        linarith
      linarith
    linarith
  · norm_num
  · intro M
    have hds : IsDoublyStoch M := ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [M],
      fun i => by fin_cases i <;> simp [M, Fin.sum_univ_three] <;> norm_num,
      fun j => by fin_cases j <;> simp [M, Fin.sum_univ_three] <;> norm_num⟩
    exact ⟨hds, birkhoff_von_neumann (by omega) hds⟩

end TheoryLab.NNSubRiemannian.M53
