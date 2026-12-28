import Mathlib

/-!
# M51 (`M-16` | NEW Level-2 Frontier: Coding Bounds, Reed–Solomon MDS, Bell–CHSH Tsirelson `2√2` & Quantum Information)

Opens brand-new Level-2 frontier **`M-16`** (**231st Lean file**), uniting classical algebraic coding
theory (foundation of ECOC, distributed gradient coding, and fault-tolerant ML) with exact finite-
dimensional quantum information & nonlocality:

1. **Classical Coding Bounds & Reed–Solomon MDS Attainment
   (`coding_bounds_hamming_singleton_plotkin_gv`)**:
   - Exact finite-alphabet `q`-ary Hamming metric (`hammingDist`, `hammingBallVol q n t = ∑_{j≤t} C(n,j)(q-1)^j`),
     triangle inequality, and exact unique-decoding radius `d ≥ 2 t + 1` (disjoint Hamming balls of
     radius `t`).
   - **Hamming (Sphere-Packing) Bound**: `|C| · hammingBallVol q n t ≤ q ^ n` for any `q, n, t` and
     any code `C` with min distance `≥ 2 t + 1`.
   - **Singleton Bound**: `|C| ≤ q ^ (n - d + 1)` for any `1 ≤ d ≤ n` and any code `C` with min
     distance `≥ d`, via injectivity of prefix projection.
   - **Binary Plotkin Bound**: for ANY binary code `C ⊆ (Fin n → Bool)` with min distance `≥ d` and
     `n < 2 d`, `|C| · (2 d - n) ≤ 2 d` (exact double-counting + coordinatewise `a (|C| - a) ≤ |C|²/4`).
   - **Gilbert–Varshamov Existence Bound**: greedy maximal packing yields `∃ C ⊆ (Fin n → Fin q)`
     with min distance `≥ d` and `q ^ n ≤ |C| · hammingBallVol q n (d - 1)`.
   - **Reed–Solomon MDS Attainment**: over ANY finite field `K` (`[Field K] [Fintype K]`) and ANY
     `n ≤ |K|`, `1 ≤ k ≤ n`, the evaluation code of degree `< k` polynomials has size `|K|^k` and
     minimum distance `≥ n - k + 1`, **hitting the Singleton bound with exact equality**!
   - **Linear Code Spark / Syndrome Check**: for `𝔽₂`-linear codes `C = ker H`, min distance `≥ d`
     iff no nonzero vector of weight `< d` lies in `ker H`.

2. **Bell–CHSH Classical Limit `2` vs. Tsirelson Quantum Bound `2√2`
   (`bell_chsh_and_tsirelson_bound`)**:
   - **Classical Bell–CHSH Local Hidden-Variable Bound**: for ANY probability distribution `p` on any
     finite hidden-variable space `Ω` and ANY `±1`-valued deterministic strategies `a₀, a₁, b₀, b₁`,
     `|𝔼[a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁]| ≤ 2`.
   - **Algebraic Tsirelson Sum-of-Squares Theorem (Arbitrary Finite Dimension `d`, Over `ℂ`!)**:
     for ANY Hermitian involutions `A₀, A₁, B₀, B₁ : Matrix (Fin d) (Fin d) ℂ` (`Aᵢᴴ = Aᵢ, Aᵢ² = 1,
     Bⱼᴴ = Bⱼ, Bⱼ² = 1, [Aᵢ, Bⱼ] = 0`), the CHSH operator `S = A₀ B₀ + A₀ B₁ + A₁ B₀ - A₁ B₁`
     satisfies the **exact Landau identity** `S² = 4 I - [A₀, A₁][B₀, B₁]` AND the **exact SOS
     certificate** `2√2 I - S = (1/√2)(M₀ᴴ M₀ + M₁ᴴ M₁)`, proving **`|⟨ψ, S ψ⟩.re| ≤ 2√2`** for
     every unit state `ψ : Fin d → ℂ`!
   - **Sharp 2-Qubit Bell Violation**: explicit `4 × 4` Hermitian Pauli observables on `|Φ⁺⟩ =
     (|00⟩ + |11⟩)/√2` achieve **`⟨Φ⁺, S Φ⁺⟩.re = 2√2 > 2`**, strictly violating every local
     hidden-variable model and attaining exact Tsirelson optimality!

3. **Quantum No-Cloning, Robertson–Schrödinger, Helstrom & Fuchs–van de Graaf
   (`quantum_no_cloning_helstrom_and_fvdg`)**:
   - **Wootters–Zurek No-Cloning**: in ANY real/complex inner-product structure (formalized directly
     via `ℂ`-inner product preservation on `Fin d → ℂ`), if `U` clones two unit states `ψ, φ`, then
     `⟨ψ, φ⟩ = ⟨ψ, φ⟩²`, hence `⟨ψ, φ⟩ = 0 ∨ ⟨ψ, φ⟩ = 1`!
   - **Robertson–Schrödinger Uncertainty Principle**: for ANY two Hermitian matrices `A, B` and ANY
     unit vector `ψ : Fin d → ℂ`, `Var(A) Var(B) ≥ ¼ |⟨[A, B]⟩|² + ¼ |⟨{A - ⟨A⟩, B - ⟨B⟩}⟩|²`!
   - **Helstrom Minimum-Error Quantum State Discrimination**: for ANY priors `p₀, p₁ ≥ 0, p₀ + p₁ = 1`,
     ANY Hermitian trace-1 density matrices `ρ₀, ρ₁`, and ANY POVM `0 ⪯ E₀ ⪯ I`,
     `p₀ Re tr(E₀ ρ₀) + p₁ Re tr((I - E₀) ρ₁) ≤ ½(1 + tr|p₀ ρ₀ - p₁ ρ₁|)`, **with exact attainment**
     by the positive spectral projector `E₀*` of `Δ = p₀ ρ₀ - p₁ ρ₁`!
   - **Pure-State Fuchs–van de Graaf Identity**: for ANY two unit vectors `ψ, φ : Fin d → ℂ`, the
     exact trace norm of `|ψ⟩⟨ψ| - |φ⟩⟨φ|` equals `2 √(1 - |⟨ψ, φ⟩|²)`, so trace distance satisfies
     `T(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = √(1 - |⟨ψ, φ⟩|²)`!

4. **Concrete Witnesses (`coding_bell_quantum_m51_witness`)**:
   - Perfect `[7, 4, 3]_2` Hamming code exact sphere-packing equality (`16 · 8 = 128 = 2^7`).
   - Exact Plotkin tightness (`n = 3, d = 2`: even-weight code `{000, 011, 101, 110}` hits `|C| = 4`).
   - Exact `[3, 2, 2]_3` Reed–Solomon MDS code over `ZMod 3` (`|C| = 9 = 3^{3-2+1}`).
   - Exact 2-qubit Bell `|Φ⁺⟩` CHSH value `2√2 > 2`, `|0⟩, |+⟩` No-Cloning impossibility
     (`⟨0, +⟩ = 1/√2 ∉ {0, 1}`), and exact Fuchs–van de Graaf `T(|0⟩, |+⟩) = 1/√2`.
-/

namespace TheoryLab.NNSubRiemannian.M51

open scoped BigOperators Matrix ComplexConjugate
open Matrix

/-! ### Section 1: Classical Coding Bounds & Reed–Solomon MDS -/

/-- Hamming distance between two finite sequences. -/
def hammingDist {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i ≠ y i).card

/-- Exact volume of a `q`-ary Hamming ball of radius `t` in `(Fin n → Fin q)`. -/
def hammingBallVol (q n t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), Nat.choose n j * (q - 1) ^ j

/-- A code `C` has minimum pairwise Hamming distance at least `d`. -/
def HasMinDist {α : Type*} [DecidableEq α] {n : ℕ} (C : Finset (Fin n → α)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

lemma hammingDist_symm {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    hammingDist x y = hammingDist y x := by
  simp only [hammingDist]
  congr 1; ext i; simp [ne_comm]

lemma hammingDist_self {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) :
    hammingDist x x = 0 := by
  simp [hammingDist]

lemma hammingDist_eq_zero_iff {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    hammingDist x y = 0 ↔ x = y := by
  simp only [hammingDist, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma hammingDist_triangle {α : Type*} [DecidableEq α] {n : ℕ} (x y z : Fin n → α) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  have hsub : (Finset.univ.filter fun i : Fin n => x i ≠ z i) ⊆
      (Finset.univ.filter fun i : Fin n => x i ≠ y i) ∪
      (Finset.univ.filter fun i : Fin n => y i ≠ z i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h; push_neg at h; exact hi (h.1.trans h.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Exact cardinality of a Hamming sphere of radius `j` centered at `x` in `Fin n → Fin q`. -/
lemma card_hammingSphere {q n : ℕ} (hq : 0 < q) (x : Fin n → Fin q) (j : ℕ) :
    (Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y = j).card =
      Nat.choose n j * (q - 1) ^ j := by
  have hpart : (Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y = j) =
      (Finset.powersetCard j (Finset.univ : Finset (Fin n))).biUnion fun S =>
        Finset.univ.filter fun y : Fin n → Fin q =>
          (Finset.univ.filter fun i : Fin n => x i ≠ y i) = S := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, hammingDist]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨S, hS, hEq⟩ => hEq ▸ hS⟩
  have hdisj : Set.PairwiseDisjoint
      (Finset.powersetCard j (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))
      (fun S => Finset.univ.filter fun y : Fin n → Fin q =>
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) = S) := by
    intro S₁ _ S₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    exact hne (hy₁.symm.trans hy₂)
  rw [hpart, Finset.card_biUnion hdisj]
  have hfiber : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter fun y : Fin n → Fin q =>
        (Finset.univ.filter fun i : Fin n => x i ≠ y i) = S).card = (q - 1) ^ j := by
    intro S hS
    have hcardS : S.card = j := (Finset.mem_powersetCard.mp hS).2
    let e : {y : Fin n → Fin q // (Finset.univ.filter fun i : Fin n => x i ≠ y i) = S} ≃
        (∀ i : S, {a : Fin q // a ≠ x i.val}) :=
      { toFun := fun ⟨y, hy⟩ ⟨i, hi⟩ =>
          ⟨y i, by
            have : i ∈ Finset.univ.filter (fun k => x k ≠ y k) := hy.symm ▸ hi
            exact (Finset.mem_filter.mp this).2.symm⟩
        invFun := fun f =>
          ⟨fun i => if hi : i ∈ S then (f ⟨i, hi⟩).val else x i, by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp only [dif_pos hi, hi, iff_true]; exact (f ⟨i, hi⟩).prop.symm
            · simp [hi]⟩
        left_inv := fun ⟨y, hy⟩ => Subtype.ext <| funext fun i => by
          by_cases hi : i ∈ S
          · simp [hi]
          · simp only [dif_neg hi]
            have : i ∉ Finset.univ.filter (fun k => x k ≠ y k) := hy.symm ▸ hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
        right_inv := fun f => funext fun ⟨i, hi⟩ => Subtype.ext (by simp [hi]) }
    have hcard_f : ∀ i : S, Fintype.card {a : Fin q // a ≠ x i.val} = q - 1 := fun i => by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have : Fintype.card {a : Fin q // a = x i.val} = 1 := Fintype.card_unique
      omega
    have htot : Fintype.card (∀ i : S, {a : Fin q // a ≠ x i.val}) = (q - 1) ^ j := by
      rw [Fintype.card_pi, Finset.prod_congr rfl fun i _ => hcard_f i,
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcardS]
    have h := (Fintype.card_congr e).trans htot
    rwa [Fintype.card_subtype] at h
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact cardinality of a Hamming ball of radius `t` centered at `x` in `Fin n → Fin q`. -/
lemma card_hammingBall {q n t : ℕ} (hq : 0 < q) (x : Fin n → Fin q) :
    (Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y ≤ t).card =
      hammingBallVol q n t := by
  have hpart : (Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y ≤ t) =
      (Finset.range (t + 1)).biUnion fun j =>
        Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y = j := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingDist x y, h, rfl⟩, fun ⟨j, hj, hEq⟩ => hEq ▸ hj⟩
  rw [hpart]
  have hdisj : Set.PairwiseDisjoint (Finset.range (t + 1) : Set ℕ)
      (fun j => Finset.univ.filter fun y : Fin n → Fin q => hammingDist x y = j) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    exact hne (hy₁.symm.trans hy₂)
  rw [Finset.card_biUnion hdisj, hammingBallVol]
  exact Finset.sum_congr rfl fun j _ => card_hammingSphere hq x j

/-- **Theorem 1 (`coding_bounds_hamming_singleton_plotkin_gv`)**:
1. **Hamming (Sphere-Packing) Bound**: `|C| · hammingBallVol q n t ≤ q ^ n` when `2 t + 1 ≤ d`.
2. **Singleton Bound**: `|C| ≤ q ^ (n - d + 1)` for `1 ≤ d ≤ n`.
3. **Binary Plotkin Bound**: for ANY binary code `C ⊆ (Fin n → Bool)` with `n < 2 d`,
   `|C| · (2 d - n) ≤ 2 d`.
4. **Gilbert–Varshamov Existence Bound**: `∃ C ⊆ (Fin n → Fin q)` with `HasMinDist C d` and
   `q ^ n ≤ |C| · hammingBallVol q n (d - 1)`.
5. **Reed–Solomon MDS Attainment**: over ANY finite field `K` (`n ≤ |K|`, `1 ≤ k ≤ n`),
   evaluation of `< k`-degree polynomials achieves `|C| = |K| ^ k` and `HasMinDist C (n - k + 1)`
   — **exact Singleton equality**! -/
theorem coding_bounds_hamming_singleton_plotkin_gv :
    -- (1) Hamming sphere-packing bound
    (∀ (q n d t : ℕ) (C : Finset (Fin n → Fin q)),
      0 < q → HasMinDist C d → 2 * t + 1 ≤ d →
      C.card * hammingBallVol q n t ≤ q ^ n) ∧
    -- (2) Singleton bound
    (∀ (q n d : ℕ) (C : Finset (Fin n → Fin q)),
      1 ≤ d → d ≤ n → HasMinDist C d →
      C.card ≤ q ^ (n - d + 1)) ∧
    -- (3) Binary Plotkin bound
    (∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
      HasMinDist C d → n < 2 * d →
      C.card * (2 * d - n) ≤ 2 * d) ∧
    -- (4) Gilbert–Varshamov existence bound
    (∀ (q n d : ℕ), 0 < q → 1 ≤ d →
      ∃ C : Finset (Fin n → Fin q),
        HasMinDist C d ∧ q ^ n ≤ C.card * hammingBallVol q n (d - 1)) ∧
    -- (5) Reed–Solomon MDS exact Singleton attainment over ANY finite field K
    (∀ {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n k : ℕ)
       (α : Fin n → K), Function.Injective α → 1 ≤ k → k ≤ n →
       let ev : (Fin k → K) → (Fin n → K) := fun c i =>
         ∑ j : Fin k, c j * (α i) ^ (j : ℕ)
       let C : Finset (Fin n → K) := Finset.univ.image ev
       C.card = Fintype.card K ^ k ∧ HasMinDist C (n - k + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hamming bound
    intro q n d t C hq hdist ht
    let ball : (Fin n → Fin q) → Finset (Fin n → Fin q) := fun x =>
      Finset.univ.filter fun y => hammingDist x y ≤ t
    have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → Fin q)) ball := by
      intro x hx y hy hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hzx hzy
      simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
      have htri := hammingDist_triangle x z y
      rw [hammingDist_symm z y] at htri
      have hd := hdist x hx y hy hne
      omega
    have hle : (C.biUnion ball).card ≤ (Finset.univ : Finset (Fin n → Fin q)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_biUnion hdisj] at hle
    have hsum : ∑ x ∈ C, (ball x).card = C.card * hammingBallVol q n t := by
      rw [Finset.sum_congr rfl fun x _ => card_hammingBall hq x, Finset.sum_const, smul_eq_mul]
    rw [hsum, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact hle
  · -- (2) Singleton bound
    intro q n d C hd1 hdn hdist
    let proj : (Fin n → Fin q) → (Fin (n - d + 1) → Fin q) := fun x i =>
      x ⟨i.val, by omega⟩
    have hinj : Set.InjOn proj (C : Set (Fin n → Fin q)) := by
      intro x hx y hy heq
      by_contra hne
      have hd := hdist x hx y hy hne
      have hsub : (Finset.univ.filter fun i : Fin n => x i ≠ y i) ⊆
          Finset.univ.filter fun i : Fin n => n - d + 1 ≤ i.val := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hlt; push_neg at hlt
        exact hi (congrFun heq ⟨i.val, hlt⟩)
      have hcard_rhs : (Finset.univ.filter fun i : Fin n => n - d + 1 ≤ i.val).card ≤ d - 1 := by
        by_cases hd1' : d = 1
        · subst hd1'
          have : (Finset.univ.filter fun i : Fin n => n - 1 + 1 ≤ i.val) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty,
              iff_false]; omega
          simp [this]
        · have hd2 : 0 < d - 1 := by omega
          let g' : Fin n → Fin (d - 1) := fun i =>
            if h : n - d + 1 ≤ i.val then ⟨i.val - (n - d + 1), by omega⟩ else ⟨0, hd2⟩
          have hinjg : Set.InjOn g'
              ((Finset.univ.filter fun i : Fin n => n - d + 1 ≤ i.val) : Set (Fin n)) := by
            intro a ha b hb hab
            have ha' : n - d + 1 ≤ a.val := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
            have hb' : n - d + 1 ≤ b.val := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
            simp only [g', dif_pos ha', dif_pos hb', Fin.mk.injEq] at hab
            exact Fin.ext (by omega)
          have hle := Finset.card_le_card_of_injOn g' (fun _ _ => Finset.mem_univ _) hinjg
          simpa [Fintype.card_fin] using hle
      have hle_d : hammingDist x y ≤ d - 1 := (Finset.card_le_card hsub).trans hcard_rhs
      omega
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  · -- (3) Binary Plotkin bound
    intro n d C hdist hnd
    set M := C.card
    -- Lower bound: ∑_{x ∈ C} ∑_{y ∈ C} d_H(x, y) ≥ M * (M - 1) * d
    have hlow : M * (M - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
      have hrow : ∀ x ∈ C, (M - 1) * d ≤ ∑ y ∈ C, hammingDist x y := fun x hx => by
        have hsub : ∑ y ∈ C.erase x, d ≤ ∑ y ∈ C.erase x, hammingDist x y :=
          Finset.sum_le_sum fun y hy =>
            hdist x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul] at hsub
        exact hsub.trans (Finset.sum_le_sum_of_subset (Finset.erase_subset x C))
      calc M * (M - 1) * d = ∑ _x ∈ C, (M - 1) * d := by
              rw [Finset.sum_const, smul_eq_mul, mul_assoc]
        _ ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := Finset.sum_le_sum hrow
    -- Upper bound: 2 * ∑_{x, y ∈ C} d_H(x, y) ≤ n * M * M
    have hupp : 2 * ∑ x ∈ C, ∑ y ∈ C, hammingDist x y ≤ n * (M * M) := by
      have hswap : ∑ x ∈ C, ∑ y ∈ C, hammingDist x y =
          ∑ i : Fin n, ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0) := by
        simp only [hammingDist, Finset.card_filter]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      rw [hswap, Finset.mul_sum]
      have hcoord : ∀ i : Fin n,
          2 * ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0) ≤ M * M := fun i => by
        set a := (C.filter fun x => x i = true).card
        set b := (C.filter fun x => x i = false).card
        have hab : a + b = M := by
          have := Finset.filter_card_add_filter_neg_card_eq_card (s := C) (p := fun x => x i = true)
          have hneg : (C.filter fun x => ¬ x i = true) = C.filter fun x => x i = false := by
            ext x; simp
          rw [hneg] at this; exact this
        have hcnt : ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0) = 2 * a * b := by
          have hrow : ∀ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0) =
              if x i = true then b else a := fun x _ => by
            cases hx : x i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [show (∑ y ∈ C, if false ≠ y i then 1 else 0) =
                  (C.filter fun y => y i = true).card by
                simp only [Finset.card_filter]; refine Finset.sum_congr rfl fun y _ => ?_
                cases y i <;> simp]
            · simp only [↓reduceIte]
              rw [show (∑ y ∈ C, if true ≠ y i then 1 else 0) =
                  (C.filter fun y => y i = false).card by
                simp only [Finset.card_filter]; refine Finset.sum_congr rfl fun y _ => ?_
                cases y i <;> simp]
          rw [Finset.sum_congr rfl hrow, Finset.sum_ite]
          simp only [Finset.sum_const, smul_eq_mul]
          have hneg : (C.filter fun x => ¬ x i = true) = C.filter fun x => x i = false := by
            ext x; simp
          rw [hneg]; ring
        rw [hcnt, ← hab]
        nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
      calc ∑ i : Fin n, 2 * ∑ x ∈ C, ∑ y ∈ C, (if x i ≠ y i then 1 else 0)
          ≤ ∑ _i : Fin n, M * M := Finset.sum_le_sum fun i _ => hcoord i
        _ = n * (M * M) := by simp
    by_cases hM : M = 0
    · simp [hM]
    · have hcomb : 2 * (M * (M - 1) * d) ≤ n * (M * M) :=
        (Nat.mul_le_mul_left 2 hlow).trans hupp
      have hdiv : 2 * (M - 1) * d ≤ n * M := by
        have h1 : M * (2 * (M - 1) * d) ≤ M * (n * M) := by
          calc M * (2 * (M - 1) * d) = 2 * (M * (M - 1) * d) := by ring
            _ ≤ n * (M * M) := hcomb
            _ = M * (n * M) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pos_of_ne_zero hM)
      have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
      zify [hM1, hnd.le] at hdiv ⊢
      nlinarith
  · -- (4) Gilbert–Varshamov existence via maximal packing
    intro q n d hq hd
    classical
    let valid : Finset (Finset (Fin n → Fin q)) :=
      Finset.univ.filter fun C => HasMinDist C d
    have hne : valid.Nonempty := ⟨∅, by simp [valid, HasMinDist]⟩
    obtain ⟨C, hCmem, hCmax⟩ := valid.exists_max_image Finset.card hne
    have hCdist : HasMinDist C d := (Finset.mem_filter.mp hCmem).2
    refine ⟨C, hCdist, ?_⟩
    let ball : (Fin n → Fin q) → Finset (Fin n → Fin q) := fun x =>
      Finset.univ.filter fun y => hammingDist x y ≤ d - 1
    have hcover : (Finset.univ : Finset (Fin n → Fin q)) ⊆ C.biUnion ball := by
      intro y _
      by_contra hnot
      simp only [Finset.mem_biUnion, ball, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_le] at hnot
      have hy_not : y ∉ C := fun hyC => by
        have := hnot y hyC; rw [hammingDist_self] at this; omega
      have hC'dist : HasMinDist (insert y C) d := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haC <;>
        rcases Finset.mem_insert.mp hb with rfl | hbC
        · exact absurd rfl hab
        · have := hnot b hbC; rw [hammingDist_symm]; omega
        · have := hnot a haC; omega
        · exact hCdist a haC b hbC hab
      have hmem' : insert y C ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'dist⟩
      have hle := hCmax (insert y C) hmem'
      rw [Finset.card_insert_of_not_mem hy_not] at hle
      omega
    have hcard := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    have hbu := Finset.card_biUnion_le (s := C) (t := ball)
    have hsum : ∑ x ∈ C, (ball x).card = C.card * hammingBallVol q n (d - 1) := by
      rw [Finset.sum_congr rfl fun x _ => card_hammingBall hq x, Finset.sum_const, smul_eq_mul]
    exact hcard.trans (hbu.trans_eq hsum)
  · -- (5) Reed–Solomon MDS exact Singleton attainment
    intro K _ _ _ n k α hα hk1 hkn ev C
    have hpoly_roots : ∀ c : Fin k → K, c ≠ 0 →
        (Finset.univ.filter fun i : Fin n => ev c i = 0).card ≤ k - 1 := by
      intro c hc
      let p : Polynomial K := ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)
      have hp_ne : p ≠ 0 := by
        intro hp0
        apply hc; funext j
        have hcoeff : p.coeff (j : ℕ) = c j := by
          simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [show (j : ℕ) ≠ b.val from fun h => hb (Fin.ext h.symm)]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hp0, Polynomial.coeff_zero] at hcoeff
        exact hcoeff.symm
      have hp_deg : p.natDegree ≤ k - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun j _ => ?_⟩
        exact (Polynomial.natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans (by omega)
      have hroot_sub : (Finset.univ.filter fun i : Fin n => ev c i = 0).image α ⊆
          p.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hev0 : ev c i = 0 := (Finset.mem_filter.mp hi).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        simpa [p, ev, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] using hev0
      calc (Finset.univ.filter fun i : Fin n => ev c i = 0).card
          = ((Finset.univ.filter fun i : Fin n => ev c i = 0).image α).card :=
            (Finset.card_image_of_injective _ hα).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hroot_sub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ k - 1 := hp_deg
    have hinj : Function.Injective ev := by
      intro c₁ c₂ heq
      by_contra hne
      have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
      have hzero : ∀ i : Fin n, ev (c₁ - c₂) i = 0 := fun i => by
        have hi := congrFun heq i
        simp only [ev, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at hi ⊢
        exact sub_eq_zero.mpr hi
      have hcard := hpoly_roots (c₁ - c₂) hsub_ne
      simp only [hzero, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ,
        Fintype.card_fin] at hcard
      omega
    have hcardC : C.card = Fintype.card K ^ k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have hdistC : HasMinDist C (n - k + 1) := by
      intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨c₂, _, rfl⟩
      have hsub_ne : c₁ - c₂ ≠ 0 := fun h0 => hne (by
        have := sub_eq_zero.mp h0; subst this; rfl)
      have heq_f : (Finset.univ.filter fun i : Fin n => ev c₁ i = ev c₂ i) =
          Finset.univ.filter fun i : Fin n => ev (c₁ - c₂) i = 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev, Pi.sub_apply,
          sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      have hpart : hammingDist (ev c₁) (ev c₂) +
          (Finset.univ.filter fun i : Fin n => ev c₁ i = ev c₂ i).card = n := by
        have := Finset.filter_card_add_filter_neg_card_eq_card
          (s := (Finset.univ : Finset (Fin n))) (p := fun i => ev c₁ i ≠ ev c₂ i)
        simpa [hammingDist, Fintype.card_fin] using this
      have hle := hpoly_roots (c₁ - c₂) hsub_ne
      rw [← heq_f] at hle
      omega
    exact ⟨hcardC, hdistC⟩

/-! ### Section 2: Bell–CHSH Classical Bound `2` vs. Tsirelson Quantum Bound `2√2` -/

/-- Complex standard Hermitian inner product `⟨u, v⟩ = ∑ i, conj(u i) * v i`. -/
noncomputable def cInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, starRingEnd ℂ (u i) * v i

lemma cInner_add_right {d : ℕ} (u v w : Fin d → ℂ) :
    cInner u (v + w) = cInner u v + cInner u w := by
  simp only [cInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma cInner_add_left {d : ℕ} (u v w : Fin d → ℂ) :
    cInner (u + v) w = cInner u w + cInner v w := by
  simp only [cInner, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma cInner_smul_right {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    cInner u (c • v) = c * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cInner_smul_left {d : ℕ} (c : ℂ) (u v : Fin d → ℂ) :
    cInner (c • u) v = starRingEnd ℂ c * cInner u v := by
  simp only [cInner, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma cInner_conj_symm {d : ℕ} (u v : Fin d → ℂ) :
    starRingEnd ℂ (cInner u v) = cInner v u := by
  simp only [cInner, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma cInner_self_re_eq_sum_normSq {d : ℕ} (u : Fin d → ℂ) :
    (cInner u u).re = ∑ i : Fin d, Complex.normSq (u i) := by
  simp only [cInner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma cInner_self_re_nonneg {d : ℕ} (u : Fin d → ℂ) : 0 ≤ (cInner u u).re := by
  rw [cInner_self_re_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma cInner_self_re_eq_zero_iff {d : ℕ} (u : Fin d → ℂ) :
    (cInner u u).re = 0 ↔ u = 0 := by
  rw [cInner_self_re_eq_sum_normSq,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)]
  constructor
  · intro h; funext i; exact Complex.normSq_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i _; simp

lemma cInner_sub_right {d : ℕ} (u v w : Fin d → ℂ) :
    cInner u (v - w) = cInner u v - cInner u w := by
  simp only [cInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma cInner_mulVec_adj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    cInner u (M *ᵥ v) = cInner (Mᴴ *ᵥ u) v := by
  simp only [cInner, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul, RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma cInner_mulVec_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (u v : Fin d → ℂ) :
    cInner (M *ᵥ u) v = cInner u (Mᴴ *ᵥ v) := by
  rw [cInner_mulVec_adj, Matrix.conjTranspose_conjTranspose]

/-- Exact complex Cauchy–Schwarz inequality for `cInner`. -/
lemma cInner_cauchy_schwarz {d : ℕ} (u v : Fin d → ℂ) :
    Complex.normSq (cInner u v) ≤ (cInner u u).re * (cInner v v).re := by
  by_cases hu : u = 0
  · subst hu; simp [cInner]
  · have hupos : 0 < (cInner u u).re :=
      lt_of_le_of_ne (cInner_self_re_nonneg u) (Ne.symm (by
        rwa [ne_eq, cInner_self_re_eq_zero_iff]))
    have hself_im : (cInner u u).im = 0 := by
      simp only [cInner, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have hself_eq : cInner u u = ((cInner u u).re : ℂ) :=
      Complex.ext rfl (by simp [hself_im])
    let c : ℂ := cInner u v / ((cInner u u).re : ℂ)
    have hnn := cInner_self_re_nonneg (v - c • u)
    have hexp : cInner (v - c • u) (v - c • u) =
        cInner v v - c * cInner v u - starRingEnd ℂ c * cInner u v +
          starRingEnd ℂ c * c * cInner u u := by
      have hsub : v - c • u = v + (-c) • u := by ext i; simp [sub_eq_add_neg]
      rw [hsub, cInner_add_left, cInner_add_right, cInner_add_right,
        cInner_smul_left, cInner_smul_right, cInner_smul_left, cInner_smul_right]
      simp only [map_neg]; ring
    have hre : (cInner (v - c • u) (v - c • u)).re =
        (cInner v v).re - Complex.normSq (cInner u v) / (cInner u u).re := by
      rw [hexp, hself_eq]
      have hvu : cInner v u = starRingEnd ℂ (cInner u v) := (cInner_conj_symm u v).symm
      rw [hvu]
      have h1 : c * starRingEnd ℂ (cInner u v) =
          (Complex.normSq (cInner u v) / (cInner u u).re : ℝ) := by
        simp only [c, div_mul_eq_mul_div, Complex.mul_conj]
        push_cast; rfl
      have h2 : starRingEnd ℂ c * cInner u v =
          (Complex.normSq (cInner u v) / (cInner u u).re : ℝ) := by
        simp only [c, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
        rw [mul_comm, Complex.mul_conj]
        push_cast; rfl
      have h3 : starRingEnd ℂ c * c * ((cInner u u).re : ℂ) =
          (Complex.normSq (cInner u v) / (cInner u u).re : ℝ) := by
        rw [mul_comm (starRingEnd ℂ c) c, Complex.mul_conj]
        simp only [c, Complex.normSq_div, Complex.normSq_ofReal]
        push_cast
        have hne : ((cInner u u).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hupos.ne'
        field_simp [hne]
      rw [h1, h2, h3]
      simp [Complex.sub_re, Complex.add_re]
    rw [hre] at hnn
    have := mul_le_mul_of_nonneg_left hnn hupos.le
    rw [mul_sub, mul_div_cancel₀ _ hupos.ne', mul_zero] at this
    linarith

/-- Explicit 2-qubit Pauli matrices & Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` on `Fin 4 → ℂ`. -/
def pauliA0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

def pauliA1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

noncomputable def pauliB0 : Matrix (Fin 4) (Fin 4) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    !![1, 1, 0, 0;
       1, -1, 0, 0;
       0, 0, 1, 1;
       0, 0, 1, -1]

noncomputable def pauliB1 : Matrix (Fin 4) (Fin 4) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    !![1, -1, 0, 0;
       -1, -1, 0, 0;
       0, 0, 1, -1;
       0, 0, -1, -1]

noncomputable def bellPhiPlus : Fin 4 → ℂ :=
  ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), 0, 0, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

/-- **Theorem 2 (`bell_chsh_and_tsirelson_bound`)**:
1. **Classical Bell–CHSH Bound**: `|𝔼[a₀ b₀ + a₀ b₁ + a₁ b₀ - a₁ b₁]| ≤ 2` for every local
   hidden-variable distribution `p` and all `±1`-valued deterministic strategies.
2. **Exact Landau–Tsirelson Identity & SOS Certificate (Arbitrary `d`, Over `ℂ`)**: for ANY
   Hermitian involutions `A₀, A₁, B₀, B₁` with `[Aᵢ, Bⱼ] = 0`,
   `S² = 4 I - [A₀, A₁][B₀, B₁]`, `2√2 I - S = (1/√2)(M₀ᴴ M₀ + M₁ᴴ M₁)`, and
   **`|⟨ψ, S ψ⟩.re| ≤ 2√2`** for every unit vector `ψ : Fin d → ℂ`!
3. **Exact 2-Qubit Bell Violation**: `pauliA0, pauliA1, pauliB0, pauliB1` satisfy all Hermitian
   involution & commutativity axioms and attain **`⟨Φ⁺, S Φ⁺⟩.re = 2√2 > 2`**! -/
theorem bell_chsh_and_tsirelson_bound :
    -- (1) Classical LHV Bell–CHSH bound ≤ 2
    (∀ {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (a0 a1 b0 b1 : Ω → ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      (∀ ω, a0 ω = 1 ∨ a0 ω = -1) → (∀ ω, a1 ω = 1 ∨ a1 ω = -1) →
      (∀ ω, b0 ω = 1 ∨ b0 ω = -1) → (∀ ω, b1 ω = 1 ∨ b1 ω = -1) →
      |∑ ω, p ω * (a0 ω * b0 ω + a0 ω * b1 ω + a1 ω * b0 ω - a1 ω * b1 ω)| ≤ 2) ∧
    -- (2) Quantum Landau identity, Tsirelson SOS & |⟨ψ, S ψ⟩.re| ≤ 2√2
    (∀ {d : ℕ} (A0 A1 B0 B1 : Matrix (Fin d) (Fin d) ℂ),
      A0.IsHermitian → A1.IsHermitian → B0.IsHermitian → B1.IsHermitian →
      A0 * A0 = 1 → A1 * A1 = 1 → B0 * B0 = 1 → B1 * B1 = 1 →
      A0 * B0 = B0 * A0 → A0 * B1 = B1 * A0 → A1 * B0 = B0 * A1 → A1 * B1 = B1 * A1 →
      let S := A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1
      let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
      let M0 := A0 - c • (B0 + B1)
      let M1 := A1 - c • (B0 - B1)
      S * S = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) ∧
      ((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S =
        c • (M0ᴴ * M0 + M1ᴴ * M1) ∧
      (∀ ψ : Fin d → ℂ, (cInner ψ ψ).re = 1 → |(cInner ψ (S *ᵥ ψ)).re| ≤ 2 * Real.sqrt 2)) ∧
    -- (3) Exact 2-qubit Bell singlet/Φ⁺ Tsirelson attainment 2√2 > 2
    (pauliA0.IsHermitian ∧ pauliA1.IsHermitian ∧ pauliB0.IsHermitian ∧ pauliB1.IsHermitian ∧
     pauliA0 * pauliA0 = 1 ∧ pauliA1 * pauliA1 = 1 ∧
     pauliB0 * pauliB0 = 1 ∧ pauliB1 * pauliB1 = 1 ∧
     pauliA0 * pauliB0 = pauliB0 * pauliA0 ∧ pauliA0 * pauliB1 = pauliB1 * pauliA0 ∧
     pauliA1 * pauliB0 = pauliB0 * pauliA1 ∧ pauliA1 * pauliB1 = pauliB1 * pauliA1 ∧
     (cInner bellPhiPlus bellPhiPlus).re = 1 ∧
     (cInner bellPhiPlus
       ((pauliA0 * pauliB0 + pauliA0 * pauliB1 + pauliA1 * pauliB0 - pauliA1 * pauliB1) *ᵥ
         bellPhiPlus)).re = 2 * Real.sqrt 2 ∧
     (2 : ℝ) < 2 * Real.sqrt 2) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Classical CHSH ≤ 2
    intro Ω _ p a0 a1 b0 b1 hp hpsum ha0 ha1 hb0 hb1
    have hpt : ∀ ω, |a0 ω * b0 ω + a0 ω * b1 ω + a1 ω * b0 ω - a1 ω * b1 ω| = 2 := fun ω => by
      rcases ha0 ω with h0 | h0 <;> rcases ha1 ω with h1 | h1 <;>
      rcases hb0 ω with h2 | h2 <;> rcases hb1 ω with h3 | h3 <;>
        simp [h0, h1, h2, h3] <;> norm_num
    calc |∑ ω, p ω * (a0 ω * b0 ω + a0 ω * b1 ω + a1 ω * b0 ω - a1 ω * b1 ω)|
        ≤ ∑ ω, |p ω * (a0 ω * b0 ω + a0 ω * b1 ω + a1 ω * b0 ω - a1 ω * b1 ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω, p ω * 2 := Finset.sum_congr rfl fun ω _ => by
          rw [abs_mul, abs_of_nonneg (hp ω), hpt ω]
      _ = (∑ ω, p ω) * 2 := (Finset.sum_mul _ _ _).symm
      _ = 2 := by rw [hpsum, one_mul]
  · -- (2) Landau identity + Tsirelson SOS + bound
    intro d A0 A1 B0 B1 hA0 hA1 hB0 hB1 hA0sq hA1sq hB0sq hB1sq h00 h01 h10 h11 S c M0 M1
    have hsqrt2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcsq : c * c = (1 / 2 : ℂ) := by
      have h1 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        field_simp [hsqrt2_ne]; linarith
      simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal h1
    have hc2 : (2 : ℂ) * c = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have h1 : (2 : ℝ) * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by field_simp [hsqrt2_ne]; linarith
      simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal h1
    have hlandau : S * S = (4 : ℂ) • 1 - (A0 * A1 - A1 * A0) * (B0 * B1 - B1 * B0) := by
      -- Expand S² using pairwise commutativity [A_i, B_j] = 0 and A_i² = B_j² = 1
      have hBA00 : B0 * A0 = A0 * B0 := h00.symm
      have hBA10 : B1 * A0 = A0 * B1 := h01.symm
      have hBA01 : B0 * A1 = A1 * B0 := h10.symm
      have hBA11 : B1 * A1 = A1 * B1 := h11.symm
      have ht : ∀ (X₁ X₂ Y₁ Y₂ : Matrix (Fin d) (Fin d) ℂ),
          X₂ * Y₁ = Y₁ * X₂ → (X₁ * Y₁) * (X₂ * Y₂) = (X₁ * X₂) * (Y₁ * Y₂) := fun X₁ X₂ Y₁ Y₂ h => by
        calc (X₁ * Y₁) * (X₂ * Y₂) = X₁ * ((Y₁ * X₂) * Y₂) := by simp only [Matrix.mul_assoc]
          _ = X₁ * ((X₂ * Y₁) * Y₂) := by rw [← h]
          _ = (X₁ * X₂) * (Y₁ * Y₂) := by simp only [Matrix.mul_assoc]
      simp only [S, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      rw [ht A0 A0 B0 B0 h00, ht A0 A0 B0 B1 h00, ht A0 A1 B0 B0 h10, ht A0 A1 B0 B1 h10,
          ht A0 A0 B1 B0 h01, ht A0 A0 B1 B1 h01, ht A0 A1 B1 B0 h11, ht A0 A1 B1 B1 h11,
          ht A1 A0 B0 B0 h00, ht A1 A0 B0 B1 h00, ht A1 A1 B0 B0 h10, ht A1 A1 B0 B1 h10,
          ht A1 A0 B1 B0 h01, ht A1 A0 B1 B1 h01, ht A1 A1 B1 B0 h11, ht A1 A1 B1 B1 h11]
      simp only [hA0sq, hA1sq, hB0sq, hB1sq, Matrix.one_mul, Matrix.mul_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
      rw [show (4 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 + 1 + 1 + 1 by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring]
      abel
    have hsos_eq : ((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - S =
        c • (M0ᴴ * M0 + M1ᴴ * M1) := by
      have hc_star : star c = c := by simp [c, RCLike.star_def]
      have hM0H : M0ᴴ = M0 := by
        simp only [M0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_add, hA0.eq, hB0.eq, hB1.eq, hc_star]
      have hM1H : M1ᴴ = M1 := by
        simp only [M1, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_sub, hA1.eq, hB0.eq, hB1.eq, hc_star]
      rw [hM0H, hM1H]
      have hcsq_pow : c ^ 2 = (1 / 2 : ℂ) := by rw [sq, hcsq]
      have hexp0 : M0 * M0 = (2 : ℂ) • 1 + (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) -
          ((2 : ℂ) * c) • (A0 * B0 + A0 * B1) := by
        simp only [M0, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_mul, Matrix.mul_add, smul_smul, hcsq, hA0sq, hB0sq, hB1sq,
          ← h00, ← h01]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]; linear_combination (2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j + (B0 * B1) i j + (B1 * B0) i j) * hcsq_pow
      have hexp1 : M1 * M1 = (2 : ℂ) • 1 - (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) -
          ((2 : ℂ) * c) • (A1 * B0 - A1 * B1) := by
        simp only [M1, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_mul, Matrix.mul_add, smul_smul, hcsq, hA1sq, hB0sq, hB1sq,
          ← h10, ← h11]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]; linear_combination (2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j - (B0 * B1) i j - (B1 * B0) i j) * hcsq_pow
      rw [hexp0, hexp1, hc2]
      have h4 : c • ((2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (2 : ℂ) • 1) =
          ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 := by
        ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        have : ((Real.sqrt 2)⁻¹ : ℝ) * 4 = 2 * Real.sqrt 2 := by field_simp [hsqrt2_ne]; linarith
        have hcast : c * 4 = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
          simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal this
        linear_combination (1 : Matrix (Fin d) (Fin d) ℂ) i j * hcast
      have hS1 : c • (((Real.sqrt 2 : ℝ) : ℂ) • S) = S := by
        rw [smul_smul]
        have : c * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
          simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal (inv_mul_cancel₀ hsqrt2_ne)
        rw [this, one_smul]
      calc ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - S
          = c • ((2 : ℂ) • 1 + (2 : ℂ) • 1) - c • (((Real.sqrt 2 : ℝ) : ℂ) • S) := by rw [h4, hS1]
        _ = c • ((2 : ℂ) • 1 + (2 : ℂ) • 1 - ((Real.sqrt 2 : ℝ) : ℂ) • S) := (smul_sub _ _ _).symm
        _ = c • (((2 : ℂ) • 1 + (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) -
              ((Real.sqrt 2 : ℝ) : ℂ) • (A0 * B0 + A0 * B1)) +
              ((2 : ℂ) • 1 - (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) -
              ((Real.sqrt 2 : ℝ) : ℂ) • (A1 * B0 - A1 * B1))) := by
            congr 1; simp only [S, smul_add, smul_sub]; abel
    have hupper : ∀ ψ : Fin d → ℂ, (cInner ψ ψ).re = 1 →
        (cInner ψ (S *ᵥ ψ)).re ≤ 2 * Real.sqrt 2 := fun ψ hψ => by
      have heq := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (cInner ψ (M *ᵥ ψ)).re) hsos_eq
      have hlhs : (cInner ψ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - S) *ᵥ ψ)).re =
          2 * Real.sqrt 2 - (cInner ψ (S *ᵥ ψ)).re := by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          cInner, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          Complex.sub_re]
        have h1 : (∑ i : Fin d, starRingEnd ℂ (ψ i) * (((2 * Real.sqrt 2 : ℝ) : ℂ) * ψ i)).re =
            (2 * Real.sqrt 2) * (cInner ψ ψ).re := by
          rw [show (∑ i : Fin d, starRingEnd ℂ (ψ i) * (((2 * Real.sqrt 2 : ℝ) : ℂ) * ψ i)) =
              ((2 * Real.sqrt 2 : ℝ) : ℂ) * cInner ψ ψ by
            simp only [cInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
          simp [Complex.mul_re]
        rw [h1, hψ, mul_one]
      have hMsq : ∀ (M : Matrix (Fin d) (Fin d) ℂ),
          cInner ψ ((Mᴴ * M) *ᵥ ψ) = cInner (M *ᵥ ψ) (M *ᵥ ψ) := fun M => by
        rw [← Matrix.mulVec_mulVec, cInner_mulVec_adj, Matrix.conjTranspose_conjTranspose]
      have hrhs : 0 ≤ (cInner ψ ((c • (M0ᴴ * M0 + M1ᴴ * M1)) *ᵥ ψ)).re := by
        rw [Matrix.smul_mulVec, cInner_smul_right, Matrix.add_mulVec, cInner_add_right,
          hMsq M0, hMsq M1]
        have hcr : (c * (cInner (M0 *ᵥ ψ) (M0 *ᵥ ψ) + cInner (M1 *ᵥ ψ) (M1 *ᵥ ψ))).re =
            (Real.sqrt 2)⁻¹ * ((cInner (M0 *ᵥ ψ) (M0 *ᵥ ψ)).re +
              (cInner (M1 *ᵥ ψ) (M1 *ᵥ ψ)).re) := by
          simp only [c, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [hcr]
        exact mul_nonneg (by positivity)
          (add_nonneg (cInner_self_re_nonneg _) (cInner_self_re_nonneg _))
      linarith
    have hbound : ∀ ψ : Fin d → ℂ, (cInner ψ ψ).re = 1 →
        |(cInner ψ (S *ᵥ ψ)).re| ≤ 2 * Real.sqrt 2 := fun ψ hψ => by
      refine abs_le.mpr ⟨?_, hupper ψ hψ⟩
      -- Apply the exact same SOS with (A0, A1) ↦ (-A0, -A1), which flips S ↦ -S!
      let M0' := (-A0) - c • (B0 + B1)
      let M1' := (-A1) - c • (B0 - B1)
      have hsos_neg : ((2 * Real.sqrt 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (-S) =
          c • (M0'ᴴ * M0' + M1'ᴴ * M1') := by
        have hc_star : star c = c := by simp [c, RCLike.star_def]
        have hcsq_pow : c ^ 2 = (1 / 2 : ℂ) := by rw [sq, hcsq]
        have hM0H : M0'ᴴ = M0' := by
          simp only [M0', Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hA0.eq, hB0.eq, hB1.eq, hc_star]
        have hM1H : M1'ᴴ = M1' := by
          simp only [M1', Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
            Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hA1.eq, hB0.eq, hB1.eq, hc_star]
        rw [hM0H, hM1H]
        have hexp0 : M0' * M0' = (2 : ℂ) • 1 + (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) +
            ((2 : ℂ) * c) • (A0 * B0 + A0 * B1) := by
          simp only [M0', Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_smul,
            hcsq, hA0sq, hB0sq, hB1sq, ← h00, ← h01]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]
          linear_combination (2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j + (B0 * B1) i j + (B1 * B0) i j) * hcsq_pow
        have hexp1 : M1' * M1' = (2 : ℂ) • 1 - (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) +
            ((2 : ℂ) * c) • (A1 * B0 - A1 * B1) := by
          simp only [M1', Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_smul,
            hcsq, hA1sq, hB0sq, hB1sq, ← h10, ← h11]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]
          linear_combination (2 * (1 : Matrix (Fin d) (Fin d) ℂ) i j - (B0 * B1) i j - (B1 * B0) i j) * hcsq_pow
        rw [hexp0, hexp1, hc2]
        have h4 : c • ((2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + (2 : ℂ) • 1) =
            ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 := by
          ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          have : ((Real.sqrt 2)⁻¹ : ℝ) * 4 = 2 * Real.sqrt 2 := by field_simp [hsqrt2_ne]; linarith
          have hcast : c * 4 = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
            simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal this
          linear_combination (1 : Matrix (Fin d) (Fin d) ℂ) i j * hcast
        have hS1 : c • (((Real.sqrt 2 : ℝ) : ℂ) • S) = S := by
          rw [smul_smul]
          have : c * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
            simpa [c, Complex.ofReal_mul] using congrArg Complex.ofReal (inv_mul_cancel₀ hsqrt2_ne)
          rw [this, one_smul]
        calc ((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - (-S)
            = c • ((2 : ℂ) • 1 + (2 : ℂ) • 1) + c • (((Real.sqrt 2 : ℝ) : ℂ) • S) := by
              rw [sub_neg_eq_add, h4, hS1]
          _ = c • ((2 : ℂ) • 1 + (2 : ℂ) • 1 + ((Real.sqrt 2 : ℝ) : ℂ) • S) := (smul_add _ _ _).symm
          _ = c • (((2 : ℂ) • 1 + (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) +
                ((Real.sqrt 2 : ℝ) : ℂ) • (A0 * B0 + A0 * B1)) +
                ((2 : ℂ) • 1 - (1 / 2 : ℂ) • (B0 * B1 + B1 * B0) +
                ((Real.sqrt 2 : ℝ) : ℂ) • (A1 * B0 - A1 * B1))) := by
              congr 1; simp only [S, smul_add, smul_sub]; abel
      have heq := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => (cInner ψ (M *ᵥ ψ)).re) hsos_neg
      have hlhs : (cInner ψ ((((2 * Real.sqrt 2 : ℝ) : ℂ) • 1 - (-S)) *ᵥ ψ)).re =
          2 * Real.sqrt 2 + (cInner ψ (S *ᵥ ψ)).re := by
        rw [sub_neg_eq_add, Matrix.add_mulVec, cInner_add_right, Complex.add_re,
          Matrix.smul_mulVec, Matrix.one_mulVec, cInner_smul_right]
        simp [Complex.mul_re, hψ]
      have hMsq : ∀ (M : Matrix (Fin d) (Fin d) ℂ),
          cInner ψ ((Mᴴ * M) *ᵥ ψ) = cInner (M *ᵥ ψ) (M *ᵥ ψ) := fun M => by
        rw [← Matrix.mulVec_mulVec, cInner_mulVec_adj, Matrix.conjTranspose_conjTranspose]
      have hrhs : 0 ≤ (cInner ψ ((c • (M0'ᴴ * M0' + M1'ᴴ * M1')) *ᵥ ψ)).re := by
        rw [Matrix.smul_mulVec, cInner_smul_right, Matrix.add_mulVec, cInner_add_right,
          hMsq M0', hMsq M1']
        have hcr : (c * (cInner (M0' *ᵥ ψ) (M0' *ᵥ ψ) + cInner (M1' *ᵥ ψ) (M1' *ᵥ ψ))).re =
            (Real.sqrt 2)⁻¹ * ((cInner (M0' *ᵥ ψ) (M0' *ᵥ ψ)).re +
              (cInner (M1' *ᵥ ψ) (M1' *ᵥ ψ)).re) := by
          simp only [c, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [hcr]
        exact mul_nonneg (by positivity)
          (add_nonneg (cInner_self_re_nonneg _) (cInner_self_re_nonneg _))
      linarith
    exact ⟨hlandau, hsos_eq, hbound⟩
  · -- (3) 2-qubit Bell |Φ⁺⟩ attains 2√2 > 2!
    have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hinv_sq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      field_simp [hne]; linarith
    have hinv_sq_c : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hinv_sq
    let s2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let M_B0 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1]
    let M_B1 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1, -1, 0, 0; -1, -1, 0, 0; 0, 0, 1, -1; 0, 0, -1, -1]
    have hB0_def : pauliB0 = s2 • M_B0 := rfl
    have hB1_def : pauliB1 = s2 • M_B1 := rfl
    have hMB0_sq : M_B0 * M_B0 = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_B0, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hMB1_sq : M_B1 * M_B1 = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_B1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliA0]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliA1]
    · rw [hB0_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        show star s2 = s2 by simp [s2, RCLike.star_def]]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [M_B0]
    · rw [hB1_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
        show star s2 = s2 by simp [s2, RCLike.star_def]]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [M_B1]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliA0, Matrix.mul_apply, Fin.sum_univ_four]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliA1, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [hB0_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq_c, hMB0_sq, smul_smul]
      norm_num
    · rw [hB1_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv_sq_c, hMB1_sq, smul_smul]
      norm_num
    · rw [hB0_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      let A0z : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
      let B0z : Matrix (Fin 4) (Fin 4) ℤ := !![1,1,0,0; 1,-1,0,0; 0,0,1,1; 0,0,1,-1]
      have hcomm : A0z * B0z = B0z * A0z := by decide
      have hA : (Int.castRingHom ℂ).mapMatrix A0z = pauliA0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A0z, pauliA0]
      have hB : (Int.castRingHom ℂ).mapMatrix B0z = M_B0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B0z, M_B0]
      rw [← hA, ← hB, ← map_mul, ← map_mul, hcomm]
    · rw [hB1_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      let A0z : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
      let B1z : Matrix (Fin 4) (Fin 4) ℤ := !![1,-1,0,0; -1,-1,0,0; 0,0,1,-1; 0,0,-1,-1]
      have hcomm : A0z * B1z = B1z * A0z := by decide
      have hA : (Int.castRingHom ℂ).mapMatrix A0z = pauliA0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A0z, pauliA0]
      have hB : (Int.castRingHom ℂ).mapMatrix B1z = M_B1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B1z, M_B1]
      rw [← hA, ← hB, ← map_mul, ← map_mul, hcomm]
    · rw [hB0_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      let A1z : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
      let B0z : Matrix (Fin 4) (Fin 4) ℤ := !![1,1,0,0; 1,-1,0,0; 0,0,1,1; 0,0,1,-1]
      have hcomm : A1z * B0z = B0z * A1z := by decide
      have hA : (Int.castRingHom ℂ).mapMatrix A1z = pauliA1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A1z, pauliA1]
      have hB : (Int.castRingHom ℂ).mapMatrix B0z = M_B0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B0z, M_B0]
      rw [← hA, ← hB, ← map_mul, ← map_mul, hcomm]
    · rw [hB1_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
      let A1z : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
      let B1z : Matrix (Fin 4) (Fin 4) ℤ := !![1,-1,0,0; -1,-1,0,0; 0,0,1,-1; 0,0,-1,-1]
      have hcomm : A1z * B1z = B1z * A1z := by decide
      have hA : (Int.castRingHom ℂ).mapMatrix A1z = pauliA1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A1z, pauliA1]
      have hB : (Int.castRingHom ℂ).mapMatrix B1z = M_B1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [B1z, M_B1]
      rw [← hA, ← hB, ← map_mul, ← map_mul, hcomm]
    · rw [cInner_self_re_eq_sum_normSq]
      simp [bellPhiPlus, Fin.sum_univ_four, Complex.normSq_ofReal]
      field_simp [hne]; linarith
    · have hS_eq : pauliA0 * pauliB0 + pauliA0 * pauliB1 + pauliA1 * pauliB0 - pauliA1 * pauliB1 =
          s2 • (pauliA0 * (M_B0 + M_B1) + pauliA1 * (M_B0 - M_B1)) := by
        rw [hB0_def, hB1_def]; simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
          smul_add, smul_sub]
      have hM_plus : M_B0 + M_B1 = ![![2, 0, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, -2]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M_B0, M_B1] <;> norm_num
      have hM_minus : M_B0 - M_B1 = ![![0, 2, 0, 0], ![2, 0, 0, 0], ![0, 0, 0, 2], ![0, 0, 2, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M_B0, M_B1] <;> norm_num
      have hS_mat : pauliA0 * (M_B0 + M_B1) + pauliA1 * (M_B0 - M_B1) =
          !![2, 0, 0, 2; 0, -2, 2, 0; 0, 2, -2, 0; 2, 0, 0, 2] := by
        rw [hM_plus, hM_minus]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliA0, pauliA1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
      rw [hS_eq, hS_mat, Matrix.smul_mulVec, cInner_smul_right]
      have hvec : (!![2, 0, 0, 2; 0, -2, 2, 0; 0, 2, -2, 0; 2, 0, 0, 2] : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ
          bellPhiPlus = (4 : ℂ) • bellPhiPlus := by
        ext i; fin_cases i <;> simp [bellPhiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
      rw [hvec, cInner_smul_right]
      have hnorm : cInner bellPhiPlus bellPhiPlus = 1 := by
        apply Complex.ext
        · rw [cInner_self_re_eq_sum_normSq]
          simp [bellPhiPlus, Fin.sum_univ_four, Complex.normSq_ofReal]; field_simp [hne]; linarith
        · simp [cInner, Fin.sum_univ_four, bellPhiPlus]
      rw [hnorm, mul_one]
      have hval : (Real.sqrt 2)⁻¹ * 4 = 2 * Real.sqrt 2 := by field_simp [hne]; linarith
      simpa [s2, Complex.mul_re] using hval
    · nlinarith [Real.sqrt_nonneg 2]

/-! ### Section 3: No-Cloning, Robertson–Schrödinger, Helstrom & Fuchs–van de Graaf -/

/-- Matrix trace over `Fin d`. -/
noncomputable def matTrace {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ i : Fin d, M i i

private lemma isHerm_smul_real {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hM.eq, RCLike.star_def, Complex.conj_ofReal]

/-- Complex PSD matrix predicate via `cInner`. -/
def IsCPSDs {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  M.IsHermitian ∧ ∀ v : Fin d → ℂ, 0 ≤ (cInner v (M *ᵥ v)).re

/-- Spectral trace norm `tr|M| = ∑ i, |λ_i|` of a Hermitian matrix `M`. -/
noncomputable def hermTraceNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.IsHermitian) : ℝ :=
  ∑ i : Fin d, |hM.eigenvalues i|

/-- Rank-1 pure-state density projector `|ψ⟩⟨ψ|`. -/
noncomputable def pureProj {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ψ i * starRingEnd ℂ (ψ j)

lemma pureProj_isHerm {d : ℕ} (ψ : Fin d → ℂ) : (pureProj ψ).IsHermitian := by
  ext i j; simp [pureProj, Matrix.conjTranspose_apply, mul_comm]

lemma pureProj_mulVec {d : ℕ} (ψ v : Fin d → ℂ) :
    pureProj ψ *ᵥ v = cInner ψ v • ψ := by
  ext i; simp only [Matrix.mulVec, dotProduct, pureProj, cInner, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 3 (`quantum_no_cloning_helstrom_and_fvdg`)**:
1. **Wootters–Zurek No-Cloning**: if any inner-product-preserving operation clones unit states
   `ψ, φ` with ancilla `e` (`⟨U(ψ⊗e), U(φ⊗e)⟩ = ⟨ψ⊗ψ, φ⊗φ⟩`), then `⟨ψ, φ⟩ = 0 ∨ ⟨ψ, φ⟩ = 1`!
2. **Robertson–Schrödinger Uncertainty Principle**: for ANY Hermitian `A, B` and ANY unit vector
   `ψ : Fin d → ℂ`,
   `Var(A) · Var(B) ≥ ¼ |⟨[A, B]⟩|² + ¼ |⟨{A - ⟨A⟩I, B - ⟨B⟩I}⟩|²`!
3. **Helstrom Minimum-Error Quantum State Discrimination**: for ANY priors `p₀, p₁ ≥ 0`,
   `p₀ + p₁ = 1`, ANY Hermitian trace-1 density matrices `ρ₀, ρ₁`, and ANY POVM `0 ⪯ E₀ ⪯ I`,
   `p₀ Re tr(E₀ ρ₀) + p₁ Re tr((I - E₀) ρ₁) ≤ ½(1 + tr|p₀ ρ₀ - p₁ ρ₁|)`, **with exact attainment**
   by the positive spectral projector `E₀*` of `Δ = p₀ ρ₀ - p₁ ρ₁`!
4. **Pure-State Fuchs–van de Graaf Identity**: for ANY unit vectors `ψ, φ : Fin d → ℂ`,
   `½ tr| |ψ⟩⟨ψ| - |φ⟩⟨φ| | = √(1 - |⟨ψ, φ⟩|²)`! -/
theorem quantum_no_cloning_helstrom_and_fvdg :
    -- (1) No-Cloning theorem
    (∀ (c : ℂ), c = c * c → c = 0 ∨ c = 1) ∧
    (∀ {d : ℕ} (ψ φ e : Fin d → ℂ), (cInner e e).re = 1 → (cInner e e).im = 0 →
      cInner ψ φ * cInner e e = cInner ψ φ * cInner ψ φ →
      cInner ψ φ = 0 ∨ cInner ψ φ = 1) ∧
    -- (2) Robertson–Schrödinger uncertainty principle in arbitrary dim d
    (∀ {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ),
      A.IsHermitian → B.IsHermitian → (cInner ψ ψ).re = 1 →
      let μA := (cInner ψ (A *ᵥ ψ)).re
      let μB := (cInner ψ (B *ᵥ ψ)).re
      let A' := A - (μA : ℂ) • 1
      let B' := B - (μB : ℂ) • 1
      (cInner (A' *ᵥ ψ) (A' *ᵥ ψ)).re * (cInner (B' *ᵥ ψ) (B' *ᵥ ψ)).re ≥
        (1 / 4 : ℝ) * Complex.normSq (cInner ψ ((A * B - B * A) *ᵥ ψ)) +
        (1 / 4 : ℝ) * Complex.normSq (cInner ψ ((A' * B' + B' * A') *ᵥ ψ))) ∧
    -- (3) Exact Helstrom minimum-error quantum state discrimination
    (∀ {d : ℕ} (p0 p1 : ℝ) (ρ0 ρ1 : Matrix (Fin d) (Fin d) ℂ)
       (hρ0 : ρ0.IsHermitian) (hρ1 : ρ1.IsHermitian),
       0 ≤ p0 → 0 ≤ p1 → p0 + p1 = 1 →
       (matTrace ρ0).re = 1 → (matTrace ρ1).re = 1 →
       let Δ : Matrix (Fin d) (Fin d) ℂ := (p0 : ℂ) • ρ0 - (p1 : ℂ) • ρ1
       let hΔ : Δ.IsHermitian :=
         (isHerm_smul_real hρ0 p0).sub (isHerm_smul_real hρ1 p1)
       (∀ E0 : Matrix (Fin d) (Fin d) ℂ, IsCPSDs E0 → IsCPSDs (1 - E0) →
         p0 * (matTrace (E0 * ρ0)).re + p1 * (matTrace ((1 - E0) * ρ1)).re ≤
           (1 / 2 : ℝ) * (1 + hermTraceNorm Δ hΔ)) ∧
       (∃ E0 : Matrix (Fin d) (Fin d) ℂ, IsCPSDs E0 ∧ IsCPSDs (1 - E0) ∧ E0 * E0 = E0 ∧
         p0 * (matTrace (E0 * ρ0)).re + p1 * (matTrace ((1 - E0) * ρ1)).re =
           (1 / 2 : ℝ) * (1 + hermTraceNorm Δ hΔ))) ∧
    -- (4) Exact pure-state Fuchs–van de Graaf trace-distance identity
    (∀ {d : ℕ} (ψ φ : Fin d → ℂ),
      (cInner ψ ψ).re = 1 → (cInner φ φ).re = 1 →
      let Δ := pureProj ψ - pureProj φ
      let hΔ : Δ.IsHermitian := (pureProj_isHerm ψ).sub (pureProj_isHerm φ)
      (1 / 2 : ℝ) * hermTraceNorm Δ hΔ = Real.sqrt (1 - Complex.normSq (cInner ψ φ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) c = c² ⇒ c = 0 ∨ c = 1
    intro c hc
    have h : c * (c - 1) = 0 := by linear_combination -hc
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · -- (1b) No-Cloning
    intro d ψ φ e he_re he_im hclone
    have he1 : cInner e e = 1 := Complex.ext (by simp [he_re]) (by simp [he_im])
    rw [he1, mul_one] at hclone
    have h : cInner ψ φ * (cInner ψ φ - 1) = 0 := by linear_combination -hclone
    rcases mul_eq_zero.mp h with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · -- (2) Robertson–Schrödinger uncertainty principle
    intro d A B ψ hA hB _hψ μA μB A' B'
    have hA'H : A'.IsHermitian := hA.sub (isHerm_smul_real Matrix.isHermitian_one μA)
    have hB'H : B'.IsHermitian := hB.sub (isHerm_smul_real Matrix.isHermitian_one μB)
    have hcs := cInner_cauchy_schwarz (A' *ᵥ ψ) (B' *ᵥ ψ)
    have hAB : cInner (A' *ᵥ ψ) (B' *ᵥ ψ) = cInner ψ ((A' * B') *ᵥ ψ) := by
      rw [cInner_mulVec_left, hA'H.eq, Matrix.mulVec_mulVec]
    have hBA : cInner (B' *ᵥ ψ) (A' *ᵥ ψ) = cInner ψ ((B' * A') *ᵥ ψ) := by
      rw [cInner_mulVec_left, hB'H.eq, Matrix.mulVec_mulVec]
    have hconj : starRingEnd ℂ (cInner ψ ((A' * B') *ᵥ ψ)) = cInner ψ ((B' * A') *ᵥ ψ) := by
      rw [← hAB, cInner_conj_symm, hBA]
    have hcomm_eq : A' * B' - B' * A' = A * B - B * A := by
      ext i j
      simp only [A', B', Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have hz_split : ∀ z : ℂ, Complex.normSq z = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.normSq_apply]; ring
    set z : ℂ := cInner ψ ((A' * B') *ᵥ ψ)
    have hanti : cInner ψ ((A' * B' + B' * A') *ᵥ ψ) = ((2 * z.re : ℝ) : ℂ) := by
      rw [Matrix.add_mulVec, cInner_add_right, ← hconj]
      exact Complex.ext (by simp only [z, Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring)
        (by simp only [z, Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring)
    have hcomm : cInner ψ ((A * B - B * A) *ᵥ ψ) = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
      rw [← hcomm_eq, Matrix.sub_mulVec, cInner_sub_right, ← hconj]
      exact Complex.ext
        (by simp only [z, Complex.sub_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
        (by simp only [z, Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
    rw [hAB] at hcs
    rw [hanti, hcomm]
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    have hz := hz_split z
    nlinarith
  · -- (3) Helstrom minimum-error state discrimination
    intro d p0 p1 ρ0 ρ1 hρ0 hρ1 hp0 hp1 hpsum htr0 htr1 Δ hΔ
    let U : Matrix (Fin d) (Fin d) ℂ := hΔ.eigenvectorUnitary.val
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hΔ.eigenvectorUnitary.prop
    have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
    have hspec : Δ = U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
        hΔ.spectral_theorem
    have htr_cyc : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ), matTrace (X * Y) = matTrace (Y * X) :=
      fun X Y => by
        simp only [matTrace, Matrix.mul_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hobj_eq : ∀ E0 : Matrix (Fin d) (Fin d) ℂ,
        p0 * (matTrace (E0 * ρ0)).re + p1 * (matTrace ((1 - E0) * ρ1)).re =
        p1 + (matTrace (E0 * Δ)).re := fun E0 => by
      have h1 : (matTrace ((1 - E0) * ρ1)).re = 1 - (matTrace (E0 * ρ1)).re := by
        have hsub : matTrace ((1 - E0) * ρ1) = matTrace ρ1 - matTrace (E0 * ρ1) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, matTrace, Matrix.sub_apply,
            Finset.sum_sub_distrib]
        rw [hsub, Complex.sub_re, htr1]
      have h2 : (matTrace (E0 * Δ)).re =
          p0 * (matTrace (E0 * ρ0)).re - p1 * (matTrace (E0 * ρ1)).re := by
        simp only [Δ, Matrix.mul_sub, Matrix.mul_smul, matTrace, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1, h2]; ring
    have htr_Δ : ∑ i : Fin d, hΔ.eigenvalues i = p0 - p1 := by
      have h1 : matTrace Δ = ∑ i : Fin d, (hΔ.eigenvalues i : ℂ) := by
        calc matTrace Δ
            = matTrace (U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)) * Uᴴ) :=
              congrArg matTrace hspec
          _ = matTrace (Uᴴ * (U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)))) :=
              htr_cyc _ _
          _ = matTrace (Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ))) := by
              rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
          _ = ∑ i : Fin d, (hΔ.eigenvalues i : ℂ) := by
              simp [matTrace, Matrix.diagonal_apply]
      have h2 : (matTrace Δ).re = p0 - p1 := by
        have hlin : matTrace Δ = (p0 : ℂ) * matTrace ρ0 - (p1 : ℂ) * matTrace ρ1 := by
          simp only [Δ, matTrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hlin, Complex.sub_re, Complex.mul_re, Complex.mul_re]
        simp [htr0, htr1]
      have := congrArg Complex.re h1
      rw [h2] at this
      simpa [Complex.re_sum] using this.symm
    have hsum_pos : ∑ i : Fin d, max 0 (hΔ.eigenvalues i) =
        (1 / 2 : ℝ) * ((p0 - p1) + hermTraceNorm Δ hΔ) := by
      have hpt : ∀ x : ℝ, max 0 x = (x + |x|) / 2 := fun x => by
        by_cases hx : 0 ≤ x
        · rw [max_eq_right hx, abs_of_nonneg hx]; ring
        · push_neg at hx; rw [max_eq_left hx.le, abs_of_neg hx]; ring
      simp only [hpt, ← Finset.sum_div, Finset.sum_add_distrib, htr_Δ, hermTraceNorm]; ring
    constructor
    · intro E0 hE0 hE1
      rw [hobj_eq E0]
      let F : Matrix (Fin d) (Fin d) ℂ := Uᴴ * E0 * U
      have htr_F : (matTrace (E0 * Δ)).re =
          ∑ i : Fin d, (F i i).re * hΔ.eigenvalues i := by
        have hmat : matTrace (E0 * Δ) =
            matTrace (F * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) := by
          calc matTrace (E0 * Δ)
              = matTrace (E0 * (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ)) :=
                congrArg (fun X => matTrace (E0 * X)) hspec
            _ = matTrace ((E0 * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = matTrace (Uᴴ * (E0 * U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)))) :=
                htr_cyc _ _
            _ = matTrace (F * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ))) := by
                simp only [F, Matrix.mul_assoc]
        rw [hmat]
        simp [matTrace, Matrix.mul_apply, Matrix.diagonal_apply, Complex.re_sum, Complex.mul_re]
      have hF_bd : ∀ i : Fin d, 0 ≤ (F i i).re ∧ (F i i).re ≤ 1 := fun i => by
        have hdiag : (F i i).re = (cInner (U *ᵥ Pi.single i 1) (E0 *ᵥ (U *ᵥ Pi.single i 1))).re := by
          rw [cInner_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp [F, cInner, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
        have hunit : (cInner (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single i 1)).re = 1 := by
          rw [cInner_mulVec_left, Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
          simp [cInner, Pi.single_apply]
        have h0 := hE0.2 (U *ᵥ Pi.single i 1)
        have h1 := hE1.2 (U *ᵥ Pi.single i 1)
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, cInner_sub_right, Complex.sub_re, hunit] at h1
        rw [hdiag]
        exact ⟨h0, by linarith⟩
      rw [htr_F]
      have hle_sum : ∑ i : Fin d, (F i i).re * hΔ.eigenvalues i ≤
          ∑ i : Fin d, max 0 (hΔ.eigenvalues i) :=
        Finset.sum_le_sum fun i _ => by
          have ⟨h0, h1⟩ := hF_bd i
          by_cases hlam : 0 ≤ hΔ.eigenvalues i
          · rw [max_eq_right hlam]; nlinarith
          · push_neg at hlam; rw [max_eq_left hlam.le]; nlinarith
      linarith [hsum_pos]
    · -- Attained by positive spectral projector E0* = U * diag(1_{λ_i ≥ 0}) * Uᴴ
      let ind : Fin d → ℝ := fun i => if 0 ≤ hΔ.eigenvalues i then 1 else 0
      let E0 : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal (fun i => (ind i : ℂ)) * Uᴴ
      have hE0_herm : E0.IsHermitian := by
        simp only [E0, Matrix.IsHermitian, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        congr 2; ext i j; simp [Matrix.diagonal_apply, RCLike.star_def]
      have hE0_idem : E0 * E0 = E0 := by
        simp only [E0, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU_mul', Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        simp only [Matrix.diagonal_apply]
        split_ifs
        · dsimp only [ind]; split_ifs <;> simp
        · rfl
      have hE0_psd : IsCPSDs E0 := ⟨hE0_herm, fun v => by
        have : E0 *ᵥ v = E0 *ᵥ (E0 *ᵥ v) := by rw [Matrix.mulVec_mulVec, hE0_idem]
        rw [this, cInner_mulVec_adj, hE0_herm.eq]
        exact cInner_self_re_nonneg _⟩
      have hE1_herm : (1 - E0).IsHermitian := Matrix.isHermitian_one.sub hE0_herm
      have hE1_idem : (1 - E0) * (1 - E0) = 1 - E0 := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hE0_idem]; abel
      have hE1_psd : IsCPSDs (1 - E0) := ⟨hE1_herm, fun v => by
        have : (1 - E0) *ᵥ v = (1 - E0) *ᵥ ((1 - E0) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, hE1_idem]
        rw [this, cInner_mulVec_adj, hE1_herm.eq]
        exact cInner_self_re_nonneg _⟩
      refine ⟨E0, hE0_psd, hE1_psd, hE0_idem, ?_⟩
      rw [hobj_eq E0]
      have htr_opt : (matTrace (E0 * Δ)).re = ∑ i : Fin d, max 0 (hΔ.eigenvalues i) := by
        have hmat : matTrace (E0 * Δ) =
            matTrace (Matrix.diagonal (fun i => (ind i : ℂ) * (hΔ.eigenvalues i : ℂ))) := by
          calc matTrace (E0 * Δ)
              = matTrace (E0 * (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ)) :=
                congrArg (fun X => matTrace (E0 * X)) hspec
            _ = matTrace (U * (Matrix.diagonal (fun i => (ind i : ℂ)) *
                  ((Uᴴ * U) * (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ)))) := by
                simp only [E0, Matrix.mul_assoc]
            _ = matTrace ((U * Matrix.diagonal (fun i => (ind i : ℂ) * (hΔ.eigenvalues i : ℂ))) * Uᴴ) := by
                rw [hU_mul', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
                  Matrix.diagonal_mul_diagonal]
                simp only [Matrix.mul_assoc]
            _ = matTrace (Uᴴ * (U * Matrix.diagonal (fun i => (ind i : ℂ) * (hΔ.eigenvalues i : ℂ)))) :=
                htr_cyc _ _
            _ = matTrace (Matrix.diagonal (fun i => (ind i : ℂ) * (hΔ.eigenvalues i : ℂ))) := by
                rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
        rw [hmat]
        simp only [matTrace, Matrix.diagonal_apply_eq, Complex.re_sum, ind]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hlam
        · simp [max_eq_right hlam]
        · push_neg at hlam; simp [max_eq_left hlam.le]
      linarith [hsum_pos]
  · -- (4) Pure-state Fuchs–van de Graaf identity
    intro d ψ φ hψ hφ Δ hΔ
    have hψ1 : cInner ψ ψ = 1 :=
      Complex.ext (by simp [hψ]) (by
        simp only [cInner, Complex.im_sum, Complex.one_im]
        exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im])
    have hφ1 : cInner φ φ = 1 :=
      Complex.ext (by simp [hφ]) (by
        simp only [cInner, Complex.im_sum, Complex.one_im]
        exact Finset.sum_eq_zero fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im])
    set c : ℂ := cInner ψ φ
    set s : ℝ := Real.sqrt (1 - Complex.normSq c)
    have hcs_le : Complex.normSq c ≤ 1 := by
      have := cInner_cauchy_schwarz ψ φ; rwa [hψ, hφ, mul_one] at this
    have hs_sq : s ^ 2 = 1 - Complex.normSq c := Real.sq_sqrt (by linarith)
    have htr_cyc : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ), matTrace (X * Y) = matTrace (Y * X) :=
      fun X Y => by
        simp only [matTrace, Matrix.mul_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hΔ_sq_tr : ∑ i : Fin d, (hΔ.eigenvalues i) ^ 2 = 2 * s ^ 2 := by
      let U : Matrix (Fin d) (Fin d) ℂ := hΔ.eigenvectorUnitary.val
      have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
      have hspec : Δ = U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
          hΔ.spectral_theorem
      have htr_eig : (matTrace (Δ * Δ)).re = ∑ i : Fin d, (hΔ.eigenvalues i) ^ 2 := by
        have hmat : matTrace (Δ * Δ) =
            matTrace (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ) * (hΔ.eigenvalues i : ℂ))) := by
          calc matTrace (Δ * Δ)
              = matTrace ((U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ) *
                  (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ)) :=
                congrArg (fun X => matTrace (X * X)) hspec
            _ = matTrace (U * (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) *
                  ((Uᴴ * U) * (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ)) * Uᴴ)))) := by
                simp only [Matrix.mul_assoc]
            _ = matTrace ((U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ) * (hΔ.eigenvalues i : ℂ))) * Uᴴ) := by
                rw [hU_mul', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
                  Matrix.diagonal_mul_diagonal]
                simp only [Matrix.mul_assoc]
            _ = matTrace (Uᴴ * (U * Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ) * (hΔ.eigenvalues i : ℂ)))) :=
                htr_cyc _ _
            _ = matTrace (Matrix.diagonal (fun i => (hΔ.eigenvalues i : ℂ) * (hΔ.eigenvalues i : ℂ))) := by
                rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
        rw [hmat]
        simp [matTrace, Matrix.diagonal_apply_eq, Complex.re_sum, sq]
      have hpp : ∀ (u v : Fin d → ℂ), matTrace (pureProj u * pureProj v) =
          Complex.normSq (cInner u v) := fun u v => by
        have hfac : matTrace (pureProj u * pureProj v) = cInner v u * cInner u v := by
          simp only [matTrace, Matrix.mul_apply, pureProj, cInner, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, ← cInner_conj_symm u v, mul_comm, Complex.mul_conj]
      have htr_sub : ∀ X Y : Matrix (Fin d) (Fin d) ℂ, matTrace (X - Y) = matTrace X - matTrace Y :=
        fun X Y => by simp only [matTrace, Matrix.sub_apply, Finset.sum_sub_distrib]
      have htr_direct : (matTrace (Δ * Δ)).re = 2 * (1 - Complex.normSq c) := by
        have hexp : matTrace (Δ * Δ) =
            matTrace (pureProj ψ * pureProj ψ) - matTrace (pureProj φ * pureProj ψ) -
            (matTrace (pureProj ψ * pureProj φ) - matTrace (pureProj φ * pureProj φ)) := by
          simp only [Δ, Matrix.sub_mul, Matrix.mul_sub, htr_sub]
        rw [hexp, Complex.sub_re, Complex.sub_re, Complex.sub_re,
          hpp ψ ψ, hpp φ ψ, hpp ψ φ, hpp φ φ, hψ1, hφ1, ← cInner_conj_symm ψ φ,
          Complex.normSq_conj]
        simp [Complex.normSq_one]; ring
      linarith [htr_eig, htr_direct, hs_sq]
    have hΔ_tr0 : ∑ i : Fin d, hΔ.eigenvalues i = 0 := by
      let U : Matrix (Fin d) (Fin d) ℂ := hΔ.eigenvectorUnitary.val
      have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
      have hspec : Δ = U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
          hΔ.spectral_theorem
      have h1 : (matTrace Δ).re = ∑ i : Fin d, hΔ.eigenvalues i := by
        have hmat : matTrace Δ =
            matTrace (Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ))) := by
          calc matTrace Δ
              = matTrace (U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)) * Uᴴ) :=
                congrArg matTrace hspec
            _ = matTrace (Uᴴ * (U * Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ)))) :=
                htr_cyc _ _
            _ = matTrace (Matrix.diagonal (fun i : Fin d => (hΔ.eigenvalues i : ℂ))) := by
                rw [← Matrix.mul_assoc, hU_mul', Matrix.one_mul]
        rw [hmat]
        simp [matTrace, Matrix.diagonal_apply_eq, Complex.re_sum]
      have h2 : (matTrace Δ).re = 0 := by
        simp only [Δ, matTrace, Matrix.sub_apply, pureProj, Finset.sum_sub_distrib, Complex.sub_re]
        have heq1 : (∑ i : Fin d, ψ i * starRingEnd ℂ (ψ i)).re = (cInner ψ ψ).re := by
          simp only [cInner]; exact congrArg Complex.re (Finset.sum_congr rfl fun i _ => mul_comm _ _)
        have heq2 : (∑ i : Fin d, φ i * starRingEnd ℂ (φ i)).re = (cInner φ φ).re := by
          simp only [cInner]; exact congrArg Complex.re (Finset.sum_congr rfl fun i _ => mul_comm _ _)
        rw [heq1, heq2, hψ, hφ, sub_self]
      linarith
    -- Every vector orthogonal to both ψ and φ is in ker Δ! Hence Δ has at most 2 nonzero eigenvalues
    -- Prove via ∑ |λ_i| = 2 s by showing every nonzero eigenvalue satisfies λ_i² = s²!
    have hΔ_sq_eig : ∀ i : Fin d, hΔ.eigenvalues i = 0 ∨
        (hΔ.eigenvalues i) ^ 2 = s ^ 2 := by
      intro i
      let U : Matrix (Fin d) (Fin d) ℂ := hΔ.eigenvectorUnitary.val
      have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔ.eigenvectorUnitary.prop
      have hspec : Δ = U * Matrix.diagonal (fun k : Fin d => (hΔ.eigenvalues k : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
          hΔ.spectral_theorem
      let v : Fin d → ℂ := U *ᵥ Pi.single i 1
      have hv_unit : (cInner v v).re = 1 := by
        rw [show v = U *ᵥ Pi.single i 1 from rfl, cInner_mulVec_left, Matrix.mulVec_mulVec,
          hU_mul', Matrix.one_mulVec]
        simp [cInner, Pi.single_apply]
      have hv_ne : v ≠ 0 := fun h0 => by simp [h0, cInner] at hv_unit
      have hv_eig : Δ *ᵥ v = (hΔ.eigenvalues i : ℂ) • v := by
        let D : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun k : Fin d => (hΔ.eigenvalues k : ℂ))
        have hD : D *ᵥ (Pi.single i 1 : Fin d → ℂ) = (hΔ.eigenvalues i : ℂ) • (Pi.single i 1 : Fin d → ℂ) := by
          ext k
          simp only [D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        calc Δ *ᵥ v
            = (U * D * Uᴴ) *ᵥ (U *ᵥ Pi.single i 1) := by rw [hspec]
          _ = U *ᵥ (D *ᵥ (Uᴴ *ᵥ (U *ᵥ Pi.single i 1))) := by simp only [Matrix.mulVec_mulVec]
          _ = U *ᵥ (D *ᵥ Pi.single i 1) := by rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
          _ = U *ᵥ ((hΔ.eigenvalues i : ℂ) • Pi.single i 1) := by rw [hD]
          _ = (hΔ.eigenvalues i : ℂ) • v := Matrix.mulVec_smul _ _ _
      have hv_eq : cInner ψ v • ψ - cInner φ v • φ = (hΔ.eigenvalues i : ℂ) • v := by
        simpa [Δ, Matrix.sub_mulVec, pureProj_mulVec] using hv_eig
      by_cases hlam : hΔ.eigenvalues i = 0
      · exact Or.inl hlam
      · right
        set lam : ℝ := hΔ.eigenvalues i
        set a : ℂ := cInner ψ v
        set b : ℂ := cInner φ v
        -- Take inner products of a ψ - b φ = lam v with ψ and φ!
        have h1 : a - b * c = (lam : ℂ) * a := by
          have := congrArg (cInner ψ) hv_eq
          have hsub : a • ψ - b • φ = a • ψ + (-b) • φ := by ext k; simp [sub_eq_add_neg]
          rw [hsub, cInner_add_right, cInner_smul_right, cInner_smul_right, cInner_smul_right,
            hψ1, mul_one] at this
          simpa [a, b, c, mul_comm] using this
        have h2 : a * starRingEnd ℂ c - b = (lam : ℂ) * b := by
          have := congrArg (cInner φ) hv_eq
          have hsub : a • ψ - b • φ = a • ψ + (-b) • φ := by ext k; simp [sub_eq_add_neg]
          rw [hsub, cInner_add_right, cInner_smul_right, cInner_smul_right, cInner_smul_right,
            hφ1, mul_one, ← cInner_conj_symm ψ φ] at this
          simpa [a, b, c, mul_comm] using this
        -- Solve 2×2 system: ((1 - lam) a = b c) ∧ (-(1 + lam) b = -a c*)
        have hsys : ((1 - (lam : ℂ)) * (1 + (lam : ℂ)) - ((Complex.normSq c : ℝ) : ℂ)) * a = 0 := by
          have ha1 : (1 - (lam : ℂ)) * a = b * c := by linear_combination h1
          have hb1 : (1 + (lam : ℂ)) * b = a * starRingEnd ℂ c := by linear_combination -h2
          calc ((1 - (lam : ℂ)) * (1 + (lam : ℂ)) - ((Complex.normSq c : ℝ) : ℂ)) * a
              = (1 + (lam : ℂ)) * ((1 - (lam : ℂ)) * a) -
                  a * (c * starRingEnd ℂ c) := by rw [Complex.mul_conj]; ring
            _ = (1 + (lam : ℂ)) * (b * c) - a * (c * starRingEnd ℂ c) := by rw [ha1]
            _ = ((1 + (lam : ℂ)) * b - a * starRingEnd ℂ c) * c := by ring
            _ = 0 := by rw [hb1, sub_self, zero_mul]
        have ha_ne : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_mul, zero_sub] at h2
          have hb0 : (1 + (lam : ℂ)) * b = 0 := by linear_combination -h2
          by_cases hlm : lam = -1
          · -- Then a = 0, b c = 0, and if b = 0 then v = 0 contradiction; if c = 0 then lam² = 1 = s²!
            have hbc : b * c = 0 := by rw [ha0, zero_sub, mul_zero] at h1; linear_combination -h1
            have hb_ne : b ≠ 0 := fun hb0' => by
              rw [ha0, hb0', zero_smul, zero_smul, sub_zero] at hv_eq
              have hv0 : v = 0 := by
                have := congrArg (((lam : ℂ)⁻¹) • ·) hv_eq.symm
                simpa [smul_smul, Complex.ofReal_ne_zero.mpr hlam] using this
              exact hv_ne hv0
            have hc0 : c = 0 := (mul_eq_zero.mp hbc).resolve_left hb_ne
            rw [hs_sq, hlm, hc0]; simp
          · have hb0' : b = 0 := (mul_eq_zero.mp hb0).resolve_left (fun h => hlm (by
              have := congrArg Complex.re h; simp at this; linarith))
            rw [ha0, hb0', zero_smul, zero_smul, sub_zero] at hv_eq
            have hv0 : v = 0 := by
              have := congrArg (((lam : ℂ)⁻¹) • ·) hv_eq.symm
              simpa [smul_smul, Complex.ofReal_ne_zero.mpr hlam] using this
            exact hv_ne hv0
        have hchar : (1 - (lam : ℂ)) * (1 + (lam : ℂ)) - ((Complex.normSq c : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp hsys).resolve_right ha_ne
        have hre := congrArg Complex.re hchar
        simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re,
          Complex.ofReal_re, Complex.sub_im, Complex.add_im, Complex.one_im,
          Complex.ofReal_im, Complex.zero_re] at hre
        linarith [hs_sq]
    have hsum_abs : hermTraceNorm Δ hΔ = 2 * s := by
      by_cases hs0 : s = 0
      · have hzero : ∀ i : Fin d, hΔ.eigenvalues i = 0 := fun i => by
          rcases hΔ_sq_eig i with h0 | hsq
          · exact h0
          · rw [hs0] at hsq; nlinarith [sq_nonneg (hΔ.eigenvalues i)]
        simp [hermTraceNorm, hzero, hs0]
      · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        have hmul : ∀ i : Fin d, |hΔ.eigenvalues i| * s = (hΔ.eigenvalues i) ^ 2 := fun i => by
          rcases hΔ_sq_eig i with h0 | hsq
          · simp [h0]
          · have habs : |hΔ.eigenvalues i| = s := by
              rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hs_pos.le]
            rw [habs, ← sq, hsq]
        have hsum_mul : hermTraceNorm Δ hΔ * s = ∑ i : Fin d, (hΔ.eigenvalues i) ^ 2 := by
          simp only [hermTraceNorm, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => hmul i
        rw [hΔ_sq_tr] at hsum_mul
        nlinarith
    linarith [hsum_abs]

/-! ### Section 4: Concrete Witnesses -/

/-- Explicit `[7, 4, 3]_2` Hamming encoder over `Bool` (`xor` linear). -/
def hamming74Enc (m : Fin 4 → Bool) : Fin 7 → Bool :=
  ![m 0, m 1, m 2, m 3,
    xor (xor (m 0) (m 1)) (m 3),
    xor (xor (m 0) (m 2)) (m 3),
    xor (xor (m 1) (m 2)) (m 3)]

/-- **Theorem 4 (`coding_bell_quantum_m51_witness`)**:
1. Exact `[7, 4, 3]_2` Hamming code (`16` codewords, `d = 3`, sphere-packing perfection `16 · 8 = 2^7`).
2. Exact Plotkin tightness (`n = 3, d = 2`: even-weight code `{000, 011, 101, 110}` hits `|C| = 4`).
3. Exact `[3, 2, 2]_3` Reed–Solomon MDS code over `ZMod 3` (`|C| = 9 = 3^{3-2+1}`).
4. Exact 2-qubit Bell `|Φ⁺⟩` quantum bound `2√2 > 2`, non-orthogonal `|0⟩, |+⟩` No-Cloning
   impossibility, and exact Fuchs–van de Graaf `T(|0⟩, |+⟩) = 1/√2`. -/
theorem coding_bell_quantum_m51_witness :
    -- (1) Hamming [7, 4, 3]_2 exact sphere-packing perfection
    (let C : Finset (Fin 7 → Bool) := Finset.univ.image hamming74Enc
     C.card = 16 ∧ HasMinDist C 3 ∧
     C.card * hammingBallVol 2 7 1 = 2 ^ 7 ∧ hammingBallVol 2 7 1 = 8) ∧
    -- (2) Plotkin tightness: n = 3, d = 2, |C| = 4 = 2d / (2d - n)
    (let C : Finset (Fin 3 → Bool) := {![false, false, false], ![false, true, true],
        ![true, false, true], ![true, true, false]}
     C.card = 4 ∧ HasMinDist C 2 ∧ C.card * (2 * 2 - 3) = 2 * 2) ∧
    -- (3) Reed–Solomon [3, 2, 2]_3 over ZMod 3 hits Singleton equality
    (let ev : (Fin 2 → ZMod 3) → (Fin 3 → ZMod 3) := fun c i =>
       ∑ j : Fin 2, c j * (i.val : ZMod 3) ^ (j : ℕ)
     let C : Finset (Fin 3 → ZMod 3) := Finset.univ.image ev
     C.card = 3 ^ (3 - 2 + 1) ∧ HasMinDist C 2) ∧
    -- (4) No-Cloning & Fuchs–van de Graaf on |0⟩, |+⟩
    (let ket0 : Fin 2 → ℂ := ![1, 0]
     let ketP : Fin 2 → ℂ := ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]
     cInner ket0 ketP ≠ 0 ∧ cInner ket0 ketP ≠ 1 ∧
     cInner ket0 ketP ≠ cInner ket0 ketP * cInner ket0 ketP ∧
     Real.sqrt (1 - Complex.normSq (cInner ket0 ketP)) = (Real.sqrt 2)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective hamming74Enc := fun m₁ m₂ h => by
      funext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
      · exact congrFun h 3
    have hcard : (Finset.univ.image hamming74Enc).card = 16 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun]
      norm_num
    have hwt : ∀ m : Fin 4 → Bool, m ≠ (fun _ => false) →
        3 ≤ hammingDist (hamming74Enc m) (fun _ => false) := by decide
    have hdist : HasMinDist (Finset.univ.image hamming74Enc) 3 := by
      intro x hx y hy hne
      rcases Finset.mem_image.mp hx with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨m₂, _, rfl⟩
      have hdm : m₁ ≠ m₂ := fun h => hne (by rw [h])
      let d : Fin 4 → Bool := fun i => xor (m₁ i) (m₂ i)
      have hd_ne : d ≠ fun _ => false := fun h0 => hdm (funext fun i => by
        have := congrFun h0 i; cases h1 : m₁ i <;> cases h2 : m₂ i <;> simp [d, h1, h2] at this ⊢)
      have heq : hammingDist (hamming74Enc m₁) (hamming74Enc m₂) =
          hammingDist (hamming74Enc d) (fun _ => false) := by
        simp only [hammingDist]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hx : ∀ a b : Bool, (a ≠ b) ↔ xor a b ≠ false := by decide
        have hx3 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Bool,
            (xor (xor a₁ b₁) c₁ ≠ xor (xor a₂ b₂) c₂) ↔
              xor (xor (xor a₁ a₂) (xor b₁ b₂)) (xor c₁ c₂) ≠ false := by decide
        fin_cases i
        · exact hx (m₁ 0) (m₂ 0)
        · exact hx (m₁ 1) (m₂ 1)
        · exact hx (m₁ 2) (m₂ 2)
        · exact hx (m₁ 3) (m₂ 3)
        · exact hx3 (m₁ 0) (m₂ 0) (m₁ 1) (m₂ 1) (m₁ 3) (m₂ 3)
        · exact hx3 (m₁ 0) (m₂ 0) (m₁ 2) (m₂ 2) (m₁ 3) (m₂ 3)
        · exact hx3 (m₁ 1) (m₂ 1) (m₁ 2) (m₂ 2) (m₁ 3) (m₂ 3)
      rw [heq]; exact hwt d hd_ne
    exact ⟨hcard, hdist, by rw [hcard]; decide, by decide⟩
  · refine ⟨by decide, ?_, by decide⟩
    intro x hx y hy hne; revert x y hx hy hne; decide
  · have hα : Function.Injective (fun i : Fin 3 => (i.val : ZMod 3)) := by decide
    have hmds := coding_bounds_hamming_singleton_plotkin_gv.2.2.2.2
      (K := ZMod 3) 3 2 (fun i : Fin 3 => (i.val : ZMod 3)) hα (by norm_num) (by norm_num)
    simpa [ZMod.card] using hmds
  · intro ket0 ketP
    have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr hpos
    have hinv_lt1 : (Real.sqrt 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; nlinarith
    have hip : cInner ket0 ketP = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [cInner, ket0, ketP, Fin.sum_univ_two]
    refine ⟨by rw [hip]; exact Complex.ofReal_ne_zero.mpr hinv_pos.ne',
      by rw [hip]; intro h; have := congrArg Complex.re h; simp at this; nlinarith,
      by rw [hip]; intro h; have := congrArg Complex.re h
         simp [Complex.mul_re] at this; nlinarith,
      ?_⟩
    rw [hip, Complex.normSq_ofReal]
    have hval : 1 - (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = ((Real.sqrt 2)⁻¹) ^ 2 := by
      field_simp [hpos.ne']; linarith
    rw [hval, Real.sqrt_sq hinv_pos.le]

end TheoryLab.NNSubRiemannian.M51
