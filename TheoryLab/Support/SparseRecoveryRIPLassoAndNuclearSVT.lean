import Mathlib

/-!
# M50 (`M-15` | NEW Level-2 Frontier: High-Dimensional Sparsity, Compressed Sensing (`NSP iff` / `RIP`), Lasso Fast Rate & Nuclear-Norm SVT)

Opens brand-new Level-2 frontier **`M-15`**: high-dimensional sparse recovery, nullspace &
restricted isometry properties, Lasso fast oracle rates, irrepresentable support recovery, and
matrix nuclear-norm / singular-value thresholding (**227th Lean file**):

1. **Exact Nullspace Property `iff` & Candès (2008) RIP `δ_{2s} < √2 - 1` Recovery
   (`nsp_iff_and_rip_recovery`)**:
   - Exact Basis Pursuit `ℓ₁`-minimization `s`-sparse recovery **`iff`** strict `s`-NSP for ALL
     matrices `A : Fin m → Fin d → ℝ` and ALL sparsity levels `s : ℕ`.
   - Stable/robust `ℓ₁` recovery bound `l1Norm (x̂ - x) ≤ (2 (1 + ρ) / (1 - ρ)) ∑_{Sᶜ} |x_j|` under
     `(ρ, s)`-NSP (`0 ≤ ρ < 1`).
   - Exact RIP orthogonality bound `|⟪A u, A v⟫| ≤ δ ‖u‖₂ ‖v‖₂` on disjoint `s`-sparse vectors.
   - Exact **Candès (2008)** implication `HasRIP A (2s) δ ∧ δ < √2 - 1 ⇒ (ρ, s)-NSP` with
     `ρ = δ √2 / (1 - δ) < 1`, proved by pure `Finset` top-`s` block decomposition (zero sorting
     library boilerplate!), immediately yielding exact `s`-sparse & robust `ℓ₁` recovery!

2. **Lasso KKT, Fast `O(s λ² / κ)` Rate under RE & Zhao–Yu (2006) Irrepresentable Consistency
   (`lasso_re_rate_and_irrepresentable`)**:
   - Exact 1D soft-thresholding `softThresh τ z` global optimality, strict uniqueness, and
     `|softThresh τ z - z| ≤ τ`.
   - Exact Lasso KKT global sufficiency & strict-dual-feasibility zero forcing on `Sᶜ`.
   - Exact Lasso basic cone inequality `‖X h‖₂² + λ ‖h_{Sᶜ}‖₁ ≤ 3 λ ‖h_S‖₁` under `λ ≥ 2 ‖Xᵀ ε‖_∞`.
   - Fast **Restricted Eigenvalue (RE)** rates: `‖X(β̂ - β*)‖₂² ≤ 9 s λ² / κ` and
     `‖β̂ - β*‖₁ ≤ 12 s λ / κ`.
   - Exact **Zhao–Yu (2006) / Wainwright (2009)** primal-dual witness unique signed-support recovery
     under strict Irrepresentable + Beta-min conditions, AND general noiseless (`ε = 0`) necessity
     `|∑_{k ∈ S} w_j k * z_k| ≤ 1` for ANY `w_j` solving `X_Sᵀ X_S w_j = X_Sᵀ X_j` (no matrix
     invertibility needed!).

3. **Real Symmetric Nuclear-Norm ↔ Operator-Norm Duality & Exact SVT
   (`nuclear_norm_duality_and_svt`)**:
   - Exact **von Neumann trace inequality** `|⟪M, B⟫_F| ≤ ‖M‖_* ‖B‖_op` and exact dual attainment
     `‖D‖_op ≤ 1 ∧ ⟪M, D⟫_F = ‖M‖_*` for all real symmetric `M, B : Matrix (Fin n) (Fin n) ℝ`.
   - Exact spectral-basis independence of `symNucNorm` and `symOpNorm`.
   - Exact **singular-value thresholding** `svtSym τ M` unique global optimality for
     `½ ‖X - M‖_F² + τ ‖X‖_*` over ALL real symmetric `n × n` matrices `X`!

4. **Concrete Witnesses (`sparse_rip_lasso_svt_m50_witness`)**:
   - Exact Candès threshold numerical witness `δ = 2/5 < √2 - 1` (`ρ < 1`).
   - Pure-integer `2`-variable correlated Lasso irrepresentable violation `X = ![![1, 2], ![0, 0]]`
     (`|w₁ᵀ z| = 2 > 1`, proving signed support `({0}, +1)` impossible for ALL `λ > 0`!).
   - Non-diagonal `2 × 2` symmetric SVT `M = ![![0, 3], ![3, 0]], τ = 1 → ![![0, 2], ![2, 0]]`.
-/

namespace TheoryLab.NNSubRiemannian.M50

open scoped BigOperators Matrix

/-! ### Norms, support and soft-thresholding -/

/-- `ℓ_1` norm on `Fin d → ℝ`. -/
def l1Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j : Fin d, |x j|

/-- `ℓ_2` norm on `Fin d → ℝ`. -/
noncomputable def l2Norm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (∑ j : Fin d, (x j) ^ 2)

/-- Support `{j | x j ≠ 0}`. -/
noncomputable def supp {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun j => x j ≠ 0)

lemma mem_supp {d : ℕ} (x : Fin d → ℝ) (j : Fin d) : j ∈ supp x ↔ x j ≠ 0 := by
  classical
  simp [supp]

lemma l2Norm_sq {d : ℕ} (x : Fin d → ℝ) : (l2Norm x) ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  rw [l2Norm, Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (x j))]

lemma l2Norm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ l2Norm x := Real.sqrt_nonneg _

lemma l2Norm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : l2Norm (c • x) = |c| * l2Norm x := by
  simp only [l2Norm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Soft-thresholding operator `S_τ(z) = sign(z) max(|z| - τ, 0)`. -/
def softThresh (τ z : ℝ) : ℝ := max (z - τ) 0 - max (-z - τ) 0

lemma softThresh_opt_and_unique {τ z β : ℝ} (hτ : 0 ≤ τ) :
    ((1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| ≤
      (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β|) ∧
    ((1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| =
      (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| → β = softThresh τ z) := by
  have hcore :
      (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| -
        ((1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z|) =
      (1 / 2 : ℝ) * (β - softThresh τ z) ^ 2 +
        (τ * |β| - τ * |softThresh τ z| + (softThresh τ z - z) * (β - softThresh τ z)) := by
    ring
  have hsub : 0 ≤ τ * |β| - τ * |softThresh τ z| + (softThresh τ z - z) * (β - softThresh τ z) := by
    by_cases hp : τ < z
    · have hs : softThresh τ z = z - τ := by
        simp [softThresh, max_eq_left (by linarith : 0 ≤ z - τ),
          max_eq_right (by linarith : -z - τ ≤ 0)]
      rw [hs, abs_of_pos (by linarith : 0 < z - τ)]
      have hge : β ≤ |β| := le_abs_self β
      nlinarith
    · by_cases hn : z < -τ
      · have hs : softThresh τ z = z + τ := by
          simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
            max_eq_left (by linarith : 0 ≤ -z - τ)]
          ring
        rw [hs, abs_of_neg (by linarith : z + τ < 0)]
        have hge : -β ≤ |β| := neg_le_abs β
        nlinarith
      · push_neg at hp hn
        have hs : softThresh τ z = 0 := by
          simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
            max_eq_right (by linarith : -z - τ ≤ 0)]
        rw [hs, abs_zero, mul_zero, sub_zero, zero_sub, sub_zero]
        have habs : |z| ≤ τ := abs_le.mpr ⟨hn, hp⟩
        have hmul : |z * β| ≤ τ * |β| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg β)
        linarith [le_abs_self (z * β)]
  refine ⟨by linarith [hcore, hsub, sq_nonneg (β - softThresh τ z)], fun heq => ?_⟩
  have hsq : (β - softThresh τ z) ^ 2 = 0 := by nlinarith
  linarith [sq_eq_zero_iff.mp hsq]

lemma abs_softThresh_sub_le {τ z : ℝ} (hτ : 0 ≤ τ) : |softThresh τ z - z| ≤ τ := by
  by_cases hp : τ < z
  · have hs : softThresh τ z = z - τ := by
      simp [softThresh, max_eq_left (by linarith : 0 ≤ z - τ),
        max_eq_right (by linarith : -z - τ ≤ 0)]
    rw [hs]; simp [abs_of_nonneg hτ]
  · by_cases hn : z < -τ
    · have hs : softThresh τ z = z + τ := by
        simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
          max_eq_left (by linarith : 0 ≤ -z - τ)]
        ring
      rw [hs]; simp [abs_of_nonneg hτ]
    · push_neg at hp hn
      have hs : softThresh τ z = 0 := by
        simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
          max_eq_right (by linarith : -z - τ ≤ 0)]
      rw [hs, zero_sub, abs_neg]
      exact abs_le.mpr ⟨hn, hp⟩

lemma softThresh_comp_mul {τ z : ℝ} (hτ : 0 ≤ τ) :
    (z - softThresh τ z) * softThresh τ z = τ * |softThresh τ z| := by
  by_cases hp : τ < z
  · have hs : softThresh τ z = z - τ := by
      simp [softThresh, max_eq_left (by linarith : 0 ≤ z - τ),
        max_eq_right (by linarith : -z - τ ≤ 0)]
    rw [hs, abs_of_pos (by linarith : 0 < z - τ)]; ring
  · by_cases hn : z < -τ
    · have hs : softThresh τ z = z + τ := by
        simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
          max_eq_left (by linarith : 0 ≤ -z - τ)]
        ring
      rw [hs, abs_of_neg (by linarith : z + τ < 0)]; ring
    · push_neg at hp hn
      have hs : softThresh τ z = 0 := by
        simp [softThresh, max_eq_right (by linarith : z - τ ≤ 0),
          max_eq_right (by linarith : -z - τ ≤ 0)]
      simp [hs]

/-! ### Section 1: Nullspace Property `iff` & Candès (2008) RIP Recovery -/

/-- Restricted Isometry Property of order `k` and constant `δ`. -/
def HasRIP {m d : ℕ} (A : Fin m → Fin d → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ v : Fin d → ℝ, (supp v).card ≤ k →
    (1 - δ) * ∑ j : Fin d, (v j) ^ 2 ≤ ∑ i : Fin m, (∑ j : Fin d, A i j * v j) ^ 2 ∧
    ∑ i : Fin m, (∑ j : Fin d, A i j * v j) ^ 2 ≤ (1 + δ) * ∑ j : Fin d, (v j) ^ 2

/-- Pure-`Finset` greedy top-`s` block decomposition of `T` sorted by decreasing `|h j|`. -/
lemma finset_top_blocks {d : ℕ} (h : Fin d → ℝ) {s : ℕ} (hs : 0 < s) (T : Finset (Fin d)) :
    ∃ blocks : List (Finset (Fin d)),
      (∀ B ∈ blocks, B.card ≤ s ∧ B ⊆ T) ∧
      blocks.Pairwise Disjoint ∧
      (∀ j : Fin d, j ∈ T ↔ ∃ B ∈ blocks, j ∈ B) ∧
      blocks.Chain' (fun B₁ B₂ => B₁.card = s ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, |h b| ≤ |h a|) := by
  classical
  have aux : ∀ n : ℕ, ∀ U : Finset (Fin d), U.card ≤ n →
      ∃ blocks : List (Finset (Fin d)),
        (∀ B ∈ blocks, B.card ≤ s ∧ B ⊆ U) ∧
        blocks.Pairwise Disjoint ∧
        (∀ j : Fin d, j ∈ U ↔ ∃ B ∈ blocks, j ∈ B) ∧
        blocks.Chain' (fun B₁ B₂ => B₁.card = s ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, |h b| ≤ |h a|) := by
    intro n
    induction n with
    | zero =>
      intro U hU
      have hUe : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      subst hUe
      exact ⟨[], by simp, List.Pairwise.nil, by simp, List.isChain_nil⟩
    | succ n ih =>
      intro U hU
      by_cases hle : U.card ≤ s
      · refine ⟨[U], ?_, List.pairwise_singleton _ _, ?_, List.isChain_singleton _⟩
        · intro B hB; rw [List.mem_singleton.mp hB]; exact ⟨hle, Finset.Subset.refl U⟩
        · intro j; simp
      · push_neg at hle
        have hPne : (U.powersetCard s).Nonempty := Finset.powersetCard_nonempty.mpr hle.le
        obtain ⟨B₁, hB₁P, hB₁max⟩ :=
          (U.powersetCard s).exists_max_image (fun B => ∑ a ∈ B, |h a|) hPne
        have hB₁_sub : B₁ ⊆ U := (Finset.mem_powersetCard.mp hB₁P).1
        have hB₁_card : B₁.card = s := (Finset.mem_powersetCard.mp hB₁P).2
        have hdom : ∀ a ∈ B₁, ∀ b ∈ U \ B₁, |h b| ≤ |h a| := by
          intro a ha b hb
          by_contra hlt; push_neg at hlt
          have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
          have hbB : b ∉ B₁ := (Finset.mem_sdiff.mp hb).2
          let B' : Finset (Fin d) := insert b (B₁.erase a)
          have hB'_sub : B' ⊆ U :=
            Finset.insert_subset hbU (Finset.Subset.trans (Finset.erase_subset a B₁) hB₁_sub)
          have hb_not_er : b ∉ B₁.erase a := fun hmem => hbB (Finset.mem_of_mem_erase hmem)
          have hB'_card : B'.card = s := by
            rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem ha, hB₁_card]
            omega
          have hsum_gt : ∑ x ∈ B₁, |h x| < ∑ x ∈ B', |h x| := by
            have h1 : ∑ x ∈ B₁, |h x| = |h a| + ∑ x ∈ B₁.erase a, |h x| :=
              (Finset.add_sum_erase B₁ (fun x => |h x|) ha).symm
            have h2 : ∑ x ∈ B', |h x| = |h b| + ∑ x ∈ B₁.erase a, |h x| :=
              Finset.sum_insert hb_not_er
            linarith
          have hmax := hB₁max B' (Finset.mem_powersetCard.mpr ⟨hB'_sub, hB'_card⟩)
          linarith
        have hrem_card : (U \ B₁).card ≤ n := by
          have := Finset.card_sdiff_add_card_eq_card hB₁_sub
          omega
        obtain ⟨rest, hrest_info, hrest_pw, hrest_cov, hrest_ch⟩ := ih (U \ B₁) hrem_card
        refine ⟨B₁ :: rest, ?_, ?_, ?_, ?_⟩
        · intro B hB
          rcases List.mem_cons.mp hB with rfl | hr
          · exact ⟨hB₁_card.le, hB₁_sub⟩
          · obtain ⟨hc, hs'⟩ := hrest_info B hr
            exact ⟨hc, Finset.Subset.trans hs' Finset.sdiff_subset⟩
        · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, hrest_pw⟩
          have hsub := (hrest_info B hB).2
          exact Finset.disjoint_left.mpr fun x hx1 hxB => (Finset.mem_sdiff.mp (hsub hxB)).2 hx1
        · intro j
          constructor
          · intro hjU
            by_cases hjB : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self, hjB⟩
            · obtain ⟨B, hB, hjB'⟩ := (hrest_cov j).mp (Finset.mem_sdiff.mpr ⟨hjU, hjB⟩)
              exact ⟨B, List.mem_cons_of_mem B₁ hB, hjB'⟩
          · rintro ⟨B, hB, hjB⟩
            rcases List.mem_cons.mp hB with rfl | hr
            · exact hB₁_sub hjB
            · exact (Finset.mem_sdiff.mp ((hrest_info B hr).2 hjB)).1
        · cases rest with
          | nil => exact List.isChain_singleton B₁
          | cons B₂ tl =>
            refine List.isChain_cons_cons.mpr ⟨⟨hB₁_card, fun a ha b hb => ?_⟩, hrest_ch⟩
            exact hdom a ha b ((hrest_info B₂ List.mem_cons_self).2 hb)
  exact aux T.card T le_rfl

/-- **Main Theorem 1 (`nsp_iff_and_rip_recovery`)**:
1. Exact Basis Pursuit `ℓ₁`-minimization `s`-sparse recovery **`iff`** strict `s`-NSP.
2. Robust `ℓ₁` error bound `(2 (1 + ρ) / (1 - ρ)) ∑_{Sᶜ} |x_j|` under `(ρ, s)`-NSP (`0 ≤ ρ < 1`).
3. RIP orthogonality inner-product bound `|⟪A u, A v⟫| ≤ δ ‖u‖₂ ‖v‖₂`.
4. Exact **Candès (2008)** `HasRIP A (2s) δ ∧ δ < √2 - 1 ⇒ (δ √2 / (1 - δ), s)-NSP` with
   `δ √2 / (1 - δ) < 1`, yielding both exact `s`-sparse and robust `ℓ₁` recovery! -/
theorem nsp_iff_and_rip_recovery :
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) (s : ℕ),
      (∀ xstar : Fin d → ℝ, (supp xstar).card ≤ s →
        ∀ h : Fin d → ℝ, h ≠ 0 → (∀ i, ∑ j, A i j * h j = 0) →
          l1Norm xstar < l1Norm (xstar + h)) ↔
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, h ≠ 0 → (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| < ∑ j ∈ Sᶜ, |h j|)) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) (s : ℕ) {ρ : ℝ}, 0 ≤ ρ → ρ < 1 →
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j|) →
      ∀ (x xhat : Fin d → ℝ),
        (∀ i, ∑ j, A i j * xhat j = ∑ j, A i j * x j) →
        l1Norm xhat ≤ l1Norm x →
        ∀ S : Finset (Fin d), S.card ≤ s →
          l1Norm (xhat - x) ≤ (2 * (1 + ρ) / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j|) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) {s : ℕ} {δ : ℝ}, HasRIP A (2 * s) δ →
      ∀ u v : Fin d → ℝ, (supp u).card ≤ s → (supp v).card ≤ s →
        Disjoint (supp u) (supp v) →
        |∑ i : Fin m, (∑ j : Fin d, A i j * u j) * (∑ j : Fin d, A i j * v j)| ≤
          δ * l2Norm u * l2Norm v) ∧
    (∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) {s : ℕ} {δ : ℝ}, 0 < s →
      HasRIP A (2 * s) δ → δ < Real.sqrt 2 - 1 →
      let ρ := δ * Real.sqrt 2 / (1 - δ)
      0 ≤ ρ ∧ ρ < 1 ∧
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j|) ∧
      (∀ xstar : Fin d → ℝ, (supp xstar).card ≤ s →
        ∀ xhat : Fin d → ℝ, (∀ i, ∑ j, A i j * xhat j = ∑ j, A i j * xstar j) →
          l1Norm xhat ≤ l1Norm xstar → xhat = xstar)) := by
  have hrip_orth : ∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) {s : ℕ} {δ : ℝ}, HasRIP A (2 * s) δ →
      ∀ u v : Fin d → ℝ, (supp u).card ≤ s → (supp v).card ≤ s →
        Disjoint (supp u) (supp v) →
        |∑ i : Fin m, (∑ j : Fin d, A i j * u j) * (∑ j : Fin d, A i j * v j)| ≤
          δ * l2Norm u * l2Norm v := by
    intro m d A s δ hrip u v hu hv hdisj
    by_cases hu0 : l2Norm u = 0
    · have hsq0 : ∑ j : Fin d, (u j) ^ 2 = 0 := by rw [← l2Norm_sq, hu0]; ring
      have huz : ∀ j, u j = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k))).mp
          hsq0 j (Finset.mem_univ j))
      simp [huz, hu0]
    by_cases hv0 : l2Norm v = 0
    · have hsq0 : ∑ j : Fin d, (v j) ^ 2 = 0 := by rw [← l2Norm_sq, hv0]; ring
      have hvz : ∀ j, v j = 0 := fun j =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp
          hsq0 j (Finset.mem_univ j))
      simp [hvz, hv0]
    have hup : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
    have hvp : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hv0)
    let u' : Fin d → ℝ := (l2Norm u)⁻¹ • u
    let v' : Fin d → ℝ := (l2Norm v)⁻¹ • v
    have hsupp_u' : supp u' = supp u := by
      ext j; simp [mem_supp, u', inv_ne_zero hup.ne']
    have hsupp_v' : supp v' = supp v := by
      ext j; simp [mem_supp, v', inv_ne_zero hvp.ne']
    have hcard_add : (supp (u' + v')).card ≤ 2 * s := by
      have hsub : supp (u' + v') ⊆ supp u ∪ supp v := by
        intro j hj
        rw [mem_supp, Pi.add_apply] at hj
        rw [Finset.mem_union, ← hsupp_u', ← hsupp_v', mem_supp, mem_supp]
        by_contra h0; push_neg at h0; exact hj (by simp [h0.1, h0.2])
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (by omega))
    have hcard_sub : (supp (u' - v')).card ≤ 2 * s := by
      have hsub : supp (u' - v') ⊆ supp u ∪ supp v := by
        intro j hj
        rw [mem_supp, Pi.sub_apply] at hj
        rw [Finset.mem_union, ← hsupp_u', ← hsupp_v', mem_supp, mem_supp]
        by_contra h0; push_neg at h0; exact hj (by simp [h0.1, h0.2])
      exact le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (by omega))
    have huv_zero : ∀ j : Fin d, u' j * v' j = 0 := by
      intro j
      by_cases hju : j ∈ supp u
      · have hjv : j ∉ supp v := Finset.disjoint_left.mp hdisj hju
        rw [← hsupp_v', mem_supp, not_not] at hjv
        simp [hjv]
      · rw [← hsupp_u', mem_supp, not_not] at hju
        simp [hju]
    have hnu : ∑ j : Fin d, (u' j) ^ 2 = 1 := by
      rw [← l2Norm_sq, l2Norm_smul, abs_of_pos (inv_pos.mpr hup), inv_mul_cancel₀ hup.ne']; norm_num
    have hnv : ∑ j : Fin d, (v' j) ^ 2 = 1 := by
      rw [← l2Norm_sq, l2Norm_smul, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']; norm_num
    have hnorm_add : ∑ j : Fin d, ((u' + v') j) ^ 2 = 2 := by
      have hterm : ∀ j : Fin d, ((u' + v') j) ^ 2 = (u' j) ^ 2 + (v' j) ^ 2 := fun j => by
        change (u' j + v' j) ^ 2 = _; nlinarith [huv_zero j]
      simp_rw [hterm, Finset.sum_add_distrib, hnu, hnv]; norm_num
    have hnorm_sub : ∑ j : Fin d, ((u' - v') j) ^ 2 = 2 := by
      have hterm : ∀ j : Fin d, ((u' - v') j) ^ 2 = (u' j) ^ 2 + (v' j) ^ 2 := fun j => by
        change (u' j - v' j) ^ 2 = _; nlinarith [huv_zero j]
      simp_rw [hterm, Finset.sum_add_distrib, hnu, hnv]; norm_num
    have hAp := hrip.2 (u' + v') hcard_add
    have hAm := hrip.2 (u' - v') hcard_sub
    rw [hnorm_add] at hAp
    rw [hnorm_sub] at hAm
    have hpar : 4 * ∑ i : Fin m, (∑ j : Fin d, A i j * u' j) * (∑ j : Fin d, A i j * v' j) =
        ∑ i : Fin m, (∑ j : Fin d, A i j * (u' + v') j) ^ 2 -
        ∑ i : Fin m, (∑ j : Fin d, A i j * (u' - v') j) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : ∑ j : Fin d, A i j * (u' + v') j =
          ∑ j : Fin d, A i j * u' j + ∑ j : Fin d, A i j * v' j := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hm : ∑ j : Fin d, A i j * (u' - v') j =
          ∑ j : Fin d, A i j * u' j - ∑ j : Fin d, A i j * v' j := by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hp, hm]; ring
    have hunit : |∑ i : Fin m, (∑ j : Fin d, A i j * u' j) * (∑ j : Fin d, A i j * v' j)| ≤ δ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hscale : ∑ i : Fin m, (∑ j : Fin d, A i j * u j) * (∑ j : Fin d, A i j * v j) =
        (l2Norm u * l2Norm v) *
          ∑ i : Fin m, (∑ j : Fin d, A i j * u' j) * (∑ j : Fin d, A i j * v' j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hu_eq : ∑ j : Fin d, A i j * u' j = (l2Norm u)⁻¹ * ∑ j : Fin d, A i j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [u', Pi.smul_apply, smul_eq_mul]; ring
      have hv_eq : ∑ j : Fin d, A i j * v' j = (l2Norm v)⁻¹ * ∑ j : Fin d, A i j * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp only [v', Pi.smul_apply, smul_eq_mul]; ring
      rw [hu_eq, hv_eq]; field_simp [hup.ne', hvp.ne']
    rw [hscale, abs_mul, abs_of_pos (mul_pos hup hvp)]
    calc (l2Norm u * l2Norm v) *
            |∑ i : Fin m, (∑ j : Fin d, A i j * u' j) * (∑ j : Fin d, A i j * v' j)|
        ≤ (l2Norm u * l2Norm v) * δ :=
          mul_le_mul_of_nonneg_left hunit (mul_pos hup hvp).le
      _ = δ * l2Norm u * l2Norm v := by ring
  have hrobust : ∀ {m d : ℕ} (A : Fin m → Fin d → ℝ) (s : ℕ) {ρ : ℝ}, 0 ≤ ρ → ρ < 1 →
      (∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j|) →
      ∀ (x xhat : Fin d → ℝ),
        (∀ i, ∑ j, A i j * xhat j = ∑ j, A i j * x j) →
        l1Norm xhat ≤ l1Norm x →
        ∀ S : Finset (Fin d), S.card ≤ s →
          l1Norm (xhat - x) ≤ (2 * (1 + ρ) / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j| := by
    intro m d A s ρ hρ0 hρ1 hnsp x xhat hAx hl1 S hS
    let h : Fin d → ℝ := xhat - x
    have hAh : ∀ i, ∑ j, A i j * h j = 0 := by
      intro i
      have : ∑ j, A i j * (xhat j - x j) = ∑ j, A i j * xhat j - ∑ j, A i j * x j := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      change ∑ j, A i j * (xhat j - x j) = 0
      rw [this, hAx i, sub_self]
    have hS_split : ∀ f : Fin d → ℝ, l1Norm f = ∑ j ∈ S, |f j| + ∑ j ∈ Sᶜ, |f j| :=
      fun f => (Finset.sum_add_sum_compl S (fun j => |f j|)).symm
    have hx_tri : ∑ j ∈ S, |x j| - ∑ j ∈ S, |h j| ≤ ∑ j ∈ S, |xhat j| := by
      have : ∑ j ∈ S, (|x j| - |h j|) ≤ ∑ j ∈ S, |xhat j| :=
        Finset.sum_le_sum fun j _ => by
          have := abs_sub_abs_le_abs_sub (x j) (xhat j)
          have h2 : |x j - xhat j| = |h j| := by
            simp only [h, Pi.sub_apply]; rw [abs_sub_comm]
          rw [h2] at this; linarith
      simpa only [Finset.sum_sub_distrib] using this
    have hSc_tri : ∑ j ∈ Sᶜ, |h j| - ∑ j ∈ Sᶜ, |x j| ≤ ∑ j ∈ Sᶜ, |xhat j| := by
      have : ∑ j ∈ Sᶜ, (|h j| - |x j|) ≤ ∑ j ∈ Sᶜ, |xhat j| :=
        Finset.sum_le_sum fun j _ => by
          have := abs_add_le (xhat j) (-x j)
          have h1 : xhat j + -x j = h j := by simp only [h, Pi.sub_apply]; ring
          rw [h1, abs_neg] at this; linarith
      simpa only [Finset.sum_sub_distrib] using this
    have hcone : ∑ j ∈ Sᶜ, |h j| ≤ ∑ j ∈ S, |h j| + 2 * ∑ j ∈ Sᶜ, |x j| := by
      linarith [hS_split x, hS_split xhat]
    have hnsph := hnsp S hS h hAh
    have hSc_bound : ∑ j ∈ Sᶜ, |h j| ≤ (2 / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j| := by
      have h1 : (1 - ρ) * ∑ j ∈ Sᶜ, |h j| ≤ 2 * ∑ j ∈ Sᶜ, |x j| := by linarith
      have hd : 0 < 1 - ρ := by linarith
      rw [show (2 / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j| = (2 * ∑ j ∈ Sᶜ, |x j|) / (1 - ρ) by ring]
      exact (le_div_iff₀ hd).mpr (by linarith)
    calc l1Norm h = ∑ j ∈ S, |h j| + ∑ j ∈ Sᶜ, |h j| := hS_split h
      _ ≤ (1 + ρ) * ∑ j ∈ Sᶜ, |h j| := by linarith
      _ ≤ (1 + ρ) * ((2 / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j|) :=
          mul_le_mul_of_nonneg_left hSc_bound (by linarith)
      _ = (2 * (1 + ρ) / (1 - ρ)) * ∑ j ∈ Sᶜ, |x j| := by ring
  refine ⟨?_, @hrobust, @hrip_orth, ?_⟩
  · -- Part 1: NSP iff exact Basis Pursuit recovery
    intro m d A s
    constructor
    · intro hbp S hS h hne hAh
      let xstar : Fin d → ℝ := fun j => if j ∈ S then h j else 0
      have hsupp_sub : supp xstar ⊆ S := by
        intro j hj; rw [mem_supp] at hj
        by_contra hns; exact hj (by simp [xstar, hns])
      have hneg_ne : -h ≠ 0 := neg_ne_zero.mpr hne
      have hAneg : ∀ i, ∑ j, A i j * (-h) j = 0 := by
        intro i; simp [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hAh i]
      have hlt := hbp xstar (le_trans (Finset.card_le_card hsupp_sub) hS) (-h) hneg_ne hAneg
      have hx1 : l1Norm xstar = ∑ j ∈ S, |h j| := by
        rw [l1Norm, ← Finset.sum_add_sum_compl S]
        have h1 : ∑ j ∈ S, |xstar j| = ∑ j ∈ S, |h j| :=
          Finset.sum_congr rfl fun j hj => by simp [xstar, hj]
        have h2 : ∑ j ∈ Sᶜ, |xstar j| = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [xstar, Finset.mem_compl.mp hj]
        rw [h1, h2, add_zero]
      have hx2 : l1Norm (xstar + -h) = ∑ j ∈ Sᶜ, |h j| := by
        rw [l1Norm, ← Finset.sum_add_sum_compl S]
        have h1 : ∑ j ∈ S, |(xstar + -h) j| = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [xstar, hj]
        have h2 : ∑ j ∈ Sᶜ, |(xstar + -h) j| = ∑ j ∈ Sᶜ, |h j| :=
          Finset.sum_congr rfl fun j hj => by simp [xstar, Finset.mem_compl.mp hj]
        rw [h1, h2, zero_add]
      linarith
    · intro hnsp xstar hcard h hne hAh
      let S := supp xstar
      have hlt := hnsp S hcard h hne hAh
      have hx_eq : l1Norm xstar = ∑ j ∈ S, |xstar j| := by
        rw [l1Norm, ← Finset.sum_add_sum_compl S]
        have hz : ∑ j ∈ Sᶜ, |xstar j| = 0 := Finset.sum_eq_zero fun j hj => by
          have := Finset.mem_compl.mp hj
          rw [mem_supp, not_not] at this; simp [this]
        rw [hz, add_zero]
      have hxh_eq : l1Norm (xstar + h) = ∑ j ∈ S, |xstar j + h j| + ∑ j ∈ Sᶜ, |h j| := by
        rw [l1Norm, ← Finset.sum_add_sum_compl S]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          have := Finset.mem_compl.mp hj
          rw [mem_supp, not_not] at this; simp [this]
      have htri : ∑ j ∈ S, |xstar j| - ∑ j ∈ S, |h j| ≤ ∑ j ∈ S, |xstar j + h j| := by
        have : ∑ j ∈ S, (|xstar j| - |h j|) ≤ ∑ j ∈ S, |xstar j + h j| :=
          Finset.sum_le_sum fun j _ => by
            have := abs_sub (xstar j) (-h j)
            simp only [sub_neg_eq_add, abs_neg] at this
            have := abs_add_le (xstar j + h j) (-h j)
            simp only [add_neg_cancel_right, abs_neg] at this
            linarith
        simpa only [Finset.sum_sub_distrib] using this
      linarith
  · -- Part 4: Candès (2008) RIP δ_{2s} < √2 - 1 ⇒ (ρ, s)-NSP ⇒ exact sparse recovery
    intro m d A s δ hs hrip hδlt ρ
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hδ_lt1 : δ < 1 := by linarith
    have hρ0 : 0 ≤ ρ := div_nonneg (mul_nonneg hrip.1 (Real.sqrt_nonneg 2)) (by linarith)
    have hρ1 : ρ < 1 := by
      rw [div_lt_one (by linarith : 0 < 1 - δ)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hnsp : ∀ S : Finset (Fin d), S.card ≤ s →
        ∀ h : Fin d → ℝ, (∀ i, ∑ j, A i j * h j = 0) →
          ∑ j ∈ S, |h j| ≤ ρ * ∑ j ∈ Sᶜ, |h j| := by
      intro S hS h hAh
      let restrict : Finset (Fin d) → (Fin d → ℝ) := fun B j => if j ∈ B then h j else 0
      have hsupp_res : ∀ B : Finset (Fin d), supp (restrict B) ⊆ B := by
        intro B j hj; rw [mem_supp] at hj
        by_contra hnb; exact hj (by simp [restrict, hnb])
      have hres_sq : ∀ B : Finset (Fin d),
          ∑ j : Fin d, (restrict B j) ^ 2 = ∑ j ∈ B, (h j) ^ 2 := by
        intro B
        rw [← Finset.sum_add_sum_compl B]
        have h1 : ∑ j ∈ B, (restrict B j) ^ 2 = ∑ j ∈ B, (h j) ^ 2 :=
          Finset.sum_congr rfl fun j hj => by simp [restrict, hj]
        have h2 : ∑ j ∈ Bᶜ, (restrict B j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [restrict, Finset.mem_compl.mp hj]
        rw [h1, h2, add_zero]
      have hcs_block : ∀ B : Finset (Fin d), B.card ≤ s →
          ∑ j ∈ B, |h j| ≤ Real.sqrt (s : ℝ) * l2Norm (restrict B) := by
        intro B hB
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℝ)) (fun j => |h j|)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
        have hsq : (∑ j ∈ B, |h j|) ^ 2 ≤ (s : ℝ) * ∑ j ∈ B, (h j) ^ 2 :=
          le_trans hcs (mul_le_mul_of_nonneg_right (by exact_mod_cast hB)
            (Finset.sum_nonneg fun j _ => sq_nonneg _))
        rw [← hres_sq B, ← l2Norm_sq] at hsq
        rw [← Real.sqrt_sq (l2Norm_nonneg (restrict B)),
          ← Real.sqrt_mul (Nat.cast_nonneg s)]
        exact Real.le_sqrt_of_sq_le hsq
      have hblock_l2_le : ∀ B₁ B₂ : Finset (Fin d),
          B₁.card = s → B₂.card ≤ s → (∀ a ∈ B₁, ∀ b ∈ B₂, |h b| ≤ |h a|) →
          l2Norm (restrict B₂) ≤ (∑ a ∈ B₁, |h a|) / Real.sqrt (s : ℝ) := by
        intro B₁ B₂ hB₁ hB₂ hdom
        have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
        have hpt : ∀ b ∈ B₂, |h b| ≤ (∑ a ∈ B₁, |h a|) / (s : ℝ) := by
          intro b hb
          have hsum : (s : ℝ) * |h b| ≤ ∑ a ∈ B₁, |h a| := by
            calc (s : ℝ) * |h b| = ∑ _a ∈ B₁, |h b| := by simp [hB₁]
              _ ≤ ∑ a ∈ B₁, |h a| := Finset.sum_le_sum fun a ha => hdom a ha b hb
          exact (le_div_iff₀ hs_pos).mpr (by linarith)
        have hsq : ∑ j : Fin d, (restrict B₂ j) ^ 2 ≤
            ((∑ a ∈ B₁, |h a|) / Real.sqrt (s : ℝ)) ^ 2 := by
          rw [hres_sq B₂]
          calc ∑ b ∈ B₂, (h b) ^ 2 = ∑ b ∈ B₂, |h b| ^ 2 :=
                Finset.sum_congr rfl fun b _ => (sq_abs _).symm
            _ ≤ ∑ _b ∈ B₂, ((∑ a ∈ B₁, |h a|) / (s : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun b hb => pow_le_pow_left₀ (abs_nonneg _) (hpt b hb) 2
            _ = (B₂.card : ℝ) * ((∑ a ∈ B₁, |h a|) / (s : ℝ)) ^ 2 := by simp
            _ ≤ (s : ℝ) * ((∑ a ∈ B₁, |h a|) / (s : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hB₂) (sq_nonneg _)
            _ = ((∑ a ∈ B₁, |h a|) / Real.sqrt (s : ℝ)) ^ 2 := by
                rw [div_pow, div_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']
        exact Real.sqrt_le_iff.mpr ⟨div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)
          (Real.sqrt_nonneg _), hsq⟩
      obtain ⟨blocks, hb_info, hb_pw, hb_cov, hb_ch⟩ := finset_top_blocks h hs Sᶜ
      cases blocks with
      | nil =>
        have hSc_empty : Sᶜ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
          obtain ⟨B, hB, _⟩ := (hb_cov j).mp hj; exact List.not_mem_nil hB
        have hS_univ : S = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true]
          by_contra hns; exact Finset.notMem_empty j (hSc_empty ▸ Finset.mem_compl.mpr hns)
        have hcard_h : (supp h).card ≤ 2 * s := by
          have : supp h ⊆ S := fun j _ => by rw [hS_univ]; exact Finset.mem_univ j
          exact le_trans (Finset.card_le_card this) (by omega)
        have hlo := (hrip.2 h hcard_h).1
        have hzero : ∑ j : Fin d, (h j) ^ 2 = 0 := by
          have hAx0 : ∑ i : Fin m, (∑ j : Fin d, A i j * h j) ^ 2 = 0 := by simp [hAh]
          rw [hAx0] at hlo
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => sq_nonneg (h j)]
        have hz : ∀ j, h j = 0 := fun j =>
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (h k))).mp
            hzero j (Finset.mem_univ j))
        simp [hz, hSc_empty]
      | cons B₁ rest =>
        have hB₁_card : B₁.card ≤ s := (hb_info B₁ List.mem_cons_self).1
        have hB₁_sub : B₁ ⊆ Sᶜ := (hb_info B₁ List.mem_cons_self).2
        have hSB₁_disj : Disjoint S B₁ :=
          Finset.disjoint_left.mpr fun j hjS hjB => (Finset.mem_compl.mp (hB₁_sub hjB)) hjS
        have hrest_disj_S : ∀ B ∈ rest, Disjoint S B := fun B hB =>
          Finset.disjoint_left.mpr fun j hjS hjB =>
            (Finset.mem_compl.mp ((hb_info B (List.mem_cons_of_mem B₁ hB)).2 hjB)) hjS
        have hrest_disj_B1 : ∀ B ∈ rest, Disjoint B₁ B :=
          (List.pairwise_cons.mp hb_pw).1
        have hsum_A : ∀ i : Fin m,
            ∑ j : Fin d, A i j * restrict (S ∪ B₁) j =
              -(rest.map fun B => ∑ j : Fin d, A i j * restrict B j).sum := by
          intro i
          have hpart : ∀ j : Fin d, h j = restrict (S ∪ B₁) j +
              (rest.map fun B => restrict B j).sum := by
            intro j
            have hpw_sum : ∀ (L : List (Finset (Fin d))), L.Pairwise Disjoint →
                (L.map fun B => restrict B j).sum =
                  if ∃ B ∈ L, j ∈ B then h j else 0 := by
              intro L hL
              induction L with
              | nil => simp
              | cons B tl ih =>
                rw [List.pairwise_cons] at hL
                rw [List.map_cons, List.sum_cons, ih hL.2]
                by_cases hjB : j ∈ B
                · have hnot : ¬∃ B' ∈ tl, j ∈ B' := by
                    rintro ⟨B', hB', hj'⟩
                    exact Finset.disjoint_left.mp (hL.1 B' hB') hjB hj'
                  simp [restrict, hjB, hnot]
                · simp [restrict, hjB]
            rw [hpw_sum rest (List.pairwise_cons.mp hb_pw).2]
            by_cases hjS : j ∈ S
            · have hnot : ¬∃ B ∈ rest, j ∈ B := by
                rintro ⟨B, hB, hjB⟩; exact Finset.disjoint_left.mp (hrest_disj_S B hB) hjS hjB
              simp [restrict, hjS, hnot]
            · obtain ⟨B, hB, hjB⟩ := (hb_cov j).mp (Finset.mem_compl.mpr hjS)
              rcases List.mem_cons.mp hB with rfl | hr
              · have hnot : ¬∃ B' ∈ rest, j ∈ B' := by
                  rintro ⟨B', hB', hj'⟩
                  exact Finset.disjoint_left.mp (hrest_disj_B1 B' hB') hjB hj'
                simp [restrict, hjB, hnot]
              · have hnotB1 : j ∉ B₁ := fun hb =>
                  Finset.disjoint_left.mp (hrest_disj_B1 B hr) hb hjB
                have hex : ∃ B' ∈ rest, j ∈ B' := ⟨B, hr, hjB⟩
                simp [restrict, hjS, hnotB1, hex]
          have hlin_list : ∀ (L : List (Finset (Fin d))),
              ∑ j : Fin d, A i j * (L.map fun B => restrict B j).sum =
                (L.map fun B => ∑ j : Fin d, A i j * restrict B j).sum := by
            intro L
            induction L with
            | nil => simp
            | cons B tl ih =>
              simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
          have h0 := hAh i
          simp_rw [hpart, mul_add, Finset.sum_add_distrib, hlin_list] at h0
          linarith
        have hT01_card : (supp (restrict (S ∪ B₁))).card ≤ 2 * s :=
          le_trans (Finset.card_le_card (hsupp_res _))
            (le_trans (Finset.card_union_le _ _) (by omega))
        have hT01_lo : (1 - δ) * (l2Norm (restrict (S ∪ B₁))) ^ 2 ≤
            ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) ^ 2 := by
          rw [l2Norm_sq]; exact (hrip.2 _ hT01_card).1
        have hAB_upper : ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) ^ 2 ≤
            δ * (l2Norm (restrict S) + l2Norm (restrict B₁)) *
              (rest.map fun B => l2Norm (restrict B)).sum := by
          have hsplit_T01 : ∀ i : Fin m,
              ∑ j : Fin d, A i j * restrict (S ∪ B₁) j =
              ∑ j : Fin d, A i j * restrict S j + ∑ j : Fin d, A i j * restrict B₁ j := by
            intro i
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : restrict (S ∪ B₁) j = restrict S j + restrict B₁ j := by
              by_cases hjS : j ∈ S
              · have hnot : j ∉ B₁ := Finset.disjoint_left.mp hSB₁_disj hjS
                simp [restrict, hjS, hnot]
              · by_cases hjB : j ∈ B₁ <;> simp [restrict, hjS, hjB]
            rw [this, mul_add]
          have hexp : ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) ^ 2 =
              -(rest.map fun B =>
                ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (∑ j : Fin d, A i j * restrict B j)).sum := by
            have hswap_list : ∀ (L : List (Finset (Fin d))),
                ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (L.map fun B => ∑ j : Fin d, A i j * restrict B j).sum =
                (L.map fun B => ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (∑ j : Fin d, A i j * restrict B j)).sum := by
              intro L
              induction L with
              | nil => simp
              | cons B tl ih =>
                simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
            calc ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) ^ 2
                = ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                    (-(rest.map fun B => ∑ j : Fin d, A i j * restrict B j).sum) :=
                  Finset.sum_congr rfl fun i _ => by rw [sq, ← hsum_A i]
              _ = -(∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                    (rest.map fun B => ∑ j : Fin d, A i j * restrict B j).sum) := by
                  simp only [mul_neg, Finset.sum_neg_distrib]
              _ = _ := by rw [hswap_list]
          rw [hexp]
          have hterm : ∀ B ∈ rest,
              |∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (∑ j : Fin d, A i j * restrict B j)| ≤
                δ * (l2Norm (restrict S) + l2Norm (restrict B₁)) * l2Norm (restrict B) := by
            intro B hB
            have hBc : B.card ≤ s := (hb_info B (List.mem_cons_of_mem B₁ hB)).1
            have h1 := hrip_orth A hrip (restrict S) (restrict B)
              (le_trans (Finset.card_le_card (hsupp_res S)) hS)
              (le_trans (Finset.card_le_card (hsupp_res B)) hBc)
              (Disjoint.mono (hsupp_res S) (hsupp_res B) (hrest_disj_S B hB))
            have h2 := hrip_orth A hrip (restrict B₁) (restrict B)
              (le_trans (Finset.card_le_card (hsupp_res B₁)) hB₁_card)
              (le_trans (Finset.card_le_card (hsupp_res B)) hBc)
              (Disjoint.mono (hsupp_res B₁) (hsupp_res B) (hrest_disj_B1 B hB))
            have hsp : ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (∑ j : Fin d, A i j * restrict B j) =
                ∑ i : Fin m, (∑ j : Fin d, A i j * restrict S j) *
                  (∑ j : Fin d, A i j * restrict B j) +
                ∑ i : Fin m, (∑ j : Fin d, A i j * restrict B₁ j) *
                  (∑ j : Fin d, A i j * restrict B j) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [hsplit_T01 i, add_mul]
            rw [hsp]
            calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
              _ ≤ δ * l2Norm (restrict S) * l2Norm (restrict B) +
                  δ * l2Norm (restrict B₁) * l2Norm (restrict B) := add_le_add h1 h2
              _ = _ := by ring
          have hsum_abs : ∀ (L : List (Finset (Fin d))),
              (∀ B ∈ L,
                |∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                    (∑ j : Fin d, A i j * restrict B j)| ≤
                  δ * (l2Norm (restrict S) + l2Norm (restrict B₁)) * l2Norm (restrict B)) →
              -(L.map fun B => ∑ i : Fin m, (∑ j : Fin d, A i j * restrict (S ∪ B₁) j) *
                  (∑ j : Fin d, A i j * restrict B j)).sum ≤
                δ * (l2Norm (restrict S) + l2Norm (restrict B₁)) *
                  (L.map fun B => l2Norm (restrict B)).sum := by
            intro L hL
            induction L with
            | nil => simp
            | cons B tl ih =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              have hhead := (abs_le.mp (hL B List.mem_cons_self)).1
              have htail := ih fun B' hB' => hL B' (List.mem_cons_of_mem B hB')
              linarith
          exact hsum_abs rest hterm
        have hsqrt2_bound : l2Norm (restrict S) + l2Norm (restrict B₁) ≤
            Real.sqrt 2 * l2Norm (restrict (S ∪ B₁)) := by
          have hsum_sq : (l2Norm (restrict (S ∪ B₁))) ^ 2 =
              (l2Norm (restrict S)) ^ 2 + (l2Norm (restrict B₁)) ^ 2 := by
            rw [l2Norm_sq, l2Norm_sq, l2Norm_sq, hres_sq (S ∪ B₁), hres_sq S, hres_sq B₁,
              Finset.sum_union hSB₁_disj]
          have hsq : (l2Norm (restrict S) + l2Norm (restrict B₁)) ^ 2 ≤
              2 * (l2Norm (restrict (S ∪ B₁))) ^ 2 := by
            nlinarith [hsum_sq, sq_nonneg (l2Norm (restrict S) - l2Norm (restrict B₁))]
          have hsq' : (l2Norm (restrict S) + l2Norm (restrict B₁)) ^ 2 ≤
              (Real.sqrt 2 * l2Norm (restrict (S ∪ B₁))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hsq
          have hrhs_nn : 0 ≤ Real.sqrt 2 * l2Norm (restrict (S ∪ B₁)) :=
            mul_nonneg (Real.sqrt_nonneg 2) (l2Norm_nonneg _)
          have hlhs_nn : 0 ≤ l2Norm (restrict S) + l2Norm (restrict B₁) :=
            add_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)
          nlinarith
        have hrest_sum_le : (rest.map fun B => l2Norm (restrict B)).sum ≤
            ((∑ j ∈ Sᶜ, |h j|) / Real.sqrt (s : ℝ)) := by
          have hchain_sum : ∀ (head : Finset (Fin d)) (tl : List (Finset (Fin d))),
              (head :: tl).Chain'
                (fun B₁ B₂ => B₁.card = s ∧ ∀ a ∈ B₁, ∀ b ∈ B₂, |h b| ≤ |h a|) →
              (∀ B ∈ head :: tl, B.card ≤ s) →
              (tl.map fun B => l2Norm (restrict B)).sum ≤
                (((head :: tl).map fun B => ∑ a ∈ B, |h a|).sum) / Real.sqrt (s : ℝ) := by
            intro head tl
            induction tl generalizing head with
            | nil =>
              intro _ _
              simp only [List.map_nil, List.sum_nil, List.map_singleton, List.sum_singleton]
              exact div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) (Real.sqrt_nonneg _)
            | cons nxt tl2 ih =>
              intro hch hcs
              cases hch with
              | cons_cons hrel hrest =>
                have hstep := hblock_l2_le head nxt hrel.1
                  (hcs nxt (List.mem_cons_of_mem head List.mem_cons_self)) hrel.2
                have htail := ih nxt hrest fun B hB => hcs B (List.mem_cons_of_mem head hB)
                simp only [List.map_cons, List.sum_cons, add_div] at htail ⊢
                linarith
          have h1 := hchain_sum B₁ rest hb_ch (fun B hB => (hb_info B hB).1)
          have hsum_eq : (((B₁ :: rest).map fun B => ∑ a ∈ B, |h a|).sum) = ∑ j ∈ Sᶜ, |h j| := by
            have hpw_tot : ∀ (L : List (Finset (Fin d))), L.Pairwise Disjoint →
                (L.map fun B => ∑ a ∈ B, |h a|).sum =
                  ∑ j ∈ L.foldr (· ∪ ·) ∅, |h j| := by
              intro L hL
              induction L with
              | nil => simp
              | cons B tl ih =>
                rw [List.pairwise_cons] at hL
                simp only [List.map_cons, List.sum_cons, List.foldr_cons]
                have hdisj_u : Disjoint B (tl.foldr (· ∪ ·) ∅) := by
                  have hmem_fold : ∀ (M : List (Finset (Fin d))) x,
                      x ∈ M.foldr (· ∪ ·) ∅ → ∃ B' ∈ M, x ∈ B' := by
                    intro M x; induction M with
                    | nil => simp
                    | cons B' t' iht =>
                      simp only [List.foldr_cons, Finset.mem_union]
                      rintro (h1 | h2)
                      · exact ⟨B', List.mem_cons_self, h1⟩
                      · obtain ⟨B'', hB'', hx⟩ := iht h2
                        exact ⟨B'', List.mem_cons_of_mem B' hB'', hx⟩
                  exact Finset.disjoint_left.mpr fun x hxB hxU => by
                    obtain ⟨B', hB', hx'⟩ := hmem_fold tl x hxU
                    exact Finset.disjoint_left.mp (hL.1 B' hB') hxB hx'
                rw [Finset.sum_union hdisj_u, ih hL.2]
            rw [hpw_tot (B₁ :: rest) hb_pw]
            congr 1; ext j
            have hmem_fold : ∀ (L : List (Finset (Fin d))),
                j ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, j ∈ B := by
              intro L; induction L with
              | nil => simp
              | cons B tl ih => simp [Finset.mem_union, ih]
            rw [hmem_fold, ← hb_cov j]
          rw [hsum_eq] at h1; exact h1
        have hT01_le : l2Norm (restrict (S ∪ B₁)) ≤
            ρ * ((∑ j ∈ Sᶜ, |h j|) / Real.sqrt (s : ℝ)) := by
          have hnn : 0 ≤ (rest.map fun B => l2Norm (restrict B)).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨B, _, rfl⟩ := List.mem_map.mp hx; exact l2Norm_nonneg _
          have hcomb : (1 - δ) * (l2Norm (restrict (S ∪ B₁))) ^ 2 ≤
              δ * Real.sqrt 2 * l2Norm (restrict (S ∪ B₁)) *
                (rest.map fun B => l2Norm (restrict B)).sum :=
            calc (1 - δ) * (l2Norm (restrict (S ∪ B₁))) ^ 2
                ≤ δ * (l2Norm (restrict S) + l2Norm (restrict B₁)) *
                    (rest.map fun B => l2Norm (restrict B)).sum := le_trans hT01_lo hAB_upper
              _ ≤ δ * (Real.sqrt 2 * l2Norm (restrict (S ∪ B₁))) *
                    (rest.map fun B => l2Norm (restrict B)).sum :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2_bound hrip.1) hnn
              _ = _ := by ring
          have h1 : l2Norm (restrict (S ∪ B₁)) ≤
              ρ * (rest.map fun B => l2Norm (restrict B)).sum := by
            by_cases hz : l2Norm (restrict (S ∪ B₁)) = 0
            · rw [hz]; exact mul_nonneg hρ0 hnn
            · have hp : 0 < l2Norm (restrict (S ∪ B₁)) :=
                lt_of_le_of_ne (l2Norm_nonneg _) (Ne.symm hz)
              have h2 : (1 - δ) * l2Norm (restrict (S ∪ B₁)) ≤
                  δ * Real.sqrt 2 * (rest.map fun B => l2Norm (restrict B)).sum := by nlinarith
              calc l2Norm (restrict (S ∪ B₁))
                  ≤ (δ * Real.sqrt 2 * (rest.map fun B => l2Norm (restrict B)).sum) / (1 - δ) :=
                    (le_div_iff₀ (by linarith : 0 < 1 - δ)).mpr (by linarith)
                _ = ρ * (rest.map fun B => l2Norm (restrict B)).sum := by simp only [ρ]; ring
          exact le_trans h1 (mul_le_mul_of_nonneg_left hrest_sum_le hρ0)
        have hS_le_T01 : l2Norm (restrict S) ≤ l2Norm (restrict (S ∪ B₁)) := by
          apply Real.sqrt_le_sqrt
          rw [hres_sq S, hres_sq (S ∪ B₁)]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            fun j _ _ => sq_nonneg _
        have hs_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
        calc ∑ j ∈ S, |h j|
            ≤ Real.sqrt (s : ℝ) * l2Norm (restrict S) := hcs_block S hS
          _ ≤ Real.sqrt (s : ℝ) * l2Norm (restrict (S ∪ B₁)) :=
              mul_le_mul_of_nonneg_left hS_le_T01 hs_pos.le
          _ ≤ Real.sqrt (s : ℝ) * (ρ * ((∑ j ∈ Sᶜ, |h j|) / Real.sqrt (s : ℝ))) :=
              mul_le_mul_of_nonneg_left hT01_le hs_pos.le
          _ = ρ * ∑ j ∈ Sᶜ, |h j| := by field_simp [hs_pos.ne']
    refine ⟨hρ0, hρ1, hnsp, ?_⟩
    intro xstar hcard xhat hAx hl1
    have hrob := hrobust A s hρ0 hρ1 hnsp xstar xhat hAx hl1 (supp xstar) hcard
    have hSc0 : ∑ j ∈ (supp xstar)ᶜ, |xstar j| = 0 := Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_compl.mp hj; rw [mem_supp, not_not] at this; simp [this]
    rw [hSc0, mul_zero] at hrob
    have hz : l1Norm (xhat - xstar) = 0 :=
      le_antisymm hrob (Finset.sum_nonneg fun j _ => abs_nonneg _)
    ext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg ((xhat - xstar) k))).mp
      hz j (Finset.mem_univ j)
    exact sub_eq_zero.mp (abs_eq_zero.mp this)

/-! ### Section 2: Lasso KKT, RE Fast Rate & Zhao–Yu Irrepresentable Condition -/

/-- Lasso penalized least-squares objective `½ ‖X β - y‖₂² + λ ‖β‖₁`. -/
noncomputable def lassoObj {m d : ℕ} (X : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (lam : ℝ)
    (β : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * β j - y i) ^ 2 + lam * l1Norm β

set_option maxHeartbeats 600000 in
/-- **Main Theorem 2 (`lasso_re_rate_and_irrepresentable`)**:
1. Exact 1D soft-thresholding optimality, uniqueness, and `|S_τ(z) - z| ≤ τ`.
2. Exact Lasso KKT global sufficiency & strict-dual-feasibility zero forcing on `Sᶜ`.
3. Lasso basic cone inequality `‖X h‖₂² + λ ‖h_{Sᶜ}‖₁ ≤ 3 λ ‖h_S‖₁` and RE fast rates
   `‖X(β̂ - β*)‖₂² ≤ 9 s λ² / κ` & `‖β̂ - β*‖₁ ≤ 12 s λ / κ`.
4. Exact **Zhao–Yu (2006) / Wainwright (2009)** primal-dual witness unique signed-support recovery
   under strict Irrepresentable + Beta-min conditions, AND general noiseless (`ε = 0`) necessity
   `|∑_{k ∈ S} w_j k * z_k| ≤ 1` for ANY `w_j` solving `X_Sᵀ X_S w_j = X_Sᵀ X_j`! -/
theorem lasso_re_rate_and_irrepresentable :
    (∀ {τ z : ℝ}, 0 ≤ τ →
      (∀ β : ℝ, (1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| ≤
          (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| ∧
        ((1 / 2 : ℝ) * (softThresh τ z - z) ^ 2 + τ * |softThresh τ z| =
          (1 / 2 : ℝ) * (β - z) ^ 2 + τ * |β| → β = softThresh τ z)) ∧
      |softThresh τ z - z| ≤ τ) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (y : Fin m → ℝ) {lam : ℝ}, 0 ≤ lam →
      ∀ (β : Fin d → ℝ) (S : Finset (Fin d)),
        let g : Fin d → ℝ := fun j => ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * β k - y i)
        (∀ j, |g j| ≤ lam) →
        (∀ j, β j ≠ 0 → g j = -lam * (if 0 ≤ β j then 1 else -1)) →
        (∀ β' : Fin d → ℝ, lassoObj X y lam β ≤ lassoObj X y lam β') ∧
        ((∀ j ∉ S, |g j| < lam) → (∀ j ∉ S, β j = 0) →
          ∀ β' : Fin d → ℝ, (∀ β'', lassoObj X y lam β' ≤ lassoObj X y lam β'') →
            ∀ j ∉ S, β' j = 0)) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (βstar ε : Fin d → ℝ) (r_eps : Fin m → ℝ)
        {lam κ : ℝ}, 0 < lam → 0 < κ →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j + r_eps i
      let S := supp βstar
      (∀ j, |∑ i : Fin m, X i j * r_eps i| ≤ lam / 2) →
      ∀ βhat : Fin d → ℝ, (∀ β', lassoObj X y lam βhat ≤ lassoObj X y lam β') →
        let h : Fin d → ℝ := βhat - βstar
        (∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 + lam * ∑ j ∈ Sᶜ, |h j| ≤
          3 * lam * ∑ j ∈ S, |h j|) ∧
        ((κ * ∑ j ∈ S, (h j) ^ 2 ≤ ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2) →
          ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 ≤ 9 * (S.card : ℝ) * lam ^ 2 / κ ∧
          l1Norm h ≤ 12 * (S.card : ℝ) * lam / κ)) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (S : Finset (Fin d))
        (βstar : Fin d → ℝ) (r_eps : Fin m → ℝ) {lam : ℝ}, 0 < lam →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j + r_eps i
      let z : Fin d → ℝ := fun j => if 0 < βstar j then 1 else -1
      (∀ j ∉ S, βstar j = 0) →
      (∀ j ∈ S, βstar j ≠ 0) →
      (∀ u : Fin d → ℝ, (∀ j ∉ S, u j = 0) → (∀ i, ∑ j, X i j * u j = 0) → u = 0) →
      ∀ βtilde : Fin d → ℝ,
        (∀ j ∉ S, βtilde j = 0) →
        (∀ j ∈ S, ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k)) =
          ∑ i : Fin m, X i j * r_eps i - lam * z j) →
        (∀ j ∈ S, |βtilde j - βstar j| < |βstar j|) →
        (∀ j ∉ S, |∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k) - r_eps i)| < lam) →
        ((∀ j ∈ S, (0 < βstar j → 0 < βtilde j) ∧ (βstar j < 0 → βtilde j < 0)) ∧
         (∀ β' : Fin d → ℝ, lassoObj X y lam βtilde ≤ lassoObj X y lam β' ∧
           (lassoObj X y lam β' = lassoObj X y lam βtilde → β' = βtilde)))) ∧
    (∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (S : Finset (Fin d))
        (βstar βhat : Fin d → ℝ) {lam : ℝ}, 0 < lam →
      let y : Fin m → ℝ := fun i => ∑ j : Fin d, X i j * βstar j
      let z : Fin d → ℝ := fun j => if 0 < βhat j then 1 else -1
      (∀ j ∉ S, βstar j = 0) → (∀ j ∉ S, βhat j = 0) → (∀ j ∈ S, βhat j ≠ 0) →
      (∀ β', lassoObj X y lam βhat ≤ lassoObj X y lam β') →
      ∀ (j : Fin d) (w : Fin d → ℝ), j ∉ S → (∀ k ∉ S, w k = 0) →
        (∀ k ∈ S, ∑ i : Fin m, X i k * (∑ l : Fin d, X i l * w l) =
          ∑ i : Fin m, X i k * X i j) →
        |∑ k ∈ S, w k * z k| ≤ 1) := by
  have hkkt_exp : ∀ {m d : ℕ} (X : Fin m → Fin d → ℝ) (y : Fin m → ℝ) (lam : ℝ)
      (β β' : Fin d → ℝ),
      let g : Fin d → ℝ := fun j => ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * β k - y i)
      lassoObj X y lam β' - lassoObj X y lam β =
        (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - β j)) ^ 2 +
        ∑ j : Fin d, (lam * |β' j| - lam * |β j| + g j * (β' j - β j)) := by
    intro m d X y lam β β' g
    have hq : (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * β' j - y i) ^ 2 -
        (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * β j - y i) ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - β j)) ^ 2 +
        ∑ j : Fin d, g j * (β' j - β j) := by
      have hlin : ∑ j : Fin d, g j * (β' j - β j) =
          ∑ i : Fin m, (∑ k : Fin d, X i k * β k - y i) *
            (∑ j : Fin d, X i j * (β' j - β j)) := by
        calc ∑ j : Fin d, (∑ i : Fin m, X i j * (∑ k : Fin d, X i k * β k - y i)) * (β' j - β j)
            = ∑ j : Fin d, ∑ i : Fin m,
                (∑ k : Fin d, X i k * β k - y i) * (X i j * (β' j - β j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin m, (∑ k : Fin d, X i k * β k - y i) *
                ∑ j : Fin d, X i j * (β' j - β j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      rw [hlin, ← mul_sub, ← Finset.sum_sub_distrib]
      have : ∀ i : Fin m,
          (∑ j : Fin d, X i j * β' j - y i) ^ 2 - (∑ j : Fin d, X i j * β j - y i) ^ 2 =
          (∑ j : Fin d, X i j * (β' j - β j)) ^ 2 +
          2 * ((∑ k : Fin d, X i k * β k - y i) * (∑ j : Fin d, X i j * (β' j - β j))) := by
        intro i
        have hdiff : ∑ j : Fin d, X i j * β' j - y i =
            (∑ j : Fin d, X i j * β j - y i) + ∑ j : Fin d, X i j * (β' j - β j) := by
          simp only [mul_sub, Finset.sum_sub_distrib]; ring
        rw [hdiff]; ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hl : lam * l1Norm β' - lam * l1Norm β = ∑ j : Fin d, (lam * |β' j| - lam * |β j|) := by
      simp only [l1Norm, Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [lassoObj]
    have hsplit : ∑ j : Fin d, (lam * |β' j| - lam * |β j| + g j * (β' j - β j)) =
        ∑ j : Fin d, (lam * |β' j| - lam * |β j|) + ∑ j : Fin d, g j * (β' j - β j) :=
      Finset.sum_add_distrib
    linarith
  have hkkt_term : ∀ {lam g β β' : ℝ}, 0 ≤ lam → |g| ≤ lam →
      (β ≠ 0 → g = -lam * (if 0 ≤ β then 1 else -1)) →
      0 ≤ lam * |β'| - lam * |β| + g * (β' - β) := by
    intro lam g β β' hlam hgl hne
    have h1 : lam * |β| + g * β = 0 := by
      by_cases h0 : β = 0
      · simp [h0]
      · rw [hne h0]
        by_cases hp : 0 ≤ β
        · simp [hp, abs_of_nonneg hp]
        · push_neg at hp; simp [not_le.mpr hp, abs_of_neg hp]
    have h2 : 0 ≤ lam * |β'| + g * β' := by
      have hm : |g * β'| ≤ lam * |β'| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgl (abs_nonneg β')
      linarith [neg_le_abs (g * β')]
    linarith
  refine ⟨fun hτ => ⟨fun β => softThresh_opt_and_unique hτ, abs_softThresh_sub_le hτ⟩,
    ?_, ?_, ?_, ?_⟩
  · -- Part 2: Lasso KKT sufficiency & strict dual feasibility
    intro m d X y lam hlam β S g hg hsign
    have hopt : ∀ β' : Fin d → ℝ, lassoObj X y lam β ≤ lassoObj X y lam β' := by
      intro β'
      have hexp := hkkt_exp X y lam β β'
      have hq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - β j)) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have ht_nn : 0 ≤ ∑ j : Fin d, (lam * |β' j| - lam * |β j| + g j * (β' j - β j)) :=
        Finset.sum_nonneg fun j _ => hkkt_term hlam (hg j) (hsign j)
      linarith
    refine ⟨hopt, ?_⟩
    intro hstrict hzero β' hβ' j hj
    have heq : lassoObj X y lam β' = lassoObj X y lam β :=
      le_antisymm (hβ' β) (hopt β')
    have hexp := hkkt_exp X y lam β β'
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - β j)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have ht_all : ∀ k : Fin d, 0 ≤ lam * |β' k| - lam * |β k| + g k * (β' k - β k) :=
      fun k => hkkt_term hlam (hg k) (hsign k)
    have hsum_zero : ∑ k : Fin d, (lam * |β' k| - lam * |β k| + g k * (β' k - β k)) = 0 := by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_all k
      linarith
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ht_all k)).mp hsum_zero
      j (Finset.mem_univ j)
    rw [hzero j hj, abs_zero, mul_zero, sub_zero, sub_zero] at hjk
    by_contra hne
    have hpos : 0 < |β' j| := abs_pos.mpr hne
    have hgap : (lam - |g j|) * |β' j| ≤ lam * |β' j| + g j * β' j := by
      have : -|g j| * |β' j| ≤ g j * β' j := by
        have := neg_le_abs (g j * β' j); rw [abs_mul] at this; linarith
      linarith
    nlinarith [hstrict j hj]
  · -- Part 3: Lasso basic cone inequality & RE fast rate
    intro m d X βstar _ r_eps lam κ hlam hκ y S hnoise βhat hmin h
    have hle := hmin βstar
    have hres_hat : ∀ i : Fin m, ∑ j : Fin d, X i j * βhat j - y i =
        ∑ j : Fin d, X i j * h j - r_eps i := by
      intro i; simp only [y, h, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    have hres_star : ∀ i : Fin m, ∑ j : Fin d, X i j * βstar j - y i = -r_eps i := by
      intro i; simp only [y]; ring
    have hsq_diff : (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 -
        ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j ≤ lam * l1Norm βstar - lam * l1Norm βhat := by
      simp only [lassoObj] at hle
      have hexp : ∑ i : Fin m, (∑ j : Fin d, X i j * βhat j - y i) ^ 2 -
          ∑ i : Fin m, (∑ j : Fin d, X i j * βstar j - y i) ^ 2 =
          ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 -
          2 * ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j := by
        rw [← Finset.sum_sub_distrib]
        have hswap : ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j =
            ∑ i : Fin m, r_eps i * ∑ j : Fin d, X i j * h j := by
          calc ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j
              = ∑ j : Fin d, ∑ i : Fin m, r_eps i * (X i j * h j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin m, r_eps i * ∑ j : Fin d, X i j * h j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        rw [hswap]
        have hterm : ∀ i : Fin m,
            (∑ j : Fin d, X i j * βhat j - y i) ^ 2 -
            (∑ j : Fin d, X i j * βstar j - y i) ^ 2 =
            (∑ j : Fin d, X i j * h j) ^ 2 - 2 * (r_eps i * ∑ j : Fin d, X i j * h j) := by
          intro i; rw [hres_hat i, hres_star i]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hnoise_bd : ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j ≤ (lam / 2) * l1Norm h := by
      calc ∑ j : Fin d, (∑ i : Fin m, X i j * r_eps i) * h j
          ≤ ∑ j : Fin d, |(∑ i : Fin m, X i j * r_eps i) * h j| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ = ∑ j : Fin d, |∑ i : Fin m, X i j * r_eps i| * |h j| :=
            Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ ≤ ∑ j : Fin d, (lam / 2) * |h j| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hnoise j) (abs_nonneg _)
        _ = (lam / 2) * l1Norm h := by rw [← Finset.mul_sum]; rfl
    have hS_split : ∀ f : Fin d → ℝ, l1Norm f = ∑ j ∈ S, |f j| + ∑ j ∈ Sᶜ, |f j| :=
      fun f => (Finset.sum_add_sum_compl S (fun j => |f j|)).symm
    have hstar_Sc : ∑ j ∈ Sᶜ, |βstar j| = 0 := Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_compl.mp hj; rw [mem_supp, not_not] at this; simp [this]
    have hhat_Sc : ∑ j ∈ Sᶜ, |βhat j| = ∑ j ∈ Sᶜ, |h j| := Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_compl.mp hj; rw [mem_supp, not_not] at this; simp [h, this]
    have hhat_S : ∑ j ∈ S, |βstar j| - ∑ j ∈ S, |h j| ≤ ∑ j ∈ S, |βhat j| := by
      have : ∑ j ∈ S, (|βstar j| - |h j|) ≤ ∑ j ∈ S, |βhat j| :=
        Finset.sum_le_sum fun j _ => by
          have := abs_sub_abs_le_abs_sub (βstar j) (βhat j)
          have h2 : |βstar j - βhat j| = |h j| := by
            simp only [h, Pi.sub_apply]; rw [abs_sub_comm]
          rw [h2] at this; linarith
      simpa only [Finset.sum_sub_distrib] using this
    have hbasic : ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 + lam * ∑ j ∈ Sᶜ, |h j| ≤
        3 * lam * ∑ j ∈ S, |h j| := by
      have hdiff_l1 : l1Norm βstar - l1Norm βhat ≤ ∑ j ∈ S, |h j| - ∑ j ∈ Sᶜ, |h j| := by
        linarith [hS_split βstar, hS_split βhat]
      have hl1_mul := mul_le_mul_of_nonneg_left hdiff_l1 hlam.le
      rw [hS_split h] at hnoise_bd
      linarith
    refine ⟨hbasic, ?_⟩
    intro hre
    have hXh_nn : 0 ≤ ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hcone : ∑ j ∈ Sᶜ, |h j| ≤ 3 * ∑ j ∈ S, |h j| := by nlinarith
    have hcs : (∑ j ∈ S, |h j|) ^ 2 ≤ (S.card : ℝ) * ∑ j ∈ S, (h j) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |h j|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using this
    have hXh_sq_le : (∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2) ^ 2 ≤
        (9 * (S.card : ℝ) * lam ^ 2 / κ) * ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 := by
      have h1 : ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 ≤ 3 * lam * ∑ j ∈ S, |h j| := by
        nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Sᶜ) => abs_nonneg (h j)]
      calc (∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2) ^ 2
          ≤ (3 * lam * ∑ j ∈ S, |h j|) ^ 2 := pow_le_pow_left₀ hXh_nn h1 2
        _ = 9 * lam ^ 2 * (∑ j ∈ S, |h j|) ^ 2 := by ring
        _ ≤ 9 * lam ^ 2 * ((S.card : ℝ) * ∑ j ∈ S, (h j) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (9 * (S.card : ℝ) * lam ^ 2 / κ) * (κ * ∑ j ∈ S, (h j) ^ 2) := by
            field_simp [hκ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hre (by positivity)
    have hpred : ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 ≤
        9 * (S.card : ℝ) * lam ^ 2 / κ := by
      by_cases hz : ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 = 0
      · rw [hz]; positivity
      · have hp : 0 < ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 :=
          lt_of_le_of_ne hXh_nn (Ne.symm hz)
        nlinarith
    have hS_l1 : ∑ j ∈ S, |h j| ≤ 3 * (S.card : ℝ) * lam / κ := by
      have h1 : ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 ≤ 3 * lam * ∑ j ∈ S, |h j| := by
        nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Sᶜ) => abs_nonneg (h j)]
      have h2 : κ * (∑ j ∈ S, |h j|) ^ 2 ≤ 3 * (S.card : ℝ) * lam * ∑ j ∈ S, |h j| :=
        calc κ * (∑ j ∈ S, |h j|) ^ 2
            ≤ κ * ((S.card : ℝ) * ∑ j ∈ S, (h j) ^ 2) := mul_le_mul_of_nonneg_left hcs hκ.le
          _ = (S.card : ℝ) * (κ * ∑ j ∈ S, (h j) ^ 2) := by ring
          _ ≤ (S.card : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * h j) ^ 2 :=
              mul_le_mul_of_nonneg_left hre (Nat.cast_nonneg _)
          _ ≤ (S.card : ℝ) * (3 * lam * ∑ j ∈ S, |h j|) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = _ := by ring
      by_cases hz : ∑ j ∈ S, |h j| = 0
      · rw [hz]; positivity
      · have hp : 0 < ∑ j ∈ S, |h j| :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ => abs_nonneg _) (Ne.symm hz)
        exact (le_div_iff₀ hκ).mpr (by nlinarith)
    refine ⟨hpred, ?_⟩
    calc l1Norm h = ∑ j ∈ S, |h j| + ∑ j ∈ Sᶜ, |h j| := hS_split h
      _ ≤ 4 * ∑ j ∈ S, |h j| := by linarith
      _ ≤ 4 * (3 * (S.card : ℝ) * lam / κ) := by linarith
      _ = 12 * (S.card : ℝ) * lam / κ := by ring
  · -- Part 4: Zhao–Yu / Wainwright primal-dual witness unique signed-support recovery
    intro m d X S βstar r_eps lam hlam y z hstar0 hstar_ne hinj βtilde htilde0 hnormal hbm hirr
    have hsign_pres : ∀ j ∈ S, (0 < βstar j → 0 < βtilde j) ∧ (βstar j < 0 → βtilde j < 0) := by
      intro j hj
      have hb := abs_lt.mp (hbm j hj)
      constructor
      · intro hp; rw [abs_of_pos hp] at hb; linarith
      · intro hn; rw [abs_of_neg hn] at hb; linarith
    have hg_eq : ∀ j : Fin d,
        ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * βtilde k - y i) =
        ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k) - r_eps i) := by
      intro j; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; simp only [y, mul_sub, Finset.sum_sub_distrib]; ring
    let g : Fin d → ℝ := fun j => ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * βtilde k - y i)
    have hg_S : ∀ j ∈ S, g j = -lam * z j := by
      intro j hj
      change ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * βtilde k - y i) = -lam * z j
      rw [hg_eq j]
      have hsp : ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k) - r_eps i) =
          ∑ i : Fin m, X i j * (∑ k : Fin d, X i k * (βtilde k - βstar k)) -
          ∑ i : Fin m, X i j * r_eps i := by simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsp, hnormal j hj]; ring
    have hg_bd : ∀ j : Fin d, |g j| ≤ lam := by
      intro j
      by_cases hj : j ∈ S
      · rw [hg_S j hj]; simp only [z]; split_ifs <;> simp [abs_of_pos hlam]
      · change |∑ i : Fin m, X i j * (∑ k : Fin d, X i k * βtilde k - y i)| ≤ lam
        rw [hg_eq j]; exact (hirr j hj).le
    have hg_sign : ∀ j : Fin d, βtilde j ≠ 0 →
        g j = -lam * (if 0 ≤ βtilde j then 1 else -1) := by
      intro j hjne
      have hjS : j ∈ S := by by_contra hns; exact hjne (htilde0 j hns)
      rw [hg_S j hjS]; simp only [z]
      by_cases hp : 0 < βstar j
      · have htp := (hsign_pres j hjS).1 hp
        rw [if_pos hp, if_pos htp.le]
      · have hn : βstar j < 0 := lt_of_le_of_ne (not_lt.mp hp) (hstar_ne j hjS)
        have htn := (hsign_pres j hjS).2 hn
        rw [if_neg hp, if_neg (not_le.mpr htn)]
    have hopt : ∀ β' : Fin d → ℝ, lassoObj X y lam βtilde ≤ lassoObj X y lam β' := by
      intro β'
      have hexp := hkkt_exp X y lam βtilde β'
      have hq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - βtilde j)) ^ 2 :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have ht_nn : 0 ≤ ∑ j : Fin d, (lam * |β' j| - lam * |βtilde j| + g j * (β' j - βtilde j)) :=
        Finset.sum_nonneg fun j _ => hkkt_term hlam.le (hg_bd j) (hg_sign j)
      linarith
    refine ⟨hsign_pres, fun β' => ⟨hopt β', fun heq => ?_⟩⟩
    have hexp := hkkt_exp X y lam βtilde β'
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - βtilde j)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have ht_all : ∀ j : Fin d, 0 ≤ lam * |β' j| - lam * |βtilde j| + g j * (β' j - βtilde j) :=
      fun j => hkkt_term hlam.le (hg_bd j) (hg_sign j)
    have ht_sum_nn : 0 ≤ ∑ j : Fin d, (lam * |β' j| - lam * |βtilde j| + g j * (β' j - βtilde j)) :=
      Finset.sum_nonneg fun j _ => ht_all j
    have ht_sum_zero : ∑ j : Fin d, (lam * |β' j| - lam * |βtilde j| + g j * (β' j - βtilde j)) = 0 := by
      linarith only [hexp, heq, hq_nn, ht_sum_nn]
    have hq_zero : ∑ i : Fin m, (∑ j : Fin d, X i j * (β' j - βtilde j)) ^ 2 = 0 := by
      linarith only [hexp, heq, ht_sum_zero]
    have hSc_zero : ∀ j ∉ S, β' j - βtilde j = 0 := by
      intro j hj
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ht_all k)).mp ht_sum_zero
        j (Finset.mem_univ j)
      rw [htilde0 j hj, abs_zero, mul_zero, sub_zero, sub_zero] at hj0
      have hgj : |g j| < lam := by
        change |∑ i : Fin m, X i j * (∑ k : Fin d, X i k * βtilde k - y i)| < lam
        rw [hg_eq j]; exact hirr j hj
      have hb : β' j = 0 := by
        by_contra hne
        have : -|g j| * |β' j| ≤ g j * β' j := by
          have := neg_le_abs (g j * β' j); rw [abs_mul] at this; linarith
        nlinarith [abs_pos.mpr hne]
      rw [hb, htilde0 j hj, sub_self]
    have hXu : ∀ i : Fin m, ∑ j : Fin d, X i j * (β' j - βtilde j) = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sq_nonneg (∑ j, X k j * (β' j - βtilde j)))).mp hq_zero i (Finset.mem_univ i))
    have hu0 := hinj (β' - βtilde) hSc_zero hXu
    exact sub_eq_zero.mp hu0
  · -- Part 5: Noiseless Zhao–Yu irrepresentable necessity (zero matrix inverse needed!)
    intro m d X S βstar βhat lam hlam y z _ hhat0 hhat_ne hmin j w _ hw0 hG
    let eVec : Fin d → Fin d → ℝ := fun k l => if l = k then 1 else 0
    have h1d : ∀ (k : Fin d) (t : ℝ),
        lassoObj X y lam βhat ≤ lassoObj X y lam (fun l => βhat l + t * eVec k l) :=
      fun k t => hmin _
    let g : Fin d → ℝ := fun k => ∑ i : Fin m, X i k * (∑ l : Fin d, X i l * (βhat l - βstar l))
    have hshift : ∀ (k : Fin d) (t : ℝ),
        lassoObj X y lam (fun l => βhat l + t * eVec k l) - lassoObj X y lam βhat =
        (1 / 2 : ℝ) * t ^ 2 * (∑ i : Fin m, (X i k) ^ 2) +
        t * g k + lam * (|βhat k + t| - |βhat k|) := by
      intro k t
      have hres : ∀ i : Fin m, ∑ l : Fin d, X i l * (βhat l + t * eVec k l) - y i =
          (∑ l : Fin d, X i l * (βhat l - βstar l)) + t * X i k := by
        intro i
        have hdot : ∑ l : Fin d, X i l * (t * eVec k l) = t * X i k := by
          calc ∑ l : Fin d, X i l * (t * eVec k l)
              = ∑ l : Fin d, if l = k then t * X i k else 0 :=
                Finset.sum_congr rfl fun l _ => by
                  by_cases hl : l = k
                  · subst hl; simp only [eVec, ↓reduceIte, mul_one]; ring
                  · simp only [eVec, hl, ↓reduceIte, mul_zero]
            _ = t * X i k := by simp
        calc ∑ l : Fin d, X i l * (βhat l + t * eVec k l) - y i
            = ∑ l : Fin d, X i l * βhat l + ∑ l : Fin d, X i l * (t * eVec k l) -
                ∑ l : Fin d, X i l * βstar l := by
              simp only [mul_add, Finset.sum_add_distrib, y]
          _ = ∑ l : Fin d, X i l * (βhat l - βstar l) + t * X i k := by
              rw [hdot]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
      have hl1 : l1Norm (fun l => βhat l + t * eVec k l) - l1Norm βhat =
          |βhat k + t| - |βhat k| := by
        rw [l1Norm, l1Norm, ← Finset.sum_sub_distrib]
        calc ∑ l : Fin d, (|βhat l + t * eVec k l| - |βhat l|)
            = ∑ l : Fin d, if l = k then |βhat k + t| - |βhat k| else 0 :=
              Finset.sum_congr rfl fun l _ => by
                by_cases hl : l = k
                · subst hl; simp [eVec]
                · simp [eVec, hl]
          _ = |βhat k + t| - |βhat k| := by simp
      have hsq : ∑ i : Fin m, (∑ l : Fin d, X i l * (βhat l + t * eVec k l) - y i) ^ 2 -
          ∑ i : Fin m, (∑ l : Fin d, X i l * (βhat l - βstar l)) ^ 2 =
          t ^ 2 * ∑ i : Fin m, (X i k) ^ 2 + 2 * t * g k := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hres]
        have : ∀ i : Fin m,
            ((∑ l : Fin d, X i l * (βhat l - βstar l)) + t * X i k) ^ 2 -
            (∑ l : Fin d, X i l * (βhat l - βstar l)) ^ 2 =
            t ^ 2 * (X i k) ^ 2 + 2 * t * (X i k * ∑ l : Fin d, X i l * (βhat l - βstar l)) :=
          fun i => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hy_res : ∀ i : Fin m, ∑ l : Fin d, X i l * βhat l - y i =
          ∑ l : Fin d, X i l * (βhat l - βstar l) := fun i => by
        simp only [y, mul_sub, Finset.sum_sub_distrib]
      simp only [lassoObj, hy_res]
      have hl1_mul : lam * l1Norm (fun l => βhat l + t * eVec k l) - lam * l1Norm βhat =
          lam * (|βhat k + t| - |βhat k|) := by rw [← mul_sub, hl1]
      linarith [hsq, hl1_mul]
    have hg_S : ∀ k ∈ S, g k = -lam * z k := by
      intro k hk
      by_contra hne
      let a : ℝ := ∑ i : Fin m, (X i k) ^ 2
      let b : ℝ := g k + lam * z k
      have hb_ne : b ≠ 0 := by intro heq; exact hne (by linarith)
      have habs : 0 < |βhat k| := abs_pos.mpr (hhat_ne k hk)
      -- check small t within |βhat k|
      let s : ℝ := if 0 < b then -min |βhat k| (b / (a + 1)) else min |βhat k| (-b / (a + 1))
      have hden : 0 < a + 1 := by
        have : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _; linarith
      have hs_abs : |s| ≤ |βhat k| := by
        dsimp only [s]; split_ifs
        · rw [abs_neg, abs_of_nonneg (le_min habs.le (div_nonneg (by linarith) hden.le))]
          exact min_le_left _ _
        · push_neg at *
          rw [abs_of_nonneg (le_min habs.le (div_nonneg (by linarith) hden.le))]
          exact min_le_left _ _
      have habs_eq : |βhat k + s| - |βhat k| = z k * s := by
        simp only [z]
        by_cases hp : 0 < βhat k
        · rw [if_pos hp, one_mul, abs_of_pos hp,
            abs_of_nonneg (by linarith [(abs_le.mp hs_abs).1, abs_of_pos hp])]; ring
        · have hn : βhat k < 0 := lt_of_le_of_ne (not_lt.mp hp) (hhat_ne k hk)
          rw [if_neg hp, abs_of_neg hn,
            abs_of_nonpos (by linarith [(abs_le.mp hs_abs).2, abs_of_neg hn])]; ring
      have hge := h1d k s
      have hsh := hshift k s
      rw [habs_eq] at hsh
      have hq : 0 ≤ (1 / 2 : ℝ) * s ^ 2 * a + s * b := by simp only [a, b]; linarith
      have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
      by_cases hbp : 0 < b
      · have hs_eq : s = -min |βhat k| (b / (a + 1)) := if_pos hbp
        have hm_pos : 0 < min |βhat k| (b / (a + 1)) := lt_min habs (div_pos hbp hden)
        have hmb : min |βhat k| (b / (a + 1)) * a ≤ b :=
          calc min |βhat k| (b / (a + 1)) * a
              ≤ (b / (a + 1)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha_nn
            _ ≤ (b / (a + 1)) * (a + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hbp.le hden.le)
            _ = b := div_mul_cancel₀ _ hden.ne'
        rw [hs_eq] at hq; nlinarith
      · have hbn : b < 0 := lt_of_le_of_ne (not_lt.mp hbp) hb_ne
        have hs_eq : s = min |βhat k| (-b / (a + 1)) := if_neg hbp
        have hm_pos : 0 < min |βhat k| (-b / (a + 1)) :=
          lt_min habs (div_pos (by linarith) hden)
        have hmb : min |βhat k| (-b / (a + 1)) * a ≤ -b :=
          calc min |βhat k| (-b / (a + 1)) * a
              ≤ (-b / (a + 1)) * a := mul_le_mul_of_nonneg_right (min_le_right _ _) ha_nn
            _ ≤ (-b / (a + 1)) * (a + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) hden.le)
            _ = -b := div_mul_cancel₀ _ hden.ne'
        rw [hs_eq] at hq; nlinarith
    have hgj_le : |g j| ≤ lam := by
      let a : ℝ := ∑ i : Fin m, (X i j) ^ 2
      have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hden : 0 < a + 1 := by linarith
      have hup : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → σ * g j ≤ lam := by
        intro σ hσ
        by_contra hlt; push_neg at hlt
        let c : ℝ := σ * g j - lam
        have hc_pos : 0 < c := by linarith
        let t : ℝ := -σ * (c / (a + 1))
        have ht_abs : |t| = c / (a + 1) := by
          dsimp only [t]; rw [abs_mul, abs_neg, abs_of_pos (div_pos hc_pos hden)]
          rcases hσ with rfl | rfl <;> norm_num
        have hge := h1d j t
        have hsh := hshift j t
        rw [show βhat j = 0 by exact hhat0 j ‹j ∉ S›, zero_add, abs_zero, sub_zero, ht_abs] at hsh
        have ht_sq : t ^ 2 = (c / (a + 1)) ^ 2 := by
          dsimp only [t]; rcases hσ with rfl | rfl <;> ring
        have ht_g : t * g j = -((c / (a + 1)) * (σ * g j)) := by dsimp only [t]; ring
        rw [ht_sq, ht_g] at hsh
        have hrew : -((c / (a + 1)) * (σ * g j)) + lam * (c / (a + 1)) = -((c / (a + 1)) * c) := by
          dsimp only [c]; ring
        have : 0 ≤ (1 / 2 : ℝ) * (c / (a + 1)) ^ 2 * a - (c / (a + 1)) * c := by linarith
        have hbound : (c / (a + 1)) * a ≤ c :=
          calc (c / (a + 1)) * a ≤ (c / (a + 1)) * (a + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc_pos.le hden.le)
            _ = c := div_mul_cancel₀ _ hden.ne'
        nlinarith [div_pos hc_pos hden]
      exact abs_le.mpr ⟨by linarith [hup (-1) (Or.inr rfl)], by linarith [hup 1 (Or.inl rfl)]⟩
    have hgj_eq : g j = -lam * ∑ k ∈ S, w k * z k := by
      have hr : ∀ i : Fin m, ∑ l : Fin d, X i l * (βhat l - βstar l) =
          ∑ k ∈ S, X i k * (βhat k - βstar k) := fun i => by
        rw [← Finset.sum_add_sum_compl S]
        have hz : ∑ k ∈ Sᶜ, X i k * (βhat k - βstar k) = 0 := Finset.sum_eq_zero fun k hk => by
          have := Finset.mem_compl.mp hk; simp [hhat0 k this, ‹∀ j ∉ S, βstar j = 0› k this]
        rw [hz, add_zero]
      have hwS : ∀ i : Fin m, ∑ l : Fin d, X i l * w l = ∑ k ∈ S, X i k * w k := fun i => by
        rw [← Finset.sum_add_sum_compl S]
        have hz : ∑ k ∈ Sᶜ, X i k * w k = 0 := Finset.sum_eq_zero fun k hk => by
          simp [hw0 k (Finset.mem_compl.mp hk)]
        rw [hz, add_zero]
      calc g j = ∑ i : Fin m, X i j * ∑ k ∈ S, X i k * (βhat k - βstar k) :=
            Finset.sum_congr rfl fun i _ => by rw [hr i]
        _ = ∑ k ∈ S, (∑ i : Fin m, X i k * X i j) * (βhat k - βstar k) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ k ∈ S, (∑ i : Fin m, X i k * ∑ l : Fin d, X i l * w l) * (βhat k - βstar k) :=
            Finset.sum_congr rfl fun k hk => by rw [hG k hk]
        _ = ∑ i : Fin m, (∑ l : Fin d, X i l * w l) * ∑ k ∈ S, X i k * (βhat k - βstar k) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc ∑ k ∈ S, X i k * (∑ l : Fin d, X i l * w l) * (βhat k - βstar k)
                = ∑ k ∈ S, (∑ l : Fin d, X i l * w l) * (X i k * (βhat k - βstar k)) :=
                  Finset.sum_congr rfl fun k _ => by ring
              _ = (∑ l : Fin d, X i l * w l) * ∑ k ∈ S, X i k * (βhat k - βstar k) := by
                  rw [Finset.mul_sum]
              _ = ∑ i_1 : Fin d, X i i_1 * w i_1 * ∑ k ∈ S, X i k * (βhat k - βstar k) :=
                  Finset.sum_mul _ _ _
        _ = ∑ k ∈ S, w k * g k := by
            calc ∑ i : Fin m, (∑ l : Fin d, X i l * w l) *
                    ∑ k ∈ S, X i k * (βhat k - βstar k)
                = ∑ i : Fin m, (∑ k ∈ S, X i k * w k) *
                    ∑ l : Fin d, X i l * (βhat l - βstar l) :=
                  Finset.sum_congr rfl fun i _ => by rw [hwS i, hr i]
              _ = ∑ k ∈ S, w k * ∑ i : Fin m, X i k * ∑ l : Fin d, X i l * (βhat l - βstar l) := by
                  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = -lam * ∑ k ∈ S, w k * z k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k hk => by rw [hg_S k hk]; ring
    rw [hgj_eq, abs_mul, abs_neg, abs_of_pos hlam] at hgj_le
    nlinarith

/-! ### Section 3: Symmetric Nuclear-Norm ↔ Operator-Norm Duality & Exact SVT -/

/-- Frobenius inner product `⟨A, B⟩_F = ∑_{i, j} A_{ij} B_{ij}`. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Symmetric Schatten-1 (nuclear) norm `∑_i |λ_i(M)|`. -/
noncomputable def symNucNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) : ℝ :=
  ∑ i : Fin n, |hM.eigenvalues i|

/-- Symmetric spectral (operator) norm `max_i |λ_i(M)|` (`0` for `n = 0`). -/
noncomputable def symOpNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => |hM.eigenvalues i|)
  else 0

/-- Symmetric singular-value thresholding (SVT) operator `Q diag(softThresh τ λ) Qᵀ`. -/
noncomputable def svtSym {n : ℕ} (τ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary.val
  U * Matrix.diagonal (fun i => softThresh τ (hM.eigenvalues i)) * Uᵀ

lemma frobInner_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma frobInner_eq_trace {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A B = Matrix.trace (Aᵀ * B) := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma frobInner_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobInner A A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

lemma frobInner_self_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b))).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => mul_self_nonneg (A i b))).mp hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl; simp [frobInner]

lemma sym_quad_le_opNorm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (v : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j| ≤ symOpNorm B hB * ∑ i : Fin n, (v i) ^ 2 := by
  set U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hB.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
  have hspec : B = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change B = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  let w : Fin n → ℝ := Uᵀ.mulVec v
  have hquad : ∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j = ∑ k : Fin n, lam k * (w k) ^ 2 := by
    have h1 : dotProduct v (B.mulVec v) = ∑ k : Fin n, lam k * (w k) ^ 2 := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [w, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ => by ring
    convert h1 using 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm : ∑ k : Fin n, (w k) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    have h1 : dotProduct w w = dotProduct v v := by
      simp only [w, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      rw [show U * Uᵀ = 1 by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.prop, Matrix.one_mulVec]
    simpa only [dotProduct, sq] using h1
  rw [hquad, ← hnorm]
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · calc |∑ k : Fin n, lam k * (w k) ^ 2|
        ≤ ∑ k : Fin n, |lam k * (w k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |lam k| * (w k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (w k))]
      _ ≤ ∑ k : Fin n, symOpNorm B hB * (w k) ^ 2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (by simp only [symOpNorm, dif_pos hne]; exact Finset.le_sup' (fun i => |lam i|) (Finset.mem_univ k))
            (sq_nonneg _)
      _ = symOpNorm B hB * ∑ k : Fin n, (w k) ^ 2 := (Finset.mul_sum _ _ _).symm
  · have : ∀ k : Fin n, False := fun k => hne ⟨k, Finset.mem_univ k⟩
    simp [show (Finset.univ : Finset (Fin n)) = ∅ by ext k; exact (this k).elim]

lemma symOpNorm_le_of_quad {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c)
    (hq : ∀ v : Fin n → ℝ, |∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j| ≤ c * ∑ i : Fin n, (v i) ^ 2) :
    symOpNorm B hB ≤ c := by
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · simp only [symOpNorm, dif_pos hne]
    refine Finset.sup'_le hne _ fun k _ => ?_
    set U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary.val
    set lam : Fin n → ℝ := hB.eigenvalues
    have hU1 : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.prop
    have hspec : B = U * Matrix.diagonal lam * Uᵀ := by
      have hs := hB.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      change B = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
    let v : Fin n → ℝ := fun i => U i k
    have hv_norm : ∑ i : Fin n, (v i) ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun hU1 k) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      simpa only [v, sq] using h1
    have hv_quad : ∑ i : Fin n, ∑ j : Fin n, v i * B i j * v j = lam k := by
      have hUek : Uᵀ.mulVec v = Pi.single k 1 := by
        ext j
        have h1 := congr_fun (congr_fun hU1 j) k
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h1
        simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, Pi.single_apply] using h1
      have h1 : dotProduct v (B.mulVec v) = lam k := by
        rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUek]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      convert h1 using 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have := hq v
    rw [hv_quad, hv_norm, mul_one] at this
    exact this
  · simp [symOpNorm, dif_neg hne, hc]

lemma sym_orth_diag_isHerm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma sym_orth_diag_quad_le {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU2 : U * Uᵀ = 1)
    (d : Fin n → ℝ) {c : ℝ} (hc : ∀ i, |d i| ≤ c) (v : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, v i * (U * Matrix.diagonal d * Uᵀ) i j * v j| ≤
      c * ∑ i : Fin n, (v i) ^ 2 := by
  let w : Fin n → ℝ := Uᵀ.mulVec v
  have hq : ∑ i : Fin n, ∑ j : Fin n, v i * (U * Matrix.diagonal d * Uᵀ) i j * v j =
      ∑ k : Fin n, d k * (w k) ^ 2 := by
    have h1 : dotProduct v ((U * Matrix.diagonal d * Uᵀ).mulVec v) =
        ∑ k : Fin n, d k * (w k) ^ 2 := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [w, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ => by ring
    convert h1 using 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hnorm : ∑ k : Fin n, (w k) ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
    have h1 : dotProduct w w = dotProduct v v := by
      simp only [w, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU2,
        Matrix.one_mulVec]
    simpa only [dotProduct, sq] using h1
  rw [hq, ← hnorm]
  calc |∑ k : Fin n, d k * (w k) ^ 2|
      ≤ ∑ k : Fin n, |d k * (w k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |d k| * (w k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (w k))]
    _ ≤ ∑ k : Fin n, c * (w k) ^ 2 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)
    _ = c * ∑ k : Fin n, (w k) ^ 2 := (Finset.mul_sum _ _ _).symm

/-- **Main Theorem 3 (`nuclear_norm_duality_and_svt`)**:
1. Exact **von Neumann trace inequality** `|⟪M, B⟫_F| ≤ ‖M‖_* ‖B‖_op` for all symmetric `M, B`.
2. Exact **dual attainment** `∃ D` symmetric with `‖D‖_op ≤ 1` and `⟪M, D⟫_F = ‖M‖_*`.
3. Exact **spectral-basis invariance** of `symNucNorm` for `svtSym τ M`: `‖svtSym τ M‖_* = ∑ |S_τ(λ_i)|`.
4. Exact **SVT proximal optimality & strict uniqueness** over ALL real symmetric `n × n` matrices `Y`! -/
theorem nuclear_norm_duality_and_svt :
    (∀ {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hB : B.IsHermitian),
      |frobInner M B| ≤ symNucNorm M hM * symOpNorm B hB) ∧
    (∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      ∃ (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian),
        symOpNorm D hD ≤ 1 ∧ frobInner M D = symNucNorm M hM) ∧
    (∀ {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      let X := svtSym τ M hM
      let hX : X.IsHermitian := sym_orth_diag_isHerm _ _
      symNucNorm X hX = ∑ i : Fin n, |softThresh τ (hM.eigenvalues i)| ∧
      ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.IsHermitian),
        (1 / 2 : ℝ) * frobInner (X - M) (X - M) + τ * symNucNorm X hX ≤
          (1 / 2 : ℝ) * frobInner (Y - M) (Y - M) + τ * symNucNorm Y hY ∧
        ((1 / 2 : ℝ) * frobInner (X - M) (X - M) + τ * symNucNorm X hX =
          (1 / 2 : ℝ) * frobInner (Y - M) (Y - M) + τ * symNucNorm Y hY → Y = X)) := by
  have hfro_diag : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
      (B : Matrix (Fin n) (Fin n) ℝ),
      frobInner (U * Matrix.diagonal d * Uᵀ) B =
        ∑ k : Fin n, d k * (∑ i : Fin n, ∑ j : Fin n, U i k * B i j * U j k) := by
    intro n U d B
    rw [frobInner_eq_trace]
    have hT : (U * Matrix.diagonal d * Uᵀ)ᵀ = U * Matrix.diagonal d * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hT]
    have htr : Matrix.trace (U * Matrix.diagonal d * Uᵀ * B) =
        Matrix.trace (Matrix.diagonal d * (Uᵀ * B * U)) := by
      calc Matrix.trace (U * Matrix.diagonal d * Uᵀ * B)
          = Matrix.trace (U * (Matrix.diagonal d * (Uᵀ * B))) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal d * (Uᵀ * B)) * U) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Matrix.diagonal d * (Uᵀ * B * U)) := by simp only [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hfro_pair : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU1 : Uᵀ * U = 1)
      (d₁ d₂ : Fin n → ℝ),
      frobInner (U * Matrix.diagonal d₁ * Uᵀ) (U * Matrix.diagonal d₂ * Uᵀ) =
        ∑ k : Fin n, d₁ k * d₂ k := by
    intro n U hU1 d₁ d₂
    rw [hfro_diag]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h1 : (Uᵀ * (U * Matrix.diagonal d₂ * Uᵀ) * U) k k = d₂ k := by
      have ha : Uᵀ * (U * Matrix.diagonal d₂ * Uᵀ) * U =
          (Uᵀ * U) * Matrix.diagonal d₂ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      rw [ha, hU1, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hvn : ∀ {n : ℕ} (M B : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hB : B.IsHermitian),
      |frobInner M B| ≤ symNucNorm M hM * symOpNorm B hB := by
    intro n M B hM hB
    set U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary.val
    set lam : Fin n → ℝ := hM.eigenvalues
    have hU1 : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
    have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
      have hs := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      change M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
    have hM_eq : frobInner M B = frobInner (U * Matrix.diagonal lam * Uᵀ) B := by rw [hspec]
    rw [hM_eq, hfro_diag]
    calc |∑ k : Fin n, lam k * ∑ i : Fin n, ∑ j : Fin n, U i k * B i j * U j k|
        ≤ ∑ k : Fin n, |lam k * ∑ i : Fin n, ∑ j : Fin n, U i k * B i j * U j k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |lam k| * |∑ i : Fin n, ∑ j : Fin n, U i k * B i j * U j k| :=
          Finset.sum_congr rfl fun k _ => abs_mul _ _
      _ ≤ ∑ k : Fin n, |lam k| * symOpNorm B hB := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hnorm : ∑ i : Fin n, (U i k) ^ 2 = 1 := by
            have h1 := congr_fun (congr_fun hU1 k) k
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
            simpa only [sq] using h1
          have := sym_quad_le_opNorm B hB (fun i => U i k)
          rw [hnorm, mul_one] at this; exact this
      _ = symNucNorm M hM * symOpNorm B hB := (Finset.sum_mul _ _ _).symm
  have hdual : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian),
      ∃ (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsHermitian),
        symOpNorm D hD ≤ 1 ∧ frobInner M D = symNucNorm M hM := by
    intro n M hM
    set U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary.val
    set lam : Fin n → ℝ := hM.eigenvalues
    have hU1 : Uᵀ * U = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
    have hU2 : U * Uᵀ = 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
    have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
      have hs := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      change M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
    let sgn : Fin n → ℝ := fun k => if 0 ≤ lam k then 1 else -1
    let D : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal sgn * Uᵀ
    have hD : D.IsHermitian := sym_orth_diag_isHerm U sgn
    have hDop : symOpNorm D hD ≤ 1 :=
      symOpNorm_le_of_quad D hD zero_le_one
        (sym_orth_diag_quad_le U hU2 sgn fun k => by dsimp only [sgn]; split_ifs <;> norm_num)
    have hDeq : frobInner M D = symNucNorm M hM := by
      have hM_eq : frobInner M D = frobInner (U * Matrix.diagonal lam * Uᵀ) D := by rw [hspec]
      rw [hM_eq, hfro_pair U hU1 lam sgn]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [sgn]
      by_cases hk : 0 ≤ lam k
      · simp only [hk, ↓reduceIte, mul_one]; exact (abs_of_nonneg hk).symm
      · push_neg at hk; simp only [not_le.mpr hk, ↓reduceIte, mul_neg, mul_one]
        exact (abs_of_neg hk).symm
    exact ⟨D, hD, hDop, hDeq⟩
  refine ⟨@hvn, @hdual, ?_⟩
  intro n τ hτ M hM X hX
  set U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hM.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
  have hU2 : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
  have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change M = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  let dX : Fin n → ℝ := fun k => softThresh τ (lam k)
  let dG : Fin n → ℝ := fun k => lam k - dX k
  have hXeq : X = U * Matrix.diagonal dX * Uᵀ := rfl
  -- Prove basis-independent `symNucNorm X hX = ∑ |dX k|` by two-sided von Neumann duality!
  have hX_nuc : symNucNorm X hX = ∑ k : Fin n, |dX k| := by
    apply le_antisymm
    · obtain ⟨DX, hDX, hDXop, hDXeq⟩ := hdual X hX
      have h1 : frobInner X DX ≤ (∑ k : Fin n, |dX k|) * symOpNorm DX hDX := by
        rw [hXeq, hfro_diag]
        calc ∑ k : Fin n, dX k * ∑ i : Fin n, ∑ j : Fin n, U i k * DX i j * U j k
            ≤ ∑ k : Fin n, |dX k * ∑ i : Fin n, ∑ j : Fin n, U i k * DX i j * U j k| :=
              Finset.sum_le_sum fun k _ => le_abs_self _
          _ = ∑ k : Fin n, |dX k| * |∑ i : Fin n, ∑ j : Fin n, U i k * DX i j * U j k| :=
              Finset.sum_congr rfl fun k _ => abs_mul _ _
          _ ≤ ∑ k : Fin n, |dX k| * symOpNorm DX hDX := by
              refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hnorm : ∑ i : Fin n, (U i k) ^ 2 = 1 := by
                have h1 := congr_fun (congr_fun hU1 k) k
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
                simpa only [sq] using h1
              have := sym_quad_le_opNorm DX hDX (fun i => U i k)
              rw [hnorm, mul_one] at this; exact this
          _ = (∑ k : Fin n, |dX k|) * symOpNorm DX hDX := (Finset.sum_mul _ _ _).symm
      rw [hDXeq] at h1
      have hsum_nn : 0 ≤ ∑ k : Fin n, |dX k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      nlinarith
    · let sgn : Fin n → ℝ := fun k => if 0 ≤ dX k then 1 else -1
      let B : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal sgn * Uᵀ
      have hB : B.IsHermitian := sym_orth_diag_isHerm U sgn
      have hBop : symOpNorm B hB ≤ 1 :=
        symOpNorm_le_of_quad B hB zero_le_one
          (sym_orth_diag_quad_le U hU2 sgn fun k => by dsimp only [sgn]; split_ifs <;> norm_num)
      have hBeq : frobInner X B = ∑ k : Fin n, |dX k| := by
        rw [hXeq, hfro_pair U hU1 dX sgn]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [sgn]
        by_cases hk : 0 ≤ dX k
        · simp [hk, abs_of_nonneg hk]
        · push_neg at hk; simp [not_le.mpr hk, abs_of_neg hk]
      have hvnXB := hvn X B hX hB
      have hnn : 0 ≤ symNucNorm X hX := Finset.sum_nonneg fun k _ => abs_nonneg _
      have := (abs_le.mp hvnXB).2
      rw [hBeq] at this; nlinarith
  refine ⟨hX_nuc, ?_⟩
  intro Y hY
  let G : Matrix (Fin n) (Fin n) ℝ := M - X
  have hGeq : G = U * Matrix.diagonal dG * Uᵀ := by
    simp only [G, hspec, hXeq, dG]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hG_herm : G.IsHermitian := by rw [hGeq]; exact sym_orth_diag_isHerm U dG
  have hG_op : symOpNorm G hG_herm ≤ τ :=
    symOpNorm_le_of_quad G hG_herm hτ fun v => by
      rw [hGeq]
      exact sym_orth_diag_quad_le U hU2 dG (fun k => by
        rw [show dG k = -(dX k - lam k) by dsimp only [dG]; ring, abs_neg]
        exact abs_softThresh_sub_le hτ) v
  have hGX : frobInner G X = τ * symNucNorm X hX := by
    have hGX_eq : frobInner G X =
        frobInner (U * Matrix.diagonal dG * Uᵀ) (U * Matrix.diagonal dX * Uᵀ) := by
      rw [hGeq, hXeq]
    rw [hGX_eq, hfro_pair U hU1 dG dX, hX_nuc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => softThresh_comp_mul hτ
  have hGY : frobInner G Y ≤ τ * symNucNorm Y hY := by
    have h1 := (abs_le.mp (hvn Y G hY hG_herm)).2
    rw [frobInner_comm] at h1
    have hY_nn : 0 ≤ symNucNorm Y hY := Finset.sum_nonneg fun k _ => abs_nonneg _
    nlinarith
  have hexp : (1 / 2 : ℝ) * frobInner (Y - M) (Y - M) - (1 / 2 : ℝ) * frobInner (X - M) (X - M) =
      (1 / 2 : ℝ) * frobInner (Y - X) (Y - X) - frobInner G (Y - X) := by
    have : frobInner (Y - M) (Y - M) - frobInner (X - M) (X - M) =
        frobInner (Y - X) (Y - X) - 2 * frobInner G (Y - X) := by
      simp only [frobInner, Matrix.sub_apply, G]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hGdiff : frobInner G (Y - X) = frobInner G Y - frobInner G X := by
    simp only [frobInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hdiff_nn : 0 ≤ frobInner (Y - X) (Y - X) := frobInner_self_nonneg (Y - X)
  refine ⟨by linarith, fun heq => ?_⟩
  have hzero : frobInner (Y - X) (Y - X) = 0 := by linarith
  exact sub_eq_zero.mp ((frobInner_self_eq_zero (Y - X)).mp hzero)

/-! ### Section 4: Concrete Witnesses -/

/-- **Witness (`sparse_rip_lasso_svt_m50_witness`)**:
1. Exact Candès (2008) numerical check: `δ = 2/5 < √2 - 1` gives `ρ = (2/5)√2 / (3/5) < 1`.
2. Pure-integer `2`-variable correlated Lasso irrepresentable violation `X = ![![1, 2], ![0, 0]]`:
   `w = ![2, 0]` solves `X_Sᵀ X_S w = X_Sᵀ X_1`, `|wᵀ z| = 2 > 1`, so NO Lasso minimizer for
   ANY `lam > 0` can have exact signed support `({0}, +1)`!
3. Non-diagonal `2 × 2` symmetric SVT `M = ![![0, 3], ![3, 0]], τ = 1 → ![![0, 2], ![2, 0]]`. -/
theorem sparse_rip_lasso_svt_m50_witness :
    ((2 / 5 : ℝ) < Real.sqrt 2 - 1 ∧
      (2 / 5 : ℝ) * Real.sqrt 2 / (1 - 2 / 5) < 1) ∧
    (let X : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![0, 0]]
     let S : Finset (Fin 2) := {0}
     let βstar : Fin 2 → ℝ := ![1, 0]
     ∀ (lam : ℝ), 0 < lam → ∀ (βhat : Fin 2 → ℝ),
       βhat 1 = 0 → 0 < βhat 0 →
       ¬(∀ β' : Fin 2 → ℝ,
         lassoObj X (fun i => ∑ j, X i j * βstar j) lam βhat ≤
         lassoObj X (fun i => ∑ j, X i j * βstar j) lam β')) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 3], ![3, 0]]
     let hM : M.IsHermitian := by
       ext i j; fin_cases i <;> fin_cases j <;> simp [M]
     svtSym 1 M hM = ![![0, 2], ![2, 0]]) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Candès threshold numerical witness
    have hsq : (7 / 5 : ℝ) < Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    refine ⟨by linarith, ?_⟩
    rw [div_lt_one (by norm_num : (0 : ℝ) < 1 - 2 / 5)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · -- Pure-integer correlated Lasso irrepresentable violation
    intro X S βstar lam hlam βhat h1 h0 hmin
    have hnec := lasso_re_rate_and_irrepresentable.2.2.2.2 X S βstar βhat hlam
      (fun j hj => by fin_cases j <;> simp [S, βstar] at hj ⊢)
      (fun j hj => by fin_cases j <;> simp [S] at hj ⊢; exact h1)
      (fun j hj => by fin_cases j <;> simp [S] at hj ⊢; exact h0.ne')
      hmin 1 ![2, 0]
      (by simp [S])
      (fun k hk => by fin_cases k <;> simp [S] at hk ⊢)
      (fun k hk => by
        fin_cases k <;> simp [S] at hk ⊢
        simp [X, Fin.sum_univ_two])
    simp [S, h0] at hnec
  · -- Non-diagonal 2×2 symmetric SVT: ![![0, 3], ![3, 0]], τ = 1 → ![![0, 2], ![2, 0]]
    intro M hM
    let T : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 2], ![2, 0]]
    have hT : T.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T]
    have huniq := (nuclear_norm_duality_and_svt.2.2 (by norm_num : (0 : ℝ) ≤ 1) M hM).2 T hT
    have hG : M - T = ![![0, 1], ![1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, T] <;> norm_num
    have hG_herm : (M - T).IsHermitian := by
      rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hT_nuc : symNucNorm T hT = 4 := by
      let B : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![1, 0]]
      have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
      have hBop : symOpNorm B hB ≤ 1 :=
        symOpNorm_le_of_quad B hB zero_le_one fun v => by
          simp only [B, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, one_mul, zero_add, add_zero, one_mul]
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
      have hT_ge : 4 ≤ symNucNorm T hT := by
        have hvn := (abs_le.mp (nuclear_norm_duality_and_svt.1 T B hT hB)).2
        have hTB : frobInner T B = 4 := by
          simp [frobInner, T, B, Fin.sum_univ_two]; norm_num
        have hnn : 0 ≤ symNucNorm T hT := Finset.sum_nonneg fun i _ => abs_nonneg _
        rw [hTB] at hvn; nlinarith
      have hT_le : symNucNorm T hT ≤ 4 := by
        let Q : Matrix (Fin 2) (Fin 2) ℝ :=
          ![![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]]
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hQ1 : Qᵀ * Q = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
              ↓reduceIte] <;>
            field_simp [hs2] <;> rw [hs2_sq] <;> norm_num
        have hQ2 : Q * Qᵀ = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
              ↓reduceIte] <;>
            field_simp [hs2] <;> rw [hs2_sq] <;> norm_num
        have hTspec : T = Q * Matrix.diagonal ![2, -2] * Qᵀ := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [Q, T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
              ↓reduceIte] <;>
            field_simp [hs2] <;> rw [hs2_sq] <;> norm_num
        obtain ⟨D, hD, hDop, hDeq⟩ := nuclear_norm_duality_and_svt.2.1 T hT
        have h1 : frobInner T D ≤ 4 * symOpNorm D hD := by
          rw [hTspec]
          have hfd : frobInner (Q * Matrix.diagonal ![2, -2] * Qᵀ) D =
              ∑ k : Fin 2, (![2, -2] : Fin 2 → ℝ) k *
                (∑ i : Fin 2, ∑ j : Fin 2, Q i k * D i j * Q j k) := by
            rw [frobInner_eq_trace]
            have hT' : (Q * Matrix.diagonal ![2, -2] * Qᵀ)ᵀ =
                Q * Matrix.diagonal ![2, -2] * Qᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
            rw [hT', show Q * Matrix.diagonal ![2, -2] * Qᵀ * D =
                Q * (Matrix.diagonal ![2, -2] * (Qᵀ * D)) by simp only [Matrix.mul_assoc],
              Matrix.trace_mul_comm]
            rw [show Matrix.diagonal ![2, -2] * (Qᵀ * D) * Q =
                Matrix.diagonal ![2, -2] * (Qᵀ * D * Q) by simp only [Matrix.mul_assoc]]
            simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
          rw [hfd]
          have hbd : ∀ k : Fin 2, |∑ i : Fin 2, ∑ j : Fin 2, Q i k * D i j * Q j k| ≤
              symOpNorm D hD := by
            intro k
            have hn : ∑ i : Fin 2, (Q i k) ^ 2 = 1 := by
              have := congr_fun (congr_fun hQ1 k) k
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
              simpa only [sq] using this
            have := sym_quad_le_opNorm D hD (fun i => Q i k)
            rw [hn, mul_one] at this; exact this
          calc ∑ k : Fin 2, (![2, -2] : Fin 2 → ℝ) k *
                  ∑ i : Fin 2, ∑ j : Fin 2, Q i k * D i j * Q j k
              ≤ ∑ k : Fin 2, |((![2, -2] : Fin 2 → ℝ) k) *
                  ∑ i : Fin 2, ∑ j : Fin 2, Q i k * D i j * Q j k| :=
                Finset.sum_le_sum fun k _ => le_abs_self _
            _ = ∑ k : Fin 2, |((![2, -2] : Fin 2 → ℝ) k)| *
                  |∑ i : Fin 2, ∑ j : Fin 2, Q i k * D i j * Q j k| :=
                Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k : Fin 2, |((![2, -2] : Fin 2 → ℝ) k)| * symOpNorm D hD :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbd k) (abs_nonneg _)
            _ = 4 * symOpNorm D hD := by simp [Fin.sum_univ_two]; ring
        rw [hDeq] at h1; linarith
      exact le_antisymm hT_le hT_ge
    -- Show T achieves the SVT objective minimum via subgradient inequality against X = svtSym 1 M hM!
    let X := svtSym 1 M hM
    let hX : X.IsHermitian := sym_orth_diag_isHerm _ _
    have hG_op : symOpNorm (M - T) hG_herm ≤ 1 :=
      symOpNorm_le_of_quad (M - T) hG_herm zero_le_one fun v => by
        rw [hG]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_mul, one_mul, zero_add, add_zero]
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
    have hGX : frobInner (M - T) X ≤ 1 * symNucNorm X hX := by
      have := (abs_le.mp (nuclear_norm_duality_and_svt.1 X (M - T) hX hG_herm)).2
      rw [frobInner_comm] at this
      have hnn : 0 ≤ symNucNorm X hX := Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
    have hGT : frobInner (M - T) T = 4 := by
      rw [hG]; simp [frobInner, T, Fin.sum_univ_two]; norm_num
    have hexp : (1 / 2 : ℝ) * frobInner (X - M) (X - M) - (1 / 2 : ℝ) * frobInner (T - M) (T - M) =
        (1 / 2 : ℝ) * frobInner (X - T) (X - T) - frobInner (M - T) (X - T) := by
      have : frobInner (X - M) (X - M) - frobInner (T - M) (T - M) =
          frobInner (X - T) (X - T) - 2 * frobInner (M - T) (X - T) := by
        simp only [frobInner, Matrix.sub_apply]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hGdiff : frobInner (M - T) (X - T) = frobInner (M - T) X - frobInner (M - T) T := by
      simp only [frobInner, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hle_opt : (1 / 2 : ℝ) * frobInner (T - M) (T - M) + 1 * symNucNorm T hT ≤
        (1 / 2 : ℝ) * frobInner (X - M) (X - M) + 1 * symNucNorm X hX := by
      linarith [frobInner_self_nonneg (X - T)]
    exact (huniq.2 (le_antisymm huniq.1 hle_opt)).symm

end TheoryLab.NNSubRiemannian.M50
