import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E10DeepNtkHolonomy

/-!
# E11: Universal `L`-Layer Balanced Isotropic SGD U-Shaped Norm Profile & `L = 2` Geometric Self-Balancing

Extends **E05** (balanced Gram-power laws), **E07** (real symmetric spectral theorem), and **E10**
(`deepDelta_isotropic_sum_eq`, `L = 2` vs `L = 3` depth separation) to arbitrary depth `L = m + 1`:

1. **Balanced Gram Trace Invariance & Universal `L`-Layer Isotropic SGD Formula**:
   - `trace_mul_pow_eq_trace_comm`: `Tr((A B)^r) = Tr((B A)^r)` for all rectangular `A, B` and `r ≥ 1`.
   - `balanced_gram_trace_pow_eq`: under `∀ j, C_j = 0`, `Tr(G_{j₁}^r) = Tr(G_{j₂}^r)` for all `r ≥ 1`
     (and equals `Tr((W_0ᵀ W_0)^r)`).
   - `deepDelta_isotropic_balanced_exact`: for ANY depth `L = m + 1`, ANY rectangular widths `dims`,
     and ANY balanced `W` (`∀ i, C_i = 0`),
     `∑_{a,b} Δ_j(E_{ab}, E_{ab}) = α_j • G_j^{m - j} - β_j • G_j^{j + 1}`
     where `G_j = W_j W_jᵀ`, `α_j = if j = 0 then d_0 else Tr(G_j^j)`,
     `β_j = if j + 1 = m then d_L else Tr(G_j^{m - 1 - j})`.
   - `even_depth_middle_iso_sgd_eq_zero`: for ANY even depth `L = 2(k + 1)` (`k ≥ 1`, so `L ≥ 4`),
     at the middle boundary `j = k`, the ENTIRE isotropic SGD matrix shift vanishes identically
     (`∑_{a,b} (C_k(W + η X_{E_{ab}}) - C_k(W)) = 0`) — for ANY rectangular widths and ANY spectrum!
2. **Chebyshev Power-Sum Gap & Universal U-Shaped Layer-Norm Drift Law**:
   - `power_sum_gap_eq`, `power_sum_gap_nonneg`, `power_sum_gap_pos`: elementary symmetrization
     `2((∑ x^p)(∑ x^{q+1}) - (∑ x^{p+1})(∑ x^q)) = ∑_{i,k} x_i^p x_k^p (x_k^{q-p} - x_i^{q-p})(x_k - x_i) ≥ 0`
     for `x_i ≥ 0` and `p < q`, with strict positivity conditions.
   - `deep_iso_sgd_trace_formula`: for ANY balanced `L = m + 1` net with `dims 0 = dims (m + 1) = d`
     (arbitrary hidden widths!), using the PSD eigenvalues `λ_i ≥ 0` of `G_R = W_0ᵀ W_0`,
     `Tr(∑_{a,b} Δ_j) = (∑ λ_i^j)(∑ λ_i^{m-j}) - (∑ λ_i^{j+1})(∑ λ_i^{m-1-j})`.
   - `deep_iso_sgd_trace_antisymm`: `Tr(∑ Δ_{m-1-j}) = -Tr(∑ Δ_j)` (exact mirror antisymmetry).
   - `deep_iso_sgd_u_shaped_trace_signs`:
     * `2j < m - 1` ⇒ `Tr(∑ Δ_j) ≥ 0` (strictly `> 0` if non-constant positive spectrum, or at `j = 0` non-constant spectrum);
     * `2j = m - 1` ⇒ `Tr(∑ Δ_j) = 0`;
     * `2j > m - 1` ⇒ `Tr(∑ Δ_j) ≤ 0` (strictly `< 0` under the same spectral condition).
   - `deep_iso_sgd_frob_sq_diff_eq_trace`: connects `η² Tr(∑ Δ_j)` directly to the exact discrete
     layer Frobenius-norm difference `∑_{a,b} ((‖W'_j‖_F² - ‖W_j‖_F²) - (‖W'_{j+1}‖_F² - ‖W_{j+1}‖_F²))`,
     proving isotropic mini-batch SGD induces a universal **U-shaped** norm drift (outer layers grow
     relative to middle layers).
3. **`L = 2` Unbalanced Isotropic SGD + Weight Decay Global Geometric Self-Balancing**:
   - `l2_isotropic_sgd_wd_step_sum` & `l2_isotropic_sgd_wd_step_avg`: for ANY `L = 2` net with
     `dims 0 = dims 2 = d` (arbitrary hidden width `dims 1`, NO balance or rank assumption!),
     `𝔼_{a,b}[C_0((1 - ηλ)W + η X_{E_{ab}})] = ((1 - ηλ)² - η² / d) • C_0(W)`.
   - `l2_isotropic_sgd_wd_multistep_geometric`: if `|ρ| < 1`, the tower-law expectation satisfies
     `C_n = ρ^n • C_0 → 0` entrywise; specializes to `λ = 0` with `0 < η² < 2d`.
   - `l2_unbalanced_iso_sgd_period2_witness`: sharp boundary `d = 2, λ = 0, η = 2` gives `ρ = -1`,
     oscillating forever between `C_0` and `-C_0`.
4. **Exact Pure-Integer `L = 4` & `L = 5` U-Shaped Witnesses (`W_k = diag(2, 1)`)**:
   - `l4_balanced_u_shaped_witness`: `Δ_0 = diag(60, -15)` (`Tr = +45`), `Δ_1 = 0`, `Δ_2 = diag(-60, 15)` (`Tr = -45`).
   - `l5_balanced_u_shaped_witness`: `Tr(Δ_0) = +189`, `Tr(Δ_1) = +36`, `Tr(Δ_2) = -36`, `Tr(Δ_3) = -189`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Balanced Gram Trace Invariance & Universal `L`-Layer Isotropic SGD Formula -/

/-- Cyclicity of trace for positive powers of rectangular matrix products:
`Tr((A B)^r) = Tr((B A)^r)` for every `r ≥ 1` over any `CommRing R`. -/
theorem trace_mul_pow_eq_trace_comm {p q : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin p) (Fin q) R) (B : Matrix (Fin q) (Fin p) R)
    (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((A * B) ^ r) = Matrix.trace ((B * A) ^ r) := by
  have hpow : ∀ k : ℕ, (A * B) ^ (k + 1) = A * ((B * A) ^ k * B) := by
    intro k
    induction k with
    | zero => simp [pow_zero, pow_one]
    | succ k ih =>
        calc (A * B) ^ (k + 1 + 1)
            = (A * B) ^ (k + 1) * (A * B) := pow_succ (A * B) (k + 1)
          _ = (A * ((B * A) ^ k * B)) * (A * B) := by rw [ih]
          _ = A * ((B * A) ^ k * ((B * A) * B)) := by simp only [Matrix.mul_assoc]
          _ = A * (((B * A) ^ k * (B * A)) * B) := by
                rw [← Matrix.mul_assoc ((B * A) ^ k) (B * A) B]
          _ = A * ((B * A) ^ (k + 1) * B) := by rw [← pow_succ]
  have hpow' : ∀ k : ℕ, ((B * A) ^ k * B) * A = (B * A) ^ (k + 1) := by
    intro k
    rw [Matrix.mul_assoc, ← pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [hpow k, Matrix.trace_mul_comm, hpow' k]

/-- Along a balanced chain (`∀ j, C_j = 0`), all layer Gram matrices `W_k W_kᵀ` share the exact
same positive power traces `Tr((W_k W_kᵀ)^r) = Tr((W_0ᵀ W_0)^r)` for every `r ≥ 1`. -/
theorem balanced_gram_trace_pow_eq_right
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ (k : ℕ) (hk : k < m + 1),
      Matrix.trace ((W ⟨k, hk⟩ * (W ⟨k, hk⟩)ᵀ) ^ r) =
        Matrix.trace (((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ r)
  | 0, hk => by
      exact trace_mul_pow_eq_trace_comm (W ⟨0, hk⟩) (W ⟨0, hk⟩)ᵀ r hr
  | k + 1, hk => by
      have hkm : k < m := Nat.lt_of_succ_lt_succ hk
      have hk0 : k < m + 1 := Nat.lt_succ_of_lt hkm
      have hj : W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ = (W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩ :=
        sub_eq_zero.mp (hbal ⟨k, hkm⟩)
      calc Matrix.trace ((W ⟨k + 1, hk⟩ * (W ⟨k + 1, hk⟩)ᵀ) ^ r)
          = Matrix.trace (((W ⟨k + 1, hk⟩)ᵀ * W ⟨k + 1, hk⟩) ^ r) :=
              trace_mul_pow_eq_trace_comm (W ⟨k + 1, hk⟩) (W ⟨k + 1, hk⟩)ᵀ r hr
        _ = Matrix.trace ((W ⟨k, hk0⟩ * (W ⟨k, hk0⟩)ᵀ) ^ r) := by rw [← hj]
        _ = Matrix.trace (((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ r) :=
              balanced_gram_trace_pow_eq_right W hbal r hr k hk0

/-- Any two layers along a balanced chain have identical positive power traces `Tr((W_{k₁} W_{k₁}ᵀ)^r) = Tr((W_{k₂} W_{k₂}ᵀ)^r)`. -/
theorem balanced_gram_trace_pow_eq
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R)
    (hbal : ∀ j : Fin m, deepImbalance W j = 0)
    (k₁ k₂ : Fin (m + 1)) (r : ℕ) (hr : 1 ≤ r) :
    Matrix.trace ((W k₁ * (W k₁)ᵀ) ^ r) = Matrix.trace ((W k₂ * (W k₂)ᵀ) ^ r) := by
  rw [balanced_gram_trace_pow_eq_right W hbal r hr k₁.val k₁.isLt,
      balanced_gram_trace_pow_eq_right W hbal r hr k₂.val k₂.isLt]

/-- **Universal `L`-Layer Balanced Isotropic Mini-Batch SGD Formula**:
For ANY depth `L = m + 1`, ANY rectangular widths `dims`, ANY balanced `W` (`∀ i, C_i = 0`),
and ANY internal boundary `j : Fin m`, setting `G_j := W_j W_jᵀ`:
`∑_{a,b} Δ_j(E_{ab}, E_{ab}) = α_j • G_j^{m - j} - β_j • G_j^{j + 1}`,
where `α_j = if j = 0 then dims 0 else Tr(G_j^j)` and
`β_j = if j + 1 = m then dims (m + 1) else Tr(G_j^{m - 1 - j})`. -/
theorem deepDelta_isotropic_balanced_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let Gj := W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ
    let α := if j.val = 0 then (dims 0 : ℝ) else Matrix.trace (Gj ^ j.val)
    let β := if j.val + 1 = m then (dims (m + 1) : ℝ) else Matrix.trace (Gj ^ (m - 1 - j.val))
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      α • (Gj ^ (m - j.val)) - β • (Gj ^ (j.val + 1)) := by
  intro Gj α β
  rw [deepDelta_isotropic_sum_eq W j]
  have hP1 :
      prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) *
          (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ =
        Gj ^ (j.val + 1) :=
    prefixProd_gram_left_balanced W hbal j.val (Nat.lt_succ_of_lt j.isLt)
  have hS1 :
      (suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ *
          suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) =
        Gj ^ (m - j.val) := by
    have hs := suffixProd_gram_right_balanced W hbal (j.val + 1) (Nat.succ_lt_succ j.isLt)
    have hj : (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = Gj :=
      (sub_eq_zero.mp (hbal j)).symm
    have hexp : m + 1 - (j.val + 1) = m - j.val := by omega
    simpa only [hj, hexp] using hs
  have hfP :
      frobInner (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)))
        (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt))) = α := by
    dsimp only [α]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0]
      generalize_proofs hp
      cases j with
      | mk jv hlt =>
        dsimp only at hj0 hp ⊢
        subst hj0
        simp [prefixProd, frobInner, Matrix.trace, Matrix.diag]
    · rw [if_neg hj0]
      cases j with
      | mk jv hlt =>
        dsimp only at hj0 ⊢
        have hpos : 1 ≤ jv := Nat.one_le_iff_ne_zero.mpr hj0
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpos
        have hk_lt : k < m + 1 := by omega
        have hcomm :
            frobInner (prefixProd W (k + 1) (Nat.le_of_lt (Nat.lt_succ_of_lt hlt)))
              (prefixProd W (k + 1) (Nat.le_of_lt (Nat.lt_succ_of_lt hlt))) =
            Matrix.trace
              (prefixProd W (k + 1) (Nat.le_of_lt (Nat.lt_succ_of_lt hlt)) *
                (prefixProd W (k + 1) (Nat.le_of_lt (Nat.lt_succ_of_lt hlt)))ᵀ) := by
          unfold frobInner; exact Matrix.trace_mul_comm _ _
        rw [hcomm, prefixProd_gram_left_balanced W hbal k hk_lt]
        exact balanced_gram_trace_pow_eq W hbal ⟨k, hk_lt⟩
          ⟨k + 1, Nat.lt_succ_of_lt hlt⟩ (k + 1) hpos
  have hfS :
      frobInner (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt))
        (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt)) = β := by
    dsimp only [β]
    by_cases hjm : j.val + 1 = m
    · rw [if_pos hjm]
      have h2 : j.val + 1 + 1 = m + 1 := by omega
      generalize_proofs hs
      have hself :
          suffixProd W (j.val + 1 + 1) hs =
            Matrix.of fun (a : Fin (dims (m + 1))) (b : Fin (dims (j.val + 1 + 1))) =>
              if a.val = b.val then (1 : ℝ) else 0 := by
        unfold suffixProd
        rw [dif_neg (by omega)]
      have htr :
          frobInner (suffixProd W (j.val + 1 + 1) hs) (suffixProd W (j.val + 1 + 1) hs) =
            Matrix.trace (suffixProd W (j.val + 1 + 1) hs *
              (suffixProd W (j.val + 1 + 1) hs)ᵀ) := by
        unfold frobInner; exact Matrix.trace_mul_comm _ _
      rw [htr, hself]
      have hprod :
          (Matrix.of fun (a : Fin (dims (m + 1))) (b : Fin (dims (j.val + 1 + 1))) =>
              if a.val = b.val then (1 : ℝ) else 0) *
            (Matrix.of fun (a : Fin (dims (m + 1))) (b : Fin (dims (j.val + 1 + 1))) =>
              if a.val = b.val then (1 : ℝ) else 0)ᵀ = 1 := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc
          rw [if_pos rfl]
          have hr_lt : r.val < dims (j.val + 1 + 1) := by rw [h2]; exact r.isLt
          rw [Finset.sum_eq_single ⟨r.val, hr_lt⟩]
          · simp
          · intro b _ hne
            have : r.val ≠ b.val := fun h => hne (Fin.ext h.symm)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hrc]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases hrb : r.val = b.val
          · have hcb : c.val ≠ b.val := fun h => hrc (Fin.ext (hrb.trans h.symm))
            simp [hrb, hcb]
          · simp [hrb]
      rw [hprod]
      simp [Matrix.trace, Matrix.diag]
    · rw [if_neg hjm]
      have hlt : j.val + 1 + 1 < m + 1 := by omega
      have hpos : 1 ≤ m - 1 - j.val := by omega
      have hsg := suffixProd_gram_right_balanced W hbal (j.val + 1 + 1) hlt
      have hj1 : (W ⟨j.val + 1 + 1, hlt⟩)ᵀ * W ⟨j.val + 1 + 1, hlt⟩ =
          W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ :=
        (sub_eq_zero.mp (hbal ⟨j.val + 1, by omega⟩)).symm
      have hexp : m + 1 - (j.val + 1 + 1) = m - 1 - j.val := by omega
      unfold frobInner
      rw [hsg, hj1, hexp]
      exact balanced_gram_trace_pow_eq W hbal ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (m - 1 - j.val) hpos
  rw [hfP, hS1, hfS, hP1]

/-- **Universal Even-Depth Zero Middle Boundary Theorem**:
For ANY even depth `L = 2(k + 1)` with `k ≥ 1` (`L = 4, 6, 8, ...`), ANY rectangular widths
`dims` (NO `dims 0 = dims L` needed!), and ANY balanced `W` (`∀ i, C_i = 0`),
isotropic mini-batch SGD produces **EXACTLY ZERO** imbalance drift at the middle boundary `j = k`! -/
theorem even_depth_middle_iso_sgd_eq_zero
    {k : ℕ} (hk : 1 ≤ k) {dims : ℕ → ℕ}
    (W : DeepWeights (2 * k + 2) dims ℝ)
    (hbal : ∀ i : Fin (2 * k + 1), deepImbalance W i = 0)
    (η : ℝ) :
    let jmid : Fin (2 * k + 1) := ⟨k, by omega⟩
    (∑ a : Fin (dims (2 * k + 2)), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) jmid -
          deepImbalance W jmid)) = 0 := by
  intro jmid
  simp_rw [deepImbalance_horizStep_exact, ← Finset.smul_sum]
  have h := deepDelta_isotropic_balanced_exact (m := 2 * k + 1) W hbal jmid
  have hne0 : jmid.val ≠ 0 := by dsimp [jmid]; omega
  have hnem : jmid.val + 1 ≠ 2 * k + 1 := by dsimp [jmid]; omega
  have hexp1 : 2 * k + 1 - 1 - jmid.val = jmid.val := by dsimp [jmid]; omega
  have hexp2 : 2 * k + 1 - jmid.val = jmid.val + 1 := by dsimp [jmid]; omega
  simp only [hne0, hnem, if_false, hexp1, hexp2, sub_self] at h
  rw [h, smul_zero]

/-! ### 2. Chebyshev Power-Sum Gap & Universal U-Shaped Layer-Norm Drift Law -/

/-- Exact double-sum symmetrization of the power-sum gap for `p < q`. -/
lemma power_sum_gap_eq {d : ℕ} (x : Fin d → ℝ) (p q : ℕ) (hpq : p < q) :
    2 * ((∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
         (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q)) =
      ∑ i : Fin d, ∑ k : Fin d,
        (x i ^ p * x k ^ p) * (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
  set t := q - p
  have hq : q = p + t := by omega
  have hq1 : q + 1 = p + t + 1 := by omega
  have hexp :
      (∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
        (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q) =
      ∑ i : Fin d, ∑ k : Fin d, (x i ^ p * x k ^ (q + 1) - x i ^ (p + 1) * x k ^ q) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib]
  rw [hexp, two_mul]
  rw [congrArg
    ((∑ i : Fin d, ∑ k : Fin d, (x i ^ p * x k ^ (q + 1) - x i ^ (p + 1) * x k ^ q)) + ·)
    Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hq1, hq, pow_succ (x k) (p + t), pow_succ (x i) (p + t), pow_succ (x i) p,
      pow_succ (x k) p, pow_add (x k) p t, pow_add (x i) p t]
  ring

/-- Nonnegativity of the power-sum gap `(∑ x^p)(∑ x^{q+1}) - (∑ x^{p+1})(∑ x^q) ≥ 0`
for all `x_i ≥ 0` and `p < q`. -/
theorem power_sum_gap_nonneg {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p q : ℕ) (hpq : p < q) :
    0 ≤ (∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
        (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q) := by
  have h := power_sum_gap_eq x p q hpq
  have hsum : 0 ≤ ∑ i : Fin d, ∑ k : Fin d,
      (x i ^ p * x k ^ p) * (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
    have hpref : 0 ≤ x i ^ p * x k ^ p :=
      mul_nonneg (pow_nonneg (hx i) p) (pow_nonneg (hx k) p)
    have hpair : 0 ≤ (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
      rcases le_total (x i) (x k) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx i) hle (q - p)))
          (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx k) hle (q - p))) (sub_nonpos.mpr hle)
    rw [mul_assoc]
    exact mul_nonneg hpref hpair
  linarith

/-- Strict positivity of the power-sum gap whenever two terms differ (requiring both positive
if `p ≥ 1`, or just distinct if `p = 0`). -/
theorem power_sum_gap_pos {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p q : ℕ) (hpq : p < q)
    (hdist : ∃ i k : Fin d, x i ≠ x k ∧ (p = 0 ∨ (0 < x i ∧ 0 < x k))) :
    0 < (∑ i : Fin d, x i ^ p) * (∑ k : Fin d, x k ^ (q + 1)) -
        (∑ i : Fin d, x i ^ (p + 1)) * (∑ k : Fin d, x k ^ q) := by
  have h := power_sum_gap_eq x p q hpq
  have ht : q - p ≠ 0 := by omega
  rcases hdist with ⟨i₀, k₀, hne, hpos⟩
  have hterm_nn : ∀ i k : Fin d,
      0 ≤ (x i ^ p * x k ^ p) * (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
    intro i k
    have hpref : 0 ≤ x i ^ p * x k ^ p :=
      mul_nonneg (pow_nonneg (hx i) p) (pow_nonneg (hx k) p)
    have hpair : 0 ≤ (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
      rcases le_total (x i) (x k) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx i) hle (q - p)))
          (sub_nonneg.mpr hle)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx k) hle (q - p))) (sub_nonpos.mpr hle)
    rw [mul_assoc]
    exact mul_nonneg hpref hpair
  have hpref_pos : 0 < x i₀ ^ p * x k₀ ^ p := by
    rcases hpos with hp0 | ⟨hi, hk⟩
    · simp [hp0]
    · exact mul_pos (pow_pos hi p) (pow_pos hk p)
  have hpair_pos : 0 < (x k₀ ^ (q - p) - x i₀ ^ (q - p)) * (x k₀ - x i₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt (hx i₀) ht)) (sub_pos.mpr hlt)
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (pow_lt_pow_left₀ hgt (hx k₀) ht))
        (sub_neg.mpr hgt)
  have hterm_pos :
      0 < (x i₀ ^ p * x k₀ ^ p) * (x k₀ ^ (q - p) - x i₀ ^ (q - p)) * (x k₀ - x i₀) := by
    rw [mul_assoc]
    exact mul_pos hpref_pos hpair_pos
  have hsum_pos :
      0 < ∑ i : Fin d, ∑ k : Fin d,
        (x i ^ p * x k ^ p) * (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) := by
    have hinner :
        (x i₀ ^ p * x k₀ ^ p) * (x k₀ ^ (q - p) - x i₀ ^ (q - p)) * (x k₀ - x i₀) ≤
          ∑ k : Fin d, (x i₀ ^ p * x k ^ p) * (x k ^ (q - p) - x i₀ ^ (q - p)) * (x k - x i₀) :=
      Finset.single_le_sum (fun k _ => hterm_nn i₀ k) (Finset.mem_univ k₀)
    have houter :
        (∑ k : Fin d, (x i₀ ^ p * x k ^ p) * (x k ^ (q - p) - x i₀ ^ (q - p)) * (x k - x i₀)) ≤
          ∑ i : Fin d, ∑ k : Fin d,
            (x i ^ p * x k ^ p) * (x k ^ (q - p) - x i ^ (q - p)) * (x k - x i) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ => hterm_nn i k)
        (Finset.mem_univ i₀)
    linarith
  linarith

/-- Spectral power-trace decomposition of any real symmetric PSD matrix. -/
lemma symm_psd_spectral_trace_pow {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG_sym : Gᵀ = G) (hG_psd : ∀ v : Fin d → ℝ, 0 ≤ dotProduct v (G.mulVec v)) :
    ∃ lam : Fin d → ℝ, (∀ i, 0 ≤ lam i) ∧
      (∀ r : ℕ, Matrix.trace (G ^ r) = ∑ i : Fin d, (lam i) ^ r) := by
  rcases real_symm_spectral hG_sym with ⟨U, lam, hU1, hU2, hspec⟩
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := by
    intro i
    set v : Fin d → ℝ := fun j => U j i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have heig : G.mulVec v = lam i • v := by
      have hmul : G * U = U * Matrix.diagonal lam := by
        calc G * U = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hmul
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
    have h := hG_psd v
    rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h
    exact h
  have hpow : ∀ r : ℕ, G ^ r = U * Matrix.diagonal (fun i => (lam i) ^ r) * Uᵀ := by
    intro r
    induction r with
    | zero =>
        simp [Matrix.diagonal_one, hU1]
    | succ r ih =>
        calc G ^ (r + 1)
            = G ^ r * G := pow_succ G r
          _ = (U * Matrix.diagonal (fun i => (lam i) ^ r) * Uᵀ) *
                (U * Matrix.diagonal lam * Uᵀ) := by rw [ih, hspec]
          _ = U * (Matrix.diagonal (fun i => (lam i) ^ r) * ((Uᵀ * U) * Matrix.diagonal lam)) *
                Uᵀ := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => (lam i) ^ r) * Matrix.diagonal lam) * Uᵀ := by
                rw [hU2, Matrix.one_mul]
          _ = U * Matrix.diagonal (fun i => (lam i) ^ (r + 1)) * Uᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have hfn : (fun i => lam i ^ r * lam i) = fun i => lam i ^ (r + 1) :=
                  funext fun i => (pow_succ (lam i) r).symm
                rw [hfn]
  refine ⟨lam, hlam_nn, fun r => ?_⟩
  rw [hpow r, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal]

/-- Exact trace of the isotropic SGD imbalance shift at boundary `j` for ANY balanced
depth-`L` (`L = m + 1`) network with `dims 0 = dims (m + 1) = d` (arbitrary hidden widths!). -/
theorem deep_iso_sgd_trace_formula
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (lam : Fin d → ℝ)
    (hspec : ∀ r : ℕ,
      Matrix.trace (((W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩) ^ r) =
        ∑ i : Fin d, (lam i) ^ r)
    (j : Fin m) :
    Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      (∑ i : Fin d, (lam i) ^ j.val) * (∑ i : Fin d, (lam i) ^ (m - j.val)) -
        (∑ i : Fin d, (lam i) ^ (j.val + 1)) * (∑ i : Fin d, (lam i) ^ (m - 1 - j.val)) := by
  have h := deepDelta_isotropic_balanced_exact W hbal j
  rw [h, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  set Gj := W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ
  have htr_pow : ∀ r : ℕ, 1 ≤ r → Matrix.trace (Gj ^ r) = ∑ i : Fin d, (lam i) ^ r := by
    intro r hr
    rw [balanced_gram_trace_pow_eq_right W hbal r hr j.val (Nat.lt_succ_of_lt j.isLt), hspec r]
  have hα :
      (if j.val = 0 then (dims 0 : ℝ) else Matrix.trace (Gj ^ j.val)) =
        ∑ i : Fin d, (lam i) ^ j.val := by
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, hj0, h0]
      simp
    · rw [if_neg hj0]
      exact htr_pow j.val (Nat.one_le_iff_ne_zero.mpr hj0)
  have hβ :
      (if j.val + 1 = m then (dims (m + 1) : ℝ) else Matrix.trace (Gj ^ (m - 1 - j.val))) =
        ∑ i : Fin d, (lam i) ^ (m - 1 - j.val) := by
    by_cases hjm : j.val + 1 = m
    · rw [if_pos hjm, show m - 1 - j.val = 0 by omega, hL]
      simp
    · rw [if_neg hjm]
      exact htr_pow (m - 1 - j.val) (by omega)
  rw [hα, hβ, htr_pow (m - j.val) (by omega), htr_pow (j.val + 1) (by omega)]
  ring

/-- **Exact Mirror Antisymmetry of Layer-Norm Drift**:
For any balanced `L`-layer net with `dims 0 = dims L = d`, boundary `m - 1 - j` has the exact
opposite trace drift of boundary `j`. -/
theorem deep_iso_sgd_trace_antisymm
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let j' : Fin m := ⟨m - 1 - j.val, by omega⟩
    Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j') =
    - Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) := by
  intro j'
  set GR := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
  have hsym : GRᵀ = GR := by
    simp only [GR, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpsd : ∀ v : Fin (dims 0) → ℝ, 0 ≤ dotProduct v (GR.mulVec v) := by
    intro v
    have hmul : dotProduct v (GR.mulVec v) =
        dotProduct ((W ⟨0, Nat.zero_lt_succ m⟩).mulVec v)
          ((W ⟨0, Nat.zero_lt_succ m⟩).mulVec v) := by
      simp only [GR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmul]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases symm_psd_spectral_trace_pow hsym hpsd with ⟨lam0, _, hspec0⟩
  let e : Fin d ≃ Fin (dims 0) := finCongr h0.symm
  let lam : Fin d → ℝ := fun i => lam0 (e i)
  have hspec : ∀ r : ℕ, Matrix.trace (GR ^ r) = ∑ i : Fin d, (lam i) ^ r := by
    intro r
    rw [hspec0 r]
    exact (Equiv.sum_comp e (fun i => lam0 i ^ r)).symm
  rw [deep_iso_sgd_trace_formula h0 hL W hbal lam hspec j',
      deep_iso_sgd_trace_formula h0 hL W hbal lam hspec j]
  have he1 : m - j'.val = j.val + 1 := by dsimp [j']; omega
  have he2 : j'.val + 1 = m - j.val := by dsimp [j']; omega
  have he3 : m - 1 - j'.val = j.val := by dsimp [j']; omega
  rw [he1, he2, he3]
  ring

/-- **Universal U-Shaped Layer-Norm Drift Sign Law (Any Depth `L`, Any Hidden Widths)**:
For ANY balanced `L = m + 1` linear network with `dims 0 = dims L = d`, the trace of the
isotropic SGD imbalance update at boundary `j` is:
- **nonnegative** on the input half `2j < m - 1` (outer layer `W_0` grows relative to middle);
- **zero** at the exact middle `2j = m - 1` (even depth);
- **nonpositive** on the output half `2j > m - 1` (outer layer `W_{L-1}` grows relative to middle).
Strict inequalities hold whenever `G_R = W_0ᵀ W_0` has two distinct positive eigenvalues (or at the
outermost boundaries `j = 0, m - 1`, any two distinct eigenvalues including `0`). -/
theorem deep_iso_sgd_u_shaped_trace_signs
    {m d : ℕ} {dims : ℕ → ℕ} (h0 : dims 0 = d) (hL : dims (m + 1) = d)
    (W : DeepWeights (m + 1) dims ℝ)
    (hbal : ∀ i : Fin m, deepImbalance W i = 0)
    (j : Fin m) :
    let trΔ := Matrix.trace
      (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)
    (2 * j.val < m - 1 → 0 ≤ trΔ) ∧
    (2 * j.val = m - 1 → trΔ = 0) ∧
    (m - 1 < 2 * j.val → trΔ ≤ 0) := by
  intro trΔ
  set GR := (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩
  have hsym : GRᵀ = GR := by
    simp only [GR, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hpsd : ∀ v : Fin (dims 0) → ℝ, 0 ≤ dotProduct v (GR.mulVec v) := by
    intro v
    have hmul : dotProduct v (GR.mulVec v) =
        dotProduct ((W ⟨0, Nat.zero_lt_succ m⟩).mulVec v)
          ((W ⟨0, Nat.zero_lt_succ m⟩).mulVec v) := by
      simp only [GR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmul]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rcases symm_psd_spectral_trace_pow hsym hpsd with ⟨lam0, hlam0_nn, hspec0⟩
  let e : Fin d ≃ Fin (dims 0) := finCongr h0.symm
  let lam : Fin d → ℝ := fun i => lam0 (e i)
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i => hlam0_nn (e i)
  have hspec : ∀ r : ℕ, Matrix.trace (GR ^ r) = ∑ i : Fin d, (lam i) ^ r := by
    intro r
    rw [hspec0 r]
    exact (Equiv.sum_comp e (fun i => lam0 i ^ r)).symm
  have htr : trΔ =
      (∑ i : Fin d, (lam i) ^ j.val) * (∑ i : Fin d, (lam i) ^ (m - j.val)) -
        (∑ i : Fin d, (lam i) ^ (j.val + 1)) * (∑ i : Fin d, (lam i) ^ (m - 1 - j.val)) :=
    deep_iso_sgd_trace_formula h0 hL W hbal lam hspec j
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [htr]
    have hpq : j.val < m - 1 - j.val := by omega
    have hq1 : m - 1 - j.val + 1 = m - j.val := by omega
    rw [← hq1]
    exact power_sum_gap_nonneg lam hlam_nn j.val (m - 1 - j.val) hpq
  · intro heq
    rw [htr]
    have h1 : m - 1 - j.val = j.val := by omega
    have h2 : m - j.val = j.val + 1 := by omega
    rw [h1, h2]
    ring
  · intro hgt
    rw [htr]
    have hpq : m - 1 - j.val < j.val := by omega
    have hq1 : m - 1 - j.val + 1 = m - j.val := by omega
    have hg := power_sum_gap_nonneg lam hlam_nn (m - 1 - j.val) j.val hpq
    rw [hq1] at hg
    linarith

/-- Exact interpretation of `η² Tr(∑ Δ_j)` as the isotropic SGD difference in Frobenius-norm-squared
increments between adjacent layers `j` and `j + 1`. -/
theorem deep_iso_sgd_frob_sq_diff_eq_trace
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (η : ℝ) (j : Fin m) :
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        let W' := W + η • deepHorizStep W (stdMatUnit a b)
        ((frobInner (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
            frobInner (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
          (frobInner (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
            frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))) =
      η ^ 2 * Matrix.trace
        (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
          deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) := by
  have htr : ∀ a b,
      let W' := W + η • deepHorizStep W (stdMatUnit a b)
      ((frobInner (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (W' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
          frobInner (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
        (frobInner (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
            (W' ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
          frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
            (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))) =
      Matrix.trace (deepImbalance W' j - deepImbalance W j) := by
    intro a b W'
    have hfL : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
        frobInner M M = Matrix.trace (M * Mᵀ) := fun M => by
      unfold frobInner; exact Matrix.trace_mul_comm _ _
    have hfR : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ),
        frobInner M M = Matrix.trace (Mᵀ * M) := fun _ => rfl
    rw [hfL (W' ⟨j.val, _⟩), hfL (W ⟨j.val, _⟩), hfR (W' ⟨j.val + 1, _⟩), hfR (W ⟨j.val + 1, _⟩)]
    unfold deepImbalance
    simp only [Matrix.trace_sub]
    ring
  simp_rw [htr, deepImbalance_horizStep_exact, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum,
    Matrix.trace_sum]

/-! ### 3. `L = 2` Unbalanced Isotropic SGD + Weight Decay Global Geometric Self-Balancing -/

private lemma mat_smul_add_smul_mul_transpose {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (s η : ℝ) :
    (s • A + η • B) * (s • A + η • B)ᵀ =
      (s ^ 2) • (A * Aᵀ) + (s * η) • (B * Aᵀ + A * Bᵀ) + (η ^ 2) • (B * Bᵀ) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  rw [mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma mat_smul_add_smul_transpose_mul {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (s η : ℝ) :
    (s • A + η • B)ᵀ * (s • A + η • B) =
      (s ^ 2) • (Aᵀ * A) + (s * η) • (Bᵀ * A + Aᵀ * B) + (η ^ 2) • (Bᵀ * B) := by
  simpa only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose] using
    mat_smul_add_smul_mul_transpose Aᵀ Bᵀ s η

/-- Exact single-step imbalance identity for decoupled weight decay + horizontal gradient step
at ANY depth `L`, ANY widths, and ANY imbalance. -/
theorem deepImbalance_wd_horizStep_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (η lam : ℝ) (j : Fin m) :
    deepImbalance ((1 - η * lam) • W + η • deepHorizStep W U) j =
      ((1 - η * lam) ^ 2) • deepImbalance W j + (η ^ 2) • deepDelta W U U j := by
  rw [deepDelta_self_eq]
  have hlin := deepImbalance_tangent_deriv_eq_zero W U j
  unfold deepImbalance
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [mat_smul_add_smul_mul_transpose, mat_smul_add_smul_transpose_mul]
  have hsub : ∀ {p : ℕ} (A B C D E F : Matrix (Fin p) (Fin p) ℝ),
      (((1 - η * lam) ^ 2) • A + ((1 - η * lam) * η) • B + (η ^ 2) • C) -
        (((1 - η * lam) ^ 2) • D + ((1 - η * lam) * η) • E + (η ^ 2) • F) =
      ((1 - η * lam) ^ 2) • (A - D) + ((1 - η * lam) * η) • (B - E) + (η ^ 2) • (C - F) := by
    intro p A B C D E F
    simp only [smul_sub]
    abel
  rw [hsub, hlin, smul_zero, add_zero]

/-- **Exact `L = 2` Unbalanced Isotropic SGD + Weight Decay Sum Law**:
For ANY `L = 2` network with `dims 0 = dims 2 = d` (arbitrary hidden width `dims 1`, NO balance
or rank assumption!) and ANY `η, lam ∈ ℝ`:
`∑_{a,b} C_0((1 - ηλ)W + η X_{E_{ab}}) = (d²(1 - ηλ)² - η² d) • C_0(W)`. -/
theorem l2_isotropic_sgd_wd_step_sum
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η lam : ℝ) :
    (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        deepImbalance ((1 - η * lam) • W + η • deepHorizStep W (stdMatUnit a b)) 0) =
      ((d : ℝ) ^ 2 * (1 - η * lam) ^ 2 - η ^ 2 * (d : ℝ)) • deepImbalance W 0 := by
  simp_rw [deepImbalance_wd_horizStep_exact, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hconst :
      (∑ _a : Fin (dims 2), ∑ _b : Fin (dims 0), deepImbalance W 0) =
        ((d : ℝ) ^ 2) • deepImbalance W 0 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, h0, h2,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; ring
  have hdelta :
      (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
          deepDelta W (stdMatUnit a b) (stdMatUnit a b) 0) =
        (-(d : ℝ)) • deepImbalance W 0 := by
    have h := l2_isotropic_sgd_exact_self_balancing h0 h2 W 1
    simp_rw [deepImbalance_horizStep_exact, one_pow, one_smul, one_mul] at h
    exact h
  rw [hconst, hdelta, smul_smul, smul_smul, ← add_smul]
  congr 1; ring

/-- Uniform mini-batch expectation form (`𝔼_{a,b} = (1/d²) ∑_{a,b}`) for `d > 0`:
`𝔼_{a,b}[C_0'] = ((1 - ηλ)² - η² / d) • C_0`. -/
theorem l2_isotropic_sgd_wd_step_avg
    {dims : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η lam : ℝ) :
    ((d : ℝ) ^ 2)⁻¹ •
      (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        deepImbalance ((1 - η * lam) • W + η • deepHorizStep W (stdMatUnit a b)) 0) =
      ((1 - η * lam) ^ 2 - η ^ 2 / (d : ℝ)) • deepImbalance W 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  rw [l2_isotropic_sgd_wd_step_sum h0 h2 W η lam, smul_smul]
  congr 1
  field_simp [hd0]

/-- Multi-step geometric self-balancing convergence for any sequence obeying the tower-law
recursion `C (n + 1) = ρ • C n` with `|ρ| < 1`. -/
theorem geometric_imbalance_tendsto_zero {p : ℕ}
    (C : ℕ → Matrix (Fin p) (Fin p) ℝ) (ρ : ℝ) (hρ : |ρ| < 1)
    (hrec : ∀ n : ℕ, C (n + 1) = ρ • C n) :
    (∀ n : ℕ, C n = (ρ ^ n) • C 0) ∧
    (∀ i j : Fin p, Filter.Tendsto (fun n => C n i j) Filter.atTop (nhds 0)) := by
  have hpow : ∀ n : ℕ, C n = (ρ ^ n) • C 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hrec n, ih, smul_smul, pow_succ']
  refine ⟨hpow, fun i j => ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => ρ ^ n * C 0 i j) Filter.atTop (nhds (0 * C 0 i j)) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ).mul_const (C 0 i j)
  have heq : (fun n : ℕ => C n i j) = fun n : ℕ => ρ ^ n * C 0 i j := by
    funext n
    rw [hpow n, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  simpa only [zero_mul] using hlim

/-- Sharp `L = 2` zero-WD (`λ = 0`) stability threshold witness: at `d = 2, λ = 0, η = 2`,
the contraction factor is `ρ = 1 - η²/d = -1`, giving exact period-2 sign oscillation
`C_0 ↦ -C_0 ↦ C_0 ↦ ⋯` instead of convergence! -/
theorem l2_unbalanced_iso_sgd_period2_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights 2 dims ℝ := ![Matrix.of ![![2, 0], ![0, 1]], 1]
    let C0 := deepImbalance W 0
    let avgNext := fun (M : Matrix (Fin 2) (Fin 2) ℝ) => ((1 - (2 : ℝ) * 0) ^ 2 - (2 : ℝ) ^ 2 / 2) • M
    C0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    ((2 : ℝ) ^ 2)⁻¹ •
      (∑ a : Fin 2, ∑ b : Fin 2,
        deepImbalance ((1 - (2 : ℝ) * 0) • W + (2 : ℝ) • deepHorizStep W (stdMatUnit a b)) 0) =
      -C0 ∧
    (∀ k : ℕ, avgNext^[2 * k] C0 = C0 ∧ avgNext^[2 * k + 1] C0 = -C0) := by
  intro dims W C0 avgNext
  have hC0 : C0 = Matrix.of ![![3, 0], ![0, 0]] := by
    change Matrix.of ![![2, 0], ![0, 1]] * (Matrix.of ![![2, 0], ![0, 1]])ᵀ -
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = Matrix.of ![![3, 0], ![0, 0]]
    have ht : (Matrix.of ![![(2 : ℝ), 0], ![0, 1]])ᵀ = Matrix.of ![![2, 0], ![0, 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hstep :
      ((2 : ℝ) ^ 2)⁻¹ •
        (∑ a : Fin 2, ∑ b : Fin 2,
          deepImbalance ((1 - (2 : ℝ) * 0) • W + (2 : ℝ) • deepHorizStep W (stdMatUnit a b)) 0) =
        -C0 := by
    have h := l2_isotropic_sgd_wd_step_avg (d := 2) (by decide) rfl rfl W 2 0
    rw [show (1 - (2 : ℝ) * 0) ^ 2 - (2 : ℝ) ^ 2 / ((2 : ℕ) : ℝ) = -1 by norm_num,
        neg_one_smul] at h
    exact h
  have havg_eq : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, avgNext M = -M := fun M => by
    dsimp only [avgNext]
    rw [show (1 - (2 : ℝ) * 0) ^ 2 - (2 : ℝ) ^ 2 / (2 : ℝ) = -1 by norm_num, neg_one_smul]
  have hosc : ∀ k : ℕ, avgNext^[2 * k] C0 = C0 ∧ avgNext^[2 * k + 1] C0 = -C0 := by
    intro k
    induction k with
    | zero => simp [havg_eq]
    | succ k ih =>
        constructor
        · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
              ih.2, havg_eq, neg_neg]
        · rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
              show 2 * k + 2 = (2 * k + 1) + 1 by omega,
              Function.iterate_succ_apply', Function.iterate_succ_apply',
              ih.2, havg_eq (-C0), neg_neg, havg_eq]
  exact ⟨hC0, hstep, hosc⟩

/-! ### 4. Exact Pure-Integer `L = 4` & `L = 5` U-Shaped Witnesses (`W_k = diag(2, 1)`) -/

private lemma e11_diag_pow (a b : ℝ) (n : ℕ) :
    (Matrix.of ![![a, 0], ![0, b]]) ^ n = Matrix.of ![![a ^ n, 0], ![0, b ^ n]] := by
  induction n with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- **Witness 1 (`L = 4` Balanced U-Shaped Profile & Exact Zero Middle Boundary)**:
At `W₀ = W₁ = W₂ = W₃ = diag(2, 1)` (`C₀ = C₁ = C₂ = 0`), isotropic SGD produces:
- `∑_{a,b} Δ₀ = diag(60, -15)` (`Tr = +45 > 0`),
- `∑_{a,b} Δ₁ = 0` (**exact zero matrix** at the middle boundary!),
- `∑_{a,b} Δ₂ = diag(-60, 15)` (`Tr = -45 < 0`). -/
theorem l4_balanced_u_shaped_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 4 dims ℝ := ![D, D, D, D]
    (∀ i : Fin 3, deepImbalance W i = 0) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 0) =
      Matrix.of ![![60, 0], ![0, -15]] ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 1) = 0 ∧
    (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 2) =
      Matrix.of ![![-60, 0], ![0, 15]] := by
  intro dims D W
  have hD_sq : D * Dᵀ = Matrix.of ![![4, 0], ![0, 1]] := by
    have ht : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD_tsq : Dᵀ * D = Matrix.of ![![4, 0], ![0, 1]] := by
    have ht : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW_all : ∀ k : Fin 4, W k = D := fun k => by fin_cases k <;> rfl
  have hbal : ∀ i : Fin 3, deepImbalance W i = 0 := fun i => by
    unfold deepImbalance
    rw [hW_all, hW_all, hD_sq, hD_tsq, sub_self]
  have h0 :
      (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 0) =
        Matrix.of ![![60, 0], ![0, -15]] := by
    have h := deepDelta_isotropic_balanced_exact (m := 3) W hbal 0
    simp only [hW_all, hD_sq, show (0 : Fin 3).val = 0 from rfl, if_true,
      show (0 : ℕ) + 1 ≠ 3 by decide, if_false, show (3 : ℕ) - 0 = 3 by decide,
      show (3 : ℕ) - 1 - 0 = 2 by decide, show (0 : ℕ) + 1 = 1 by decide] at h
    rw [h, e11_diag_pow 4 1 3, e11_diag_pow 4 1 2, e11_diag_pow 4 1 1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dims, Matrix.trace_fin_two] <;> norm_num
  have h1 :
      (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 1) = 0 := by
    have h := even_depth_middle_iso_sgd_eq_zero (k := 1) (by decide) W hbal 1
    simp_rw [deepImbalance_horizStep_exact, one_pow, one_smul] at h
    exact h
  have h2 :
      (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 2) =
        Matrix.of ![![-60, 0], ![0, 15]] := by
    have h := deepDelta_isotropic_balanced_exact (m := 3) W hbal 2
    simp only [hW_all, hD_sq, show (2 : Fin 3).val = 2 from rfl,
      show (2 : ℕ) ≠ 0 by decide, if_false,
      show (2 : ℕ) + 1 = 3 by decide, if_true, show (3 : ℕ) - 2 = 1 by decide] at h
    rw [h, e11_diag_pow 4 1 2, e11_diag_pow 4 1 1, e11_diag_pow 4 1 3]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dims, Matrix.trace_fin_two] <;> norm_num
  exact ⟨hbal, h0, h1, h2⟩

/-- **Witness 2 (`L = 5` Balanced Strictly U-Shaped Trace Profile)**:
At `W₀ = W₁ = W₂ = W₃ = W₄ = diag(2, 1)` (`C₀ = C₁ = C₂ = C₃ = 0`), isotropic SGD gives the
exact pure-integer U-shaped boundary traces: `+189, +36, -36, -189`! -/
theorem l5_balanced_u_shaped_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 5 dims ℝ := ![D, D, D, D, D]
    let tr (j : Fin 4) := Matrix.trace
      (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) j)
    (∀ i : Fin 4, deepImbalance W i = 0) ∧
    tr 0 = 189 ∧ tr 1 = 36 ∧ tr 2 = -36 ∧ tr 3 = -189 := by
  intro dims D W tr
  have hD_sq : D * Dᵀ = Matrix.of ![![4, 0], ![0, 1]] := by
    have ht : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hD_tsq : Dᵀ * D = Matrix.of ![![4, 0], ![0, 1]] := by
    have ht : Dᵀ = D := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [ht]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW_all : ∀ k : Fin 5, W k = D := fun k => by fin_cases k <;> rfl
  have hbal : ∀ i : Fin 4, deepImbalance W i = 0 := fun i => by
    unfold deepImbalance
    rw [hW_all, hW_all, hD_sq, hD_tsq, sub_self]
  let lam : Fin 2 → ℝ := ![4, 1]
  have hspec : ∀ r : ℕ,
      Matrix.trace (((W ⟨0, Nat.zero_lt_succ 4⟩)ᵀ * W ⟨0, Nat.zero_lt_succ 4⟩) ^ r) =
        ∑ i : Fin 2, (lam i) ^ r := by
    intro r
    rw [hW_all, hD_tsq, e11_diag_pow, Matrix.trace_fin_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      lam, one_pow]
  have htr0 : tr 0 = 189 := by
    dsimp only [tr]
    rw [deep_iso_sgd_trace_formula (m := 4) (d := 2) rfl rfl W hbal lam hspec 0]
    simp [Fin.sum_univ_two, lam]; norm_num
  have htr1 : tr 1 = 36 := by
    dsimp only [tr]
    rw [deep_iso_sgd_trace_formula (m := 4) (d := 2) rfl rfl W hbal lam hspec 1]
    simp [Fin.sum_univ_two, lam]; norm_num
  have htr2 : tr 2 = -36 := by
    dsimp only [tr]
    rw [deep_iso_sgd_trace_formula (m := 4) (d := 2) rfl rfl W hbal lam hspec 2]
    simp [Fin.sum_univ_two, lam]; norm_num
  have htr3 : tr 3 = -189 := by
    dsimp only [tr]
    rw [deep_iso_sgd_trace_formula (m := 4) (d := 2) rfl rfl W hbal lam hspec 3]
    simp [Fin.sum_univ_two, lam]; norm_num
  exact ⟨hbal, htr0, htr1, htr2, htr3⟩

end TheoryLab.NNSubRiemannian
